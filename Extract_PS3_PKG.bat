@echo off
setlocal EnableExtensions DisableDelayedExpansion
set "PYKG_SELF=%~f0"
set "PYKG_INPUT=%~f1"
set "PYKG_OTHER=%~2"
if defined PYKG_OTHER (
  echo Please drop one PS3 .pkg file at a time.
  pause
  exit /b 2
)
echo PS3 PKG Extractor   /   Based on PyKG
echo.
"%SystemRoot%\System32\WindowsPowerShell\v1.0\powershell.exe" -NoLogo -NoProfile -STA -Command ^
  "$ErrorActionPreference='Stop'; try {" ^
  "$raw=[IO.File]::ReadAllText($env:PYKG_SELF);" ^
  "$code=$raw.Substring($raw.LastIndexOf('// BEGIN PYKG DIRECT'));" ^
  "Add-Type -Language CSharp -TypeDefinition $code -ReferencedAssemblies 'System.dll','System.Core.dll','System.Drawing.dll','System.Windows.Forms.dll';" ^
  "exit ([PyKGDirect]::Run($env:PYKG_INPUT))" ^
  "} catch { [Console]::Error.WriteLine($_.Exception.GetBaseException().Message); exit 1 }"
if errorlevel 1 (
  echo.
  echo Extraction did not finish. The original package was left untouched.
  pause
  exit /b 1
)
exit /b 0

// BEGIN PYKG DIRECT
// Windows single-file port of the PS3 package reader in PyKG by Aphelion.
// https://github.com/AphelionWasTaken/PyKG/blob/main/PyKG.py
// Adapted read_header, read_items, decrypt_region, crypt_stream,
// debug_keystream, verify_pkg_hash and extraction. See the MIT notice below.
// No GUI scan, RPCS3 installation, internet access or package modification.
using System;
using System.IO;
using System.Text;
using System.Windows.Forms;
using System.Diagnostics;
using System.Collections.Generic;
using System.Security.Cryptography;
using System.Text.RegularExpressions;

public static class PyKGDirect
{
    const int Chunk = 512 * 1024;
    const int RecordSize = 32;
    const int HeaderSize = 128;
    const long MiB = 1048576;
    static readonly UTF8Encoding StrictUtf8 = new UTF8Encoding(false, true);
    static readonly byte[] PS3Key = new byte[] {
        0x2e, 0x7b, 0x71, 0xd7, 0xc9, 0xc9, 0xa1, 0x4e,
        0xa3, 0x22, 0x1f, 0x18, 0x88, 0x28, 0xb8, 0xf8
    };

    static void Require(bool ok, string message)
    {
        if (!ok) throw new InvalidDataException(message);
    }

    static long Number(byte[] b, int i, int size)
    {
        long result = 0;
        for (int j = 0; j < size; j++) result = (result << 8) | (long)b[i + j];
        Require(result >= 0, "The package contains an invalid 64-bit offset or size.");
        return result;
    }

    static void ReadAt(Stream f, long at, byte[] dest, int start, int size)
    {
        if (f.Position != at) f.Position = at;
        while (size > 0)
        {
            int n = f.Read(dest, start, size);
            if (n < 1) throw new EndOfStreamException("Unexpected end of PKG. Use the complete file.");
            size -= n;
            start += n;
        }
    }

    // PyKG uses AES-CTR with a big-endian 128-bit counter for retail PKGs.
    // Windows provides ECB, so encrypt batches of counter values to form the mask.
    sealed class PackageCipher : IDisposable
    {
        readonly byte[] iv = new byte[16];
        readonly byte[] seed = new byte[64];
        readonly byte[] mask = new byte[Chunk + 16];
        readonly byte[] counters;
        readonly Aes aes;
        readonly ICryptoTransform encrypt;
        readonly SHA1 sha;

        public PackageCipher(byte[] header, bool debug)
        {
            if (debug)
            {
                sha = SHA1.Create();
                for (int i = 0; i < 4; ++i)
                    Buffer.BlockCopy(header, 96 + (i / 2) * 8, seed, i * 8, 8);
            }
            else
            {
                Buffer.BlockCopy(header, 112, iv, 0, 16);
                counters = new byte[Chunk + 16];
                aes = new AesCryptoServiceProvider();
                aes.Mode = CipherMode.ECB;
                aes.Padding = PaddingMode.None;
                aes.Key = PS3Key;
                encrypt = aes.CreateEncryptor();
            }
        }

        void Retail(long block, int span)
        {
            long carry = block;
            for (int j = 15; j >= 0; --j)
            {
                carry += iv[j];
                counters[j] = (byte)(carry & 255);
                carry >>= 8;
            }
            for (int i = 16; i < span; i += 16)
            {
                Buffer.BlockCopy(counters, i - 16, counters, i, 16);
                for (int j = i + 15; j >= i; --j)
                {
                    counters[j] = (byte)((counters[j] + 1) & 255);
                    if (counters[j] != 0) break;
                }
            }
            int batch = encrypt.CanTransformMultipleBlocks ? span : 16;
            for (int i = 0; i < span; i += batch)
            {
                int n = encrypt.TransformBlock(counters, i, batch, mask, i);
                Require(n == batch, "Windows AES returned an incomplete block.");
            }
        }

        void DebugMask(long block, int span)
        {
            for (int i = 0; i < span; i += 16, ++block)
            {
                for (int j = 0; j < 8; j++)
                    seed[63 - j] = (byte)((block >> (8 * j)) & 255);
                byte[] hash = sha.ComputeHash(seed);
                Buffer.BlockCopy(hash, 0, mask, i, 16);
            }
        }

        public void Apply(long relative, byte[] data, int at, int count)
        {
            if (count == 0) return;
            int skip = (int)(relative & 15);
            int span = (skip + count + 15) & ~15;
            if (sha == null) Retail(relative >> 4, span);
            else DebugMask(relative >> 4, span);
            for (int i = 0; i < count; i++)
                data[at + i] ^= mask[skip + i];
        }

        public void Dispose()
        {
            if (encrypt != null) encrypt.Dispose();
            if (aes != null) aes.Dispose();
            if (sha != null) sha.Dispose();
        }
    }

    // Known-answer tests for unaligned offsets above 4 GiB, including IV carry.
    // These strings are test data, never executable code.
    static void CheckCipher(bool debug)
    {
        byte[] header = new byte[HeaderSize];
        for (int i = 0; i < 16; ++i)
        {
            header[96 + i] = (byte)i;
            header[112 + i] = (byte)(i < 8 ? i : 255);
        }
        header[127] = 240;
        string expected = debug
            ? "Qzd6AuzuI4kNtp2lRy624ij38PaEYCdzEdJ4Ol3u4oeJ7FmaSvqi7LmCtzde"
            : "OWQCq4DXq8btGNySWKDX6cyI77WYEWcHRJeQY7iHNf93NP4nelxechjgIjLQ";
        byte[] test = new byte[45];
        using (PackageCipher cipher = new PackageCipher(header, debug))
        {
            cipher.Apply(4294967315L, test, 0, 45);
            Require(Convert.ToBase64String(test) == expected, "Windows crypto self-test failed.");
            cipher.Apply(4294967315L, test, 0, 9);
            cipher.Apply(4294967324L, test, 9, 36);
            foreach (byte x in test) Require(x == 0, "PKG offset self-test failed.");
        }
    }

    sealed class Item
    {
        public string Name;
        public long Offset, Size;
        public bool Folder;
    }

    // All stored paths are relative to a new directory. Reject Windows device
    // names, streams, absolute paths, traversal and ambiguous normalization.
    static readonly Regex Reserved = new Regex(
        @"^(CON|PRN|AUX|NUL|CONIN\$|CONOUT\$|COM[0-9\u00B9\u00B2\u00B3]|LPT[0-9\u00B9\u00B2\u00B3])$",
        RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);

    static string RelativeName(string value, bool folder)
    {
        string name = value.Replace('\\', '/');
        if (folder && (name == "" || name == "." || name == "./")) return null;
        if (name.StartsWith("/", StringComparison.Ordinal))
            throw new InvalidDataException("The PKG contains an absolute path.");
        if (folder) name = name.TrimEnd('/');
        string[] pieces = name.Split('/');
        foreach (string part in pieces)
        {
            Require(part.Length > 0 && part.Length <= 255 && part != "." && part != ".."
                && part.TrimEnd('.', ' ') == part
                && part.IndexOfAny(Path.GetInvalidFileNameChars()) < 0
                && !Reserved.IsMatch(part.Split('.')[0].TrimEnd(' ')),
                "The PKG contains a path that is unsafe or invalid on Windows.");
        }
        return String.Join(Path.DirectorySeparatorChar.ToString(), pieces);
    }

    static void Bounds(long position, long length, long limit)
    {
        Require(position >= 0 && length >= 0 && position <= limit && length <= limit - position,
            "A PKG entry is outside its data area. Check that the file is complete.");
    }

    static List<Item> ReadItems(FileStream f, PackageCipher cipher, int count,
                                long dataStart, long dataLength)
    {
        int tableBytes = count * RecordSize;
        byte[] table = new byte[tableBytes];
        for (int i = 0; i < tableBytes; i += Chunk)
        {
            int n = Math.Min(Chunk, tableBytes - i);
            ReadAt(f, dataStart + i, table, i, n);
            cipher.Apply(i, table, i, n);
        }
        List<Item> items = new List<Item>();
        // Cache adjacent filenames; do not read the whole archive into RAM.
        byte[] names = new byte[Chunk];
        long cacheStart = -1, cacheEnd = -1, totalNames = 0, payload = 0;
        for (int i = 0; i < tableBytes; i += RecordSize)
        {
            long np = Number(table, i, 4);
            long ns = Number(table, i + 4, 4);
            long pos = Number(table, i + 8, 8);
            long size = Number(table, i + 16, 8);
            long flags = Number(table, i + 24, 4);
            bool folder = (flags & 255) == 4;
            Require((flags & 0x70000000L) == 0, "This package uses a non-PS3 entry key.");
            if (ns == 0 && size == 0 && folder) continue;
            Require(ns > 0 && ns <= 4096 && np >= tableBytes, "Invalid PKG filename record.");
            totalNames += ns;
            Require(totalNames <= 128 * MiB, "This package has an unusually large filename table.");
            Bounds(np, ns, dataLength);
            if (np < cacheStart || np + ns > cacheEnd)
            {
                int n = (int)Math.Min((long)Chunk, dataLength - np);
                ReadAt(f, dataStart + np, names, 0, n);
                cipher.Apply(np, names, 0, n);
                cacheStart = np;
                cacheEnd = np + n;
            }
            string raw = StrictUtf8.GetString(names, (int)(np - cacheStart), (int)ns).TrimEnd('\0');
            string name = RelativeName(raw, folder);
            if (name == null) continue;
            Require(!folder || size == 0, "Invalid directory entry in PKG.");
            if (!folder)
            {
                Bounds(pos, size, dataLength);
                Require(size == 0 || pos >= tableBytes, "A file overlaps the package index.");
                Require(size <= dataLength - payload, "Invalid total size of extracted files.");
                payload += size;
            }
            items.Add(new Item { Name = name, Folder = folder, Offset = pos, Size = size });
        }
        Require(items.Count != 0, "This PKG has no extractable entries.");
        return items;
    }

    sealed class Progress
    {
        readonly Stopwatch clock = Stopwatch.StartNew();
        readonly string label;
        readonly long total;
        long next = 0;

        public Progress(string stage, long bytes)
        {
            label = stage;
            total = bytes;
        }

        public void Show(long done, bool last)
        {
            long now = clock.ElapsedMilliseconds;
            if (!last && now < next) return;
            next = now + 300;
            double pct = total == 0 ? (last ? 100 : 0) : 100.0 * done / total;
            Console.Write("\r{0}  {1,6:0.0}%   {2,8:N1} / {3:N1} MiB   ",
                          label, pct, done / (double)MiB, total / (double)MiB);
            if (last) Console.WriteLine();
        }
    }

    // The optional PKG digest covers all bytes except the last 32.
    static void Verify(FileStream f, long endOfData, byte[] buffer)
    {
        if (f.Length - endOfData < 32) return;
        byte[] saved = new byte[20];
        long length = f.Length - 32;
        ReadAt(f, length, saved, 0, saved.Length);
        bool present = false;
        foreach (byte b in saved) if (b != 0) present = true;
        if (!present) return;
        Progress status = new Progress("Checking  ", length);
        using (SHA1 hash = SHA1.Create())
        {
            long at = 0;
            while (at < length)
            {
                int n = (int)Math.Min(length - at, (long)buffer.Length);
                ReadAt(f, at, buffer, 0, n);
                hash.TransformBlock(buffer, 0, n, buffer, 0);
                at += n;
                status.Show(at, false);
            }
            hash.TransformFinalBlock(new byte[0], 0, 0);
            status.Show(at, true);
            byte[] actual = hash.Hash;
            for (int i = 0; i < saved.Length; i++)
                Require(actual[i] == saved[i], "Package checksum mismatch. Check your original PKG.");
        }
    }

    static string Available(string stem)
    {
        string next = stem;
        for (int i = 2; Directory.Exists(next) || File.Exists(next); ++i)
            next = stem + " (" + i + ")";
        return next;
    }

    static void CheckSpace(string parent, long bytes, long biggest)
    {
        string root = Path.GetPathRoot(parent);
        if (root.Length < 2 || root[1] != ':') return;
        DriveInfo drive = new DriveInfo(root);
        if (!drive.IsReady || drive.DriveType == DriveType.Network) return;
        if (bytes > drive.AvailableFreeSpace)
            throw new IOException("Not enough free space. Extraction needs at least "
                + Math.Ceiling(bytes / (double)MiB) + " MiB on " + root);
        if (biggest >= 4294967296L && drive.DriveFormat == "FAT32")
            throw new IOException("A file is too large for FAT32. Put the PKG on NTFS or exFAT.");
    }

    static string WriteItems(FileStream f, PackageCipher cipher, long dataStart,
                             List<Item> items, string parent, string output, byte[] buffer, long total)
    {
        string stage = Path.Combine(parent, "_pkg_" + Guid.NewGuid().ToString("N").Substring(0, 16) + ".partial");
        Require(!Directory.Exists(stage) && !File.Exists(stage), "Temporary path conflict. Try again.");
        Directory.CreateDirectory(stage);
        bool finished = false;
        try
        {
            string prefix = Path.GetFullPath(stage) + Path.DirectorySeparatorChar;
            Progress status = new Progress("Extracting", total);
            long done = 0;
            foreach (Item entry in items)
            {
                string target = Path.GetFullPath(Path.Combine(stage, entry.Name));
                Require(target.StartsWith(prefix, StringComparison.OrdinalIgnoreCase), "Unsafe extraction path.");
                if (entry.Folder)
                {
                    Directory.CreateDirectory(target);
                    continue;
                }
                Directory.CreateDirectory(Path.GetDirectoryName(target));
                using (FileStream dest = new FileStream(target, FileMode.CreateNew, FileAccess.Write, FileShare.None))
                {
                    long written = 0;
                    while (written < entry.Size)
                    {
                        int n = (int)Math.Min((long)buffer.Length, entry.Size - written);
                        long pos = entry.Offset + written;
                        ReadAt(f, dataStart + pos, buffer, 0, n);
                        cipher.Apply(pos, buffer, 0, n);
                        dest.Write(buffer, 0, n);
                        written += n;
                        done += n;
                        status.Show(done, false);
                    }
                }
            }
            status.Show(done, true);
            Require(done == total, "The extracted size did not match the index.");
            Directory.Move(stage, output);
            finished = true;
            return output;
        }
        finally
        {
            if (!finished)
            {
                try { Directory.Delete(stage, true); }
                catch { Console.Error.WriteLine("\nCould not remove the incomplete folder " + stage); }
            }
        }
    }

    static string Extract(string filename)
    {
        string path = Path.GetFullPath(filename);
        Require(String.Equals(Path.GetExtension(path), ".pkg", StringComparison.OrdinalIgnoreCase),
            "Select one complete .pkg file. Join split parts first.");
        string parent = Path.GetDirectoryName(path);
        string stem = Path.GetFileNameWithoutExtension(path).TrimEnd(' ', '.');
        if (stem.Length == 0) stem = "PS3_PKG";
        string output = Available(Path.Combine(parent, stem));
        Console.WriteLine("Input    " + path);
        Console.WriteLine("Output   " + output);
        using (FileStream f = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read))
        {
            byte[] h = new byte[HeaderSize];
            Require(f.Length >= HeaderSize, "This is not a complete PS3 PKG.");
            ReadAt(f, 0, h, 0, h.Length);
            Require(Number(h, 0, 4) == 0x7F504B47L, "Invalid PKG header. Choose the original .pkg file.");
            Require(Number(h, 6, 2) == 1, "Only PS3 packages are supported.");
            long revision = Number(h, 4, 2);
            Require(revision == 0 || revision == 0x8000, "Unknown PS3 package revision.");
            bool debug = revision == 0;
            long count = Number(h, 20, 4);
            long declared = Number(h, 24, 8);
            long start = Number(h, 32, 8);
            long length = Number(h, 40, 8);
            Require(declared == f.Length || declared == 0,
                "PKG size mismatch. Check for missing parts or an incomplete copy.");
            Require(start >= HeaderSize, "Invalid package data offset.");
            Bounds(start, length, f.Length);
            Require(count > 0 && count <= 1000000 && count <= length / RecordSize,
                "Invalid or unsupported PKG item count.");
            Console.WriteLine("Package  PS3 " + (debug ? "Debug / Homebrew" : "Retail"));
            CheckCipher(debug);
            byte[] buffer = new byte[Chunk];
            using (PackageCipher cipher = new PackageCipher(h, debug))
            {
                List<Item> entries = ReadItems(f, cipher, (int)count, start, length);
                long total = 0, biggest = 0;
                int files = 0;
                foreach (Item e in entries)
                {
                    if (!e.Folder)
                    {
                        files++;
                        total += e.Size;
                        biggest = Math.Max(biggest, e.Size);
                    }
                }
                Console.WriteLine("Files    {0:N0}  ({1:N1} MiB)", files, total / (double)MiB);
                CheckSpace(parent, total, biggest);
                Verify(f, start + length, buffer);
                return WriteItems(f, cipher, start, entries, parent, output, buffer, total);
            }
        }
    }

    public static int Run(string input)
    {
        try
        {
            if (String.IsNullOrEmpty(input))
            {
                using (OpenFileDialog picker = new OpenFileDialog())
                {
                    picker.Title = "Choose a PlayStation 3 package";
                    picker.Filter = "PS3 packages (*.pkg)|*.pkg";
                    picker.CheckFileExists = true;
                    picker.RestoreDirectory = true;
                    if (picker.ShowDialog() != DialogResult.OK) return 0;
                    input = picker.FileName;
                }
            }
            string result = Extract(input);
            Console.WriteLine("\nDone. Files saved in " + result);
            try
            {
                string explorer = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.Windows), "explorer.exe");
                Process.Start(new ProcessStartInfo(explorer, "\"" + result + "\"") { UseShellExecute = false });
            }
            catch
            {
                Console.WriteLine("Open the output folder manually. Press Enter to close.");
                Console.ReadLine();
            }
            return 0;
        }
        catch (PathTooLongException)
        {
            Console.Error.WriteLine("\nA path is too long. Try moving the PKG to a short path such as C:\\PKG\\Game.pkg.");
        }
        catch (Exception problem)
        {
            Console.Error.WriteLine("\n" + problem.Message);
        }
        return 1;
    }
}

/*
MIT License

Copyright (c) 2026 Aphelion

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
*/
