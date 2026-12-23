# Large working files from 22 and 23 December 2026

These archives preserve the large search tables, indices and compiler logs from the two days of agent work. The logs include intermediate runs and failures. Use the accompanying lane notes and final verification records to identify the results.

[files.tsv](files.tsv) lists the original repository path, archive, uncompressed byte count and SHA-256 digest of each file. The original working files can coexist with these archives. The two dated agent directories ignore only the listed copies and local compiled executables. The scripts, C++ sources, Lean drafts, smaller data and notes remain in their original directories.

| Archive | Files | Original bytes | Compressed bytes |
| --- | ---: | ---: | ---: |
| build-logs.tar.zst | 203 | 610,176,113 | 4,731,942 |
| data-census.tar.zst | 30 | 505,605,179 | 26,724,378 |
| data-class-closure.tar.zst | 2 | 3,981,768 | 254,679 |
| data-class-map.tar.zst | 3 | 6,028,864 | 191,527 |
| data-library-map.tar.zst | 3 | 47,139,224 | 5,219,369 |
| data-recheck.tar.zst | 16 | 182,794,098 | 3,346,877 |
| data-short-in-ordz.tar.zst | 14 | 458,286,395 | 26,286,461 |
| data-stages.tar.zst | 1 | 104,078,383 | 10,498,734 |

## Verify and extract

Run from the repository root with GNU tar, zstd and sha256sum. Extraction uses an empty directory and leaves the working tree untouched.

~~~sh
archive_dir=lanes/main/outputs-2026-12-23
sha256sum --check "$archive_dir/SHA256SUMS"
output=$(mktemp -d)
for archive in "$archive_dir"/*.tar.zst
do
  tar --zstd --extract --file "$archive" --directory "$output"
done
awk -F '\t' 'NR > 1 {print $4 "  " $1}' "$archive_dir/files.tsv" |
  (cd "$output" && sha256sum --check --quiet)
printf 'Verified files in %s\n' "$output"
~~~
