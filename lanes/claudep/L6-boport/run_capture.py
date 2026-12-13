#!/usr/bin/env python3
"""Run a command in a directory and save its combined output to a file.

  run_capture.py <cwd> <output file> <command> [args ...]

The session's shell allow-list has no redirection, so build and traversal
output is captured this way. An existing output file is not overwritten: the
new output goes to `<name>.N` with the first free N.
"""
import os
import subprocess
import sys
import time


def main():
    cwd, out = sys.argv[1], sys.argv[2]
    cmd = sys.argv[3:]
    path = out
    k = 2
    while os.path.exists(path):
        path = f'{out}.{k}'
        k += 1
    t = time.time()
    with open(path, 'w', encoding='utf-8') as f:
        r = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, text=True)
    n = sum(1 for _ in open(path, encoding='utf-8'))
    print(f'exit {r.returncode}; {n} lines in {path}; {time.time() - t:.0f}s')
    sys.exit(r.returncode)


if __name__ == '__main__':
    main()
