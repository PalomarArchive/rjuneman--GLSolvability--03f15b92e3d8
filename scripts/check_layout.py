#!/usr/bin/env python3
"""Check the layout of the Lean files (notes/BLUEPRINT.md, Decision 10).

Every `.lean` file in the repository (tracked, or untracked and not ignored; `lakefile.lean`
excepted) must open with `module`: only blank lines, plain block comments `/- ... -/` (the
copyright header) and `--` comments may come before it, never a docstring `/-!` or `/--`. Every
file must have fewer than 10,000 lines, and `Challenge.lean` fewer than 1,000 lines and less than
100 KiB. Exits with status 1 and lists the problems if any check fails.
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAX_LINES = 10_000
CHALLENGE_MAX_LINES = 1_000
CHALLENGE_MAX_BYTES = 100 * 1024


def lean_files():
    out = subprocess.run(
        ['git', 'ls-files', '--cached', '--others', '--exclude-standard', '*.lean'],
        capture_output=True, text=True, cwd=ROOT, check=True).stdout.split()
    return sorted(set(f for f in out if os.path.basename(f) != 'lakefile.lean'))


def line_count(text):
    return text.count('\n') + (0 if text.endswith('\n') or not text else 1)


def header_problem(lines):
    """Return `None` if the first command is `module`, preceded only by comments."""
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if s == '' or s.startswith('--'):
            i += 1
        elif s.startswith('/-!') or s.startswith('/--'):
            return f'{i + 1}: docstring before `module`'
        elif s.startswith('/-'):
            while i < len(lines) and not lines[i].rstrip().endswith('-/'):
                i += 1
            i += 1
        elif s == 'module' or s.startswith('module ') or s.startswith('module--'):
            return None
        else:
            return f'{i + 1}: first command is not `module`: {s[:40]}'
    return 'no `module` line'


def main():
    problems = []
    files = lean_files()
    longest = (0, '')
    for f in files:
        with open(os.path.join(ROOT, f), encoding='utf-8') as h:
            text = h.read()
        n = line_count(text)
        longest = max(longest, (n, f))
        if n >= MAX_LINES:
            problems.append(f'{f}: {n} lines (limit {MAX_LINES - 1})')
        p = header_problem(text.split('\n'))
        if p:
            problems.append(f'{f}:{p}')
    challenge = os.path.join(ROOT, 'Challenge.lean')
    with open(challenge, encoding='utf-8') as h:
        cl = line_count(h.read())
    cb = os.path.getsize(challenge)
    if cl >= CHALLENGE_MAX_LINES or cb >= CHALLENGE_MAX_BYTES:
        problems.append(f'Challenge.lean: {cl} lines, {cb} bytes (limits {CHALLENGE_MAX_LINES} '
                        f'lines, {CHALLENGE_MAX_BYTES} bytes)')
    print(f'{len(files)} .lean files; longest {longest[1]} ({longest[0]} lines); '
          f'Challenge.lean {cl} lines, {cb} bytes')
    for p in problems:
        print(f'::error::{p}')
    if problems:
        sys.exit(1)
    print('OK: every .lean file starts with `module`, and the size limits hold')


if __name__ == '__main__':
    main()
