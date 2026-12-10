"""Emit the eight binary-word derivations for the two additional coefficient signs.

Run from the repository root with -B. Output goes to stdout. Every rule position
and endpoint is checked again by runDerivation in the generated Lean module.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tracks/C-collatz/code"))
from rewriting import RULES

NAMES = "fR tR f0 f1 f2 t0 t1 t2 l0 l1 l2".split()
GROUPS = [
    ("A", 209, 59, [True, True, False, True]),
    ("B", 155, 63, [False, False, False, True]),
]


def bits(n):
    return bin(n)[3:].translate(str.maketrans("01", "ft"))


def derive(start, end):
    path = []
    word = start
    seen = set()
    while word != end:
        if word in seen:
            raise ValueError((start, end, word))
        seen.add(word)
        for i in (*range(2, 11), 0, 1):
            lhs, rhs = RULES[i]
            j = word.find(lhs)
            if j >= 0:
                path.append((NAMES[i], j))
                word = word[:j] + rhs + word[j+len(lhs):]
                break
        else:
            raise ValueError((start, end, word))
    return path


def emit_group(group, a, b, directions):
    for side, n in [('x', a), ('y', b)]:
        symbols = ", ".join(['.'+c for c in bits(n)] + ['.rmark'])
        print(f"def {side}{group} : List Sym := [{symbols}]")
    for k, forward in enumerate(directions):
        x, y = (a, b) if forward else (b, a)
        start, end = ['<'+'f'*k+bits(n)+'>' for n in (x, y)]
        path = derive(start, end)
        label = group + str(k)
        print(f"\ndef path{label} : List (Rule × ℕ) := [")
        entries = [f"(.{name}, {j})" for name, j in path]
        for i in range(0, len(entries), 8):
            print("  "+", ".join(entries[i:i+8])+("," if i+8 < len(entries) else "]"))
        left, right = ("x", "y") if forward else ("y", "x")
        print(f"theorem run{label} : runDerivation path{label} (frame {k} {left}{group}) = "
              f"some (frame {k} {right}{group}) := by decide")
        if k == 3:
            print(f"def pos{group} : Rule → ℕ")
            for rule in NAMES:
                j = next(j for name, j in path if name == rule)
                print(f"  | .{rule} => {j}")
            print(f"theorem mem{group} (r : Rule) : (r, pos{group} r) ∈ path{label} := "
                  "by cases r <;> decide")


if __name__ == "__main__":
    print("import LogicUnity.TrackC.ProofsDim2Real\n")
    print("namespace LogicUnity.Lanes.AstraC\n\nopen LogicUnity.TrackC")
    print("\nset_option maxRecDepth 100000\n")
    print("def repeatF : ℕ → List Sym → List Sym\n"
          "  | 0, w => w\n  | k+1, w => .f :: repeatF k w\n")
    print("def frame (k : ℕ) (w : List Sym) : List Sym := .lmark :: repeatF k w\n")
    for group in GROUPS:
        emit_group(*group)
    print("\nend LogicUnity.Lanes.AstraC\n")
    for group, *_ in GROUPS:
        for name in [*(f"run{group}{k}" for k in range(4)), f"mem{group}"]:
            print(f"#print axioms LogicUnity.Lanes.AstraC.{name}")
