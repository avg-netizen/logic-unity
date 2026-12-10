"""Emit the four selected binary path certificates. Requires the repository's binary_paths.py."""
from prefix_geometry import bits, derive, NAMES


def letters(s):
    return "[" + ", ".join("." + ch for ch in s) + "]"


def generate():
    print("import LogicUnity.TrackC.ProofsReal\n\nnamespace LogicUnity.Lanes.AstraC2\n\nopen LogicUnity.TrackC\n")
    print("set_option maxRecDepth 100000\n")
    print("def withTail (p : List Sym) (long : Bool) : List Sym :=\n"
          "  [.lmark] ++ p ++ (if long then [.t, .t, .rmark] else [.rmark])\n")
    for p, long in [(40,True),(41,False),(44,True),(62,False)]:
        x,y=(4*p+3,p) if long else (p,4*p+3)
        path=derive("<"+bits(x)+">","<"+bits(y)+">")
        print(f"def prefix{p} : List Sym := {letters(bits(p))}")
        print(f"def route{p} : List (Rule × ℕ) := [")
        entries=[f"(.{r}, {j})" for r,j in path]
        for i in range(0,len(entries),8):
            print("  "+", ".join(entries[i:i+8])+("," if i+8 < len(entries) else "]"))
        print(f"theorem run{p} : runDerivation route{p} (withTail prefix{p} {str(long).lower()}) =")
        print(f"    some (withTail prefix{p} {str(not long).lower()}) := by decide\n")
        if p == 62:
            print("def position62 : Rule → ℕ")
            for r in NAMES:
                print(f"  | .{r} => {next(j for s,j in path if s == r)}")
            print("theorem uses62 (r : Rule) : (r, position62 r) ∈ route62 := by cases r <;> decide\n")
    print("end LogicUnity.Lanes.AstraC2\n")
    for decl in ("run40","run41","run44","run62","uses62"):
        print("#print axioms LogicUnity.Lanes.AstraC2."+decl)


if __name__ == "__main__":
    generate()
