# prepP.py (ours; run inside the sandbox, no network): writes the import closure of the wanted modules of
# laver-table-results/first-row-unprovability to src/. The changes to Goucher's files are those of the project's own controlled_sources.py.
import re, sys
from pathlib import Path
H = Path("laver/first-row-unprovability/lean"); A = Path("laver/laver_table_lower_bounds/lean"); G = Path("goucher"); M = Path(".lake/packages/mathlib")
sys.path.insert(0, str(H)); sys.dont_write_bytecode = True
from controlled_sources import refine_source
IMP = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
SM = {"Mathlib.Algebra.Group.ModEq", "Mathlib.Data.Nat.ChineseRemainder", "Mathlib.Data.Nat.GCD.BigOperators", "Mathlib.Data.Nat.ModEq", "Mathlib.Logic.Godel.GodelBetaFunction"}
rel = lambda n: Path(*n.split(".")).with_suffix(".lean")
def load(n):
    r = rel(n)
    if n.startswith("Z2BM4."): return refine_source(H, n, (G / r).read_text(encoding="utf-8"))
    if n.startswith("SearchMath."):
        s = n.replace("SearchMath.", "Mathlib.", 1); assert s in SM
        return IMP.sub(lambda m: m[0].replace("Mathlib.", "SearchMath.", 1) if m[1] in SM else m[0], (M / rel(s)).read_text(encoding="utf-8"))
    if n.startswith(("AtlasBMS.", "LaverLowerBounds.")):
        p = A / (Path("YesMetaZFC", *r.parts[1:]) if n.startswith("AtlasBMS.") else r)
        return p.read_text(encoding="utf-8").replace("YesMetaZFC", "AtlasBMS")
    return (H / r).read_text(encoding="utf-8") if (H / r).is_file() else None
seen, ext, todo = set(), set(), sys.argv[2:]
while todo:
    n = todo.pop()
    if n in seen or n in ext: continue
    c = load(n)
    if c is None:
        assert n.split(".")[0] in ("Mathlib", "Init", "Lean", "Std"), n
        ext.add(n); continue
    seen.add(n); p = Path(sys.argv[1]) / rel(n); p.parent.mkdir(parents=True, exist_ok=True); p.write_text(c, encoding="utf-8"); todo += IMP.findall(c)
miss = [m for m in ext if m.startswith("Mathlib.") and not (M / ".lake/build/lib/lean" / rel(m).with_suffix(".olean")).is_file()]
print(len(seen), "modules; Mathlib modules used:", sorted(ext)); print("missing compiled:", miss)
