p='../NOTE.md'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("Date 2026-12-23. Modules","Date 2026-12-23, finished 24 December. Modules")
r("Ctt{Def,Tab,Trick,Zero}.lean`, namespace","Ctt{Def,Tab,Trick,Zero,Named}.lean`, namespace")
r("is met by the levels of movers: some copy","is met by the levels of movers and by the new level with a named map (`named-mover`): some copy")
r("The rule I propose: all relations that are not maps, also those defined from maps.","The rule I propose: everything a pattern says that is not about a map, also constants and relations defined from maps. A constant is easily overlooked: the patterns of `named-mover` also say that the first point is 0, and `mrp` does not, so the part without the map is not `mrp` there (I first took `mrp`).")
r("For `nam`, `named-mover` and `closure-fixed` only a criterion is given.","`nam` and `named-mover` with the rule h = id by hand only; `closure-fixed` had no result to test when I finished.")
r("| `order`, `clos`, `decomp`, `fin` | none |","""| `named-mover` (`nmv b h`), h not the identity | `still`: `mrp` with first point 0 | yes, along every α > ω^ω | yes, along every α > ω^ω | [Lean] `nmv_news`, `still_named` |
| `named-mover`, h the identity, map ξ ↦ β + ξ, β > 0 | `still` | yes, along ω^ω | no, in no world | [hand] |
| `order`, `clos`, `decomp`, `fin` | none |""")
i=s.index("**Levels of other lanes.**"); j=s.index("## 3. The cheat")
s=s[:i]+"""**Levels of other lanes.**
- `named-mover` (committed `ea45203`): one map for all worlds, ω^a + ω^c + … ↦ β + ω^(h a) + ω^(h c) + …, exponents from ω on fixed. If h is not the identity, the pattern 0, 1, ω, …, ω^n with "the map fixes the last point" has its least copy beyond ω^ω, where nothing has a name without the map (`nmv_news`). So ξ ↦ ω·ξ gives ω^ω a name. The level passes the five parts iff h is computable (`nmv_passes_iff`, there). **It meets both conditions, but what the map tells is the function h, which was put in by hand.** The conditions do not see this difference.
- `nam` (the map belongs to the world): with z ↦ z + 1 along ω^ω condition 1 holds over `mrp`, since all steps can be taken one exponent higher, and then z + 1 is not the next point of the pattern [hand]. But `nam` does not pass (`nam_not_passes`).
- `closure-fixed`: L₀ is the calculus with its relations and without maps. If its patterns contain no maps, it is judged by itself, like `mrp`.
- For any level over `mrp` there is an exact criterion: along α the points with a name in `mrp` are exactly those below ω^ω (`mrp_named`), so condition 2 holds iff a point from ω^ω on has a name (`news_mrp`) [Lean].

"""+s[j:]
r("at most ω^ω for `closedMovers` (from `least_copy`), the","at most ω^ω for `closedMovers` (from `least_copy`), more than ω^ω for `named-mover` with h not the identity along long α, the")
r("All relations that are not maps belong to it, also those defined from maps.","Everything its patterns say that is not about a map belongs to it, also constants and relations defined from maps.")
r("- Stage 0, `order`, `clos`, `decomp`, `fin`: no change","- `named-mover` with h not the identity: meets the condition along every α > ω^ω. Whether a map with a rule chosen by hand is the kind of map that is meant stays a judgement, and the rest of decision 7 is for its own lane to report.\n- Stage 0, `order`, `clos`, `decomp`, `fin`: no change")
r("- The condition can be met by a trivial level (`blk`). It catches","- The condition can be met by a trivial level (`blk`), and by a map whose rule is chosen by hand (`named-mover`). It catches")
r("Official build of the four modules: exit 0, 6939 jobs","Official build of the five modules: exit 0, 6953 jobs")
r("Axioms: 90 declarations","Axioms: 94 declarations"); r("all four modules, exit 0 (`scratch/kernel2.log`)","all five modules, exit 0 (`scratch/kernel2.log`, `kernel3.log`)")
r("`mmp` fails it, the levels of movers meet it, and a trivial level can meet it too","`mmp` fails it, the levels of movers and `named-mover` (rule not the identity, along α > ω^ω) meet it, and a trivial level can meet it too")
r("The conditions do not measure content:","`nmv b h` with h not the identity meets both along every α > ω^ω, over `mrp` with first point 0 (`nmv_news`). The conditions do not measure content:")
r("name the part without maps for `named-mover` and `closure-fixed` when they report, and test them with `Own` and `news_mrp`","test `closure-fixed` when it reports")
open(p,'w').write(s)
