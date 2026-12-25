import re
p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/stage-3/EXPOSITION.md'
s=open(p).read()
R=[
("`RoadCrossRootMainPlainMeas.lean` and `RoadCrossRootMainPlainMore.lean` import only mathlib.",
 "`RoadCrossRootMainPlainMeas.lean`, `RoadCrossRootMainPlainMore.lean` and, for J-levels and measurable cardinals, `RoadCrossRootMainPlainJ.lean` import nothing but mathlib and each other."),
("A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]; if there is one, κ is a measurable cardinal *(known)*.",
 "A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]. An ordinal κ has one if and only if κ is a measurable cardinal: uncountable, with a nonprincipal ultrafilter closed under intersections of fewer than κ sets [`measurable_iff`†]."),
("The theorem has two more clauses that sound like news and are not: that no normal measure on all subsets of κ exists, and that countably many sets of V have empty intersection. Both hold for every countable κ > 0 [`no_normal_countable`, `tails_countable`].",
 "The theorem has two more clauses, but both hold for every countable κ > 0: no normal measure on all subsets of κ exists, and countably many sets of V have empty intersection [`no_normal_countable`, `tails_countable`]."),
("Among countable levels with these properties (names from finitely many parameters are allowed) and with maps into the iterates that preserve all formulas, κ determines the level [`countable_unique`†]. The hypothesis on the maps is needed in the proof and does not hold for all levels with definable elements [`no_unif_level`†].",
 "Among countable levels with these properties (names from finitely many parameters are allowed) in which Łoś's theorem holds for all formulas, κ determines the level [`countable_unique`]. The maps into the iterates then preserve all formulas. This hypothesis is used in the proof, and it does not hold for all levels with definable elements [`no_unif_level`]."),
("The restrictions look artificial. For example, a pattern with powers must contain ω, ω^ω and ω^(ω^ω), and without the last a least copy can be missing [`omega_needed`].",
 "The restrictions look artificial: a pattern with powers must contain ω, ω^ω and ω^(ω^ω), and without the last a least copy can be missing [`omega_needed`]."),
("as soon as a pattern contains a power, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`†]. Without a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`†].",
 "as soon as a pattern contains a power x^m of a letter by a mark, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`]. Without such a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`]."),
("and they pass the test [`pcl_rep`†, `pcl_passes`†].",
 "and they pass the test [`pcl_rep`, `pcl_passes`]. That only shifts remain is due to the relation \"x is ω or a seed\". With \"x = ω\" in its place, and no closure under powers, the test is passed too [`frl_passes`†], but for a larger class of maps: κᵢ may go to any κⱼ^(ω^β) with β < ω^ω, where j increases with i [`move_iff`†]. The least copies then contain no seeds [`frl_seedless`†], so these patterns do not see the measure."),
("**This measures the notation, and it is low.** It says nothing about the measure, about well-founded iterates in section 1, or about how hard the theorems on least copies are.",
 "**This measures the notation, and it is low.** It says nothing about the measure or about well-founded iterates in section 1. The theorems on closed sets are weaker still (section 3)."),
("1. **Strength bounds from both sides**, for the theorems and not only for the names.",
 "1. **Strength**, for the theorems and not only for the names. For closed sets with sums it is settled by hand, and there is none: representation, occurrence, least copies, their comparison and recovery are provable in RCA₀ *(hand; the finite cores in Lean, for example [`core_real`†, `core_least`†])*. No part needs a well-order [`every_order`†, `good_order`†]. More is needed only for statements outside the test, for all countable well-orders X: ACA₀ for one function that gives the least copies of all patterns, if X is given by its order relation alone; BΣ⁰₂ for minimal elements in all sets of copies of one pattern *(hand)*. The other calculi were not examined."),
("whether κ determines a countable level in which every element is definable, without the hypothesis on the maps;",
 "whether κ determines a countable level in which every element is definable, without the hypothesis on Łoś's theorem;"),
("The literature mostly uses the levels J_α[U]; that they agree with L_α[U] at the δ used here is known but not checked *(hand)*.",
 "The literature mostly uses the levels J_α[U], closed under the functions rudimentary in U. If ω^δ = δ, then J_δ[U] = L_δ[U] [`levels_agree`†], so uniqueness from κ⁺ and condensation hold for them in the same words [`one_measure_J`†, `condensation_J`†]; right after such a δ the two can differ [`levels_differ`†]. Fine structure is not treated."),
]
for a,b in R:
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
for n in "levels_disagree not_initial small_level_exact truth_mem truth_not".split():
    assert s.count(f'`{n}`†')==1,n; s=s.replace(f'`{n}`†',f'`{n}`')
open(p,'w').write(s)
print(len(s.split()),len(s))
print(sorted(set(re.findall(r'`([^`]*)`†',s))))
