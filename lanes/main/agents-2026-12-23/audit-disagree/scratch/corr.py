"""The proposed corrections: each old text must occur exactly once in its file. Nothing is written."""
R='/home/other/storage/projects/palace2/projects/logic-unity/';A='lanes/main/agents-2026-12-23/'
C=[
('ROADMAP.md',"**Two such levels with the same κ need not be comparable:** if U","**Two small levels with the same κ need not be comparable** (nothing is said on definable elements here)**:** if U"),
('ROADMAP.md',"y ∉ U (`disagree_measure`), so agreement needs both lengths at least κ⁺ (`DisagreeMixed`).","y ∉ U (`disagree_measure`; L_d[U] is a small level too, so κ and d do not determine the measure), so in `AgreeFromPlus` it is not enough that one length is at least κ⁺ (`DisagreeMixed`); whether some bound below κ⁺ would do for both lengths is not examined."),
('ROADMAP.md',"no list in L[U] of κ sets of U decides U (`disagree_list`)","for each list in L[U] of κ sets of U there is a small level at κ that has all of them as large sets and still disagrees with U (`disagree_list`)"),
('ROADMAP.md',"For δ < κ⁺, so for the structures of `exists_level_card`, uniqueness is open.","For δ < κ⁺ uniqueness fails for some ample δ, also with well-founded iterates, if κ has a normal measure on all subsets (`disagree_measure`); without this hypothesis, so for the structures of `exists_level_card`, it is open."),
('ROADMAP.md',"that κ and δ determine the measure for small δ;","whether κ and δ determine the measure for small δ when κ has no normal measure on all its subsets (if it has one, they do not for some δ < κ⁺, `disagree_measure`);"),
('ROADMAP.md',"uniqueness of the measure for one κ when V is normal only at some δ < κ⁺. From κ⁺ on","for which δ < κ⁺ the measure is unique for one κ, when V is normal only at δ (it is not for all δ, `disagree_measure`). From κ⁺ on"),
(A+'disagree-plain/NOTE.md',"- So the border for \"both lengths large enough\" is exactly κ⁺: |d|, |d'| = |κ| is not enough, d, d' ≥ κ⁺ is.","- So |d|, |d'| = |κ| is not enough, and d, d' ≥ κ⁺ is. Whether, for a given κ, some bound below κ⁺ is enough for both lengths is not examined."),
(A+'disagree-mixed/NOTE.md',"So in `AgreeFromPlus` both lengths must be at least κ⁺.","So in `AgreeFromPlus` it is not enough that one length is at least κ⁺."),
(A+'disagree-mixed/NOTE.md',"- `exists_lim`: for almost all ξ let a small level L_{d ξ}[W ξ] at ξ be given.","- `exists_lim`: for almost all ξ let a small level L_{d ξ}[W ξ] at ξ be given, with the additional condition `LongC` (so d ξ is a limit of ordinals e > ξ with ω^e = e; the levels of `levels_disagree_ae` have it, and the limit has it again)."),
(A+'disagree-mixed/NOTE.md',"So agreement needs both lengths at least κ⁺ (`DisagreeMixed`).","So it is not enough for agreement that one length is at least κ⁺ (`DisagreeMixed`)."),
('lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitMixLev.lean',"there is given a small level L_{d ξ}[W ξ] at ξ. Then","there is given a small level L_{d ξ}[W ξ] at ξ with `LongC ξ (d ξ)`, so that d ξ is a limit of ordinals e > ξ with ω^e = e. Then"),
]
bad=0
for f,o,n in C:
    k=open(R+f).read().count(o);bad+=k!=1
    print(k,f.split('/')[-2:] ,o[:70])
print(len(C),'corrections,',bad,'not exactly once')
