from mk import *
s=rd('StageAdd')
b=s[s.index('section Maps'):s.index('end Stg\n')]
import re
def sub(b):
    b=re.sub(r"SIter\.(mem|big|cl) (hE'?) ", r"\1 \2.lims ", b)
    b=re.sub(r"\bLg (hE'?) ", r"Lg \1.lims ", b)
    b=re.sub(r"\bexists_cl hE'? H'?", "exists_cl", b)
    b=b.replace('(cl_eq hE H)','cl_eq')
    for x,y in [('siterS (ampI hE H I) (norI hE H I) J','dS S.omc.lims S.nor J'),
      ('levS (OI hE H I) (VI hE H I)','levS S.B S.V'),
      ('kapL (cI hE H I) (VI hE H I) (ampI hE H I)',"Cld.kp S.V S.b"),
      ('(col hE H I)','S.i'),('col hE H I','S.i'),
      ('ampI hE H I','S.omc'),('norI hE H I','S.nor'),
      (' [WellFoundedLT (OI hE H I)]',' (S : Stg hE H I)'),
      ("variable (hE : Ample (typeLT A))","variable (hE : Omc (typeLT A))"),
      ('siter_succ','iter_succ'),('siter_isIter','iter_isIter'),('iterOf_iff','iter_iff'),
      ('siterS hE H','dS hE.lims H'),('SIter.',''),('SIter hE H','DIter hE.lims H'),
      ('kapL c V hE','Cld.kp V c')]:
        b=b.replace(x,y)
    return b
b=sub(b)
i=b.index('theorem map_congr'); 
b=b.replace('/-- The map depends on the function only. -/','''theorem map_id (x : DIter hE.lims H I) : map hE H (strictMono_id : StrictMono (id : I → I)) x = x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl
theorem map_comp {σ : I → J} {τ : J → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (x : DIter hE.lims H I) :
    map hE H hτ (map hE H hσ x) = map hE H (hτ.comp hσ) x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl

/-- The map depends on the function only. -/''')
b=b.replace('tailD hE H I W','tailD hE H I S W').replace('tail_isIter hE H I (','tail_isIter hE H I S (').replace('stage_add hE H I J','stage_add hE H I S J').replace('col_symm_kap]','col_symm_kap hE H I S]')
b=b.replace('rw [← col_kap]; exact S.i.e.symm_apply_apply _','rw [← S.kap]; exact S.i.e.symm_apply_apply _')
import re
a=b.index('/-- J is the part of J ∪'); e=b.index('/-- **Addition.**')
b=b[:a]+b[e:]
b=b.replace('/-! ### The tail of an iteration -/','''/-! ### Stages -/

/-- **The stage M_I as a level**: an isomorphism of M_I and (L_δ'[V'], ∈, V') that takes the image of κ to κ'. Here δ' is the order type of B and κ' the place of b. -/
structure Stg {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] where
  B : Type u
  [lo : LinearOrder B]
  [wo : WellFoundedLT B]
  b : B
  V : Set ZFSet.{u}
  omc : Omc (typeLT B)
  le : typeLT A ≤ typeLT B
  nor : NormalAt V (place b) (typeLT B)
  inn : V ⊆ Lev V (typeLT B)
  i : Iso (dS hE.lims H I) (levS B V)
  kap : i.e (kap hE H I) = Cld.kp V b

attribute [instance] Stg.lo Stg.wo

/-- **Each well-founded M_I is a stage.** -/
theorem exists_stage {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] (wf : WellFounded (mem hE.lims H I)) : Nonempty (Stg hE H I) := by
  obtain ⟨δ', κ', V', e, h1, h2, h3, h8, h4, h5, h6, h7⟩ := iterate_map hE H I wf
  obtain ⟨B, _, _, rfl⟩ : ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B), typeLT B = δ' := ⟨δ'.ToType, inferInstance, inferInstance, type_toType δ'⟩
  obtain ⟨b, rfl⟩ := place_onto h3
  exact ⟨⟨B, b, V', h1, h2, h4, h8, ⟨e, h5, h6⟩, Subtype.ext h7⟩⟩

/-! ### The tail of an iteration -/''')
doc='''import CldStep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# Stages of stages, for ω·δ = δ

`Stg hE H I`: the well-founded iterate M_I of (L_δ[V], ∈, V) along I, as a level (L_δ'[V'], ∈, V') with ω·δ' = δ' (`exists_stage`).

`stage_add`: **for a well-order J the iterate of the stage along J is isomorphic to the iterate of (L_δ[V], ∈, V) along I + J.** `iterOf_add`: the same for iterated ultrapowers.
`stage_theta`: so for |I| < θ the stage and (L_δ[V], ∈, V) have the same iterated ultrapowers of length θ; `stage_compare`: the comparison of two stages.
The proofs are those of `CoitStageAdd` and `CoitStageComp`; the only thing that is used about the stage is that it is a level with a normal measure.
-/

'''
s=rd('StageComp')
t=s[s.index('section Theta'):s.index('/-! ### One κ -/')]
t=sub(t)
def fx(t):
    return (t.replace('IterOf (Cld.kp V c)','IterOf (S₀ := levS A V) (Cld.kp V c)').replace('IterOf (Cld.kp S.V S.b)','IterOf (S₀ := levS S.B S.V) (Cld.kp S.V S.b)')
     .replace('IterOf (kapL (cI hE\' H\' I\') (VI hE\' H\' I\') (ampI hE\' H\' I\'))',"IterOf (S₀ := levS S'.B S'.V) (Cld.kp S'.V S'.b)")
     .replace('Ample','Omc').replace("[WellFoundedLT (OI hE' H' I')]","(S' : Stg hE' H' I')")
     .replace('stage_theta hE H I h','stage_theta hE H I S h').replace("stage_theta hE' H' I' h","stage_theta hE' H' I' S' h").replace('iterOf_add hE H I (','iterOf_add hE H I S (')
     .replace('∃ E : Ordinal.{u}, Omc E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ Nonempty','∃ E : Ordinal.{u}, Omc E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ NormalAt (clubZ θ) θ.ord E ∧ Nonempty')
     .replace('iterated_ultrapower hE H r h hA','ultrapower_theta hE H r h hA').replace("iterated_compare hE H hE' H' r h","compare_theta hE H r h hE' H'"))
t=fx(t).replace('include H in','include hE H in'); b=fx(b)
H3=HEAD.replace('open Rel Cert','open MainCoit (Stage clubs ClubIn)\nopen Rel Str Cert\nopen MainCoitPart.Stg (il ir sm il_mono ir_mono sm_mono sum_cases sm_comp tp tp_mono tp_onto theta_absorb)')
if __name__=='__main__': open('CldStage.lean','w').write(doc+H3+b+t+TAIL)
