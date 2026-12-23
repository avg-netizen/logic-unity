import LogicUnity.CrossRepo.RoadCrossRootMixJoint

/-!
# CROSS-ROOT: a mixed row, checked by the kernel

A stage-0 step, a stage-1 step and a stage-0 step again, closed over the seed. The row has a
description, so it is a target of the clause `mixC`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open Calc.Gen (MixIn mixC mixC_sound mixC_settles MRow MW Wrd)

def at0 (e : Wrd) : MW := .at 0 seedS seedS e
def at1 : MW := .at 1 seedS seedS .one

def mixE : MRow := ⟨.cls,seedS,1,seedS,seedS,.cat (at0 .one) (.cat at1 (at0 (.cap .one)))⟩

/-- The same closing with the smaller steps removed. -/
def mixE' : MRow := ⟨.cls,seedS,1,seedS,seedS,at1⟩

theorem mixE_desc : mixE.desc.isSome = true := by decide +kernel

/-- The smaller steps do not change the rank. -/
theorem mixE_same : (mixE.desc.bind fun D => mixE'.desc.map fun E => Calc.Gen.cmpG D E) = some .eq := by
  decide +kernel

/-- A closing over a word that contains a closing over two different smaller steps. -/
def mixN : MRow := ⟨.cls,seedS,2,seedS,seedS,
  .cat (.cap 1 seedS seedS (.cat at1 (at0 .one))) (.at 2 seedS seedS .one)⟩

theorem mixN_desc : mixN.desc.isSome = true := by decide +kernel

theorem mixE_target : ∃ x, Target (stem ++ mixE.rows) x ∧ HasRankRaw (stem ++ mixE'.rows) x ∧
    JointInput WideM (stem ++ mixE.rows) := by
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp mixE_desc
  have r := mixE.reads h
  have c := mixE_same
  rw [h,Option.bind_some] at c
  obtain ⟨D',h',c⟩ := Option.map_eq_some_iff.mp c
  have r' := mixE'.reads h'
  have q := Calc.Gen.cmpG_spec r.ok r'.ok
  rw [c] at q
  have q : D.rank = D'.rank := q
  have m : MixIn (stem ++ mixE.rows) := ⟨mixE,rfl,mixE_desc⟩
  obtain ⟨N,t⟩ := mixC_settles m
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (t N le_rfl)
  obtain ⟨x,rx,d⟩ := mixC_sound e
  have v : Valid (stem ++ mixE.rows) := r.block.root.valid
  exact ⟨x,⟨v,rx,denotesE_lt epsilon_jump d⟩,hasRankRaw_unique r.block.rank rx ▸ q ▸ r'.block.rank,
    .extra v (.inr m)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
