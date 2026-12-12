import LogicUnity.CrossRepo.WideWarmReread
import LogicUnity.CrossRepo.WideBareX

/-! A reactivated singleton runs without an outer E
and reaches a new bare head with a shorter read band. -/
namespace LogicUnity.CrossRepo.WideRereadStep

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideLastWarmClone WideWarmReread
open LogicUnity.CrossRepo.WidePackedLocal WidePackedWord WidePackedX WidePackedChildStep
open LogicUnity.CrossRepo.WidePackedWarmStep WideBareBandBuild WideBareX
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace WideRenewedBottom
open LogicUnity.CrossRepo.WideXDrain WideHeadHistory

def ReadTail.asCold {P : Pat} {k : ℕ} {H : WarmHeadExit P k} (R : ReadTail H) :
    ColdWord ((R.prefixRows++R.window)++[nodeRow R.owner (R.owner+R.window.length)]) k (H.depth+1) where
  older := R.prefixRows
  window := R.window
  u := H.head.anchor
  v := H.head.site
  owner := R.owner
  start := R.owner+R.window.length
  packed := R.packing
  base_in_older := R.baseIn
  owner_at := R.boundary
  start_at := rfl
  bounded := by
    intro r hr z hz
    have h := (Packed.guard R.packing).names r hr z hz
    rw [R.packing.length_eq,←Nat.add_assoc]
    exact h.2
  stableOlder := R.stable
  localWindow := packed_local R.packing R.boundary
  shape := rfl

def ReadTail.asOpened {P : Pat} {k : ℕ} {H : WarmHeadExit P k} (R : ReadTail H) :
    Opened (ReadTail.asCold R) where
  older := R.prefixRows
  window := R.window
  owner := R.owner
  older_at := R.boundary
  stable := R.stable
  earlier := ⟨[],by simp [ReadTail.asCold]⟩
  packed := R.packing

theorem shorter_bare {P : Pat} {k r : ℕ} (H : WarmHeadExit P k) (even : k=2*r) :
    ∃ (Q : Pat) (G : HeadExit Q),G.band.rows.length<H.head.band.rows.length ∧
      (∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw Q α) := by
  let R := translate H
  let S := ReadTail.asOpened R
  have single : S.packed.word=[]++[0] := R.single
  obtain ⟨C,T,read,baseOld,_,word,_,run,_,hu,hv,hp,pre⟩ := WidePackedWarmStep.Opened.warm_step S [] r even single
  let G := from_warm S T R.band hu hv hp pre
  have e : S.pattern=H.head.read := R.shape.symm
  have length : G.band.rows.length=R.owner-(H.head.site+2) := by
    have n : C.v+2+G.band.rows.length=C.parent := G.band.endAt
    change C.v=H.head.site at hv
    change C.parent=R.owner at hp
    omega
  refine ⟨T.window.older,G,length ▸ R.less,?_⟩
  intro α
  exact H.head.rank_iff.trans ((e ▸ run).rank_iff.trans
    (mixed_bare_rank T.window read T.older baseOld T.packing word α))

end LogicUnity.CrossRepo.WideRereadStep

#print axioms LogicUnity.CrossRepo.WideRereadStep.shorter_bare
