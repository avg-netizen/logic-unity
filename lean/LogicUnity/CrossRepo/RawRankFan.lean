import LogicUnity.CrossRepo.RawNumericLeaves
import LogicUnity.CrossRepo.RawLiteralReach

/-! A raw rank fan records actual reachable endpoints and
their exact supremum. Flattening composed fans needs no
rank-existence assumption on any neighboring fibers. -/
namespace LogicUnity.CrossRepo.RawRankFan

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach
open LogicUnity.CrossRepo.WideNormalizationTrace

structure Fan (P : Pat) where
  I : Type
  code : I→Pat
  reached : ∀ i,Reaches P (code i)
  numeric : ∀ {α : Ordinal.{0}},HasRankRaw P α ↔
    (∀ i,Ranked (code i)) ∧ α=⨆ i,value (code i)

theorem sigma_sup {I : Type} {J : I→Type} (f : (Σ i,J i)→Ordinal.{0}) :
    (⨆ i,⨆ j,f ⟨i,j⟩)=⨆ s,f s := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun i=>Ordinal.iSup_le (fun j=>Ordinal.le_iSup f ⟨i,j⟩))
  · apply Ordinal.iSup_le
    rintro ⟨i,j⟩
    exact (Ordinal.le_iSup (fun j : J i=>f ⟨i,j⟩) j).trans (Ordinal.le_iSup _ i)

def single {P Q : Pat} {n : ℕ} (R : Replay n P Q) : Fan P where
  I := PUnit
  code := fun _=>Q
  reached := fun _=>replay_reaches R
  numeric := by
    intro α
    rw [R.rank_iff]
    have e : (⨆ _ : PUnit,value Q)=value Q :=
      le_antisymm (Ordinal.iSup_le fun _=>le_rfl) (Ordinal.le_iSup _ PUnit.unit)
    rw [e]
    exact ⟨fun h=>⟨fun _=>⟨α,h⟩,(value_eq h).symm⟩,
      fun ⟨all,eq⟩=>eq.symm ▸ value_rank (all PUnit.unit)⟩

def Fan.join {P : Pat} (F : Fan P) (G : ∀ i,Fan (F.code i)) : Fan P where
  I := Σ i,(G i).I
  code := fun i=>(G i.1).code i.2
  reached := fun i=>(F.reached i.1).trans ((G i.1).reached i.2)
  numeric := by
    intro α
    let h (x : Σ i,(G i).I) := value ((G x.1).code x.2)
    rw [F.numeric]
    have vals (rank : ∀ i,Ranked (F.code i)) :
        (⨆ i,value (F.code i))=⨆ x,h x := by
      have every (i : F.I) : value (F.code i)=⨆ j,h ⟨i,j⟩ :=
        ((G i).numeric.mp (value_rank (rank i))).2
      exact (congrArg (fun f : F.I→Ordinal.{0}=>⨆ i,f i) (funext every)).trans (sigma_sup h)
    constructor
    · rintro ⟨rank,e⟩
      exact ⟨fun i=>((G i.1).numeric.mp (value_rank (rank i.1))).1 i.2,e.trans (vals rank)⟩
    · rintro ⟨rank,e⟩
      have all (i : F.I) : Ranked (F.code i) :=
        ⟨_,(G i).numeric.mpr ⟨fun j=>rank ⟨i,j⟩,rfl⟩⟩
      exact ⟨all,e.trans (vals all).symm⟩

end LogicUnity.CrossRepo.RawRankFan

#print axioms LogicUnity.CrossRepo.RawRankFan.Fan.join
