import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedger

/-! Generated-cut requests may change the forward
half of a Clear plan. Once the real completion debts
are seeded, they cannot change its old half. This
separation does not pay the semantic rank blocks. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {W H B : Pat} {Γ : List ℕ} {S T : Finset ℕ} {b p x : ℕ}

private theorem forced_at_old_filter (cut : p < b) :
    Unbounded.forcedAt W Γ (S.filter (·<b)) p=Unbounded.forcedAt W Γ S p := by
  ext x
  simp only [Unbounded.forcedAt_iff]
  constructor
  · rintro ⟨d,first|second|⟨k,mk,lo,hi⟩⟩
    · exact ⟨d,.inl first⟩
    · exact ⟨d,.inr (.inl second)⟩
    exact ⟨d,.inr (.inr ⟨k,(Finset.mem_filter.mp mk).1,lo,hi⟩)⟩
  rintro ⟨d,first|second|⟨k,mk,lo,hi⟩⟩
  · exact ⟨d,.inl first⟩
  · exact ⟨d,.inr (.inl second)⟩
  exact ⟨d,.inr (.inr ⟨k,Finset.mem_filter.mpr ⟨mk,hi.trans cut⟩,lo,hi⟩)⟩

/-- Once every old name used past the cut is already
paid or seeded, one closure step restricts exactly to
the closure step on the old seed. The full tape is
still used to test dependencies of old cuts. -/
theorem clear_advance_old_projection
    (accounted : ∀ r∈W.drop (b-1),∀ x∈r.1,3≤x → x < b→ x∈Γ ∨ x∈S) :
    (Unbounded.clearAdvance W Γ S).filter (·<b)=
      Unbounded.clearAdvance W Γ (S.filter (·<b)) := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hit,old⟩
    rcases Finset.mem_union.mp hit with prior|due
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨prior,old⟩)
    obtain ⟨p,mp,cause⟩ := Finset.mem_biUnion.mp due
    by_cases early : p < b
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p,Finset.mem_filter.mpr ⟨mp,early⟩,(forced_at_old_filter early).symm ▸ cause⟩)
    obtain ⟨⟨r,mr,mx⟩,hi,_,absent⟩ := Unbounded.dep_mem.mp (Unbounded.forcedAt_iff.mp cause).1
    have inTile := List.drop_subset_drop_left W (by omega : b-1≤p-1) mr
    have seed := (accounted r inTile x mx hi old).resolve_left absent
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨seed,old⟩)
  intro hit
  rcases Finset.mem_union.mp hit with prior|due
  · obtain ⟨pr,old⟩ := Finset.mem_filter.mp prior
    exact ⟨Finset.mem_union_left _ pr,old⟩
  obtain ⟨p,mp,cause⟩ := Finset.mem_biUnion.mp due
  obtain ⟨pr,old⟩ := Finset.mem_filter.mp mp
  have less := (Unbounded.dep_mem.mp (Unbounded.forcedAt_iff.mp cause).1).2.2.1
  exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨p,pr,forced_at_old_filter old ▸ cause⟩),less.trans old⟩

theorem clear_iter_old_projection
    (accounted : ∀ r∈W.drop (b-1),∀ x∈r.1,3≤x → x < b→ x∈Γ ∨ x∈S) (n : ℕ) :
    (Unbounded.clearIter W Γ S n).filter (·<b)=
      Unbounded.clearIter W Γ (S.filter (·<b)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Unbounded.clearAdvance W Γ (Unbounded.clearIter W Γ S n)).filter (·<b)=_
    have step := clear_advance_old_projection (W:=W) (Γ:=Γ) (S:=Unbounded.clearIter W Γ S n) (b:=b)
      (fun r mr x mx lo hi=>(accounted r mr x mx lo hi).imp_right (fun m=>Unbounded.clearIter_grows (n:=n) m))
    rw [step,ih]
    rfl

/-- Completion-aware separation: seed the exact debt
ledger and each requested generated cut. Projecting
the least syntactic plan to older cuts returns only
the closure of that ledger (on the completed tape). -/
theorem completion_generated_seeds_old_projection
    (v : Valid (H++B)) (st : Stable H)
    (initial : TileOlderPaid Γ (H++B) (H.length+1))
    (forward : ∀ x∈S,H.length+1≤x) :
    let W := finish (H++B)
    let D := completionOldDebt Γ H B
    (Unbounded.clearAugment W Γ (D∪S)).filter (·<H.length+1)=
      Unbounded.clearAugment W Γ D := by
  intro W D
  let L := D.sort (·≤·)
  have all : D⊆L.toFinset := by
    intro x mx
    exact List.mem_toFinset.mpr ((Finset.mem_sort (·≤·)).mpr mx)
  have paid := (paid_after_completion_iff_contains_debt (E:=L) v st initial).mpr all
  have acct (r : R) (mr : r∈W.drop (H.length+1-1)) (x : ℕ) (mx : x∈r.1)
      (lo : 3≤x) (hi : x < H.length+1) : x∈Γ ∨ x∈D∪S := by
    rcases List.mem_append.mp (paid r mr x mx lo hi) with inD|old
    · exact .inr (Finset.mem_union_left _ ((Finset.mem_sort (·≤·)).mp inD))
    exact .inl old
  have split : (D∪S).filter (·<H.length+1)=D := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨m|m,hi⟩
      · exact m
      exact (hi.not_ge (forward _ m)).elim
    · intro m
      exact ⟨.inl m,by have := (completionOldDebt_mem.mp m).2.1;omega⟩
  unfold Unbounded.clearAugment
  rw [clear_iter_old_projection acct,split]

theorem completion_old_plan_independent
    (v : Valid (H++B)) (st : Stable H)
    (initial : TileOlderPaid Γ (H++B) (H.length+1))
    (left : ∀ x∈S,H.length+1≤x) (right : ∀ x∈T,H.length+1≤x) :
    let W := finish (H++B)
    let D := completionOldDebt Γ H B
    (Unbounded.clearAugment W Γ (D∪S)).filter (·<H.length+1)=
      (Unbounded.clearAugment W Γ (D∪T)).filter (·<H.length+1) :=
  (completion_generated_seeds_old_projection v st initial left).trans
    (completion_generated_seeds_old_projection v st initial right).symm

#print axioms completion_generated_seeds_old_projection
#print axioms completion_old_plan_independent
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
