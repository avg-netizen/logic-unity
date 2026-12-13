import LogicUnity.Lanes.AstraA8.HistorySixPaidArchiveGuard

/-! The actual old interface of a width-six moving
read has only two receiving addresses. A full
caller-level horizon may demand a spare middle
name, but the old support need not demand it. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R} {i x : ℕ}

/-- A supported non-rewind input below the cut
lands at the cut itself or at the unique strict
receiver, including step three's skipped middle
cutHi slot. -/
theorem six_old_image_two_receivers (row : RowAt i q) (width : q.1.length=6)
    (d : Dom q x) (above : hd q≤x) (below : x < cutLo q) :
    act q x=cutLo q ∨ act q x=History.receiving q := by
  have band := act_band row d above
  rcases eq_or_lt_of_le (show cutLo q≤act q x by omega) with here|late
  · exact .inl here.symm
  exact .inr (History.fresh_image row width d below late).1

/-- If the cut and unique fresh receiver are saved,
all old supported fields are paid or fixed base
fields. This statement does not require Horizon
for unused fields of the caller. -/
theorem six_paid_supported_old (u : Real Γ W) (row : RowAt i q)
    (width : q.1.length=6) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (strict : hd q < cutLo q) (target : History.receiving q∈Γ)
    (supported : available W q x) (old : x < cutLo q) :
    act q x≤2 ∨ act q x∈Γ := by
  by_cases prior : x < hd q
  · rw [Loose.fix row prior]
    exact Worlds.saved_of_supported_left_for (sparse_six_real_eq.mp u) head cut strict supported prior
  obtain here|next := six_old_image_two_receivers row width supported.1 (by omega) old
  · exact .inr (here.symm ▸ cut)
  · exact .inr (next.symm ▸ target)

theorem six_offer_from_paid_receiver (u : Real Γ W) (row : RowAt i q)
    (width : q.1.length=6) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (strict : hd q < cutLo q) (target : History.receiving q∈Γ) :
    Admitted Γ (W.take (cutLo q-1)).length (available W q) (act q) := by
  intro x supported old
  rw [List.length_take] at old
  have prev : x < cutLo q := by have := (u.bound cut).1;omega
  exact (six_paid_supported_old u row width head cut strict target supported prev).imp_right Or.inl

/-- One semantic certificate at the actual target
is enough for the native paid-exit reduction. An
intermediate caller slot is not paid merely to
assert a horizon larger than the actual read. -/
theorem six_fresh_single_receiver_payment
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (fit : Fits q (spanRows W q))
    (saved : Saved Γ q) (strict : hd q < cutLo q)
    (fresh : History.needsTarget Γ W q)
    (test : Block Γ (History.receiving q) (W.drop (History.receiving q-1))) :
    Real (History.receiving q::Γ) W ∧
      (Ranked (W++[q]) ∨ NativeChargedSixExit (History.receiving q::Γ) W q) := by
  have row := rowAt_last tape.1
  have hsrc : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (hsrc.symm ▸ strict.le)
  have cut : cutLo q∈Γ := hsrc ▸ saved _ (src_mem row) (hsrc.symm ▸ high.trans strict.le) le_rfl
  obtain ⟨t,mt,old,late,past⟩ := fresh
  obtain ⟨_,tr⟩ := row_mem w.1 (sub_span mt)
  have d := fit.dom _ mt _ (src_mem tr)
  have img : act q (src t)=History.receiving q := (History.fresh_image row width d old late).1
  have lo : 3≤History.receiving q := by rw [←img];omega
  have le : History.receiving q≤W.length := by
    rw [←img]
    exact (act_ren row high).low d (by omega)
  have older : ∀ x∈Γ,x<History.receiving q := by rwa [←img]
  let Δ := History.receiving q::Γ
  have real : Real Δ W := sparse_six_real_eq.mpr
    (((sparse_six_real_eq.mp u).saveAbove w.1 (clean_stable w.1 w.2.1) lo le older).mpr
      (six_block_iff_sparse.mp (total_block_iff_legacy_sparse.mpr test)))
  have move := six_offer_from_paid_receiver real row width (List.mem_cons_of_mem _ head)
    (List.mem_cons_of_mem _ cut) strict (by simp [Δ])
  have keep : Saved Δ q := fun x m h old=>List.mem_cons_of_mem _ (saved x m h old)
  have paid : ∀ t∈spanRows W q,src t < cutLo q → act q (src t)≤2 ∨ act q (src t)∈Δ := by
    intro z mz older
    obtain ⟨_,zr⟩ := row_mem w.1 (sub_span mz)
    exact six_paid_supported_old real row width (List.mem_cons_of_mem _ head) (List.mem_cons_of_mem _ cut)
      strict (by simp [Δ]) ⟨fit.dom _ mz _ (src_mem zr),.inr (.inl ⟨z,mz,src_mem zr⟩)⟩ older
  have out := six_paid_outcome_of_offer real w tape high fit strict keep move paid
  exact ⟨real,out.imp_left And.left⟩

#print axioms six_old_image_two_receivers
#print axioms six_offer_from_paid_receiver
#print axioms six_fresh_single_receiver_payment
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
