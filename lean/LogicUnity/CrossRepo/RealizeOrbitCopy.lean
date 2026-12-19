import LogicUnity.CrossRepo.RealizeOrbitRows

/-!
# Recover the literal domain of Qi's partial copy

Below the cut a pre-existing name is necessary and sufficient.
The affine branch makes exactly the new names in the final gap.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} {j : E.A}
  {xs pre : Row} {p q i l : ℕ} {a : E.A}

local notation "κ" => kappa E j

open RawBLPWellFormed RawOrderedCopy AppPartialCopy AppMixedSuffix
variable (C : ComposeLaws E) (j : E.A) {n x z : ℕ}
local notation "w" => eval C j (compile (xs,l))
local notation "b₀" => cutLo (xs,l)
local notation "b₁" => cutHi (xs,l)
local notation "pnt" => kappa E j

theorem addresses (h : RowAt n (xs,l)) :
    E.act w (pnt b₀) = pnt n ∧ E.act w (pnt b₁) = pnt (n+1) := by
  have r := compile_spec C j _ h.step_pos (by have := h.nontrivial;omega) h.increasing
  exact ⟨(cut_image r h.step_fits).trans (congrArg _ h.own),
    (ceiling_image r h.step_fits).trans (congrArg _ h.next)⟩

theorem internal (h : RowAt n (xs,l)) (low : b₀ < x) (high : x < b₁) :
    pnt n < E.act w (pnt x) ∧ E.act w (pnt x) < pnt (n+1) := by
  have a := addresses C j h
  exact ⟨a.1.symm.trans_lt (E.act_strictMono w (kappa_strictMono E j low)),
    (E.act_strictMono w (kappa_strictMono E j high)).trans_eq a.2⟩

theorem fresh (h : RowAt n (xs,l)) (low : b₀ < x) (high : x < b₁) :
    ¬ Hit E j w x := off (internal C j h low high).1 (internal C j h low high).2

theorem rejected (h : RowAt n (xs,l)) (ceiling : x ≤ b₁)
    (none : apEntry xs l x = Option.none) : ¬Hit E j w x := by
  refine ((compiled_iff C j h.increasing h.step_pos x).not).mpr (not_not.mpr ?_)
  have a : ¬ fromEnd xs (l+1) < x := ceiling.not_gt
  have e : ¬x < xs.headD 0 ∧ x < fromEnd xs (l+2) ∧ x ∉ xs := by
    unfold apEntry at none
    split_ifs at none
    tauto
  have size : l+2 ≤ xs.length := h.step_fits
  have low : xs.headD 0 ∈ xs := by
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hi : fromEnd xs (l+2) ∈ xs := by
    rw [fromEnd,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact ⟨e.2.2,⟨_,low,lt_of_le_of_ne (le_of_not_gt e.1)
    (fun t => e.2.2 (t ▸ low))⟩,_,hi,e.2.1⟩

theorem read_iff (h : RowAt n (xs,l)) :
    (∃ v, apEntry xs l x = some v) ↔
    x ≤ b₁ ∧ (Hit E j w x ∨ b₀ < x ∧ x < b₁) := by
  have a := cuts h
  have u : xs.headD 0 ≤ b₀ := head_le_cut h.increasing h.step_fits
  constructor
  · rintro ⟨v,r⟩
    have m : x ≤ b₁ := by
      by_contra! t
      rw [apEntry,if_pos (show fromEnd xs (l+1) < x from t)] at r
      cases r
    refine ⟨m,?_⟩
    rcases m.eq_or_lt with rfl|t
    · exact .inl ⟨_,(addresses C j h).2.symm⟩
    rcases le_or_gt x b₀ with e|e
    · have acts := compile_spec C j _ h.step_pos (by have := h.nontrivial;omega) h.increasing
      have r' := apEntry_semantic h (kappa_strictMono E j) acts r
      change seam E pnt w b₀ n v = _ at r'
      have old : v ≤ n := by
        have act := (E.act_strictMono w).monotone (kappa_strictMono E j |>.monotone e)
        rw [(addresses C j h).1,←r'] at act
        have c := seam_mono (h:=w) (kappa_strictMono E j) (a.1.le.trans a.2) (addresses C j h).1
        apply c.le_iff_le.mp
        rw [seam_old (j:=n) le_rfl]
        exact act
      rw [seam_old old] at r'
      exact .inl ⟨v,r'⟩
    exact .inr ⟨e,t⟩
  · rintro ⟨m,hx|⟨d,_⟩⟩
    · cases e : apEntry xs l x with
      | some a => exact ⟨a,rfl⟩
      | none => exact (rejected C j h m e hx).elim
    · refine ⟨fromEnd xs 2 + x - fromEnd xs (l+2),?_⟩
      have t : x ≤ fromEnd xs (l+1) := m
      have t' : fromEnd xs (l+2) < x := d
      rw [apEntry,if_neg t.not_gt,if_neg (u.trans_lt d).not_gt,if_neg t'.not_gt]

theorem range_cut (h : RowAt n (xs,l)) (r : apEntry xs l x = some z) :
    Hit E j w x ↔ z ≤ n ∨ x = b₁ := by
  have m := ((read_iff C j h).mp ⟨z,r⟩).1
  have acts := compile_spec C j _ h.step_pos (by have := h.nontrivial;omega) h.increasing
  have r' := apEntry_semantic h (kappa_strictMono E j) acts r
  change seam E pnt w b₀ n z = _ at r'
  constructor
  · intro hit
    rcases m.eq_or_lt with t|t
    · exact .inr t
    have e : x ≤ b₀ := le_of_not_gt fun g => fresh C j h g t hit
    have a := cuts h
    have c := seam_mono (h:=w) (kappa_strictMono E j) (a.1.le.trans a.2) (addresses C j h).1
    apply Or.inl
    apply c.le_iff_le.mp
    rw [seam_old (j:=n) le_rfl,r',←(addresses C j h).1]
    exact (E.act_strictMono w).monotone ((kappa_strictMono E j).monotone e)
  · rintro (b|rfl)
    · rw [seam_old b] at r'
      exact ⟨z,r'⟩
    exact ⟨_,(addresses C j h).2.symm⟩


end LogicUnity.CrossRepo.RealizeOrbitRows

#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.addresses
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.fresh
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.rejected
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.read_iff
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.range_cut
