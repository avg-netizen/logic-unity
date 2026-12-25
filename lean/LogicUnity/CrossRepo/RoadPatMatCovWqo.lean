import LogicUnity.CrossRepo.RoadPatMatCovFin
import LogicUnity.CrossRepo.RoadWeakBasePatNat

/-!
# The well-order of the standard matrices with two rows, from Carlson's theorem on patterns of order 2

* `matPat A`: the matrix as a pure pattern of resemblance of order 2 (`Pat`, after Carlson 2016, p. 38): ≤₁ and ≤₂ are "equal, or ancestor in row 0 (row 1)". `covers_of_cov`: a covering of the patterns is one of the matrices.
* `Wqo₂`: each infinite sequence of finite patterns of order 2 has a member covered by a later one (Carlson 2016, Theorem 4.1). It is a hypothesis here, not proved.
* **`no_descent`**: `Wqo₂` implies that no infinite sequence of standard matrices with two rows descends. No ordinals are used; the proof uses `covOrd_two` and one application of `Wqo₂` to the sequence itself.
* `no_descent_small`: what our sentence `patSent` gives in the same way; `chain_not_small`: it does not speak about all these matrices.
-/

namespace LogicUnity.CrossRepo.PatMat

open WeakBase.PatR
open WeakBase WeakBase.Syn WeakBase.Uni WeakBase.Std in
/-- `patSent` holds on ℕ. -/
def PatSent : Prop := Tru standard PatM.patSent

/-- **A matrix with two rows as a pattern of order 2.** -/
def matPat (A : Mx 2) : Pat A.length where
  r1 x y := x = y ∨ Anc (ent A) 1 x y
  r2 x y := x = y ∨ Anc (ent A) 2 x y
  po1 :=
    { refl := fun x => .inl rfl
      trans := fun x y z h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact .inr h
          · exact .inr (h.trans h')
      antisymm := fun x y h h' => by
        rcases h with h | h
        · exact h
        · rcases h' with h' | h'
          · exact h'.symm
          · exact absurd h.lt (not_lt.mpr h'.lt.le) }
  po2 :=
    { refl := fun x => .inl rfl
      trans := fun x y z h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact .inr h
          · exact .inr (h.trans h')
      antisymm := fun x y h h' => by
        rcases h with h | h
        · exact h
        · rcases h' with h' | h'
          · exact h'.symm
          · exact absurd h.lt (not_lt.mpr h'.lt.le) }
  sub1 x y h := by
    rcases h with rfl | h
    · exact le_rfl
    · exact Fin.le_def.mpr h.lt.le
  resp1 x y z h h' g := by
    rcases h.lt_or_eq with h | h
    · rcases h'.lt_or_eq with h' | h'
      · rcases g with rfl | g
        · exact absurd (h.trans h') (lt_irrefl _)
        · exact .inr ((pt2 (ent A)).iv g h h')
      · exact h' ▸ g
    · exact .inl h
  sub2 x y h := h.imp id Anc.pred
  resp2 x y z h h' g := by
    rcases h with h | h
    · exact .inl h
    rcases h' with h' | h'
    · exact h' ▸ g
    rcases g with rfl | g
    · exact absurd (h.trans h').lt (lt_irrefl _)
    · exact .inr ((pt2 (ent A)).pv g h' h.lt)

theorem covers_of_cov {A B : Mx 2} (h : Cov (matPat A) (matPat B)) : Covers A B := by
  obtain ⟨h, inj, h0, h1, h2⟩ := h
  have lt {x y : Fin A.length} (l : x < y) : h x < h y := lt_of_le_of_ne (h0 x y l.le) fun e => l.ne (inj e)
  refine ⟨fun i => if c : i < A.length then h ⟨i, c⟩ else 0, fun i j l lj => ?_, fun i l => ?_, fun k hk i j lj a => ?_⟩
  · dsimp only; rw [dif_pos lj, dif_pos (l.trans lj)]; exact lt (Fin.mk_lt_mk.mpr l)
  · dsimp only; rw [dif_pos l]; exact (h ⟨i, l⟩).2
  · have li := a.lt.trans lj
    have ij := lt (x := ⟨i, li⟩) (y := ⟨j, lj⟩) (Fin.mk_lt_mk.mpr a.lt)
    dsimp only
    rw [dif_pos lj, dif_pos li]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact ij
    · exact (h1 ⟨i, li⟩ ⟨j, lj⟩ (.inr a)).resolve_left ij.ne
    · exact (h2 ⟨i, li⟩ ⟨j, lj⟩ (.inr a)).resolve_left ij.ne

/-- In a class C of patterns, each infinite sequence has a member covered by a later one. -/
def WqoOn (C : ∀ n, Pat n → Prop) : Prop := ∀ (n : ℕ → ℕ) (P : ∀ i, Pat (n i)), (∀ i, C _ (P i)) → ∃ i j, i < j ∧ Cov (P i) (P j)
/-- **The patterns of order 2 are well-quasi-ordered under covering** (Carlson 2016, Theorem 4.1), for finite patterns and sequences. A hypothesis, not a theorem here. -/
def Wqo₂ : Prop := WqoOn fun _ _ => True

/-- If a class of patterns is well-quasi-ordered under covering, the standard matrices with two rows whose patterns are in it have no infinite descent. -/
theorem no_descent_on {C : ∀ n, Pat n → Prop} (W : WqoOn C) (A : ℕ → Mx 2) (hA : ∀ i, Std 2 (A i)) (hC : ∀ i, C _ (matPat (A i))) : ¬ ∀ i, Lt (A (i + 1)) (A i) := fun d => by
  obtain ⟨i, j, l, c⟩ := W _ (fun i => matPat (A i)) hC
  have down : ∀ k, Lt (A (i + (k + 1))) (A i) := fun k => by
    induction k with
    | zero => exact d i
    | succ k ih => exact Relation.TransGen.trans (d (i + (k + 1))) ih
  have h1 := down (j - i - 1)
  rw [show i + (j - i - 1 + 1) = j by omega] at h1
  rcases le_iff.mp (covOrd_two _ _ (hA i) (hA j) (covers_of_cov c)) with e | h2
  · rw [e] at h1; exact std_lt_irrefl _ h1
  · exact std_lt_irrefl _ (Relation.TransGen.trans h1 h2)
/-- **Carlson's theorem gives the well-order of the standard matrices with two rows**: no infinite descent. -/
theorem no_descent (W : Wqo₂) (A : ℕ → Mx 2) (hA : ∀ i, Std 2 (A i)) : ¬ ∀ i, Lt (A (i + 1)) (A i) := no_descent_on W A hA fun _ => trivial
/-- **Our sentence `patSent`** (≤₂-height at most 1, at most two <₂-successors) gives this only for the matrices with such patterns. -/
theorem no_descent_small (W : PatSent) (A : ℕ → Mx 2) (hA : ∀ i, Std 2 (A i)) (hC : ∀ i, Small (matPat (A i))) :
    ¬ ∀ i, Lt (A (i + 1)) (A i) := no_descent_on (C := fun _ P => Small P) (WeakBase.PatN.pat_std.mp W) A hA hC
/-- The standard matrix (0,0)(1,1)(2,2) has ≤₂-height 2, so its pattern is not in that class. -/
theorem chain_not_small : ¬ Small (matPat (chain 2 2)) := fun h => by
  have g {i j : ℕ} (hi : i < 3) (hj : j < 3) (l : i < j) : (matPat (chain 2 2)).r2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ := .inr ((anc_chain_iff le_rfl (Nat.lt_succ_iff.mp hj)).mpr l)
  have l3 : (chain 2 2).length = 3 := by simp
  rcases h.1 _ _ _ (g (i := 0) (j := 1) (by omega) (by omega) (by omega)) (g (i := 1) (j := 2) (by omega) (by omega) (by omega)) with e | e <;> simp at e

end LogicUnity.CrossRepo.PatMat
#print axioms LogicUnity.CrossRepo.PatMat.no_descent
#print axioms LogicUnity.CrossRepo.PatMat.no_descent_small
#print axioms LogicUnity.CrossRepo.PatMat.chain_not_small
