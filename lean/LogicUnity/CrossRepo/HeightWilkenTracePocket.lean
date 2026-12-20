import LogicUnity.CrossRepo.HeightWilkenTraceJump
import LogicUnity.CrossRepo.HeightWilkenTraceReflect
import LogicUnity.CrossRepo.RnKappaIndex

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

open HeightWilkenPattern (Iso install_comp)
open RnKappaIndex (rows1_trans)
open RnAnFamily (rows1_between)

variable {q p w : Trace} {S : Finset O}

/-!
# The part of a placement before its last link

Leave the final point out of the finite set. Every still open
row-one edge to it will be transported to the new boundary. This lets
us put an entire rank j letter back in the place of that last point.
-/

structure Pocket (R : Rows) (A : ℕ → O) (i j : ℕ) (s q : Trace) (u b : O)
    (S : Finset O) : Prop where
  start : u ∈ S
  between : ∀ x ∈ S, u ≤ x ∧ x < b
  move : ∀ {X Y f c d}, Iso R X Y f → S ⊆ X → (∀ k < i, A k ∈ X) →
    (∀ x ∈ S, f x < c) → (∀ x ∈ S, R 1 x b → R 1 (f x) c) → R 1 c d →
    (∀ v < c, Play R (f ∘ A) j (single j q) v d) → Play R (f ∘ A) i s (f u) d

theorem Pocket.rest (g : Pocket R A i j r q v b S)
    (h : Play R A k (single k p) u v) (ki : k ≤ i) :
    ∃ T, Pocket R A i j (.cons k p r) q u b T := by
  classical
  obtain ⟨U, H⟩ := h.support
  let T := U ∪ S
  have UT : U ⊆ T := Finset.subset_union_left
  have ST : S ⊆ T := Finset.subset_union_right
  refine ⟨T, UT H.left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hu|hs
    · exact ⟨H.low x hu, (H.bound x hu).trans_lt (g.between _ g.start).2⟩
    · exact ⟨h.le.trans (g.between _ hs).1, (g.between _ hs).2⟩
  · intro X Y f c d iso sub anc low reach row add
    have a := H.move iso (UT.trans sub) (fun l e => anc _ (e.trans_le ki))
    exact a.prepend ki (g.move iso (ST.trans sub) anc (fun x m => low x (ST m))
      (fun x m => reach x (ST m)) row add)

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Pocket.inner (g : Pocket R (install A k c) (k+1) j r q c b S)
    (jk : j < k) (ki : k ≤ i) (p : Links R A k c) (l : u < c) (row : R 1 c b) :
    ∃ T, Pocket R A i j (single k r) q u b T := by
  classical
  let T := insert u S
  have ST : S ⊆ T := fun _ h => Finset.mem_insert_of_mem h
  have uT : u ∈ T := Finset.mem_insert_self ..
  have cT := ST g.start
  refine ⟨T, uT, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨le_rfl, l.trans (g.between _ g.start).2⟩
    · exact ⟨l.le.trans (g.between _ hx).1, (g.between _ hx).2⟩
  · intro X Y f y d iso sub anc low reach e add
    have inC := sub cT
    have a' : ∀ l < k+1, install A k c l ∈ X := by
      intro l h
      rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|h
      · rw [install_same]
        exact inC
      · rw [install_before h]
        exact anc _ (h.trans_le ki)
    have body := g.move iso (ST.trans sub) a' (fun x m => low x (ST m))
      (fun x m => reach x (ST m)) e (fun v vy =>
        (add v vy).congr fun l lj => congrArg f (install_before (lj.trans jk)).symm)
    rw [install_comp] at body
    refine .cons ki ((iso.lt_iff (sub uT) inC).mp l) ?_ body
      (rows1_trans hR (reach c cT row) e) (.nil le_rfl)
    intro l lk
    have af := anc _ (lk.trans_le ki)
    exact ⟨(iso.lt_iff af inC).mp (p _ lk).1,
      (iso.row_iff 2 le_rfl _ af c inC).mp (p _ lk).2⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Pocket.rest
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Pocket.inner

