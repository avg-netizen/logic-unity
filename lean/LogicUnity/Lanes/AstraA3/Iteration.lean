import LogicUnity.Lanes.AstraA3.Syntax

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators

abbrev Transformer := Op → Op

theorem iter_zero (T : Transformer) (g : Op) : it T 0 g = g := by
  unfold it; rw [limitRecOn_zero]

theorem iter_succ (T : Transformer) (a : O) (g : Op) : it T (a+1) g = T (it T a g) := by
  unfold it; rw [limitRecOn_add_one]

theorem iter_one (T : Transformer) (g : Op) : it T 1 g = T g := by
  simpa only [zero_add,iter_zero] using iter_succ T 0 g

theorem iter_limit (T : Transformer) (g : Op) {l : O} (h : IsSuccLimit l) (s : O) :
    it T l g s = ⨆ j : Set.Iio l, it T j.1 g s := by
  unfold it; rw [limitRecOn_limit _ _ _ _ h]

theorem iter_normal {T : Transformer} (ht : Raises T) {g : Op} (hg : Exp g) (s : O) :
    Order.IsNormal (fun a => it T a g s) := by
  refine isNormal_iff.2 ⟨it_strict ht hg s,?_⟩
  intro l hl y hy
  rw [iter_limit _ _ hl]
  exact Ordinal.iSup_le fun j => hy _ j.2

theorem iter_add {T : Transformer} (ht : Raises T) {g : Op} (hg : Exp g) (a b : O) :
    it T b (it T a g) = it T (a+b) g := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [iter_zero,add_zero]
  | add_one b ih => rw [iter_succ,ih,← add_assoc,iter_succ]
  | limit b hb ih =>
    funext s
    rw [iter_limit _ _ hb,iter_limit _ _ (isSuccLimit_add a hb)]
    simp only [fun j : Set.Iio b => ih j.1 j.2]
    apply le_antisymm
    · exact Ordinal.iSup_le fun j => Ordinal.le_iSup (fun k : Set.Iio (a+b) => it T k.1 g s)
        ⟨a+j.1,(add_lt_add_iff_left a).2 j.2⟩
    · apply Ordinal.iSup_le
      intro k
      rcases le_total a k.1 with hk | hk
      · have e := Ordinal.add_sub_cancel_of_le hk
        have lt : k.1-a < b := (add_lt_add_iff_left a).1 (e.symm ▸ k.2)
        have H := Ordinal.le_iSup (fun j : Set.Iio b => it T (a+j.1) g s) ⟨k.1-a,lt⟩
        simpa only [e] using H
      · have h0 : (0 : O) < b := pos_iff_ne_zero.2 hb.ne_bot
        have H := Ordinal.le_iSup (fun j : Set.Iio b => it T (a+j.1) g s) ⟨0,h0⟩
        exact ((it_strict ht hg s).monotone hk).trans (by simpa only [add_zero] using H)

/-- Strict approximation by all E indices and convergence along Qi's positive indices. -/
def Approaches (f : ℕ → O) (v : O) : Prop := (∀ m, f m < v) ∧ (⨆ m, f (m+1)) = v

theorem Approaches.map {f : ℕ → O} {v : O} (h : Approaches f v) {G : O → O}
    (hn : Order.IsNormal G) : Approaches (fun m => G (f m)) (G v) :=
  ⟨fun m => hn.strictMono (h.1 m),by rw [← h.2,hn.map_iSup Ordinal.bddAbove_of_small]⟩

theorem rep_approaches (b a : O) :
    Approaches (fun m : ℕ => b + ω^a * ((2^m : ℕ) : O)) (b+ω^(a+1)) :=
  ⟨fun m => (U.rep_facts b a).1 (2^m),(U.rep_facts b a).2⟩

theorem power_approaches (a : O) :
    Approaches (fun m : ℕ => ω^a * ((2^m : ℕ) : O)) (ω^(a+1)) := by
  simpa only [zero_add] using rep_approaches 0 a

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.iter_normal
#print axioms LogicUnity.Lanes.AstraA3.iter_add
#print axioms LogicUnity.Lanes.AstraA3.Approaches.map
