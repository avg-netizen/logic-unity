import LogicUnity.CrossRepo.RoadPatMatRefl

/-!
# Transfer of copies to the target

Let `R h a d`, `a < d`, `h ≥ 2`, and `R k a c`, `a < c`, `k ≥ 1`. A finite set `y` in `[a, c)` has copies below `a`, as high
as one likes (`reflect`). `transfer_up`: it has copies below `d`, as high as one likes, that keep the order, the
relations from points `x < a` and those among the `y j`; `R m (y j) c` gives `R m (y'' j) d` for `m < k`, `m ≤ h - 2`;
and **every `z < d` with `R μ z d`, `μ ≤ h - 1`, is related to the copy `y'' j` in each row `m ≤ μ` in which `a` is related to `y j`**.
The last clause applies to `z = a`, which reflection below `a` cannot say.

The proof is one sentence with `h` blocks and the parameters `x`: for all `z` with the property `CP` in the rows `μ` there is a copy above them.
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnSerialCalibration (push_lt push_ge)
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.RnAllRowCore313 (strict_row_target_isLimit)

variable {R : Rows} {A : ℕ → Prop} {b : Bool}

theorem row_trans' (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hA : A k) {x y z : Ord} (h : R k x y) (h' : R k y z) :
    R k x z := by
  have H := (hR.2 k hk hA x y).1 h
  have H' := (hR.2 k hk hA y z).1 h'
  exact (hR.2 k hk hA x z).2 ⟨H.1.trans H'.1, fun bs hbs n p hp v hv =>
    (H.2 bs hbs n p hp v hv).trans (H'.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H.1)⟩

theorem transfer_up (hR : presents A b R) {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) (hA : ∀ r, 1 ≤ r → r ≤ h → A r)
    (hAk : ∀ r, 1 ≤ r → r ≤ k → A r) {a d c : Ord} (had : a < d) (hd : R h a d) (hac : a < c) (hc : R k a c)
    {s t w K : ℕ} (hw : 0 < w) (hK : ∀ r, 1 ≤ r → r ≤ K → A r) (x : Fin s → Ord) (y : Fin t → Ord) (hx : ∀ i, x i < a)
    (hy : ∀ j, a ≤ y j) (hyc : ∀ j, y j < c) (z : Fin w → Ord) (μ : Fin w → ℕ) (hz : ∀ i, z i < d)
    (hμ : ∀ i, μ i < h) (hzd : ∀ i, 1 ≤ μ i → R (μ i) (z i) d) :
    ∃ y' : Fin t → Ord, (∀ j, y' j < d) ∧ (∀ i j, z i < y' j) ∧ (∀ i j, x i < y' j) ∧
      (∀ i j, y i < y j → y' i < y' j) ∧
      (∀ m, 1 ≤ m → m ≤ K → ∀ i j, R m (x i) (y j) → R m (x i) (y' j)) ∧
      (∀ m, 1 ≤ m → m ≤ K → ∀ i j, R m (y i) (y j) → R m (y' i) (y' j)) ∧
      (∀ m, 1 ≤ m → m < k → m + 2 ≤ h → ∀ j, R m (y j) c → R m (y' j) d) ∧
      ∀ m, 1 ≤ m → m ≤ K → ∀ i j, m ≤ μ i → R m a (y j) → R m (z i) (y' j) := by
  have hAh : A h := hA h (by omega) le_rfl
  have ha0 : 0 < a := (strict_row_source_isLimit hR (by omega) hAh had hd).bot_lt
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨y, fun j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ _ _ _ j => j.elim0,
      fun _ _ _ _ j => j.elim0, fun _ _ _ _ j => j.elim0, fun _ _ _ _ j => j.elim0⟩
  obtain ⟨l, rfl⟩ : ∃ l, h = l + 2 := ⟨h - 2, by omega⟩
  have hr : 0 < t + (w + s) := by omega
  let v : ℕ → Ord := fun i => if hi : i < s then x ⟨i, hi⟩ else 0
  have hv : ∀ i < s, v i < a := fun i hi => by simp only [v, hi, dif_pos]; exact hx _
  -- what may be wrong with a copy `u j`, for given `z`
  let Bad : Ord → (ℕ → Ord) → Prop := fun L u =>
    ((((((∃ i : Fin w, ∃ j : Fin t, u j ≤ u (t + i)) ∨ ∃ i : Fin s, ∃ j : Fin t, u j ≤ u (t + (w + i))) ∨
      ∃ i : Fin t, ∃ j : Fin t, y i < y j ∧ u j ≤ u i) ∨
      ∃ q : Fin (K + 1), ∃ i : Fin s, ∃ j : Fin t, (1 ≤ q.val ∧ R q (x i) (y j)) ∧ ¬ R q (u (t + (w + i))) (u j)) ∨
      ∃ q : Fin (K + 1), ∃ i : Fin t, ∃ j : Fin t, (1 ≤ q.val ∧ R q (y i) (y j)) ∧ ¬ R q (u i) (u j)) ∨
      ∃ m : Fin k, ∃ j : Fin t, (1 ≤ m.val ∧ m.val ≤ l ∧ R m (y j) c) ∧ ¬ CP R L m (u j)) ∨
      ∃ q : Fin (K + 1), ∃ i : Fin w, ∃ j : Fin t, (1 ≤ q.val ∧ q.val ≤ μ i ∧ R q a (y j)) ∧ ¬ R q (u (t + i)) (u j)
  have sBad : Sg R A b l (t + (w + s)) Bad := by
    refine (((((Sg.or ?_ ?_).or ?_).or ?_).or ?_).or ?_).or ?_
    · exact Sg.exFin hr fun i => Sg.exFin hr fun j => sg_le l (by omega) (by omega)
    · exact Sg.exFin hr fun i => Sg.exFin hr fun j => sg_le l (by omega) (by omega)
    · exact Sg.exFin hr fun i => Sg.exFin hr fun j => (sg_le l (by omega) (by omega)).and_const hr _
    · refine Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => ?_
      by_cases hq : 1 ≤ q.val
      · exact (sg_not_row l (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
    · refine Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => ?_
      by_cases hq : 1 ≤ q.val
      · exact (sg_not_row l (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
    · refine Sg.exFin hr fun m => Sg.exFin hr fun j => ?_
      by_cases hm : 1 ≤ m.val ∧ m.val ≤ l
      · exact ((((sg_not_CP m hm.1 (fun r g1 g2 => hA r g1 (by omega))).ren (r' := t + (w + s)) (fun _ => j.val)
          (fun _ _ => by omega)).mono hm.2).congr fun _ _ _ => Iff.rfl).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by
          simp only [iff_false]; exact fun h' => hm ⟨h'.1.1, h'.1.2.1⟩
    · refine Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => ?_
      by_cases hq : 1 ≤ q.val
      · exact (sg_not_row l (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
  -- some `z` with the property `CP` in the rows `μ` has no copy above it
  let In : Ord → (ℕ → Ord) → Prop := fun L u => (∃ i : Fin w, 1 ≤ μ i ∧ ¬ CP R L (μ i) (u i)) ∨
    ∃ y' : Fin t → Ord, (∀ j, y' j < L) ∧ ¬ Bad L (push t y' u)
  have sIn : Sg R A b (l + 1) (w + s) In := by
    refine Sg.or ?_ (Sg.ex (m := t) sBad)
    refine Sg.exFin (by omega) fun i => ?_
    have hi := hμ i
    by_cases hm : 1 ≤ μ i
    · exact ((((sg_not_CP (μ i) hm (fun r g1 g2 => hA r g1 (by omega))).ren (r' := w + s)
        (fun _ => i.val) (fun _ _ => by omega)).mono (by omega)).congr fun _ _ _ => Iff.rfl).and_const (by omega) _
    · exact (Sg.false (by omega)).congr fun _ _ _ => by simp [hm]
  have sT := Sg.ex (m := w) sIn
  have ev1 : ∀ (p : Fin w → Ord) (i : Fin w), push w p v i = p i := fun p i => push_lt p v i.isLt
  have ev2 : ∀ (p : Fin w → Ord) (i : Fin s), push w p v (w + i) = x i := fun p i => by
    rw [push_ge p v (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; simp [v]
  have fv1 : ∀ (g : Fin t → Ord) u (j : Fin t), push t g u j = g j := fun g u j => push_lt g u j.isLt
  have fv2 : ∀ (g : Fin t → Ord) u i, push t g u (t + i) = u i := fun g u i => by
    rw [push_ge g u (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have low : ¬ ∃ p : Fin w → Ord, (∀ i, p i < a) ∧ ¬ In a (push w p v) := by
    rintro ⟨p, hp, hn⟩
    refine hn (or_iff_not_imp_left.2 fun hcp => ?_)
    have hpa : ∀ i, ∀ m, 1 ≤ m → m ≤ μ i → R m (p i) a := fun i m h1 h2 => by
      have hi := hμ i
      have h3 : CP R a (μ i) (p i) := by
        by_contra h4; exact hcp ⟨i, by omega, by rw [ev1]; exact h4⟩
      exact presented_row_down hR (hA m h1 (by omega)) (hA (μ i) (by omega) (by omega)) h2
        (((CP_iff hR hA had hd (by omega) (hμ i)).1 _ (hp i)).1 h3)
    obtain ⟨y', t1, t2, t3, t4, t5, t6⟩ := reflect hR hk hAk hac hc hK (Fin.append x p) y
      (fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hx i
        · rw [Fin.append_right]; exact hp i) hy hyc
    refine ⟨y', t1, ?_⟩
    simp only [Bad, fv1, fv2, ev1, ev2, not_or]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨i, j, h1⟩
      have := t2 (Fin.natAdd s i) j; rw [Fin.append_right] at this; exact h1.not_gt this
    · rintro ⟨i, j, h1⟩
      have := t2 (Fin.castAdd w i) j; rw [Fin.append_left] at this; exact h1.not_gt this
    · rintro ⟨i, j, h1, h2⟩; exact h2.not_gt (t3 i j h1)
    · rintro ⟨q, i, j, ⟨h1, h2⟩, h3⟩
      have := t4 q h1 (by omega) (Fin.castAdd w i) j (by rw [Fin.append_left]; exact h2)
      rw [Fin.append_left] at this; exact h3 this
    · rintro ⟨q, i, j, ⟨h1, h2⟩, h3⟩; exact h3 (t5 q h1 (by omega) i j h2)
    · rintro ⟨m, j, ⟨h1, h2, h4⟩, h3⟩
      exact h3 (((CP_iff hR hA had hd h1 (by omega)).1 _ (t1 j)).2 (t6 m h1 m.isLt j h4))
    · rintro ⟨q, i, j, ⟨h1, h2, h4⟩, h3⟩
      have := t4 q h1 (by omega) (Fin.natAdd s i) j
        (by rw [Fin.append_right]; exact row_trans' hR h1 (hK q h1 (by omega)) (hpa i q h1 h2) h4)
      rw [Fin.append_right] at this; exact h3 this
  have up := fun h' => low ((sT.transfer hR (by omega) hAh le_rfl ha0 hd v hv).2 h')
  have hin : In d (push w z v) := by by_contra hn; exact up ⟨z, hz, hn⟩
  rcases hin with ⟨i, h1, h2⟩ | ⟨y', hy', hb⟩
  · rw [ev1] at h2
    exact absurd (((CP_iff hR hA had hd h1 (hμ i)).2 _ (hz i)).2 (hzd i h1)) h2
  simp only [Bad, fv1, fv2, ev1, ev2, not_or] at hb
  obtain ⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hb
  refine ⟨y', hy', fun i j => ?_, fun i j => ?_, fun i j h1 => ?_, fun q h1 h2 i j h3 => ?_,
    fun q h1 h2 i j h3 => ?_, fun m h1 h2 h3 j h4 => ?_, fun q h1 h2 i j h3 h4 => ?_⟩
  · by_contra hc'; exact b0 ⟨i, j, not_lt.1 hc'⟩
  · by_contra hc'; exact b1 ⟨i, j, not_lt.1 hc'⟩
  · by_contra hc'; exact b2 ⟨i, j, h1, not_lt.1 hc'⟩
  · by_contra hc'; exact b3 ⟨⟨q, by omega⟩, i, j, ⟨h1, h3⟩, hc'⟩
  · by_contra hc'; exact b4 ⟨⟨q, by omega⟩, i, j, ⟨h1, h3⟩, hc'⟩
  · by_contra hc'
    exact b5 ⟨⟨m, h2⟩, j, ⟨h1, by simp only; omega, h4⟩,
      fun hcp => hc' (((CP_iff hR hA had hd h1 (by omega)).2 _ (hy' j)).1 hcp)⟩
  · by_contra hc'; exact b6 ⟨⟨q, by omega⟩, i, j, ⟨h1, h3, h4⟩, hc'⟩

#print axioms transfer_up

end LogicUnity.CrossRepo.PatMat
