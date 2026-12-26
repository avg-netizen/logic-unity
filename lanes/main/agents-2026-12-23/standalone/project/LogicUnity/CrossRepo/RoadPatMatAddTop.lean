-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatAddTop; 171 of 208 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatAddRefl

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Copies below the target of a row `k ≥ 2`, with relations to the target

Let `a <₁ b` and `a <ₖ c`, `k ≥ 2`. The points `p i < b` have copies below `c`, above every `η < c` (`dg_top`), and
these also keep finitely many relations to the target: if `z l <ᵣ c` with `1 ≤ r < k` and `a ≤ᵣ p i`, then `z l <ᵣ y i`.
The `z l` may lie above `a`, so they are not parameters.

Reason: the relation `z <ᵣ top` is given inside `top` by one formula with `r` blocks (`CP_iff`), for `top = a` and for
`top = c`. So "for all `η`, `z` with these relations to the top there is such a copy" has `k` blocks and passes from `a`
to `c`. In `a` it follows from `a <₁ b`, since `z <ᵣ a ≤ᵣ p i`.

`copy_top` is the form for the relations `T R q` between sums; for `k = 2` it contains `copy_two`.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open Proofs.N61 hiding push

open LogicUnity.CrossRepo.RnSerialCalibration (push_lt push_ge)

open LogicUnity.CrossRepo.RnFirstPairWitness (push)

variable {R : Rows} {A : ℕ → Prop}

theorem row_le (hR : presents A true R) {k : ℕ} (hk : 0 < k) (hA : A k) {x y : Ord} (h : R k x y) : x ≤ y :=
  ((hR.2 k hk hA x y).1 h).1

theorem row_comp (hR : presents A true R) {k : ℕ} (hk : 0 < k) (hA : A k) {x y z : Ord} (h : R k x y)
    (h' : R k y z) : R k x z := by
  have H := (hR.2 k hk hA x y).1 h
  have H' := (hR.2 k hk hA y z).1 h'
  exact (hR.2 k hk hA x z).2 ⟨H.1.trans H'.1, fun bs hbs n p hp v hv =>
    (H.2 bs hbs n p hp v hv).trans (H'.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H.1)⟩

/-- What may be wrong with a copy: `v 0, …, v (n-1)` new points, `v n` is `η`, then the `z l`, then the old points
below `a`. `C r l`: the relation of row `r` from `z l` to the top is asked. -/
def BadTop (R : Rows) (K : ℕ) (a : Ord) {k n q : ℕ} (C : Fin k → Fin q → Prop) (p : Fin n → Ord) (v : ℕ → Ord) :
    Prop :=
  (Bad R K a p (v ∘ fun i => if i < n + 1 then i else i + q) ∨
    ∃ l : Fin q, ∃ i : Fin n, (a ≤ p i ∧ IsPrincipal (· + ·) (p i)) ∧ ¬ v (n + (1 + l)) + v i = v i) ∨
    ∃ r : Fin k, ∃ l : Fin q, ∃ i : Fin n, ((1 ≤ r.val ∧ C r l) ∧ R r a (p i)) ∧ ¬ R r (v (n + (1 + l))) (v i)

theorem sg_badTop {K k n q : ℕ} (hK : ∀ r, 1 ≤ r → r ≤ K → A r) (hk : ∀ r, 1 ≤ r → r < k → A r) (a : Ord)
    (C : Fin k → Fin q → Prop) (p : Fin n → Ord) :
    Sg R A true 0 (n + ((1 + q) + n)) (fun _ v => BadTop R K a C p v) := by
  have hr : 0 < n + ((1 + q) + n) := by omega
  refine Sg.or (Sg.or ?_ ?_) ?_
  · exact (sg_bad hK a p).ren _ fun i hi => by split_ifs <;> omega
  · exact Sg.exFin hr fun l => Sg.exFin hr fun i =>
      (sg_not_add 0 (by omega) (by omega) (by omega)).and_const hr _
  · refine Sg.exFin hr fun r => Sg.exFin hr fun l => Sg.exFin hr fun i => ?_
    by_cases h : 1 ≤ r.val
    · exact (sg_not_row 0 (hk r h r.isLt) (by omega) (by omega)).and_const hr _
    · exact (Sg.false hr).congr fun _ _ _ => by simp [h]

/-- The clauses of such a copy. -/
structure DgTop (R : Rows) (K : ℕ) (a η L : Ord) {k q : ℕ} (C : Fin k → Fin q → Prop) (z : Fin q → Ord) {ι : Type}
    (p y : ι → Ord) : Prop where
  dg : Dg R K a η L p y
  abs : ∀ l i, a ≤ p i → IsPrincipal (· + ·) (p i) → z l + y i = y i
  row : ∀ r : Fin k, 1 ≤ r.val → ∀ l i, C r l → R r a (p i) → R r (z l) (y i)

theorem badTop_iff {K k n q : ℕ} {a L : Ord} {C : Fin k → Fin q → Prop} {p y : Fin n → Ord} (hy : ∀ i, y i < L)
    (w : Fin (1 + q) → Ord) :
    ¬ BadTop R K a C p (push n y (push (1 + q) w (par a p))) ↔
      DgTop R K a (w ⟨0, by omega⟩) L C (fun l => w ⟨1 + l, by omega⟩) p y := by
  have e0 : (push n y (push (1 + q) w (par a p))) ∘ (fun i => if i < n + 1 then i else i + q) =
      push n y (push 1 (fun _ => w ⟨0, by omega⟩) (par a p)) := by
    funext i
    simp only [Function.comp_apply]
    rcases Nat.lt_or_ge i n with h | h
    · rw [if_pos (by omega), push_lt _ _ h, push_lt _ _ h]
    · rcases h.lt_or_eq with h' | rfl
      · rw [if_neg (by omega), push_ge _ _ h, push_ge _ _ (by omega), push_ge _ _ (by omega), push_ge _ _ (by omega)]
        congr 1; omega
      · rw [if_pos (by omega), push_ge _ _ le_rfl, push_ge _ _ le_rfl, push_lt _ _ (by omega), push_lt _ _ (by omega)]
        congr 1; simp
  have e1 : ∀ i : Fin n, push n y (push (1 + q) w (par a p)) i = y i := fun i => push_lt y _ i.isLt
  have e2 : ∀ l : Fin q, push n y (push (1 + q) w (par a p)) (n + (1 + l)) = w ⟨1 + l, by omega⟩ := fun l => by
    rw [push_ge y _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, push_lt w _ (by omega)]
  have B := bad_iff (R := R) (K := K) (a := a) (p := p) hy (fun _ => w ⟨0, by omega⟩) rfl
  simp only [BadTop, e0, e1, e2, not_or]
  constructor
  · rintro ⟨⟨b1, b2⟩, b3⟩
    refine ⟨B.1 b1, fun l i h h' => ?_, fun r r1 l i h h' => ?_⟩ <;> by_contra hc
    · exact b2 ⟨l, i, ⟨h, h'⟩, hc⟩
    · exact b3 ⟨r, l, i, ⟨⟨r1, h⟩, h'⟩, hc⟩
  · intro D
    refine ⟨⟨B.2 D.dg, ?_⟩, ?_⟩
    · rintro ⟨l, i, h, h'⟩; exact h' (D.abs l i h.1 h.2)
    · rintro ⟨r, l, i, h, h'⟩; exact h' (D.row r h.1.1 l i h.1.2 h.2)

theorem dg_top_fin (hR : presents A true R) (h1 : A 1) {K k : ℕ} (hK : ∀ r, 1 ≤ r → r ≤ K → A r) (k2 : 2 ≤ k)
    (kK : k ≤ K) {a b c η : Ord} (h0 : 0 < a) (h : R 1 a b) (hac : a < c) (h' : R k a c) (hη : η < c) {n q : ℕ}
    {p : Fin n → Ord} (hp : ∀ i, p i < b) (z : Fin q → Ord) (hz : ∀ l, z l < c) :
    ∃ y, DgTop R K a η c (fun (r : Fin k) l => R r (z l) c) z p y := by
  let C : Fin k → Fin q → Prop := fun r l => R r (z l) c
  have hk : ∀ r, 1 ≤ r → r < k → A r := fun r g1 g2 => hK r g1 (by omega)
  have hr : 0 < (1 + q) + n := by omega
  -- a relation to the top fails, or there is a copy
  have s1 : Sg R A true (k - 1) ((1 + q) + n) (fun L v => ∃ r : Fin k, ∃ l : Fin q,
      (1 ≤ r.val ∧ C r l) ∧ ¬ CP R L r (v (1 + l))) :=
    Sg.exFin hr fun r => Sg.exFin hr fun l => by
      by_cases hm : 1 ≤ r.val
      · exact ((((sg_not_CP r.val hm (fun s g1 g2 => hk s g1 (by omega))).ren (r' := (1 + q) + n)
          (fun _ => 1 + l.val) (fun _ _ => by omega)).mono (by omega : r.val ≤ k - 1)).congr
            fun _ _ _ => Iff.rfl).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hm]
  have s2 := (Sg.ex (m := n) (sg_badTop (R := R) hK hk a C p)).mono (by omega : 0 + 1 ≤ k - 1)
  have S := Sg.ex (m := 1 + q) (r := n) (s1.or s2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at S
  by_contra hc
  let w : Fin (1 + q) → Ord := fun i => if hi : i.val = 0 then η else z ⟨i.val - 1, by omega⟩
  have w0 : w ⟨0, by omega⟩ = η := by simp [w]
  have w1 : (fun l : Fin q => w ⟨1 + l, by omega⟩) = z := by
    funext l
    simp only [w]
    rw [dif_neg (by omega)]
    congr 1; ext; simp
  have E := fun r (g1 : 1 ≤ r) (g2 : r < k) =>
    CP_iff hR (n := k) (fun s h1 h2 => hK s h1 (by omega)) hac h' g1 g2
  obtain ⟨e, he, H⟩ := (S.transfer hR (by omega) (hK k (by omega) kK) le_rfl h0 h' (par a p)
    (fun i _ => par_lt h0 p i)).2 ⟨w, fun i => by
      simp only [w]; split_ifs
      · exact hη
      · exact hz _, by
      rw [not_or]
      constructor
      · rintro ⟨r, l, ⟨g1, g2⟩, g3⟩
        rw [push_lt w _ (by omega : 1 + l.val < 1 + q)] at g3
        have e1 : w ⟨1 + l, by omega⟩ = z l := congrFun w1 l
        rw [e1] at g3
        exact g3 (((E r g1 r.isLt).2 _ (hz l)).2 g2)
      · rintro ⟨y, hy, g⟩
        have := (badTop_iff hy w).1 g
        rw [w0, w1] at this
        exact hc ⟨y, this⟩⟩
  rw [not_or] at H
  obtain ⟨H1, H2⟩ := H
  -- in `a` there is a copy, by `a <₁ b`
  let z' : Fin q → Ord := fun l => e ⟨1 + l, by omega⟩
  have hab : a ≤ b := row_le hR Nat.one_pos h1 h
  have hz' : ∀ (r : Fin k) l, 1 ≤ r.val → C r l → R r (z' l) a := fun r l g1 g2 => by
    refine ((E r g1 r.isLt).1 _ (he _)).1 ?_
    by_contra g3
    refine H1 ⟨r, l, ⟨g1, g2⟩, ?_⟩
    rwa [push_lt e _ (by omega : 1 + l.val < 1 + q)]
  obtain ⟨y, D⟩ := dg_one hR h1 hK h (he ⟨0, by omega⟩) (p := (Sum.elim p z' : Fin n ⊕ Fin q → Ord)) (by
    rintro (i | l)
    · exact hp i
    · exact (he _).trans_le hab)
  have yz : ∀ l, y (.inr l) = z' l := fun l => D.fix (.inr l) (he _)
  refine H2 ⟨y ∘ .inl, fun i => D.top _, (badTop_iff (fun i => D.top _) e).2 ⟨D.comp .inl, fun l i g1 g2 => ?_,
    fun r r1 l i g1 g2 => ?_⟩⟩
  · have := D.add (.inr l) (.inl i) (.inl i) (g2.add_eq_right ((he _).trans_le g1))
    rwa [yz] at this
  · have Ar := hk r r1 r.isLt
    have := D.row r r1 (by omega) (.inr l) (.inl i) (row_comp hR r1 Ar (hz' r l r1 g1) g2)
    rwa [yz] at this

/-- **Reflection of a finite diagram below the target of a row `k ≥ 2`**, with relations to the target. -/
theorem dg_top (hR : presents A true R) (h1 : A 1) {K k : ℕ} (hK : ∀ r, 1 ≤ r → r ≤ K → A r) (k2 : 2 ≤ k)
    (kK : k ≤ K) {a b c η : Ord} (h0 : 0 < a) (h : R 1 a b) (hac : a < c) (h' : R k a c) (hη : η < c) {q : ℕ}
    {ι : Type} [Fintype ι] {p : ι → Ord} (hp : ∀ i, p i < b) (z : Fin q → Ord) (hz : ∀ l, z l < c) :
    ∃ y, DgTop R K a η c (fun (r : Fin k) l => R r (z l) c) z p y := by
  obtain ⟨y, D⟩ := dg_top_fin hR h1 hK k2 kK h0 h hac h' hη (p := p ∘ (Fintype.equivFin ι).symm) (fun _ => hp _) z hz
  have e : ∀ i, (p ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i) = p i := fun i => by simp
  have D1 := D.dg.comp (Fintype.equivFin ι)
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at D1
  exact ⟨_, D1, fun l i g1 g2 => D.abs l _ (by rwa [e]) (by rwa [e]),
    fun r r1 l i g1 g2 => D.row r r1 l _ g1 (by rwa [e])⟩

/-- **Copies below `c`**, from `a <₁ b` and `a <ₖ c`, `k ≥ 2`, with the relations of the points `p l` to `c`. -/
theorem copy_top (hR : presents A true R) {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) {a b c η : Ord}
    (hab : a < b) (h : R 1 a b) {k : ℕ} (k2 : 2 ≤ k) (kN : k < N) (hac : a < c) (h' : R k a c) {s t v : ℕ}
    (g : Fin s → Ord) (u : Fin t → Ord) (p : Fin v → Ord) (hg : ∀ i, g i < a) (hu : ∀ j, a ≤ u j)
    (hub : ∀ j, u j < b) (hp : ∀ l, p l < c) (hη : η < c) :
    ∃ u' : Fin t → Ord, (∀ j, η < u' j ∧ u' j < c) ∧ (∀ i j, u i < u j → u' i < u' j) ∧
      (∀ q ≤ N, ∀ i j, T R q (u i) (u j) → T R q (u' i) (u' j)) ∧
      (∀ j, last (u j) < a → last (u' j) = last (u j)) ∧ (∀ j, a ≤ last (u j) → η < last (u' j)) ∧
      (∀ i j, g i < last (u j) → g i < last (u' j)) ∧
      (∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (u j)) → R q (g i) (last (u' j))) ∧
      (∀ q, 1 ≤ q → q < k → ∀ l j, R q (p l) c → R q a (last (u j)) → R q (p l) (last (u' j))) := by
  have pa := principal_of_row hR h1 h hab
  have h0 : 0 < a := pos_iff_ne_zero.2 pa.1
  have un : ∀ j, u j ≠ 0 := fun j => (h0.trans_le (hu j)).ne'
  choose d hd using fun j => last_split (un j)
  obtain ⟨y, D⟩ := dg_top hR h1 (rows_max h1 hA) k2 (by omega) h0 h hac h' hη
    (pt_lt (fun i => (hg i).trans hab) un hub hd) p hp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
    (copy_of_dg hR h1 hA (le_max_left _ _) (by omega) pa.2 h0 g u d hg hu hd D.dg).all
  refine ⟨_, c1, c2, c3, c4, c5, c6, c7, fun q q1 qk l j g1 g2 => ?_⟩
  have Aq := hA q q1 (by omega)
  have al : a ≤ last (u j) := row_le hR q1 Aq g2
  have r1 : R q (p l) (y (.inr (.inl j))) := D.row ⟨q, qk⟩ q1 l (.inr (.inl j)) g1 g2
  have y0 : y (.inr (.inl j)) ≠ 0 := (bot_le.trans_lt (D.dg.above (.inr (.inl j)) al)).ne'
  have r2 : p l < lead (y (.inr (.inl j))) :=
    lt_lead y0 (D.abs l (.inr (.inl j)) al (last_principal (un j)))
  rw [last_copy]
  rcases Nat.lt_or_ge q 2 with g3 | g3
  · obtain rfl : q = 1 := by omega
    exact rowOne_between hR h1 r2.le (lead_le y0) r1
  · rwa [lead_of_principal y0 (target_principal hR h1 g3 Aq r1 (r2.trans_le (lead_le y0)))]

end LogicUnity.CrossRepo.PatMat.Add
