import LogicUnity.CrossRepo.RoadWallsAddThree
import LogicUnity.CrossRepo.RnHardWall
import Proofs.N61.CoreBridge

/-!
# Hard walls and the core, with addition

`V` is a least set (`MinSet`) if it is finite, closed under summands, and no covering of `V` lies below it. The core (`Core`)
consists of the points of least sets, the values (`Value`) are their largest points.

* `value_iff`: a value is the same as a hard wall in the core. Every number of rows.
* `add_wall`: if `κ` is a hard wall, `κ + x` is a hard wall for every `x < κ`.
* `walls_are_values_iff`: the hard walls below the supremum of the core are the values if and only if the core has no gap.
* `gap_wall`: from a gap `x` of the core, a hard wall below a point of the core that is no value.
* `core_eq`, `core_eq_two`: for orders 3 and 2 this core is `sourceCore`, the one by isomorphic copies (uses `minimal_exact_add`).
* `exists_copy`: for order 3, below every covering there is an isomorphic copy inside the core.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddTwo RoadWallsAddThree
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open PatMat.Add (principal_of_row target_principal)

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {R : Rows} {n : ℕ} {U V W : Finset O} {f g : O → O}

/-- A finite set, closed under summands, with no covering below it. -/
def MinSet (R : Rows) (n : ℕ) (V : Finset O) : Prop := AddClosed (V : Set O) ∧ AMin R n V id

/-- The core: the points of least sets. -/
def Core (R : Rows) (n : ℕ) (x : O) : Prop := ∃ V, MinSet R n V ∧ x ∈ V

/-- A value: the largest point of a least set. -/
def Value (R : Rows) (n : ℕ) (H : O) : Prop := ∃ V, MinSet R n V ∧ H ∈ V ∧ ∀ x ∈ V, x ≤ H

lemma cov_id (V : Finset O) : ACov R n V id :=
  ⟨fun _ _ _ _ h => h, fun _ => rfl, fun _ _ _ _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

lemma cov_sub (c : ACov R n V g) (h : W ⊆ V) : ACov R n W g :=
  ⟨fun x hx y hy => c.mono x (h hx) y (h hy), fun h0 => c.zero (h h0), fun x hx y hy z hz => c.add x (h hx) y (h hy) z (h hz),
    fun x hx => c.ind x (h hx), fun x hx y hy => c.row x (h hx) y (h hy)⟩

/-- In a least set a covering that is nowhere higher is the identity. -/
lemma MinSet.fix (h : MinSet R n V) (c : ACov R n V g) (le : ∀ x ∈ V, g x ≤ x) : ∀ x ∈ V, g x = x :=
  fun x hx => le_antisymm (le x hx) (h.2.2 g c le x hx)

lemma split {x : O} (h0 : x ≠ 0) (hx : ¬ Ind x) : ∃ a b, a < x ∧ b < x ∧ a + b = x := by
  by_contra no
  push Not at no
  exact hx ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => no a b ha hb⟩

lemma Ind.not_split {x : O} (h : Ind x) {a b : O} (ha : a < x) (hb : b < x) : a + b ≠ x :=
  isPrincipal_add_iff_add_lt_ne_self.1 h.2 a ha b hb

theorem minSet_union (hV : MinSet R n V) (hW : MinSet R n W) : MinSet R n (V ∪ W) := by
  refine ⟨fun x hx d => ?_, cov_id _, fun g c le x hx => ?_⟩
  · rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, ha, b, hb, r⟩ := hV.1 x h d
      exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, r⟩
    · obtain ⟨a, ha, b, hb, r⟩ := hW.1 x h d
      exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, r⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hV.fix (cov_sub c Finset.subset_union_left) (fun y hy => le y (Finset.mem_union_left _ hy)) x h).ge
    · exact (hW.fix (cov_sub c Finset.subset_union_right) (fun y hy => le y (Finset.mem_union_right _ hy)) x h).ge

theorem core_zero : Core R n 0 := by
  refine ⟨{0}, ⟨fun x hx d => ?_, cov_id _, fun g _ _ x hx => ?_⟩, by simp⟩
  · obtain ⟨a, _, ha, -⟩ := d
    rw [show x = 0 by simpa using hx] at ha
    exact absurd ha not_lt_zero
  · rw [Finset.mem_singleton.1 hx]; exact zero_le

/-- The core is closed under sums. -/
theorem core_add {p q : O} (hp : Core R n p) (hq : Core R n q) : Core R n (p + q) := by
  obtain ⟨V, hV, pV⟩ := hp
  obtain ⟨W, hW, qW⟩ := hq
  have hU := minSet_union hV hW
  have p1 : p ∈ V ∪ W := Finset.mem_union_left _ pV
  have q1 : q ∈ V ∪ W := Finset.mem_union_right _ qW
  refine ⟨insert (p + q) (V ∪ W), ⟨fun x hx d => ?_, cov_id _, fun g c le x hx => ?_⟩, Finset.mem_insert_self _ _⟩
  · have old : x ∈ V ∪ W → ∃ a ∈ ((insert (p + q) (V ∪ W) : Finset O) : Set O), ∃ b ∈ ((insert (p + q) (V ∪ W) : Finset O) : Set O),
        a < x ∧ b < x ∧ a + b = x := fun h => by
      obtain ⟨a, ha, b, hb, r⟩ := hU.1 x h d
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, r⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | h
    · rcases (le_self_add : p ≤ p + q).lt_or_eq with l1 | e
      · rcases (le_add_self : q ≤ p + q).lt_or_eq with l2 | e
        · exact ⟨p, Finset.mem_insert_of_mem p1, q, Finset.mem_insert_of_mem q1, l1, l2, rfl⟩
        · exact old (e ▸ q1)
      · exact old (e ▸ p1)
    · exact old h
  · have fx := hU.fix (cov_sub c (Finset.subset_insert _ _)) fun y hy => le y (Finset.mem_insert_of_mem hy)
    rcases Finset.mem_insert.1 hx with rfl | h
    · have := c.add p (Finset.mem_insert_of_mem p1) q (Finset.mem_insert_of_mem q1) _ (Finset.mem_insert_self _ _) rfl
      rw [fx p p1, fx q q1] at this
      exact this.le
    · exact (fx x h).ge

theorem Value.core {H : O} (h : Value R n H) : Core R n H := let ⟨V, h1, h2, _⟩ := h; ⟨V, h1, h2⟩

/-- Above every point of the core there is an indecomposable value. -/
theorem exists_ind_value {x : O} (hx : Core R n x) : ∃ κ, x < κ ∧ Ind κ ∧ Value R n κ := by
  obtain ⟨V, hV, xV⟩ := hx
  let H := V.sup id
  have leH : ∀ y ∈ V, y ≤ H := fun y hy => Finset.le_sup (f := id) hy
  have HV : H ∈ V := by
    obtain ⟨y, hy, e⟩ := Finset.exists_mem_eq_sup V ⟨x, xV⟩ id
    exact (show H = y from e) ▸ hy
  have ne : ∃ κ, H < κ ∧ Ind κ := ⟨ω ^ (H + 1), (Order.lt_add_one_iff.2 le_rfl).trans_le (right_le_opow _ one_lt_omega0),
    (opow_pos _ omega0_pos).ne', isPrincipal_add_omega0_opow _⟩
  let κ := sInf {κ | H < κ ∧ Ind κ}
  obtain ⟨h1, h2⟩ : H < κ ∧ Ind κ := csInf_mem (s := {κ | H < κ ∧ Ind κ}) ne
  have h3 : ∀ y, H < y → Ind y → κ ≤ y := fun y a b => csInf_le' (s := {κ | H < κ ∧ Ind κ}) ⟨a, b⟩
  refine ⟨κ, (leH x xV).trans_lt h1, h2, insert κ V, ⟨fun y hy d => ?_, cov_id _, fun g c le y hy => ?_⟩,
    Finset.mem_insert_self _ _, fun y hy => ?_⟩
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | h
    · obtain ⟨a, b, l1, l2, e⟩ := d
      exact absurd e (Ind.not_split h2 l1 l2)
    · obtain ⟨a, ha, b, hb, r⟩ := hV.1 y h d
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, r⟩
  · have fx := hV.fix (cov_sub c (Finset.subset_insert _ _)) fun z hz => le z (Finset.mem_insert_of_mem hz)
    rcases Finset.mem_insert.1 hy with rfl | h
    · refine h3 _ ?_ (c.ind _ (Finset.mem_insert_self _ _) h2)
      have := c.mono H (Finset.mem_insert_of_mem HV) _ (Finset.mem_insert_self _ _) h1
      rwa [fx H HV] at this
    · exact (fx y h).ge
  · rcases Finset.mem_insert.1 hy with rfl | h
    · exact le_rfl
    · exact ((leH y h).trans_lt h1).le

theorem exists_fin_frame (hV : AddClosed (V : Set O)) :
    ∃ (η : Fin V.card → O) (tm : Fin V.card → List (Fin V.card)), Frame V η tm := by
  have rng : ∀ x, x ∈ V ↔ ∃ i, (V.orderEmbOfFin rfl) i = x := fun x => by
    have e : x ∈ Set.range (V.orderEmbOfFin rfl) ↔ x ∈ V := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨tm, F⟩ := exists_frame hV (V.orderEmbOfFin rfl).strictMono rng
  exact ⟨_, tm, F⟩

/-- The terms of the normal form of a point of the core lie in the core; so do the rests. -/
theorem core_rest {κ x : O} (hκ : Ind κ) (hx : x < κ) (h : Core R n (κ + x)) : Core R n x := by
  obtain ⟨V, hV, mem⟩ := h
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  obtain ⟨i, hi⟩ := (F.rng _).1 mem
  have sum := F.sum i
  rw [hi] at sum
  have srt := F.srt i
  have ind := F.ind i
  have pos : 0 < κ + x := (pos_iff_ne_zero.2 hκ.1).trans_le le_self_add
  have cr : ∀ L : List (Fin V.card), Core R n (L.map η).sum := fun L => by
    induction L with
    | nil => exact core_zero
    | cons s L ih => rw [List.map_cons, List.sum_cons]; exact core_add ⟨V, hV, F.mem s⟩ ih
  cases e : tm i with
  | nil => rw [e] at sum; simp only [List.map_nil, List.sum_nil] at sum; exact absurd sum pos.ne
  | cons s L =>
    rw [e] at sum srt ind
    rw [List.map_cons, List.sum_cons] at sum
    have hs : Ind (η s) := ind s (by simp)
    have es : η s = κ := by
      rcases lt_trichotomy (η s) κ with l | h | l
      · -- all terms lie below `κ`
        have all : ∀ M : List (Fin V.card), (∀ t ∈ M, η t < κ) → (M.map η).sum < κ := fun M => by
          induction M with
          | nil => intro _; simpa using pos_iff_ne_zero.2 hκ.1
          | cons t M ih =>
            intro hM
            rw [List.map_cons, List.sum_cons]
            exact hκ.2 (hM t (by simp)) (ih fun u hu => hM u (by simp [hu]))
        have := all (s :: L) fun t ht => by
          rcases List.mem_cons.1 ht with rfl | ht
          · exact l
          · exact (F.inc.monotone ((List.pairwise_cons.1 srt).1 t ht)).trans_lt l
        rw [List.map_cons, List.sum_cons, sum] at this
        exact absurd this (le_self_add : κ ≤ κ + x).not_gt
      · exact h
      · have h1 : κ + x < η s := hs.2 l (hx.trans l)
        have h2 : η s ≤ κ + x := by rw [← sum]; exact le_self_add
        exact absurd h1 h2.not_gt
    rw [es] at sum
    rw [← add_left_cancel sum]
    exact cr L

/-- Above a hard wall `κ` all `κ + x`, `x < κ`, are hard walls. -/
theorem add_wall (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {κ x : O} (hw : HardWall R κ) (hx : x < κ) :
    HardWall R (κ + x) := by
  intro u hu y hy r
  have iu : Ind u := principal_of_row hR h1 r (hu.trans_lt hy)
  have : u ≤ κ := by
    by_contra l
    have l := not_le.1 l
    exact (iu.2 l (hx.trans l)).not_ge hu
  exact hw u this y (le_self_add.trans_lt hy) r

/-- **A value is a hard wall.** -/
theorem Value.wall (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {H : O} (h : Value R n H) : HardWall R H := by
  obtain ⟨V, hV, HV, top⟩ := h
  intro u hu y hy r
  have iu : Ind u := principal_of_row hR h1 r (hu.trans_lt hy)
  have u0 : 0 < u := pos_iff_ne_zero.2 iu.1
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  obtain ⟨m, hm⟩ := (F.rng H).1 HV
  -- the first term of `H` is `≥ u`
  have ex : ∃ i, Ind (η i) ∧ u ≤ η i := by
    by_contra no
    push Not at no
    have all : ∀ M : List (Fin V.card), (∀ t ∈ M, Ind (η t)) → (M.map η).sum < u := fun M => by
      induction M with
      | nil => intro _; simpa using u0
      | cons t M ih =>
        intro hM
        rw [List.map_cons, List.sum_cons]
        exact iu.2 (no t (hM t (by simp))) (ih fun u hu => hM u (by simp [hu]))
    have := all _ (F.ind m)
    rw [F.sum, hm] at this
    exact this.not_ge hu
  obtain ⟨a, ⟨ia, ua⟩, first⟩ := exmin ex
  let v : Fin V.card → O := fun i => if η i < u then η i else 0
  have vlt : ∀ i, v i < u := fun i => by
    dsimp only [v]; split
    · assumption
    · exact u0
  have ylt : ∀ i, η i < y := fun i => (top _ (F.mem i)).trans_lt hy
  have low : ∀ i, Ind (η i) → i < a → η i < u := fun i hi h => not_le.1 fun h' => first i h ⟨hi, h'⟩
  have eq : ∀ w : Fin V.card → O, ∀ i, Ind (η i) → i < a → jn a v w i = η i := fun w i hi h => by simp [jn, v, h, low i hi h]
  have big : ∀ i, Ind (η i) → jn a v η i = η i := fun i hi => by
    by_cases h : i < a
    · exact eq η i hi h
    · simp [jn, h]
  have hh : ∀ x, hat tm (jn a v η) x = η x := fun x => by
    rw [← F.sum x]; unfold hat; congr 1
    exact List.map_congr_left fun t ht => big t (F.ind x t ht)
  have st : Sg R n 1 (Fin V.card) fun β v => ∃ w : Fin V.card → O, (∀ j, w j < β) ∧
      Gd R n η tm (fun _ => True) (fun _ => True) (fun _ => True) β (jn a v w) :=
    (Sg.ex (κ := Fin V.card) (F := fun β v => Gd R n η tm (fun _ => True) (fun _ => True) (fun _ => True) β
      (jn a (fun i => v (.inl i)) fun i => v (.inr i))) (sg_gd2 _ _ _ a Sum.inl Sum.inr)).congr fun _ _ _ _ => Iff.rfl
  obtain ⟨w, hw, G1, G2⟩ := (Sg.transfer hR le_rfl h1 st u0 r vlt).2 ⟨η, ylt, by
    refine ⟨(F.ab.mono fun i hi => hi.2).congr fun i hi => (big i hi.2).symm, fun x _ => ?_⟩
    rw [hh x]
    exact ⟨ylt x, fun i hi k rk => by rw [big i hi.2.1]; exact rk⟩⟩
  refine F.glue hR h1 hV.2 (jn a v w) (G1.mono fun i hi => ⟨trivial, hi⟩) (fun i hi => ?_) a ia ?_ ?_ ?_
  · by_cases h : i < a
    · exact (eq w i hi h).le
    · rw [show jn a v w i = w i by simp [jn, h]]
      exact (hw i).le.trans (ua.trans (F.inc.monotone (not_lt.1 h)))
  · rw [show jn a v w a = w a by simp [jn]]; exact (hw a).trans_le ua
  · intro i x hi ix _ k k1 kn rk
    have := (G2 x trivial).2 i ⟨trivial, hi, ix⟩ ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at this
    exact this rk
  · intro i x hi hx ix _ _ k k2 kn rk
    have := (G2 x trivial).2 i ⟨trivial, hi, ix⟩ ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega, F.hat_ind hx] at this
    exact this rk

/-- **A hard wall in the core is a value.** -/
theorem value_of_wall (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {H : O} (hw : HardWall R H) (hc : Core R n H) :
    Value R n H := by
  obtain ⟨V, hV, HV⟩ := hc
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  let V' := V.filter (· ≤ H)
  have mem' : ∀ x, x ∈ V' ↔ x ∈ V ∧ x ≤ H := fun x => Finset.mem_filter
  have cl' : AddClosed (V' : Set O) := fun x hx d => by
    obtain ⟨xV, xH⟩ := (mem' x).1 (Finset.mem_coe.1 hx)
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hV.1 x xV d
    exact ⟨a, Finset.mem_coe.2 ((mem' a).2 ⟨ha, l1.le.trans xH⟩), b, Finset.mem_coe.2 ((mem' b).2 ⟨hb, l2.le.trans xH⟩), l1, l2, e⟩
  refine ⟨V', ⟨cl', cov_id _, fun g c le => ?_⟩, (mem' H).2 ⟨HV, le_rfl⟩, fun x hx => ((mem' x).1 hx).2⟩
  by_contra no
  push Not at no
  -- the least point that `g` moves is indecomposable
  have ex : ∃ i, η i ≤ H ∧ g (η i) < η i := by
    obtain ⟨x, hx, l⟩ := no
    obtain ⟨xV, xH⟩ := (mem' x).1 hx
    obtain ⟨i, rfl⟩ := (F.rng x).1 xV
    exact ⟨i, xH, l⟩
  obtain ⟨c0, ⟨cH, cl⟩, first⟩ := exmin ex
  have m' : ∀ i, η i ≤ H → η i ∈ V' := fun i h => (mem' _).2 ⟨F.mem i, h⟩
  have ic : Ind (η c0) := by
    by_contra hi
    have h0 : η c0 ≠ 0 := fun h => by rw [h] at cl; exact absurd cl not_lt_zero
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := cl' _ (m' c0 cH) (split h0 hi)
    have fixed : ∀ z ∈ V', z < η c0 → g z = z := fun z hz l => by
      obtain ⟨j, rfl⟩ := (F.rng z).1 ((mem' z).1 hz).1
      refine le_antisymm (le _ hz) (not_lt.1 fun h => first j (F.inc.lt_iff_lt.1 l) ⟨((mem' _).1 hz).2, h⟩)
    have := c.add a ha b hb _ (m' c0 cH) e
    rw [fixed a ha l1, fixed b hb l2, e] at this
    exact cl.ne this.symm
  let G : Fin V.card → O := fun i => if η i ≤ H then g (η i) else η i
  have G1 : ∀ i, η i ≤ H → G i = g (η i) := fun i h => if_pos h
  have G2 : ∀ i, ¬ η i ≤ H → G i = η i := fun i h => if_neg h
  have Gle : ∀ i, G i ≤ η i := fun i => by
    by_cases h : η i ≤ H
    · rw [G1 i h]; exact le _ (m' i h)
    · exact (G2 i h).le
  have hG : Ab (fun i => Ind (η i)) G := by
    intro i hi
    have p : 0 < G i := by
      by_cases h : η i ≤ H
      · rw [G1 i h]; exact pos_iff_ne_zero.2 (c.ind _ (m' i h) hi).1
      · rw [G2 i h]; exact pos_iff_ne_zero.2 hi.1
    refine ⟨p, fun j hj ij => ?_⟩
    by_cases h : η j ≤ H
    · have h' := (F.inc ij).le.trans h
      rw [G1 i h', G1 j h]; exact (c.ind _ (m' j h) hj).absorb (c.mono _ (m' i h') _ (m' j h) (F.inc ij))
    · rw [G2 j h]; exact hj.absorb ((Gle i).trans_lt (F.inc ij))
  have ceq : ∀ x i, η i = x → η i ≤ H → g (η i) = hat tm G i := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rintro i rfl iH
      by_cases h0 : η i = 0
      · have : tm i = [] := by
          by_contra ne
          have := F.ab.pos (F.ind i) ne
          rw [F.sum, h0] at this; exact this.false
        have mz := m' i iH
        rw [h0] at mz ⊢
        rw [c.zero mz, hat, this]; simp
      by_cases hi : Ind (η i)
      · rw [F.hat_ind hi, G1 i iH]
      obtain ⟨a, ha, b, hb, l1, l2, e⟩ := cl' _ (m' i iH) (split h0 hi)
      obtain ⟨j, rfl⟩ := (F.rng a).1 ((mem' a).1 ha).1
      obtain ⟨l, rfl⟩ := (F.rng b).1 ((mem' b).1 hb).1
      rw [← F.hat_add hG e, ← ih _ l1 j rfl ((mem' _).1 ha).2, ← ih _ l2 l rfl ((mem' _).1 hb).2]
      exact (c.add _ ha _ hb _ (m' i iH) e).symm
  refine F.glue hR h1 hV.2 G hG (fun i _ => Gle i) c0 ic (by rw [G1 c0 cH]; exact cl) ?_ ?_
  · intro i x _ ix l k k1 kn rk
    have iH : η i ≤ H := by by_contra h; rw [G2 i h] at l; exact l.false
    by_cases xH : η x ≤ H
    · rw [← ceq _ x rfl xH, G1 i iH]; exact c.row _ (m' i iH) _ (m' x xH) k k1 kn rk
    · exact (hw _ iH _ (not_le.1 xH) (presented_row_down hR h1 kn k1 rk)).elim
  · intro i x _ _ ix _ l k k2 kn rk
    have xH : η x ≤ H := by by_contra h; rw [G2 x h] at l; exact l.false
    have iH := (F.inc ix).le.trans xH
    rw [G1 i iH, G1 x xH]; exact c.row _ (m' i iH) _ (m' x xH) k (one_le_two.trans k2) kn rk

/-- **The values are the hard walls in the core.** -/
theorem value_iff (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {H : O} : Value R n H ↔ HardWall R H ∧ Core R n H :=
  ⟨fun h => ⟨h.wall hR h1, h.core⟩, fun h => value_of_wall hR h1 h.1 h.2⟩

/-- **A gap `x` of the core gives a hard wall `κ + x` below a point of the core that is no value.** -/
theorem gap_wall (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {x c : O} (hc : Core R n c) (xc : x < c) (hx : ¬ Core R n x) :
    ∃ κ, Ind κ ∧ Value R n κ ∧ x < κ ∧ HardWall R (κ + x) ∧ ¬ Value R n (κ + x) ∧ ∃ c', Core R n c' ∧ κ + x < c' := by
  obtain ⟨κ, h2, h3, h4⟩ := exists_ind_value hc
  obtain ⟨κ', h5, h6, h7⟩ := exists_ind_value h4.core
  have xκ := xc.trans h2
  exact ⟨κ, h3, h4, xκ, add_wall hR h1 (h4.wall hR h1) xκ, fun h => hx (core_rest h3 xκ h.core), κ', h7.core,
    h6.2 h5 (xκ.trans h5)⟩

/-- **With addition the hard walls below the supremum of the core are the values exactly if the core has no gap.** -/
theorem walls_are_values_iff (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) :
    (∀ H, (∃ c, Core R n c ∧ H < c) → (HardWall R H ↔ Value R n H)) ↔ ∀ x, (∃ c, Core R n c ∧ x < c) → Core R n x := by
  constructor
  · rintro h x ⟨c, hc, xc⟩
    by_contra no
    obtain ⟨κ, -, -, -, h2, h3, h4⟩ := gap_wall hR h1 hc xc no
    exact h3 ((h _ h4).1 h2)
  · exact fun h H hH => ⟨fun hw => value_of_wall hR h1 hw (h H hH), fun hv => hv.wall hR h1⟩

/-! ### Comparison with the core by isomorphic copies -/

/-- Minimal coverings add no relation. -/
def Exact (R : Rows) (n : ℕ) : Prop := ∀ (U : Finset O) (f : O → O), AddClosed (U : Set O) → AMin R n U f →
  ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → (R k (f x) (f y) ↔ R k x y)

/-- An additive covering reflects sums. -/
lemma add_iff (hU : AddClosed (U : Set O)) (c : ACov R n U f) {x y z : O} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    f x + f y = f z ↔ x + y = z := by
  refine ⟨fun h => ?_, c.add x hx y hy z hz⟩
  obtain ⟨η, tm, F⟩ := exists_fin_frame hU
  obtain ⟨i, rfl⟩ := (F.rng x).1 hx
  obtain ⟨j, rfl⟩ := (F.rng y).1 hy
  obtain ⟨l, rfl⟩ := (F.rng z).1 hz
  have hd : ∀ s ∈ tm i ++ tm j, Ind (η s) := fun s hs => (List.mem_append.1 hs).elim (F.ind i s) (F.ind j s)
  obtain ⟨M, h1, h2, h3⟩ := norm _ _ hd
  have e1 : ∀ g : Fin U.card → O, hat tm g i + hat tm g j = ((tm i ++ tm j).map g).sum := fun g => by simp [hat]
  have ab := F.cov_ab c
  rw [F.cov_eq c i, F.cov_eq c j, F.cov_eq c l, e1, h3 _ ab] at h
  have : η i + η j = (M.map η).sum := by rw [← h3 η F.ab, ← e1 η, hat, hat, F.sum, F.sum]
  rw [this]
  rcases tri (fun i => Ind (η i)) M (tm l) h1 (F.srt l) (fun s hs => hd s (h2 s hs)) (F.ind l) with e | e | e
  · rw [e, F.sum]
  · exact absurd h (e _ ab).ne
  · exact absurd h (e _ ab).ne'

theorem core_eq_of_exact (hR : presents (· ≤ n) true R) (E : Exact R n) (x : O) : Core R n x ↔ x ∈ sourceCore n true R := by
  constructor
  · rintro ⟨V, hV, xV⟩
    let e := V.orderEmbOfFin rfl
    have mem : ∀ i, e i ∈ V := V.orderEmbOfFin_mem rfl
    have rng : ∀ x, x ∈ V ↔ ∃ i, e i = x := fun x => by
      have h : x ∈ Set.range e ↔ x ∈ V := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
      exact h.symm
    have cl : AddClosed (Set.range e) := by
      rw [show Set.range e = (V : Set O) from Finset.range_orderEmbOfFin V rfl]; exact hV.1
    refine ⟨V.card, _, e, ⟨⟨e.strictMono, fun _ => cl, rfl⟩, fun g hg le => ?_⟩, (rng x).1 xV⟩
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨d1, d2⟩ := signedDiagram_exact.1 g3
    obtain ⟨d2, d3⟩ := d2 rfl
    let G : O → O := fun x => if h : ∃ i, e i = x then g h.choose else x
    have eG : ∀ i, G (e i) = g i := fun i => by
      have h : ∃ j, e j = e i := ⟨i, rfl⟩
      simp only [G, h, dif_pos]
      exact congrArg g (e.injective h.choose_spec)
    have c : ACov R n V G := by
      refine ⟨?_, fun h0 => ?_, ?_, ?_, ?_⟩
      · intro x hx y hy xy
        obtain ⟨i, rfl⟩ := (rng x).1 hx
        obtain ⟨j, rfl⟩ := (rng y).1 hy
        rw [eG, eG]; exact g1 (e.lt_iff_lt.1 xy)
      · obtain ⟨i, hi⟩ := (rng 0).1 h0
        rw [← hi, eG, (d2 i).2 hi, hi]
      · intro x hx y hy z hz h
        obtain ⟨i, rfl⟩ := (rng x).1 hx
        obtain ⟨j, rfl⟩ := (rng y).1 hy
        obtain ⟨l, rfl⟩ := (rng z).1 hz
        rw [eG, eG, eG]; exact (d3 i j l).2 h
      · intro x hx hi
        obtain ⟨i, rfl⟩ := (rng x).1 hx
        rw [eG]
        by_contra no
        have h0 : g i ≠ 0 := fun h => hi.1 ((d2 i).1 h)
        obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, l1, l2, h⟩ := g2 rfl (g i) ⟨i, rfl⟩ (split h0 no)
        exact Ind.not_split hi (e.lt_iff_lt.2 (g1.lt_iff_lt.1 l1)) (e.lt_iff_lt.2 (g1.lt_iff_lt.1 l2)) ((d3 a b i).1 h)
      · intro x hx y hy k k1 kn r
        obtain ⟨i, rfl⟩ := (rng x).1 hx
        obtain ⟨j, rfl⟩ := (rng y).1 hy
        rw [eG, eG]; exact (d1 ⟨k, by omega⟩ i j).2 r
    funext i
    have := hV.fix c (fun x hx => by obtain ⟨i, rfl⟩ := (rng x).1 hx; rw [eG]; exact le i) _ (mem i)
    rwa [eG] at this
  · rintro ⟨m, d, h, ⟨⟨h1, h2, h3⟩, hmin⟩, ⟨i0, rfl⟩⟩
    let V : Finset O := Finset.univ.image h
    have mem : ∀ i, h i ∈ V := fun i => Finset.mem_image_of_mem h (Finset.mem_univ i)
    have co : (V : Set O) = Set.range h := by simp [V]
    have cl : AddClosed (V : Set O) := by rw [co]; exact h2 rfl
    refine ⟨V, ⟨cl, cov_id _, fun g c le x hx => ?_⟩, mem i0⟩
    obtain ⟨u, hu, ug⟩ := exists_min_below c
    have ex := E V u cl hu
    have key : (fun i => u (h i)) = h := by
      refine hmin _ ⟨fun i j ij => hu.1.mono _ (mem i) _ (mem j) (h1 ij), fun _ => ?_, ?_⟩
        fun i => (ug _ (mem i)).trans (le _ (mem i))
      · rintro _ ⟨i, rfl⟩ d
        by_cases h0 : h i = 0
        · obtain ⟨a, _, l, -⟩ := d
          have z : u (h i) = 0 := by rw [h0]; exact hu.1.zero (h0 ▸ mem i)
          simp only [z] at l; exact absurd l not_lt_zero
        have ni : ¬ Ind (h i) := fun hi => by
          obtain ⟨a, b, l1, l2, e⟩ := d
          exact Ind.not_split (hu.1.ind _ (mem i) hi) l1 l2 e
        obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, l1, l2, e⟩ := h2 rfl (h i) ⟨i, rfl⟩ (split h0 ni)
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hu.1.mono _ (mem a) _ (mem i) l1, hu.1.mono _ (mem b) _ (mem i) l2,
          hu.1.add _ (mem a) _ (mem b) _ (mem i) e⟩
      · rw [← h3]
        refine signedDiagram_exact.2 ⟨fun k i j => ?_, fun _ => ⟨fun i => ⟨fun z => ?_, fun z => ?_⟩, fun i j l => ?_⟩⟩
        · rcases Nat.eq_zero_or_pos k.val with k0 | k0
          · rw [k0, hR.1, hR.1]
            exact ⟨fun l => not_lt.1 fun l' => (hu.1.mono _ (mem j) _ (mem i) l').not_ge l, fun l => by
              rcases l.eq_or_lt with e | l
              · rw [e]
              · exact (hu.1.mono _ (mem i) _ (mem j) l).le⟩
          · exact ex _ (mem i) _ (mem j) k k0 (by omega)
        · by_contra ne
          have : u (h i) + u (h i) = u (h i) := by rw [z, add_zero]
          have := (add_iff cl hu.1 (mem i) (mem i) (mem i)).1 this
          exact ne (add_left_cancel (this.trans (add_zero _).symm))
        · rw [z]; exact hu.1.zero (z ▸ mem i)
        · exact add_iff cl hu.1 (mem i) (mem j) (mem l)
    have m2 : x ∈ Set.range h := by rw [← co]; exact hx
    obtain ⟨i, rfl⟩ := m2
    exact (congrFun key i).ge.trans (ug _ (mem i))

/-- For order 3 the core by coverings is the core by isomorphic copies. -/
theorem core_eq (hR : presents (· ≤ 3) true R) (x : O) : Core R 3 x ↔ x ∈ sourceCore 3 true R :=
  core_eq_of_exact hR (fun _ _ hU m => minimal_exact_add hR hU m) x

/-- The same for order 2. -/
theorem core_eq_two (hR : presents (· ≤ 2) true R) (x : O) : Core R 2 x ↔ x ∈ sourceCore 2 true R :=
  core_eq_of_exact hR (fun _ _ hU m => minimal_exact_add_two hR hU m) x

/-- The image of a minimal covering is a least set. -/
theorem image_minSet (hU : AddClosed (U : Set O)) (m : AMin R n U f) : MinSet R n (U.image f) := by
  have mem : ∀ {x}, x ∈ U → f x ∈ U.image f := fun h => Finset.mem_image_of_mem f h
  refine ⟨fun z hz d => ?_, cov_id _, fun g c le z hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have h0 : x ≠ 0 := fun h => by
      obtain ⟨a, _, l, -⟩ := d
      rw [h, m.1.zero (h ▸ hx)] at l; exact absurd l not_lt_zero
    have ni : ¬ Ind x := fun hi => by
      obtain ⟨a, b, l1, l2, e⟩ := d
      exact Ind.not_split (m.1.ind x hx hi) l1 l2 e
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hU x hx (split h0 ni)
    exact ⟨_, mem ha, _, mem hb, m.1.mono a ha x hx l1, m.1.mono b hb x hx l2, m.1.add a ha b hb x hx e⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine m.2 (g ∘ f) ⟨fun x hx y hy l => c.mono _ (mem hx) _ (mem hy) (m.1.mono x hx y hy l), fun h => ?_, ?_, ?_, ?_⟩
      (fun y hy => le _ (mem hy)) x hx
    · have := m.1.zero h
      exact (congrArg g this).trans (c.zero (this ▸ mem h))
    · exact fun x hx y hy z hz e => c.add _ (mem hx) _ (mem hy) _ (mem hz) (m.1.add x hx y hy z hz e)
    · exact fun x hx i => c.ind _ (mem hx) (m.1.ind x hx i)
    · exact fun x hx y hy k k1 kn r => c.row _ (mem hx) _ (mem hy) k k1 kn (m.1.row x hx y hy k k1 kn r)

/-- **Order 3 with addition: below every covering of a closed finite set there is an isomorphic copy, and it lies in the core.** -/
theorem exists_copy (hR : presents (· ≤ 3) true R) (hU : AddClosed (U : Set O)) (c : ACov R 3 U f) :
    ∃ u, AMin R 3 U u ∧ (∀ x ∈ U, u x ≤ f x) ∧ (∀ x ∈ U, u x ∈ sourceCore 3 true R) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ 3 → (R k (u x) (u y) ↔ R k x y)) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, u x + u y = u z ↔ x + y = z := by
  obtain ⟨u, m, le⟩ := exists_min_below c
  exact ⟨u, m, le, fun x hx => (core_eq hR _).1 ⟨_, image_minSet hU m, Finset.mem_image_of_mem u hx⟩,
    minimal_exact_add hR hU m, fun x hx y hy z hz => add_iff hU m.1 hx hy hz⟩

#print axioms value_iff
#print axioms walls_are_values_iff
#print axioms core_eq
#print axioms exists_copy

end LogicUnity.CrossRepo.RoadWallsAddCore
