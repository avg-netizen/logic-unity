import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinPat

/-!
# The patterns with products and their translation have the same least copies

`red`: in a minimal copy the marks have no gap that the pattern does not ask for. `min_places`: so the numbers of the marks are those that the pattern
fixes. `down_tr`, `down_new`: below every copy of a pattern lies a copy of its translation, and below every copy of the translation one of the pattern.
`least_tr`: so both have the same least copies.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### The iterates along a well-order of any universe are well-ordered -/

/-- The exponent of a term as an ordinal, for a well-order of the seeds. -/
noncomputable def oe {I : Type v} [LinearOrder I] [WellFoundedLT I] (t : Nm I) : Ordinal.{v} :=
  ω ^ (ω : Ordinal.{v}) * (t.1.elim 0 fun i => typein (α := I) (· < ·) i + 1) + val t.2

theorem oe_right {I : Type v} [LinearOrder I] [WellFoundedLT I] : Right (nlt (I := I)) oe fun _ => True := by
  have go {p q a b : Ordinal.{v}} (ha : a < ω ^ (ω : Ordinal.{v})) (l : p < q) : ω ^ (ω : Ordinal.{v}) * p + a < ω ^ (ω : Ordinal.{v}) * q + b := by
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr ha) ?_
    have : ω ^ (ω : Ordinal.{v}) * p + ω ^ (ω : Ordinal.{v}) = ω ^ (ω : Ordinal.{v}) * (p + 1) := by rw [mul_add, mul_one]
    rw [this]
    exact (mul_le_mul_right (Order.add_one_le_of_lt l) _).trans le_self_add
  have same (p : Ordinal.{v}) (l l' : List ℕ) :
      ω ^ (ω : Ordinal.{v}) * p + val l < ω ^ (ω : Ordinal.{v}) * p + val l' ↔ val.{0} l < val l' := by
    rw [add_lt_add_iff_left, val_univ.{v}]
  have ty {i j : I} (l : i < j) : typein (α := I) (· < ·) i + 1 < typein (α := I) (· < ·) j + 1 :=
    Order.succ_lt_succ ((typein_lt_typein (· < ·)).mpr l)
  have pos (a : Ordinal.{v}) : 0 < a + 1 := lt_of_lt_of_le one_pos le_add_self
  intro t t' _ _
  rw [MainMeasExp.nlt_iff]
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · exact (same 0 l l').symm
  · exact iff_of_true trivial (go (MainMeasCalc.val_dl l) (pos _))
  · exact iff_of_false id (go (MainMeasCalc.val_dl l') (pos _)).asymm
  · rcases lt_trichotomy i j with c | rfl | c
    · exact iff_of_true (.inl c) (go (MainMeasCalc.val_dl l) (ty c))
    · exact ((or_iff_right (lt_irrefl i)).trans (and_iff_right rfl)).trans (same _ l l').symm
    · exact iff_of_false (by rintro (d | ⟨rfl, -⟩); exacts [lt_asymm c d, lt_irrefl _ c]) (go (MainMeasCalc.val_dl l') (ty c)).asymm

/-- **The iterates along well-orders are well-ordered**, also if the index order lies in another universe than θ. -/
theorem iter_wf {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I] [WellFoundedLT I] :
    WellFoundedLT ((plus r h).Iter I) := by
  choose nm hnm using all_named r h (I := I)
  refine StrictMono.wellFoundedLT (f := fun p => sm oe (nrm (nm p))) fun p q l => ?_
  rw [← hnm p, ← hnm q, ← cmp_iff] at l
  exact (ltG_iff oe_right (P := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) ((nrm_iff _).mp (nrm_idem _)).2 ((nrm_iff _).mp (nrm_idem _)).2).mp l

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem yh_low {n : ℕ} (x : Fin n → (plus r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 < 5) : yh r h x c hc ↔ fholds r h x (factx c hc) := by
  rw [yh, if_pos l]

theorem yh_tim {n : ℕ} (x : Fin n → (plus r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 = 5) :
    yh r h x c hc ↔ Tim r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) := by
  rw [yh, if_neg (by omega), if_pos l]

theorem yh_mark {n : ℕ} (x : Fin n → (plus r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 = 6) : yh r h x c hc ↔ Mark r h (x ⟨_, hc.1⟩) := by
  rw [yh, if_neg (by omega), if_neg (by omega), if_pos l]

theorem yh_next {n : ℕ} (x : Fin n → (plus r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 = 7) :
    yh r h x c hc ↔ Next r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) := by
  rw [yh, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem in_low {n : ℕ} {c : Cd} (hc : In n c) (l : c.1 < 5) : (factx c hc).In fun _ => False := by
  unfold factx
  split_ifs
  · trivial
  · trivial
  · omega

variable {D : Dat} {x : Fin D.1 → (plus r h).Iter I}

theorem Good.pos (G : Good D) : 0 < D.1 := (G.2.2.1 _ G.2.1).2.1.1

theorem Good.first (G : Good D) (H : CopY r h D x) : x ⟨0, G.pos⟩ = pt r h [(none, [])] := by
  have hc : In D.1 (3, 0, 0, 0) := (G.2.2.1 _ G.2.1).2.1
  have := (H _ G.2.1 hc).mpr rfl
  rw [yh_low r h x hc (by norm_num)] at this
  exact this

theorem Good.lt (G : Good D) {a : ℕ} (m : Mk D a) : a < D.1 := (G.2.2.1 _ m).2.1.1

theorem Good.lt' (G : Good D) {a : ℕ} (m : Qs D a) : a < D.1 := m.elim (fun e => e ▸ G.pos) G.lt

theorem Good.mark (G : Good D) (H : CopY r h D x) {a : ℕ} (m : Mk D a) : Mark r h (x ⟨a, G.lt m⟩) :=
  (yh_mark r h x (G.2.2.1 _ m).2.1 rfl).mp ((H _ m (G.2.2.1 _ m).2.1).mpr rfl)

/-- The places of 1 and of the marks in a copy. -/
theorem Good.places (G : Good D) (H : CopY r h D x) : ∃ w : ℕ → ℕ, w 0 = 0 ∧ (∀ a, Mk D a → 1 ≤ w a) ∧ ∀ a (q : Qs D a), x ⟨a, G.lt' q⟩ = qp r h (w a) := by
  classical
  have ex (a : ℕ) : ∃ v, (a = 0 → v = 0) ∧ (Mk D a → 1 ≤ v) ∧ ∀ q : Qs D a, x ⟨a, G.lt' q⟩ = qp r h v := by
    by_cases m : Mk D a
    · obtain ⟨j, e⟩ := G.mark r h H m
      have ne : a ≠ 0 := by
        rintro rfl
        have f := G.first r h H
        have : qp r h (j+1) = (qp r h 0 : (plus r h).Iter I) := e.symm.trans f
        exact absurd ((qp_strict r h).injective this) (Nat.succ_ne_zero j)
      exact ⟨j+1, fun z => absurd z ne, fun _ => by omega, fun _ => e⟩
    · by_cases z : a = 0
      · subst z; exact ⟨0, fun _ => rfl, fun k => absurd k m, fun _ => G.first r h H⟩
      · exact ⟨0, fun k => absurd k z, fun k => absurd k m, fun q => absurd q (by rintro (q | q); exacts [z q, m q])⟩
  choose w w1 w2 w3 using ex
  exact ⟨w, w1 0 rfl, w2, w3⟩

/-- What a fact `Next` says about the places. -/
theorem next_places (G : Good D) (H : CopY r h D x) {w : ℕ → ℕ} (hw : ∀ a (q : Qs D a), x ⟨a, G.lt' q⟩ = qp r h (w a)) {f : Cd × Bool}
    (hf : f ∈ D.2) (e : f.1.1 = 7) : f.2 = true ↔ w f.1.2.2.1 = w f.1.2.1 + 1 := by
  obtain ⟨-, hc, -, -, o⟩ := G.2.2.1 f hf
  obtain ⟨q1, q2⟩ := o e
  rw [← H f hf hc, yh_next r h x hc e, hw _ q1, hw _ (.inr q2), next_qp]

/-- The rounds stay below the places of every copy. -/
theorem vt_le (G : Good D) (H : CopY r h D x) {w : ℕ → ℕ} (w0 : w 0 = 0) (w1 : ∀ a, Mk D a → 1 ≤ w a)
    (hw : ∀ a (q : Qs D a), x ⟨a, G.lt' q⟩ = qp r h (w a)) : ∀ t a, Qs D a → (vt D t).getD a 0 ≤ w a
  | 0, a, _ => by simp [vt]
  | t+1, b, qb => by
    rw [vt, rd_get D _ (G.lt' qb)]
    refine foldr_max_le fun k hk => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hk
    unfold wt
    split_ifs with c1 c2
    · have qa := ((G.2.2.1 _ c1).2.2.2.2 rfl).1
      have := (next_places r h G H hw c1 rfl).mp rfl
      have ih := vt_le G H w0 w1 hw t a qa
      change w b = w a + 1 at this
      omega
    · obtain ⟨c2, c3⟩ := c2
      have qa := ((G.2.2.1 _ c2).2.2.2.2 rfl).1
      have mb := ((G.2.2.1 _ c2).2.2.2.2 rfl).2
      have ne : ¬ w b = w a + 1 := fun e => Bool.false_ne_true ((next_places r h G H hw c2 rfl).mpr e)
      have ih := vt_le G H w0 w1 hw t a qa
      have lt : w a < w b := by
        rcases c3 with rfl | ⟨f, hf, f1, f2, rfl, rfl⟩
        · rw [w0]; exact w1 b mb
        · have hc := (G.2.2.1 f hf).2.1
          have := (H f hf hc).mpr f1
          rw [yh_low r h x hc (by omega)] at this
          have e : factx f.1 hc = .base (.lt ⟨_, hc.1⟩ ⟨_, hc.2.1⟩) := by simp [factx, fact, f2]
          rw [e] at this
          have : x ⟨f.1.2.1, hc.1⟩ < x ⟨f.1.2.2.1, hc.2.1⟩ := this
          rw [hw _ qa, hw _ qb] at this
          exact (qp_strict r h).lt_iff_lt.mp this
      omega
    · omega

/-- **In a minimal copy the marks have no unnecessary gaps**: below the place of a mark, one of the next two places is taken. -/
theorem red (G : Good D) (M : Minimal (CopY r h D) x) {w : ℕ → ℕ} (w0 : w 0 = 0)
    (hw : ∀ a (q : Qs D a), x ⟨a, G.lt' q⟩ = qp r h (w a)) {b : ℕ} (mb : Mk D b) (w1 : 1 ≤ w b) : ∃ a, Qs D a ∧ (w a + 1 = w b ∨ w a + 2 = w b) := by
  have H := M.prop
  by_cases small : w b ≤ 2
  · exact ⟨0, .inl rfl, by omega⟩
  by_contra no
  push Not at no
  obtain ⟨E, hE⟩ : ∃ E, w b = E + 2 := ⟨w b - 2, by omega⟩
  have E1 : 1 ≤ E := by omega
  have no1 (a) (q : Qs D a) : w a ≠ E + 1 ∧ w a ≠ E := by have := no a q; omega
  obtain ⟨y, y1, y2, y3⟩ := collapse r h E1 x
  have x0 := G.first r h H
  have hc0 : In D.1 (3, 0, 0, 0) := (G.2.2.1 _ G.2.1).2.1
  have y0 : y ⟨0, G.pos⟩ = pt r h [(none, [])] := (y2 _ (in_low hc0 (by norm_num))).mp x0
  -- marks go to marks
  have mk (j) (hj : j ≠ E) (a : Fin D.1) : x a = pow r h j ↔ y a = pow r h (cl E j) := by
    have := y3 j hj ⟨0, G.pos⟩ a
    rw [x0, y0, mul_one', mul_one'] at this
    rw [eq_comm, this, eq_comm]
  have pl (a) (q : Qs D a) : y ⟨a, G.lt' q⟩ = qp r h (if w a ≤ E then w a else w a - 1) := by
    have e := hw a q
    have n := no1 a q
    cases k : w a with
    | zero =>
      rw [if_pos (Nat.zero_le _)]
      have : a = 0 := by
        rcases q with q | q
        · exact q
        · obtain ⟨j, hj⟩ := G.mark r h H q
          rw [e] at hj
          have := (qp_strict r h).injective (a₁ := w a) (a₂ := j+1) hj
          omega
      subst this; exact y0
    | succ j =>
      rw [k] at e n
      refine ((mk j (by omega) _).mp e).trans ?_
      unfold cl
      by_cases c : j < E
      · rw [if_pos c, if_pos (by omega)]; rfl
      · rw [if_neg c, if_neg (by omega)]
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rfl
  have cy : CopY r h D y := by
    intro f hf hc
    obtain ⟨o1, -, o5, o6, o7⟩ := G.2.2.1 f hf
    rw [← H f hf hc]
    by_cases l : f.1.1 < 5
    · rw [yh_low r h _ hc l, yh_low r h _ hc l]; exact (y2 _ (in_low hc l)).symm
    by_cases l5 : f.1.1 = 5
    · rw [yh_tim r h _ hc l5, yh_tim r h _ hc l5]
      have m := o5 l5
      obtain ⟨j, hj⟩ := G.mark r h H m
      have jE : j ≠ E := by
        rintro rfl
        have : w f.1.2.2.1 = j + 1 := (qp_strict r h).injective (((hw _ (.inr m)).symm.trans hj) : _ = qp r h (j+1))
        exact (no1 _ (.inr m)).1 this
      rw [hj, (mk j jE _).mp hj, tim_pow, tim_pow]
      exact (y3 j jE _ _).symm
    by_cases l6 : f.1.1 = 6
    · have hm (a : Fin D.1) : Mark r h (y a) → Mark r h (x a) := by
        rintro ⟨k, hk⟩
        obtain ⟨j, hj, e⟩ := cl_surj E k
        exact ⟨j, (mk j hj a).mpr (e ▸ hk)⟩
      rw [yh_mark r h _ hc l6, yh_mark r h _ hc l6]
      refine ⟨hm _, fun m => ?_⟩
      have := (H f hf hc).mp ((yh_mark r h _ hc l6).mpr m)
      have q := (o6 l6 this).1
      obtain ⟨j, hj⟩ := m
      refine ⟨cl E j, (mk j ?_ _).mp hj⟩
      rintro rfl
      have : w f.1.2.1 = j + 1 := (qp_strict r h).injective (((hw _ (.inr q)).symm.trans hj) : _ = qp r h (j+1))
      exact (no1 _ (.inr q)).1 this
    · have l7 : f.1.1 = 7 := by omega
      obtain ⟨q1, q2⟩ := o7 l7
      rw [yh_next r h _ hc l7, yh_next r h _ hc l7, hw _ q1, hw _ (.inr q2), pl _ q1, pl _ (.inr q2), next_qp, next_qp]
      have n1 := no1 _ q1
      have n2 := no1 _ (.inr q2)
      split_ifs <;> omega
  have eq : y = x := le_antisymm y1 (M.le_of_le cy y1)
  have := pl b (.inr mb)
  rw [eq, hw b (.inr mb), if_neg (by omega)] at this
  have := (qp_strict r h).injective this
  omega

/-- Marks have small places: a finite set of numbers that contains with each positive number one of the two before it. -/
theorem chain_bound {S : Finset ℕ} (H : ∀ k ∈ S, k ≠ 0 → k - 1 ∈ S ∧ 1 ≤ k ∨ k - 2 ∈ S ∧ 2 ≤ k) : ∀ k ∈ S, k ≤ 2 * (S.filter (· < k)).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases z : k = 0
    · omega
    have step (i : ℕ) (hi : i ∈ S) (l : i < k) (l' : k ≤ i + 2) : k ≤ 2 * (S.filter (· < k)).card := by
      have a := ih i l hi
      have : (S.filter (· < i)).card < (S.filter (· < k)).card := Finset.card_lt_card ⟨fun x hx => by
          rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans l⟩, fun s => by
          have := s (Finset.mem_filter.mpr ⟨hi, l⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
      omega
    rcases H k hk z with ⟨c, d⟩ | ⟨c, d⟩
    · exact step _ c (by omega) (by omega)
    · exact step _ c (by omega) (by omega)

/-- **The places in a minimal copy are those that the pattern fixes**, and they are at most twice the number of points. -/
theorem min_places (G : Good D) (M : Minimal (CopY r h D) x) : (∀ a (q : Qs D a), x ⟨a, G.lt' q⟩ = qp r h (kv D a)) ∧ kv D 0 = 0 ∧
    (∀ a, Mk D a → 1 ≤ kv D a) ∧ ∀ a, Qs D a → kv D a ≤ 2 * D.1 := by
  classical
  have H := M.prop
  obtain ⟨w, w0, w1, hw⟩ := G.places r h H
  -- the rounds reach the places
  have up : ∀ t b, Qs D b → w b ≤ t → w b ≤ (vt D t).getD b 0 := by
    intro t
    induction t with
    | zero => intro b _ l; omega
    | succ t ih =>
      intro b qb l
      by_cases z : w b = 0
      · omega
      have mb : Mk D b := qb.resolve_left fun e => z (e ▸ w0)
      -- a point one or two places before b, with a fact that counts
      have ex : ∃ a, Qs D a ∧ w a < w b ∧ w b ≤ wt D ((vt D t).getD a 0) a b := by
        have go (a) (qa : Qs D a) (l1 : w a < w b) (l2 : w b ≤ w a + 2) (l3 : w a + 1 = w b ∨ ¬ ∃ c, Qs D c ∧ w c + 1 = w b) :
            w b ≤ wt D ((vt D t).getD a 0) a b := by
          have i := ih a qa (by omega)
          have ne : a ≠ b := by rintro rfl; omega
          have dn := G.2.2.2 a (G.lt' qa) b (G.lt mb) qa mb ne
          by_cases c1 : ((7, a, b, b), true) ∈ D.2
          · have := (next_places r h G H hw c1 rfl).mp rfl
            change w b = w a + 1 at this
            rw [wt, if_pos c1]; omega
          · have c2 := dn.resolve_left c1
            have : ¬ w b = w a + 1 := fun e => Bool.false_ne_true ((next_places r h G H hw c2 rfl).mpr e)
            have sm : a = 0 ∨ Lt D a b := by
              rcases qa with qa | ma
              · exact .inl qa
              refine .inr ?_
              have F := (isFull_iff D).mp G.1
              have ind {c} (m : Mk D c) : (.ind ⟨c, G.lt m⟩, true) ∈ patx D :=
                mem_patx.mpr ⟨_, ((G.2.2.1 _ m).2.2.2.1 rfl rfl).2, ⟨G.lt m, G.lt m, G.lt m⟩, rfl⟩
              obtain ⟨s, hs⟩ := F.2 _ _ (fun e => ne (congrArg Fin.val e)) (ind ma) (ind mb)
              obtain ⟨f, hf, hc, e⟩ := mem_patx.mp hs
              obtain ⟨e1, e2⟩ := Prod.mk.inj e
              have e1 := e1.symm
              have k : f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b := by
                unfold factx fact at e1
                split_ifs at e1
                all_goals first
                  | (cases e1; done)
                  | (cases e1; exact ⟨by assumption, rfl, rfl⟩)
              refine ⟨f, hf, ?_, k⟩
              rw [← H f hf hc, yh_low r h x hc (by omega), e1]
              change x _ < x _
              rw [hw a (.inr ma), hw b (.inr mb)]
              exact (qp_strict r h) l1
            rw [wt, if_neg c1, if_pos ⟨c2, sm⟩]; omega
        by_cases c : ∃ c, Qs D c ∧ w c + 1 = w b
        · obtain ⟨a, qa, e⟩ := c
          exact ⟨a, qa, by omega, go a qa (by omega) (by omega) (.inl e)⟩
        · obtain ⟨a, qa, e⟩ := red r h G M w0 hw mb (by omega)
          have e : w a + 2 = w b := e.resolve_left fun e => c ⟨a, qa, e⟩
          exact ⟨a, qa, by omega, go a qa (by omega) (by omega) (.inr c)⟩
      obtain ⟨a, qa, -, le⟩ := ex
      rw [vt, rd_get D _ (G.lt' qb)]
      exact le.trans (le_foldr_max (List.mem_map.mpr ⟨a, List.mem_range.mpr (G.lt' qa), rfl⟩))
  -- the places are small
  have bd (a) (qa : Qs D a) : w a ≤ 2 * D.1 := by
    let S : Finset ℕ := ((Finset.range D.1).filter (Qs D)).image w
    have mS {b} (q : Qs D b) : w b ∈ S := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (G.lt' q), q⟩)
    have := chain_bound (S := S) (fun k hk z => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      have qb := (Finset.mem_filter.mp hb).2
      have mb : Mk D b := qb.resolve_left fun e => z (e ▸ w0)
      obtain ⟨c, qc, e⟩ := red r h G M w0 hw mb (by omega)
      rcases e with e | e
      · exact .inl ⟨by rw [← e]; exact mS qc, by omega⟩
      · exact .inr ⟨by rw [← e]; exact mS qc, by omega⟩) _ (mS qa)
    have c1 : (S.filter (· < w a)).card ≤ S.card := Finset.card_filter_le _ _
    have c2 : S.card ≤ D.1 := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
    omega
  have key (a) (qa : Qs D a) : kv D a = w a := le_antisymm (vt_le r h G H w0 w1 hw _ a qa) (up _ a qa (bd a qa))
  exact ⟨fun a q => by rw [key a q]; exact hw a q, by rw [key 0 (.inl rfl), w0], fun a m => by rw [key a (.inr m)]; exact w1 a m,
    fun a q => by rw [key a q]; exact bd a q⟩

/-- In a minimal copy of a pattern with n points the given marks are among ω^(ω^j), j < 2·n. -/
theorem marks_small (G : Good D) (M : Minimal (CopY r h D) x) {a : ℕ} (m : Mk D a) : ∃ j < 2 * D.1, x ⟨a, G.lt m⟩ = pow r h j := by
  obtain ⟨p1, -, p3, p4⟩ := min_places r h G M
  have a1 := p3 a m
  have a2 := p4 a (.inr m)
  have e := p1 a (.inr m)
  obtain ⟨j, hj⟩ : ∃ j, kv D a = j + 1 := ⟨kv D a - 1, by omega⟩
  rw [hj] at e
  exact ⟨j, by omega, e⟩

variable [WellFoundedLT I]

/-- **Below every copy of a pattern lies a copy of its translation.** -/
theorem down_tr (G : Good D) (H : CopY r h D x) : ∃ y ≤ x, CopY r h D y ∧ Cop r h (patx (tr D)) y := by
  have := iter_wf r h I
  obtain ⟨y, le, M⟩ := exists_minimal_le_of_wellFoundedLT (CopY r h D) x H
  refine ⟨y, le, M.prop, (cop_codes r h (tr D) y).mpr fun g hg hc => ?_⟩
  obtain ⟨pl, k0, k1, -⟩ := min_places r h G M
  have H := M.prop
  have y0 := G.first r h H
  have pw {a} (m : Mk D a) : y ⟨a, G.lt m⟩ = pow r h (kv D a - 1) := by
    have := pl a (.inr m)
    obtain ⟨j, hj⟩ : ∃ j, kv D a = j + 1 := ⟨kv D a - 1, by have := k1 a m; omega⟩
    rw [hj] at this ⊢; exact this
  have fits : Fits D := ⟨k0, fun f hf => ⟨fun e s => k1 _ ((G.2.2.1 f hf).2.2.2.1 e s).1, fun e => next_places r h G H pl hf e⟩⟩
  rcases mem_tr.mp hg with ⟨f, hf, hg⟩ | ⟨n, -⟩
  swap; · exact absurd fits n
  obtain ⟨o1, hc', o5, o6, o7⟩ := G.2.2.1 f hf
  have Hf := H f hf hc'
  unfold tf at hg
  split_ifs at hg with c1 c2 c3 c4
  · obtain rfl := List.mem_singleton.mp hg
    rw [← Hf, yh_low r h y hc' c1]; rfl
  · obtain rfl := List.mem_singleton.mp hg
    rw [← Hf, yh_tim r h y hc' c2]
    refine (fact_mul r h y hc).trans ?_
    rw [pw (o5 c2), tim_pow]
  · obtain rfl := List.mem_singleton.mp hg
    refine iff_of_true ((fact_mul r h y hc).mpr ?_) rfl
    rw [y0, mul_one', pw (o6 c3 c4).1]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    refine iff_of_false (fun k => ?_) Bool.false_ne_true
    have k := (fact_mul r h y hc).mp k
    rw [y0, mul_one'] at k
    exact c4 (Hf.mp ((yh_mark r h y hc' c3).mpr ⟨j, k.symm⟩))
  · exact absurd hg List.not_mem_nil

/-- **Below every copy of the translation lies a copy of the pattern.** -/
theorem down_new (G : Good D) (H : Cop r h (patx (tr D)) x) : ∃ y ≤ x, CopY r h D y := by
  have := iter_wf r h I
  obtain ⟨y, le, M⟩ := exists_minimal_le_of_wellFoundedLT (α := Fin D.1 → (plus r h).Iter I) (Cop r h (patx (tr D))) x H
  refine ⟨y, le, ?_⟩
  have H := (cop_codes r h (tr D) y).mp M.prop
  have p0 := G.pos
  have fits : Fits D := by
    by_contra n
    have := (H _ (mem_tr.mpr (.inr ⟨n, rfl⟩)) ⟨p0, p0, p0⟩).mpr rfl
    exact lt_irrefl _ (show y ⟨0, p0⟩ < y ⟨0, p0⟩ from this)
  have use {f g : Cd × Bool} (hf : f ∈ D.2) (hg : g ∈ tf D f) (hc : In D.1 g.1) : fholds r h y (factx g.1 hc) ↔ g.2 = true :=
    H g (mem_tr.mpr (.inl ⟨f, hf, hg⟩)) hc
  have y0 : y ⟨0, p0⟩ = pt r h [(none, [])] := by
    have := (use (g := ((3, 0, 0, 0), true)) G.2.1 (by simp [tf]) ⟨p0, p0, p0⟩).mpr rfl
    exact this
  have pw {a} (m : Mk D a) : y ⟨a, G.lt m⟩ = pow r h (kv D a - 1) := by
    have := (use (g := ((5 + (kv D a - 1), 0, a, 0), true)) m (by simp [tf]) ⟨p0, G.lt m, p0⟩).mpr rfl
    have := (fact_mul r h y (j := kv D a - 1) (a := 0) (b := a) (c := 0) ⟨p0, G.lt m, p0⟩).mp this
    rw [y0, mul_one'] at this
    exact this.symm
  have pl (a) (q : Qs D a) : y ⟨a, G.lt' q⟩ = qp r h (kv D a) := by
    by_cases m : Mk D a
    · obtain ⟨j, hj⟩ : ∃ j, kv D a = j + 1 := ⟨kv D a - 1, by have := (fits.2 _ m).1 rfl rfl; change 1 ≤ kv D a at this; omega⟩
      have := pw m
      rw [hj] at this ⊢; exact this
    · obtain rfl := q.resolve_right m
      rw [fits.1]; exact y0
  intro f hf hc
  obtain ⟨o1, -, o5, o6, o7⟩ := G.2.2.1 f hf
  by_cases c1 : f.1.1 < 5
  · rw [yh_low r h y hc c1]
    exact use hf (by rw [tf_old c1]; exact List.mem_singleton_self _) hc
  by_cases c2 : f.1.1 = 5
  · rw [yh_tim r h y hc c2, pw (o5 c2), tim_pow]
    refine (fact_mul r h y (j := kv D f.1.2.2.1 - 1) (a := f.1.2.1) (b := f.1.2.2.2) (c := 0) ⟨hc.1, hc.2.2, p0⟩).symm.trans ?_
    exact use (g := ((5 + (kv D f.1.2.2.1 - 1), f.1.2.1, f.1.2.2.2, 0), f.2)) hf (by simp [tf, c2]) ⟨hc.1, hc.2.2, p0⟩
  by_cases c3 : f.1.1 = 6
  · rw [yh_mark r h y hc c3]
    by_cases c4 : f.2 = true
    · exact iff_of_true ⟨_, pw (o6 c3 c4).1⟩ c4
    refine iff_of_false ?_ c4
    rintro ⟨J, hJ⟩
    -- the number is not small, so the power can be taken out
    have big : top D ≤ J := by
      by_contra l
      have hc2 : In D.1 (5 + J, 0, f.1.2.1, 0) := ⟨p0, hc.1, p0⟩
      have := use (g := ((5 + J, 0, f.1.2.1, 0), false)) hf (by simp [tf, c3, c4]; omega) hc2
      refine Bool.false_ne_true (this.mp ((fact_mul r h y hc2).mpr ?_))
      rw [y0, mul_one']; exact hJ.symm
    have t1 : 1 ≤ top D := by unfold top; omega
    obtain ⟨z, z1, z2, z3⟩ := collapse r h t1 y
    have z0 : z ⟨0, p0⟩ = pt r h [(none, [])] := (z2 _ (in_low (c := (3, 0, 0, 0)) ⟨p0, p0, p0⟩ (by norm_num))).mp y0
    have keep {j a b : ℕ} (l : j < top D) (ha : a < D.1) (hb : b < D.1) :
        imul r h j (z ⟨a, ha⟩) = z ⟨b, hb⟩ ↔ imul r h j (y ⟨a, ha⟩) = y ⟨b, hb⟩ := by
      have := z3 j (by omega) ⟨a, ha⟩ ⟨b, hb⟩
      rw [cl, if_pos l] at this
      exact this.symm
    have cz : Cop r h (patx (tr D)) z := by
      refine (cop_codes r h (tr D) z).mpr fun g hg hcg => ?_
      have hy := H g hg hcg
      rcases mem_tr.mp hg with ⟨f', hf', hg'⟩ | ⟨n, -⟩
      swap; · exact absurd fits n
      obtain ⟨-, hc', -⟩ := G.2.2.1 f' hf'
      unfold tf at hg'
      split_ifs at hg' with d1 d2 d3 d4
      · obtain rfl := List.mem_singleton.mp hg'
        rw [← hy]; exact (z2 _ (in_low hc' d1)).symm
      · obtain rfl := List.mem_singleton.mp hg'
        rw [← hy]
        refine (fact_mul r h z hcg).trans (Iff.trans ?_ (fact_mul r h y hcg).symm)
        exact keep (by have := kv_top D f'.1.2.2.1; omega) _ _
      · obtain rfl := List.mem_singleton.mp hg'
        rw [← hy]
        refine (fact_mul r h z hcg).trans (Iff.trans ?_ (fact_mul r h y hcg).symm)
        exact keep (by have := kv_top D f'.1.2.1; omega) _ _
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
        rw [← hy]
        refine (fact_mul r h z hcg).trans (Iff.trans ?_ (fact_mul r h y hcg).symm)
        exact keep (List.mem_range.mp hj) _ _
      · exact absurd hg' List.not_mem_nil
    have eq : z = y := le_antisymm z1 (M.le_of_le cz z1)
    -- the point is not the same
    have sh : ∀ k, k ≠ top D → (y ⟨_, hc.1⟩ = pow r h k ↔ y ⟨_, hc.1⟩ = pow r h (cl (top D) k)) := by
      intro k hk
      have := z3 k hk ⟨0, p0⟩ ⟨_, hc.1⟩
      rw [eq, y0, mul_one', mul_one'] at this
      rw [eq_comm, this, eq_comm]
    rcases Nat.eq_or_lt_of_le big with c | c
    · have := (sh (J+1) (by omega)).mpr (by rw [cl, if_neg (by omega)]; exact hJ)
      have := pow_inj r h (hJ.symm.trans this); omega
    · have := (sh J (by omega)).mp hJ
      have := pow_inj r h (hJ.symm.trans this)
      rw [cl, if_neg (by omega)] at this; omega
  · have c4 : f.1.1 = 7 := by omega
    obtain ⟨q1, q2⟩ := o7 c4
    rw [yh_next r h y hc c4, pl _ q1, pl _ (.inr q2), next_qp]
    exact ((fits.2 f hf).2 c4).symm

/-- **A pattern and its translation occur together and have the same least copies.** -/
theorem least_tr (G : Good D) :
    ((∃ y : Fin D.1 → (plus r h).Iter I, CopY r h D y) ↔ ∃ y : Fin D.1 → (plus r h).Iter I, Cop r h (patx (tr D)) y) ∧
    ∀ y : Fin D.1 → (plus r h).Iter I, (CopY r h D y ∧ ∀ z, CopY r h D z → y ≤ z) ↔
      (Cop r h (patx (tr D)) y ∧ ∀ z : Fin D.1 → (plus r h).Iter I, Cop r h (patx (tr D)) z → y ≤ z) := by
  refine ⟨⟨fun ⟨y, H⟩ => ?_, fun ⟨y, H⟩ => ?_⟩, fun y => ⟨fun ⟨H, L⟩ => ⟨?_, fun z hz => ?_⟩, fun ⟨H, L⟩ => ⟨?_, fun z hz => ?_⟩⟩⟩
  · obtain ⟨z, -, -, hz⟩ := down_tr r h G H; exact ⟨z, hz⟩
  · obtain ⟨z, -, hz⟩ := down_new r h G H; exact ⟨z, hz⟩
  · obtain ⟨z, le, c, hz⟩ := down_tr r h G H
    rwa [le_antisymm (L z c) le]
  · obtain ⟨z', le, c⟩ := down_new r h G hz
    exact (L z' c).trans le
  · obtain ⟨z, le, c⟩ := down_new r h G H
    obtain ⟨z', le', -, c'⟩ := down_tr r h G c
    rwa [le_antisymm ((L z' c').trans le') le]
  · obtain ⟨z', le, -, c⟩ := down_tr r h G hz
    exact (L z' c).trans le

end

end LogicUnity.CrossRepo.MainMeasFin
