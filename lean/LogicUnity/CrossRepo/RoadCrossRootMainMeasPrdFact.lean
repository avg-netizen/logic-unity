import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdTr

/-!
# The relations of the points, on names

Relations of the points of the iterates of (order, +, ·): `Add`, `Mul`, "indecomposable for sums" (`IndA`), "indecomposable for products" (`IndM`),
x^m = y for a letter x and a mark m (`PwT`), "closed" (`ClT`): y < p for all x < p with x^m = y.
* `indA_iff`, `indM_iff`: tests on names. `indM` holds for 2 and for the letters ω^(ω^f) only.
* `let_lt`, `let_eq`, `let_pw`, `let_cl`: the relations of the letters are those of their terms. Closed letters are ω and the seeds.
* `pw_val`: `PwT` is ordinal exponentiation, for almost all samples.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (AE W)
open LogicUnity.CrossRepo.MainMeasSum (plus ex ev term Tm Fine Over supp over_supp ex_right fine_nonempty val_append)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u v

section
variable {θ : Cardinal.{u}} {I : Type v} [LinearOrder I]

theorem fine_mono {h : ℵ₀ < θ} {F F' : Finset I} {s : I → Pt θ} (g : Fine h F s) (l : F' ⊆ F) : Fine h F' s :=
  ⟨fun i hi => g.1 i (l hi), fun i hi j hj => g.2 i (l hi) j (l hj)⟩

theorem supp_mono {L L' : Tm I} (l : L ⊆ L') : supp L ⊆ supp L' := by
  intro i hi
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi ⊢
  obtain ⟨t, ht, e⟩ := hi
  exact ⟨t, l ht, e⟩

variable (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The order of two points at one good sample. -/
theorem lt_fine {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {N N' : Tx I} (a : supp N.flatten ⊆ F) (b : supp N'.flatten ⊆ F) :
    ptx r h N < ptx r h N' ↔ evx s N < evx s N' := by
  rw [← cmpx_iff]
  refine cmpx_fine (h := h) (fine_mono g fun i hi => ?_)
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
  obtain ⟨t, ht, e⟩ := hi
  rcases List.mem_append.mp ht with ht | ht
  exacts [a (over_supp _ ht i e), b (over_supp _ ht i e)]

theorem le_fine {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {N N' : Tx I} (a : supp N.flatten ⊆ F) (b : supp N'.flatten ⊆ F) :
    ptx r h N ≤ ptx r h N' ↔ evx s N ≤ evx s N' := by rw [← not_lt, lt_fine r h g b a, not_lt]

theorem eq_fine {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {N N' : Tx I} (a : supp N.flatten ⊆ F) (b : supp N'.flatten ⊆ F) :
    ptx r h N = ptx r h N' ↔ evx s N = evx s N' := by rw [le_antisymm_iff, le_fine r h g a b, le_fine r h g b a, ← le_antisymm_iff]

include r in
/-- A good sample for three names. -/
theorem three (N N' K : Tx I) : ∃ (F : Finset I) (s : I → Pt θ), Fine h F s ∧ supp N.flatten ⊆ F ∧ supp N'.flatten ⊆ F ∧ supp K.flatten ⊆ F := by
  classical
  obtain ⟨s, g⟩ := fine_nonempty r h (supp N.flatten ∪ (supp N'.flatten ∪ supp K.flatten))
  exact ⟨_, s, g, Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right, Finset.subset_union_right.trans Finset.subset_union_right⟩

theorem over_fl {N : Tx I} {F : Finset I} (a : supp N.flatten ⊆ F) : ∀ L ∈ N, ∀ t ∈ L, Over F t := fun L hL _ ht i hi =>
  a (over_supp N.flatten (List.mem_flatten.mpr ⟨L, hL, ht⟩) i hi)

/-- Names with the same values at good samples. -/
theorem ptx_eq {N N' : Tx I} (H : ∀ (F : Finset I) (s : I → Pt θ), Fine h F s → supp N.flatten ⊆ F → supp N'.flatten ⊆ F → evx s N = evx s N') :
    ptx r h N = ptx r h N' := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h N N' []
  exact (eq_fine r h g a b).mpr (H F s g a b)

omit [LinearOrder I] in
theorem evx_one (s : I → Pt θ) (L : Tm I) : evx s [L] = ω ^ ev s L := by rw [evx_cons]; exact add_zero _

omit [LinearOrder I] in
theorem evx_two (s : I → Pt θ) : evx s ([[], []] : Tx I) = 2 := by
  rw [evx_cons, evx_one, ev, opow_zero]; exact one_add_one_eq_two

theorem ev_let {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {t : Nm I} (o : Over F t) : ev s [t] = ω ^ ex s t := by
  rw [ev, ev, add_zero]; exact term_ex fun i hi => (g.1 i (o i hi)).1

/-! ### Indecomposable points -/

/-- **Indecomposable for sums.** -/
def IndA (p : (times r h).Iter I) : Prop := ptx r h [] < p ∧ ∀ q < p, ∀ q' < p, ∀ t, Add r h q q' t → t < p

/-- **Indecomposable for products**: larger than 1, and the points below are closed under products. -/
def IndM (p : (times r h).Iter I) : Prop := ptx r h [[]] < p ∧ ∀ q < p, ∀ q' < p, ∀ t, Mul r h q q' t → t < p

theorem isA_iff (N : Tx I) : isA N ↔ ∃ L ∈ N, ptx r h N = ptx r h [L] := by
  unfold isA; exact exists_congr fun L => and_congr_right fun _ => eqx_iff r h _ _

theorem isM_iff (N : Tx I) : isM N ↔ ptx r h N = ptx r h [[], []] ∨ ∃ L ∈ N, ∃ t ∈ L, ptx r h N = ptx r h [[t]] := by
  unfold isM
  exact or_congr (eqx_iff r h _ _) (exists_congr fun L => and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => eqx_iff r h _ _)

theorem indA_one (L : Tm I) : IndA r h (ptx r h [L]) := by
  constructor
  · obtain ⟨F, s, g, a, b, -⟩ := three r h ([] : Tx I) [L] []
    rw [lt_fine r h g a b, evx_one]; exact opow_pos _ omega0_pos
  · intro q hq q' hq' t ht
    obtain ⟨A, rfl⟩ := ptx_onto r h q
    obtain ⟨B, rfl⟩ := ptx_onto r h q'
    obtain ⟨C, rfl⟩ := ptx_onto r h t
    rw [addx_iff] at ht
    rw [← ht]
    obtain ⟨F, s, g, a, -, c⟩ := three r h (addx A B) [] [L]
    have sA : supp A.flatten ⊆ F := (supp_mono (by rw [addx, List.flatten_append]; exact List.subset_append_left _ _)).trans a
    have sB : supp B.flatten ⊆ F := (supp_mono (by rw [addx, List.flatten_append]; exact List.subset_append_right _ _)).trans a
    rw [lt_fine r h g sA c, evx_one] at hq
    rw [lt_fine r h g sB c, evx_one] at hq'
    rw [lt_fine r h g a c, evx_one, addx, evx_append]
    exact isPrincipal_add_omega0_opow _ hq hq'

/-- A point is the sum of the points of its summands. -/
theorem sum_lt {p : (times r h).Iter I} (H : IndA r h p) : ∀ {N : Tx I}, (∀ L ∈ N, ptx r h [L] < p) → ptx r h N < p
  | [], _ => H.1
  | L :: _, hN => H.2 _ (hN L List.mem_cons_self) _ (sum_lt H fun K hK => hN K (List.mem_cons_of_mem _ hK)) _ ((addx_iff r h _ _ _).mpr rfl)

theorem part_le {N : Tx I} {L : Tm I} (hL : L ∈ N) : ptx r h [L] ≤ ptx r h N := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h [L] N []
  rw [le_fine r h g a b, evx_one]
  clear a b g
  induction N with
  | nil => exact absurd hL List.not_mem_nil
  | cons K N ih =>
    rw [evx_cons]
    rcases List.mem_cons.mp hL with rfl | hL
    exacts [le_self_add, (ih hL).trans le_add_self]

theorem indA_iff (N : Tx I) : IndA r h (ptx r h N) ↔ isA N := by
  rw [isA_iff r h]
  constructor
  · intro H
    by_contra no
    push Not at no
    exact lt_irrefl _ (sum_lt r h H fun L hL => lt_of_le_of_ne (part_le r h hL) (no L hL).symm)
  · rintro ⟨L, -, e⟩
    rw [e]; exact indA_one r h L

theorem mul_one_word (A B : Tm I) : ptx r h (mulx [A] [B]) = ptx r h [A ++ B] := by
  obtain ⟨F, s, g, a, b, c⟩ := three r h (mulx [A] [B]) [A ++ B] [A, B]
  have o := over_fl c
  rw [eq_fine r h g a b, evx_mul g (fun L hL => o L (by rw [List.mem_singleton.mp hL]; simp)) _ (fun L hL => o L (by rw [List.mem_singleton.mp hL]; simp)),
    evx_one, evx_one, evx_one, ← opow_add, MainMeasSum.ev_append]

theorem mul_sub (A B : Tx I) {F : Finset I} {s : I → Pt θ} (g : Fine h F s) (a : supp A.flatten ⊆ F) (b : supp B.flatten ⊆ F) :
    evx s (mulx A B) = evx s A * evx s B := evx_mul g (over_fl a) B (over_fl b)

theorem indM_let (t : Nm I) : IndM r h (ptx r h [[t]]) := by
  constructor
  · obtain ⟨F, s, g, a, b, -⟩ := three r h [[]] [[t]] []
    rw [lt_fine r h g a b, evx_one, evx_one, ev_let h g (over_fl b _ List.mem_cons_self _ List.mem_cons_self), ev]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (opow_pos _ omega0_pos)
  · intro q hq q' hq' x hx
    obtain ⟨A, rfl⟩ := ptx_onto r h q
    obtain ⟨B, rfl⟩ := ptx_onto r h q'
    obtain ⟨C, rfl⟩ := ptx_onto r h x
    rw [mulx_iff] at hx
    rw [← hx]
    obtain ⟨F, s, g, a, b, c⟩ := three r h (mulx A B) (A ++ B) [[t]]
    have sA : supp A.flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_left _ _)).trans b
    have sB : supp B.flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_right _ _)).trans b
    have e := ev_let h g (over_fl c _ List.mem_cons_self _ List.mem_cons_self)
    rw [lt_fine r h g sA c, evx_one, e] at hq
    rw [lt_fine r h g sB c, evx_one, e] at hq'
    rw [lt_fine r h g a c, evx_one, e, mul_sub h _ _ g sA sB]
    exact isPrincipal_mul_omega0_opow_opow _ hq hq'

theorem indM_two : IndM r h (ptx r h ([[], []] : Tx I)) := by
  have one (s : I → Pt θ) : evx s ([[]] : Tx I) = 1 := by rw [evx_one, ev, opow_zero]
  constructor
  · obtain ⟨F, s, g, a, b, -⟩ := three r h ([[]] : Tx I) [[], []] []
    rw [lt_fine r h g a b, evx_two, one]; exact one_lt_two
  · intro q hq q' hq' x hx
    obtain ⟨A, rfl⟩ := ptx_onto r h q
    obtain ⟨B, rfl⟩ := ptx_onto r h q'
    obtain ⟨C, rfl⟩ := ptx_onto r h x
    rw [mulx_iff] at hx
    rw [← hx]
    obtain ⟨F, s, g, a, b, c⟩ := three r h (mulx A B) (A ++ B) [[], []]
    have sA : supp A.flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_left _ _)).trans b
    have sB : supp B.flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_right _ _)).trans b
    rw [lt_fine r h g sA c, evx_two, ← one_add_one_eq_two, Order.lt_add_one_iff] at hq
    rw [lt_fine r h g sB c, evx_two, ← one_add_one_eq_two, Order.lt_add_one_iff] at hq'
    rw [lt_fine r h g a c, evx_two, mul_sub h _ _ g sA sB]
    exact (mul_le_mul' hq hq').trans_lt (by rw [mul_one]; exact one_lt_two)

/-- **The points that are indecomposable for products are 2 and the letters.** -/
theorem indM_iff (N : Tx I) : IndM r h (ptx r h N) ↔ isM N := by
  rw [isM_iff r h]
  constructor
  swap
  · rintro (e | ⟨L, -, t, -, e⟩) <;> rw [e]
    exacts [indM_two r h, indM_let r h t]
  intro H
  by_cases two : ptx r h N = ptx r h [[], []]
  · exact .inl two
  right
  have g2 : ptx r h [[], []] < ptx r h N := by
    refine lt_of_le_of_ne ?_ (Ne.symm two)
    obtain ⟨F, s, g, a, b, c⟩ := three r h [[], []] N [[]]
    have := (lt_fine r h g c b).mp H.1
    rw [evx_one, ev, opow_zero] at this
    rw [le_fine r h g a b, evx_two, ← one_add_one_eq_two]
    exact Order.add_one_le_of_lt this
  -- so the point is indecomposable for sums
  have A : IndA r h (ptx r h N) := by
    refine ⟨lt_trans ?_ H.1, fun q hq q' hq' x hx => ?_⟩
    · exact (indA_one r h []).1
    · obtain ⟨A, rfl⟩ := ptx_onto r h q
      obtain ⟨B, rfl⟩ := ptx_onto r h q'
      obtain ⟨C, rfl⟩ := ptx_onto r h x
      rw [addx_iff] at hx
      rw [← hx]
      have dbl (E : Tx I) (e : ptx r h E < ptx r h N) : ptx r h (mulx E [[], []]) < ptx r h N := H.2 _ e _ g2 _ ((mulx_iff r h _ _ _).mpr rfl)
      have le (E : Tx I) (a : ptx r h A ≤ ptx r h E) (b : ptx r h B ≤ ptx r h E) : ptx r h (addx A B) ≤ ptx r h (mulx E [[], []]) := by
        obtain ⟨F, s, g, c1, c2, c3⟩ := three r h (addx A B) (mulx E [[], []]) E
        have sA : supp A.flatten ⊆ F := (supp_mono (by rw [addx, List.flatten_append]; exact List.subset_append_left _ _)).trans c1
        have sB : supp B.flatten ⊆ F := (supp_mono (by rw [addx, List.flatten_append]; exact List.subset_append_right _ _)).trans c1
        have s2 : supp ([[], []] : Tx I).flatten ⊆ F := fun i hi => absurd hi (by simp [supp])
        rw [le_fine r h g sA c3] at a
        rw [le_fine r h g sB c3] at b
        rw [le_fine r h g c1 c2, addx, evx_append, mul_sub h _ _ g c3 s2, evx_two, ← one_add_one_eq_two, mul_add, mul_one]
        exact add_le_add a b
      rcases le_total (ptx r h A) (ptx r h B) with c | c
      · exact (le B c le_rfl).trans_lt (dbl B hq')
      · exact (le A le_rfl c).trans_lt (dbl A hq)
  obtain ⟨L, hL, e⟩ := (isA_iff r h N).mp ((indA_iff r h N).mp A)
  refine ⟨L, hL, ?_⟩
  by_contra no
  push Not at no
  have le {t : Nm I} (ht : t ∈ L) : ptx r h [[t]] ≤ ptx r h [L] := by
    obtain ⟨F, s, g, a, b, -⟩ := three r h [[t]] [L] []
    rw [le_fine r h g a b, evx_one, evx_one]
    refine opow_le_opow_right omega0_pos ?_
    rw [ev, ev, add_zero]
    exact MainMeasPat.term_le_ev s ht
  have pr : ∀ {K : Tm I}, (∀ t ∈ K, ptx r h [[t]] < ptx r h N) → ptx r h [K] < ptx r h N := by
    intro K
    induction K with
    | nil => intro _; exact H.1
    | cons t K ih =>
      intro hK
      exact H.2 _ (hK t List.mem_cons_self) _ (ih fun x hx => hK x (List.mem_cons_of_mem _ hx)) _ ((mulx_iff r h _ _ _).mpr (mul_one_word r h [t] K))
  exact lt_irrefl _ (e ▸ pr fun t ht => lt_of_le_of_ne (e ▸ le ht) (no t ht).symm)

/-- **Letters**: the points that are indecomposable for sums and for products. -/
theorem letter_iff (p : (times r h).Iter I) : IndA r h p ∧ IndM r h p ↔ ∃ t, nf t = t ∧ p = ptx r h [[t]] := by
  constructor
  · rintro ⟨a, m⟩
    obtain ⟨N, rfl⟩ := ptx_onto r h p
    rw [indA_iff, isA_iff r h] at a
    rw [indM_iff, isM_iff r h] at m
    obtain ⟨L, -, e⟩ := a
    rcases m with m | ⟨-, -, t, -, m⟩
    · exfalso
      obtain ⟨F, s, g, a, b, -⟩ := three r h [L] [[], []] []
      have := (eq_fine r h g a b).mp (e.symm.trans m)
      rw [evx_one, evx_two] at this
      by_cases z : ev s L = 0
      · rw [z, opow_zero] at this; exact absurd this one_lt_two.ne
      · have : ω ≤ (2 : Ordinal.{u}) := by
          rw [← this]
          conv_lhs => rw [← opow_one ω]
          exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr z))
        exact absurd this (not_le.mpr (by exact_mod_cast natCast_lt_omega0 2))
    · refine ⟨nf t, nf_idem t, m.trans (ptx_eq r h fun F s g a b => ?_)⟩
      rw [evx_one, evx_one, ev_let h g (over_fl a _ List.mem_cons_self _ List.mem_cons_self), ev_let h g (over_fl b _ List.mem_cons_self _ List.mem_cons_self),
        MainMeasSum.ex_nf]
  · rintro ⟨t, -, rfl⟩; exact ⟨indA_one r h _, indM_let r h t⟩

/-! ### Letters -/

theorem let_lt (t t' : Nm I) : ptx r h [[t]] < ptx r h [[t']] ↔ nlt t t' = true := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h [[t]] [[t']] []
  have oa := over_fl a _ List.mem_cons_self _ List.mem_cons_self
  have ob := over_fl b _ List.mem_cons_self _ List.mem_cons_self
  rw [lt_fine r h g a b, evx_one, evx_one, ev_let h g oa, ev_let h g ob, opow_lt_opow_iff_right one_lt_omega0, opow_lt_opow_iff_right one_lt_omega0]
  exact (ex_right h g t t' oa ob).symm

theorem let_eq {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') : ptx r h [[t]] = ptx r h [[t']] ↔ t = t' := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  rcases nlt_tri n n' with c | c | c
  · exact absurd e ((let_lt r h t t').mpr c).ne
  · exact c
  · exact absurd e ((let_lt r h t' t).mpr c).ne'

/-- **x^m = y** for a letter x = ω^(ω^f) and a mark m = ω^(ω^j), j < ω. Then y = ω^(ω^(f + ω^j)). -/
def PwT (p m q : (times r h).Iter I) : Prop := ∃ t j, p = ptx r h [[t]] ∧ m = ptx r h [[fn j]] ∧ q = ptx r h [[mj j t]]

theorem let_pw {t m t' : Nm I} (n : nf t = t) (nm : nf m = m) (n' : nf t' = t') :
    PwT r h (ptx r h [[t]]) (ptx r h [[m]]) (ptx r h [[t']]) ↔ Em t m t' := by
  constructor
  · rintro ⟨x, j, e1, e2, e3⟩
    have nx : ptx r h [[x]] = ptx r h [[nf x]] := by
      refine ptx_eq r h fun F s g a b => ?_
      rw [evx_one, evx_one, ev_let h g (over_fl a _ List.mem_cons_self _ List.mem_cons_self), ev_let h g (over_fl b _ List.mem_cons_self _ List.mem_cons_self),
        MainMeasSum.ex_nf]
    have e : t = nf x := (let_eq r h n (nf_idem _)).mp (e1.trans nx)
    have mm : mj j (nf x) = mj j x := by
      refine Prod.ext rfl ?_
      change MainMeasCalc.norm (MainMeasCalc.norm x.2 ++ [j]) = MainMeasCalc.norm (x.2 ++ [j])
      rw [MainMeasExp.norm_eq, val_append, val_append, MainMeasCalc.val_norm]
    refine ⟨j, (let_eq r h nm (fn_nf j)).mp e2, ?_⟩
    rw [e, mm]
    exact (let_eq r h n' (nf_idem _)).mp e3
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨t, j, rfl, rfl, rfl⟩

/-- **The relation is ordinal exponentiation**, for almost all samples. -/
theorem pw_val {p m q : (times r h).Iter I} (H : PwT r h p m q) :
    (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) ^ ((times r h).nm m s : Ordinal.{u}) = (times r h).nm q s} := by
  obtain ⟨t, j, rfl, rfl, rfl⟩ := H
  refine AE.mono (AE.inter (AE.inter (fine_t r h (supp [t])) (ptx_nm r h [[t]])) (AE.inter (ptx_nm r h [[fn j]]) (ptx_nm r h [[mj j t]]))) fun s m => ?_
  have g : Fine h (supp [t]) s := m.1.1
  have o : Over (supp [t]) t := over_supp [t] List.mem_cons_self
  have e1 := m.1.2
  have e2 := m.2.1
  have e3 := m.2.2
  rw [mem_setOf_eq] at e1 e2 e3 ⊢
  have of : Over (supp [t]) (fn (I := I) j) := fun i hi => absurd hi (by simp [fn])
  have om : Over (supp [t]) (mj j t) := o
  rw [e1, e2, e3, evx_one, evx_one, evx_one, ev_let h g o, ev_let h g of, ev_let h g om, ← opow_mul, ← opow_add]
  congr 2
  have : ex s (mj j t) = ex s t + W j := by
    rw [mj, MainMeasSum.ex_nf]; exact MainMeasExp.ex_mul s t j
  rw [this]
  congr 1
  change ω ^ val (List.replicate j 0) = _
  rw [val_rep, W, pow_zero, one_mul, W, opow_natCast]

/-- **Closed**: the letters below are closed under powers by marks. -/
def ClT (p : (times r h).Iter I) : Prop := ∀ q < p, ∀ m y, PwT r h q m y → y < p

/-- The closed letters are ω and the seeds. -/
theorem let_cl {t : Nm I} (n : nf t = t) : ClT r h (ptx r h [[t]]) ↔ t.2 = [] := by
  constructor
  · intro H
    obtain ⟨o, l⟩ := t
    rcases List.eq_nil_or_concat l with e | ⟨l', k, e⟩
    · exact e
    · exfalso
      rw [List.concat_eq_append] at e
      subst e
      have d := (nf_iff _).mp n
      have d' : nf ((o, l') : Nm I) = (o, l') := (nf_iff _).mpr (List.pairwise_append.mp d).1
      have e : mj k ((o, l') : Nm I) = (o, l' ++ [k]) := n
      have l : nlt ((o, l') : Nm I) (o, l' ++ [k]) = true := by
        rw [nlt_iff]
        have : val.{0} l' < val (l' ++ [k]) := by
          rw [val_append]; exact lt_add_of_pos_right _ (by simpa [val] using MainCoitPart.W_pos k)
        cases o with
        | none => exact this
        | some i => exact .inr ⟨rfl, this⟩
      have := H _ ((let_lt r h _ _).mpr l) (ptx r h [[fn k]]) _ ⟨(o, l'), k, rfl, rfl, rfl⟩
      rw [e] at this
      exact lt_irrefl _ this
  · rintro e q hq m y ⟨x, j, rfl, -, rfl⟩
    rw [let_lt, nlt_iff] at hq ⊢
    obtain ⟨o, l⟩ := t
    subst e
    obtain ⟨_ | i, l'⟩ := x <;> cases o with
    | none => exact absurd hq (by simp [val])
    | some i' =>
      first
      | trivial
      | exact hq.elim (fun c => .inl c) fun c => absurd c.2 (by simp [val])

end

end LogicUnity.CrossRepo.MainMeasPrd
