import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclPat

/-!
# The patterns represent the finite closed sets

* `copy_closed`: the points of a copy form a closed set, listed in increasing order. `cp_typN`: the facts of a closed set form a pattern.
* `hs v`: the points of the names v in increasing order. `pat v`: **the pattern of the least closed set around the points of v**, by a program.
* `exists_pat`: every finite closed set is a copy of a pattern. `cp_ext`: of only one. `iso_iff`: two closed sets, in any two worlds, have the same pattern iff there
  is a bijection that keeps the seven relations.
* `exists_low`, `least_copy`: **least copies**: the closed letters are the first ones, ω and the first seeds.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt ren norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff begs mem_begs codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-! ### Copies are closed sets -/

/-- **A copy is a closed set, listed in increasing order.** -/
theorem copy_closed {D : Dat} (F : Fu D) (S : Sh D) {z : Fin D.1 → (times r h).Iter J} (H : CopR r h D z) : StrictMono z ∧ Cl r h (range z) := by
  have T (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copy_tru r h F H c k hc
  have inc {a b : ℕ} (ha : a < D.1) (l : b < a) : px r h z b < px r h z a := (T (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mp (S.1 a ha b l)
  have t3 {a : ℕ} (ha : a < D.1) (t : Tru D (3, a, a, a)) : IndA r h (px r h z a) := (T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have t4 {a : ℕ} (ha : a < D.1) (t : Tru D (4, a, a, a)) : IndM r h (px r h z a) := (T (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have mem {a : ℕ} (ha : a < D.1) : px r h z a ∈ range z := ⟨⟨a, ha⟩, (px_eq r h z ha).symm⟩
  have isz {a : ℕ} (ha : a < D.1) (t : Tru D (1, a, a, a)) : px r h z a = ptx r h [] := add_self r h ((T (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t)
  have iso1 {a : ℕ} (ha : a < D.1) (t : Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) : px r h z a = ptx r h [[]] := by
    obtain ⟨L, nL, eL⟩ := ind_name r h (t3 ha t.2)
    have q : Mul r h (px r h z a) (px r h z a) (px r h z a) := (T (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t.1
    rw [eL] at q ⊢
    have q := nf_inj r h (Nf.one nL) (nx_nf [L ++ L]) (((mul_name r h _ _ _).mp q).trans (ptx_nx r h _).symm)
    obtain ⟨F', s, g', c1, c2, -⟩ := three r h [L] [L ++ L] []
    have q := (eq_fine r h g' c1 c2).mp (by rw [q, ptx_nx])
    rw [evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append] at q
    have q0 : ev s L = 0 := by
      have : ev s L + 0 = ev s L + ev s L := by rw [add_zero]; exact q
      exact (add_left_cancel this).symm
    refine ptx_eq r h fun F s' g'' d1 d2 => ?_
    cases L with
    | nil => rfl
    | cons t L => exact absurd q0 (by
        rw [ev]
        refine (lt_of_lt_of_le ?_ le_self_add).ne'
        rw [term_ex fun i hi => (g'.1 i (over_fl c1 _ List.mem_cons_self t List.mem_cons_self i hi)).1]
        exact opow_pos _ omega0_pos)
  refine ⟨fun a b l => ?_, ?_⟩
  · have := inc b.2 (show a.1 < b.1 from l)
    rwa [px_eq r h z a.2, px_eq r h z b.2] at this
  have z0 : ptx r h [] ∈ range z := by
    obtain ⟨a, ha, t⟩ := S.2.1; rw [← isz ha t]; exact mem ha
  have z1 : ptx r h [[]] ∈ range z := by
    obtain ⟨a, ha, t⟩ := S.2.2.1; rw [← iso1 ha t]; exact mem ha
  refine cl_of_parts r h z0 z1 ?_
  have key : ∀ a, a < D.1 → Pt r h (range z) (px r h z a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha
    refine rd_part r h z0 z1 (mem ha) ?_ ?_
    · rintro _ ⟨b, rfl⟩ l
      rw [← px_eq r h z b.2] at l ⊢
      refine ih b ?_ b.2
      by_contra c
      rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
      · exact lt_asymm l (inc b.2 c)
      · rw [← c] at l; exact lt_irrefl _ l
    · rcases S.2.2.2 a ha with t | t | t | ⟨b, hb, c, hc, t, t'⟩ | ⟨b, hb, c, hc, t, k1, k2, k3⟩ | ⟨b, hb, c, hc, t⟩
      · exact .inl (isz ha t)
      · exact .inr (.inr (.inl ((T (5, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t)))
      · exact .inr (.inl (iso1 ha t))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inl ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hc' t', (T (1, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t⟩)))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inr (.inl ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hb' k1, ⟨t3 hc' k2, t4 hc' k3⟩,
          (T (2, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t⟩))))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inr (.inr ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, (T (6, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t⟩))))
  rintro _ ⟨a, rfl⟩
  rw [← px_eq r h z a.2]; exact key a a.2

/-! ### Closed sets give patterns -/

/-- The names v are in increasing order. -/
def Inc (v : List (Tx J)) : Prop := v.Pairwise fun N N' => cmpx N N' = true

theorem inc_lt {v : List (Tx J)} (H : Inc v) {a b : ℕ} (hb : b < v.length) (l : a < b) : ptx r h (E v a) < ptx r h (E v b) := by
  have := List.pairwise_iff_getElem.mp H a b (l.trans hb) hb l
  rw [cmpx_iff r h] at this
  simpa [E, List.getD, hb, l.trans hb] using this

theorem E_mem {v : List (Tx J)} {a : ℕ} (ha : a < v.length) : E v a ∈ v := by
  rw [E, List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha

theorem mem_E {v : List (Tx J)} {K : Tx J} (hK : K ∈ v) : ∃ a < v.length, E v a = K := by
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem hK
  exact ⟨a, ha, by rw [E, List.getD_eq_getElem _ _ ha, e]⟩

/-- The tuple of the points of v. -/
noncomputable def tup (v : List (Tx J)) (a : Fin v.length) : (times r h).Iter J := ptx r h (E v a)

theorem tup_copy (v : List (Tx J)) : CopR r h (typN v) (tup r h v) := (copy_typN r h v _).mpr fun c _ hc => by
  rw [px_eq r h _ hc.1, px_eq r h _ hc.2.1, px_eq r h _ hc.2.2]; exact rel_tsx r h _ _ _ _

theorem tup_range (v : List (Tx J)) : range (tup r h v) = ptS r h v := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, E_mem a.2, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨a, ha, e⟩ := mem_E hK
    exact ⟨⟨a, ha⟩, by rw [tup, e]⟩

/-- **The facts of a closed set form a pattern.** -/
theorem cp_typN {v : List (Tx J)} (H : Inc v) (C : Cl r h (ptS r h v)) : CP (typN v) := by
  have tr (c : Cd) (k : c.1 < 7) (hc : In v.length c) : Tru (typN v) c ↔ rel r h c.1 (ptx r h (E v c.2.1)) (ptx r h (E v c.2.2.1)) (ptx r h (E v c.2.2.2)) := by
    rw [rel_tsx, Tru, mem_typN]; simp only [true_iff]; exact and_iff_right ⟨k, hc⟩
  have low {a : ℕ} (ha : a < v.length) {p} (hp : p ∈ ptS r h v) (l : p < ptx r h (E v a)) : ∃ b < a, b < v.length ∧ ptx r h (E v b) = p := by
    obtain ⟨K, hK, rfl⟩ := hp
    obtain ⟨b, hb, e⟩ := mem_E hK
    refine ⟨b, ?_, hb, by rw [e]⟩
    by_contra c
    rw [← e] at l
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
    · exact lt_asymm l (inc_lt r h H hb c)
    · rw [c] at l; exact lt_irrefl _ l
  have S : Sh (typN v) := by
    refine ⟨fun a ha b l => ?_, ?_, ?_, fun a ha => ?_⟩
    · have ha : a < v.length := ha
      exact (tr (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mpr (inc_lt r h H ha l)
    · obtain ⟨K, hK, e⟩ := C.zero
      obtain ⟨a, ha, e'⟩ := mem_E hK
      refine ⟨a, ha, (tr (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_⟩
      change Add r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
      rw [e', e]; exact (add_name r h [] [] _).mpr rfl
    · obtain ⟨K, hK, e⟩ := C.one
      obtain ⟨a, ha, e'⟩ := mem_E hK
      refine ⟨a, ha, (tr (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_, (tr (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_⟩
      · change Mul r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
        rw [e', e]; exact (mul_name r h [] [] _).mpr rfl
      · change IndA r h (ptx r h (E v a))
        rw [e', e]; exact indA_one r h []
    · have ha : a < v.length := ha
      rcases C.rd (p := ptx r h (E v a)) ⟨_, E_mem ha, rfl⟩ with e | e | c | ⟨a', ha', b', hb', l1, l2, i, k⟩ | ⟨q, hq, l, hl', l1, l2, i, il, k⟩ | ⟨x, hx, m, hm, l1, l2, k⟩
      · refine .inl ((tr (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_)
        change Add r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
        rw [e]; exact (add_name r h [] [] _).mpr rfl
      · refine .inr (.inr (.inl ⟨(tr (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_, (tr (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_⟩))
        · change Mul r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
          rw [e]; exact (mul_name r h [] [] _).mpr rfl
        · change IndA r h (ptx r h (E v a))
          rw [e]; exact indA_one r h []
      · exact .inr (.inl ((tr (5, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr c))
      · obtain ⟨b, hb, lb, rfl⟩ := low ha ha' l1
        obtain ⟨c, hc, lc, rfl⟩ := low ha hb' l2
        exact .inr (.inr (.inr (.inl ⟨b, hb, c, hc, (tr (1, b, c, a) (by norm_num) ⟨lb, lc, ha⟩).mpr k, (tr (3, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr i⟩)))
      · obtain ⟨b, hb, lb, rfl⟩ := low ha hq l1
        obtain ⟨c, hc, lc, rfl⟩ := low ha hl' l2
        exact .inr (.inr (.inr (.inr (.inl ⟨b, hb, c, hc, (tr (2, b, c, a) (by norm_num) ⟨lb, lc, ha⟩).mpr k, (tr (3, b, b, b) (by norm_num) ⟨lb, lb, lb⟩).mpr i,
          (tr (3, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr il.1, (tr (4, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr il.2⟩))))
      · obtain ⟨b, hb, lb, rfl⟩ := low ha hx l1
        obtain ⟨c, hc, lc, rfl⟩ := low ha hm l2
        exact .inr (.inr (.inr (.inr (.inr ⟨b, hb, c, hc, (tr (6, b, c, a) (by norm_num) ⟨lb, lc, ha⟩).mpr k⟩))))
  refine ⟨?_, S⟩
  obtain ⟨g, m, K⟩ := read r h (typN_full v) S (tup_copy r h v)
  refine typN_eq (by rw [rdl_len]; rfl) fun c k hc => ?_
  have e {a : ℕ} (ha : a < v.length) : ptx r h (E v a) = ptx r h (gx (G g) (nm (typN v) a)) := (px_eq r h (tup r h v) ha).symm.trans (K a ha).1
  rw [← rel_tsx r h, e hc.1, e hc.2.1, e hc.2.2, rel_tsx, tsx_G m _ (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2]
  exact Iff.rfl

/-! ### The program for the pattern of a hull -/

/-- Put a point in its place. -/
def ins (N : Tx J) (l : List (Tx J)) : List (Tx J) := (l.filter fun K => cmpx K N = true) ++ N :: l.filter fun K => cmpx N K = true

/-- The points in increasing order, each once. -/
def hs (v : List (Tx J)) : List (Tx J) := v.foldr ins []

/-- **The pattern of the least closed set around the points of v.** -/
def pat (v : List (Tx J)) : Dat := typN (hs (hull v))

theorem hs_inc : ∀ v : List (Tx J), Inc (hs v)
  | [] => List.Pairwise.nil
  | N :: v => by
    have r := isRegular_aleph_one.{0}
    have h := aleph0_lt_aleph_one.{0}
    have ih := hs_inc v
    refine List.pairwise_append.mpr ⟨ih.filter _, List.pairwise_cons.mpr ⟨fun K hK => of_decide_eq_true (List.mem_filter.mp hK).2, ih.filter _⟩, fun K hK K' hK' => ?_⟩
    have l : cmpx K N = true := of_decide_eq_true (List.mem_filter.mp hK).2
    rcases List.mem_cons.mp hK' with rfl | hK'
    · exact l
    · have l' : cmpx N K' = true := of_decide_eq_true (List.mem_filter.mp hK').2
      rw [cmpx_iff r h] at l l' ⊢
      exact l.trans l'

theorem hs_pts : ∀ v : List (Tx J), ptS r h (hs v) = ptS r h v
  | [] => rfl
  | N :: v => by
    have ih := hs_pts v
    ext p
    have go : p ∈ ptS r h (hs (N :: v)) ↔ p = ptx r h N ∨ p ∈ ptS r h (hs v) := by
      constructor
      · rintro ⟨K, hK, rfl⟩
        rcases List.mem_append.mp hK with hK | hK
        · exact .inr ⟨K, (List.mem_filter.mp hK).1, rfl⟩
        · rcases List.mem_cons.mp hK with rfl | hK
          exacts [.inl rfl, .inr ⟨K, (List.mem_filter.mp hK).1, rfl⟩]
      · rintro (rfl | ⟨K, hK, rfl⟩)
        · exact ⟨N, List.mem_append_right _ List.mem_cons_self, rfl⟩
        · rcases lt_trichotomy (ptx r h K) (ptx r h N) with l | l | l
          · exact ⟨K, List.mem_append_left _ (List.mem_filter.mpr ⟨hK, decide_eq_true ((cmpx_iff r h _ _).mpr l)⟩), rfl⟩
          · exact ⟨N, List.mem_append_right _ List.mem_cons_self, l.symm⟩
          · exact ⟨K, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hK, decide_eq_true ((cmpx_iff r h _ _).mpr l)⟩)), rfl⟩
    rw [go, ih]
    constructor
    · rintro (rfl | ⟨K, hK, rfl⟩)
      exacts [⟨N, List.mem_cons_self, rfl⟩, ⟨K, List.mem_cons_of_mem _ hK, rfl⟩]
    · rintro ⟨K, hK, rfl⟩
      rcases List.mem_cons.mp hK with rfl | hK
      exacts [.inl rfl, .inr ⟨K, hK, rfl⟩]

/-- S is a copy of D. -/
def Is (D : Dat) (S : Set ((times r h).Iter J)) : Prop := ∃ z : Fin D.1 → (times r h).Iter J, CopR r h D z ∧ range z = S

theorem pat_cp (v : List (Tx J)) : CP (pat v) ∧ Is r h (pat v) (ptS r h (hull v)) :=
  ⟨cp_typN r h (hs_inc _) (by rw [hs_pts]; exact hull_cl r h v), _, tup_copy r h _, (tup_range r h _).trans (hs_pts r h _)⟩

/-- **Every finite closed set is a copy of a pattern.** -/
theorem exists_pat {S : Set ((times r h).Iter J)} (hS : S.Finite) (C : Cl r h S) : ∃ D, CP D ∧ Is r h D S := by
  obtain ⟨v, e, -, -, s, least⟩ := exists_hull r h S hS
  have : ptS r h (hull v) = S := Subset.antisymm (least S C Subset.rfl) s
  exact ⟨pat v, this ▸ pat_cp r h v⟩

end

/-! ### One pattern for each closed set, and isomorphic sets -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J']

theorem CP.full {D : Dat} (P : CP D) : Fu D := by rw [P.1]; exact typN_full _

/-- **The facts determine the pattern.** -/
theorem cp_ext {D D' : Dat} (P : CP D) (P' : CP D') {x : Fin D.1 → (times r h).Iter J} {y : Fin D'.1 → (times r' h').Iter J'} (hx : CopR r h D x) (hy : CopR r' h' D' y)
    (l : D.1 = D'.1) (H : ∀ c : Cd, c.1 < 7 → In D.1 c → (rel r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔
      rel r' h' c.1 (px r' h' y c.2.1) (px r' h' y c.2.2.1) (px r' h' y c.2.2.2))) : D = D' := by
  have go {D : Dat} (P : CP D) (c : Cd) (k : c.1 < 7) (hc : In D.1 c) : Tru D c ↔ tsx c.1 (E (rdl D D.1) c.2.1) (E (rdl D D.1) c.2.2.1) (E (rdl D D.1) c.2.2.2) := by
    have : Tru D c ↔ Tru (typN (rdl D D.1)) c := by rw [← P.1]
    rw [this, Tru, mem_typN]
    simp only [true_iff]
    exact and_iff_right ⟨k, by rw [rdl_len]; exact hc⟩
  have : typN (rdl D D.1) = typN (rdl D' D'.1) := typN_eq (by rw [rdl_len, rdl_len, l]) fun c k hc => by
    rw [rdl_len] at hc
    have hc' : In D'.1 c := l ▸ hc
    rw [← go P c k hc, ← go P' c k hc', copy_tru r h P.full hx c k hc, copy_tru r' h' P'.full hy c k hc']
    exact H c k hc
  exact P.1.trans (this.trans P'.1.symm)

/-- **Isomorphic sets**: there is a bijection that keeps the seven relations. -/
def Iso (S : Set ((times r h).Iter J)) (S' : Set ((times r' h').Iter J')) : Prop :=
  ∃ f : S ≃ S', ∀ (k : ℕ) (p q t : S), rel r h k (p : (times r h).Iter J) (q : (times r h).Iter J) (t : (times r h).Iter J) ↔
    rel r' h' k (f p : (times r' h').Iter J') (f q : (times r' h').Iter J') (f t : (times r' h').Iter J')

theorem copy_len {D D' : Dat} (P : CP D) (P' : CP D') {x : Fin D.1 → (times r h).Iter J} {y : Fin D'.1 → (times r' h').Iter J'} (hx : CopR r h D x) (hy : CopR r' h' D' y)
    (f : range x ≃ range y) : D.1 = D'.1 := by
  have a := (Equiv.ofInjective x (copy_closed r h P.full P.2 hx).1.injective).trans (f.trans (Equiv.ofInjective y (copy_closed r' h' P'.full P'.2 hy).1.injective).symm)
  simpa using Fintype.card_congr a

/-- **Same pattern iff isomorphic**, for closed sets in any two worlds. -/
theorem iso_iff {D D' : Dat} (P : CP D) (P' : CP D') {S : Set ((times r h).Iter J)} {S' : Set ((times r' h').Iter J')} (H : Is r h D S) (H' : Is r' h' D' S') :
    D = D' ↔ Iso r h r' h' S S' := by
  obtain ⟨x, hx, rfl⟩ := H
  obtain ⟨y, hy, rfl⟩ := H'
  have mx := (copy_closed r h P.full P.2 hx).1
  have my := (copy_closed r' h' P'.full P'.2 hy).1
  constructor
  · rintro rfl
    let ex := Equiv.ofInjective x mx.injective
    let ey := Equiv.ofInjective y my.injective
    refine ⟨ex.symm.trans ey, fun k p q t => ?_⟩
    obtain ⟨a, rfl⟩ := ex.surjective p
    obtain ⟨b, rfl⟩ := ex.surjective q
    obtain ⟨c, rfl⟩ := ex.surjective t
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change rel r h k (x a) (x b) (x c) ↔ rel r' h' k (y a) (y b) (y c)
    have go (k : ℕ) (l : k < 7) : rel r h k (x a) (x b) (x c) ↔ rel r' h' k (y a) (y b) (y c) := by
      have hc : In D.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
      have h1 := copy_tru r h P.full hx _ l hc
      have h2 := copy_tru r' h' P.full hy _ l hc
      rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at h1
      rw [px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2] at h2
      exact h1.symm.trans h2
    by_cases l : k < 7
    · exact go k l
    · have e {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type _} [LinearOrder J] (p q t : (times r h).Iter J) : rel r h k p q t ↔ rel r h 6 p q t := by
        unfold rel
        simp only [show k ≠ 0 from by omega, show k ≠ 1 from by omega, show k ≠ 2 from by omega, show k ≠ 3 from by omega, show k ≠ 4 from by omega,
          show k ≠ 5 from by omega, if_false]
        norm_num
      have e' {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type _} [LinearOrder J] (p q t : (times r h).Iter J) : rel r h k p q t ↔ rel r h 6 p q t := by
        unfold rel
        simp only [show k ≠ 0 from by omega, show k ≠ 1 from by omega, show k ≠ 2 from by omega, show k ≠ 3 from by omega, show k ≠ 4 from by omega,
          show k ≠ 5 from by omega, if_false]
        norm_num
      exact (e r h _ _ _).trans ((go 6 (by norm_num)).trans (e' r' h' _ _ _).symm)
  · rintro ⟨f, hf⟩
    have l := copy_len r h r' h' P P' hx hy f
    obtain ⟨n, F⟩ := D
    obtain ⟨n', F'⟩ := D'
    simp only at l
    subst l
    let x' (a : Fin n) : range x := ⟨x a, a, rfl⟩
    have mf : StrictMono fun a => (f (x' a) : (times r' h').Iter J') := fun a b l => (hf 0 (x' a) (x' b) (x' b)).mp (mx l)
    have e : (fun a => (f (x' a) : (times r' h').Iter J')) = y := by
      refine (mf.range_inj my).mp ?_
      ext p
      constructor
      · rintro ⟨a, rfl⟩; exact (f (x' a)).2
      · rintro hp
        obtain ⟨⟨_, a, rfl⟩, e⟩ := f.surjective ⟨p, hp⟩
        exact ⟨a, congrArg Subtype.val e⟩
    refine cp_ext r h r' h' P P' hx hy rfl fun c _ hc => ?_
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2, px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2, ← e]
    exact hf c.1 (x' ⟨_, hc.1⟩) (x' ⟨_, hc.2.1⟩) (x' ⟨_, hc.2.2⟩)

end

/-! ### Least copies -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-- **The first closed letters**: g0 is below every increasing choice, and increasing as far as there is one. -/
theorem exists_low (J : Type w) [LinearOrder J] [WellFoundedLT J] : ∃ g0 : ℕ → WithBot J, g0 0 = ⊥ ∧ ∀ (g : ℕ → WithBot J) (R : ℕ), Mono g R → Mono g0 R ∧ ∀ k < R, g0 k ≤ g k := by
  classical
  have wf : WellFounded ((· < ·) : WithBot J → WithBot J → Prop) := wellFounded_lt
  let nx (x : WithBot J) : WithBot J := if hx : ∃ y, x < y then wf.min {y | x < y} hx else ⊥
  let g0 : ℕ → WithBot J := fun k => Nat.rec ⊥ (fun _ x => nx x) k
  have s (k : ℕ) (y : WithBot J) (l : g0 k < y) : g0 k < g0 (k+1) ∧ g0 (k+1) ≤ y := by
    have hx : ∃ y, g0 k < y := ⟨y, l⟩
    have e : g0 (k+1) = wf.min {y | g0 k < y} hx := dif_pos hx
    rw [e]
    exact ⟨wf.min_mem {y | g0 k < y} hx, not_lt.mp (wf.not_lt_min {y | g0 k < y} l)⟩
  refine ⟨g0, rfl, fun g R m => ?_⟩
  have low : ∀ k < R, g0 k ≤ g k := by
    intro k
    induction k with
    | zero => exact fun _ => bot_le
    | succ k ih => exact fun l => (s k _ ((ih (by omega)).trans_lt (m k (k+1) (by omega) l))).2
  have st (k : ℕ) (l : k + 1 < R) : g0 k < g0 (k+1) := (s k _ ((low k (by omega)).trans_lt (m k (k+1) (by omega) l))).1
  refine ⟨fun a b l lb => ?_, low⟩
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with l | rfl
    · exact (ih l (by omega)).trans (st b lb)
    · exact st a lb

/-- Smaller letters give smaller points. -/
theorem gx_le {I : Type v} {F F' : Nm I → Nm J} {A : Tx I} (H : ∀ t ∈ A.flatten, nlt (F' t) (F t) = false) : ptx r h (gx F A) ≤ ptx r h (gx F' A) := by
  obtain ⟨W, e, l⟩ := as_sub' A A.flatten (List.Subset.refl _)
  have : ptx r h (gx F (MainMeasPrd.sub (fun k => A.flatten.getD k (none, [])) W)) ≤ ptx r h (gx F' (MainMeasPrd.sub (fun k => A.flatten.getD k (none, [])) W)) := by
    rw [gx_sub, gx_sub]
    refine sub_le r h fun L hL a ha => H _ ?_
    rw [List.getD_eq_getElem _ _ (l L hL a ha)]; exact List.getElem_mem _
  rwa [e] at this

/-- **Least copies**: if D has a copy, the names of D at the first closed letters are its least copy. -/
theorem least_copy {D : Dat} (P : CP D) {g0 : ℕ → WithBot J} (z0 : g0 0 = ⊥) (low : ∀ (g : ℕ → WithBot J) (R : ℕ), Mono g R → Mono g0 R ∧ ∀ k < R, g0 k ≤ g k)
    {x : Fin D.1 → (times r h).Iter J} (hx : CopR r h D x) : Mono g0 (nc D) ∧ CopR r h D (fun a => ptx r h (gx (G g0) (nm D a))) ∧
      ∀ y : Fin D.1 → (times r h).Iter J, CopR r h D y → (fun a : Fin D.1 => ptx r h (gx (G g0) (nm D a))) ≤ y := by
  obtain ⟨g, m, -, -⟩ := (cop_char r h P x).mp hx
  have m0 := (low g _ m).1
  refine ⟨m0, (cop_char r h P _).mpr ⟨g0, m0, fun _ => z0, rfl⟩, fun y hy => ?_⟩
  obtain ⟨g', m', -, rfl⟩ := (cop_char r h P y).mp hy
  intro a
  refine gx_le r h fun t ht => ?_
  have le := (low g' _ m').2 _ (nm_low_nc P a a.2 t ht)
  rw [← Bool.not_eq_true, nlt_lex]
  rintro (c | ⟨-, c⟩)
  · exact absurd c (not_lt.mpr le)
  · exact lt_irrefl _ c

end

end LogicUnity.CrossRepo.MainMeasPcl
