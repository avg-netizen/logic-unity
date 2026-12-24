import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlPat

/-!
# The patterns represent the finite closed sets with free letters

* `copF_closed`: the points of a copy form a closed set (`Cf`), listed in increasing order. `cpf_typF`: the facts of a finite closed set form a pattern.
* `exists_patF`: every finite closed set is a copy of a pattern. `cpf_ext`: of only one. `iso_iffF`: two closed sets, in any two worlds, have the same pattern iff there
  is a bijection that keeps the seven relations.
* `patF v`: the pattern of the least closed set around the points of v, by a program.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasPcl hiding Iso Is

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- Only 1 is indecomposable for sums with x·x = x. -/
theorem one_word {p : (times r h).Iter J} (i : IndA r h p) (q : Mul r h p p p) : p = ptx r h [[]] := by
  obtain ⟨L, nL, rfl⟩ := ind_name r h i
  have q := nf_inj r h (Nf.one nL) (nx_nf [L ++ L]) (((mul_name r h _ _ _).mp q).trans (ptx_nx r h _).symm)
  obtain ⟨F', s, g', c1, c2, -⟩ := three r h [L] [L ++ L] []
  have q := (eq_fine r h g' c1 c2).mp (by rw [q, ptx_nx])
  rw [evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append] at q
  have q0 : MainMeasSum.ev s L = 0 := by
    have : MainMeasSum.ev s L + 0 = MainMeasSum.ev s L + MainMeasSum.ev s L := by rw [add_zero]; exact q
    exact (add_left_cancel this).symm
  cases L with
  | nil => rfl
  | cons t L => exact absurd q0 (by
      rw [MainMeasSum.ev]
      refine (lt_of_lt_of_le ?_ le_self_add).ne'
      rw [term_ex fun i hi => (g'.1 i (over_fl c1 _ List.mem_cons_self t List.mem_cons_self i hi)).1]
      exact opow_pos _ omega0_pos)

/-- **A copy is a closed set, listed in increasing order.** -/
theorem copF_closed {D : Dat} (F : Fu D) (S : ShF D) {z : Fin D.1 → (times r h).Iter J} (H : CopF r h D z) : StrictMono z ∧ Cf r h (range z) := by
  have T (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copF_tru r h F H c k hc
  have inc {a b : ℕ} (ha : a < D.1) (l : b < a) : px r h z b < px r h z a := (T (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mp (S.1 a ha b l)
  have t3 {a : ℕ} (ha : a < D.1) (t : Tru D (3, a, a, a)) : IndA r h (px r h z a) := (T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have t4 {a : ℕ} (ha : a < D.1) (t : Tru D (4, a, a, a)) : IndM r h (px r h z a) := (T (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have mem {a : ℕ} (ha : a < D.1) : px r h z a ∈ range z := ⟨⟨a, ha⟩, (px_eq r h z ha).symm⟩
  have isz {a : ℕ} (ha : a < D.1) (t : Tru D (1, a, a, a)) : px r h z a = ptx r h [] := add_self r h ((T (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t)
  have iso1 {a : ℕ} (ha : a < D.1) (t : Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) : px r h z a = ptx r h [[]] :=
    one_word r h (t3 ha t.2) ((T (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t.1)
  refine ⟨fun a b l => ?_, ?_⟩
  · have := inc b.2 (show a.1 < b.1 from l)
    rwa [px_eq r h z a.2, px_eq r h z b.2] at this
  have z0 : ptx r h [] ∈ range z := by
    obtain ⟨a, ha, t⟩ := S.2.1; rw [← isz ha t]; exact mem ha
  have z1 : ptx r h [[]] ∈ range z := by
    obtain ⟨a, ha, t⟩ := S.2.2.1; rw [← iso1 ha t]; exact mem ha
  have z2 : ptx r h [[fn 0]] ∈ range z := by
    obtain ⟨a, ha, t⟩ := S.2.2.2.1
    have : px r h z a = ptx r h [[fn 0]] := (T (5, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
    rw [← this]; exact mem ha
  refine cf_of_parts r h z0 z1 z2 ?_
  have key : ∀ a, a < D.1 → Pf r h (range z) (px r h z a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha
    refine rf_part r h z0 z1 (mem ha) ?_ ?_
    · rintro _ ⟨b, rfl⟩ l
      rw [← px_eq r h z b.2] at l ⊢
      refine ih b ?_ b.2
      by_contra c
      rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
      · exact lt_asymm l (inc b.2 c)
      · rw [← c] at l; exact lt_irrefl _ l
    · rcases S.2.2.2.2 a ha with t | t | t | ⟨b, hb, c, hc, t, t'⟩ | ⟨b, hb, c, hc, t, k1, k2, k3⟩
      · exact .inl (isz ha t)
      · exact .inr (.inl (iso1 ha t))
      · exact .inr (.inr (.inl ⟨t3 ha t.1, t4 ha t.2⟩))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inl ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hc' t', (T (1, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t⟩)))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inr ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hb' k1, ⟨t3 hc' k2, t4 hc' k3⟩, (T (2, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t⟩)))
  rintro _ ⟨a, rfl⟩
  rw [← px_eq r h z a.2]; exact key a a.2

/-! ### Closed sets give patterns -/

theorem tup_copF (v : List (Tx J)) : CopF r h (typF v) (tup r h v) := (copF_typF r h v _).mpr fun c _ hc => by
  rw [px_eq r h _ hc.1, px_eq r h _ hc.2.1, px_eq r h _ hc.2.2]; exact relf_tsf r h _ _ _ _

/-- **The facts of a closed set form a pattern.** -/
theorem cpf_typF [WellFoundedLT J] {v : List (Tx J)} (H : Inc v) (C : Cf r h (ptS r h v)) : CPf (typF v) := by
  have tr (c : Cd) (k : c.1 < 7) (hc : In v.length c) : Tru (typF v) c ↔ relf r h c.1 (ptx r h (E v c.2.1)) (ptx r h (E v c.2.2.1)) (ptx r h (E v c.2.2.2)) := by
    rw [relf_tsf]; exact tru_typF k hc
  have low {a : ℕ} (ha : a < v.length) {p} (hp : p ∈ ptS r h v) (l : p < ptx r h (E v a)) : ∃ b < a, b < v.length ∧ ptx r h (E v b) = p := by
    obtain ⟨K, hK, rfl⟩ := hp
    obtain ⟨b, hb, e⟩ := mem_E hK
    refine ⟨b, ?_, hb, by rw [e]⟩
    by_contra c
    rw [← e] at l
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
    · exact lt_asymm l (inc_lt r h H hb c)
    · rw [c] at l; exact lt_irrefl _ l
  have is1 {a : ℕ} (ha : a < v.length) (e : ptx r h (E v a) = ptx r h [[]]) : Tru (typF v) (2, a, a, a) ∧ Tru (typF v) (3, a, a, a) := by
    refine ⟨(tr (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_, (tr (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_⟩
    · change Mul r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
      rw [e]; exact (mul_name r h [] [] _).mpr rfl
    · change IndA r h (ptx r h (E v a))
      rw [e]; exact indA_one r h []
  have is0 {a : ℕ} (ha : a < v.length) (e : ptx r h (E v a) = ptx r h []) : Tru (typF v) (1, a, a, a) := by
    refine (tr (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_
    change Add r h (ptx r h (E v a)) (ptx r h (E v a)) (ptx r h (E v a))
    rw [e]; exact (add_name r h [] [] _).mpr rfl
  have S : ShF (typF v) := by
    refine ⟨fun a ha b l => ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · have ha : a < v.length := ha
      exact (tr (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mpr (inc_lt r h H ha l)
    · obtain ⟨K, hK, e⟩ := C.zero
      obtain ⟨a, ha, e'⟩ := mem_E hK
      exact ⟨a, ha, is0 ha (by rw [e', e])⟩
    · obtain ⟨K, hK, e⟩ := C.one
      obtain ⟨a, ha, e'⟩ := mem_E hK
      exact ⟨a, ha, is1 ha (by rw [e', e])⟩
    · obtain ⟨K, hK, e⟩ := C.om
      obtain ⟨a, ha, e'⟩ := mem_E hK
      refine ⟨a, ha, (tr (5, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_⟩
      change ptx r h (E v a) = _
      rw [e', e]
    · have ha : a < v.length := ha
      rcases C.rf (p := ptx r h (E v a)) ⟨_, E_mem ha, rfl⟩ with e | e | c | ⟨a', ha', b', hb', l1, l2, i, k⟩ | ⟨q, hq, l, hl', l1, l2, i, il, k⟩
      · exact .inl (is0 ha e)
      · exact .inr (.inl (is1 ha e))
      · exact .inr (.inr (.inl ⟨(tr (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr c.1, (tr (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr c.2⟩))
      · obtain ⟨b, hb, lb, rfl⟩ := low ha ha' l1
        obtain ⟨c, hc, lc, rfl⟩ := low ha hb' l2
        exact .inr (.inr (.inr (.inl ⟨b, hb, c, hc, (tr (1, b, c, a) (by norm_num) ⟨lb, lc, ha⟩).mpr k, (tr (3, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr i⟩)))
      · obtain ⟨b, hb, lb, rfl⟩ := low ha hq l1
        obtain ⟨c, hc, lc, rfl⟩ := low ha hl' l2
        exact .inr (.inr (.inr (.inr ⟨b, hb, c, hc, (tr (2, b, c, a) (by norm_num) ⟨lb, lc, ha⟩).mpr k, (tr (3, b, b, b) (by norm_num) ⟨lb, lb, lb⟩).mpr i,
          (tr (3, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr il.1, (tr (4, c, c, c) (by norm_num) ⟨lc, lc, lc⟩).mpr il.2⟩)))
  refine ⟨?_, S⟩
  obtain ⟨T, -, -⟩ := facts_of_copy r h (typF_full v) (typF_wf v) S (tup_copF r h v)
  refine typF_eq (by simp [typF]) fun c k hc => ?_
  have hc' : In (typF v).1 c := hc
  rw [E_nm _ hc'.1, E_nm _ hc'.2.1, E_nm _ hc'.2.2, ← T c k hc']
  exact (tru_typF k hc).symm

/-- **The pattern of the least closed set around the points of v.** -/
def patF (v : List (Tx J)) : Dat := typF (hs (hulf v))

/-- S is a copy of D. -/
def IsF' (D : Dat) (S : Set ((times r h).Iter J)) : Prop := ∃ z : Fin D.1 → (times r h).Iter J, CopF r h D z ∧ range z = S

theorem patF_cp [WellFoundedLT J] (v : List (Tx J)) : CPf (patF v) ∧ IsF' r h (patF v) (ptS r h (hulf v)) :=
  ⟨cpf_typF r h (hs_inc _) (by rw [hs_pts]; exact hulf_cf r h v), _, tup_copF r h _, (tup_range r h _).trans (hs_pts r h _)⟩

/-- **Every finite closed set is a copy of a pattern.** -/
theorem exists_patF [WellFoundedLT J] {S : Set ((times r h).Iter J)} (hS : S.Finite) (C : Cf r h S) : ∃ D, CPf D ∧ IsF' r h D S := by
  obtain ⟨v, e, -, -, s, least⟩ := exists_hulf r h S hS
  have : ptS r h (hulf v) = S := Subset.antisymm (least S C Subset.rfl) s
  exact ⟨patF v, this ▸ patF_cp r h v⟩

end

/-! ### One pattern for each closed set, and isomorphic sets -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J']

/-- **The facts determine the pattern.** -/
theorem cpf_ext {D D' : Dat} (P : CPf D) (P' : CPf D') {x : Fin D.1 → (times r h).Iter J} {y : Fin D'.1 → (times r' h').Iter J'} (hx : CopF r h D x) (hy : CopF r' h' D' y)
    (l : D.1 = D'.1) (H : ∀ c : Cd, c.1 < 7 → In D.1 c → (relf r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔
      relf r' h' c.1 (px r' h' y c.2.1) (px r' h' y c.2.2.1) (px r' h' y c.2.2.2))) : D = D' := by
  have go {D : Dat} (P : CPf D) (c : Cd) (k : c.1 < 7) (hc : In D.1 c) : Tru D c ↔ tsf c.1 (E ((List.range D.1).map (nmF ℕ D)) c.2.1)
      (E ((List.range D.1).map (nmF ℕ D)) c.2.2.1) (E ((List.range D.1).map (nmF ℕ D)) c.2.2.2) := by
    have : Tru D c ↔ Tru (typF ((List.range D.1).map (nmF ℕ D))) c := by rw [← P.1]
    rw [this]; exact tru_typF k (by simpa using hc)
  have : typF ((List.range D.1).map (nmF ℕ D)) = typF ((List.range D'.1).map (nmF ℕ D')) := typF_eq (by simp [l]) fun c k hc => by
    have hc : In D.1 c := by simpa using hc
    have hc' : In D'.1 c := l ▸ hc
    rw [← go P c k hc, ← go P' c k hc', copF_tru r h P.full hx c k hc, copF_tru r' h' P'.full hy c k hc']
    exact H c k hc
  exact P.1.trans (this.trans P'.1.symm)

/-- **Isomorphic sets**: there is a bijection that keeps the seven relations. -/
def IsoF (S : Set ((times r h).Iter J)) (S' : Set ((times r' h').Iter J')) : Prop :=
  ∃ f : S ≃ S', ∀ k < 7, ∀ p q t : S, relf r h k (p : (times r h).Iter J) (q : (times r h).Iter J) (t : (times r h).Iter J) ↔
    relf r' h' k (f p : (times r' h').Iter J') (f q : (times r' h').Iter J') (f t : (times r' h').Iter J')

/-- **Same pattern iff isomorphic**, for closed sets in any two worlds. -/
theorem iso_iffF {D D' : Dat} (P : CPf D) (P' : CPf D') {S : Set ((times r h).Iter J)} {S' : Set ((times r' h').Iter J')} (H : IsF' r h D S) (H' : IsF' r' h' D' S') :
    D = D' ↔ IsoF r h r' h' S S' := by
  obtain ⟨x, hx, rfl⟩ := H
  obtain ⟨y, hy, rfl⟩ := H'
  have mx := (copF_closed r h P.full P.2 hx).1
  have my := (copF_closed r' h' P'.full P'.2 hy).1
  constructor
  · rintro rfl
    let ex := Equiv.ofInjective x mx.injective
    let ey := Equiv.ofInjective y my.injective
    refine ⟨ex.symm.trans ey, fun k l p q t => ?_⟩
    obtain ⟨a, rfl⟩ := ex.surjective p
    obtain ⟨b, rfl⟩ := ex.surjective q
    obtain ⟨c, rfl⟩ := ex.surjective t
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hc : In D.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
    have h1 := copF_tru r h P.full hx _ l hc
    have h2 := copF_tru r' h' P.full hy _ l hc
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at h1
    rw [px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2] at h2
    exact h1.symm.trans h2
  · rintro ⟨f, hf⟩
    have l : D.1 = D'.1 := by
      have a := (Equiv.ofInjective x mx.injective).trans (f.trans (Equiv.ofInjective y my.injective).symm)
      simpa using Fintype.card_congr a
    obtain ⟨n, F⟩ := D
    obtain ⟨n', F'⟩ := D'
    simp only at l
    subst l
    let x' (a : Fin n) : range x := ⟨x a, a, rfl⟩
    have mf : StrictMono fun a => (f (x' a) : (times r' h').Iter J') := fun a b l => (hf 0 (by norm_num) (x' a) (x' b) (x' b)).mp (mx l)
    have e : (fun a => (f (x' a) : (times r' h').Iter J')) = y := by
      refine (mf.range_inj my).mp ?_
      ext p
      constructor
      · rintro ⟨a, rfl⟩; exact (f (x' a)).2
      · rintro hp
        obtain ⟨⟨_, a, rfl⟩, e⟩ := f.surjective ⟨p, hp⟩
        exact ⟨a, congrArg Subtype.val e⟩
    refine cpf_ext r h r' h' P P' hx hy rfl fun c k hc => ?_
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2, px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2, ← e]
    exact hf c.1 k (x' ⟨_, hc.1⟩) (x' ⟨_, hc.2.1⟩) (x' ⟨_, hc.2.2⟩)

end

end LogicUnity.CrossRepo.MainMeasFrl
