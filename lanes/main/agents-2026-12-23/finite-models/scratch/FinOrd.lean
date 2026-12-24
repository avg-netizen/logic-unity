import FinCmp

/-!
# WEAK BASE, finite objects: the comparator is a total preorder, in every model of RCA₀ (L1)

Section 5 of the paper proof (`finite-proof-second/PROOF.md`) inside any model of RCA₀. All statements are about all numbers of the model; each number is an expression and a sum.
* `T3 x y z`: the composition table of a total preorder. `cN_T3`: the notations.
* `cE_swap`, `cC_swap`: (E1). `s1_gt`, `s1_lt`: the scan as a largest value over the parts of the move (`Part`). `scan_mono`: (P). `scan`: (A), the scan lemma. `parts`, `mv_mono`: (Parts), (Mono).
* **`cE_T3`, `cC_T3`: (Tr)**, transitivity with all strict forms; with `cE_swap` the comparator is a total preorder on expressions and on sums.
All inductions are strong inductions on the sum of the codes, for bounded formulas with set parameters. Weights and fuel are not used.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Numbers and notations -/

theorem cO_lt {x y : 𝔐.N} : cO x y = .lt ↔ x < y := by unfold cO; split_ifs <;> simp_all
theorem cO_gt {x y : 𝔐.N} : cO x y = .gt ↔ y < x := by
  unfold cO; split_ifs with a b
  · simp [a.le]
  · simp [b]
  · simp [b]
theorem cO_eq {x y : 𝔐.N} : cO x y = .eq ↔ x = y := by
  unfold cO; split_ifs with a b
  · simp [a.ne]
  · simp [b.ne']
  · simp [le_antisymm (not_lt.mp b) (not_lt.mp a)]
theorem cO_swap (x y : 𝔐.N) : cO x y = (cO y x).swap := by
  rcases lt_trichotomy x y with h | h | h
  · rw [cO_lt.mpr h, cO_gt.mpr h]; rfl
  · rw [cO_eq.mpr h, cO_eq.mpr h.symm]; rfl
  · rw [cO_gt.mpr h, cO_lt.mpr h]; rfl

theorem cN_swap (a b : 𝔐.N) : cN a b = (cN b a).swap := by
  refine ind_sum2 (R := fun a b => cN a b = (cN b a).swap) (by odd [ofn_cN.app2]) (fun a b ih => ?_) a b
  rw [cN_def a b, cN_def b a]
  by_cases a0 : a = 0
  · by_cases b0 : b = 0 <;> simp [a0, b0]
  by_cases b0 : b = 0
  · simp [a0, b0]
  have h1 := ih _ _ (add_lt_add (hd_lt a0) (hd_lt b0))
  have h2 := ih _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt a0)) ((tl_le _).trans_lt (tl_lt b0)))
  have h3 := cO_swap (hd (tl a)) (hd (tl b))
  simp only [a0, b0, if_false, h1, h2, h3]
  cases cN (hd b) (hd a) <;> cases cO (hd (tl b)) (hd (tl a)) <;> rfl

/-- The composition table of a total preorder. -/
def T3 (x y z : Ordering) : Prop := (x ≠ .gt → y ≠ .gt → z ≠ .gt) ∧ (x = .lt → y ≠ .gt → z = .lt) ∧ (x ≠ .gt → y = .lt → z = .lt) ∧ (x = .eq → y = .eq → z = .eq)

/-- The table follows from transitivity of ≤ at the permuted triples. -/
theorem T3.of {A : Type*} {R : A → A → Ordering} (sw : ∀ a b, R a b = (R b a).swap) {a b c : A} (h1 : R a b ≠ .gt → R b c ≠ .gt → R a c ≠ .gt) (h2 : R b c ≠ .gt → R c a ≠ .gt → R b a ≠ .gt)
    (h3 : R c a ≠ .gt → R a b ≠ .gt → R c b ≠ .gt) (h4 : R c b ≠ .gt → R b a ≠ .gt → R c a ≠ .gt) : T3 (R a b) (R b c) (R a c) := by
  rw [sw c a, sw b a] at h2; rw [sw c a, sw c b] at h3; rw [sw c b, sw b a, sw c a] at h4
  unfold T3
  revert h1 h2 h3 h4
  cases R a b <;> cases R b c <;> cases R a c <;> simp

theorem T3.sel {x y z x' y' z' : Ordering} (h : T3 x y z) (k : T3 x' y' z') : T3 (sel x .lt x' .gt) (sel y .lt y' .gt) (sel z .lt z' .gt) := by
  unfold T3 at *
  revert h k
  cases x <;> cases y <;> cases z <;> simp

theorem cO_T3 (x y z : 𝔐.N) : T3 (cO x y) (cO y z) (cO x z) := by
  have g {x y : 𝔐.N} : cO x y ≠ .gt ↔ x ≤ y := by rw [Ne, cO_gt, not_lt]
  exact T3.of cO_swap (by simp only [g]; exact le_trans) (by simp only [g]; exact le_trans) (by simp only [g]; exact le_trans) (by simp only [g]; exact le_trans)

theorem cN_T3 (a b c : 𝔐.N) : T3 (cN a b) (cN b c) (cN a c) := by
  have key : ∀ a b c : 𝔐.N, cN a b ≠ .gt → cN b c ≠ .gt → cN a c ≠ .gt := by
    refine ind_sum3 (by simp only [ne_eq]; repeat' first | apply OFn.sig | odd [ofn_cN.app2]) fun a b c ih => ?_
    have T {x y z : 𝔐.N} (hx : x < a) (hy : y < b) (hz : z < c) : T3 (cN x y) (cN y z) (cN x z) := by
      have l : x + y + z < a + b + c := add_lt_add (add_lt_add hx hy) hz
      exact T3.of cN_swap (ih _ _ _ l) (ih _ _ _ (lt_of_eq_of_lt (by ring) l)) (ih _ _ _ (lt_of_eq_of_lt (by ring) l)) (ih _ _ _ (lt_of_eq_of_lt (by ring) l))
    rw [cN_def a b, cN_def b c, cN_def a c]
    by_cases a0 : a = 0
    · by_cases b0 : b = 0 <;> by_cases c0 : c = 0 <;> simp [a0, b0, c0]
    by_cases b0 : b = 0
    · simp [a0, b0]
    by_cases c0 : c = 0
    · simp [b0, c0]
    simp only [a0, b0, c0, if_false]
    exact ((T (hd_lt a0) (hd_lt b0) (hd_lt c0)).sel ((cO_T3 _ _ _).sel (T ((tl_le _).trans_lt (tl_lt a0)) ((tl_le _).trans_lt (tl_lt b0)) ((tl_le _).trans_lt (tl_lt c0))))).1
  exact T3.of cN_swap (key _ _ _) (key _ _ _) (key _ _ _) (key _ _ _)
theorem cN_zero (e : 𝔐.N) : cN 0 e = .eq ∧ e = 0 ∨ cN 0 e = .lt ∧ e ≠ 0 := by rw [cN_def]; by_cases h : e = 0 <;> simp [h]

/-! ### (E1): the clauses are mirror images -/

theorem cmp_swap (u v : 𝔐.N) : cE u v = (cE v u).swap ∧ cC u v = (cC v u).swap := by
  refine ind_sum2 (R := fun u v => cE u v = (cE v u).swap ∧ cC u v = (cC v u).swap) (by odd [ofn_cE.app2, ofn_cC.app2]) (fun u v ih => ?_) u v
  by_cases u0 : u = 0
  · rw [cE_def u v, cE_def v u, cC_def u v, cC_def v u]; by_cases v0 : v = 0 <;> simp [SE, SC, u0, v0]
  by_cases v0 : v = 0
  · rw [cE_def u v, cE_def v u, cC_def u v, cC_def v u]; simp [SE, SC, u0, v0]
  have M {a b : 𝔐.N} (l : a < u) (l' : b < v) := ih _ _ (add_lt_add l l')
  constructor
  · rw [cE_def u v, cE_def v u]
    simp only [SE, u0, v0, if_false]
    rcases lt_trichotomy (hd u) (hd v) with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp only [h, lt_irrefl, if_false]
      rw [(M (t1_lt u0) (t1_lt v0)).1, (M (t2_lt u0) (t2_lt v0)).1, (M (t3_lt u0) (t3_lt v0)).2]
      cases cE (t1 v) (t1 u) <;> cases cE (t2 v) (t2 u) <;> simp
    · simp [h, not_lt.mpr h.le]
  · rw [cC_def u v, cC_def v u]
    simp only [SC, ST, u0, v0, if_false]
    rw [(M (ato_lt u0) (ato_lt v0)).1, (M (tl_lt u0) (tl_lt v0)).2, cN_swap (xp u) (xp v)]
    by_cases a : op u = 0 <;> by_cases b : op v = 0 <;> simp only [a, b, if_true, if_false] <;> cases cE (ato v) (ato u) <;> cases cN (xp v) (xp u) <;> simp
theorem cE_swap (u v : 𝔐.N) : cE u v = (cE v u).swap := (cmp_swap u v).1
theorem cC_swap (u v : 𝔐.N) : cC u v = (cC v u).swap := (cmp_swap u v).2
theorem cE_refl (u : 𝔐.N) : cE u u = .eq := by have := cE_swap u u; revert this; cases cE u u <;> simp
theorem cC_refl (u : 𝔐.N) : cC u u = .eq := by have := cC_swap u u; revert this; cases cC u u <;> simp

/-! ### The scan as a largest value over the parts -/

/-- y is a part of the move u that the scan looks at; t is the value of the scan at y ≡ x: > for p; ≡ or > for q (c empty or not); ≡ or > for the first atom a of c (c = [(a,0)] or not). -/
def Part (u y : 𝔐.N) (t : Ordering) : Prop :=
  (y = t1 u ∧ t = .gt) ∨ (y = t2 u ∧ (t3 u = 0 ∧ t = .eq ∨ t3 u ≠ 0 ∧ t = .gt)) ∨
    (y = ato (t3 u) ∧ t3 u ≠ 0 ∧ op (t3 u) ≠ 0 ∧ ((xp (t3 u) = 0 ∧ tl (t3 u) = 0) ∧ t = .eq ∨ ¬ (xp (t3 u) = 0 ∧ tl (t3 u) = 0) ∧ t = .gt))

theorem Part.lt {u y : 𝔐.N} {t : Ordering} (h : Part u y t) (u0 : u ≠ 0) : y < u := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  exacts [t1_lt u0, t2_lt u0, ato3_lt u0]
theorem Part.ne {u y : 𝔐.N} {t : Ordering} (h : Part u y t) : t ≠ .lt := by
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp

theorem s1_gt {u x : 𝔐.N} : s1 u x = .gt ↔ ∃ y t, Part u y t ∧ sel (cE y x) .lt t .gt = .gt := by
  simp only [s1, S1, S2, S3, Part]
  constructor
  · intro h
    cases h1 : cE (t1 u) x
    · by_cases c : t3 u = 0
      · cases h2 : cE (t2 u) x <;> simp [h1, h2, c] at h
        exact ⟨t2 u, .eq, .inr (.inl ⟨rfl, .inl ⟨c, rfl⟩⟩), by rw [h2]; rfl⟩
      · cases h2 : cE (t2 u) x
        · by_cases o : op (t3 u) = 0
          · simp [h1, h2, o] at h
          · by_cases e : xp (t3 u) = 0 ∧ tl (t3 u) = 0
            · exact ⟨ato (t3 u), .eq, .inr (.inr ⟨rfl, c, o, .inl ⟨e, rfl⟩⟩), by simpa [h1, h2, c, o, e] using h⟩
            · exact ⟨ato (t3 u), .gt, .inr (.inr ⟨rfl, c, o, .inr ⟨e, rfl⟩⟩), by simpa only [h1, h2, c, o, e, sel_lt, or_self, if_false] using h⟩
        · exact ⟨t2 u, .gt, .inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩), by rw [h2]; rfl⟩
        · exact ⟨t2 u, .gt, .inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩), by rw [h2]; rfl⟩
    · exact ⟨t1 u, .gt, .inl ⟨rfl, rfl⟩, by rw [h1]; rfl⟩
    · exact ⟨t1 u, .gt, .inl ⟨rfl, rfl⟩, by rw [h1]; rfl⟩
  · rintro ⟨y, t, ⟨rfl, rfl⟩ | ⟨rfl, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩ | ⟨rfl, c, o, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩, h⟩
    · cases h1 : cE (t1 u) x <;> simp_all
    · cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> simp_all
    · cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> simp_all
    · cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> simp_all
    · cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> simp only [sel_lt, sel_eq, sel_gt, c, o, e, or_self, if_false, h]
theorem s1_lt {u x : 𝔐.N} : s1 u x = .lt ↔ ∀ y t, Part u y t → cE y x = .lt := by
  constructor
  · intro h
    have g : ∀ y t, Part u y t → sel (cE y x) .lt t .gt ≠ .gt := fun y t p k => by have := s1_gt.mpr ⟨y, t, p, k⟩; rw [h] at this; cases this
    rintro y t (⟨rfl, rfl⟩ | ⟨rfl, k⟩ | ⟨rfl, c, o, k⟩) <;> simp only [s1, S1, S2, S3] at h
    · cases h1 : cE (t1 u) x <;> simp_all
    · by_cases c : t3 u = 0 <;> cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> simp_all
    · have g := g _ _ (.inr (.inr ⟨rfl, c, o, k⟩))
      cases h1 : cE (t1 u) x <;> cases h2 : cE (t2 u) x <;> cases h3 : cE (ato (t3 u)) x <;> simp only [h1, h2, h3, sel_lt, sel_eq, sel_gt, c, o, or_self, if_false] at h g <;>
        first | rfl | cases h | exact absurd rfl g | (split_ifs at h)
  · intro h
    have a := h _ _ (.inl ⟨rfl, rfl⟩)
    have b : cE (t2 u) x = .lt := by
      by_cases c : t3 u = 0
      · exact h _ _ (.inr (.inl ⟨rfl, .inl ⟨c, rfl⟩⟩))
      · exact h _ _ (.inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩))
    simp only [s1, S1, S2, S3, a, b, sel_lt]
    by_cases c : t3 u = 0 ∨ op (t3 u) = 0
    · simp [c]
    · obtain ⟨c1, c2⟩ := not_or.mp c
      have : cE (ato (t3 u)) x = .lt := by
        by_cases e : xp (t3 u) = 0 ∧ tl (t3 u) = 0
        · exact h _ _ (.inr (.inr ⟨rfl, c1, c2, .inl ⟨e, rfl⟩⟩))
        · exact h _ _ (.inr (.inr ⟨rfl, c1, c2, .inr ⟨e, rfl⟩⟩))
      rw [if_neg c, this, sel_lt]
theorem Part.ne_gt {u y x : 𝔐.N} {t : Ordering} (h : Part u y t) (k : s1 u x ≠ .gt) : sel (cE y x) .lt t .gt ≠ .gt := fun e => k (s1_gt.mpr ⟨y, t, h, e⟩)
/-- (P): the scans decrease. -/
theorem scan_mono (u x : 𝔐.N) : (s1 u x = .lt → s2 u x = .lt ∧ s3 u x = .lt) ∧ (s1 u x ≠ .gt → s2 u x ≠ .gt ∧ s3 u x ≠ .gt) := by
  simp only [s1, s2, s3, S1, S2]
  by_cases c : t3 u = 0
  · have : S3 cE u x = .lt := by simp [S3, c]
    rw [this]; cases cE (t1 u) x <;> cases cE (t2 u) x <;> simp [c]
  · cases cE (t1 u) x <;> cases cE (t2 u) x <;> simp [c]

/-! ### (A): the scan lemma -/

/-- D1 and D2 of the paper proof: the scans in the two directions, under the hypothesis for the parts. -/
theorem scan_dual {u v : 𝔐.N} (hu : ∀ z, z < v → (s1 u z = .gt → cE u z = .gt) ∧ (s1 u z = .eq → cE u z ≠ .lt)) (hv : ∀ y, y < u → (s1 v y = .gt → cE v y = .gt) ∧ (s1 v y = .eq → cE v y ≠ .lt))
    (u0 : u ≠ 0) (v0 : v ≠ 0) : (s1 u v = .gt → s1 v u = .lt) ∧ (s1 u v = .eq → s1 v u ≠ .gt) := by
  -- the hypothesis at a part y of u, read backwards
  have B {y : 𝔐.N} (l : y < u) : (cE y v = .gt → s1 v y = .lt) ∧ (cE y v = .eq → s1 v y ≠ .gt) := by
    have := hv y l; rw [cE_swap v y] at this
    revert this; cases cE y v <;> cases s1 v y <;> simp
  constructor
  · intro h
    obtain ⟨y, t, p, k⟩ := s1_gt.mp h
    refine s1_lt.mpr fun z t' p' => ?_
    have : sel (cE y z) .lt t .gt = .gt := by
      rw [cE_swap y z]
      cases e : cE y v
      · rw [e] at k; cases k
      · rw [e] at k; have k : t = .gt := k; subst k
        have := p'.ne_gt ((B (p.lt u0)).2 e)
        revert this; cases cE z y <;> simp
      · rw [s1_lt.mp ((B (p.lt u0)).1 e) z t' p']; rfl
    have := (hu z (p'.lt v0)).1 (s1_gt.mpr ⟨y, t, p, this⟩)
    rw [cE_swap, this]; rfl
  · intro h
    have : ∃ y t, Part u y t ∧ cE y v ≠ .lt := by
      by_contra c; push Not at c; rw [s1_lt.mpr c] at h; cases h
    obtain ⟨y, t, p, k⟩ := this
    have k' := p.ne_gt (x := v) (by rw [h]; simp)
    have e : cE y v = .eq ∧ t = .eq := by have := p.ne; revert k k' this; cases cE y v <;> cases t <;> simp
    intro g
    obtain ⟨z, t', p', g⟩ := s1_gt.mp g
    have a := p'.ne_gt ((B (p.lt u0)).2 e.1)
    have b := hu z (p'.lt v0)
    rw [cE_swap u z] at b
    cases c : cE z y
    · have := b.1 (s1_gt.mpr ⟨y, t, p, by rw [cE_swap y z, c]; rfl⟩)
      revert this g; cases cE z u <;> simp
    · rw [c] at a
      have : s1 u z ≠ .lt := fun h => by have := s1_lt.mp h y t p; rw [cE_swap, c] at this; cases this
      revert this b g a; cases s1 u z <;> cases cE z u <;> cases t' <;> simp
    · rw [c] at a; exact a rfl

theorem cE_ne {u v : 𝔐.N} (u0 : u ≠ 0) (v0 : v ≠ 0) : cE u v = if hd u < hd v then s1 u v else if hd v < hd u then (s1 v u).swap else
    sel (cE (t1 u) (t1 v)) (s2 u v) (sel (cE (t2 u) (t2 v)) (s3 u v) (cC (t3 u) (t3 v)) (s3 v u).swap) (s2 v u).swap := by rw [cE_def]; simp only [SE, u0, v0, if_false]
theorem cC_nil (c : 𝔐.N) (h : c ≠ 0) : cC c 0 = .gt := by rw [cC_def]; simp [SC, h]
theorem cN_nil (c : 𝔐.N) (h : c ≠ 0) : cN c 0 = .gt := by rw [cN_def]; simp [h]

/-- **(A) The scan lemma.** -/
theorem scan (u x : 𝔐.N) (h : u ≠ 0) : (s1 u x = .gt → cE u x = .gt) ∧ (s1 u x = .eq → cE u x ≠ .lt) := by
  revert h
  refine ind_sum2 (R := fun u x => u ≠ 0 → (s1 u x = .gt → cE u x = .gt) ∧ (s1 u x = .eq → cE u x ≠ .lt)) (by simp only [ne_eq]; repeat' first | apply OFn.sig | odd [ofn_cE.app2, ofn_s1.app2]) (fun u v ih u0 => ?_) u x
  by_cases v0 : v = 0
  · have : cE u v = .gt := by rw [cE_def]; simp [SE, u0, v0]
    simp [this]
  have hu : ∀ z, z < v → (s1 u z = .gt → cE u z = .gt) ∧ (s1 u z = .eq → cE u z ≠ .lt) := fun z l => ih _ _ (add_lt_add_right l u) u0
  have hv : ∀ y, y < u → (s1 v y = .gt → cE v y = .gt) ∧ (s1 v y = .eq → cE v y ≠ .lt) := fun y l => ih _ _ (by rw [add_comm u v]; exact add_lt_add_right l v) v0
  have D := scan_dual hu hv u0 v0
  have P := scan_mono v u
  rw [cE_ne u0 v0]
  split_ifs with n n'
  · exact ⟨fun h => h, fun h k => by rw [h] at k; cases k⟩
  · revert D; cases s1 u v <;> cases s1 v u <;> simp
  -- equal stages
  cases hp : cE (t1 u) (t1 v)
  case gt => revert D P; simp only [sel_gt]; cases s1 u v <;> cases s1 v u <;> cases s2 v u <;> simp
  all_goals
    have p1 : cE (t1 u) v = .lt := by
      have := (hv _ (t1_lt u0)).1 (s1_gt.mpr ⟨_, _, .inl ⟨rfl, rfl⟩, by rw [cE_swap, hp]; rfl⟩)
      rw [cE_swap, this]; rfl
    have s12 : s1 u v = s2 u v := by simp only [s1, S1, p1, sel_lt]
  case lt => rw [s12]; exact ⟨fun h => h, fun h k => by rw [h] at k; cases k⟩
  simp only [sel_eq]
  cases hq : cE (t2 u) (t2 v)
  case gt => revert D P; simp only [sel_gt]; cases s1 u v <;> cases s1 v u <;> cases s3 v u <;> simp
  case lt =>
    have q1 : cE (t2 u) v = .lt := by
      have := (hv _ (t2_lt u0)).1 (by
        by_cases c : t3 v = 0
        · exact s1_gt.mpr ⟨_, _, .inr (.inl ⟨rfl, .inl ⟨c, rfl⟩⟩), by rw [cE_swap, hq]; rfl⟩
        · exact s1_gt.mpr ⟨_, _, .inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩), by rw [cE_swap, hq]; rfl⟩)
      rw [cE_swap, this]; rfl
    have : s1 u v = s3 u v := by rw [s12]; simp only [s2, S2, q1, sel_lt]
    rw [this]; exact ⟨fun h => h, fun h k => by rw [h] at k; cases k⟩
  simp only [sel_eq]
  have q1 : cE (t2 u) v = .lt ∨ cE (t2 u) v = .eq ∧ t3 v = 0 := by
    by_cases c : t3 v = 0
    · have a : s1 v (t2 u) ≠ .lt := fun h => by have := s1_lt.mp h _ _ (.inr (.inl ⟨rfl, .inl ⟨c, rfl⟩⟩)); rw [cE_swap, hq] at this; cases this
      have b := hv _ (t2_lt u0)
      rw [cE_swap v] at b
      revert a b; cases s1 v (t2 u) <;> cases cE (t2 u) v <;> simp [c]
    · have := (hv _ (t2_lt u0)).1 (s1_gt.mpr ⟨_, _, .inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩), by rw [cE_swap, hq]; rfl⟩)
      left; rw [cE_swap, this]; rfl
  rw [s12]
  rcases q1 with q1 | ⟨q1, c'⟩
  swap
  · simp only [s2, S2, q1, sel_eq, c']
    by_cases c : t3 u = 0
    · simp [c, cC_refl]
    · simp [c, cC_nil _ c]
  simp only [s2, S2, q1, sel_lt, S3]
  by_cases c : t3 u = 0
  · simp [c]
  by_cases o : op (t3 u) = 0
  · simp [o]
  simp only [c, o, or_self, if_false]
  by_cases c' : t3 v = 0
  · rw [c', cC_nil _ c]; simp
  rw [cC_def]
  simp only [SC, ST, c, c', o, if_false]
  by_cases o' : op (t3 v) = 0
  · simp [o']
  simp only [o', if_false]
  have a' : ∃ t, Part v (ato (t3 v)) t ∧ (t = .eq → xp (t3 v) = 0 ∧ tl (t3 v) = 0) := by
    by_cases e : xp (t3 v) = 0 ∧ tl (t3 v) = 0
    · exact ⟨.eq, .inr (.inr ⟨rfl, c', o', .inl ⟨e, rfl⟩⟩), fun _ => e⟩
    · exact ⟨.gt, .inr (.inr ⟨rfl, c', o', .inr ⟨e, rfl⟩⟩), fun h => by cases h⟩
  obtain ⟨t, pt, ht⟩ := a'
  have b := hv _ (ato3_lt u0)
  rw [cE_swap v] at b
  cases ha : cE (ato (t3 u)) v
  · simp
  · -- a ≡ v
    have g : s1 v (ato (t3 u)) ≠ .gt := fun h => by have := b.1 h; rw [ha] at this; cases this
    have g := pt.ne_gt g
    have tn := pt.ne
    rw [cE_swap] at g
    cases hh : cE (ato (t3 u)) (ato (t3 v))
    · rw [hh] at g; exact absurd rfl g
    · rw [hh] at g
      have t' : t = .eq := by revert g tn; cases t <;> simp
      obtain ⟨e1, e2⟩ := ht t'
      simp only [sel_eq, e1, e2]
      by_cases e : xp (t3 u) = 0
      · by_cases f : tl (t3 u) = 0
        · simp [e, f, cN_def (0 : 𝔐.N) 0, cC_refl]
        · simp [e, f, cN_def (0 : 𝔐.N) 0, cC_nil _ f]
      · simp [e, cN_nil _ e]
    · simp
  · have g : s1 v (ato (t3 u)) = .lt := by revert b; rw [ha]; cases s1 v (ato (t3 u)) <;> simp
    have := s1_lt.mp g _ _ pt
    rw [cE_swap (ato (t3 u)) (ato (t3 v)), this]; simp

/-! ### (Tr): transitivity -/

/-- The comparison of the keys (n; p, q). -/
noncomputable def cK (u v : 𝔐.N) : Ordering := sel (cO (hd u) (hd v)) .lt (sel (cE (t1 u) (t1 v)) .lt (cE (t2 u) (t2 v)) .gt) .gt

theorem cK_spec {u v : 𝔐.N} (u0 : u ≠ 0) (v0 : v ≠ 0) : (cK u v = .lt → s1 u v ≠ .gt → cE u v ≠ .gt) ∧ (cK u v = .eq → cE u v = cC (t3 u) (t3 v)) ∧ (cK u v = .gt → cE u v ≠ .gt → s1 v u ≠ .lt) := by
  have P := scan_mono v u
  have Q := scan_mono u v
  rw [cE_ne u0 v0, cK]
  rcases lt_trichotomy (hd u) (hd v) with h | h | h
  · simp [h, cO_lt.mpr h]
  · simp only [h, cO_eq.mpr, lt_irrefl, if_false, sel_eq]
    cases cE (t1 u) (t1 v) <;> try cases cE (t2 u) (t2 v)
    all_goals simp only [sel_lt, sel_eq, sel_gt]
    all_goals first
      | exact ⟨fun _ h => (Q.2 h).1, by simp, by simp⟩
      | exact ⟨fun _ h => (Q.2 h).2, by simp, by simp⟩
      | exact ⟨by simp, by simp, fun _ h k => h (by rw [(P.1 k).2]; rfl)⟩
      | exact ⟨by simp, by simp, fun _ h k => h (by rw [(P.1 k).1]; rfl)⟩
      | simp
  · simp only [h, cO_gt.mpr h, not_lt.mpr h.le, if_false, if_true, sel_gt]
    cases s1 v u <;> simp

theorem cmp_trans (u v w : 𝔐.N) : (cE u v ≠ .gt → cE v w ≠ .gt → cE u w ≠ .gt) ∧ (cC u v ≠ .gt → cC v w ≠ .gt → cC u w ≠ .gt) := by
  refine ind_sum3 (R := fun u v w => (cE u v ≠ .gt → cE v w ≠ .gt → cE u w ≠ .gt) ∧ (cC u v ≠ .gt → cC v w ≠ .gt → cC u w ≠ .gt))
    (by simp only [ne_eq]; repeat' first | apply OFn.sig | odd [ofn_cE.app2, ofn_cC.app2]) (fun u v w ih => ?_) u v w
  have TE {x y z : 𝔐.N} (l : x + y + z < u + v + w) : T3 (cE x y) (cE y z) (cE x z) :=
    T3.of cE_swap (ih _ _ _ l).1 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).1 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).1 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).1
  have TC {x y z : 𝔐.N} (l : x + y + z < u + v + w) : T3 (cC x y) (cC y z) (cC x z) :=
    T3.of cC_swap (ih _ _ _ l).2 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).2 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).2 (ih _ _ _ (lt_of_eq_of_lt (by ring) l)).2
  by_cases u0 : u = 0
  · constructor <;> intro _ _
    · rw [cE_def]; by_cases w0 : w = 0 <;> simp [SE, u0, w0]
    · rw [cC_def]; by_cases w0 : w = 0 <;> simp [SC, u0, w0]
  by_cases v0 : v = 0
  · constructor <;> intro h _ <;> refine absurd ?_ h
    · rw [cE_def]; simp [SE, u0, v0]
    · rw [cC_def]; simp [SC, u0, v0]
  by_cases w0 : w = 0
  · constructor <;> intro _ h <;> refine absurd ?_ h
    · rw [cE_def]; simp [SE, w0, v0]
    · rw [cC_def]; simp [SC, w0, v0]
  have L {x y z : 𝔐.N} (a : x < u) (b : y < v) (c : z < w) : x + y + z < u + v + w := add_lt_add (add_lt_add a b) c
  constructor
  · intro huv hvw
    have svw : s1 v w ≠ .gt := fun h => hvw ((scan v w v0).1 h)
    have suv : s1 u v ≠ .gt := fun h => huv ((scan u v u0).1 h)
    cases k1 : cK u v
    case gt =>
      -- key v < key u: a part y of v with u ≤ y ≤ w
      have := (cK_spec u0 v0).2.2 k1 huv
      rw [Ne, s1_lt] at this; push Not at this
      obtain ⟨y, t, p, h⟩ := this
      refine (ih u y w (add_lt_add_left (add_lt_add_right (p.lt v0) u) w)).1 (by rw [cE_swap]; revert h; cases cE y u <;> simp) ?_
      have := p.ne_gt svw; revert this; cases cE y w <;> simp
    all_goals
      cases k2 : cK v w
      case gt =>
        -- key w < key v: a part y of w with u ≤ v ≤ y
        have := (cK_spec v0 w0).2.2 k2 hvw
        rw [Ne, s1_lt] at this; push Not at this
        obtain ⟨y, t, p, h⟩ := this
        have uy := (ih u v y (add_lt_add_right (p.lt w0) (u + v))).1 huv (by rw [cE_swap]; revert h; cases cE y v <;> simp)
        have : s1 w u ≠ .lt := fun h => by have := s1_lt.mp h y t p; rw [cE_swap, this] at uy; exact uy rfl
        have S := scan w u w0
        rw [cE_swap u w]
        revert this S; cases s1 w u <;> cases cE w u <;> simp
    all_goals
      -- the keys grow
      have K : T3 (cK u v) (cK v w) (cK u w) := (cO_T3 _ _ _).sel ((TE (L (t1_lt u0) (t1_lt v0) (t1_lt w0))).sel (TE (L (t2_lt u0) (t2_lt v0) (t2_lt w0))))
      rw [k1, k2] at K
      have M : s1 u w ≠ .gt := by
        intro h
        obtain ⟨y, t, p, h⟩ := s1_gt.mp h
        have a := p.ne_gt suv
        have T := TE (x := y) (y := v) (z := w) (add_lt_add_left (add_lt_add_left (p.lt u0) v) w)
        unfold T3 at T
        revert T h a hvw; cases cE y v <;> cases cE v w <;> cases cE y w <;> cases t <;> simp
      have E := cK_spec u0 w0
      have k3 : cK u w = .lt ∨ cK u v = .eq ∧ cK v w = .eq ∧ cK u w = .eq := by rw [k1, k2]; revert K; unfold T3; cases cK u w <;> simp
      rcases k3 with k3 | ⟨a, b, c⟩
      · exact E.1 k3 M
      · rw [E.2.1 c]
        rw [(cK_spec u0 v0).2.1 a] at huv; rw [(cK_spec v0 w0).2.1 b] at hvw
        exact (ih _ _ _ (L (t3_lt u0) (t3_lt v0) (t3_lt w0))).2 huv hvw
  · rw [cC_def u v, cC_def v w, cC_def u w]
    simp only [SC, u0, v0, w0, if_false]
    have T : T3 (ST cE u v) (ST cE v w) (ST cE u w) := by
      have A := (TE (L (ato_lt u0) (ato_lt v0) (ato_lt w0))).sel (cN_T3 (xp u) (xp v) (xp w))
      have B := cN_T3 (xp u) (xp v) (xp w)
      unfold ST
      by_cases a : op u = 0 <;> by_cases b : op v = 0 <;> by_cases c : op w = 0 <;> simp only [a, b, c, if_true, if_false] <;> first | exact A | exact B | (simp [T3])
    exact (T.sel (TC (L (tl_lt u0) (tl_lt v0) (tl_lt w0)))).1

/-- **L1: the comparator on expressions is a total preorder, in every model of RCA₀**, with all strict forms. -/
theorem cE_T3 (u v w : 𝔐.N) : T3 (cE u v) (cE v w) (cE u w) := T3.of cE_swap (cmp_trans _ _ _).1 (cmp_trans _ _ _).1 (cmp_trans _ _ _).1 (cmp_trans _ _ _).1
theorem cC_T3 (u v w : 𝔐.N) : T3 (cC u v) (cC v w) (cC u w) := T3.of cC_swap (cmp_trans _ _ _).2 (cmp_trans _ _ _).2 (cmp_trans _ _ _).2 (cmp_trans _ _ _).2

theorem cE_total (u v : 𝔐.N) : cE u v ≠ .gt ∨ cE v u ≠ .gt := by rw [cE_swap v u]; cases cE u v <;> simp
theorem cE_lt_trans {u v w : 𝔐.N} (h : cE u v = .lt) (k : cE v w = .lt) : cE u w = .lt := (cE_T3 u v w).2.1 h (by rw [k]; simp)
theorem cE_irrefl (u : 𝔐.N) : cE u u ≠ .lt := by rw [cE_refl]; simp

/-! ### (Parts) and (Mono) -/

/-- The third scan is the comparison of c with [(x,0)]. -/
theorem s3_eq (u x : 𝔐.N) : s3 u x = cC (t3 u) (tm (x + 1) 0 0) := by
  rw [cC_def]
  simp only [s3, S3, SC, ST, tm_ne, op_tm, ato_tm, xp_tm, tl_tm, pd_succ, succ_ne_zero, if_false]
  by_cases c : t3 u = 0
  · simp [c]
  by_cases o : op (t3 u) = 0
  · simp [c, o]
  simp only [c, o, or_self, if_false]
  cases cE (ato (t3 u)) x
  · rfl
  · by_cases e : xp (t3 u) = 0
    · by_cases f : tl (t3 u) = 0
      · simp [e, f, cN_def (0 : 𝔐.N) 0, cC_refl]
      · simp [e, f, cN_def (0 : 𝔐.N) 0, cC_nil _ f]
    · simp [e, cN_nil _ e]
  · rfl

/-- **(Parts)**: p < u, q ≤ u, q ≡ u only if c is empty, c ≤ [(u,0)]. -/
theorem parts {u : 𝔐.N} (u0 : u ≠ 0) : cE (t1 u) u = .lt ∧ cE (t2 u) u ≠ .gt ∧ (cE (t2 u) u = .eq → t3 u = 0) ∧ cC (t3 u) (tm (u + 1) 0 0) ≠ .gt := by
  have h : s1 u u ≠ .gt := fun h => by have := (scan u u u0).1 h; rw [cE_refl] at this; cases this
  have k := ((scan_mono u u).2 h).2
  rw [s3_eq] at k
  have a := Part.ne_gt (.inl ⟨rfl, rfl⟩) h
  refine ⟨by revert a; cases cE (t1 u) u <;> simp, ?_, ?_, k⟩
  · by_cases c : t3 u = 0
    · have := Part.ne_gt (.inr (.inl ⟨rfl, .inl ⟨c, rfl⟩⟩)) h; revert this; cases cE (t2 u) u <;> simp
    · have := Part.ne_gt (.inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩)) h; revert this; cases cE (t2 u) u <;> simp
  · intro e; by_contra c
    have := Part.ne_gt (.inr (.inl ⟨rfl, .inr ⟨c, rfl⟩⟩)) h; rw [e] at this; exact this rfl

/-- **(Mono)**: the move is monotone in its four places. -/
theorem mv_mono {u v : 𝔐.N} (u0 : u ≠ 0) (v0 : v ≠ 0) (n : hd u ≤ hd v) (p : cE (t1 u) (t1 v) ≠ .gt) (q : cE (t2 u) (t2 v) ≠ .gt) (c : cC (t3 u) (t3 v) ≠ .gt) : cE u v ≠ .gt := by
  obtain ⟨a1, a2, a3, a4⟩ := parts v0
  have p1 : cE (t1 u) v = .lt := (cE_T3 _ (t1 v) _).2.2.1 p a1
  have c1 : s3 u v ≠ .gt := by rw [s3_eq]; exact (cC_T3 _ (t3 v) _).1 c a4
  have q1 : cE (t2 u) v ≠ .gt := (cE_T3 _ (t2 v) _).1 q a2
  have q2 : cE (t2 u) v = .eq → t3 u = 0 := by
    intro e
    have : cE (t2 v) v = .eq := by
      have := (cE_T3 (t2 u) (t2 v) v).2.2.1 q
      rw [e] at this; revert a2 this; cases cE (t2 v) v <;> simp
    rw [a3 this] at c
    by_contra h; exact c (cC_nil _ h)
  have S : s1 u v ≠ .gt := by
    simp only [s1, S1, S2, p1, sel_lt]
    cases e : cE (t2 u) v
    · exact c1
    · simp [q2 e]
    · exact absurd e q1
  have K := cK_spec u0 v0
  have k : cK u v ≠ .gt := by
    have : cO (hd u) (hd v) ≠ .gt := by rw [Ne, cO_gt, not_lt]; exact n
    unfold cK
    revert p q this; cases cO (hd u) (hd v) <;> cases cE (t1 u) (t1 v) <;> cases cE (t2 u) (t2 v) <;> simp
  cases k' : cK u v
  · exact K.1 k' S
  · rw [K.2.1 k']; exact c
  · exact absurd k' k

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.cE_T3
