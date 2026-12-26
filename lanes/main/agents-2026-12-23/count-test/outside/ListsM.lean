import InsM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Lists over a structure of a model.** The lexicographic order `LL` for an order given by sets, the image `mp f l` of a list, and the first use: a covering extends
over an insertion as soon as images of the new points are given (`ins_cov_M`, compare `RoadFree.ins_cov`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M]

/-! ### 1. Numbers and codes -/

theorem num_irr : ∀ x : Num M, ¬ below x x := trG (fun α o => ∀ x : α, ¬ o.lt x x) (by tp) fun x => lt_irrefl (α := ℕ) x
theorem num_tri : ∀ x y : Num M, below x y ∨ x = y ∨ below y x := trG (fun α o => ∀ x y : α, o.lt x y ∨ x = y ∨ o.lt y x) (by tp) fun x y => lt_trichotomy (α := ℕ) x y
theorem l_ext : ∀ c d : Num M, Ops.ln c = Ops.ln d → (∀ i, below i (Ops.ln c) → Ops.gt c i = Ops.gt d i) → c = d :=
  trG (fun α o => ∀ c d : α, o.ln c = o.ln d → (∀ i, o.lt i (o.ln c) → o.gt c i = o.gt d i) → c = d) (by tp) fun c d h g => gt_ext c d h g
/-- The first difference of two lists. -/
theorem l_diff : ∀ c d : Num M, c = d ∨ ∃ i, (∀ j, below j i → Ops.gt c j = Ops.gt d j) ∧ ((i = Ops.ln c ∧ below i (Ops.ln d)) ∨ (i = Ops.ln d ∧ below i (Ops.ln c)) ∨
    (below i (Ops.ln c) ∧ below i (Ops.ln d) ∧ ¬ Ops.gt c i = Ops.gt d i)) :=
  trG (fun α o => ∀ c d : α, c = d ∨ ∃ i, (∀ j, o.lt j i → o.gt c j = o.gt d j) ∧ ((i = o.ln c ∧ o.lt i (o.ln d)) ∨ (i = o.ln d ∧ o.lt i (o.ln c)) ∨
    (o.lt i (o.ln c) ∧ o.lt i (o.ln d) ∧ ¬ o.gt c i = o.gt d i))) (by tp) fun c d => by
    show c = d ∨ ∃ i : ℕ, (∀ j, j < i → QiOutside.gt c j = QiOutside.gt d j) ∧ ((i = ln c ∧ i < ln d) ∨ (i = ln d ∧ i < ln c) ∨ (i < ln c ∧ i < ln d ∧ ¬ QiOutside.gt c i = QiOutside.gt d i))
    classical
    have ex : ∃ i : ℕ, i = ln c ∨ i = ln d ∨ ¬ QiOutside.gt c i = QiOutside.gt d i := ⟨ln c, .inl rfl⟩
    have h1 := Nat.find_spec ex
    have h2 : ∀ j < Nat.find ex, ¬ j = ln c ∧ ¬ j = ln d ∧ QiOutside.gt c j = QiOutside.gt d j := fun j hj => by
      have := Nat.find_min ex hj; push Not at this; exact this
    generalize Nat.find ex = i at h1 h2
    have c1 : i ≤ ln c := by by_contra h; exact (h2 (ln c) (by omega)).1 rfl
    have c2 : i ≤ ln d := by by_contra h; exact (h2 (ln d) (by omega)).2.1 rfl
    by_cases e : i = ln c ∧ i = ln d
    · exact .inl (gt_ext c d (by omega) fun j hj => (h2 j (by omega)).2.2)
    · exact .inr ⟨i, fun j hj => (h2 j hj).2.2, by omega⟩
/-- The list with one entry has one place, the first one. -/
theorem sg_pl : ∀ x : Num M, ∃ z, (∀ j, ¬ below j z) ∧ below z (Ops.ln (Ops.sg x)) ∧ ∀ i, below i (Ops.ln (Ops.sg x)) → i = z :=
  trG (fun α o => ∀ x : α, ∃ z, (∀ j, ¬ o.lt j z) ∧ o.lt z (o.ln (o.sg x)) ∧ ∀ i, o.lt i (o.ln (o.sg x)) → i = z) (by tp) fun x => by
    have e : ln (sgl x) = 1 := by unfold ln; rw [L_sg]; rfl
    refine ⟨0, Nat.not_lt_zero, ?_, fun i hi => ?_⟩
    · show 0 < ln (sgl x); omega
    · change i < ln (sgl x) at hi; omega
theorem mem_pl : ∀ x c : Num M, (Ops.mem x c → ∃ i, below i (Ops.ln c) ∧ Ops.gt c i = x) ∧ ((∃ i, below i (Ops.ln c) ∧ Ops.gt c i = x) → Ops.mem x c) :=
  trG (fun α o => ∀ x c : α, (o.mem x c → ∃ i, o.lt i (o.ln c) ∧ o.gt c i = x) ∧ ((∃ i, o.lt i (o.ln c) ∧ o.gt c i = x) → o.mem x c)) (by tp)
    fun x c => ⟨me_iff.1, me_iff.2⟩

/-! ### 2. The order of lists -/

section order
variable {r r' : Num M → Num M → Prop} {a b c : Num M}

theorem LL_irr (h : ∀ x, ¬ r x x) (c : Num M) : ¬ LL r c c := by
  rintro ⟨i, -, h1, h2 | ⟨-, h2⟩⟩
  · exact num_irr _ (h2 ▸ h1)
  · exact h _ h2
theorem LL_tr (h : ∀ x y z, r x y → r y z → r x z) (g : LL r a b) (g' : LL r b c) : LL r a c := by
  obtain ⟨i, h1, h2, h3⟩ := g
  obtain ⟨k, k1, k2, k3⟩ := g'
  rcases num_tri i k with e | rfl | e
  · exact ⟨i, fun j hj => (h1 j hj).trans (k1 j (lt_tr _ _ _ hj e)), lt_tr _ _ _ e k2, h3.imp_right fun h3 => ⟨h3.1, k1 i e ▸ h3.2⟩⟩
  · refine ⟨i, fun j hj => (h1 j hj).trans (k1 j hj), k2, h3.imp_right fun h3 => ⟨h3.1, ?_⟩⟩
    rcases k3 with k3 | k3
    · exact absurd (k3 ▸ h2) (num_irr _)
    · exact h _ _ _ h3.2 k3.2
  · refine ⟨k, fun j hj => (h1 j (lt_tr _ _ _ hj e)).trans (k1 j hj), k2, .inr ?_⟩
    have l : below k (Ops.ln a) := h3.elim (fun h3 => h3 ▸ e) fun h3 => lt_tr _ _ _ e h3.1
    rcases k3 with k3 | k3
    · exact absurd (k3 ▸ lt_tr _ _ _ e h2) (num_irr _)
    · exact ⟨l, (h1 k e).symm ▸ k3.2⟩
theorem LE_tr (h : ∀ x y z, r x y → r y z → r x z) (g : LE r a b) (g' : LE r b c) : LE r a c := by
  rcases g with rfl | g
  · exact g'
  rcases g' with rfl | g'
  · exact .inr g
  · exact .inr (LL_tr h g g')
theorem LL_LE (h : ∀ x y z, r x y → r y z → r x z) (g : LL r a b) (g' : LE r b c) : LL r a c := g'.elim (fun e => e ▸ g) fun g' => LL_tr h g g'
theorem LE_LL (h : ∀ x y z, r x y → r y z → r x z) (g : LE r a b) (g' : LL r b c) : LL r a c := g.elim (fun e => e ▸ g') fun g => LL_tr h g g'

/-- Totality, for an order that is total on the entries. -/
theorem LL_tot (h : ∀ i, below i (Ops.ln a) → below i (Ops.ln b) → Ops.gt a i = Ops.gt b i ∨ r (Ops.gt a i) (Ops.gt b i) ∨ r (Ops.gt b i) (Ops.gt a i)) :
    a = b ∨ LL r a b ∨ LL r b a := by
  refine (l_diff a b).imp_right ?_
  rintro ⟨i, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3, h4⟩⟩
  · exact .inl ⟨i, h1, h3, .inl h2⟩
  · exact .inr ⟨i, fun j hj => (h1 j hj).symm, h3, .inl h2⟩
  · rcases (h i h2 h3).resolve_left h4 with g | g
    · exact .inl ⟨i, h1, h3, .inr ⟨h2, g⟩⟩
    · exact .inr ⟨i, fun j hj => (h1 j hj).symm, h2, .inr ⟨h3, g⟩⟩

theorem LL_sg {x y : Num M} : LL r (Ops.sg x) (Ops.sg y) ↔ r x y := by
  obtain ⟨z, h1, h2, h3⟩ := sg_pl x
  obtain ⟨z', h1', h2', h3'⟩ := sg_pl y
  have e : z = z' := by
    rcases num_tri z z' with h | h | h
    · exact absurd h (h1' _)
    · exact h
    · exact absurd h (h1 _)
  subst e
  constructor
  · rintro ⟨i, -, g2, g3⟩
    obtain rfl := h3' i g2
    rcases g3 with g3 | ⟨g3, g4⟩
    · exact absurd (g3 ▸ h2) (num_irr _)
    · rwa [gt_sg _ _ g3, gt_sg _ _ g2] at g4
  · exact fun h => ⟨z, fun j hj => absurd hj (h1 j), h2', .inr ⟨h2, by rw [gt_sg _ _ h2, gt_sg _ _ h2']; exact h⟩⟩

/-- A list [y] is at most l if y is at most the first entry of l. -/
theorem sg_LE (y l : Num M) (g : LE r (Ops.sg y) l) : ∃ z, (∀ j, ¬ below j z) ∧ below z (Ops.ln l) ∧ (Ops.gt l z = y ∨ r y (Ops.gt l z)) := by
  obtain ⟨z, h1, h2, h3⟩ := sg_pl y
  refine ⟨z, h1, ?_⟩
  rcases g with rfl | ⟨i, g1, g2, g3⟩
  · exact ⟨h2, .inl (gt_sg _ _ h2)⟩
  rcases num_tri i z with e | rfl | e
  · exact absurd e (h1 _)
  · refine ⟨g2, g3.elim (fun e => absurd (e ▸ h2) (num_irr _)) fun g3 => .inr ?_⟩
    have := g3.2; rwa [gt_sg _ _ h2] at this
  · exact ⟨lt_tr _ _ _ e g2, .inl ((g1 z e).symm.trans (gt_sg _ _ h2))⟩
theorem fst_eq {z z' : Num M} (h : ∀ j, ¬ below j z) (h' : ∀ j, ¬ below j z') : z = z' := by
  rcases num_tri z z' with k | k | k
  · exact absurd k (h' _)
  · exact k
  · exact absurd k (h _)
/-- The converse of `sg_LE`. -/
theorem LE_sg {y l z : Num M} (h1 : ∀ j, ¬ below j z) (h2 : below z (Ops.ln l)) (h : Ops.gt l z = y ∨ r y (Ops.gt l z)) : LE r (Ops.sg y) l := by
  obtain ⟨z', g1, g2, g3⟩ := sg_pl y
  obtain rfl := fst_eq h1 g1
  rcases h with h | h
  · -- [y] is the beginning of l
    rcases l_diff (Ops.sg y) l with e | ⟨i, k1, k⟩
    · exact .inl e
    have ne : ¬ i = z := fun e => by
      subst e
      rcases k with ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, -, k⟩
      · exact num_irr _ (k ▸ g2)
      · exact num_irr _ (k ▸ h2)
      · exact k ((gt_sg _ _ g2).trans h.symm)
    rcases k with ⟨k, k'⟩ | ⟨-, k⟩ | ⟨k, -⟩
    · exact .inr ⟨i, k1, k', .inl k⟩
    · exact absurd (g3 _ k) ne
    · exact absurd (g3 _ k) ne
  · exact .inr ⟨z, fun j hj => absurd hj (h1 j), h2, .inr ⟨g2, by rw [gt_sg _ _ g2]; exact h⟩⟩
end order

/-! ### 3. Images of lists -/

section image
variable [Th0 M] {f g : Num M → Num M}

open Classical in
/-- The list of the values of f. -/
noncomputable def mp (f : Num M → Num M) (l : Num M) : Num M := if h : ∃ c, Ops.ln c = Ops.ln l ∧ ∀ i, below i (Ops.ln l) → Ops.gt c i = f (Ops.gt l i) then h.choose else l

theorem mp_ex (h : Dt₁ f) (l : Num M) : ∃ c, Ops.ln c = Ops.ln l ∧ ∀ i, below i (Ops.ln l) → Ops.gt c i = f (Ops.gt l i) := by
  have a := dt_gt (M := M)
  exact seq_ex (F := fun i => f (Ops.gt l i)) (by dn) _
theorem mp_ln (h : Dt₁ f) (l : Num M) : Ops.ln (mp f l) = Ops.ln l := by unfold mp; rw [dif_pos (mp_ex h l)]; exact (mp_ex h l).choose_spec.1
theorem mp_gt (h : Dt₁ f) (l : Num M) {i} (hi : below i (Ops.ln l)) : Ops.gt (mp f l) i = f (Ops.gt l i) := by
  unfold mp; rw [dif_pos (mp_ex h l)]; exact (mp_ex h l).choose_spec.2 i hi
theorem mp_eq (h : Dt₁ f) (l c : Num M) (h1 : Ops.ln c = Ops.ln l) (h2 : ∀ i, below i (Ops.ln l) → Ops.gt c i = f (Ops.gt l i)) : mp f l = c :=
  l_ext _ _ ((mp_ln h l).trans h1.symm) fun i hi => by
    have hi : below i (Ops.ln l) := mp_ln h l ▸ hi
    rw [mp_gt h l hi, h2 i hi]
theorem mp_id (h : Dt₁ f) {l : Num M} (g : ∀ i, below i (Ops.ln l) → f (Ops.gt l i) = Ops.gt l i) : mp f l = l := mp_eq h _ _ rfl fun i hi => (g i hi).symm
theorem mp_congr (h : Dt₁ f) (h' : Dt₁ g) {l : Num M} (e : ∀ i, below i (Ops.ln l) → f (Ops.gt l i) = g (Ops.gt l i)) : mp f l = mp g l :=
  mp_eq h _ _ (mp_ln h' l) fun i hi => (mp_gt h' l hi).trans (e i hi).symm
theorem ln_sg_eq : ∀ x y : Num M, Ops.ln (Ops.sg x) = Ops.ln (Ops.sg y) := trG (fun α o => ∀ x y : α, o.ln (o.sg x) = o.ln (o.sg y)) (by tp) fun x y => by
  show ln (sgl x) = ln (sgl y); unfold ln; rw [L_sg, L_sg]; rfl
theorem mp_sg (h : Dt₁ f) (x : Num M) : mp f (Ops.sg x) = Ops.sg (f x) := mp_eq h _ _ (ln_sg_eq _ _) fun i hi => by rw [gt_sg _ _ hi, gt_sg _ _ (ln_sg_eq x (f x) ▸ hi)]
theorem mp_mp (h : Dt₁ f) (h' : Dt₁ g) (k : Dt₁ fun x => f (g x)) (l : Num M) : mp f (mp g l) = mp (fun x => f (g x)) l :=
  (mp_eq k _ _ ((mp_ln h _).trans (mp_ln h' _)) fun i hi => by rw [mp_gt h _ (by rwa [mp_ln h']), mp_gt h' _ hi]).symm

variable {r r' : Num M → Num M → Prop}
/-- An increasing map is increasing on lists. -/
theorem mp_LL (h : Dt₁ f) {c c' : Num M} (e : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → r (Ops.gt c i) (Ops.gt c' i) → r' (f (Ops.gt c i)) (f (Ops.gt c' i)))
    (g : LL r c c') : LL r' (mp f c) (mp f c') := by
  obtain ⟨i, h1, h2, h3⟩ := g
  have l : ∀ j, below j i → below j (Ops.ln c) := fun j hj => h3.elim (fun h3 => h3 ▸ hj) fun h3 => lt_tr _ _ _ hj h3.1
  refine ⟨i, fun j hj => ?_, by rwa [mp_ln h], ?_⟩
  · rw [mp_gt h _ (l j hj), mp_gt h _ (lt_tr _ _ _ hj h2), h1 j hj]
  · rw [mp_ln h]
    exact h3.imp_right fun h3 => ⟨h3.1, by rw [mp_gt h _ h3.1, mp_gt h _ h2]; exact e i h3.1 h2 h3.2⟩
theorem mp_LE (h : Dt₁ f) {c c' : Num M} (e : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → r (Ops.gt c i) (Ops.gt c' i) → r' (f (Ops.gt c i)) (f (Ops.gt c' i)))
    (g : LE r c c') : LE r' (mp f c) (mp f c') := g.elim (fun e => .inl (e ▸ rfl)) fun g => .inr (mp_LL h e g)
/-- An injective map that reflects the order does so on lists. -/
theorem LL_mp (h : Dt₁ f) {c c' : Num M} (e : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → r' (f (Ops.gt c i)) (f (Ops.gt c' i)) → r (Ops.gt c i) (Ops.gt c' i))
    (inj : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → f (Ops.gt c i) = f (Ops.gt c' i) → Ops.gt c i = Ops.gt c' i) (g : LL r' (mp f c) (mp f c')) : LL r c c' := by
  obtain ⟨i, h1, h2, h3⟩ := g
  rw [mp_ln h] at h2 h3
  have l : ∀ j, below j i → below j (Ops.ln c) := fun j hj => h3.elim (fun h3 => h3 ▸ hj) fun h3 => lt_tr _ _ _ hj h3.1
  refine ⟨i, fun j hj => inj j (l j hj) (lt_tr _ _ _ hj h2) ?_, h2, h3.imp_right fun h3 => ⟨h3.1, e i h3.1 h2 ?_⟩⟩
  · rw [← mp_gt h _ (l j hj), ← mp_gt h _ (lt_tr _ _ _ hj h2)]; exact h1 j hj
  · rw [← mp_gt h _ h3.1, ← mp_gt h _ h2]; exact h3.2
theorem LE_mp (h : Dt₁ f) {c c' : Num M} (e : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → r' (f (Ops.gt c i)) (f (Ops.gt c' i)) → r (Ops.gt c i) (Ops.gt c' i))
    (inj : ∀ i, below i (Ops.ln c) → below i (Ops.ln c') → f (Ops.gt c i) = f (Ops.gt c' i) → Ops.gt c i = Ops.gt c' i) (g : LE r' (mp f c) (mp f c')) : LE r c c' := by
  refine g.imp (fun g => ?_) (LL_mp h e inj)
  have k : Ops.ln c = Ops.ln c' := by have := congrArg Ops.ln g; rwa [mp_ln h, mp_ln h] at this
  refine l_ext _ _ k fun i hi => inj i hi (k ▸ hi) ?_
  rw [← mp_gt h _ hi, ← mp_gt h _ (k ▸ hi), g]
end image

/-! ### 4. Coverings -/

section cover
variable [Th0 M] {K S : Sr (Num M)} {V : Num M} {f : Num M → Num M}

/-- f keeps order and relations. -/
structure CovM (K S : Sr (Num M)) (f : Num M → Num M) : Prop where
  lt : ∀ x y, K.lt x y → S.lt (f x) (f y)
  E : ∀ x, K.E x → S.E (f x)
  r1 : ∀ x l, K.R1 x l → S.R1 (f x) (mp f l)
  r2 : ∀ x y, K.R2 x y → S.R2 (f x) (f y)

/-- The values of f at the new points are a copy of the template of V, below f d and above the old points below d. -/
structure CopM (K S : Sr (Num M)) (V : Num M) (f : Num M → Num M) : Prop where
  E : ∀ x, nw V x → S.E (f x)
  lt : ∀ x y, ql V x y → S.lt (f x) (f y)
  r1 : ∀ x t, p1 V x t → S.R1 (f x) (mp f t)
  r2 : ∀ x y, p2 V x y → S.R2 (f x) (f y)
  rx : ∀ x y, px V x y → S.R2 (f x) (f y)
  up : ∀ x, nw V x → S.lt (f x) (f (Ops.cp 0 V))
  lo : ∀ x y, nw V x → K.lt y (Ops.cp 0 V) → S.lt (f y) (f x)
  mu : ∀ x, mu V x → S.R1 (f x) (Ops.sg (f (Ops.cp 0 V)))

/-- **A covering extends over an insertion if a copy of the template is given.** -/
theorem ins_cov_M (hS : Lw S) (hL : LinS S) (hf : Dt₁ f) (h : CovM K S f) (g : CopM K S V f) : CovM (Ins K V) S f := by
  have E : ∀ x, InsE K V x → S.E (f x) := fun x hx => hx.elim (h.E x) (g.E x)
  have L : ∀ x y, InsL K V x y → S.lt (f x) (f y) := by
    rintro x y (a | ⟨a, a'⟩ | ⟨a, a'⟩ | a)
    · exact h.lt _ _ a
    · exact g.lo _ _ a a'
    · exact a'.elim (fun e => e ▸ g.up _ a) fun a' => hL.tr _ _ _ (g.up _ a) (h.lt _ _ a')
    · exact g.lt _ _ a
  refine ⟨L, E, ?_, ?_⟩
  · rintro x l ⟨h1, h2, h3⟩
    have p : PT S (mp f l) := by
      refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
      · rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]; exact E _ (h1.1 i hi)
      · rw [mp_ln hf] at hj; rw [mp_gt hf _ hj, mp_gt hf _ (lt_tr _ _ _ hij hj)]
        exact (h1.2 i j hj hij).imp (congrArg f) (L _ _)
    have q : LL S.lt (Ops.sg (f x)) (mp f l) := mp_sg hf x ▸ mp_LL hf (fun _ _ _ => L _ _) h2
    have le : ∀ {t}, LE (InsL K V) l t → LE S.lt (mp f l) (mp f t) := mp_LE hf fun _ _ _ => L _ _
    rcases h3 with ⟨-, t, h3, h4⟩ | ⟨-, ⟨t, h3, h4⟩ | ⟨h3, h4 | ⟨t, h4, h5⟩⟩⟩
    · exact hS.btw _ _ _ (h.r1 _ _ h3) p q (le h4)
    · exact hS.btw _ _ _ (g.r1 _ _ h3) p q (le h4)
    · exact hS.btw _ _ _ (g.mu _ h3) p q (mp_sg hf _ ▸ le h4)
    · exact hS.btw _ _ _ (hS.tr1 _ _ _ (g.mu _ h3) (h.r1 _ _ h4)) p q (le h5)
  · rintro x y (a | ⟨-, z, rfl | a, b⟩ | a)
    · exact h.r2 _ _ a
    · exact g.rx _ _ b
    · exact hS.tr2 _ _ _ (h.r2 _ _ a) (g.rx _ _ b)
    · exact g.r2 _ _ a

/-- **The new points are a copy of the template in the structure after the insertion.** -/
theorem ins_rea_M (hO : Ok K V) (x : Num M) :
    (∀ t, p1 V x t → (Ins K V).R1 x t) ∧ (∀ y, p2 V x y → (Ins K V).R2 x y) ∧ (∀ y, px V x y → (Ins K V).R2 x y) ∧
      (mu V x → (Ins K V).R1 x (Ops.sg (Ops.cp 0 V))) := by
  refine ⟨fun t h => ?_, fun y h => .inr (.inr h), fun y h => .inr (.inl ⟨(hO.sx _ _ h).1, x, .inl rfl, h⟩), fun h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hO.s1 _ _ h
    exact ⟨h2, h3, .inr ⟨h1, .inl ⟨t, h, .inl rfl⟩⟩⟩
  · have n := hO.sm _ h
    refine ⟨⟨fun i hi => ?_, fun i j hj hij => .inl ?_⟩, LL_sg.2 (.inr (.inr (.inl ⟨n, .inl rfl⟩))), .inr ⟨n, .inr ⟨h, .inl (.inl rfl)⟩⟩⟩
    · rw [gt_sg _ _ hi]; exact .inl hO.hd
    · rw [gt_sg _ _ hj, gt_sg _ _ (lt_tr _ _ _ hij hj)]
end cover

#print axioms ins_cov_M
#print axioms ins_rea_M
end QiOutside
