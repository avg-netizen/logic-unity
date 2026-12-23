import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartClub
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartCompare
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartGap

/-!
# A structure whose measure is not a total measure in the hypotheses

θ is a regular uncountable cardinal. `Near k A s s'`: the tuples s, s' together with the parameters A have
the same differences up to ω^k. `orderRel n`: the relations that respect `Near k A` for some k and some finite A.
The relation < and the constants are among them, and the family is closed under Boolean operations and
projections; so all relations definable in (θ, <) with parameters are among them.

`orderDecided`: the club filter decides these relations, and the family is closed as `Decided` asks.
`order`: the structure. It has definable choice and all constants, and its iterates are well-ordered.
`order_compare`: the comparison theorem applies to it at every large enough regular cardinal.
Only the regularity and uncountability of θ are used.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u

variable {θ : Cardinal.{u}}

/-- The parameters followed by the tuple. -/
def tup (A : Finset (Pt θ)) {n : ℕ} (s : Fin n → Pt θ) : A ⊕ Fin n → Ordinal.{u} :=
  Sum.elim (fun a => (a.1 : Ordinal.{u})) fun i => (s i : Ordinal.{u})

/-- The same differences up to ω^k, with parameters. -/
def Near (k : ℕ) (A : Finset (Pt θ)) {n : ℕ} (s s' : Fin n → Pt θ) : Prop := Sim k (tup A s) (tup A s')

theorem Near.mono {k l : ℕ} {A B : Finset (Pt θ)} (hk : k ≤ l) (hA : A ⊆ B) {n : ℕ} {s s' : Fin n → Pt θ}
    (h : Near l B s s') : Near k A s s' := by
  intro i j
  have := h (i.map (fun a => ⟨a.1, hA a.2⟩) id) (j.map (fun a => ⟨a.1, hA a.2⟩) id)
  rcases i with i | i <;> rcases j with j | j <;> exact this.mono hk

theorem Near.vars {k : ℕ} {A : Finset (Pt θ)} {n m : ℕ} {s s' : Fin n → Pt θ} (h : Near k A s s')
    (σ : Fin m → Fin n) : Near k A (s ∘ σ) (s' ∘ σ) := by
  intro i j
  have := h (i.map id σ) (j.map id σ)
  rcases i with i | i <;> rcases j with j | j <;> exact this

theorem Near.snoc {k : ℕ} {A : Finset (Pt θ)} {n : ℕ} {s s' : Fin n → Pt θ} (h : Near k A s s') {x x' : Pt θ}
    (e : ∀ i, E k ((x : Ordinal) - tup A s i) (x' - tup A s' i) ∧
      E k (tup A s i - (x : Ordinal)) (tup A s' i - x')) : Near k A (sn s x) (sn s' x') := by
  have old (i : Fin n) (s : Fin n → Pt θ) (x) : tup A (sn s x) (.inr i.castSucc) = tup A s (.inr i) := by
    simp [tup, sn]
  have new (s : Fin n → Pt θ) (x) : tup A (sn s x) (.inr (Fin.last n)) = x := by simp [tup, sn]
  have par (a : A) (s : Fin n → Pt θ) (x) : tup A (sn s x) (.inl a) = tup A s (.inl a) := rfl
  have cases (i : A ⊕ Fin (n+1)) : (∃ i' : A ⊕ Fin n, ∀ (s : Fin n → Pt θ) x, tup A (sn s x) i = tup A s i') ∨
      ∀ (s : Fin n → Pt θ) x, tup A (sn s x) i = x := by
    rcases i with a | i
    · exact .inl ⟨.inl a, par a⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact .inr new
      · exact .inl ⟨.inr i, old i⟩
  intro i j
  rcases cases i with ⟨i', hi⟩ | hi <;> rcases cases j with ⟨j', hj⟩ | hj <;> rw [hi, hi, hj, hj]
  · exact h i' j'
  · exact (e i').1
  · exact (e j').2
  · simp only [Ordinal.sub_self]; exact .refl _ _

/-- The relations that respect `Near k A` for some k and A. -/
def orderRel (θ : Cardinal.{u}) (n : ℕ) : Set (Set (Fin n → Pt θ)) :=
  {R | ∃ (k : ℕ) (A : Finset (Pt θ)), ∀ s s', Near k A s s' → s ∈ R → s' ∈ R}

/-! ### Multiples of ω^k -/

theorem W_lt (h : ℵ₀ < θ) (k : ℕ) : W k < θ.ord := by
  have o : (ω : Ordinal.{u}) < θ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  induction k with
  | zero => exact (natCast_lt_omega0 1 |>.trans_eq' (by simp [W])).trans o
  | succ k ih => rw [W_succ]; exact isPrincipal_mul_ord h.le ih o

theorem club_mult (h : ℵ₀ < θ) (k : ℕ) : IsClub {x : Pt θ | W k ∣ (x : Ordinal.{u})} := by
  constructor
  · intro d hd ne _ m lub
    by_contra no
    have nz : (m : Ordinal.{u}) % W k ≠ 0 := fun e => no (dvd_of_mod_eq_zero e)
    have lt : W k * ((m : Ordinal.{u}) / W k) < m := by
      conv_rhs => rw [← div_add_mod (m : Ordinal.{u}) (W k)]
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr nz)
    let y : Pt θ := ⟨_, lt.trans m.2⟩
    obtain ⟨z, hz, l⟩ : ∃ z ∈ d, y < z := by
      by_contra c
      push Not at c
      exact absurd (lub.2 c) (not_le.mpr lt)
    obtain ⟨c, hc⟩ := hd hz
    have zm : (z : Ordinal.{u}) ≤ m := lub.1 hz
    have l : W k * ((m : Ordinal.{u}) / W k) < z := l
    rw [hc] at zm l
    exact absurd ((mul_lt_mul_iff_right₀ (W_pos k)).mp l) (not_lt.mpr ((mul_le_iff_le_div (W_ne k)).mp zm))
  · intro b
    refine ⟨⟨W k * b, isPrincipal_mul_ord h.le (W_lt h k) b.2⟩, dvd_mul_right _ _, ?_⟩
    exact Ordinal.le_mul_right _ (W_pos k)

/-- Almost all x are multiples of ω^k beyond a given tuple. -/
theorem most (r : θ.IsRegular) (h : ℵ₀ < θ) (k : ℕ) (A : Finset (Pt θ)) {n : ℕ} (s : Fin n → Pt θ) :
    {x : Pt θ | W k ∣ (x : Ordinal.{u}) ∧ ∀ i, tup A s i < x} ∈ club r h := by
  refine Filter.inter_mem (mem_club.mpr ⟨_, club_mult h k, subset_rfl⟩) ?_
  refine Filter.eventually_all.mpr fun i => ?_
  have (a : Pt θ) : ∀ᶠ x : Pt θ in club r h, (a : Ordinal.{u}) < (x : Ordinal.{u}) :=
    mem_club.mpr ⟨_, SubtleOmega.isClub_tail h a, subset_rfl⟩
  rcases i with a | i
  · exact this a.1
  · exact this (s i)

theorem Near.symm {k : ℕ} {A : Finset (Pt θ)} {n : ℕ} {s s' : Fin n → Pt θ} (h : Near k A s s') :
    Near k A s' s := Sim.symm h

theorem Near.refl (k : ℕ) (A : Finset (Pt θ)) {n : ℕ} (s : Fin n → Pt θ) : Near k A s s := fun _ _ => .refl _ _

/-- **The club filter decides the relations of the order.** -/
def orderDecided (r : θ.IsRegular) (h : ℵ₀ < θ) : Decided r h where
  rel := orderRel θ
  lt i j := by
    refine ⟨0, ∅, fun s s' e (l : s i < s j) => ?_⟩
    have := (Sim.le e (.inr j) (.inr i)).not
    exact not_le.mp (this.mp (not_le.mpr l))
  compl := by
    rintro n R ⟨k, A, hR⟩
    exact ⟨k, A, fun s s' e m m' => m (hR s' s e.symm m')⟩
  inter := by
    classical
    rintro n R S ⟨k, A, hR⟩ ⟨l, B, hS⟩
    exact ⟨max k l, A ∪ B, fun s s' e m =>
      ⟨hR s s' (e.mono (le_max_left _ _) Finset.subset_union_left) m.1,
        hS s s' (e.mono (le_max_right _ _) Finset.subset_union_right) m.2⟩⟩
  vars := by
    rintro n m R σ ⟨k, A, hR⟩
    exact ⟨k, A, fun s s' e => hR _ _ (e.vars σ)⟩
  ex := by
    classical
    rintro n R ⟨k, A, hR⟩
    refine ⟨k+1, insert (pt_zero h) A, ?_⟩
    rintro s s' e ⟨x, hx⟩
    obtain ⟨x', lx, hx'⟩ := extend e (isPrincipal_add_ord h.le) x.2 (by
      rintro (a | i)
      exacts [a.1.2, (s' i).2]) (.inl ⟨pt_zero h, Finset.mem_insert_self _ _⟩) rfl
    refine ⟨⟨x', lx⟩, hR _ _ ?_ hx⟩
    exact ((e.mono (Nat.le_succ k) subset_rfl).snoc (x' := ⟨x', lx⟩) hx').mono le_rfl (Finset.subset_insert _ _)
  decide := by
    rintro n R ⟨k, A, hR⟩ s
    have := club_neBot r h
    have g := most r h k A s
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem g
    by_cases m : sn s x ∈ R
    · exact .inl (Filter.mem_of_superset g fun y hy => hR _ _ ((Near.refl k A s).snoc
        fun i => generic hx.1 hy.1 hx.2 hy.2 i) m)
    · exact .inr (Filter.mem_of_superset g fun y hy hm => m (hR _ _ ((Near.refl k A s).snoc
        fun i => generic hy.1 hx.1 hy.2 hx.2 i) hm))
  amen := by
    rintro n R ⟨k, A, hR⟩
    refine ⟨k, A, fun s s' e m => ?_⟩
    have := club_neBot r h
    obtain ⟨x, hx, hm⟩ := Filter.nonempty_of_mem (Filter.inter_mem (most r h k A s) m)
    exact Filter.mem_of_superset (most r h k A s') fun y hy =>
      hR _ _ (e.snoc fun i => generic hx.1 hy.1 hx.2 hy.2 i) hm

/-- **The ordinals below θ with the relations of the order and the club filter.** -/
def order (r : θ.IsRegular) (h : ℵ₀ < θ) : Measured (Pt θ) := (orderDecided r h).measured

variable (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem order_choice : (order r h).Choice := (orderDecided r h).measured_choice

theorem order_common : Common (order r h).D := (orderDecided r h).measured_common

/-- Every ordinal below θ is a constant of the structure. -/
theorem order_constants : (order r h).Constants := by
  intro c
  refine ⟨0, {c}, fun s s' e (m : s 0 = c) => ?_⟩
  let z : ({c} : Finset (Pt θ)) := ⟨c, Finset.mem_singleton_self c⟩
  have h1 := Sim.le e (.inr 0) (.inl z)
  have h2 := Sim.le e (.inl z) (.inr 0)
  have a1 : (s 0 : Ordinal.{u}) ≤ c := le_of_eq (congrArg _ m)
  have a2 : (c : Ordinal.{u}) ≤ s 0 := le_of_eq (congrArg _ m.symm)
  exact Subtype.ext (le_antisymm (h1.mp a1) (h2.mp a2))

/-- The iterates are well-ordered. -/
instance {I : Type u} [LinearOrder I] [WellFoundedLT I] : WellFoundedLT ((order r h).Iter I) :=
  (order r h).wellFounded (order_common r h)

instance {I : Type (u+1)} [LinearOrder I] [WellFoundedLT I] : WellFoundedLT ((order r h).Iter I) :=
  (order r h).wellFounded (order_common r h)

/-- The club filter does not decide all sets of ordinals below θ as soon as one set and its complement are
stationary; then the measure of the structure is not total. -/
theorem order_not_total {T : Set (Pt θ)} (s : RnKunenCoiterationFodor.IsStationary T)
    (s' : RnKunenCoiterationFodor.IsStationary Tᶜ) : T ∉ (order r h).D ∧ Tᶜ ∉ (order r h).D := by
  constructor <;> intro m <;> obtain ⟨C, hC, sub⟩ := (mem_club (r := r) (h := h)).mp m
  · obtain ⟨x, h1, h2⟩ := s' C hC
    exact h1 (sub h2)
  · obtain ⟨x, h1, h2⟩ := s C hC
    exact sub h2 h1

/-- **The comparison applies.** For regular uncountable θ and θ' the iterates of the two order structures
along a regular κ with more elements than the structures have functions have height κ, and their measures agree
on the common sets. Such κ exist: the successor of each infinite cardinal is regular. -/
theorem order_compare {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {κ : Cardinal.{u+1}}
    (rκ : κ.IsRegular) (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ) {n m : ℕ}
    {R : Set (Fin (n+1) → Pt θ)} {T : Set (Fin (m+1) → Pt θ')} (a : Fin n → MainCoit.Stage κ)
    (b : Fin m → MainCoit.Stage κ) (hR : R ∈ orderRel θ (n+1)) (hT : T ∈ orderRel θ' (m+1)) :
    (order r h).height (MainCoit.Stage κ) = κ.ord ∧ (order r' h').height (MainCoit.Stage κ) = κ.ord ∧
      ((order r h).shadow R a = (order r' h').shadow T b →
        ((order r h).Large R a ↔ (order r' h').Large T b)) :=
  (order r h).compare (order r' h') a b hR hT rκ hκ f g

/-- A cardinal κ as `order_compare` asks for. -/
theorem order_compare_stage {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') :
    ∃ κ : Cardinal.{u+1}, κ.IsRegular ∧ ℵ₀ < κ ∧ (order r h).size < κ ∧ (order r' h').size < κ := by
  let μ := max ℵ₀ (max (order r h).size (order r' h').size)
  have l : μ < Order.succ μ := Order.lt_succ μ
  exact ⟨_, isRegular_succ (le_max_left _ _), (le_max_left _ _).trans_lt l,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt l,
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt l⟩

end LogicUnity.CrossRepo.MainCoitPart
