import LogicUnity.CrossRepo.RoadWeakBaseModel

/-!
# WEAK BASE: Π⁰₁ induction, least numbers, bounding, coded functions

In every model of RCA₀: induction for Π⁰₁ formulas (`pi_induction`), Σ⁰₁ and Π⁰₁ least numbers (`sig_least`, `pi_least`), strong induction for Π⁰₁ (`pi_strong`), bounding for Σ⁰₁ relations (`bounding`);
compare Simpson, section II.3. Pairs are coded by (x + y)² + x (injective, `pair_inj`; not every number is a pair); a function of the model is a set of pairs
(`IsFun`), and the composition of two functions of the model is one (`comp`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n : ℕ} [RCA0 𝔐]
namespace RCA0

/-- **Induction for Π⁰₁ formulas**, from Σ⁰₁ induction on the distance to a counterexample. -/
theorem pi_induction {P : 𝔐.N → Prop} (h : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (z : P 0) (s : ∀ x, P x → P (x + 1)) (x : 𝔐.N) : P x := by
  obtain ⟨θ, b, k⟩ := h
  have e (a : 𝔐.N) : P a ↔ ∀ y, θ (Fin.cons y fun _ => a) := k fun _ => a
  by_contra hx
  have key : ∀ d, d ≤ x → ∃ b, b + d = x ∧ ¬ P b := by
    have : ∀ d, ∃ y, ∃ b, b < x + 1 ∧ (d ≤ x → b + d = x ∧ ¬ θ (Fin.cons y fun _ => b)) := by
      refine induction _ (Sig1.mk (R := fun v y => ∃ b, b < x + 1 ∧ (v 0 ≤ x → b + v 0 = x ∧ ¬ θ (Fin.cons y fun _ => b))) ?_) ?_ ?_
      · refine .ex (by bounded) (.imp (.le (.var _) (.const _)) (.and (by bounded) (.not ?_)))
        refine (b.subst (σ := fun i w => (Fin.cons (w 1) (fun _ => w 0) : Fin 2 → 𝔐.N) i) ?_).of_iff fun _ => Iff.rfl
        intro i; refine Fin.cases (.var 1) (fun _ => .var 0) i
      · obtain ⟨y, hy⟩ := not_forall.mp fun h => hx ((e x).mpr h)
        exact ⟨y, x, (lt_succ_le _ _).mpr le_rfl, fun _ => ⟨add_zero _, hy⟩⟩
      · rintro d ⟨y, b, -, hb⟩
        by_cases l : d + 1 ≤ x
        · obtain ⟨hb, nb⟩ := hb (le_trans (le_self_add) l)
          have nb : ¬ P b := fun h => nb ((e b).mp h y)
          rcases zero_or_succ b with rfl | ⟨c, rfl⟩
          · exact absurd z nb
          · obtain ⟨y', hy'⟩ := not_forall.mp fun h => nb (s c ((e c).mpr h))
            have hc : c + (d + 1) = x := by rw [← hb]; ring
            exact ⟨y', c, (lt_succ_le _ _).mpr (by rw [← hc]; exact le_self_add), fun _ => ⟨hc, hy'⟩⟩
        · exact ⟨0, 0, (lt_succ_le _ _).mpr zero_le, fun h => absurd h l⟩
    intro d hd
    obtain ⟨y, b, -, hb⟩ := this d
    exact ⟨b, (hb hd).1, fun h => (hb hd).2 ((e b).mp h y)⟩
  obtain ⟨b, hb, nb⟩ := key x le_rfl
  have : b = 0 := cancel x _ _ (by rw [add_comm x b, hb, add_zero])
  exact nb (this ▸ z)

/-- Strong induction for Π⁰₁ formulas. -/
theorem pi_strong {P : 𝔐.N → Prop} (h : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (s : ∀ x, (∀ y, y < x → P y) → P x) (x : 𝔐.N) : P x := by
  obtain ⟨θ, b, k⟩ := h
  have e (a : 𝔐.N) : P a ↔ ∀ y, θ (Fin.cons y fun _ => a) := k fun _ => a
  have key : ∀ x, ∀ y, y < x → P y := by
    refine pi_induction ((Pi1.mk (R := fun v z => ∀ y, y < v 0 → θ (Fin.cons z fun _ => y)) ?_).of_iff fun v => ?_) (fun y h => absurd h (not_lt_zero y)) fun x ih y hy => ?_
    · refine .all (by bounded) ((b.subst (σ := fun i w => (Fin.cons (w 1) (fun _ => w 0) : Fin 2 → 𝔐.N) i) ?_).of_iff fun _ => Iff.rfl)
      intro i; refine Fin.cases (.var 1) (fun _ => .var 0) i
    · exact ⟨fun h z y hy => (e y).mp (h y hy) z, fun h y hy => (e y).mpr fun z => h z y hy⟩
    · rcases (lt_succ _ _).mp hy with h | rfl
      exacts [ih y h, s y ih]
  exact s x (key x)

/-- **The Σ⁰₁ least number principle.** -/
theorem sig_least {P : 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : 𝔐.N} (ha : P a) : ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  by_contra c
  obtain ⟨θ, b, k⟩ := h
  refine pi_strong (P := fun x => ¬ P x) ⟨fun w => ¬ θ w, b.not, fun v => (not_congr (k v)).trans not_exists⟩ (fun x l p => c ⟨x, p, l⟩) a ha

/-- **Bounding for Σ⁰₁ relations**: if each x < a has a y with R x y, then one bound serves for all these y. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 2 → 𝔐.N => R (v 1) (v 0)) (a : 𝔐.N) (t : ∀ x, x < a → ∃ y, R x y) : ∃ b, ∀ x, x < a → ∃ y, y < b ∧ R x y := by
  obtain ⟨θ, h, k⟩ := h
  have e (x y : 𝔐.N) : R x y ↔ ∃ z, θ (Fin.cons z (Fin.cons y fun _ => x)) := k (Fin.cons y fun _ => x)
  have key : ∀ c, ∃ b, c ≤ a → ∀ x, x < c → ∃ y, y < b ∧ ∃ z, z < b ∧ θ (Fin.cons z (Fin.cons y fun _ => x)) := by
    refine induction _ (Sig1.mk (R := fun v b => v 0 ≤ a → ∀ x, x < v 0 → ∃ y, y < b ∧ ∃ z, z < b ∧ θ (Fin.cons z (Fin.cons y fun _ => x))) ?_) ⟨0, fun _ x h => absurd h (not_lt_zero x)⟩ ?_
    · refine .imp (.le (.var _) (.const _)) (.all (by bounded) (.ex (by bounded) (.ex (by bounded) ?_)))
      refine (h.subst (σ := fun i w => (Fin.cons (w 0) (Fin.cons (w 1) fun _ => w 2) : Fin 3 → 𝔐.N) i) ?_).of_iff fun _ => Iff.rfl
      intro i; refine Fin.cases (.var 0) (fun i => Fin.cases (.var 1) (fun _ => .var 2) i) i
    · rintro c ⟨b, hb⟩
      by_cases l : c + 1 ≤ a
      · obtain ⟨y, hy⟩ := t c ((succ_le _ _).mp l)
        obtain ⟨z, hz⟩ := (e _ _).mp hy
        have up {u v w : 𝔐.N} (h : u ≤ v) : u < w + (v + 1) := lt_of_lt_of_le ((lt_succ_le _ _).mpr h) le_add_self
        refine ⟨b + (y + z + 1), fun _ x hx => ?_⟩
        rcases (lt_succ _ _).mp hx with hx | rfl
        · obtain ⟨y', h1, z', h2, h3⟩ := hb (le_trans le_self_add l) x hx
          exact ⟨y', lt_of_lt_of_le h1 le_self_add, z', lt_of_lt_of_le h2 le_self_add, h3⟩
        · exact ⟨y, up le_self_add, z, up le_add_self, hz⟩
      · exact ⟨0, fun h => absurd h l⟩
  obtain ⟨b, hb⟩ := key a
  exact ⟨b, fun x hx => by obtain ⟨y, h1, z, -, h3⟩ := hb le_rfl x hx; exact ⟨y, h1, (e x y).mpr ⟨z, h3⟩⟩⟩

/-- **The Π⁰₁ least number principle**, by Σ⁰₁ induction on bounded sets of counterexamples. -/
theorem pi_least {P : 𝔐.N → Prop} (h : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : 𝔐.N} (ha : P a) : ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  by_contra c
  obtain ⟨θ, b, k⟩ := h
  have e (a : 𝔐.N) : P a ↔ ∀ y, θ (Fin.cons y fun _ => a) := k fun _ => a
  have key : ∀ x, ∃ b, ∀ y, y < x → ∃ z, z < b ∧ ¬ θ (Fin.cons z fun _ => y) := by
    refine induction _ (Sig1.mk (R := fun v b => ∀ y, y < v 0 → ∃ z, z < b ∧ ¬ θ (Fin.cons z fun _ => y)) ?_) ⟨0, fun x h => absurd h (not_lt_zero x)⟩ ?_
    · refine .all (by bounded) (.ex (by bounded) (.not ((b.subst (σ := fun i w => (Fin.cons (w 0) (fun _ => w 1) : Fin 2 → 𝔐.N) i) ?_).of_iff fun _ => Iff.rfl)))
      intro i; refine Fin.cases (.var 0) (fun _ => .var 1) i
    · rintro x ⟨b, hb⟩
      have nx : ¬ P x := fun p => c ⟨x, p, fun y hy q => by obtain ⟨z, -, hz⟩ := hb y hy; exact hz ((e y).mp q z)⟩
      obtain ⟨z, hz⟩ := not_forall.mp fun h => nx ((e x).mpr h)
      refine ⟨b + (z + 1), fun y hy => ?_⟩
      rcases (lt_succ _ _).mp hy with hy | rfl
      · obtain ⟨z', h1, h2⟩ := hb y hy
        exact ⟨z', lt_of_lt_of_le h1 le_self_add, h2⟩
      · exact ⟨z, lt_of_lt_of_le ((lt_succ_le _ _).mpr le_rfl) le_add_self, hz⟩
  obtain ⟨b, hb⟩ := key (a + 1)
  obtain ⟨z, -, hz⟩ := hb a ((lt_succ_le _ _).mpr le_rfl)
  exact hz ((e a).mp ha z)

/-! ### Pairs and functions -/

/-- The code (x + y)² + x of a pair. -/
def pair (x y : 𝔐.N) : 𝔐.N := (x + y) * (x + y) + x

theorem fst_le_pair (x y : 𝔐.N) : x ≤ pair x y := le_add_self
theorem snd_le_pair (x y : 𝔐.N) : y ≤ pair x y := by
  rcases zero_or_succ (x + y) with h | ⟨z, h⟩
  · have : y ≤ x + y := le_add_self
    rw [h] at this; exact le_trans this zero_le
  · calc y ≤ x + y := le_add_self
      _ ≤ (x + y) * (x + y) := by rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1), by ring⟩
      _ ≤ pair x y := le_self_add

theorem pair_lt {x y x' y' : 𝔐.N} (h : x + y < x' + y') : pair x y < pair x' y' := by
  have k : (x + y) + 1 ≤ x' + y' := (succ_le _ _).mpr h
  calc pair x y ≤ (x + y) * (x + y) + (x + y) := add_le_add_right le_self_add _
    _ < (x + y + 1) * (x + y + 1) := (lt_iff _ _).mpr ⟨x + y, by ring⟩
    _ ≤ (x' + y') * (x' + y') := mul_le _ _ _ _ k k
    _ ≤ pair x' y' := le_self_add

theorem pair_inj {x y x' y' : 𝔐.N} (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  have s : x + y = x' + y' := by
    rcases lt_trichotomy (x + y) (x' + y') with k | k | k
    exacts [absurd h (pair_lt k).ne, k, absurd h (pair_lt k).ne']
  have e : x = x' := cancel ((x' + y') * (x' + y')) _ _ (by have := h; unfold pair at this; rwa [s] at this)
  exact ⟨e, cancel x' _ _ (e ▸ s)⟩

end RCA0

open RCA0

omit [RCA0 𝔐] in
theorem TermFn.pair {s t : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 s) (k : TermFn 𝔐 t) : TermFn 𝔐 fun v => RCA0.pair (s v) (t v) := ((h.add k).mul (h.add k)).add h

/-- `F` is a function ℕ → ℕ of the model: a set of the model with exactly one value for each number. Elements of `F` that are not pairs do no harm. -/
structure IsFun (F : Set 𝔐.N) : Prop where
  mem : F ∈ 𝔐.sets
  total : ∀ x, ∃ y, pair x y ∈ F
  unique : ∀ x y z, pair x y ∈ F → pair x z ∈ F → y = z

namespace IsFun
/-- The value of a function of the model. -/
noncomputable def val {F : Set 𝔐.N} (h : IsFun F) (x : 𝔐.N) : 𝔐.N := (h.total x).choose
omit [RCA0 𝔐] in
theorem pair_val {F : Set 𝔐.N} (h : IsFun F) (x : 𝔐.N) : pair x (h.val x) ∈ F := (h.total x).choose_spec
omit [RCA0 𝔐] in
theorem val_eq {F : Set 𝔐.N} (h : IsFun F) {x y : 𝔐.N} : h.val x = y ↔ pair x y ∈ F := ⟨fun e => e ▸ h.pair_val x, h.unique _ _ _ (h.pair_val x)⟩
end IsFun

/-- The composition of two sets of pairs: first `F`, then `H`. -/
def compose (H F : Set 𝔐.N) : Set 𝔐.N := {p | ∃ x z, p = pair x z ∧ ∃ y, pair x y ∈ F ∧ pair y z ∈ H}

/-- **Composition of functions of the model**, by one instance of Δ⁰₁ comprehension. -/
theorem IsFun.comp {F H : Set 𝔐.N} (f : IsFun F) (h : IsFun H) : ∃ g : IsFun (compose H F), ∀ x, g.val x = h.val (f.val x) := by
  have mem (x z : 𝔐.N) : pair x z ∈ compose H F ↔ h.val (f.val x) = z := by
    constructor
    · rintro ⟨x', z', e, y, p, q⟩
      obtain ⟨rfl, rfl⟩ := pair_inj e
      rw [f.val_eq.mpr p, h.val_eq.mpr q]
    · rintro rfl
      exact ⟨x, _, rfl, _, f.pair_val x, h.pair_val _⟩
  have := f.mem
  have := h.mem
  have set : compose H F ∈ 𝔐.sets := by
    refine comprehension (fun p => p ∈ compose H F)
      ((Sig1.mk (R := fun v y => ∃ x, x < v 0 + 1 ∧ ∃ z, z < v 0 + 1 ∧ (v 0 = pair x z ∧ pair x y ∈ F ∧ pair y z ∈ H)) ?_).of_iff fun v => ?_)
      ((Pi1.mk (R := fun v y => ∃ x, x < v 0 + 1 ∧ ∃ z, z < v 0 + 1 ∧ (v 0 = pair x z ∧ (pair x y ∈ F → pair y z ∈ H))) ?_).of_iff fun v => ?_)
    · refine .ex (by bounded) (.ex (by bounded) (.and (.eq (.var _) (.pair (.var _) (.var _))) (.and (.mem ‹_› (.pair (.var _) (.var _))) (.mem ‹_› (.pair (.var _) (.var _))))))
    · constructor
      · rintro ⟨x, z, e, y, p, q⟩
        exact ⟨y, x, (lt_succ_le _ _).mpr (e ▸ fst_le_pair x z), z, (lt_succ_le _ _).mpr (e ▸ snd_le_pair x z), e, p, q⟩
      · rintro ⟨y, x, -, z, -, e, p, q⟩; exact ⟨x, z, e, y, p, q⟩
    · refine .ex (by bounded) (.ex (by bounded) (.and (.eq (.var _) (.pair (.var _) (.var _))) (.imp (.mem ‹_› (.pair (.var _) (.var _))) (.mem ‹_› (.pair (.var _) (.var _))))))
    · constructor
      · rintro ⟨x, z, e, y, p, q⟩ y'
        exact ⟨x, (lt_succ_le _ _).mpr (e ▸ fst_le_pair x z), z, (lt_succ_le _ _).mpr (e ▸ snd_le_pair x z), e, fun p' => f.unique _ _ _ p p' ▸ q⟩
      · intro w
        obtain ⟨x, -, z, -, e, -⟩ := w 0
        obtain ⟨x', -, z', -, e', k⟩ := w (f.val x)
        obtain ⟨rfl, rfl⟩ := pair_inj (e.symm.trans e')
        exact ⟨x, z, e, _, f.pair_val x, k (f.pair_val x)⟩
  have g : IsFun (compose H F) := ⟨set, fun x => ⟨_, (mem x _).mpr rfl⟩, fun x y z p q => ((mem x y).mp p).symm.trans ((mem x z).mp q)⟩
  exact ⟨g, fun x => g.val_eq.mpr ((mem x _).mpr rfl)⟩

end LogicUnity.CrossRepo.WeakBase
