import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepDef

/-!
# Ultrapowers and iterated ultrapowers of structures (M, E, P): definition and uniqueness

`Str.IsUlt S K T j κ ev`: **T is the ultrapower of S by its own predicate P.** The functions are the elements f of S that S takes for a function
with domain K. `ev f` is the class of f. f and g have the same class iff {x ∈ K : f(x) = g(x)} is an element of S with the predicate, and in
the same way for membership and the predicate. j(a) is the class of the constant function a, κ the class of the identity on K. S need not be
well-founded; all is said inside S.

`IsIter S₀ K₀ D`: D is a family of structures S_a and maps S_a → S_b (a ≤ b) along a linear order W: S_a = S₀ for the least a; S_b is the
ultrapower of S_a by P if b comes next after a, with the map S_a → S_b as the map j; S_b is the direct limit of the earlier S_a if b is a limit.

`iter_unique`: for a well-order W, **two such families are isomorphic, with all maps and seeds**.
`IterOf S₀ K₀ W N`: N is the iterated ultrapower of S₀ of length W. `IterOf.unique`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

def Str.Large (S : Str.{v}) (K : S.M) (R : S.M → Prop) : Prop := ∃ u, (∀ x, S.E x u ↔ S.E x K ∧ R x) ∧ S.P u
namespace Str

/-- **T is the ultrapower of S by its predicate**, with functions in S on K. -/
structure IsUlt (S : Str.{v}) (K : S.M) (T : Str.{v}) (j : S.M → T.M) (κ : T.M) (ev : {f : S.M // S.Fn f K} → T.M) : Prop where
  onto : Function.Surjective ev
  eq : ∀ f g, ev f = ev g ↔ S.Large K fun x => ∃ y, S.Vl f.1 x y ∧ S.Vl g.1 x y
  mem : ∀ f g, T.E (ev f) (ev g) ↔ S.Large K fun x => ∃ y, S.Vl f.1 x y ∧ ∃ z, S.Vl g.1 x z ∧ S.E y z
  big : ∀ f, T.P (ev f) ↔ S.Large K fun x => ∃ y, S.Vl f.1 x y ∧ S.P y
  const : ∀ a, ∃ f, (∀ x, S.E x K → S.Vl f.1 x a) ∧ ev f = j a
  seed : ∃ f, (∀ x, S.E x K → S.Vl f.1 x x) ∧ ev f = κ

/-- Isomorphisms. -/
structure Iso (S T : Str.{v}) where
  e : S.M ≃ T.M
  mem : ∀ x y, S.E x y ↔ T.E (e x) (e y)
  big : ∀ x, S.P x ↔ T.P (e x)

namespace Iso
variable {S T U : Str.{v}}

def refl (S : Str.{v}) : Iso S S := ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
def symm (i : Iso S T) : Iso T S := ⟨i.e.symm, fun x y => by rw [i.mem, i.e.apply_symm_apply, i.e.apply_symm_apply], fun x => by rw [i.big, i.e.apply_symm_apply]⟩
def trans (i : Iso S T) (k : Iso T U) : Iso S U := ⟨i.e.trans k.e, fun x y => (i.mem x y).trans (k.mem _ _), fun x => (i.big x).trans (k.big _)⟩

/-- Isomorphisms keep bounded formulas. -/
theorem sat (i : Iso S T) {n : ℕ} (φ : Fm n) (x : Fin n → S.M) : φ.Sat S x ↔ φ.Sat T (i.e ∘ x) := by
  induction φ with
  | bot => exact Iff.rfl
  | mem a b => exact i.mem _ _
  | eq a b => exact i.e.injective.eq_iff.symm
  | big a => exact i.big _
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | all b φ h =>
    have sn (y) : i.e ∘ (Fin.snoc x y : Fin _ → S.M) = Fin.snoc (i.e ∘ x) (i.e y) := by
      funext k; refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    constructor
    · intro k y hy
      have := (h _).mp (k (i.e.symm y) ((i.mem _ _).mpr (by rw [i.e.apply_symm_apply]; exact hy)))
      rwa [sn, i.e.apply_symm_apply] at this
    · intro k y hy
      have := k (i.e y) ((i.mem _ _).mp hy)
      rw [← sn] at this
      exact (h _).mpr this

theorem pr (i : Iso S T) {p x y : S.M} : S.Pr p x y ↔ T.Pr (i.e p) (i.e x) (i.e y) := by
  obtain ⟨φ, e⟩ : Bd.{v} 3 fun S x => S.Pr (x 0) (x 1) (x 2) := bd_pr ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
  exact (e S ![p, x, y]).trans ((i.sat φ _).trans (e T _).symm)

theorem vl (i : Iso S T) {f x y : S.M} : S.Vl f x y ↔ T.Vl (i.e f) (i.e x) (i.e y) :=
  ⟨fun ⟨p, h, k⟩ => ⟨i.e p, (i.mem _ _).mp h, i.pr.mp k⟩, fun ⟨p, h, k⟩ => ⟨i.e.symm p, (i.mem _ _).mpr (by rwa [i.e.apply_symm_apply]),
    i.pr.mpr (by rwa [i.e.apply_symm_apply])⟩⟩

theorem fn (i : Iso S T) {f K : S.M} : S.Fn f K ↔ T.Fn (i.e f) (i.e K) := by
  obtain ⟨φ, e⟩ := bd_fn.{v}
  exact (e S ![f, K]).trans ((i.sat φ _).trans (e T _).symm)

theorem large (i : Iso S T) {K : S.M} {R : S.M → Prop} {R' : T.M → Prop} (h : ∀ x, R x ↔ R' (i.e x)) : S.Large K R ↔ T.Large (i.e K) R' := by
  constructor
  · rintro ⟨u, h1, h2⟩
    refine ⟨i.e u, fun x => ?_, (i.big _).mp h2⟩
    obtain ⟨x, rfl⟩ := i.e.surjective x
    rw [← i.mem, ← i.mem, ← h, h1]
  · rintro ⟨u, h1, h2⟩
    obtain ⟨u, rfl⟩ := i.e.surjective u
    exact ⟨u, fun x => by rw [i.mem, i.mem, h, h1], (i.big _).mpr h2⟩

/-- Two evaluations with the same conditions. -/
theorem ex_iff (i : Iso S T) {R : S.M → Prop} {R' : T.M → Prop} (h : ∀ x, R x ↔ R' (i.e x)) : (∃ x, R x) ↔ ∃ x, R' x :=
  ⟨fun ⟨x, k⟩ => ⟨_, (h x).mp k⟩, fun ⟨x, k⟩ => ⟨i.e.symm x, (h _).mpr (by rwa [i.e.apply_symm_apply])⟩⟩

/-- An isomorphism from a relation that is total on both sides. -/
theorem of_rel (r : S.M → T.M → Prop) (h1 : ∀ x, ∃ y, r x y) (h2 : ∀ y, ∃ x, r x y)
    (h : ∀ x y x' y', r x y → r x' y' → (x = x' ↔ y = y') ∧ (S.E x x' ↔ T.E y y')) (hb : ∀ x y, r x y → (S.P x ↔ T.P y)) :
    ∃ i : Iso S T, ∀ x y, r x y ↔ i.e x = y := by
  choose f hf using h1
  have bij : Function.Bijective f := ⟨fun x x' e => (h _ _ _ _ (hf x) (hf x')).1.mpr e, fun y => by
    obtain ⟨x, hx⟩ := h2 y; exact ⟨x, (h _ _ _ _ (hf x) hx).1.mp rfl⟩⟩
  exact ⟨⟨Equiv.ofBijective f bij, fun x y => (h _ _ _ _ (hf x) (hf y)).2, fun x => hb _ _ (hf x)⟩,
    fun x y => ⟨fun k => (h _ _ _ _ (hf x) k).1.mp rfl, fun e => e ▸ hf x⟩⟩

end Iso

/-- **The ultrapower is unique**: isomorphic structures have isomorphic ultrapowers, with the evaluations, the maps and the seeds. -/
theorem IsUlt.unique {S S' T T' : Str.{v}} (i : Iso S S') {K : S.M} {j : S.M → T.M} {κ : T.M} {ev : {f : S.M // S.Fn f K} → T.M}
    (h : S.IsUlt K T j κ ev) {j' : S'.M → T'.M} {κ' : T'.M} {ev' : {f : S'.M // S'.Fn f (i.e K)} → T'.M} (h' : S'.IsUlt (i.e K) T' j' κ' ev') :
    ∃ k : Iso T T', (∀ f : {f : S.M // S.Fn f K}, k.e (ev f) = ev' ⟨i.e f.1, i.fn.mp f.2⟩) ∧ (∀ x, k.e (j x) = j' (i.e x)) ∧ k.e κ = κ' := by
  let t (f : {f : S.M // S.Fn f K}) : {f : S'.M // S'.Fn f (i.e K)} := ⟨i.e f.1, i.fn.mp f.2⟩
  have ht (g) : ∃ f, t f = g := ⟨⟨i.e.symm g.1, i.fn.mpr (by rw [i.e.apply_symm_apply]; exact g.2)⟩, Subtype.ext (i.e.apply_symm_apply _)⟩
  have eq (f g) : ev f = ev g ↔ ev' (t f) = ev' (t g) := by
    rw [h.eq, h'.eq]; exact i.large fun x => i.ex_iff fun y => and_congr i.vl i.vl
  have mem (f g) : T.E (ev f) (ev g) ↔ T'.E (ev' (t f)) (ev' (t g)) := by
    rw [h.mem, h'.mem]; exact i.large fun x => i.ex_iff fun y => and_congr i.vl (i.ex_iff fun z => and_congr i.vl (i.mem _ _))
  have big (f) : T.P (ev f) ↔ T'.P (ev' (t f)) := by
    rw [h.big, h'.big]; exact i.large fun x => i.ex_iff fun y => and_congr i.vl (i.big _)
  obtain ⟨k, hk⟩ := Iso.of_rel (S := T) (T := T') (fun x y => ∃ f, ev f = x ∧ ev' (t f) = y)
    (fun x => by obtain ⟨f, rfl⟩ := h.onto x; exact ⟨_, f, rfl, rfl⟩)
    (fun y => by obtain ⟨g, rfl⟩ := h'.onto y; obtain ⟨f, rfl⟩ := ht g; exact ⟨_, f, rfl, rfl⟩)
    (by rintro _ _ _ _ ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩; exact ⟨eq f g, mem f g⟩) (by rintro _ _ ⟨f, rfl, rfl⟩; exact big f)
  have ke (f) : k.e (ev f) = ev' (t f) := (hk _ _).mp ⟨f, rfl, rfl⟩
  -- two functions of S' that have equal values everywhere on K
  have same (g g' : {f : S'.M // S'.Fn f (i.e K)}) (b : S'.M → S'.M) (h1 : ∀ x, S'.E x (i.e K) → S'.Vl g.1 x (b x))
      (h2 : ∀ x, S'.E x (i.e K) → S'.Vl g'.1 x (b x)) : ev' g = ev' g' := by
    obtain ⟨u, hu, hu'⟩ := (h'.eq g g).mp rfl
    exact (h'.eq g g').mpr ⟨u, fun x => (hu x).trans (and_congr_right fun hx => ⟨fun _ => ⟨_, h1 x hx, h2 x hx⟩, fun _ => ⟨_, h1 x hx, h1 x hx⟩⟩), hu'⟩
  have pull {x : S'.M} (hx : S'.E x (i.e K)) : S.E (i.e.symm x) K := (i.mem _ _).mpr (by rwa [i.e.apply_symm_apply])
  refine ⟨k, ke, fun a => ?_, ?_⟩
  · obtain ⟨f, h1, h2⟩ := h.const a
    obtain ⟨g, h3, h4⟩ := h'.const (i.e a)
    rw [← h2, ke, ← h4]
    refine same _ _ (fun _ => i.e a) (fun x hx => ?_) h3
    have := i.vl.mp (h1 _ (pull hx)); rwa [i.e.apply_symm_apply] at this
  · obtain ⟨f, h1, h2⟩ := h.seed
    obtain ⟨g, h3, h4⟩ := h'.seed
    rw [← h2, ke, ← h4]
    refine same _ _ (fun x => x) (fun x hx => ?_) h3
    have := i.vl.mp (h1 _ (pull hx)); rwa [i.e.apply_symm_apply] at this

end Str

/-! ### Iterations -/

open Str

/-- A family of structures along W with maps, with the maps from the first structure S₀, and with the seeds. -/
structure IterData (S₀ : Str.{v}) (W : Type w) [LinearOrder W] where
  S : W → Str.{v}
  map : ∀ {a b : W}, a ≤ b → (S a).M → (S b).M
  j₀ : ∀ a, S₀.M → (S a).M
  pt : ∀ {a b : W}, a ⋖ b → (S b).M

variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W]

/-- **The iterated ultrapower of S₀ by its predicate, with K₀ as the domain of the functions, along W.** -/
structure IsIter (K₀ : S₀.M) (D : IterData S₀ W) : Prop where
  map_refl : ∀ a x, D.map (le_refl a) x = x
  map_trans : ∀ {a b d} (h : a ≤ b) (k : b ≤ d) x, D.map k (D.map h x) = D.map (h.trans k) x
  map_j₀ : ∀ {a b} (h : a ≤ b) x, D.map h (D.j₀ a x) = D.j₀ b x
  /-- The start. -/
  zero : ∀ a, IsMin a → Function.Bijective (D.j₀ a) ∧ (∀ x y, S₀.E x y ↔ (D.S a).E (D.j₀ a x) (D.j₀ a y)) ∧ ∀ x, S₀.P x ↔ (D.S a).P (D.j₀ a x)
  /-- The successor step. -/
  succ : ∀ {a b} (h : a ⋖ b), ∃ ev, (D.S a).IsUlt (D.j₀ a K₀) (D.S b) (D.map h.le) (D.pt h) ev
  /-- The limit step: the direct limit of the earlier structures. -/
  lim_onto : ∀ b, ¬ IsMin b → (∀ a, ¬ a ⋖ b) → ∀ z, ∃ a, ∃ h : a < b, ∃ x, D.map h.le x = z
  lim_eq : ∀ b, ¬ IsMin b → (∀ a, ¬ a ⋖ b) → ∀ a (h : a < b) x y, D.map h.le x = D.map h.le y ↔ ∃ d, ∃ h1 : a ≤ d, d < b ∧ D.map h1 x = D.map h1 y
  lim_mem : ∀ b, ¬ IsMin b → (∀ a, ¬ a ⋖ b) → ∀ a (h : a < b) x y, (D.S b).E (D.map h.le x) (D.map h.le y) ↔
    ∃ d, ∃ h1 : a ≤ d, d < b ∧ (D.S d).E (D.map h1 x) (D.map h1 y)
  lim_big : ∀ b, ¬ IsMin b → (∀ a, ¬ a ⋖ b) → ∀ a (h : a < b) x, (D.S b).P (D.map h.le x) ↔ ∃ d, ∃ h1 : a ≤ d, d < b ∧ (D.S d).P (D.map h1 x)

section Unique
variable {D D' : IterData S₀ W}

/-- The elements that correspond to each other. -/
inductive Corr (ev : ∀ {a b : W}, a ⋖ b → {f : (D.S a).M // (D.S a).Fn f (D.j₀ a K₀)} → (D.S b).M)
    (ev' : ∀ {a b : W}, a ⋖ b → {f : (D'.S a).M // (D'.S a).Fn f (D'.j₀ a K₀)} → (D'.S b).M) : ∀ a, (D.S a).M → (D'.S a).M → Prop
  | base (a : W) (x : S₀.M) : Corr ev ev' a (D.j₀ a x) (D'.j₀ a x)
  | map {a b : W} (h : a < b) {x y} : Corr ev ev' a x y → Corr ev ev' b (D.map h.le x) (D'.map h.le y)
  | ev {a b : W} (h : a ⋖ b) (f g) : Corr ev ev' a f.1 g.1 → Corr ev ev' b (ev h f) (ev' h g)

/-- **Uniqueness.** Two iterated ultrapowers along a well-order are isomorphic, with all maps and seeds. -/
theorem iter_unique [WellFoundedLT W] (h : IsIter K₀ D) (h' : IsIter K₀ D') : ∃ e : ∀ a, Iso (D.S a) (D'.S a),
    (∀ a b (l : a ≤ b) x, (e b).e (D.map l x) = D'.map l ((e a).e x)) ∧ (∀ a x, (e a).e (D.j₀ a x) = D'.j₀ a x) ∧
      ∀ a b (l : a ⋖ b), (e b).e (D.pt l) = D'.pt l := by
  choose ev hev using @IsIter.succ _ _ _ _ _ h
  choose ev' hev' using @IsIter.succ _ _ _ _ _ h'
  let C := Corr (K₀ := K₀) (D := D) (D' := D') (fun {a b} => ev (a := a) (b := b)) (fun {a b} => ev' (a := a) (b := b))
  have up {a b : W} (l : a ≤ b) {x y} (k : C a x y) : C b (D.map l x) (D'.map l y) := by
    rcases l.eq_or_lt with rfl | l'
    · rw [h.map_refl, h'.map_refl]; exact k
    · exact Corr.map l' k
  have main (b : W) : ∃ i : Iso (D.S b) (D'.S b), ∀ x y, C b x y ↔ i.e x = y := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    by_cases mn : IsMin b
    · -- the start
      have inv {x y} (k : C b x y) : ∃ z, D.j₀ b z = x ∧ D'.j₀ b z = y := by
        cases k with
        | base a z => exact ⟨z, rfl, rfl⟩
        | map l k => exact absurd l mn.not_lt
        | ev l f g k => exact absurd l.lt mn.not_lt
      obtain ⟨h1, h2, h3⟩ := h.zero b mn
      obtain ⟨h1', h2', h3'⟩ := h'.zero b mn
      refine Iso.of_rel (C b) (fun x => ?_) (fun y => ?_) (fun x y x' y' k k' => ?_) fun x y k => ?_
      · obtain ⟨z, rfl⟩ := h1.2 x; exact ⟨_, .base b z⟩
      · obtain ⟨z, rfl⟩ := h1'.2 y; exact ⟨_, .base b z⟩
      · obtain ⟨z, rfl, rfl⟩ := inv k; obtain ⟨z', rfl, rfl⟩ := inv k'
        exact ⟨h1.1.eq_iff.trans h1'.1.eq_iff.symm, (h2 _ _).symm.trans (h2' _ _)⟩
      · obtain ⟨z, rfl, rfl⟩ := inv k; exact (h3 _).symm.trans (h3' _)
    by_cases sc : ∃ a, a ⋖ b
    · -- the successor step
      obtain ⟨a, l⟩ := sc
      obtain ⟨i, hi⟩ := ih a l.lt
      have ik : i.e (D.j₀ a K₀) = D'.j₀ a K₀ := (hi _ _).mp (.base a K₀)
      have H := hev l
      have H' := hev' l
      -- the evaluation of the second family with the domain i(K)
      have tr {f : (D'.S a).M} (k : (D'.S a).Fn f (i.e (D.j₀ a K₀))) : (D'.S a).Fn f (D'.j₀ a K₀) := ik ▸ k
      have H'' : (D'.S a).IsUlt (i.e (D.j₀ a K₀)) (D'.S b) (D'.map l.le) (D'.pt l) (fun f => ev' l ⟨f.1, tr f.2⟩) := by
        have gen : ∀ K (e : K = D'.j₀ a K₀) (tr : ∀ {f : (D'.S a).M}, (D'.S a).Fn f K → (D'.S a).Fn f (D'.j₀ a K₀)),
            (D'.S a).IsUlt K (D'.S b) (D'.map l.le) (D'.pt l) (fun f => ev' l ⟨f.1, tr f.2⟩) := by
          rintro K rfl tr; exact H'
        exact gen _ ik tr
      obtain ⟨k, k1, k2, -⟩ := H.unique i H''
      refine ⟨k, fun x y => ⟨fun q => ?_, ?_⟩⟩
      · cases q with
        | base _ z =>
          rw [← h.map_j₀ l.le, k2, (hi _ _).mp (.base a z), h'.map_j₀]
        | @map a' _ l' x y q =>
          have le : a' ≤ a := not_lt.mp fun k => l.2 k l'
          rw [← h.map_trans le l.le, k2, (hi _ _).mp (up le q), h'.map_trans]
        | @ev a' _ l' f g q =>
          have : a' = a := le_antisymm (not_lt.mp fun k => l.2 k l'.lt) (not_lt.mp fun k => l'.2 k l.lt)
          subst this
          refine (k1 f).trans (congrArg (ev' l) (Subtype.ext ((hi _ _).mp q)))
      · rintro rfl
        obtain ⟨f, rfl⟩ := H.onto x
        rw [k1]
        exact Corr.ev l f ⟨i.e f.1, tr (i.fn.mp f.2)⟩ ((hi _ _).mpr rfl)
    · -- the limit step
      have sc : ∀ a, ¬ a ⋖ b := fun a l => sc ⟨a, l⟩
      obtain ⟨a₀, l₀⟩ := not_isMin_iff.mp mn
      have inv {x y} (k : C b x y) : ∃ a, ∃ l : a < b, ∃ x' y', C a x' y' ∧ D.map l.le x' = x ∧ D'.map l.le y' = y := by
        cases k with
        | base _ z => exact ⟨a₀, l₀, _, _, .base a₀ z, h.map_j₀ _ _, h'.map_j₀ _ _⟩
        | map l k => exact ⟨_, l, _, _, k, rfl, rfl⟩
        | ev l f g k => exact absurd l (sc _)
      have inv₂ {x y x' y'} (k : C b x y) (k' : C b x' y') : ∃ a, ∃ l : a < b, ∃ x₁ y₁ x₂ y₂, C a x₁ y₁ ∧ C a x₂ y₂ ∧
          D.map l.le x₁ = x ∧ D'.map l.le y₁ = y ∧ D.map l.le x₂ = x' ∧ D'.map l.le y₂ = y' := by
        obtain ⟨a, l, x₁, y₁, k1, rfl, rfl⟩ := inv k
        obtain ⟨a', l', x₂, y₂, k2, rfl, rfl⟩ := inv k'
        exact ⟨max a a', max_lt l l', _, _, _, _, up (le_max_left _ _) k1, up (le_max_right _ _) k2,
          h.map_trans .., h'.map_trans .., h.map_trans .., h'.map_trans ..⟩
      refine Iso.of_rel (C b) (fun x => ?_) (fun y => ?_) (fun x y x' y' k k' => ?_) fun x y k => ?_
      · obtain ⟨a, l, x, rfl⟩ := h.lim_onto b mn sc x
        obtain ⟨i, hi⟩ := ih a l
        exact ⟨_, .map l ((hi x _).mpr rfl)⟩
      · obtain ⟨a, l, y, rfl⟩ := h'.lim_onto b mn sc y
        obtain ⟨i, hi⟩ := ih a l
        exact ⟨_, .map l ((hi _ y).mpr (i.e.apply_symm_apply y))⟩
      · obtain ⟨a, l, x₁, y₁, x₂, y₂, q1, q2, rfl, rfl, rfl, rfl⟩ := inv₂ k k'
        rw [h.lim_eq b mn sc a l, h'.lim_eq b mn sc a l, h.lim_mem b mn sc a l, h'.lim_mem b mn sc a l]
        constructor <;> refine exists_congr fun d => exists_congr fun l1 => and_congr_right fun l2 => ?_
        · obtain ⟨i, hi⟩ := ih d l2
          rw [← (hi _ _).mp (up l1 q1), ← (hi _ _).mp (up l1 q2), i.e.injective.eq_iff]
        · obtain ⟨i, hi⟩ := ih d l2
          rw [← (hi _ _).mp (up l1 q1), ← (hi _ _).mp (up l1 q2), i.mem]
      · obtain ⟨a, l, x₁, y₁, q1, rfl, rfl⟩ := inv k
        rw [h.lim_big b mn sc a l, h'.lim_big b mn sc a l]
        refine exists_congr fun d => exists_congr fun l1 => and_congr_right fun l2 => ?_
        obtain ⟨i, hi⟩ := ih d l2
        rw [← (hi _ _).mp (up l1 q1), i.big]
  choose e he using main
  refine ⟨e, fun a b l x => (he _ _ _).mp (up l ((he _ _ _).mpr rfl)), fun a x => (he _ _ _).mp (.base a x), fun a b l => ?_⟩
  -- the seeds
  obtain ⟨f, h1, h2⟩ := (hev l).seed
  obtain ⟨g, h3, h4⟩ := (hev' l).seed
  have ik : (e a).e (D.j₀ a K₀) = D'.j₀ a K₀ := (he _ _ _).mp (.base a K₀)
  let f' : {f : (D'.S a).M // (D'.S a).Fn f (D'.j₀ a K₀)} := ⟨(e a).e f.1, ik ▸ (e a).fn.mp f.2⟩
  rw [← h2, (he _ _ _).mp (Corr.ev l f f' ((he _ _ _).mpr rfl)), ← h4]
  obtain ⟨u, hu, hu'⟩ := ((hev' l).eq g g).mp rfl
  refine ((hev' l).eq f' g).mpr ⟨u, fun x => (hu x).trans (and_congr_right fun hx => ⟨fun _ => ⟨x, ?_, h3 x hx⟩, fun _ => ⟨_, h3 x hx, h3 x hx⟩⟩), hu'⟩
  have := (e a).vl.mp (h1 ((e a).e.symm x) (((e a).mem _ _).mpr (by rw [(e a).e.apply_symm_apply, ik]; exact hx)))
  rwa [(e a).e.apply_symm_apply] at this

end Unique

/-- **N is the iterated ultrapower of S₀ of length W**: the last structure of an iteration along W with a last element added. -/
def IterOf (K₀ : S₀.M) (W : Type w) [LinearOrder W] (N : Str.{v}) : Prop :=
  ∃ D : IterData S₀ (WithTop W), IsIter K₀ D ∧ Nonempty (Iso (D.S ⊤) N)

theorem IterOf.unique [WellFoundedLT W] {N N' : Str.{v}} (h : IterOf K₀ W N) (h' : IterOf K₀ W N') : Nonempty (Iso N N') := by
  obtain ⟨D, h, ⟨i⟩⟩ := h
  obtain ⟨D', h', ⟨i'⟩⟩ := h'
  obtain ⟨e, -⟩ := iter_unique h h'
  exact ⟨(i.symm.trans (e ⊤)).trans i'⟩

theorem IterOf.iso {N N' : Str.{v}} (h : IterOf K₀ W N) (i : Iso N N') : IterOf K₀ W N' := by
  obtain ⟨D, h, ⟨k⟩⟩ := h; exact ⟨D, h, ⟨k.trans i⟩⟩

end LogicUnity.CrossRepo.MainCoitPart
