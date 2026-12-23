import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int

/-!
# Two examples

`no_total_measure`: there is no normal measure on all subsets of ω₁. So `order` at θ = ℵ₁ is a structure with
a measure on its own sets where no total measure exists.

`linear`: a structure on the natural numbers with the filter of the cofinite sets. All conditions of `Measured`
hold, but the iterates are not well-founded (`linear_not_wellFounded`), and `Common` fails (`linear_not_common`).
It has no definable choice, and no structure on the natural numbers has; so it shows only that the fields of `Measured` do not suffice.
Its functions depend on one variable at most and are constant, the identity, or a·x + b with a ≥ 2, from some
point on. The elements 2x, 2x−1, 2x−2, … of the iterate decrease.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open RnKunenCoiterationFodor (Pt)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u v

/-! ### No total measure on ω₁ -/

/-- If all proper initial segments of Ω are countable, Ω has no normal measure on all its subsets. -/
theorem no_total_of_countable {Ω : Type u} [LinearOrder Ω] (c : ∀ a : Ω, (Iio a).Countable)
    (U : NormalMeasure Ω) : False := by
  classical
  -- an injection of each segment into the natural numbers
  have ex (a : Ω) : ∃ f : Ω → ℕ, InjOn f (Iio a) := countable_iff_exists_injOn.mp (c a)
  choose f hf using ex
  have point (b : Ω) : ∃ n, {a | f a b = n} ∈ U.U := by
    by_contra no
    push Not at no
    have := U.countable (fun n => {a | f a b = n}ᶜ) fun n => Ultrafilter.compl_mem_iff_notMem.mpr (no n)
    obtain ⟨a, ha⟩ := U.U.nonempty_of_mem this
    exact mem_iInter.mp ha (f a b) rfl
  choose n hn using point
  have inj : Function.Injective n := by
    intro b b' e
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := U.U.nonempty_of_mem (Filter.inter_mem
      (Filter.inter_mem (hn b) (hn b')) (Filter.inter_mem (U.tail b) (U.tail b')))
    have h1 : f a b = n b := h1
    have h2 : f a b' = n b' := h2
    exact hf a h3 h4 (h1.trans (e.trans h2.symm))
  have count : Countable Ω := inj.countable
  obtain ⟨d⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure U
  have : Nonempty Ω := ⟨d⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat Ω
  obtain ⟨a, ha⟩ := U.U.nonempty_of_mem (U.countable (fun k => Ioi (g k)) fun k => U.tail _)
  obtain ⟨k, rfl⟩ := hg a
  exact lt_irrefl _ (mem_iInter.mp ha k)

/-- **There is no normal measure on all subsets of ω₁.** -/
theorem no_total_measure (U : NormalMeasure (Pt (aleph 1 : Cardinal.{0}))) : False := by
  refine no_total_of_countable (fun a => ?_) U
  have h : (Iio a.1).Countable := by
    rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, ← lift_aleph0.{1, 0}, Cardinal.lift_le]
    exact Order.lt_succ_iff.mp ((lt_ord.mp a.2).trans_eq succ_aleph0.symm)
  exact (h.preimage Subtype.val_injective).mono fun x (hx : x < a) => hx

/-- The structure of the order on ω₁. -/
noncomputable def orderOmegaOne : Measured (Pt (aleph 1 : Cardinal.{0})) :=
  order SubtleOmega.reg1 SubtleOmega.unc1

/-! ### Quantifier-free structures -/

section Generated
variable {Ω : Type u} [LinearOrder Ω]

/-- The Boolean combinations of the relations f < g. -/
inductive Gen (fn : ∀ n : ℕ, Set ((Fin n → Ω) → Ω)) : ∀ n : ℕ, Set (Fin n → Ω) → Prop
  | lt {n : ℕ} {f g : (Fin n → Ω) → Ω} : f ∈ fn n → g ∈ fn n → Gen fn n {s | f s < g s}
  | compl {n : ℕ} {R : Set (Fin n → Ω)} : Gen fn n R → Gen fn n Rᶜ
  | inter {n : ℕ} {R S : Set (Fin n → Ω)} : Gen fn n R → Gen fn n S → Gen fn n (R ∩ S)

/-- A structure from functions: only the relations f < g have to be tested. -/
def generated (fn : ∀ n : ℕ, Set ((Fin n → Ω) → Ω)) (D : Filter Ω) (ne : D.NeBot)
    (coord : ∀ {n : ℕ} (i : Fin n), (fun s => s i) ∈ fn n)
    (comp : ∀ {n m : ℕ} {f : (Fin m → Ω) → Ω} {g : Fin m → (Fin n → Ω) → Ω},
      f ∈ fn m → (∀ k, g k ∈ fn n) → (fun s => f fun k => g k s) ∈ fn n)
    (tail : ∀ a : Ω, Ioi a ∈ D)
    (atom : ∀ {n : ℕ} {f g : (Fin (n+1) → Ω) → Ω}, f ∈ fn (n+1) → g ∈ fn (n+1) →
      (∀ s : Fin n → Ω, {x | f (sn s x) < g (sn s x)} ∈ D ∨ {x | f (sn s x) < g (sn s x)}ᶜ ∈ D) ∧
        Gen fn n {s | {x | f (sn s x) < g (sn s x)} ∈ D})
    (press : ∀ {n : ℕ} {f : (Fin (n+1) → Ω) → Ω}, f ∈ fn (n+1) → ∃ h ∈ fn n, ∀ s : Fin n → Ω,
      {x | f (sn s x) < x} ∈ D → {x | f (sn s x) = h s} ∈ D) : Measured Ω :=
  have both : ∀ {m : ℕ} {R : Set (Fin m → Ω)}, Gen fn m R → ∀ {n : ℕ} (e : m = n + 1),
      (∀ s : Fin n → Ω, {x | sn s x ∈ e ▸ R} ∈ D ∨ {x | sn s x ∈ e ▸ R}ᶜ ∈ D) ∧
        Gen fn n {s | {x | sn s x ∈ e ▸ R} ∈ D} := by
    intro m R h
    induction h with
    | lt hf hg => intro n e; subst e; exact atom hf hg
    | @compl R _ ih =>
      intro n e; subst e
      obtain ⟨d, a⟩ := ih rfl
      refine ⟨fun s => (d s).symm.imp id fun h => Filter.mem_of_superset h fun x m m' => m' m, ?_⟩
      convert Gen.compl a using 1
      ext s
      refine ⟨fun h h' => ?_, fun h => (d s).resolve_left h⟩
      obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (Filter.inter_mem h h')
      exact m m'
    | @inter R S _ _ ih ih' =>
      intro n e; subst e
      obtain ⟨d, a⟩ := ih rfl
      obtain ⟨d', a'⟩ := ih' rfl
      refine ⟨fun s => ?_, ?_⟩
      · rcases d s with h | h
        · rcases d' s with h' | h'
          · exact .inl (Filter.inter_mem h h')
          · exact .inr (Filter.mem_of_superset h' fun x hx hx' => hx hx'.2)
        · exact .inr (Filter.mem_of_superset h fun x hx hx' => hx hx'.1)
      · convert Gen.inter a a' using 1
        ext s
        exact Filter.inter_mem_iff
  { fn := fn
    rel := fun n => {R | Gen fn n R}
    D := D
    neBot := ne
    coord := coord
    comp := comp
    lt := .lt
    compl := .compl
    inter := .inter
    pull := by
      intro n m R g h hg
      change Gen fn n _
      induction h with
      | lt hf hf' => exact .lt (comp hf hg) (comp hf' hg)
      | compl _ ih => exact .compl ih
      | inter _ _ ih ih' => exact .inter ih ih'
    tail := tail
    decide := fun h => (both h rfl).1
    amen := fun h => (both h rfl).2
    press := press }

end Generated

/-! ### An iterate that is not well-founded -/

open Filter

/-- From some point on φ(x) = a·x + b, with a = 0, or φ(x) = x, or a ≥ 2. -/
def EventuallyAffine (φ : ℕ → ℕ) : Prop := ∃ (a : ℕ) (b : ℤ), (a = 0 ∨ (a = 1 ∧ b = 0) ∨ 2 ≤ a) ∧
  ∀ᶠ x in atTop, (φ x : ℤ) = a * x + b

/-- Constants, and functions of one of the variables that satisfy `EventuallyAffine`. -/
def linFn (n : ℕ) : Set ((Fin n → ℕ) → ℕ) :=
  {f | (∃ c, f = fun _ => c) ∨ ∃ (i : Fin n) (φ : ℕ → ℕ), EventuallyAffine φ ∧ f = fun s => φ (s i)}

/-- Values that do not depend on the last variable, from some point on. -/
def Old {n : ℕ} (f : (Fin (n+1) → ℕ) → ℕ) : Prop := ∃ g ∈ linFn n, ∀ s : Fin n → ℕ, ∀ᶠ x in atTop, f (sn s x) = g s

/-- Values that grow with the last variable. -/
def New {n : ℕ} (f : (Fin (n+1) → ℕ) → ℕ) : Prop := ∃ (a : ℕ) (b : ℤ), ((a = 1 ∧ b = 0) ∨ 2 ≤ a) ∧
  ∀ s : Fin n → ℕ, ∀ᶠ x in atTop, (f (sn s x) : ℤ) = a * x + b

theorem old_or_new {n : ℕ} {f : (Fin (n+1) → ℕ) → ℕ} (h : f ∈ linFn (n+1)) : Old f ∨ New f := by
  rcases h with ⟨c, rfl⟩ | ⟨i, φ, g, rfl⟩
  · exact .inl ⟨fun _ => c, .inl ⟨c, rfl⟩, fun s => .of_forall fun _ => rfl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · obtain ⟨a, b, z | h, e⟩ := g
      · left
        obtain ⟨x, hx⟩ := e.exists
        refine ⟨fun _ => φ x, .inl ⟨_, rfl⟩, fun s => e.mono fun y hy => ?_⟩
        subst z
        simp only [sn, Fin.snoc_last]
        have : (φ y : ℤ) = φ x := by rw [hx, hy]; simp
        exact_mod_cast this
      · exact .inr ⟨a, b, h, fun s => e.mono fun y hy => by simpa [sn] using hy⟩
    · exact .inl ⟨fun s => φ (s i), .inr ⟨i, φ, g, rfl⟩, fun s => .of_forall fun x => by simp [sn]⟩

theorem new_large {n : ℕ} {f : (Fin (n+1) → ℕ) → ℕ} (h : New f) (s : Fin n → ℕ) :
    ∀ᶠ x in atTop, x ≤ f (sn s x) := by
  obtain ⟨a, b, h, e⟩ := h
  filter_upwards [e s, eventually_ge_atTop b.natAbs] with x hx l
  rcases h with ⟨rfl, rfl⟩ | h
  · have : (f (sn s x) : ℤ) = x := by rw [hx]; simp
    exact (by exact_mod_cast this : f (sn s x) = x).ge
  · have h1 : (2 : ℤ) * x ≤ a * x := by
      have : (2 : ℤ) ≤ a := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg x)
    have : (x : ℤ) ≤ f (sn s x) := by omega
    exact_mod_cast this

/-- Linear functions are comparable from some point on, in a way that does not depend on the tuple. -/
theorem lines (a a' : ℕ) (b b' : ℤ) : (∀ᶠ x : ℕ in atTop, (a : ℤ) * x + b < a' * x + b') ∨
    ∀ᶠ x : ℕ in atTop, ¬ (a : ℤ) * x + b < a' * x + b' := by
  rcases lt_trichotomy a a' with h | rfl | h
  · left
    filter_upwards [eventually_gt_atTop (b - b').natAbs] with x l
    have h1 : ((a : ℤ) + 1) * x ≤ a' * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg x)
    have h2 : ((a : ℤ) + 1) * x = a * x + x := by ring
    omega
  · by_cases h : b < b'
    · exact .inl (.of_forall fun x => by omega)
    · exact .inr (.of_forall fun x => by omega)
  · right
    filter_upwards [eventually_gt_atTop (b - b').natAbs] with x l
    have h1 : ((a' : ℤ) + 1) * x ≤ a * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg x)
    have h2 : ((a' : ℤ) + 1) * x = a' * x + x := by ring
    omega

theorem good_comp {φ ψ : ℕ → ℕ} (h : EventuallyAffine φ) (h' : EventuallyAffine ψ) : EventuallyAffine fun x => φ (ψ x) := by
  obtain ⟨a', b', c', e'⟩ := h'
  rcases c' with rfl | c'
  · obtain ⟨y, hy⟩ := e'.exists
    refine ⟨0, φ (ψ y), .inl rfl, e'.mono fun x hx => ?_⟩
    have : (ψ x : ℤ) = ψ y := by rw [hx, hy]; simp
    have : ψ x = ψ y := by exact_mod_cast this
    simp [this]
  · obtain ⟨a, b, c, e⟩ := h
    have large : Tendsto ψ atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := id) ?_ tendsto_id
      have n : New (n := 0) fun s => ψ (s 0) :=
        ⟨a', b', c', fun s => e'.mono fun x hx => by simpa [sn, Fin.snoc] using hx⟩
      exact (new_large n Fin.elim0).mono fun x hx => by simpa [sn, Fin.snoc] using hx
    refine ⟨a * a', a * b' + b, ?_, ?_⟩
    · rcases c with rfl | ⟨rfl, rfl⟩ | c
      · exact .inl (by simp)
      · rcases c' with ⟨rfl, rfl⟩ | c'
        · exact .inr (.inl (by simp))
        · exact .inr (.inr (by simpa using c'))
      · refine .inr (.inr ?_)
        have : 1 ≤ a' := by omega
        exact c.trans (Nat.le_mul_of_pos_right a this)
    · filter_upwards [large.eventually e, e'] with x h1 h2
      rw [h1, h2]; push_cast; ring

theorem lin_comp {n m : ℕ} {f : (Fin m → ℕ) → ℕ} {g : Fin m → (Fin n → ℕ) → ℕ} (hf : f ∈ linFn m)
    (hg : ∀ k, g k ∈ linFn n) : (fun s => f fun k => g k s) ∈ linFn n := by
  rcases hf with ⟨c, rfl⟩ | ⟨i, φ, h, rfl⟩
  · exact .inl ⟨c, rfl⟩
  · rcases hg i with ⟨c, e⟩ | ⟨j, ψ, h', e⟩
    · exact .inl ⟨φ c, by simp only [e]⟩
    · exact .inr ⟨j, _, good_comp h h', by simp only [e]⟩

theorem gen_const (n : ℕ) (P : Prop) : Gen linFn n {_s | P} := by
  have z : ∀ c, (fun _ => c) ∈ linFn n := fun c => .inl ⟨c, rfl⟩
  by_cases h : P
  · simpa [h] using Gen.lt (z 0) (z 1)
  · simpa [h] using Gen.lt (z 0) (z 0)

/-- **The structure on the natural numbers.** -/
def linear : Measured ℕ := by
  refine generated linFn atTop inferInstance (fun i => .inr ⟨i, id, ⟨1, 0, .inr (.inl ⟨rfl, rfl⟩),
    .of_forall fun x => by simp⟩, rfl⟩) lin_comp (fun a => Ioi_mem_atTop a) ?_ ?_
  · intro n f g hf hg
    rcases old_or_new hf with ⟨f', mf, ef⟩ | nf <;> rcases old_or_new hg with ⟨g', mg, eg⟩ | ng
    · have key (s : Fin n → ℕ) : ({x | f (sn s x) < g (sn s x)} ∈ (atTop : Filter ℕ) ↔ f' s < g' s) ∧
          ({x | f (sn s x) < g (sn s x)}ᶜ ∈ (atTop : Filter ℕ) ↔ ¬ f' s < g' s) := by
        have e : ∀ᶠ x in atTop, (f (sn s x) < g (sn s x) ↔ f' s < g' s) := by
          filter_upwards [ef s, eg s] with x h h'
          rw [h, h']
        exact ⟨(eventually_congr e).trans eventually_const,
          (eventually_congr (e.mono fun _ h => not_congr h)).trans eventually_const⟩
      refine ⟨fun s => ?_, ?_⟩
      · rw [(key s).1, (key s).2]; exact em _
      · simp only [fun s => (key s).1]; exact .lt mf mg
    · have all (s : Fin n → ℕ) : {x | f (sn s x) < g (sn s x)} ∈ (atTop : Filter ℕ) := by
        filter_upwards [ef s, new_large ng s, eventually_gt_atTop (f' s)] with x h h' l
        omega
      refine ⟨fun s => .inl (all s), ?_⟩
      simp only [all]; exact gen_const n True
    · have none (s : Fin n → ℕ) : {x | f (sn s x) < g (sn s x)}ᶜ ∈ (atTop : Filter ℕ) := by
        filter_upwards [eg s, new_large nf s, eventually_gt_atTop (g' s)] with x h h' l
        change ¬ f (sn s x) < g (sn s x)
        omega
      refine ⟨fun s => .inr (none s), ?_⟩
      have no (s : Fin n → ℕ) : ¬ {x | f (sn s x) < g (sn s x)} ∈ (atTop : Filter ℕ) := fun h => by
        obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (inter_mem h (none s))
        exact m' m
      simp only [no]; exact gen_const n False
    · obtain ⟨a, b, -, ef⟩ := nf
      obtain ⟨a', b', -, eg⟩ := ng
      have e (s : Fin n → ℕ) : ∀ᶠ x : ℕ in atTop,
          (f (sn s x) < g (sn s x) ↔ (a : ℤ) * x + b < a' * x + b') := by
        filter_upwards [ef s, eg s] with x h h'
        rw [← h, ← h']; exact Int.ofNat_lt.symm
      have key (s : Fin n → ℕ) : {x | f (sn s x) < g (sn s x)} ∈ (atTop : Filter ℕ) ↔
          ∀ᶠ x : ℕ in atTop, (a : ℤ) * x + b < a' * x + b' := eventually_congr (e s)
      refine ⟨fun s => (lines a a' b b').imp (key s).mpr fun h => ?_, ?_⟩
      · exact (eventually_congr ((e s).mono fun _ h => not_congr h)).mpr h
      · simp only [key]; exact gen_const n _
  · intro n f hf
    rcases old_or_new hf with ⟨g, hg, e⟩ | h
    · exact ⟨g, hg, fun s _ => e s⟩
    · refine ⟨fun _ => 0, .inl ⟨0, rfl⟩, fun s l => ?_⟩
      obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (inter_mem l (new_large h s))
      have m : f (sn s x) < x := m
      exact absurd m (not_lt.mpr m')

theorem linear_not_common : ¬ Common linear.D := by
  intro h
  obtain ⟨x, hx⟩ := h (fun n => Ioi n) fun n => Ioi_mem_atTop n
  exact lt_irrefl x (mem_iInter.mp hx x)

/-- **Well-foundedness can fail**, already for one index. (`linear` has no definable choice.) -/
theorem linear_not_wellFounded (I : Type v) [LinearOrder I] [Nonempty I] :
    ¬ WellFoundedLT (linear.Iter I) := by
  intro w
  obtain ⟨i⟩ := ‹Nonempty I›
  have good (k : ℕ) : EventuallyAffine fun x => 2 * x - k := by
    refine ⟨2, -k, .inr (.inr le_rfl), ?_⟩
    filter_upwards [eventually_ge_atTop k] with x l
    omega
  have hn (k : ℕ) : (fun s : I → ℕ => 2 * s i - k) ∈ linear.names I :=
    ⟨1, fun t => 2 * t 0 - k, fun _ => i, .inr ⟨0, _, good k, rfl⟩, rfl⟩
  let g (k : ℕ) : linear.Iter I := linear.el _ (hn k)
  have step (k : ℕ) : g (k+1) < g k := by
    refine linear.el_lt.mpr (AE.mono (linear.ae_snoc (a := Fin.elim0) (i := i) (fun k => k.elim0)
      (fun _ => Ioi k) (ae_of_forall _ fun _ => Ioi_mem_atTop k)) fun s (m : k < s i) => ?_)
    change 2 * s i - (k+1) < 2 * s i - k
    omega
  exact (RelEmbedding.wellFounded_iff_isEmpty.mp w.wf).false (RelEmbedding.natGT g step)

end LogicUnity.CrossRepo.MainCoitPart
