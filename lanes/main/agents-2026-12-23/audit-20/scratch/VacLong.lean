import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoAttach

/-! audit-20: how strong `define` and `witness` are, and a structure far from `attach`. -/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
universe u
variable {Ω : Type u} [LinearOrder Ω]

/-- All functions and relations on Ω, with a normal measure that decides every set. -/
def full (U : NormalMeasure Ω) : Measured Ω where
  fn _ := univ
  rel _ := univ
  D := U.U
  neBot := inferInstance
  coord _ := trivial
  comp _ _ := trivial
  lt _ _ := trivial
  compl _ := trivial
  inter _ _ := trivial
  pull _ _ := trivial
  tail := U.tail
  decide _ s := U.U.mem_or_compl_mem _
  amen _ := trivial
  press := by
    classical
    intro n f _
    obtain ⟨x0⟩ := Filter.nonempty_of_neBot (U.U : Filter Ω)
    have key (s : Fin n → Ω) (l : {x | f (sn s x) < x} ∈ (U.U : Filter Ω)) :
        ∃ c, {x | f (sn s x) = c} ∈ (U.U : Filter Ω) := by
      by_contra no
      have no (c) : {x | f (sn s x) = c}ᶜ ∈ U.U := Ultrafilter.compl_mem_iff_notMem.mpr fun h => no ⟨c, h⟩
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem l (U.diag _ no))
      exact h2 _ h1 rfl
    refine ⟨fun s => if l : {x | f (sn s x) < x} ∈ (U.U : Filter Ω) then (key s l).choose else x0, trivial,
      fun s l => ?_⟩
    simp only [dif_pos l]
    exact (key s l).choose_spec

theorem full_common (U : NormalMeasure Ω) : Common (full U).D := fun H h =>
  Filter.nonempty_of_mem (f := (U.U : Filter Ω)) (U.countable H h)

/-- With a normal measure on all sets `define` and `witness` say nothing: every relation C on every order that
begins with Ω gives a `Long`. -/
noncomputable def fullLong (U : NormalMeasure Ω) {A : Type u} [LinearOrder A] (inc : Ω → A) (hi : StrictMono inc)
    (ini : ∀ a x, a < inc x → ∃ y, a = inc y) (C : A → A → Prop) : Long (full U) A where
  inc := inc
  inc_strict := hi
  initial := ini
  fn _ := univ
  comp _ _ := trivial
  inc_fn _ := trivial
  back := by
    classical
    intro n f _
    obtain ⟨x0⟩ := Filter.nonempty_of_neBot (U.U : Filter Ω)
    refine ⟨fun s => if h : ∃ x, f s = inc x then h.choose else x0, trivial, fun s x e => ?_⟩
    have h : ∃ x, f s = inc x := ⟨x, e⟩
    simp only [dif_pos h]
    exact hi.injective (h.choose_spec.symm.trans e)
  C := C
  define _ _ _ := trivial
  witness := by
    classical
    intro n k φ g _
    obtain ⟨x0⟩ := Filter.nonempty_of_neBot (U.U : Filter Ω)
    let T (s : Fin n → Ω) (a : A) : Prop :=
      Sat C (fun b => {x | C (inc x) b} ∈ (full U).D) φ (Fin.snoc (fun i => g i s) a)
    refine ⟨fun s => if h : ∃ a, T s a then h.choose else inc x0, trivial, fun s a h => ?_⟩
    have h : ∃ a, T s a := ⟨a, h⟩
    simp only [dif_pos h]
    exact h.choose_spec

/-- Every rule φ occurs: over every order A = Ω + B that is well-ordered there is a C that obeys φ, with the
largeness that C itself gives. -/
theorem every_rule (U : NormalMeasure Ω) {A : Type u} [LinearOrder A] [WellFoundedLT A] (inc : Ω → A)
    (hi : StrictMono inc) (ini : ∀ a x, a < inc x → ∃ y, a = inc y) (φ : Lset.BoundedFormula Empty 1) :
    ∃ L : Long (full U) A, Obeys L.C L.P φ := by
  let N : Set (Set Ordinal.{u}) := {X | {x | place (inc x) ∈ X} ∈ (full U).D}
  let C : A → A → Prop := fun a b => place a ∈ hier φ N (place b)
  refine ⟨fullLong U inc hi ini C, fun b a => ?_⟩
  change place a ∈ hier φ N (place b) ↔ _
  rw [hier_eq]
  have sw (h : a < b) := sat_iso (belowIso b) (C := fun x y => C x.1 y.1) (P := fun x => (fullLong U inc hi ini C).P x.1)
    (C' := fun x y => x.1 ∈ hier φ N y.1) (P' := fun x => hier φ N x.1 ∈ N) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
    1 φ fun _ => ⟨a, h⟩
  exact ⟨fun ⟨h, s⟩ => ⟨place_lt.mp h, (sw _).mpr s⟩, fun ⟨h, s⟩ => ⟨place_lt.mpr h, (sw h).mp s⟩⟩

/-- So all hypotheses of `Long.initial_part` hold for every rule φ and all A = Ω + …, B = Λ + …, if there are normal
measures on all sets of Ω and of Λ. -/
theorem full_initial {Λ : Type u} [LinearOrder Λ] (U : NormalMeasure Ω) (V : NormalMeasure Λ) {A B : Type u} [LinearOrder A]
    [WellFoundedLT A] [LinearOrder B] [WellFoundedLT B] (φ : Lset.BoundedFormula Empty 1)
    (L : Long (full U) A) (K : Long (full V) B) (o : Obeys L.C L.P φ) (o' : Obeys K.C K.P φ) {θ : Cardinal.{u}}
    (r : θ.IsRegular) (h : ℵ₀ < θ) (f : (full U).size < θ) (g : (full V).size < θ) :
    ∃ (_ : WellFoundedLT (L.Iter (Stage θ))) (_ : WellFoundedLT (K.Iter (Stage θ))),
      (∀ q : L.Iter (Stage θ), place '' {p | L.C' p q} = hier φ (clubs θ) (place q)) ∧
      ∀ q : K.Iter (Stage θ), place '' {p | K.C' p q} = hier φ (clubs θ) (place q) := by
  have w := L.wellFounded (I := Stage θ) (full_common U)
  have w' := K.wellFounded (I := Stage θ) (full_common V)
  exact ⟨w, w', L.iter_level r h f o, K.iter_level r h g o'⟩

/-- `define` and `witness` in general: the values of the functions without variables satisfy the same formulas
as A (the iterate along the empty order, by `los`); so A has an elementary part of at most `size` many elements. -/
theorem hull {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Long M A) (n : ℕ)
    (φ : Lset.BoundedFormula Empty n) (v : Fin n → L.Iter PEmpty.{u+1}) :
    Sat L.C' L.P' φ v ↔ L.Holds φ fun k => L.nm (v k) (fun x => x.elim) := by
  rw [L.los]
  constructor
  · intro h
    obtain ⟨s, m⟩ := M.ae_ne h
    rwa [Subsingleton.elim s (fun x => x.elim)] at m
  · intro h
    exact ae_of_forall _ fun s => by rwa [Subsingleton.elim s (fun x => x.elim)]

/-- `define` is about the measure as a predicate too: a subset of Ω that is defined with quantifiers over all large
sets of A has to be a relation of M. An example is the union of the large sets. -/
theorem predicate {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Long M A) (φ : Lset.BoundedFormula Empty 1) :
    {s : Fin 1 → Ω | L.Holds φ fun _ => L.inc (s 0)} ∈ M.rel 1 :=
  L.define φ (g := fun _ s => L.inc (s 0)) fun _ => L.inc_fn (M.coord 0)

theorem predicate_union {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Long M A) :
    {s : Fin 1 → Ω | ∃ b, L.P b ∧ L.C (L.inc (s 0)) b} ∈ M.rel 1 := by
  convert predicate L (.ex (bigF 1 ⊓ memF 0 1)) using 1
  ext s
  simp only [Long.Holds, sat_ex, sat_inf, sat_big, sat_mem]
  exact Iff.rfl

/-- The rule "nothing" is a rule: all sets are empty, and `initial_part` compares two order types. -/
theorem empty_rule (N : Set (Set Ordinal.{u})) (b : Ordinal.{u}) : hier .falsum N b = ∅ := by
  ext a; rw [hier_eq]; exact ⟨fun ⟨_, h⟩ => h.elim, fun h => h.elim⟩

/-- The rule "all": the set with the number b is b. -/
theorem all_rule (N : Set (Set Ordinal.{u})) (b : Ordinal.{u}) :
    hier (.imp .falsum .falsum) N b = Iio b := by
  ext a; rw [hier_eq]; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, id⟩⟩

end LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart
#print axioms fullLong
#print axioms every_rule
#print axioms hull
#print axioms full_initial
#print axioms predicate_union
