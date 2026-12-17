import LogicUnity.CrossRepo.SubtleOmegaTypes
import LogicUnity.CrossRepo.ReflectionCompletion

/-! The largest image system.

`SubtleReflection.Act` is the largest system that asks for reflection only.  Here the
image axiom (completion) is added.  A request at a list with top `c` produces lists with
smaller tops (the intermediate lists) and one list with the same top `c` (the last list),
which makes its own requests.  So the definition is by recursion on the top, and at each
top a greatest fixed point (`OrderHom.gfp`) of the operator `Φ`: shape, reflection with
respect to the facts of smaller top, the pointer clause, and answers to every request
whose last list is again in the set.

`imageSystem : ImageSys Ω`, with no seed.  `coinduct`: a set of lists with top `c` that
satisfies the clauses with respect to itself consists of facts. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ReflectionCertificates

variable {Ω : Type*} [LinearOrder Ω]

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-- Shape, reflection and the pointer clause of a list with top `c`, relative to `Low`. -/
def Basic (Low : Data Ω) (c : Ω) (zs : List Ω) (l : ℕ) : Prop :=
  Shape zs l ∧ Refl Low zs.dropLast c l ∧
    (l = 3 → zs.length = 6 → Shape (zs.drop 3) 1 ∧ Refl Low (zs.drop 3).dropLast c 1)

/-- The `k`-th intermediate list of a completion request. -/
def kList (xs us ys : List Ω) (l k : ℕ) : List Ω :=
  xs.take l ++ us.take (k + 1) ++ (xs.drop l).dropLast ++ ys.take (k + 1)

/-- The last list of a completion request. -/
def fList (xs us ys : List Ω) (l : ℕ) : List Ω :=
  xs.take l ++ us ++ (xs.drop l).dropLast ++ ys ++ xs.drop (2 * l)

def ReqAt (xs : List Ω) (l : ℕ) (us : List Ω) : Prop :=
  us ≠ [] ∧ us.Pairwise (· < ·) ∧ ∀ u ∈ us, (∀ x ∈ xs.take l, x < u) ∧ (∀ x ∈ xs.drop l, u < x)

/-- `ys` answers `us`: placed correctly, every intermediate list a fact of `Low`. -/
def Answer (Low : Data Ω) (xs : List Ω) (l : ℕ) (us ys : List Ω) : Prop :=
  ys.length = us.length ∧ ys.Pairwise (· < ·) ∧
    (∀ y ∈ ys, (∀ x ∈ xs.dropLast, x < y) ∧ (∀ x ∈ xs.drop (2 * l), y < x)) ∧
    ∀ k, k < us.length → Low (kList xs us ys l k) (l + k + 1)

def Suitable (xs : List Ω) (l : ℕ) : Prop := xs.length = 2 * l + 1 ∧ 2 ≤ l

/-- The operator at the top `c`. -/
def Φ (Low : Data Ω) (c : Ω) : Set (List Ω × ℕ) →o Set (List Ω × ℕ) where
  toFun X := {q | q.1.getLast? = some c ∧ Basic Low c q.1 q.2 ∧
    (Suitable q.1 q.2 → ∀ us, ReqAt q.1 q.2 us → ∃ ys, Answer Low q.1 q.2 us ys ∧
      (fList q.1 us ys q.2, q.2 + us.length) ∈ X)}
  monotone' := by
    intro X Y h q ⟨a, b, c'⟩
    exact ⟨a, b, fun s us r => (c' s us r).imp fun ys ⟨h1, h2⟩ => ⟨h1, h h2⟩⟩

variable [WellFoundedLT Ω]

def older (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => ∃ d, xs.getLast? = some d ∧ ∃ h : d < c, prev d h xs l

def step (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => (xs, l) ∈ OrderHom.gfp (Φ (older c prev) c)

noncomputable def atTop (c : Ω) : Data Ω := wellFounded_lt.fix step c

/-- The facts of the largest image system. -/
def Fact (zs : List Ω) (l : ℕ) : Prop := ∃ c, zs.getLast? = some c ∧ atTop c zs l

theorem atTop_eq (c : Ω) : atTop c = step c (fun d _ => atTop d) :=
  wellFounded_lt.fix_eq _ _

theorem older_eq (c : Ω) : older c (fun d _ => atTop d) = BelowR Fact c := by
  funext ys m
  apply propext
  constructor
  · rintro ⟨d, e, lt, f⟩
    exact ⟨⟨d, e, f⟩, fun d' e' => by rw [e] at e'; cases e'; exact lt⟩
  · rintro ⟨⟨d, e, f⟩, lt⟩
    exact ⟨d, e, lt d e, f⟩

theorem fact_iff {zs : List Ω} {c : Ω} {l : ℕ} (e : zs.getLast? = some c) :
    Fact zs l ↔ (zs, l) ∈ OrderHom.gfp (Φ (BelowR Fact c) c) := by
  have : Fact zs l ↔ atTop c zs l :=
    ⟨fun ⟨d, e', f⟩ => by rw [e] at e'; cases e'; exact f, fun f => ⟨c, e, f⟩⟩
  rw [this, atTop_eq, step, older_eq]

theorem fact_shape {zs : List Ω} {l : ℕ} (f : Fact zs l) : Shape zs l := by
  obtain ⟨c, e, _⟩ := id f
  have g := (fact_iff e).1 f
  rw [← OrderHom.map_gfp] at g
  exact g.2.1.1

/-- The clauses of a fact. -/
theorem fact_unfold {zs : List Ω} {c : Ω} {l : ℕ} (e : zs.getLast? = some c) (f : Fact zs l) :
    Basic (BelowR Fact c) c zs l ∧
      (Suitable zs l → ∀ us, ReqAt zs l us → ∃ ys, Answer (BelowR Fact c) zs l us ys ∧
        Fact (fList zs us ys l) (l + us.length)) := by
  have g := (fact_iff e).1 f
  rw [← OrderHom.map_gfp] at g
  obtain ⟨_, b, im⟩ := g
  refine ⟨b, fun s us r => ?_⟩
  obtain ⟨ys, a, m⟩ := im s us r
  refine ⟨ys, a, ?_⟩
  have m' := m
  rw [← OrderHom.map_gfp] at m'
  exact (fact_iff m'.1).2 m

/-- **Coinduction.** -/
theorem coinduct (c : Ω) (G : Set (List Ω × ℕ)) (h : G ≤ Φ (BelowR Fact c) c G) :
    ∀ q ∈ G, Fact q.1 q.2 := by
  intro q hq
  have top := (h hq).1
  exact (fact_iff top).2 (OrderHom.le_gfp _ h hq)

/-- A list that is not suitable is a fact as soon as its basic clauses hold. -/
theorem fact_of_basic {zs : List Ω} {c : Ω} {l : ℕ} (e : zs.getLast? = some c)
    (b : Basic (BelowR Fact c) c zs l) (ns : ¬ Suitable zs l) : Fact zs l := by
  apply coinduct c {(zs, l)} _ (zs, l) rfl
  rintro q rfl
  exact ⟨e, b, fun s => absurd s ns⟩

theorem below_map {c : Ω} {h : Ω → Ω} {F : Finset Ω} (lt : ∀ y ∈ F, y < c)
    (keep : ∀ ys m, BelowR Fact c ys m → (∀ y ∈ ys, y ∈ F) → BelowR Fact c (ys.map h) m)
    (ys : List Ω) (m : ℕ) (f : Fact ys m) (inF : ∀ y ∈ ys, y ∈ F) : Fact (ys.map h) m :=
  (keep ys m ⟨f, fun d e => lt d (inF d (List.mem_of_getLast? e))⟩ inF).1

/-- The largest image system, as a system of facts. -/
noncomputable def system (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] : Sys Ω where
  Fact := Fact
  reflect := by
    intro xs top l f F lt
    have e : (xs ++ [top]).getLast? = some top := by simp
    obtain ⟨h, hm, fix, pin, keep⟩ := (fact_unfold e f).1.2.1 F lt
    rw [List.dropLast_concat] at fix pin
    exact ⟨h, hm, fix, pin, below_map lt keep⟩
  pointer := by
    intro x0 x1 x2 a b c _ f
    have g := (fact_unfold (by rfl : [x0, x1, x2, a, b, c].getLast? = some c) f).1.2.2 rfl rfl
    apply fact_of_basic (c := c) (by rfl) ⟨g.1, g.2, by omega⟩
    rintro ⟨-, h⟩
    omega

/-- **The largest image system is an image system.** -/
noncomputable def imageSystem (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] : ImageSys Ω where
  toSys := system Ω
  image := by
    intro xs l us f len l2 une upw gap
    have ne : xs ≠ [] := by intro h; simp [h] at len
    have e := List.getLast?_eq_some_getLast ne
    obtain ⟨ys, ⟨a1, a2, a3, a4⟩, fin⟩ :=
      (fact_unfold e f).2 ⟨len, l2⟩ us ⟨une, upw, gap⟩
    exact ⟨ys, a1, a2, a3, fun k hk => (a4 k hk).1, fin⟩

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.imageSystem
#print axioms LogicUnity.CrossRepo.SubtleOmega.coinduct
