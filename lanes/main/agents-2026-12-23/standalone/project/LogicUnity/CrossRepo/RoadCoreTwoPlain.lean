-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlain; whole file.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadStrengthPlain
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Lex
import Mathlib.Computability.RE

/-!
# The core of R₂ with addition from Carlson's generating rules: definitions and statements from the ground up

This file imports `RoadStrengthPlain`, through it `RoadOrderThreePlain` (≤ₖ, the core), and mathlib. It has definitions and statements only, no proofs.
All statements at the end are proved, without hypotheses, in `RoadCoreTwoPlainProof` (`coreTwo`). A reader who wants to know what is claimed has to read sections 1 and 3 of
`RoadOrderThreePlain`, `HasType` in `RoadStrengthPlain`, and this file.

Carlson (*Patterns of resemblance of order 2*, 2009) starts from a chain of k points, each ≤₂ each later one, and adds points by generating rules. The rules reflect a finite set of
points: a copy of it is put directly below a point d. The order C_k^∞ consists of everything that arises in this way. Statements: each C_k^∞ is a well-order, it is isomorphic to an
initial segment of the core of R₂⁺, and the core is the union of these segments.
-/

namespace LogicUnity.CoreTwo

open Ordinal LogicUnity.OrderThree LogicUnity.Strength

set_option autoImplicit false

/-! ## 1. Stages

The points stand for additively indecomposable ordinals. Their names are rational numbers, and the order of the points is the order of the names; nothing else about the names matters.
A sum of points is written as the list of its terms, which do not increase; so sums are compared lexicographically, with `<` of lists. -/

/-- l is a sum of members of X. -/
def IsSum (X : Set ℚ) (l : List ℚ) : Prop := (∀ x ∈ l, x ∈ X) ∧ l.Pairwise (· ≥ ·)

/-- A stage: its points; the relation x <₁ l between points and later sums; the relation x <₂ y between points; the sets of points of the stages before, and of this one. -/
structure Stage where
  pts : Set ℚ
  r1 : ℚ → List ℚ → Prop
  r2 : ℚ → ℚ → Prop
  old : Set (Set ℚ)

/-- The start: points 0 < 1 < … < k − 1, each <₂ each later one, and x <₁ l exactly if x < l ≤ y for some later point y. -/
def start (k : ℕ) : Stage where
  pts := {x | ∃ i < k, x = (i : ℚ)}
  r1 x l := IsSum {x | ∃ i < k, x = (i : ℚ)} l ∧ [x] < l ∧ ∃ i j : ℕ, i < j ∧ j < k ∧ x = i ∧ l ≤ [(j : ℚ)]
  r2 x y := ∃ i j : ℕ, i < j ∧ j < k ∧ x = i ∧ y = j
  old := {{x | ∃ i < k, x = (i : ℚ)}}

/-! ## 2. The rules

A rule copies a finite set G of points below d. F is a finite set of points below d and below G which stay where they are, T a finite set of sums of members of F and G. The copy has the
relations that G has: <₂ inside G, <₂ from F to G, and <₁ from G to T and to G. -/

/-- x <₂ g by way of a member of F. -/
def Stage.Via (S : Stage) (F : Finset ℚ) (x g : ℚ) : Prop := ∃ y ∈ F, (x = y ∨ S.r2 x y) ∧ S.r2 y g

/-- **The three rules.** `Allowed S d G F T μ`: at stage S a copy of G over F, T may be put directly below d; μ is the set of those points of G whose copies are made <₁ d.
* down₁: if d <₁ b, sets in [d, b) are reflected below d.
* down₂: if d <₂ b, too, and the points g <₁ b get copies <₁ d. F has to contain enough points: whatever is <₂ d and <₂ g is so by way of F.
* up₂: if a <₂ d, and at an earlier stage, with the set M of points, a was there, then a set that was put directly below a since then is reflected below d. -/
inductive Allowed (S : Stage) (d : ℚ) (G F : Finset ℚ) (T : Finset (List ℚ)) : Set ℚ → Prop
  | down₁ (b : List ℚ) : S.r1 d b → (∀ g ∈ G, d ≤ g ∧ [g] < b) → (∀ t ∈ T, t < b) → (∀ x ∈ F, x < d) → Allowed S d G F T ∅
  | down₂ (b : ℚ) : S.r2 d b → (∀ g ∈ G, d ≤ g ∧ g < b) → (∀ x ∈ F, x < d) →
      (∀ x, ∀ g ∈ G, S.r2 x d → S.r2 x g → S.Via F x g) → Allowed S d G F T {g | g ∈ G ∧ S.r1 g [b]}
  | up₂ (M : Set ℚ) (a : ℚ) : M ∈ S.old → a ∈ M → S.r2 a d → (∀ g ∈ G, g < a ∧ ∀ z ∈ M, z < a → z < g) → (∀ x ∈ F, x ∈ M ∧ x < a) → Allowed S d G F T ∅

/-- G and F are sets of points of S, and T is a set of sums of members of F and G. -/
def Fits (S : Stage) (G F : Finset ℚ) (T : Finset (List ℚ)) : Prop := (∀ g ∈ G, g ∈ S.pts) ∧ (∀ x ∈ F, x ∈ S.pts) ∧ ∀ t ∈ T, IsSum {x | x ∈ F ∨ x ∈ G} t

/-- **S' arises from S when the copy c of G is put directly below d.** The new relations are the least ones that contain those of S, those of the copy, and c(g) <₁ d
for g in μ, and are closed under: x <₂ y <₂ z gives x <₂ z; x <₁ d <₁ u gives x <₁ u; x < l ≤ u and x <₁ u give x <₁ l. -/
structure Copy (S S' : Stage) (d : ℚ) (G F : Finset ℚ) (T : Finset (List ℚ)) (μ : Set ℚ) (c : ℚ → ℚ) : Prop where
  fix : ∀ x ∈ F, c x = x
  mono : ∀ g ∈ G, ∀ h ∈ G, g < h → c g < c h
  place : ∀ g ∈ G, c g < d ∧ ∀ x ∈ S.pts, x < d → x < c g
  pts : S'.pts = S.pts ∪ c '' G
  old : S'.old = insert S'.pts S.old
  r2 : ∀ x y, S'.r2 x y ↔ S.r2 x y ∨ (∃ g ∈ G, y = c g ∧ S.Via F x g) ∨ ∃ g ∈ G, ∃ h ∈ G, x = c g ∧ y = c h ∧ S.r2 g h
  r1 : ∀ x l, S'.r1 x l ↔ IsSum S'.pts l ∧ [x] < l ∧ ∃ u, l ≤ u ∧ (S.r1 x u ∨ ∃ g ∈ G, x = c g ∧
    ((∃ t, (t ∈ T ∨ ∃ h ∈ G, t = [h]) ∧ S.r1 g t ∧ u = t.map c) ∨ (g ∈ μ ∧ (u = [d] ∨ S.r1 d u))))

/-- One step by a rule, with the given data. -/
def Step (S S' : Stage) (d : ℚ) (G F : Finset ℚ) (T : Finset (List ℚ)) (μ : Set ℚ) : Prop := Fits S G F T ∧ Allowed S d G F T μ ∧ ∃ c, Copy S S' d G F T μ c

/-! ## 3. The orders C_k^∞ -/

/-- **A generation from the chain of k points**: a sequence of stages, each one equal to the one before or a step from it, in which every step that is allowed at some time is carried out
at that time or later. -/
structure Generation (k : ℕ) (s : ℕ → Stage) : Prop where
  start : s 0 = start k
  step : ∀ n, s (n + 1) = s n ∨ ∃ d G F T μ, Step (s n) (s (n + 1)) d G F T μ
  all : ∀ n d G F T μ, Fits (s n) G F T → Allowed (s n) d G F T μ → ∃ m ≥ n, Step (s m) (s (m + 1)) d G F T μ

/-- **C_k^∞**: the sums of all points that arise. It is ordered by `<` of lists, the lexicographic order. -/
def Sums (s : ℕ → Stage) : Type := {l : List ℚ // IsSum (⋃ n, (s n).pts) l}

def Lt (s : ℕ → Stage) (l l' : Sums s) : Prop := l.1 < l'.1

/-! ## 4. A program for the stages

A stage as finite data: lists of the points, of pairs (x, t) with x <₁ t from which <₁ results, of the pairs of <₂, and of the earlier sets. -/

structure Data where
  pts : List ℚ
  g1 : List (ℚ × List ℚ)
  g2 : List (ℚ × ℚ)
  old : List (List ℚ)

/-- x <₁ l. -/
def Data.R1 (D : Data) (x : ℚ) (l : List ℚ) : Prop := (∀ y ∈ l, y ∈ D.pts) ∧ l.Pairwise (· ≥ ·) ∧ [x] < l ∧ ∃ p ∈ D.g1, p.1 = x ∧ l ≤ p.2

/-- The stage given by the data. -/
def Data.toStage (D : Data) : Stage := ⟨{x | x ∈ D.pts}, D.R1, fun x y => (x, y) ∈ D.g2, {M | ∃ m ∈ D.old, M = {x | x ∈ m}}⟩

/-- An instruction: the number of a rule, the data d, G, F, T of the step, and b, a from the rule (for up₂, b is M; for down₂, a is b). -/
structure Instr where
  rule : ℕ
  d : ℚ
  G : List ℚ
  F : List ℚ
  T : List (List ℚ)
  b : List ℚ
  a : ℚ

/-- x <₂ g by way of a member of F. -/
def Data.Via (D : Data) (F : List ℚ) (x g : ℚ) : Prop := ∃ y ∈ F, (x = y ∨ (x, y) ∈ D.g2) ∧ (y, g) ∈ D.g2

/-- G, F, T are as in `Fits`, and G is given in increasing order. -/
def Data.Fits (D : Data) (i : Instr) : Prop :=
  (∀ g ∈ i.G, g ∈ D.pts) ∧ (∀ x ∈ i.F, x ∈ D.pts) ∧ (∀ t ∈ i.T, (∀ x ∈ t, x ∈ i.F ∨ x ∈ i.G) ∧ t.Pairwise (· ≥ ·)) ∧ i.G.Pairwise (· < ·)

/-- The rule allows the instruction; 0, 1, 2 are down₁, down₂, up₂. -/
def Data.Rule (D : Data) (i : Instr) : Prop := match i.rule with
  | 0 => D.R1 i.d i.b ∧ (∀ g ∈ i.G, i.d ≤ g ∧ [g] < i.b) ∧ (∀ t ∈ i.T, t < i.b) ∧ ∀ x ∈ i.F, x < i.d
  | 1 => (i.d, i.a) ∈ D.g2 ∧ (∀ g ∈ i.G, i.d ≤ g ∧ g < i.a) ∧ (∀ x ∈ i.F, x < i.d) ∧ ∀ x ∈ D.pts, ∀ g ∈ i.G, (x, i.d) ∈ D.g2 ∧ (x, g) ∈ D.g2 → D.Via i.F x g
  | 2 => i.b ∈ D.old ∧ i.a ∈ i.b ∧ (i.a, i.d) ∈ D.g2 ∧ (∀ g ∈ i.G, g < i.a ∧ ∀ z ∈ i.b, z < i.a → z < g) ∧ ∀ x ∈ i.F, x ∈ i.b ∧ x < i.a
  | _ => False

/-- The instruction can be carried out. This is a finite search. -/
def Data.Can (D : Data) (i : Instr) : Prop := D.Fits i ∧ D.Rule i

/-- The largest point below d, but at least d − 1. -/
def Data.low (D : Data) (d : ℚ) : ℚ := (D.pts.filter (· < d)).foldr max (d - 1)

/-- The names of the copies: the j-th point of G goes to the j-th midpoint on the way from `low` to d. -/
def Data.place (D : Data) (i : Instr) (x : ℚ) : ℚ := if x ∈ i.G then (fun y => (y + i.d) / 2)^[i.G.idxOf x + 1] (D.low i.d) else x

instance (D : Data) (x : ℚ) (l : List ℚ) : Decidable (D.R1 x l) := by unfold Data.R1; infer_instance
instance (D : Data) (F : List ℚ) (x g : ℚ) : Decidable (D.Via F x g) := by unfold Data.Via; infer_instance
instance (D : Data) (i : Instr) : Decidable (D.Fits i) := by unfold Data.Fits; infer_instance
instance (D : Data) (i : Instr) : Decidable (D.Rule i) := by unfold Data.Rule; split <;> infer_instance
instance (D : Data) (i : Instr) : Decidable (D.Can i) := by unfold Data.Can; infer_instance

/-- The data after the step. -/
def Data.put (D : Data) (i : Instr) : Data :=
  let c := D.place i
  { pts := D.pts ++ i.G.map c
    g1 := D.g1 ++ (i.G.flatMap fun g => ((i.T ++ i.G.map fun h => [h]).filter fun t => D.R1 g t).map fun t => (c g, t.map c)) ++
      (i.G.filter fun g => i.rule = 1 ∧ D.R1 g [i.a]).flatMap fun g => (c g, [i.d]) :: (D.g1.filter fun p => p.1 = i.d).map fun p => (c g, p.2)
    g2 := D.g2 ++ (i.G.flatMap fun g => (D.pts.filter fun x => D.Via i.F x g).map fun x => (x, c g)) ++
      i.G.flatMap fun g => (i.G.filter fun h => (g, h) ∈ D.g2).map fun h => (c g, c h)
    old := (D.pts ++ i.G.map c) :: D.old }

/-- The chain of k points. -/
def Data.chain (k : ℕ) : Data :=
  let p := (List.range k).flatMap fun j : ℕ => (List.range j).map fun i : ℕ => ((i : ℚ), (j : ℚ))
  let z := (List.range k).map fun i : ℕ => (i : ℚ)
  ⟨z, p.map fun q => (q.1, [q.2]), p, [z]⟩

/-- **The program**, for a list e of instructions: carry out e(0), e(1), …, each one if it is possible at its time. -/
def prog (k : ℕ) (e : ℕ → Instr) : ℕ → Data
  | 0 => Data.chain k
  | n + 1 => if (prog k e n).Can (e n) then (prog k e n).put (e n) else prog k e n

/-! ## 5. The statements -/

/-- **The program gives a generation**, if each instruction occurs infinitely often in the list. Such lists exist. -/
def ProgramGenerates : Prop := (∀ (k : ℕ) (e : ℕ → Instr), (∀ i n, ∃ m ≥ n, e m = i) → Generation k fun n => (prog k e n).toStage) ∧
  ∃ e : ℕ → Instr, ∀ i n, ∃ m ≥ n, e m = i

/-- **Each C_k^∞ is well-ordered**: it has an order type, which is unique and depends only on k, not on the generation. -/
def WellOrdered : Prop := ∀ k, ∃! θ : Ord, ∀ s, Generation k s → HasType (Lt s) θ

/-- f is an isomorphism of C_k^∞ onto an initial segment of the core of R₂⁺. -/
structure IsInitial (s : ℕ → Stage) (f : Sums s → Ord) : Prop where
  mono : ∀ l l', Lt s l l' → f l < f l'
  mem : ∀ l, f l ∈ Core 2 true
  initial : ∀ l, ∀ x ∈ Core 2 true, x < f l → ∃ l', f l' = x

/-- **Each C_k^∞ is isomorphic to an initial segment of the core of R₂⁺**, by exactly one map. -/
def InitialSegments : Prop := ∀ k s, Generation k s → ∃! f, IsInitial s f

/-- **The core of R₂⁺ is the union of these segments**: they grow with k, and each point of the core lies in one of them. -/
def Union : Prop := (∀ k s s' f f', Generation k s → Generation (k + 1) s' → IsInitial s f → IsInitial s' f' → Set.range f ⊆ Set.range f') ∧
  ∀ x ∈ Core 2 true, ∃ k, ∀ s f, Generation k s → IsInitial s f → ∃ l, f l = x

/-- **The type of the core of R₂⁺ is the supremum of the types of the C_k^∞.** -/
def TypeIsSup : Prop := ∀ (s : ℕ → ℕ → Stage) (θ : ℕ → Ord) (κ : Ord), (∀ k, Generation k (s k)) → (∀ k, HasType (Lt (s k)) (θ k)) →
  HasType (fun x y : Core 2 true => x < y) κ → IsLUB (Set.range θ) κ

/-- **The orders C_k^∞ are computable, uniformly in k**: there is one decidable relation R(k, x, y) between natural numbers, computable in the sense of mathlib, such that
for each k it is a copy of C_k^∞ (with ≤) on the set {x | R(k, x, x)}, and holds only between members of this set. -/
def Recursive : Prop := ∃ R : ℕ → ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧ (∀ k x y, R k x y → R k x x ∧ R k y y) ∧
  ∀ k s, Generation k s → ∃ e : Sums s ≃ {x // R k x x}, ∀ l l', l.1 ≤ l'.1 ↔ R k (e l) (e l')

/-- **All statements of this file.** -/
def Results : Prop := ProgramGenerates ∧ WellOrdered ∧ InitialSegments ∧ Union ∧ TypeIsSup ∧ Recursive

end LogicUnity.CoreTwo
