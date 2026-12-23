import LogicUnity.CrossRepo.DotWitnessReverseOneRoof

namespace LogicUnity.CrossRepo.DotWitnessReverseMixedSquare

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RoadWitnessRigid (same_residue)
open RealizeTapeRecognition RealizeCompletion RealizeQiCompletion RealizeTapePointwise
open DotWitnessReverseRoofDuel DotWitnessReverseMiddleDuel DotWitnessReverseOneRoof

def Pair (N a b : ℕ) (w : LTerm) : Prop :=
  sigN N w = a ∧ actN N w a = b

def MixedSquare (N a b : ℕ) : Prop :=
  ∀ x y : LTerm, Pair N a b x → Pair N a b y →
    ∃ z : LTerm, Pair N a b z ∧ evalL N (.dot z z) = evalL N (.dot x y)

private theorem private_bounds {a b r p N : ℕ} (A : a < b) (B : b < r)
    (R : r < p) (P : p < N) : ∀ i ∈ [a,b,r,p], i < N := by
  intro i I
  simp at I
  rcases I with rfl|rfl|rfl|rfl <;> omega

private theorem readOrbit {r p N : ℕ}
    (B : ∀ i ∈ [4,256,r,p], i < N) (O : Orbit r p) :
    ∃ w, Pair N 4 256 w ∧ actN N w 256 = r ∧ actN N w r = p := by
  obtain ⟨w,C,A⟩ := (witness_at B 1).mp O
  exact ⟨w, ⟨C.2, A 0 (by change 1 < 4; decide)⟩, A 1 (by change 2 < 4; decide), A 2 (by change 3 < 4; decide)⟩

private theorem writeOrbit {r p N : ℕ} {w : LTerm} (B : ∀ i ∈ [4,256,r,p], i < N)
    (C : Pair N 4 256 w) (R : actN N w 256 = r) (P : actN N w r = p) : Orbit r p := by
  refine (witness_at B 1).mpr ⟨w,⟨by change 0 < 4; decide,C.1⟩,?_⟩
  intro i I
  change i+1 < 4 at I
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact C.2
  · exact R
  · exact P

private theorem ordered {r p : ℕ} (O : Orbit r p) : 256 < r ∧ r < p := by
  let N := r+p+300
  have B : ∀ i ∈ [4,256,r,p], i < N := by
    intro i I
    simp at I
    rcases I with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  obtain ⟨w,C,R,P⟩ := readOrbit B O
  have A := actN_strict_active (a := w) (show 4<256 by decide)
    (C.2.symm ▸ B 256 (by simp))
  rw [C.2,R] at A
  have D := actN_strict_active (a := w) A (R.symm ▸ B r (by simp))
  rw [R,P] at D
  exact ⟨A,D⟩

theorem interchange {r p s q : ℕ} (G : Orbit r p) (S : Orbit s q) (L : s < r)
    (Square : MixedSquare (p+1) 4 256) :
    ∃ u < p, Orbit r u := by
  obtain ⟨GR,GP⟩ := ordered G
  obtain ⟨SR,SP⟩ := ordered S
  let N := p+1
  let T := r+p+s+q+300
  have NT : N ≤ T := by dsimp [N,T]; omega
  obtain ⟨x,XC,XR,XP⟩ := readOrbit (private_bounds (by decide) GR GP (Nat.lt_succ_self p)) G
  obtain ⟨y,YC,YR,_⟩ := readOrbit (private_bounds (by decide) SR SP
    (show q < T by dsimp [T]; omega)) S
  have YCN : Pair N 4 256 y := by
    constructor
    · rw [sigN_project NT,YC.1,min_eq_right (by dsimp [N]; omega)]
    · rw [actN_project NT,YC.2,min_eq_right (by dsimp [N]; omega)]
  have YSN : actN N y 256 = s := by rw [actN_project NT,YR,min_eq_right (by dsimp [N]; omega)]
  let u := actN N x s
  have RU : r < u := by
    have B := actN_strict_active (a := x) SR (XR.symm ▸ (show r < N by dsimp [N]; omega))
    exact XR ▸ B
  have UP : u < p := by
    have B := actN_strict_active (a := x) L
      ((actN_mono N x L.le).trans_lt (XP.symm ▸ Nat.lt_succ_self p))
    exact XP ▸ B
  have E := actN_app N x y 4
  have E' := actN_app N x y 256
  rw [XC.2,YCN.2,XR] at E
  rw [XR,YSN] at E'
  obtain ⟨z,ZC,ZE⟩ := Square x y XC YCN
  have Z := (same_residue ZE).2
  have Z1 := actN_app N z z 4
  rw [ZC.2,Z 256,E] at Z1
  have Z2 := actN_app N z z 256
  rw [←Z1,Z r,E'] at Z2
  exact ⟨u,UP,writeOrbit (private_bounds (by decide) GR RU (UP.trans (Nat.lt_succ_self p)))
    ZC Z1.symm Z2.symm⟩

/-- A square-saturation test at only the first feasible fourth point suffices
to synchronize the minima of third and fourth coordinates. -/
theorem minimizes_third_of_minimizes_fourth {r p : ℕ} (G : Orbit r p)
    (Min : ∀ s q, Orbit s q → p ≤ q)
    (Square : MixedSquare (p+1) 4 256) :
    ∀ s q, Orbit s q → r ≤ s := by
  intro s q S
  by_contra! L
  obtain ⟨u,U,W⟩ := interchange G S L Square
  exact (Nat.not_lt_of_ge (Min r u W)) U

/-- Every admitted roof on this face has an actual orbit completing it. -/
theorem admitted_has_orbit {p : ℕ} (X : Admitted middle (At p)) : ∃ r, Orbit r p := by
  let N := p+265
  have PS : 256 < p :=
    (List.pairwise_append.mp X.sorted).2.2 256 (by simp [is]) p (by simp)
  have B : ∀ i ∈ [0,1,4,256,p], i < N := by
    intro i I
    simp at I
    rcases I with rfl|rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  have Row := X.rows ([0,1,3,4,5],2) (by decide)
  change (witness [0,1,4,256,p] 2).isSome = true at Row
  obtain ⟨f,C,A⟩ := (witness_at B 2).mp Row
  have F0 : actN N f 0 = 4 := A 0 (by change 2 < 5; decide)
  have F1 : actN N f 1 = 256 := A 1 (by change 3 < 5; decide)
  have F4 : actN N f 4 = p := A 2 (by change 4 < 5; decide)
  let r := actN N f 2
  have BR : 256 < r := F1.symm.trans_lt
    (actN_strict_active (a := f) (show 1<2 by decide) (F1.symm ▸ B 256 (by simp)))
  have RP : r < p := (actN_strict_active (a := f) (show 2<4 by decide)
    ((actN_mono N f (show 2≤4 by decide)).trans_lt (F4.symm ▸ B p (by simp)))).trans_eq F4
  obtain ⟨_,j0,j1,j2,_⟩ := RealizeTapePointwise.generator_small (show 9 ≤ N by dsimp [N]; omega)
  obtain ⟨g,G0,G1,G2,G3⟩ := (RoadWitnessRigid.middle_replies
    (show 1≤N by dsimp [N]; omega) j0 j1 j2).mp
      ⟨f,RoadWitnessRigid.row_five.mpr ⟨C.2,F0,F1,F4⟩,rfl⟩
  exact ⟨r,writeOrbit (private_bounds (by decide) BR RP (B p (by simp))) ⟨G0,G1⟩ G2 G3⟩

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

/-- Conditional reverse-projection payoff on the exact locked face:
if the first fourth point has mixed-square closure, one completion
at the first old roof dominates all completions on this face. -/
theorem first_roof_dominates (H : Leveled) {p q : ℕ} {us : List ℕ}
    (Min : ∀ t, Admitted middle (At t) → p ≤ t)
    (X : Admitted middle (At p)) (Square : MixedSquare (p+1) 4 256)
    (Y : Admitted middle (At q)) (G : Middle.step.Feasible H (At q) us) :
    ∃ r, Middle.step.Feasible H (At p) [r] ∧
      splice middle 3 (At p) [r] ⊑ splice middle 3 (At q) us := by
  obtain ⟨r,O⟩ := admitted_has_orbit X
  have T := minimizes_third_of_minimizes_fourth O
    (fun _ _ W => Min _ (orbit_admits_face X W)) Square
  have F := (finite_test H X).mpr O
  refine ⟨r,F,best_reply_at_first_roof_dominates Middle.step Min ⟨X,F⟩ ?_ Middle.one Y G⟩
  intro q' s B
  exact T s q' ((finite_test H B.1).mp B.2)

#print axioms admitted_has_orbit
#print axioms first_roof_dominates
#print axioms interchange
#print axioms minimizes_third_of_minimizes_fourth

end LogicUnity.CrossRepo.DotWitnessReverseMixedSquare
