import LogicUnity.CrossRepo.DotWitnessReverseMixedSquare

namespace LogicUnity.CrossRepo.DotWitnessReverseLockedExact

open LogicUnity.TrackA.Raw LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open RealizeTapeRecognition RealizeCompletion RealizeQiCompletion RoadmapFront
open DotWitnessReverseRoofDuel DotWitnessReverseMiddleDuel DotWitnessReverseOneRoof
open DotWitnessReverseMixedSquare (admitted_has_orbit Pair)
open RealizeTapePointwise (Triple triple_iff)
open RealizeFiniteOrbits (witness_at)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

def LockedR (H : Leveled) : Prop :=
  ∀ y ∈ front H (target middle 3), (∃ q, project middle 3 y = At q) →
    project middle 3 y ∈ front H middle

def JointMin : Prop :=
  ∃ r p, Orbit r p ∧ ∀ s q, Orbit s q → r≤s ∧ p≤q

/-- Reverse projection on this actual locked face is equivalent to
joint attainment of the two numerical minima. No restriction on which
solver or realizing word is selected. -/
theorem locked_iff (H : Leveled) {u : ℕ} (U : Admitted middle (At u)) :
    LockedR H ↔ JointMin := by
  constructor
  · intro D
    classical
    obtain ⟨s,O⟩ := admitted_has_orbit U
    let Roof : ∃ p, Admitted middle (At p) := ⟨u,U⟩
    let p := Nat.find Roof
    have P : Admitted middle (At p) := Nat.find_spec Roof
    have Least : ∀ q, Admitted middle (At q) → p≤q := fun _ h => Nat.find_min' Roof h
    let Reply : ∃ r, ∃ q, Orbit r q := ⟨s,u,O⟩
    let r := Nat.find Reply
    obtain ⟨q,Q⟩ := Nat.find_spec Reply
    have A := orbit_admits_face U Q
    have F := (finite_test H A).mpr Q
    have C := Middle.step.lift A F
    obtain ⟨y,Y,L⟩ := front_below H C
    have Adm := ((exact_front H).mp Y).1
    have ⟨Old,Tail⟩ := (Middle.step.compare Adm.length C.length).mp L
    rw [Middle.step.project_splice A.length] at Old
    rw [Middle.step.replies_splice _ F.len] at Tail
    obtain ⟨t,Z⟩ := lock A _ (Middle.step.projected H Adm) Old
    have E := D y Y ⟨t,Z⟩
    rw [Z] at E
    have PM : At p = At t := ((exact_front H).mp E).2 _ P
      (roof_compare is (Least _ (Z ▸ Middle.step.projected H Adm)))
    have B := Middle.step.observed H Adm
    rw [Z,←PM] at B
    have Lens := B.len.trans Middle.one
    obtain ⟨v,V⟩ := List.length_eq_one_iff.mp Lens
    rw [V] at B Tail
    have OrbitV := (finite_test H P).mp B
    have Low : v≤r := (List.forall₂_iff_get.mp Tail).2 0 (by simp) (by simp)
    have High : r≤v := Nat.find_min' Reply ⟨p,OrbitV⟩
    have I : r=v := le_antisymm High Low
    refine ⟨r,p,I.symm ▸ OrbitV,?_⟩
    intro a b AB
    exact ⟨Nat.find_min' Reply ⟨b,AB⟩,Least b (orbit_admits_face U AB)⟩
  · rintro ⟨r,p,O,M⟩ y Y ⟨q,Z⟩
    have X := orbit_admits_face U O
    have Min : ∀ t, Admitted middle (At t) → p≤t := by
      intro t T
      obtain ⟨s,S⟩ := admitted_has_orbit T
      exact (M s t S).2
    have F := (finite_test H X).mpr O
    have YA := (exact_front H).mp Y
    have T := Middle.step.projected H YA.1
    have G := Middle.step.observed H YA.1
    rw [Z] at T G
    have C := Middle.step.lift X F
    have cmp := best_reply_at_first_roof_dominates Middle.step Min ⟨X,F⟩
      (fun t u B => (M u t ((finite_test H B.1).mp B.2)).1) Middle.one T G
    have D : splice middle 3 (At p) [r] ⊑ y := by
      rw [Middle.step.compare C.length YA.1.length]
      rw [Middle.step.project_splice X.length,Middle.step.replies_splice _ F.len,Z]
      have B := (Middle.step.compare C.length (Middle.step.lift T G).length).mp cmp
      rwa [Middle.step.project_splice X.length,Middle.step.project_splice T.length,
        Middle.step.replies_splice _ F.len,Middle.step.replies_splice _ G.len] at B
    have E := congrArg (project middle 3) (YA.2 _ C D)
    rw [Middle.step.project_splice X.length] at E
    rw [←E]
    exact (exact_front H).mpr ⟨X, fun z A L => by
      obtain ⟨t,rfl⟩ := lock X z A L
      exact RealizeCompletion.antisymm L (roof_compare is (Min t A))⟩

/-- The comparison is decided at the cap of the first admitted roof.
A smaller third point on any later orbit is already visible here even
if its fourth point is saturated. -/
def CapMin (p : ℕ) : Prop :=
  ∃ g, Pair (p+1) 4 256 g ∧
    actN (p+1) g (actN (p+1) g 256) = p ∧
    ∀ z, Pair (p+1) 4 256 z → actN (p+1) g 256 ≤ actN (p+1) z 256

private theorem orbit_info {r p : ℕ} (O : Orbit r p) :
    256 < r ∧ r < p ∧ Triple 4 256 r := by
  let N := r+p+300
  have B : ∀ i ∈ [4,256,r,p], i < N := by
    intro i I
    simp at I
    rcases I with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  obtain ⟨w,C,A⟩ := (witness_at B 1).mp O
  have H0 : actN N w 4 = 256 := A 0 (by change 1<4; decide)
  have H1 : actN N w 256 = r := A 1 (by change 2<4; decide)
  have H2 : actN N w r = p := A 2 (by change 3<4; decide)
  have L := actN_strict_active (a:=w) (show 4<256 by decide) (H0.symm ▸ B 256 (by simp))
  rw [H0,H1] at L
  have K := actN_strict_active (a:=w) L (H1.symm ▸ B r (by simp))
  rw [H1,H2] at K
  exact ⟨L,K,(triple_iff (B 4 (by simp)) (B 256 (by simp)) (B r (by simp))).mpr ⟨w,C.2,H0,H1⟩⟩

private theorem list_cap {r p : ℕ} (L : 256<r) (R : r<p) :
    ∀ i ∈ [4,256,r,p], i < p+1 := by
  intro i I
  simp at I
  rcases I with rfl|rfl|rfl|rfl <;> omega

theorem one_cap_iff (H : Leveled) {p : ℕ} (P : Admitted middle (At p))
    (Min : ∀ q, Admitted middle (At q) → p≤q) : LockedR H ↔ CapMin p := by
  rw [locked_iff H P]
  constructor
  · rintro ⟨r,q,O,M⟩
    obtain ⟨s,O'⟩ := admitted_has_orbit P
    have Eq : q=p := le_antisymm (M s p O').2 (Min q (orbit_admits_face P O))
    subst q
    obtain ⟨L,R,_⟩ := orbit_info O
    obtain ⟨w,C,A⟩ := (witness_at (list_cap L R) 1).mp O
    have A0 : actN (p+1) w 4 = 256 := A 0 (by change 1<4; decide)
    have A1 : actN (p+1) w 256 = r := A 1 (by change 2<4; decide)
    have A2 : actN (p+1) w r = p := A 2 (by change 3<4; decide)
    refine ⟨w,⟨C.2,A0⟩,by rw [A1,A2],?_⟩
    intro z Z
    rw [A1]
    by_contra! B
    let s := actN (p+1) z 256
    have L' : 256 < s := Z.2.symm.trans_lt (actN_strict_active (a:=z)
      (show 4<256 by decide) (Z.2.symm ▸ (by omega : 256<p+1)))
    have T : Triple 4 256 s := (triple_iff (by omega) (by omega) (by omega)).mpr
      ⟨z,Z.1,Z.2,rfl⟩
    obtain ⟨t,_,T'⟩ := any_triple_above_roof H (u := p) L' T
    exact (Nat.not_lt_of_ge (M s t T').1) B
  · rintro ⟨g,G,O,M⟩
    let r := actN (p+1) g 256
    have Bp : 256 < p := (List.pairwise_append.mp P.sorted).2.2 256 (by simp [is]) p (by simp)
    have L : 256 < r := G.2.symm.trans_lt (actN_strict_active (a:=g)
      (show 4<256 by decide) (G.2.symm ▸ (by omega : 256<p+1)))
    have Rcap : r < p+1 := by
      apply lt_of_le_of_ne (sigN_le _ _)
      intro E
      change r = p+1 at E
      change actN (p+1) g r = p at O
      rw [E,actN_cap] at O
      omega
    have R : r < p := by
      have A := actN_strict_active (a:=g) L Rcap
      change r < actN (p+1) g r at A
      rwa [O] at A
    have A : Orbit r p := by
      refine (witness_at (list_cap L R) 1).mpr ⟨g,⟨by simp,G.1⟩,?_⟩
      intro i I
      change i+1<4 at I
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · exact G.2
      · rfl
      · exact O
    refine ⟨r,p,A,?_⟩
    intro s q S
    refine ⟨?_,Min _ (orbit_admits_face P S)⟩
    by_contra! B
    obtain ⟨_,_,T⟩ := orbit_info S
    obtain ⟨z,C,D,K⟩ := (triple_iff (N:=p+1) (by omega) (by omega) (by omega)).mp T
    have Other := M z ⟨C,D⟩
    exact (not_lt_of_ge (K ▸ Other)) B

#print axioms one_cap_iff

#print axioms locked_iff

end LogicUnity.CrossRepo.DotWitnessReverseLockedExact

