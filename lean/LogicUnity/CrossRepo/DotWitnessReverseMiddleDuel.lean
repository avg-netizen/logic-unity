import LogicUnity.CrossRepo.DotWitnessReverseRoofDuel
import LogicUnity.CrossRepo.RealizeCompletionMiddle
import LogicUnity.CrossRepo.RoadWitnessRigid
import LogicUnity.CrossRepo.RoadMixedMinimaLeftover
import LogicUnity.CrossRepo.RealizeTapePointwiseTails

namespace LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open AppFiniteCriticalAction AppFiniteSourceSupply
open RawBLPWellFormed
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeQiCompletion (middle)
open BOPath.Above.Product (stem)
open DotWitnessReverseRoofDuel
open RoadWitnessRigid (middle_replies row_five)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

def is : List ℕ := [0,1,2,4,256]
abbrev At (p : ℕ) := roof is p

/-- Exact fourth-orbit test, not an enumeration of finite roofs. -/
def Orbit (r p : ℕ) : Prop := (witness [4,256,r,p] 1).isSome = true

theorem finite_test (H : Leveled) {r p : ℕ} (X : Admitted middle (At p)) :
    Middle.step.Feasible H (At p) [r] ↔ Orbit r p := by
  let N := p+r+265
  have PN : p < N := by dsimp [N]; omega
  have RN : r < N := by dsimp [N]; omega
  have jN : 256 < N := by dsimp [N]; omega
  have ORB : ∀ x ∈ [4,256,r,p], x < N := by intro x M; simp at M; rcases M with rfl|rfl|rfl|rfl <;> omega
  have CH : ∀ x ∈ [0,1,2,4,256,r,p], x < N := by
    intro x M
    simp at M
    rcases M with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have Try := Middle.step.try_iff H X (by rfl : [r].length = (ask middle 3).length)
  have Eq : tryReply middle 3 (At p) [r] = witness [0,1,2,4,256,r,p] 3 :=
    Middle.try_eq (At p) r
  rw [←Try,Eq,Orbit,witness_at CH,witness_at ORB]
  obtain ⟨_,G₁,G₂,G₃,_⟩ := generator_small (show 9 ≤ N by dsimp [N]; omega)
  have One := middle_replies (show 1 ≤ N by omega) G₁ G₂ G₃ (t := 256) (r := r) (p := p)
  constructor
  · rintro ⟨w,C,A⟩
    have h0 : sigN N w = 0 := C.2
    have h1 : actN N w 0 = 4 := A 0 (by change 0+3 < 7; decide)
    have h2 : actN N w 1 = 256 := A 1 (by change 1+3 < 7; decide)
    have h3 : actN N w 2 = r := A 2 (by change 2+3 < 7; decide)
    have h4 : actN N w 4 = p := A 3 (by change 3+3 < 7; decide)
    obtain ⟨v,vc,vz,vt,vr⟩ := One.mp ⟨w,row_five.mpr ⟨h0,h1,h2,h4⟩,h3⟩
    refine ⟨v,⟨by change 0<4; decide,vc⟩,?_⟩
    intro i I
    change i+1 < 4 at I
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
    · exact vz
    · exact vt
    · exact vr
  · rintro ⟨v,C,A⟩
    obtain ⟨w,W,E⟩ := One.mpr ⟨v,C.2,A 0 (by change 0+1<4; decide),
      A 1 (by change 1+1<4; decide),A 2 (by change 2+1<4; decide)⟩
    obtain ⟨C,O,T,P⟩ := row_five.mp W
    refine ⟨w,⟨by simp,C⟩,?_⟩
    intro i I
    change i+3<7 at I
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
    · exact O
    · exact T
    · exact E
    · exact P

/-- The base stem freezes all five old prefix coordinates below this
face, including the owner 256. There is no smaller-owner case hiding
inside its dominance box. -/
theorem lock {p : ℕ} (X : Admitted middle (At p)) :
    ∀ ys, Admitted middle ys → ys ⊑ At p → ∃ q, ys = At q := by
  intro ys Y L
  have V : Valid stem := valid_iff_syntax.mpr (by decide)
  have S : stem <+: middle := by decide
  have Xstem : Admitted stem [0,1,2,4,256] := take_admitted X V S
  obtain ⟨_,H⟩ := RoadMixedMinima.stem_base_iff.mp Xstem
  have A := RoadMixedMinima.stem_least H
  have Len : ys.length = 6 := Y.length
  obtain ⟨a,b,c,d,e,q,rfl⟩ : ∃ a b c d e q, ys = [a,b,c,d,e,q] := by
    rcases ys with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨q,z⟩⟩⟩⟩⟩⟩ <;> simp_all
  have Ystem : Admitted stem [a,b,c,d,e] := take_admitted Y V S
  have Upper : [a,b,c,d,e] ⊑ [0,1,2,4,256] := by
    apply (pointwise_iff (by rfl)).mpr
    intro j J
    have B : j<6 := by change j < 5 at J; omega
    have t := (pointwise_iff L.length_eq).mp L j B
    change j < 5 at J
    interval_cases j <;> exact t
  have Eq := RealizeCompletion.antisymm Upper (A.2 _ Ystem)
  simp only [List.cons.injEq] at Eq
  rcases Eq with ⟨rfl,rfl,rfl,rfl,rfl,_⟩
  exact ⟨q,rfl⟩

/-- A smallest orbit third point that misses the smallest roof would
be a genuine negative instance of (R), without a chart-front search. -/
theorem orbit_duel_fails (H : Leveled) {p q r : ℕ}
    (OldMin : ∀ p', Admitted middle (At p') → p ≤ p')
    (Old : Admitted middle (At p))
    (New : Admitted middle (At q))
    (Witness : Orbit r q)
    (MinThird : ∀ p' r', Admitted middle (At p') → Orbit r' p' → r ≤ r')
    (Absent : ¬ Orbit r p) : ¬ Descends H middle 3 := by
  apply fails_at_two_roofs Middle.step OldMin ⟨New,(finite_test H New).mpr Witness⟩ Old
  · intro p' r' X
    exact MinThird p' r' X.1 ((finite_test H X.1).mp X.2)
  · exact fun F => Absent ((finite_test H Old).mp F)
  · exact lock New

#print axioms finite_test
#print axioms lock
#print axioms orbit_duel_fails

end LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel
