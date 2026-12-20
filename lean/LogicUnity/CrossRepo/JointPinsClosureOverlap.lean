import LogicUnity.CrossRepo.JointPinsClosureDoubleReflect
import LogicUnity.CrossRepo.JointPinsClosureReflectInterval

/-!
# Two moving inputs with overlapping relative ages
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

structure Overlap (q d a p c t δ u w v l : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorDoubles q d t δ
  first : Motion (o) p d a
  low : Motion (o) w d u
  high : Motion (o) l d v
  lt : u < v
  inside : v ≤ c
  age : Age a u v

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem Overlap.step : u ⋖ w := D.stuck.immediate hreg D.low

theorem Overlap.room : w < v := by
  refine (le_of_not_gt ((D.step hreg).2 D.lt)).lt_of_ne ?_
  intro e
  exact D.low.1.ne (D.stuck.quiet_at hreg D.high (D.inside.trans D.band.high)
    _ _ _ D.low.2 e 1 (by decide) D.stuck.limit.1.le)

theorem Overlap.reflect (h : j < d) (L : ∀ z ∈ F, z ≤ v) :
    ∃ y f, PosCopy l (o) F f ∧ f (o) = (o) ∧ f v = d ∧ j < f d ∧
      f d < f a ∧ f a < f u ∧ f u ⋖ f w ∧ f w < y ∧ y < d ∧
      Reach (f a) d ∧ DoublePassage (f d) (f u) (f w) t δ ∧
      RestartChild (f u) (f w) y t t δ ∧ Region y t δ ∧
      ∀ z s, Motion (o) s d z → s ≤ v → z ∈ F → s ∈ F → f s ≤ f w := by
  classical
  let G := {a,u,w,v} ∪ F
  have X : a ∈ G := by simp [G]
  have Y : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have V : v ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have g := D.age.lo.trans D.lt
  obtain ⟨A,R,y,f,T,J,E,b,r,z,H,B,P,fo,fv,N⟩ :=
    D.band.reflect_double hreg D.stuck D.prior D.first D.high g D.inside h G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [g.le,D.lt.le,(D.room hreg).le,le_rfl,L _ m])
  have k := P.mono _ X _ Y D.age.lo
  have m := P.mono _ Y _ W D.low.hi
  have s := N _ _ D.low (D.room hreg).le Y W
  have A' := D.age.map P X Y V
  rw [fv] at A'
  have Z := H.lt_of_ne (fun e => by
    rw [e] at A'
    exact (J.past.trans b).not_ge (T.restart.start.blocks A' (m.le.trans s)))
  obtain ⟨_,G',C'⟩ := T.middle _ z Z (JointPinsCoreHardWalls.reach_trans B
    (D.stuck.limit.reach hreg D.stuck.lt.le).2)
  have Q := G'.le_of_lt (m.trans_le s)
  have Q' := Q.eq_or_lt.resolve_right fun i =>
    C' _ i (age_part hreg A' le_rfl i.le (G'.lt.trans (J.past.trans b)).le)
  subst A
  have e := s.eq_or_lt.resolve_right fun i => G'.2 m i
  subst R
  exact ⟨_,_,P.restrict I,fo,fv,r,z,k,G',J.past,b,B,T,J,E,
    fun _ _ M h n o' => N _ _ M h (I n) (I o')⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.room
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.reflect
