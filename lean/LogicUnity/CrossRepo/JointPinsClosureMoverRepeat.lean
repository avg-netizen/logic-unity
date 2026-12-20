import LogicUnity.CrossRepo.JointPinsClosureMoverMark

/-!
# Copies of the final exception below the greatest moving input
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

variable {j k l m' : Ω}

theorem CappedBand.mover_copy (D : CappedBand hreg q d a p c t δ b r u w)
    (K : PriorPassages LevelActions q d t δ) (A : Age a u v)
    (e : u < v) (g : j < u) (F : Finset Ω) (low : ∀ z ∈ F, z < v) :
    ∃ f, PosCopy u a F f ∧ f a = a ∧ j < f u ∧ f u < u := by
  classical
  have s := D.start hreg
  have p' := (le_of_not_gt (D.band.step.2 D.layer.lt)).trans_lt
    (D.next.hi.trans D.past)
  have z := max_lt p' g
  obtain ⟨m,h,y,B⟩ := missing_age hreg (D.first.hi.trans_le (le_max_left _ j)) z.le
    (D.band.level_no_age hreg D.stuck K D.first D.layer D.next ⟨_,D.motion⟩ D.low z)
  obtain ⟨L,W,T⟩ := B
  let G := {a,u,m} ∪ (F ∪ L)
  have X : a ∈ G := by simp [G]
  have Y : u ∈ G := by simp [G]
  have Z : m ∈ G := by simp [G]
  obtain ⟨f,H⟩ := A.respond G (by
    intro t i
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl)|i|i
    exacts [s.trans e,e,y.trans e,low _ i,(W _ i).trans_lt (y.trans e)])
  have Q : PosCopy u a G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have R := T G (fun _ i => by simp [G,i]) _ _ _ Q (by
    intro z m g
    rcases g.eq_or_lt with rfl|g
    exacts [H.pin 0 (by decide) m,Q.fix _ m g])
  exact ⟨_,Q.restrict (fun _ i => by simp [G,i]),H.pin 0 (by decide) X,
    ((le_max_right _ _).trans (h.trans R)).trans_lt (Q.mono _ Z _ Y y),Q.bound _ Y⟩

theorem CappedBand.repeat_exception (D : CappedBand hreg q d a p c t δ b r u w)
    (K : PriorPassages LevelActions q d t δ) (A : Age a w v)
    (N : Motion a l j k) (g : w < l) (W : k ⋖ l) (m : l < v) (z : m' < u) :
    ∃ s y t x h, m' < s ∧ s ⋖ y ∧ Motion (o) y d s ∧
      s < x ∧ ¬FiniteLayer s x ∧ Motion a h x t ∧ t ⋖ h ∧ h < u ∧
      Age a s h ∧ PrefixLevel a h := by
  classical
  obtain ⟨V,_,R⟩ := D.exception_far hreg K A N g W m.le
  let F : Finset Ω := {o,d,a,u,w,j,k,l}
  have e := D.step.lt.trans (g.trans m)
  obtain ⟨f,H,fa,L,Z⟩ := D.mover_copy hreg K R e z F (by
    intro z i
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [D.first.lo.trans (D.motion.1.trans e),D.motion.1.trans e,R.lo.trans e,e,
      g.trans m,N.1.trans (N.hi.trans m),N.hi.trans m,m])
  have X : u ∈ F := by simp [F]
  have Y : j ∈ F := by simp [F]
  have I : l ∈ F := by simp [F]
  have U := D.stuck
  have M := D.motion.map H (by simp [F]) (by simp [F]) X (by simp [F])
  rw [H.fix _ (by simp [F]) (D.first.lo.trans D.first.1),H.fix _ (by simp [F]) D.first.1] at M
  have N' := N.map H (by simp [F]) Y (by simp [F]) I
  have A' := (age_part hreg R le_rfl (D.step.lt.trans g).le m.le).map H (by simp [F]) X I
  rw [fa] at N' A'
  have J := H.mono _ X _ Y V
  have T := D.band.level_before_mover hreg U K D.first D.layer D.next ⟨_,D.motion⟩ D.low D.step
  have B := H.bound _ I
  have Q := U.immediate hreg M
  exact ⟨_,_,_,_,_,L,Q,M,J,D.band.far_output hreg U K D.first M (Z.le.trans D.low)
    N' J.le Q (age_part hreg A' le_rfl (J.trans N'.1).le N'.hi.le),N',
    T.immediate hreg N' (N'.hi.trans (B.trans D.step.lt)),B,A',
    T _ _ _ N' (B.le.trans D.step.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.mover_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.repeat_exception
