import LogicUnity.CrossRepo.JointPinsClosureHighPair

/-!
# The first high output is detectable at exactly one extra point

Fixing q and t on the finite support of a high pair forces its
minimal output not to decrease. A larger roof would allow this
support to be used against the moving pair itself.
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


variable {r v s' δ : Ω} {F : Finset Ω} {f : Ω → Ω}

structure FirstHigh (q t b r v : Ω) : Prop extends HighPair q t b r v where
  first : ∀ s u, HighPair q t b s u → r ≤ s

theorem HighPair.minimize (H : HighPair q t b r v) :
    ∃ s u, FirstHigh q t b s u := by
  obtain ⟨s,⟨u,T⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | ∃ u, HighPair q t b s u} ⟨r,v,H⟩
  exact ⟨s,u,T,fun _ _ V => le_of_not_gt (K _ ⟨_,V⟩)⟩

theorem HighPair.map (H : HighPair q t b r v)
    (K : PosCopy a d F f) (Q : q ∈ F) (X : r ∈ F) (Y : v ∈ F)
    (T : t ∈ F) (B : b ∈ F) (fq : f q = q) (ft : f t = t) :
    HighPair q t b (f r) (f v) := by
  have M := H.motion.map K Q X Y B
  have A := H.age.map K Q Y T
  rw [fq] at M
  rw [fq,ft] at A
  exact high_shorten M H.test A ((K.mono _ Y _ T H.low).trans_eq ft)
    (ft.ge.trans_lt (K.mono _ T _ B H.step.lt)) H.step

theorem FirstHigh.floor (H : FirstHigh q t b r v)
    (K : PosCopy a d F f) (Q : q ∈ F) (X : r ∈ F) (Y : v ∈ F)
    (T : t ∈ F) (B : b ∈ F) (fq : f q = q) (ft : f t = t) : r ≤ f r :=
  H.first _ _ (H.toHighPair.map K Q X Y T B fq ft)

theorem FirstHigh.last (H : FirstHigh q t b r v) (N : Motion q c r s')
    (A : Age q s' t) (u : s' < t) : c ≤ b := by
  classical
  by_contra! k
  let F : Finset Ω := {q,r,s',t,b}
  have X : r ∈ F := by simp [F]
  have Y : s' ∈ F := by simp [F]
  have l := H.step.lt.trans k
  obtain ⟨f,G,fq,fy,ft⟩ := high_response N H.test A u l (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [N.lo.trans (N.1.trans N.hi),N.1.trans N.hi,N.hi,l,k])
  have P := high_shorten N H.test A u l H.step
  have L := H.first _ _ (P.map G (by simp [F]) X Y (by simp [F]) (by simp [F]) fq ft)
  exact L.not_gt ((G.mono _ X _ Y N.1).trans_eq fy)

theorem FirstHigh.ceiling (H : FirstHigh q t b r v)
    (K : PosCopy a d F f) (Q : q ∈ F) (X : r ∈ F) (Y : v ∈ F)
    (T : t ∈ F) (B : b ∈ F) (fq : f q = q) (ft : f t = t) (fx : f r ≤ r) :
    f r = r ∧ f b = b := by
  have H' := H.floor K Q X Y T B fq ft
  have Z := le_antisymm fx H'
  have M := H.motion.map K Q X Y B
  have A := H.age.map K Q Y T
  rw [fq,Z] at M
  rw [fq,ft] at A
  exact ⟨Z,le_antisymm (H.last M A ((K.mono _ Y _ T H.low).trans_eq ft))
    (le_of_not_gt (H.step.2 (ft.ge.trans_lt (K.mono _ T _ B H.step.lt))))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstHigh.last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstHigh.ceiling
