import LogicUnity.CrossRepo.JointPinsClosureLeastBound

/-!
# The first high movement and its exact final roof

With a tested maximum t and a fixed lower anchor q, the first
proper output admitting a movement above t has a marker supported
through the successor of t. No larger roof permits that movement.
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


variable {r u' v δ : Ω} {F : Finset Ω} {f : Ω → Ω}

structure HighPair (q t b r v : Ω) : Prop where
  step : t ⋖ b
  test : PrefixLevel q t
  low : v < t
  age : Age q v t
  motion : Motion q b r v

theorem high_response (M : Motion q c r v) (G : PrefixLevel q t)
    (A : Age q v t) (u : v < t) (k : t < c)
    (L : ∀ z ∈ F, z < c) :
    ∃ f, PosCopy c q F f ∧ f q = q ∧ f v = r ∧ f t = t := by
  classical
  obtain ⟨B,H,J⟩ := G
  let P := insert q (insert v (insert t (B ∪ F)))
  have Q : q ∈ P := by simp [P]
  have V : v ∈ P := by simp [P]
  have T : t ∈ P := by simp [P]
  obtain ⟨f,R⟩ := M.2.respond P (by
    intro z m
    simp only [P,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|m|m
    exacts [A.lo.trans (u.trans k),u.trans k,k,(H _ m).trans_lt k,L _ m])
  have W : PosCopy c q P f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have fq : f q = q := R.pin 0 (by decide) Q
  have fv : f v = r := R.pin 1 (by decide) V
  have X := A.map W Q V T
  rw [fq,fv] at X
  have K := J _ (fun _ m => by simp [P,m]) _ _ _ W (by
    intro z m d
    rcases d.eq_or_lt with rfl|d
    exacts [fq,W.fix _ m d])
  have G' : PrefixLevel q t := ⟨B,H,J⟩
  exact ⟨f,W.restrict (fun _ m => by simp [P,m]),fq,fv,
    le_antisymm (G'.blocks X (M.1.trans u).le) K⟩

theorem high_shorten (M : Motion q c r v) (G : PrefixLevel q t)
    (A : Age q v t) (u : v < t) (k : t < c) (w : t ⋖ b) :
    HighPair q t b r v := by
  classical
  refine ⟨w,G,u,A,M.1,unfold_E.mpr ⟨trip_shape M.lo M.1.le (u.trans w.lt),?_⟩⟩
  intro F low
  let B := insert t F
  have T : t ∈ B := Finset.mem_insert_self _ _
  have V : F ⊆ B := Finset.subset_insert _ _
  obtain ⟨f,H,fq,fv,ft⟩ := high_response M G A u k (F:=B) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [k,(w.le_of_lt (low _ m)).trans_lt k])
  have K := H.restrict V
  refine ⟨f,K.mono,K.fix,?_,?_,K.keep⟩
  · intro i j m
    interval_cases i
    exacts [fq,fv,(lt_irrefl b (low _ m)).elim]
  intro z m
  rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|h
  · exact ft.trans_lt w.lt
  exact (H.mono _ (V m) _ T h).trans (ft.trans_lt w.lt)

theorem HighPair.left_age (H : HighPair q t b r v) : Age q r t := by
  classical
  let F : Finset Ω := {q,v,t}
  obtain ⟨f,K,fq,fv,ft⟩ := high_response H.motion H.test H.age H.low H.step.lt (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [H.age.lo.trans H.motion.hi,H.motion.hi,H.step.lt])
  have G := H.age.map K (by simp [F]) (by simp [F]) (by simp [F])
  rwa [fq,fv,ft] at G

include hreg in
theorem MinimalMixed.high_pair (K : MinimalMixed t δ) (H : Mixed q t δ)
    (w : t ⋖ b) : ∃ r v, HighPair q t b r v := by
  obtain ⟨n,x,y,i,e,h,k,j,g,l,u⟩ := H.witness
  obtain ⟨d,N,J,a⟩ := K.local_restart hreg H.1.restart e h k j g l u
  have A := JointPinsLaneThresholds.E1_of_reach N.low (a.trans l).le u J.top.1
  obtain ⟨s,M,_⟩ := K.successor_motion hreg H.1 e h k j g l u w
  exact ⟨_,_,w,H.1.restart.local_level hreg H.2,s,A,M⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.high_shorten
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.high_pair
