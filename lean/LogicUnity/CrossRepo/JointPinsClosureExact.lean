import LogicUnity.CrossRepo.JointPinsClosureEndpoint

/-!
# Simultaneous fixed values in positive tests

At a given ceiling and with a given fixed initial segment, take
the points that some finite test forces every response to fix.
They can be enforced together on any finite subset. They are
closed under taking last roofs over already fixed entries with
the lower parameters available.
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


open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)
variable {r : Ω}

def ExactAt (a d t : Ω) :=
  ∃ A : Finset Ω, t ∈ A ∧ ∀ f, PosCopy a d A f → f t = t

theorem exact_low (a : Ω) (l : t < d) : ExactAt a d t :=
  ⟨{t},by simp,fun _ H => H.fix _ (by simp) l⟩

theorem exact_together {F : Finset Ω} (D : ∀ t ∈ F, ExactAt a d t) (W : Finset Ω) :
    ∃ A : Finset Ω, W ⊆ A ∧ F ⊆ A ∧ ∀ f, PosCopy a d A f → ∀ t ∈ F, f t = t := by
  classical
  choose G j J using fun i : {z // z ∈ F} => D _ i.property
  let A := W ∪ F.attach.biUnion G
  have Sub (i : {z // z ∈ F}) : G i ⊆ A := by
    intro t l
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_attach _ _,l⟩)
  refine ⟨A,Finset.subset_union_left,fun t l => Sub ⟨t,l⟩ (j _),?_⟩
  intro f H t l
  exact J ⟨t,l⟩ _ (H.restrict (Sub _))

theorem LastRoof.exact [NoMaxOrder Ω] (H : LastRoof n x y) (l : x 0 ≤ d)
    (X : ∀ i ≤ n, ExactAt a d (x i)) (Y : ∀ i < n, ExactAt a d (y i)) :
    ExactAt a d (y n) := by
  classical
  obtain ⟨A,_,k,B⟩ := H.test
  let F := (Finset.range (n+1)).image x ∪ (Finset.range n).image y
  have D : ∀ t ∈ F, ExactAt a d t := by
    intro t m
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp m
      exact X _ (Nat.le_of_lt_succ (Finset.mem_range.mp j))
    obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp m
    exact Y _ (Finset.mem_range.mp j)
  obtain ⟨W,m,_,K⟩ := exact_together D A
  refine ⟨W,m k,fun f G => B _ _ _ (G.restrict m) l ⟨?_,?_⟩⟩
  · intro i j
    exact K f G _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le j))))
  intro i j
  exact K f G _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_range.mpr j)))

theorem lastReach (R : IsGreatest {z | Reach q z} t) (l : q < t) :
    LastRoof 0 (fun _ => q) (fun _ => t) := by
  refine ⟨R.1,l,?_⟩
  intro b g e
  apply g.not_ge
  apply R.2
  exact e.congr (fun _ _ => rfl) (by intro i h; interval_cases i; simp)

theorem exact_reach_max (a : Ω) (u : q < S) (l : q < d) :
    ExactAt a d (reachMaxE hreg q) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R := reachMaxE_isGreatest hreg u
  have k := exact_low a l
  rcases (JointPinsSlideOneMarkAndMotionBridge.le_reachMaxE hreg u).eq_or_lt with e|e
  · rwa [←e]
  exact (lastReach R e).exact l.le (fun _ _ => k) (by omega)

include hreg in
theorem fixed_of_exact (w : q ⋖ p) (V : FixedParam a q) (l : p < a)
    (D : ExactAt a p p) : FixedParam a p := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨A,j,J⟩ := D
  intro b u
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i k g h
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 1 := by omega
    exact l
  · intro i k g h
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 1 := by omega
    exact l.trans_le u
  · intro i k
    interval_cases i
    exacts [le_rfl,u]
  intro F low
  obtain ⟨f,H⟩ := exists_posCopy (fun _ k => V.mono_left (w.le_of_lt k)) ⟨q,w.lt⟩ (A ∪ F)
  have K := H.restrict (show F ⊆ A ∪ F from Finset.subset_union_right)
  refine ⟨f,K.mono,K.fix,?_,K.bound,K.keep⟩
  intro i k r
  interval_cases i
  · exact J _ (H.restrict Finset.subset_union_left)
  exact (lt_irrefl b (low _ r)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LastRoof.exact
#print axioms LogicUnity.CrossRepo.JointPinsClosure.exact_reach_max
#print axioms LogicUnity.CrossRepo.JointPinsClosure.fixed_of_exact
