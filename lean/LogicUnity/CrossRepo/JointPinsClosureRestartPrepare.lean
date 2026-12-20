import LogicUnity.CrossRepo.JointPinsClosureRestartChild

/-!
# Preparing the response at the first new region

The lower net can simultaneously cover the requested
finite support below the child and the exceptional roofs.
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


variable {i : ℕ} {F U : Finset Ω} {w : Ω}

theorem RestartChild.exterior (H : RestartChild q w d a t c)
    (J : Exterior q t c U) : Exterior d a c (insert q U) := by
  classical
  refine ⟨?_,?_⟩
  · intro z m
    exact (Finset.mem_insert.mp m).elim
      (fun e => e.le.trans H.low.le) (fun r => (J.1 _ r).trans H.low.le)
  intro n x y e b j k h
  obtain ⟨P,Y,V⟩ := H.outer.cross J H.level H.sub e b (H.low.trans j) k h (H.past.trans H.high).le
  refine ⟨P,fun _ m => (Y _ m).trans H.low,?_⟩
  intro F u f D M G _ _ g
  have W : PosCopy u q F f :=
    ⟨G.mono,fun _ m l => G.fix _ m (l.trans H.low),G.bound,G.keep⟩
  have Q := D (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ m => D (Finset.mem_insert_of_mem m)) M W Q
    (G.fix _ Q H.low) g

include hreg in
theorem RestartChild.prepare (H : RestartChild q w d a t c)
    (e : E n x y) (b : y n < c) (j : i < n)
    (l : d ≤ y i) (v : y i ≤ a) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ d ≤ f d ∧ f d ≤ a ∧ PosCopy (x n) d F f := by
  classical
  let B := insert q (F.filter (· < d))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have z : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun h => h.trans_lt H.low) (fun u => (Finset.mem_filter.mp u).2)
  obtain ⟨r,m',g,k,K,V⟩ := H.net _ (max_lt z H.past)
  obtain ⟨m',p'⟩ := max_le_iff.mp m'
  have Y := H.outer.align_above K p' g (k.le.trans (H.high.le.trans H.sub)) V
  have o' := H.pass e b j l v
  have u := o'.trans_lt (e.shape.left _ _ j le_rfl)
  let G := insert q (insert d (insert (y i) F))
  have Q : q ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have M : F ⊆ G := fun _ m => by simp [G,m]
  have s := e.shape.right _ _ j le_rfl
  obtain ⟨f,A,W⟩ := Y _ _ _ e (k.trans u) b i j (H.low.trans_le l) (v.trans H.sub) G (by
    intro x m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [H.low.trans (l.trans_lt s),l.trans_lt s,s,low _ m])
  have P : PosCopy (x n) (x 0) G f := ⟨A.mono,A.fix,A.bound,A.keep⟩
  have f' := A.pin _ j.le I
  have U' := H.pass_bound hreg P Q D I l v (W _ Q g.le) (o'.trans_eq f'.symm)
  have C' := P.restrict M
  refine ⟨f,⟨C'.mono,C'.fix,fun _ j h => A.pin _ j (M h),C'.bound,C'.keep⟩,
    U',?_,C'.mono,?_,C'.bound,C'.keep⟩
  · have Z : f d ≤ f (y i) := l.eq_or_lt.elim
      (fun h => (congrArg f h).le) (fun h => (A.mono _ D _ I h).le)
    exact Z.trans (f'.le.trans ((e.shape.le _ j.le).trans v))
  intro p h t
  exact W _ (M h) ((B.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨h,t⟩))).trans m')

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartChild.exterior
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartChild.prepare

