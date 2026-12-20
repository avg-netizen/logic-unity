import LogicUnity.CrossRepo.JointPinsClosureCollapse

/-!
# A mixed pair at a proper roof

A row carries a lower moved point with the two roof values of any
later pair. Testing this relation itself gives a new, strictly lower
movement at the left roof. All comparisons are positive and the
left roof need not reach the right one.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {r : Ω}

include hreg in
theorem pair_send (e : E n x y) (j : i < s) (k : s ≤ n) (v : x i < y i) :
    Send (o) (x s) (y s) (x i) (y i) := by
  classical
  have t := e.restrict (m:=s) (φ:=id) (fun _ _ j _ => j) rfl k
  have A := descend hreg t (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j k) v
  refine (send_iff hreg A.lo v.le (e.shape.left _ _ j k) (e.shape.right _ _ j k)
    (e.shape.le _ k)).mpr ?_
  rintro m D u ⟨w,V,d,l⟩
  let G := Finset.univ.image w
  have g (z) : w z ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨f,H⟩ := t.respond G (by
    intro z h
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact (V.1.monotone (Fin.le_last r)).trans_lt l)
  exact ⟨_,V.map g H.mono H.keep,(congrArg f d).trans (H.pin i j.le (show y i ∈ G from d ▸ g u)),H.bound _ (g _)⟩

include hreg in
theorem send_up (T : Send (o) a b p q) (m : p < q) (l : a ≤ c) (u : c ≤ b) (j : q < c) :
    Motion (o) c p q := by
  have v : o < p := T.shape.left 0 1 (by decide) (by decide)
  refine (motion_iff hreg v m j).mpr ?_
  intro k D i Y
  exact ((Send.includes T) _ _ _ (Y.raise u)).raise l

include hreg in
theorem send_map (T : Send d a b p q) (H : PosCopy c r F f)
    (w : d ∈ F) (u : a ∈ F) (v : b ∈ F) (i : p ∈ F) (j : q ∈ F) :
    Send (o) (f a) (f b) (f p) (f q) := by
  have E' := H.keep _ _ _ T (by
    intro s h
    interval_cases s
    exacts [⟨w,w⟩,⟨i,j⟩,⟨u,v⟩])
  refine E_lower_param (botElem_le hreg (f d)) ?_
  refine E'.congr ?_ ?_ <;> rintro (_|_|_) _ <;> rfl

include hreg in
theorem proper_lower (e : E n x y) (j : i < s) (k : s < n) (v : x i < y i) :
    ∃ r < x i, Motion (o) (x s) r (x i) := by
  classical
  let F := ({o,x s,y s,x i,y i} : Finset Ω)
  have t := e.shape.right _ _ k le_rfl
  obtain ⟨f,H⟩ := e.respond F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [(botElem_le hreg _).trans_lt t,(e.shape.le _ k.le).trans_lt t,t,
      v.trans (e.shape.right _ _ (j.trans k) le_rfl),e.shape.right _ _ (j.trans k) le_rfl])
  have G : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have Y := send_map hreg (pair_send hreg e j k.le v) G
    (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  have D := H.pin s k.le (by simp [F])
  have B := H.pin i (j.trans k).le (by simp [F])
  rw [D,B] at Y
  have P := (H.mono _ (show x i ∈ F by simp [F]) _ (show y i ∈ F by simp [F]) v).trans_eq B
  exact ⟨_,P,send_up hreg Y P (Y.shape.le 2 le_rfl) le_rfl (e.shape.left _ _ j k.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.pair_send
#print axioms LogicUnity.CrossRepo.JointPinsClosure.proper_lower
