import LogicUnity.CrossRepo.JointPinsClosureLastBand

/-!
# An interval with a possible exception at its last roof

Relative ages transport every internal anchored motion strictly
below the new bound. When the last point is a prefix level, even
an exception at the last roof cannot extend past it.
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


variable {P : Ω → Ω → Prop} {u w v z' : Ω}

def InteriorFree (a v : Ω) :=
  ∀ s x y, Motion a s x y → s < v → False

theorem MotionFree.interior (N : MotionFree a w) (A : Age a w v) : InteriorFree a v := by
  classical
  intro s x y M k
  let F : Finset Ω := {a,x,y,s}
  obtain ⟨f,H⟩ := A.respond F (by
    intro u h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans k)),M.1.trans (M.hi.trans k),
      M.hi.trans k,k])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : s ∈ F := by simp [F]
  have D := M.map Q X (by simp [F]) (by simp [F]) Y
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at D
  exact N _ _ _ D (Q.bound _ Y).le

include hreg in
theorem InteriorFree.fixed (T : InteriorFree a v) (V : PrefixLevel a v)
    (e : E n x y) (j : i < n) (g : a < x i) (h : x i ≤ v)
    (k : v < y n) (Z : FixThrough a n x y) : x i = y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have p := Z.pin_level e j V h
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro l
  rcases p.eq_or_lt with s|s
  · obtain ⟨A,B,J⟩ := V
    let F := insert v A
    obtain ⟨f,H,Y⟩ := Z F (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun t => t.trans_lt k)
        (fun m => (B _ m).trans_lt k))
    have D : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have G := J _ (Finset.subset_insert _ _) _ _ _ D Y
    have X : y i ∈ F := s.symm ▸ Finset.mem_insert_self _ _
    exact (l.trans_eq s).not_ge
      (G.trans_eq ((congrArg f s.symm).trans (H.pin _ j.le X)))
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder (y i)
  have u := le_of_not_gt (W.2 s)
  let F : Finset Ω := {a,x i,y i,w}
  obtain ⟨f,H,Y⟩ := Z F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [g.trans (l.trans (s.trans k)),l.trans (s.trans k),s.trans k,u.trans_lt k])
  have A : a ∈ F := by simp [F]
  have X : y i ∈ F := by simp [F]
  have D : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have G := ((Z.relative_motion e j g l).trim W).map D A (by simp [F]) X (by simp [F])
  rw [Y _ A le_rfl,H.pin _ j.le X] at G
  obtain ⟨r,Q⟩ := exists_covBy_of_noMaxOrder (x i)
  exact T _ _ _ (G.trim Q) ((le_of_not_gt (Q.2 l)).trans_lt s)

theorem ProperBand.interior_before (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (V : InteriorFree a u) (R : u ≤ δ)
    (X : ∀ z < u, z ≤ c) : BeforeMarked d a u t u := by
  rintro z g _ ⟨n,x,y,i,e,v,j,rfl,l,_,W⟩
  have Y := e.shape.right _ _ j le_rfl
  exact l.ne (B.free_marked hreg U K M L N (u:=y n)
    (fun _ _ _ D t => V _ _ _ D (t.trans_lt v)) (v.le.trans R)
    e (v.trans_le R) j g Y (X _ (l.trans (Y.trans v))) W)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InteriorFree.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_before
