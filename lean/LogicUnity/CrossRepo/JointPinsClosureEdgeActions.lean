import LogicUnity.CrossRepo.JointPinsClosureReflectAction

/-!
# The one-step interior test and its two-step consequence before a moving input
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

def EdgeActions (a v : Ω) :=
  ∀ s x y k, Motion a s x y → s < k → k < v → Age a s k → False

theorem LevelActions.edge (D : LevelActions a v) : EdgeActions a v :=
  fun _ _ _ _ M h l A => h.not_ge ((D _ _ _ M (h.trans l).le).blocks A le_rfl)

theorem EdgeActions.steps (D : EdgeActions a v) : InnerSteps a v :=
  fun _ _ _ _ _ M h l k A => D _ _ _ _ M (h.trans l) k A

theorem EdgeActions.transport (D : EdgeActions a w) (A : Age a w v) :
    EdgeActions a v := by
  classical
  intro s x y k M h g T
  let F : Finset Ω := {a,x,y,s,k}
  have p := h.trans g
  obtain ⟨f,H⟩ := A.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [T.lo.trans p,M.1.trans (M.hi.trans p),M.hi.trans p,p,g])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : s ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  have G := M.map Q X (by simp [F]) (by simp [F]) Y
  have R := T.map Q X Y K
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at G R
  exact D _ _ _ _ G (Q.mono _ Y _ K h) (Q.bound _ K) R

variable {j l : Ω}

theorem ProperBand.reflect_steps (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (h : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (m : u < j)
    (n : j < l) (z : l ≤ r) (A : Age a u l) : False := by
  classical
  let F : Finset Ω := {a,u,j,l}
  have Z := (m.trans n).le.trans z
  obtain ⟨R,f,T,L,D',X,_,_,_,H,_,_⟩ :=
    B.reflect_action hreg U K M N k V h g D s Z F (by
      intro x i
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl|rfl
      exacts [(g.trans h).le,Z,n.le.trans z,z])
  have X' : a ∈ F := by simp [F]
  have Y : u ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have W : l ∈ F := by simp [F]
  have Q := L.blocks (A.map H X' Y W) X
  exact T _ _ _ _ D' (H.mono _ Y _ J m) ((H.mono _ J _ W n).trans_le Q)
    ((age_part hreg A le_rfl m.le n.le).map H X' Y J)

theorem ProperBand.edge_to_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (h : b < r) (A : Age a b j) (z : j ≤ r) :
    InnerSteps a j := by
  intro s x y i l D g G p T
  have H := (D.1.trans (D.hi.trans (g.trans (G.trans p)))).le
  exact B.reflect_steps hreg U K M N k V h A.lo D
    ((le_or_gt x b).imp_right fun t => age_part hreg A le_rfl t.le H) g G (p.le.trans z) T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LevelActions.edge
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EdgeActions.steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EdgeActions.transport
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_to_mover
