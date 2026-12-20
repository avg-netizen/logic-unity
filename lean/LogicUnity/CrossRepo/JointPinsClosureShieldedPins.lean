import LogicUnity.CrossRepo.JointPinsClosureShieldedShift

/-!
# Fixing all proper pins up through the successor of the moving input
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.promote_input (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (X : u ≤ x i)
    (H : FixThrough d n x y) :
    FixThrough u n x y := by
  classical
  have l := e.shape.right _ _ s le_rfl
  have Y := X.trans (e.shape.le _ s.le)
  have T := D.band.guarded_promote hreg D.stuck (D.base_guard hreg).anchor (D.cut hreg).le
    e V h s ((D.start hreg).le.trans X)
    (.inl ⟨Y,(e.shape.le _ s.le).trans (W _ l)⟩) ((W _ l).trans D.inside) H
  have k := X.trans_lt (e.shape.left _ _ s le_rfl)
  have A : Age a u (y i) := (Reach.lower (D.reach hreg) Y (W _ l)).param (D.start hreg)
  intro F low
  let G := insert (o) (insert d (insert a (insert u (insert w (insert u' (insert edge (insert (y i) F)))))))
  have O : o ∈ G := by simp [G]
  have D' : d ∈ G := by simp [G]
  have B : a ∈ G := by simp [G]
  have U : u ∈ G := by simp [G]
  have S' : w ∈ G := by simp [G]
  have B' : u' ∈ G := by simp [G]
  have K : edge ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ m => by simp [G,m]
  have m := (D.cut hreg).trans h
  obtain ⟨f,H,J⟩ := D.respond hreg e V W k.le T (F := G) (by
    intro z p
    simp only [G,Finset.mem_insert] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|p
    exacts [D.first.lo.trans (D.motion.1.trans m),D.motion.1.trans m,
      (D.start hreg).trans m,m,(D.wide hreg).trans_lt h,(D.last_lt hreg).trans h,D.roof_le.trans_lt h,l,low _ p])
  have Q : PosCopy (x n) u G f := ⟨H.mono,J,H.bound,H.keep⟩
  have M := D.motion.map Q O D' U S'
  rw [J _ O (D.first.lo.trans D.motion.1),J _ D' D.motion.1] at M
  have L := A.map Q B U I
  rw [J _ B (D.start hreg),H.pin _ s.le I] at L
  have Y' (z) (m : z ∈ G) := W _ ((H.bound _ m).trans_le (e.shape.le _ le_rfl))
  have Bnd : f u ≤ u := by
    rcases D.ordered.eq_or_lt with p|p
    · exact (D.last ⟨_,M⟩ (Y' _ U)).trans_eq p.symm
    have M' := D.second.map Q O D' B' K
    rw [J _ O (D.first.lo.trans D.motion.1),J _ D' D.motion.1] at M'
    have R : Reach (f u) (f u') := Q.keep _ _ _
      ((D.reach hreg).lower p.le D.within) (fun _ _ => ⟨U,B'⟩)
    refine le_of_not_gt fun g => ?_
    have L := g.trans (H.mono _ U _ B' p)
    have Z := Y' _ B'
    exact g.ne (D.unique ⟨_,M'⟩ (Z.trans D.inside) (D.start hreg) L
      ((D.reach hreg).lower L.le Z) ((D.start hreg).trans g) (H.mono _ U _ B' p) R).symm
  have fu := Bnd.eq_or_lt.resolve_right fun p =>
    D.no_age hreg p (age_part hreg L le_rfl p.le X)
  have R := Q.restrict Z
  refine ⟨f,⟨R.mono,fun _ i => H.fix _ (Z i),fun _ t b => H.pin _ t (Z b),R.bound,R.keep⟩,?_⟩
  intro z p t
  rcases t.eq_or_lt with rfl|t
  exacts [fu,R.fix _ p t]

theorem ShieldedExit.fix_block (e : E n x y) (s : i < n)
    (z : u ≤ x i) (k : x i ≤ w') (h : w' < y n) (P : FixThrough u n x y) :
    x i = y i := by
  classical
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right ?_
  intro g
  have le := g.trans_le (P.pin_level e s D.gate k)
  obtain ⟨l,g',k',⟨A,L,T⟩,Y'⟩ := D.blocks z le
  rcases le_or_gt (y i) l with m|m
  · exact g.ne (Y' e s rfl m h)
  let F := {d,u,l,y i} ∪ A
  have X : d ∈ F := by simp [F]
  have U : u ∈ F := by simp [F]
  have Y : l ∈ F := by simp [F]
  have Z : y i ∈ F := by simp [F]
  have b := e.shape.right _ _ s le_rfl
  have q := z.trans_lt (g.trans b)
  obtain ⟨f,H,V⟩ := P F (by
    intro j m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [D.motion.1.trans q,q,k'.trans_lt h,b,(L _ m).trans_lt h])
  have R : PosCopy (x n) d F f :=
    ⟨H.mono,fun _ m g => V _ m (g.trans D.motion.1).le,H.bound,H.keep⟩
  have N := T _ (fun _ j => by simp [F,j]) _ _ R (V _ X D.motion.1.le) (V _ U le_rfl).ge
  exact (g'.trans N).not_gt ((H.mono _ Y _ Z m).trans_eq (H.pin _ s.le Z))

theorem ShieldedExit.touch (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (g : d ≤ x i) (k : x i ≤ w') :
    x i = y i ∧ FixThrough d n x y := by
  have M := D.mark hreg e V h s (g.trans (e.shape.le _ s.le)) (W _ (e.shape.right _ _ s le_rfl))
  rcases lt_or_ge (x i) u with z|z
  · exact D.low_touch hreg e V (D.cut hreg |>.le.trans h.le) s g z M
  have T := D.first_block hreg e V h s z k (W _ (e.shape.right _ _ s le_rfl)) M
  have P := D.promote_input hreg e V h W s z T
  exact ⟨D.fix_block hreg e s z k h P,T⟩

theorem ShieldedExit.first_floor (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (Y : u ≤ y i) : u ≤ x i := by
  have l := D.motion.1.le.trans Y
  have E := D.stuck.limit.floor e V s l
    ((W _ (e.shape.right _ _ s le_rfl)).trans (D.upper hreg))
  exact le_of_not_gt fun k => k.not_ge (Y.trans_eq
    (D.touch hreg e V h W s E (k.le.trans (D.cut hreg).le)).1.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.fix_block
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.promote_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.touch
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.first_floor
