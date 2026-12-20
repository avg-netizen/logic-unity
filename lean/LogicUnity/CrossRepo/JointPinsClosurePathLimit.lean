import LogicUnity.CrossRepo.JointPinsClosurePathResponse

/-!
# Only a limit of rigid starts can receive a motion from its reach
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

def PathLimit (z d t : Ω) :=
  ∀ b < d, ∃ r, b < r ∧ r < d ∧ Reach r t ∧ PathRigid z r

theorem PathRigid.intermediate (I : PathRigid (o) d) (R : Reach d a) (M : Motion (o) p d a)
    (V : Reach q d) (G : q < d) (Y : PathRigid (o) q) (nz : o < q) :
    ∃ w, q < w ∧ w < d ∧ Reach w d ∧ PathRigid (o) w := by
  obtain ⟨A,L,T⟩ := nonmoving_test hreg nz G (I V)
  obtain ⟨f,P,O,_,h,k,B⟩ := I.respond hreg R M V G
    (fun _ m => (L _ m).trans_lt (M.1.trans M.hi))
  have N := T _ (Finset.Subset.refl _) _ _ _ P O
  obtain ⟨w,g,U,W,_⟩ := first_path_rigid hreg Y (V.lower h.le k.le) h N
  exact ⟨_,g,(reach_le U).trans_lt k,reach_trans U B,W⟩

theorem PathRigid.limit (I : PathRigid (o) d) (R : Reach d a) (M : Motion (o) p d a)
    (V : Reach q d) (G : q < d) (Y : PathRigid (o) q) (nz : o < q)
    (W : Reach d t) : PathLimit (o) d t := by
  intro b h
  obtain ⟨r,l,⟨u,A⟩,J⟩ := greatest_start hreg V (le_max_left q b) (max_lt G h).le
  have g := u.trans_lt (max_lt G h)
  obtain ⟨d',_,L,B,s,v⟩ := path_block_at hreg V Y nz l A
  have k := s.trans_lt g
  have m := B.start
  obtain ⟨F,P,T⟩ := nonmoving_test hreg (nz.trans_le L) k (I m)
  obtain ⟨f,C',O,_,U,K,E⟩ := I.respond hreg R M A g
    (fun _ p => ((P _ p).trans_lt (M.1.trans M.hi)))
  have N := T _ (Finset.Subset.refl _) _ _ _ C' O
  have Z := s.trans_lt U
  obtain ⟨w,H,Q,X,_⟩ := first_path_rigid hreg B.root (m.lower Z.le K.le) Z N
  have B' : r < w := lt_of_not_ge fun e =>
    H.ne (B.part hreg (reach_trans Q E) H.le (e.trans v) X)
  have p := reach_trans Q E
  have j : max q b < w := lt_of_not_ge fun H =>
    B'.not_ge (J (show w ∈ {z | z ≤ max q b ∧ Reach z d} from ⟨H,p⟩))
  exact ⟨_,(le_max_right _ _).trans_lt j,(reach_le Q).trans_lt K,reach_trans p W,X⟩

theorem PathBlock.next_idle (D : PathBlock (o) d a t)
    (nz : o < d) (G : a < w) (R : Reach w t) (I : PathRigid (o) w)
    (Z : ∀ z, a < z → z < w → ¬Reach z w)
    (Y : Reach w j) : ¬AnyMotion (o) w j := by
  rintro ⟨p,M⟩
  have g := D.last.lower.trans_lt G
  obtain ⟨r,h,k,U,J⟩ := I.intermediate hreg Y M
    (D.start.lower g.le (reach_le R)) g D.root nz
  exact Z _ (lt_of_not_ge fun i => h.ne
    (D.part hreg (reach_trans U R) h.le i J)) k U

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.intermediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.next_idle
