import LogicUnity.CrossRepo.DotWilkenBridgeTailIntrinsicRank
import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative

namespace LogicUnity.CrossRepo.DotWilkenBridgeTailAtomLanguage
open Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeTailIntrinsicRank (tail_cofinal_old_terms_at_source)
open DotWilkenBridgeDisjointRank
open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00 tveb sec sec_normal)
open Wilken2021 (IsEps one_lt_of_eps principal_of_eps epsMult₁₉)

noncomputable section
set_option maxHeartbeats 1900000

def TailHead (R : Rows) (u e : O) : Prop :=
  ∃ x y z, u<x ∧ Tail4 R x y z e

theorem tail_head_lt {R : Rows} {u e : O} (T : TailHead R u e) : u<e := by
  obtain ⟨x,y,z,U,X,Y,Z,_,_,_⟩ := T
  exact U.trans (X.trans (Y.trans Z))

theorem tail_head_mono {R : Rows} {l u e : O} (L : l≤u) (T : TailHead R u e) : TailHead R l e := by
  obtain ⟨x,y,z,U,H⟩ := T
  exact ⟨x,y,z,L.trans_lt U,H⟩

private def matrixHead : Matrix :=
  .conj (.neg (.le 0 4))
  (.conj (.neg (.le 1 0))
  (.conj (.neg (.le 2 1))
  (.conj (.neg (.le 3 2))
  (.conj (.row 2 0 1)
  (.conj (.row 2 0 2) (.row 1 1 3))))))

theorem tail_head_ex {R : Rows} : Ex R (TailHead R) := by
  refine ⟨3,matrixHead,by simp [matrixHead,Matrix.inScope],?_⟩
  intro u e
  constructor
  · rintro ⟨x,y,z,UX,XY,YZ,ZE,RY,RZ,RE⟩
    let v (i : Nat) : O := if i=0 then x else if i=1 then y else if i=2 then z else if i=3 then e else u
    refine ⟨v,?_,by simp [v],by simp [v],?_⟩
    · intro i I
      interval_cases i <;> simp [v]
      · exact (XY.trans (YZ.trans ZE)).le
      · exact (YZ.trans ZE).le
      · exact ZE.le
    · simpa [matrixHead,Matrix.eval,v,not_le] using ⟨UX,XY,YZ,ZE,RY,RZ,RE⟩
  · rintro ⟨v,_,Ev,Uv,H⟩
    simp only [Nat.reduceAdd] at Uv
    refine ⟨v 0,v 1,v 2,?_⟩
    simpa only [matrixHead,Matrix.eval,Tail4,Ev,Uv,not_le,show (2:Nat)≤2 by decide,
      show (1:Nat)≤2 by decide,true_and] using H

/-- The old unseeded term language lives strictly below the new leaf. -/
theorem old_disjoint_val_below_tau (t : TTm) : val t<phiOmega00 := by
  let a := phiOmega00
  have E : IsEps a := omega0_opow_phiOmega00
  have a1 := one_lt_of_eps E
  have aw : (ω:O)<a := by
    have J := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at J
  have levels (j : Nat) (s : TTm) (k : Nat) (L : val s<a) : lvlOrd j s k<a := by
    have M := (epsMult₁₉ E).1 aw L
    have K := (natCast_lt_omega0 k).trans aw
    cases j with
    | zero => exact principal_of_eps E (principal_of_eps E a1 M) K
    | succ j => exact principal_of_eps E M K
  have secClosed (j : Nat) (γ δ : O) (G : γ<a) (D : δ<a) : tveb j γ δ<a := by
    have Eq : tveb j γ a=a := by
      have Tau : tveb j a 0=a := DotWilkenBridgePolyDerivative.ternary_limit_fixed_section_diagonal j
      have Q := veblenWith_veblenWith_of_lt (sec_normal j) G (0:O)
      change tveb j γ (tveb j a 0)=tveb j a 0 at Q
      simpa only [Tau] using Q
    exact ((isNormal_veblenWith (sec_normal j) γ).strictMono D).trans_eq Eq
  induction t with
  | nil => exact a1.pos
  | zeroNode b r B R =>
    exact principal_of_eps E (((isNormal_opow one_lt_omega0).strictMono B).trans_eq E) R
  | baseNode j s k b r S B R =>
    rw [val_baseNode]
    exact principal_of_eps E (secClosed j _ _ (levels j s k S) B) R

/-- Each actual occurrence of the new leaf gives a strictly lower old
term witness at every ordinal below τ, in the original anchored interval. -/
theorem tail_head_dominates_old_terms {R : Rows} (hR : presents (·≤2) false R)
    {u e : O} (T : TailHead R u e) {β : O} (B : β<phiOmega00) :
    ∃ s z, β≤val s ∧ val s<phiOmega00 ∧ z<e ∧ Cov R s u z := by
  obtain ⟨x,y,z,U,T⟩ := T
  obtain ⟨s,S,C⟩ := tail_cofinal_old_terms_at_source hR T β B
  obtain ⟨d,D,CD⟩ := C u U
  exact ⟨s,d,S,old_disjoint_val_below_tau s,D.trans (T.1.trans (T.2.1.trans T.2.2.1)),CD⟩

#print axioms tail_head_ex
#print axioms old_disjoint_val_below_tau
#print axioms tail_head_dominates_old_terms
end
end LogicUnity.CrossRepo.DotWilkenBridgeTailAtomLanguage
