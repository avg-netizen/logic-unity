import LogicUnity.CrossRepo.EffectivePolynomialVeblen

namespace LogicUnity.CrossRepo.EffectivePolynomialVeblen

open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}
set_option maxRecDepth 12000

def one : Code := .node .zero 1 .zero

def omegaLevel : Level := ⟨noteOmega,by decide,by decide⟩

def interiorLevel : Level :=
  ⟨NONote.opow noteOmega (NONote.ofNat 2)+noteOne,by decide,by decide⟩

def topLevel : Level := ⟨noteTop,by decide,le_rfl⟩

def omegaRoot : Code := .atom omegaLevel .zero

def interiorRoot : Code := .atom interiorLevel (power one)

def topRoot : Code := .atom topLevel .zero

def boundary : Code := scaled topRoot noteTop.1

def firstSite : Code := plus boundary one

def secondSite : Code := plus firstSite one

def sample : List Code := [.zero,omegaRoot,interiorRoot,topRoot,boundary,firstSite,secondSite]

set_option maxHeartbeats 1600000 in
/-- The first site above the polynomial boundary is a
positive relation; the very next site is negative. The
same finite window carries negative addition and rejects
a redundant lower-level function application. -/
theorem mixed_polynomial_controls :
    sample.all valid=true ∧
    less omegaRoot interiorRoot=true ∧
    less interiorRoot topRoot=true ∧
    valid (.atom omegaLevel topRoot)=false ∧
    rowOne omegaRoot (cap omegaRoot)=true ∧
    rowOne omegaRoot (plus (cap omegaRoot) one)=false ∧
    rowOne interiorRoot (cap interiorRoot)=true ∧
    rowOne interiorRoot (plus (cap interiorRoot) one)=false ∧
    ∃ b, signedWindow sample=some b ∧
      (b.firstRow.getD 3 []).getD 4 false=true ∧
      (b.firstRow.getD 3 []).getD 5 false=true ∧
      (b.firstRow.getD 3 []).getD 6 true=false ∧
      ((b.adding.getD 1 []).getD 4 []).getD 4 false=true ∧
      ((b.adding.getD 1 []).getD 4 []).getD 5 true=false := by
  let b : SignedBits := (signedWindow sample).getD ⟨[],[],[]⟩
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,b,?_⟩
  exact ⟨by unfold b; decide +kernel,by unfold b; decide +kernel,by unfold b; decide +kernel,
    by unfold b; decide +kernel,by unfold b; decide +kernel,by unfold b; decide +kernel⟩

theorem interiorLevel_value : interiorLevel.ordinal=(ω:O)^(2:O)+1 := by
  change (NONote.opow noteOmega (NONote.ofNat 2)+noteOne).repr=_
  rw [NONote.repr_add,NONote.repr_opow,noteOmega_value,noteOne_value]
  have two : (NONote.ofNat 2).repr=(2:O) := by
    change (ONote.ofNat 2).repr=_
    simp
  rw [two]

theorem topRoot_value : eval topRoot=veblen polyBoundary 0 := by
  change veblen noteTop.repr 0=_
  rw [noteTop_value]

theorem boundary_value : eval boundary=eval topRoot*polyBoundary := by
  have ok : topRoot.Good := (valid_iff topRoot).mp (by decide +kernel)
  rw [boundary,(scaled_spec ok (family_power topLevel 0) _ noteTop.2).2]
  change eval topRoot*noteTop.repr=_
  rw [noteTop_value]

theorem actual_polynomial_boundary_sites {R : Rows} (hR : presents (·≤1) true R) :
    let a := veblen polyBoundary 0
    R 1 a (Order.succ (a*polyBoundary)) ∧ ¬R 1 a (Order.succ (Order.succ (a*polyBoundary))) := by
  intro a
  have t : topRoot.Good := (valid_iff topRoot).mp (by decide +kernel)
  have f : firstSite.Good := (valid_iff firstSite).mp (by decide +kernel)
  have s : secondSite.Good := (valid_iff secondSite).mp (by decide +kernel)
  have o : one.Good := (valid_iff one).mp (by decide +kernel)
  have b : boundary.Good := (valid_iff boundary).mp (by decide +kernel)
  have on : eval one=1 := by simp [one,eval]
  have F : eval firstSite=Order.succ (a*polyBoundary) := by
    rw [firstSite,(plus_spec _ _ b o).2,boundary_value,topRoot_value,on,Order.succ_eq_add_one]
  have S : eval secondSite=Order.succ (Order.succ (a*polyBoundary)) := by
    rw [secondSite,(plus_spec _ _ f o).2,F,on]
    exact (Order.succ_eq_add_one _).symm
  have e : eval topRoot=a := topRoot_value
  constructor
  · rw [←F,←e,←rowOne_spec hR t f]
    decide +kernel
  · rw [←S,←e,←rowOne_spec hR t s]
    decide +kernel

#print axioms mixed_polynomial_controls
#print axioms actual_polynomial_boundary_sites
end LogicUnity.CrossRepo.EffectivePolynomialVeblen
