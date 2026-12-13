import LogicUnity.CrossRepo.EffectiveFiniteVeblen

namespace LogicUnity.CrossRepo.EffectiveFiniteVeblen
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open FiniteVeblenReflection
open scoped Ordinal
private abbrev O := Ordinal.{0}
set_option maxHeartbeats 1000000

def one : Code := .node .zero 1 .zero
def omegaCode : Code := power one
def omegaIndex : Code := power omegaCode
def high : Code := .atom 3 omegaIndex
def firstZeta : Code := .atom 1 .zero
def aboveZetaEpsilon : Code := .atom 0 (plus firstZeta one)
def capped : Code := cap high
def pastCap : Code := plus capped one
def sample : List Code := [.zero,omegaIndex,firstZeta,aboveZetaEpsilon,high,plus high high,capped,pastCap]

/-- Closed executable controls: a lower-level epsilon term
can exceed a higher-level root, and a redundant fixed-point
application is rejected. At the φ₄ atom with index ω^ω the
signed finite diagram stops at the exact cap. -/
theorem mixed_level_controls :
    sample.all valid=true ∧
    less firstZeta aboveZetaEpsilon=true ∧
    less aboveZetaEpsilon firstZeta=false ∧
    valid (.atom 0 firstZeta)=false ∧
    addBit high high (.node high 2 .zero)=true ∧
    rowOne high capped=true ∧ rowOne high pastCap=false ∧
    ∃ b, signedWindow sample=some b ∧
      (b.firstRow.getD 4 []).getD 6 false=true ∧
      (b.firstRow.getD 4 []).getD 7 false=false ∧
      ((b.adding.getD 4 []).getD 4 []).getD 5 false=true := by
  let b : SignedBits := (signedWindow sample).getD ⟨[],[],[]⟩
  refine ⟨by cbv,by cbv,by cbv,by cbv,by cbv,by cbv,by cbv,?_⟩
  exact ⟨b,by unfold b <;> cbv,by unfold b <;> cbv,by unfold b <;> cbv,by unfold b <;> cbv⟩

theorem high_index_is_omega_power : eval omegaIndex=(ω:O)^ω := by
  have oneOk : one.Good := (valid_iff one).mp (by cbv)
  have p := (power_spec (power_spec oneOk).1).2
  have e : eval (power one)=(ω:O) := by
    rw [(power_spec oneOk).2]
    have f : eval one=1 := by simp [one,eval]
    rw [f,opow_one]
  rw [e] at p
  exact p

theorem exact_high_signed_boundary {R : Rows} (hR : presents (·≤1) true R) :
    R 1 (eval high) (eval capped) ∧ ¬R 1 (eval high) (eval pastCap) := by
  have h : high.Good := (valid_iff high).mp (by cbv)
  have c : capped.Good := (valid_iff capped).mp (by cbv)
  have p : pastCap.Good := (valid_iff pastCap).mp (by cbv)
  refine ⟨(rowOne_spec hR h c).mp (by cbv),fun e=>?_⟩
  have yes := (rowOne_spec hR h p).mpr e
  rw [show rowOne high pastCap=false by cbv] at yes
  contradiction

#print axioms mixed_level_controls
#print axioms exact_high_signed_boundary
end LogicUnity.CrossRepo.EffectiveFiniteVeblen
