import LogicUnity.CrossRepo.IV6CanonicalBracketTransport

/-! Actual four-point additive diagrams transfer across first-level
bands. The two non-epsilon endpoints straddle the outgoing cap in
adjacent finite power cuts; the source pair need not be isolated. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem canonical_epsilon_code_power_support (x : EpsilonAtom) {k : ℕ} (kp : 0<k) (j : ℕ) :
    (EpsTerm.code (multipleSuccessorPower x.val k j)).support={x} := by
  rw [canonical_epsilon_code_power x kp]
  rcases j with _|_|j <;>
    simp [CanonicalBracketTerm.power,CanonicalBracketTerm.exponent,CanonicalBracketTerm.scalar,
      CanonicalBracketTerm.one,EpsTerm.support]

noncomputable def canonicalBracketQuartet (a x : O) (j : ℕ) : Finset O :=
  {a,x,multipleSuccessorPower x 2 (j+2),multipleSuccessorPower x 2 (j+3)}

theorem canonical_quartet_support {a x : O} (ea : (ω:O)^a=a) (ex : (ω:O)^x=x) (j : ℕ) :
    selectedEpsilonSupport a (canonicalBracketQuartet a x j)={⟨a,ea⟩,⟨x,ex⟩} := by
  let A : EpsilonAtom := ⟨a,ea⟩
  let X : EpsilonAtom := ⟨x,ex⟩
  have cA : EpsTerm.code a=.eps A := EpsTerm.code_eps A
  have cX : EpsTerm.code x=.eps X := EpsTerm.code_eps X
  have L : (EpsTerm.code (multipleSuccessorPower x 2 (j+2))).support={X} :=
    canonical_epsilon_code_power_support X (by decide) _
  have U : (EpsTerm.code (multipleSuccessorPower x 2 (j+3))).support={X} :=
    canonical_epsilon_code_power_support X (by decide) _
  ext i
  simp [selectedEpsilonSupport,canonicalBracketQuartet,cA,cX,L,U,EpsTerm.support,A,X]

theorem canonical_quartet_has_finite_brackets (hR : presents (·≤1) true R)
    {a x : O} (ea : (ω:O)^a=a) (ex : (ω:O)^x=x) (ax : a<x) (j : ℕ)
    (L : multipleSuccessorPower x 2 (j+2) ≤ insideCap hR a 1 x)
    (U : insideCap hR a 1 x < multipleSuccessorPower x 2 (j+3)) :
    HasCanonicalFiniteBrackets hR a (canonicalBracketQuartet a x j) := by
  classical
  let F := canonicalBracketQuartet a x j
  let lo := multipleSuccessorPower x 2 (j+2)
  let hi := multipleSuccessorPower x 2 (j+3)
  have xl : x<lo := epsilon_lt_multipleSuccessorPower ex (by decide) _
  have loF : lo∈F := by simp [F,lo,canonicalBracketQuartet]
  have hiF : hi∈F := by simp [F,hi,canonicalBracketQuartet]
  intro i
  let z : EpsilonAtom := i.val.val
  have iz : z∈selectedEpsilonSupport a F := i.val.property
  have im : z=⟨a,ea⟩ ∨ z=⟨x,ex⟩ := by
    simpa only [F,canonical_quartet_support ea ex j,Finset.mem_insert,Finset.mem_singleton] using iz
  have X : i.val.val.val=x := by
    rcases im with va|vx
    · have H := congrArg Subtype.val va
      exact (lt_irrefl a ((show a < i.val.val.val from i.property).trans_eq H)).elim
    · exact congrArg Subtype.val vx
  dsimp only
  rw [X]
  refine ⟨j,?_,?_⟩
  · intro z hz _ zc last
    have loz : lo≤z := last lo loF L
    simp only [F,canonicalBracketQuartet,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ((ax.trans xl).not_ge loz).elim
    · exact (xl.not_ge loz).elim
    · rfl
    · exact (U.not_ge zc).elim
  · intro z hz _ cz _ first
    have zh : z≤hi := first hi hiF U
    simp only [F,canonicalBracketQuartet,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact (cz.not_ge (ax.le.trans (xl.le.trans L))).elim
    · exact (cz.not_ge (xl.le.trans L)).elim
    · exact (cz.not_ge L).elim
    · rfl

theorem cofinal_quartet_additive_moves (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d) (j : ℕ) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ x,p<x ∧ a<x ∧ x<b ∧
      ∃ g,EpsilonBandTransport R a d (nextEpsLevel hR d 1) (canonicalBracketQuartet a x j) g := by
  classical
  intro b p pb
  obtain ⟨x,px,ax,xb,ex,L,U⟩ := cofinal_adjacent_finite_tower_brackets hR a j p pb
  let F := canonicalBracketQuartet a x j
  have N := nextEpsLevel_isLeast hR a 1
  have eb : (ω:O)^b=b := level_epsilon 1 N.1.1
  have hF (z : O) (zF : z∈F) : z<b := by
    simp only [F,canonicalBracketQuartet,Finset.mem_insert,Finset.mem_singleton] at zF
    rcases zF with rfl|rfl|rfl|rfl
    · exact N.1.2
    · exact xb
    · exact (multipleSuccessorPower_lt_next ex 2 _).trans (omegaMultiplePower_lt_epsilon ex eb xb 3)
    · exact (multipleSuccessorPower_lt_next ex 2 _).trans (omegaMultiplePower_lt_epsilon ex eb xb 3)
  have old (i : EpsilonAtom) (iF : i∈selectedEpsilonSupport a F) (ia : i.val<a) : i.val<d := by
    rw [canonical_quartet_support ea ex j,Finset.mem_insert,Finset.mem_singleton] at iF
    rcases iF with rfl|rfl
    · exact (lt_irrefl _ ia).elim
    · exact (ax.not_ge ia.le).elim
  obtain ⟨move,M⟩ := selected_brackets_of_canonical_finite_tests hR ed hF old
    (canonical_quartet_has_finite_brackets hR ea ex ax j L U)
  exact ⟨x,px,ax,xb,_,(higherBandCapBrackets_of_selectedAssignment hR 1 ea hF
    (M.to_selected ea)).to_transport hR hF (by simp [F,canonicalBracketQuartet])⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cofinal_quartet_additive_moves
