import LogicUnity.CrossRepo.IV6CapCorridorSupply

/-! A normalized single-atom expression for every finite successor
of an omega-multiple power. Trial assignment of that epsilon atom
substitutes its new value exactly, not just a lower bound. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
universe u
private abbrev O := Ordinal.{0}
variable {R : Rows}

namespace CanonicalBracketTerm

def one {ι : Type u} : EpsTerm ι := .node .zero 1 .zero

def scalar {ι : Type u} (x : ι) : ℕ→EpsTerm ι
  | 0=>.zero
  | 1=>.eps x
  | n+2=>.node (.eps x) (n+2) .zero

def exponent {ι : Type u} (x : ι) (k j : ℕ) : EpsTerm ι :=
  .node (.node (.eps x) 1 one) k (scalar x j)

def power {ι : Type u} (x : ι) (k j : ℕ) : EpsTerm ι :=
  .node (exponent x k j) 1 .zero

theorem scalar_spec {ι : Type u} {f : ι→O} (x : ι) (e : (ω:O)^(f x)=f x) (j : ℕ) :
    (scalar x j).Valid f ∧ (scalar x j).val f=f x*j := by
  rcases j with _|_|j
  · simp [scalar,EpsTerm.val,EpsTerm.Valid]
  · simp [scalar,EpsTerm.val,EpsTerm.Valid]
  · constructor
    · refine ⟨trivial,trivial,by omega,by simpa [EpsTerm.val,e] using epsilon_pos e,?_⟩
      exact fun h=>by omega
    · simp only [scalar,EpsTerm.val,e,add_zero]

theorem exponent_spec {ι : Type u} {f : ι→O} (x : ι) (e : (ω:O)^(f x)=f x)
    {k : ℕ} (kp : 0<k) (j : ℕ) :
    (exponent x k j).Valid f ∧ (exponent x k j).val f=multipleSuccessorExponent (f x) k j := by
  let a := f x
  let S := EpsTerm.node (.eps x) 1 one
  have a1 : (1:O)<a := one_lt_omega0.trans (omega_lt_of_epsilon e)
  have oneV : (one (ι:=ι)).Valid f := by simp [one,EpsTerm.Valid,EpsTerm.val,EpsTerm.IsAtom]
  have SV : S.Valid f := by
    have nz : (one : EpsTerm ι)≠.zero := by simp [one]
    refine ⟨trivial,oneV,by decide,?_,?_⟩
    · simpa [one,EpsTerm.val,e] using a1
    · exact fun h=>nz h.2.2
  have SE : S.val f=a+1 := by simp [S,one,EpsTerm.val,e,a]
  have Sω : (ω:O)^(S.val f)=a*ω := by rw [SE,opow_add_one,e]
  obtain ⟨T,TE⟩ := scalar_spec x e j
  refine ⟨⟨SV,T,kp,?_ ,?_⟩,?_⟩
  · rw [TE]
    change a*(j:O)<(ω:O)^(S.val f)
    rw [Sω]
    exact (isNormal_mul_right (epsilon_pos e)).strictMono (natCast_lt_omega0 j)
  · exact fun h=>h.1
  · change (ω:O)^(S.val f)*k+(scalar x j).val f=_
    rw [Sω,TE,multipleSuccessorExponent,mul_add,mul_assoc]

theorem power_spec {ι : Type u} {f : ι→O} (x : ι) (e : (ω:O)^(f x)=f x)
    {k : ℕ} (kp : 0<k) (j : ℕ) :
    (power x k j).Valid f ∧ (power x k j).val f=multipleSuccessorPower (f x) k j := by
  obtain ⟨V,E⟩ := exponent_spec x e kp j
  refine ⟨⟨V,trivial,by decide,opow_pos _ omega0_pos,fun h=>h.1⟩,?_⟩
  simp only [power,EpsTerm.val,Nat.cast_one,mul_one,add_zero,E,←multipleSuccessorPower_as_pure e]

end CanonicalBracketTerm

theorem canonical_epsilon_code_power (x : EpsilonAtom) {k : ℕ} (kp : 0<k) (j : ℕ) :
    EpsTerm.code (multipleSuccessorPower x.val k j)=CanonicalBracketTerm.power x k j := by
  obtain ⟨V,E⟩ := CanonicalBracketTerm.power_spec (f:=Subtype.val) x x.property kp j
  exact (EpsTerm.compare_valid (f:=Subtype.val) (fun _ _ h=>h) (fun z=>z.property) _ _
    (EpsTerm.code_valid _) V).2.mp ((EpsTerm.val_code _).trans E.symm)

theorem trial_moves_canonical_power {a d y : O} {F : Finset O}
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O)
    (ey : (ω:O)^y=y) {k : ℕ} (kp : 0<k) (j : ℕ) :
    (EpsTerm.code (multipleSuccessorPower i.val.val.val k j)).val (localTrialAtoms a d F i prev y)=
      multipleSuccessorPower y k j := by
  let x := i.val.val
  have H : localTrialAtoms a d F i prev y x=y := by
    dsimp only [x,localTrialAtoms]
    rw [dif_pos rfl]
  rw [canonical_epsilon_code_power (x:=x) kp]
  have K := CanonicalBracketTerm.power_spec (f:=localTrialAtoms a d F i prev y) x
      (show (ω:O)^(localTrialAtoms a d F i prev y x)=localTrialAtoms a d F i prev y x by rwa [H])
      kp j
  exact K.2.trans (congrArg (fun z=>multipleSuccessorPower z k j) H)

def HasCanonicalFiniteBrackets (hR : presents (·≤1) true R) (a : O) (F : Finset O) : Prop :=
  ∀ i : SelectedAbove a F,
    let x := i.val.val.val
    ∃ j : ℕ,
      (∀ z∈F,x∈F → z ≤ insideCap hR a 1 x →
        (∀ t∈F,t ≤ insideCap hR a 1 x → t≤z) →
          z=multipleSuccessorPower x 2 (j+2)) ∧
      (∀ z∈F,x∈F → insideCap hR a 1 x < z → z < nextEpsLevel hR x 0 →
        (∀ t∈F,insideCap hR a 1 x < t → z≤t) →
          z=multipleSuccessorPower x 2 (j+3))

theorem selected_brackets_of_canonical_finite_tests (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (ed : (ω:O)^d=d)
    (hF : ∀ x∈F,x < nextEpsLevel hR a 1)
    (old : ∀ i∈selectedEpsilonSupport a F,i.val<a → i.val<d)
    (can : HasCanonicalFiniteBrackets hR a F) :
    ∃ move, SelectedLocalEpsilonBrackets hR a d F move := by
  apply selected_local_epsilon_brackets_of_admissible_supply hR ed hF old
  apply admissible_local_epsilon_supply_of_corridors hR
  intro B P i prev _
  obtain ⟨j,L,U⟩ := can i
  refine ⟨_,_,finite_tower_corridor hR d j,?_⟩
  dsimp only [LocalCapCorridorFits]
  intro y _ _ ey
  refine ⟨?_,?_⟩
  · intro z zF xF zc last
    rw [L z zF xF zc last,trial_moves_canonical_power i prev ey (by decide : 0<(2:ℕ))]
  · intro z zF xF cz close first
    rw [U z zF xF cz close first,trial_moves_canonical_power i prev ey (by decide : 0<(2:ℕ))]

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.trial_moves_canonical_power

#print axioms LogicUnity.CrossRepo.selected_brackets_of_canonical_finite_tests
