import LogicUnity.CrossRepo.UnitForestSyntacticDescent
import LogicUnity.CrossRepo.UnitForestReifier

namespace LogicUnity.CrossRepo.UnitForestSyntacticReifier

open LogicUnity.TrackA
open EffectiveSelfIndexedEpsilon
open EffectiveSelfIndexedEpsilonOrder
open UnitForestNormalization (normalizeU evaluateJ predecessorIndex)
open UnitForestSyntacticDescent
open UnitForestReifier (appendCompactValue appendCompactIndex decodeCompact oneU startEps)

local notation "one" => EffectiveSelfIndexedEpsilonOrder.oneCode
local notation "next" => EffectiveSelfIndexedEpsilonOrder.nextEpsilonIndex
local notation "ok" => valid
local notation:50 a " ≺ " b => less a b = true

def block (e : Code) (n : ℕ) : Code :=
  if n=0 then .zero else makeNode e n .zero

theorem make_one (e : Code) : makeNode e 1 .zero = power e := by
  cases e <;> simp [makeNode,Code.isAtom,power]

theorem block_valid {e : Code} (h : ok e=true) (n : ℕ) : ok (block e n)=true := by
  by_cases hz : n=0
  · simp [block,hz,valid]
  rw [block,if_neg hz]
  exact makeNode_valid h rfl (Nat.pos_of_ne_zero hz) (zero_lt (power_ne_zero _))

theorem block_succ (e : Code) (n : ℕ) : plus (block e n) (power e) = block e (n+1) := by
  cases n with
  | zero => simp [block,plus_zero_left,make_one]
  | succ n =>
    have nz : block e (n+1) ≠ .zero := by simp [block,makeNode_ne_zero]
    rw [plus_unfold nz (power_ne_zero e)]
    simp [block,makeNode_head,makeNode_coeff,head_power,less_irrefl,power_coeff,power_tail]

theorem block_append {e r : Code} {n : ℕ} (h : ok (.node e n r)=true) :
    plus (block e n) r = .node e n r := by
  obtain ⟨he,hr,hn,lt,no⟩ := valid_node_iff.mp h
  have eq : makeNode e n r = .node e n r := by
    unfold makeNode
    split
    · rename_i y
      simp only [Bool.and_eq_true,decide_eq_true_eq] at y
      exact (no ⟨y.1,y.2.1,y.2.2⟩).elim
    · rfl
  have b : block e n = makeNode e n .zero := if_neg hn.ne'
  by_cases rz : r=.zero
  · subst r
    rw [plus_zero_right,b,eq]
  have zl : r.head ≺ e := (lt_power_iff hr rz e).1 lt
  have nz : block e n ≠ .zero := by rw [b]; exact makeNode_ne_zero _ _ _
  rw [plus_unfold nz rz,b,makeNode_head,makeNode_coeff,less_asymm _ _ zl]
  have neq : e ≠ r.head := by
    intro heq
    rw [heq,less_irrefl] at zl
    contradiction
  simp only [Bool.false_eq_true,if_false,neq,makeNode_tail,plus_zero_left,eq]

theorem one_norm : normalizeU oneU = one := by
  change plus .zero (power .zero) = _
  rw [plus_zero_left]; rfl

theorem start_norm : normalizeU startEps = .eps .zero := by
  change evaluateJ (normalizeU oneU) .zero = _
  rw [one_norm,j_unfold,if_neg one_nz,if_pos rfl]; rfl

theorem norm_rep (i e : U) (n : ℕ) :
    normalizeU (U.rep n i e) = plus (normalizeU i) (block (normalizeU e) n) := by
  induction n with
  | zero => simp [U.rep,block,plus_zero_right]
  | succ n ih =>
    change plus (normalizeU (U.rep n i e)) (power (normalizeU e)) = _
    rw [ih,plus_assoc _ _ _ (norm_valid i) (block_valid (norm_valid e) n)
      (power_valid (norm_valid e)),block_succ]

theorem eps_j_exact {z e : Code} (hz : ok z=true) (he : ok e=true) :
    evaluateJ (plus one e) (.eps z) = .eps (plus z (power e)) := by
  by_cases ez : e=.zero
  · subst e
    rw [plus_zero_right,j_unfold,if_neg one_nz,if_pos rfl]
    rfl
  have nz : plus one e ≠ .zero := plus_ne_zero (.inl one_nz)
  have pos : one ≺ plus one e := by
    have h := plus_lt_right one .zero e oneCode_valid rfl he (zero_lt ez)
    simpa only [plus_zero_right] using h
  have s1 : plus one e≠one := fun eq => by rw [eq,less_irrefl] at pos; contradiction
  have pl := pred_spec (plus_valid one e oneCode_valid he) nz
  have pred : pred1 (plus one e) = e := by
    rcases less_trichotomy (pred1 (plus one e)) e pl.1 he with h|h|h
    · have e' := plus_lt_right one _ _ oneCode_valid pl.1 he h
      rw [pl.2,less_irrefl] at e'
      contradiction
    · exact h
    · have e' := plus_lt_right one _ _ oneCode_valid he pl.1 h
      rw [pl.2,less_irrefl] at e'
      contradiction
  rw [j_unfold,if_neg nz,if_neg s1,←prev_eq s1,pred]
  change Code.eps (plus (plus z one) (power e)) = _
  have od : plus one (power e) = power e := by
    rw [plus_unfold one_nz (power_ne_zero e),head_power]
    change (if less .zero e then _ else _) = _
    rw [if_pos (zero_lt ez)]
  rw [plus_assoc _ _ _ hz oneCode_valid (power_valid he),od]

theorem norm_repUnit (b l : U) {z e : Code} (hz : ok z=true) (he : ok e=true)
    (hb : normalizeU b=.eps z) (hl : normalizeU l=plus one e) (n : ℕ) :
    normalizeU (U.repUnit n b l) = .eps (plus z (block e n)) := by
  induction n with
  | zero => simp [U.repUnit,block,hb,plus_zero_right]
  | succ n ih =>
    change evaluateJ (normalizeU l) (normalizeU (U.repUnit n b l)) = _
    rw [hl,ih,eps_j_exact (plus_valid z _ hz (block_valid he n)) he,
      plus_assoc _ _ _ hz (block_valid he n) (power_valid he),block_succ]

mutual
theorem compact_value_exact (a : Code) (b : U) (hv : ok a=true) :
    normalizeU (appendCompactValue a b) = plus (normalizeU b) a := by
  cases a with
  | zero => simp [appendCompactValue,plus_zero_right]
  | eps i =>
    change plus (normalizeU b) (power (normalizeU (appendCompactIndex i startEps))) = _
    rw [compact_index_exact i startEps hv rfl start_norm,plus_zero_left]
    rfl
  | node e n r =>
    obtain ⟨he,hr,_,_,_⟩ := valid_node_iff.mp hv
    rw [appendCompactValue,compact_value_exact _ _ hr,norm_rep,compact_value_exact e .nil he]
    change plus (plus (normalizeU b) (block (plus .zero e) n)) r = _
    rw [plus_zero_left,plus_assoc _ _ _ (norm_valid b) (block_valid he n) hr,block_append hv]

theorem compact_index_exact (a : Code) (b : U) {z : Code} (hv : ok a=true)
    (hz : ok z=true) (hb : normalizeU b=.eps z) :
    normalizeU (appendCompactIndex a b) = .eps (plus z a) := by
  cases a with
  | zero => simp [appendCompactIndex,hb,plus_zero_right]
  | eps i =>
    change evaluateJ (plus (normalizeU oneU) (power (normalizeU (appendCompactIndex i startEps)))) _ = _
    rw [one_norm,compact_index_exact i startEps hv rfl start_norm,plus_zero_left,hb]
    change evaluateJ (plus one (.eps i)) (.eps z) = _
    exact eps_j_exact hz hv
  | node e n r =>
    obtain ⟨he,hr,_,_,_⟩ := valid_node_iff.mp hv
    rw [appendCompactIndex,compact_index_exact r _ hr (plus_valid z _ hz (block_valid he n))
      (norm_repUnit b _ hz he hb (by rw [compact_value_exact e oneU he,one_norm]) n)]
    rw [plus_assoc _ _ _ hz (block_valid he n) hr,block_append hv]
end

theorem compact_roundTrip {a : Code} (h : ok a=true) :
    normalizeU (decodeCompact a)=a := by
  rw [decodeCompact,compact_value_exact a .nil h]
  exact plus_zero_left a

theorem rep_stable {i c : U} (hi : i.steps=0) (hc : c.steps=0) : ∀ n, (U.rep n i c).steps=0
  | 0 => hi
  | _+1 => hc

theorem repUnit_stable {i l : U} (hi : i.steps=0) (hl : l.steps=0) (hn : l ≠ .nil) :
    ∀ n, (U.repUnit n i l).steps=0
  | 0 => hi
  | _+1 => (U.steps_unit_of_ne hn).trans hl

theorem compact_append_ne (a : Code) (b : U) (h : b ≠ .nil) :
    appendCompactValue a b ≠ .nil := by
  induction a generalizing b with
  | zero => exact h
  | eps i => simp [appendCompactValue]
  | node e n r _ ih =>
    rw [appendCompactValue]
    refine ih _ ?_
    cases n <;> simp [U.rep,h]

mutual
theorem compact_value_stable (a : Code) (b : U) (h : b.steps=0) :
    (appendCompactValue a b).steps=0 := by
  cases a with
  | zero => exact h
  | eps i => exact compact_index_stable i startEps rfl
  | node e n r =>
    exact compact_value_stable r _ (rep_stable h (compact_value_stable e .nil rfl) n)

theorem compact_index_stable (a : Code) (b : U) (h : b.steps=0) :
    (appendCompactIndex a b).steps=0 := by
  cases a with
  | zero => exact h
  | eps i => exact compact_index_stable i startEps rfl
  | node e n r =>
    exact compact_index_stable r _ (repUnit_stable h (compact_value_stable e oneU rfl)
      (compact_append_ne e oneU (by simp [oneU])) n)
end

theorem compact_stable_right_inverse {a : Code} (h : ok a=true) :
    normalizeU (decodeCompact a) = a ∧ (decodeCompact a).steps = 0 :=
  ⟨compact_roundTrip h,compact_value_stable a .nil rfl⟩

end LogicUnity.CrossRepo.UnitForestSyntacticReifier
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticReifier.eps_j_exact
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticReifier.compact_value_exact
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticReifier.compact_index_exact
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticReifier.compact_stable_right_inverse
