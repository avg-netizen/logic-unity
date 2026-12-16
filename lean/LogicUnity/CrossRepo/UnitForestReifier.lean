import LogicUnity.CrossRepo.UnitForestNF
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

namespace LogicUnity.CrossRepo.UnitForestReifier

open Ordinal Order LogicUnity.TrackA LogicUnity.CrossRepo.UnitForestNF
open scoped Ordinal

def oneU : U := .child .nil .nil

def startEps : U := .unit .nil oneU

theorem t_oneU : oneU.t = 1 := by simp [oneU,U.t]
theorem t_startEps : startEps.t = ε₀ := by
  simp only [startEps,U.t,t_oneU]
  exact J_one_zero

mutual
/-- Append the value of the written sum to the base. -/
def appendValue : NF → U → U
  | .nil, b => b
  | .pow e r, b => appendValue r (.child b (appendValue e .nil))
  | .eps i r, b => appendValue r (.child b (appendIndex i startEps))
/-- If the base has valuation ε_ζ, add the written sum to its epsilon
index. The initial epsilon is already supplied, so no predecessor/trichotomy
test on the index is performed. -/
def appendIndex : NF → U → U
  | .nil, b => b
  | .pow e r, b => appendIndex r (.unit b (appendValue e oneU))
  | .eps i r, b => appendIndex r (.unit b (.child oneU (appendIndex i startEps)))
end

mutual
theorem t_appendValue : ∀ (a : NF) (b : U),
    (appendValue a b).t = b.t + a.val
  | .nil, b => by simp [appendValue,NF.val]
  | .pow e r, b => by
    rw [appendValue,t_appendValue r,U.t,t_appendValue e]
    simp [U.t,NF.val,add_assoc]
  | .eps i r, b => by
    rw [appendValue,t_appendValue r,U.t,t_appendIndex i startEps 0 t_startEps,
      zero_add,omega0_opow_epsilon]
    simp [NF.val,add_assoc]

theorem t_appendIndex : ∀ (a : NF) (b : U) (z : Ordinal.{0}),
    b.t = ε_ z → (appendIndex a b).t = ε_ (z + a.val)
  | .nil, b, z, hb => by simpa [appendIndex,NF.val] using hb
  | .pow e r, b, z, hb => by
    have hx : (U.unit b (appendValue e oneU)).t = ε_ (z + ω^e.val) := by
      rw [U.t,t_appendValue e,t_oneU,hb,J_eps]
    rw [appendIndex,t_appendIndex r _ _ hx]
    simp [NF.val,add_assoc]
  | .eps i r, b, z, hb => by
    have hx : (U.unit b (U.child oneU (appendIndex i startEps))).t =
        ε_ (z + ε_ i.val) := by
      rw [U.t,U.t,t_oneU,t_appendIndex i startEps 0 t_startEps,
        zero_add,omega0_opow_epsilon,hb,J_eps,omega0_opow_epsilon]
    rw [appendIndex,t_appendIndex r _ _ hx]
    simp [NF.val,add_assoc]
end

theorem appendValue_ne_nil : ∀ (a : NF) (b : U), b ≠ .nil →
    appendValue a b ≠ .nil
  | .nil, b, hb => hb
  | .pow e r, b, _ => appendValue_ne_nil r _ (by simp)
  | .eps i r, b, _ => appendValue_ne_nil r _ (by simp)

mutual
theorem appendValue_stable : ∀ (a : NF) (b : U), b.steps = 0 →
    (appendValue a b).steps = 0
  | .nil, b, hb => hb
  | .pow e r, b, _ =>
    appendValue_stable r _ (appendValue_stable e .nil rfl)
  | .eps i r, b, _ =>
    appendValue_stable r _ (appendIndex_stable i startEps (by decide))

theorem appendIndex_stable : ∀ (a : NF) (b : U), b.steps = 0 →
    (appendIndex a b).steps = 0
  | .nil, b, hb => hb
  | .pow e r, b, _ => by
    apply appendIndex_stable r
    rw [U.steps_unit_of_ne (appendValue_ne_nil e oneU (by simp [oneU]))]
    exact appendValue_stable e oneU rfl
  | .eps i r, b, _ => by
    apply appendIndex_stable r
    rw [U.steps_unit_of_ne (by simp)]
    exact appendIndex_stable i startEps (by decide)
end

def decode (a : NF) : U := appendValue a .nil

theorem decode_stable (a : NF) : (decode a).steps = 0 := appendValue_stable a _ rfl

theorem decode_val (a : NF) : (decode a).t = a.val := by
  simp [decode,t_appendValue,U.t]

theorem roundTrip {a : NF} (ha : a.Norm) : evalU (decode a) = a :=
  NF.val_inj (evalU_spec _).1 ha ((evalU_spec _).2.trans (decode_val _))

theorem compare_decode {a b : NF} (ha : a.Norm) (hb : b.Norm) :
    cmpU (decode a) (decode b) = NF.cmp a b := by
  rw [cmpU_spec,decode_val,decode_val,NF.cmp_spec a b ha hb]

/-- A simple linear bound on the number of constructors produced. -/
def forestSize : U → ℕ
  | .nil => 0
  | .child i k => forestSize i + forestSize k + 1
  | .unit i l => forestSize i + forestSize l + 1

theorem size_oneU : forestSize oneU = 1 := rfl
theorem size_startEps : forestSize startEps = 2 := rfl

def codeSize : NF → ℕ
  | .nil => 0
  | .pow e r => codeSize e + codeSize r + 1
  | .eps i r => codeSize i + codeSize r + 1

mutual
theorem size_appendValue : ∀ (a : NF) (b : U),
    forestSize (appendValue a b) ≤ forestSize b + 5 * codeSize a
  | .nil, b => by simp [appendValue,codeSize]
  | .pow e r, b => by
    simp only [appendValue,codeSize]
    have hr := size_appendValue r (.child b (appendValue e .nil))
    have he := size_appendValue e .nil
    simp only [forestSize,zero_add] at hr he
    omega
  | .eps i r, b => by
    simp only [appendValue,codeSize]
    have hr := size_appendValue r (.child b (appendIndex i startEps))
    have hi := size_appendIndex i startEps
    rw [size_startEps] at hi
    simp only [forestSize] at hr
    omega

theorem size_appendIndex : ∀ (a : NF) (b : U),
    forestSize (appendIndex a b) ≤ forestSize b + 5 * codeSize a
  | .nil, b => by simp [appendIndex,codeSize]
  | .pow e r, b => by
    simp only [appendIndex,codeSize]
    have hr := size_appendIndex r (.unit b (appendValue e oneU))
    have he := size_appendValue e oneU
    rw [size_oneU] at he
    simp only [forestSize] at hr
    omega
  | .eps i r, b => by
    simp only [appendIndex,codeSize]
    have hr := size_appendIndex r (.unit b (.child oneU (appendIndex i startEps)))
    have hi := size_appendIndex i startEps
    rw [size_startEps] at hi
    simp only [forestSize,size_oneU] at hr
    omega
end

theorem decode_size (a : NF) : forestSize (decode a) ≤ 5 * codeSize a := by
  simpa [decode,forestSize] using size_appendValue a .nil

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

theorem t_repUnit_index (n : ℕ) (b l : U) (z e : Ordinal.{0})
    (hb : b.t = ε_ z) (hl : l.t = 1+e) :
    (U.repUnit n b l).t = ε_ (z + ω^e * (n : Ordinal.{0})) := by
  induction n with
  | zero => simpa [U.repUnit] using hb
  | succ n ih =>
    rw [U.repUnit,U.t,hl,ih,J_eps,Nat.cast_succ,mul_add,mul_one,add_assoc]

mutual
/-- The compressed source code uses exact finite multiplicities,
without first materializing a unary normal form. -/
def appendCompactValue : Code → U → U
  | .zero, b => b
  | .eps i, b => .child b (appendCompactIndex i startEps)
  | .node e n r, b => appendCompactValue r (U.rep n b (appendCompactValue e .nil))

def appendCompactIndex : Code → U → U
  | .zero, b => b
  | .eps i, b => .unit b (.child oneU (appendCompactIndex i startEps))
  | .node e n r, b => appendCompactIndex r (U.repUnit n b (appendCompactValue e oneU))
end

mutual
theorem t_appendCompactValue : ∀ (a : Code) (b : U),
    (appendCompactValue a b).t = b.t + eval a
  | .zero, b => by simp [appendCompactValue,eval]
  | .eps i, b => by
    rw [appendCompactValue,U.t,t_appendCompactIndex i startEps 0 t_startEps,
      zero_add,omega0_opow_epsilon]
    rfl
  | .node e n r, b => by
    rw [appendCompactValue,t_appendCompactValue r,U.t_rep,t_appendCompactValue e]
    simp [eval,U.t,add_assoc]

theorem t_appendCompactIndex : ∀ (a : Code) (b : U) (z : Ordinal.{0}),
    b.t = ε_ z → (appendCompactIndex a b).t = ε_ (z + eval a)
  | .zero, b, z, hz => by simpa [appendCompactIndex,eval] using hz
  | .eps i, b, z, hz => by
    rw [appendCompactIndex,U.t,U.t,t_oneU,t_appendCompactIndex i startEps 0 t_startEps,
      zero_add,omega0_opow_epsilon,hz,J_eps,omega0_opow_epsilon]
    rfl
  | .node e n r, b, z, hz => by
    have hl : (appendCompactValue e oneU).t = 1+eval e := by
      rw [t_appendCompactValue e,t_oneU]
    have hrep := t_repUnit_index n b _ z _ hz hl
    rw [appendCompactIndex,t_appendCompactIndex r _ _ hrep]
    simp [eval,add_assoc]
end

def decodeCompact (a : Code) : U := appendCompactValue a .nil

theorem decodeCompact_val (a : Code) : (decodeCompact a).t = eval a := by
  rw [decodeCompact,t_appendCompactValue,U.t,zero_add]

theorem compactCompare {a b : Code} (ha : a.Good) (hb : b.Good) :
    less a b = true ↔ cmpU (decodeCompact a) (decodeCompact b) = .lt := by
  rw [cmpU_spec,decodeCompact_val,decodeCompact_val,compare_lt_iff_lt]
  exact (semantic_lt_and_eq _ _ ha hb).1

theorem sameValue_reified {a : NF} {b : Code} (h : a.val = eval b) :
    (decode a).t = (decodeCompact b).t := by rw [decode_val,decodeCompact_val,h]


end LogicUnity.CrossRepo.UnitForestReifier

#print axioms LogicUnity.CrossRepo.UnitForestReifier.t_appendValue
#print axioms LogicUnity.CrossRepo.UnitForestReifier.t_appendIndex
#print axioms LogicUnity.CrossRepo.UnitForestReifier.roundTrip
#print axioms LogicUnity.CrossRepo.UnitForestReifier.compare_decode
#print axioms LogicUnity.CrossRepo.UnitForestReifier.decode_size
#print axioms LogicUnity.CrossRepo.UnitForestReifier.compactCompare
#print axioms LogicUnity.CrossRepo.UnitForestReifier.sameValue_reified
#print axioms LogicUnity.CrossRepo.UnitForestReifier.decode_stable

