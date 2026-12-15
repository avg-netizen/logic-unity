import LogicUnity.CrossRepo.DeepTermMixedStemWitness

/-! Enforced mixed-stem acceptance gate.

Typed contracts pin the intended quantifiers and domain restrictions. Guarded
executions check both admitted examples and genuine parser boundaries. Every
constant in all three new namespaces, including private and compiler-generated
constants, is checked transitively against the three standard permitted axioms.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStemAudit

open Ordinal
open DeepItems (Term Items Roots Forest Body)
open DeepTermCompare (root TermCall)
open DeepTermCompare6 (TC)
open DeepTermCompare7 (nfV InV C₁ u₀ u₁)
open DeepTermSuccessorStemCompare (InS)
open DeepTermMixedStem
open DeepTermMixedStemCompare

theorem complete_contract {l : Forest} {K : List (TC × TC)} {γ α : TC}
    (h : mst l = some (K,γ,α)) (x : TC) :
    ∃ c, readMixed l x = some c := readMixed_complete h x

theorem exact_value_contract {t : Term z} {c : TC} (h : nfM t = some c) :
    c.Good ∧ TransfiniteVeblenCode.eval c = t.eval.val := nfM_spec t h

theorem preservation_contract {t : Term z} {c : TC}
    (h : DeepTermSuccessorStemCompare.nfS t = some c) : nfM t = some c :=
  nfM_of_nfS h

theorem limit_call_contract {i : Items} {l : Forest} {b : Body} {g0 v γ α : TC}
    {n : ℕ} {K : List (TC × TC)} (hi : InM i = true)
    (hb : (nfV b).ch = some (g0,n,v))
    (hm : mst (Term.mark l (.node b .nil)) = some (K,γ,α)) (m : ℕ) :
    TermCall (root (.unit i (.mark l (.node b .nil))))
      (root (.unit i (Term.rep (fun j => Term.mark j b) (2^(m+1)) l))) ∧
    InM (root (.unit i (Term.rep (fun j => Term.mark j b) (2^(m+1)) l))) = true :=
  markLeaf_call_inM hi hb hm m

theorem copy_contract {i : Items} {l : Forest} {b : Body} {g0 γ α : TC}
    {n : ℕ} {K : List (TC × TC)} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0,n,.zero)) (h0 : stemC g0 n ≠ .zero)
    (hm : mst (Term.mark l (.copy b .nil)) = some (K,γ,α)) :
    InM (Term.unit i (.mark l (.node b i))) = true := copy_move_inM hi hb h0 hm

theorem source_extension_contract :
    ∃ t u : Roots, InS t = true ∧ TermCall t u ∧ InM u = true ∧ InS u = false :=
  mixed_strict_extension

theorem rank_bound_contract {t : Roots} (h : InM t = true) {α : Ordinal.{0}}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α) :
    α < longMinimum 1 := rank_lt_L1 h ha

/-- info: true -/
#guard_msgs in
#eval InM (root mixedCall)
/-- info: false -/
#guard_msgs in
#eval InS (root mixedCall)
/-- info: Ordering.eq -/
#guard_msgs in
#eval cmpM (root mixedCall) (root u₁)
/-- info: Ordering.lt -/
#guard_msgs in
#eval cmpM (root mixedCall) (root u₀)

/- Positive final stems are required. -/
/-- info: false -/
#guard_msgs in
#eval (mst (Term.mark .nil .nil : Forest)).isSome

/- Increasing adjacent stems are rejected. -/
/-- info: false -/
#guard_msgs in
#eval (mst (Term.mark (Term.mark .nil (.copy .nil DeepTermCompare6.k1)) C₁ : Forest)).isSome

/- The new literal target has decreasing stems ω+1, ω. -/
/-- info: true -/
#guard_msgs in
#eval (mst (Term.mark (Term.mark .nil C₁)
  (.node (.copy .nil DeepTermCompare6.k1) .nil) : Forest)).isSome

def leafSample (m : ℕ) : Items :=
  .unit .nil (Term.rep (fun j => Term.mark j (.copy .nil DeepTermCompare6.k1))
    (2^m) (.mark .nil C₁))

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [0,1,2,3].map (fun m => InM (root (leafSample m)))
/-- info: [Ordering.lt, Ordering.lt, Ordering.lt, Ordering.lt] -/
#guard_msgs in
#eval [0,1,2,3].map (fun m => cmpM (root (leafSample m)) (root mixedCall))
/-- info: true -/
#guard_msgs in
#eval InM (root (Term.unit mixedCall (.mark .nil C₁)))
/-- info: true -/
#guard_msgs in
#eval InM (root (Term.om mixedCall))

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.DeepTermMixedStem,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare,
    `LogicUnity.CrossRepo.DeepTermMixedStemAudit]
  let required := #[
    `LogicUnity.CrossRepo.DeepTermMixedStem.epsilonBase_AK,
    `LogicUnity.CrossRepo.DeepTermMixedStem.MInv.base,
    `LogicUnity.CrossRepo.DeepTermMixedStem.MInv.next_of_limit_stem,
    `LogicUnity.CrossRepo.DeepTermMixedStem.MInv.next_of_limit_count,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mst_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStem.prefix_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mst_mark_prefix,
    `LogicUnity.CrossRepo.DeepTermMixedStem.readMixed_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStem.readMixed_complete,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mixed_value_coded,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mst_lower_body,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mst_change_count,
    `LogicUnity.CrossRepo.DeepTermMixedStem.mst_repeat,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.nfM_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.nfM_of_nfS,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.inS_inM,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.nfMc_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.cmpM_spec,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.cmpM_rank,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.rank_lt_L1,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.mixed_unit_inM,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.markLeaf_call_inM,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.copy_move_inM,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.mixed_is_call,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.root_mixed_inM,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.root_mixed_not_inS,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.mixed_strict_extension,
    `LogicUnity.CrossRepo.DeepTermMixedStemCompare.mixed_cmp_eq]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  let mut privateChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name,info) in env.constants.toList do
      let visible := privateToUserName name
      if taskPrefix.isPrefixOf visible then
        if let .axiomInfo _ := info then
          throwError "New axiom declaration: {name}"
        let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected transitive axioms in {name}: {unexpected}"
        if info.isTheorem then
          theoremChecked := theoremChecked + 1
        if visible != name then
          privateChecked := privateChecked + 1
        namespaceCount := namespaceCount + 1
    if namespaceCount = 0 then
      throwError "Empty audit namespace: {taskPrefix}"
    logInfo m!"Mixed-stem audit: {namespaceCount} constants in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "Fewer constants than required interfaces"
  logInfo m!"Mixed-stem audit passed: {checked} constants, {theoremChecked} theorems, {privateChecked} private constants, {required.size} required interfaces; allowed propext, Classical.choice, Quot.sound"

end LogicUnity.CrossRepo.DeepTermMixedStemAudit
