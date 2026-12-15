import LogicUnity.CrossRepo.Gain2PNMaterial
import LogicUnity.CrossRepo.Gain2PNObstruction
import Lean

/-! Enforced acceptance gate for concrete PN closure, exact material adaptation,
hereditary-carrier repair and the raw-PN obstruction. -/

open Ordinal
open LogicUnity.CrossRepo
open Gain2Body Gain2BodyForest Gain2PNUniform Gain2PNHereditary Gain2PNMaterial

example {X : Type 1} (S : SupBase X) :
    (pnSupBase S).base = pnBase S.base := pnSupBase_base

example {X : Type 1} (S : SupBase X) (r : ℕ) :
    (towerBase S (r+1)).base = pnBase (towerBase S r).base := rfl

example {X : Type 1} (S : SupBase X) (a : ℕ → O) (c : Cn)
    (d : ℕ) (F : Fn X (d+1)) (hF : HM S (d+1) F) (hI : Infl S d F) :
    LeH S (d+1) (Ch S.base (cAtoms S a) c d F) (itT S d F (ω ^ ov a c)) :=
  (Ch_uniform a c d F hF hI).1

example (a : ℕ → O) (c : Cn) (d : ℕ) (F : Fn (PN O) (d+1))
    (hF : HM (pnSupBase ordinalBase) (d+1) F)
    (hI : Infl (pnSupBase ordinalBase) d F) :
    LeH (pnSupBase ordinalBase) (d+1)
      (Ch (pnBase ordBase) (cAtoms (pnSupBase ordinalBase) a) c d F)
      (itT (pnSupBase ordinalBase) d F (ω ^ ov a c)) :=
  (Ch_uniform a c d F hF hI).1

example :
    Normalizes (.unit (.unit .nil .nil) .nil) none
      (.node (.node .nil .nil) (.node .nil .nil)) :=
  .unit0_none (.unit0_none (.nil none))

example (cap : ℕ) :
    Normalizes (.unit (.unit .nil .nil) .nil) (some cap)
      (.req cap (.req cap .nil .nil) (.req cap .nil .nil)) :=
  .unit0_some cap (.unit0_some cap (.nil (some cap)))

example (Atm : AtomFam) (n : ℕ) (X : Type 1) (S : Base X)
    {t : Tm .it} {own : Option ℕ} {c : Cn} (h : Normalizes t own c) :
    sem Atm t n own X S = fun e => Num S (Atm X S) c e :=
  normalizes_sem h Atm n X S

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) (n : ℕ) (i : Tm .it)
    (hi : GoodPN S (sem Atm i n none X S.base)) :
    GoodPN S (sem Atm (.unit i .nil) n none X S.base) :=
  unit0_good S Atm n none (ownerGood_none Atm) i hi

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) (a : ℕ → O)
    (hAtm : Atm (PN X) (pnBase S.base) = cAtoms (pnSupBase S) a)
    {L : Tm .it} {c : Cn} (hL : Normalizes L none c) (n : ℕ)
    (hcap : ov a c ≤ a (n-1)) :
    LeH (pnSupBase S) 2
      (sem Atm L n none (PN X) (pnBase S.base) 2
        (P (pnBase S.base) 1) (P (pnBase S.base) 0))
      (Atm (PN X) (pnBase S.base) (n-1) 1 (P (pnBase S.base) 0)) :=
  mark0_material_bound S Atm a hAtm hL n hcap

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) (a : ℕ → O)
    (hAtm : Atm (PN X) (pnBase S.base) = cAtoms (pnSupBase S) a)
    {L : Tm .it} {c : Cn} (hL : Normalizes L none c) (n : ℕ)
    (hcap : ov a c ≤ a (n-1)) :
    LeH (pnSupBase S) 3
      (sem Atm L n none (PN X) (pnBase S.base) 3
        (P (pnBase S.base) 2) (P (pnBase S.base) 1))
      (cstep Atm S.base n) :=
  copy_material_bound S Atm a hAtm hL n hcap

example {X : Type 1} (S : SupBase X) (r : ℕ) (Atm : AtomFam) (a : ℕ → O)
    (hAtm : Atm (Tower X r) (towerBase S r).base = cAtoms (towerBase S r) a)
    {L : Tm .it} {own : Option ℕ} {c : Cn} (hL : Normalizes L own c)
    (n d cap : ℕ) (G : Fn (Tower X r) (d+1))
    (hG : HM (towerBase S r) (d+1) G) (hI : Infl (towerBase S r) d G)
    (hcap : ov a c ≤ a cap) :
    LeH (towerBase S r) (d+1)
      (sem Atm L n own (Tower X r) (towerBase S r).base (d+1)
        (P (towerBase S r).base d) G)
      (Atm (Tower X r) (towerBase S r).base cap d G) :=
  tower_material_bound S r Atm a hAtm hL n d cap G hG hI hcap

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) (a : ℕ → O)
    (hAtm : Atm X S.base = cAtoms S a)
    {i L : Tm .it} {own : Option ℕ} {ci cL : Cn}
    (hi : Normalizes i own ci) (hL : Normalizes L none cL)
    (n d cap : ℕ) (hcap : ov a cL ≤ a cap) (G : Fn X (d+1))
    (hG : HM S (d+1) G) (hI : Infl S d G) (x : Fn X d) (hx : HM S d x) :
    LeH S d (sem Atm (.node i L) n own X S.base d G x)
      (sem Atm (.req cap i .nil) n own X S.base d G x) :=
  reqLeaf_normalized_move S Atm a hAtm hi hL n d cap hcap G hG hI x hx

example {X : Type 1} (S : SupBase X) (a : ℕ → O) (c : Cn) :
    GoodPN S (fun e => Num S.base (cAtoms S a) c e) :=
  const_numeral_good a c

example {X : Type 1} (S : SupBase X) :
    (hpnSupBase S).base = hpnBase S := hpnSupBase_base

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) :
    HM (hpnSupBase S) 1 (forestNilHPN Atm S none (ownerGood_none Atm)) :=
  forestNilHPN_none_HM Atm

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) (a : ℕ → O)
    (hAtm : Atm X S.base = cAtoms S a) (cap : ℕ) :
    HM (hpnSupBase S) 1
      (forestNilHPN Atm S (some cap) (ownerGood_const Atm a hAtm (some cap))) :=
  forestNilHPN_HM Atm (some cap) (ownerGood_const Atm a hAtm (some cap))

example (Atm : AtomFam) (n : ℕ) :
    ¬ HM (pnSupBase ordinalBase) 1 (sem Atm (.nil : Tm .fo) n none O ordBase) :=
  Gain2PNObstruction.sem_nil_forest_not_HM Atm n

example (Atm : AtomFam) :
    (pnBase ordBase).le Gain2PNObstruction.low Gain2PNObstruction.high ∧
      forestNil Atm ordBase none Gain2PNObstruction.low 0 succF zeroF = (3 : O) ∧
      forestNil Atm ordBase none Gain2PNObstruction.high 0 succF zeroF = (2 : O) :=
  ⟨Gain2PNObstruction.low_le_high, Gain2PNObstruction.forestNil_low Atm succF zeroF,
    Gain2PNObstruction.forestNil_high Atm succF zeroF⟩

example :
    ¬ GoodPN ordinalBase Gain2PNObstruction.low ∧
      ¬ GoodPN ordinalBase Gain2PNObstruction.high :=
  ⟨Gain2PNObstruction.low_not_good, Gain2PNObstruction.high_not_good⟩

example {X : Type 1} (S : SupBase X) (Atm : AtomFam) {N M : PN X}
    (hN : GoodPN S N) (hM : GoodPN S M) (h : LePN S N M) :
    LePN S (forestNil Atm S.base none N) (forestNil Atm S.base none M) :=
  forestNil_mono Atm none (ownerGood_none Atm) hN hM h


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Name := #[`LogicUnity.CrossRepo.Gain2PNUniform, `LogicUnity.CrossRepo.Gain2PNHereditary, `LogicUnity.CrossRepo.Gain2PNMaterial, `LogicUnity.CrossRepo.Gain2PNObstruction]
  let required : Array Name := #[
    `LogicUnity.CrossRepo.Gain2PNUniform.ordinalBase,
    `LogicUnity.CrossRepo.Gain2PNUniform.pnSupBase,
    `LogicUnity.CrossRepo.Gain2PNUniform.pnSupBase_base,
    `LogicUnity.CrossRepo.Gain2PNUniform.towerBase,
    `LogicUnity.CrossRepo.Gain2PNUniform.towerBase_succ,
    `LogicUnity.CrossRepo.Gain2PNUniform.itT_P,
    `LogicUnity.CrossRepo.Gain2PNUniform.Ch_uniform,
    `LogicUnity.CrossRepo.Gain2PNUniform.HM_cAtoms,
    `LogicUnity.CrossRepo.Gain2PNUniform.HM_itT_operator,
    `LogicUnity.CrossRepo.Gain2PNHereditary.Ch_HM,
    `LogicUnity.CrossRepo.Gain2PNHereditary.Num_HM,
    `LogicUnity.CrossRepo.Gain2PNHereditary.numeral_good,
    `LogicUnity.CrossRepo.Gain2PNHereditary.const_numeral_good,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNil_good,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNil_mono,
    `LogicUnity.CrossRepo.Gain2PNHereditary.ownerGood_none,
    `LogicUnity.CrossRepo.Gain2PNHereditary.ownerGood_const,
    `LogicUnity.CrossRepo.Gain2PNHereditary.hpnSupBase,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNilHPN,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNilHPN_val,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNilHPN_HM,
    `LogicUnity.CrossRepo.Gain2PNHereditary.forestNilHPN_none_HM,
    `LogicUnity.CrossRepo.Gain2PNMaterial.Num_P_eq_Ch,
    `LogicUnity.CrossRepo.Gain2PNMaterial.normalizes_sem,
    `LogicUnity.CrossRepo.Gain2PNMaterial.normalizes_good,
    `LogicUnity.CrossRepo.Gain2PNMaterial.unit0_good,
    `LogicUnity.CrossRepo.Gain2PNMaterial.unit0_mono,
    `LogicUnity.CrossRepo.Gain2PNMaterial.embed_normalizes,
    `LogicUnity.CrossRepo.Gain2PNMaterial.sem_embed,
    `LogicUnity.CrossRepo.Gain2PNMaterial.material_exponent_bound,
    `LogicUnity.CrossRepo.Gain2PNMaterial.material_atom_bound,
    `LogicUnity.CrossRepo.Gain2PNMaterial.reqLeaf_normalized_move,
    `LogicUnity.CrossRepo.Gain2PNMaterial.mark0_material_bound,
    `LogicUnity.CrossRepo.Gain2PNMaterial.copy_material_bound,
    `LogicUnity.CrossRepo.Gain2PNMaterial.tower_material_bound,
    `LogicUnity.CrossRepo.Gain2PNObstruction.low_le_high,
    `LogicUnity.CrossRepo.Gain2PNObstruction.forestNil_low,
    `LogicUnity.CrossRepo.Gain2PNObstruction.forestNil_high,
    `LogicUnity.CrossRepo.Gain2PNObstruction.forestNil_not_pointwise_mono,
    `LogicUnity.CrossRepo.Gain2PNObstruction.forestNil_not_HM,
    `LogicUnity.CrossRepo.Gain2PNObstruction.sem_nil_forest_not_HM,
    `LogicUnity.CrossRepo.Gain2PNObstruction.low_level_one_not_HM,
    `LogicUnity.CrossRepo.Gain2PNObstruction.low_not_good,
    `LogicUnity.CrossRepo.Gain2PNObstruction.high_not_good]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let bad := (← collectAxioms name).filter (!allowed.contains ·)
      unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
    | _ => throwError "Required interface missing: {name}"
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  let mut privateCount : Nat := 0
  for taskPrefix in prefixes do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name || taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then throwError "Declared axiom: {name}"
        if info.isTheorem then theoremCount := theoremCount + 1
        if info.isTheorem || info.isDefinition then
          let bad := (← collectAxioms name).filter (!allowed.contains ·)
          unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
          if isPrivateName name then privateCount := privateCount + 1
          count := count + 1
    if count = 0 then throwError "Empty implementation namespace: {taskPrefix}"
    logInfo m!"Gain-2 PN audit: {count} declarations in {taskPrefix}"
    checked := checked + count
  logInfo m!"Gain-2 PN audit passed: {checked} declarations, {theoremCount} theorems, {privateCount} private declarations, {required.size} required interfaces, 20 typed examples; allowed axioms propext, Classical.choice, Quot.sound"
