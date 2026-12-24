import LogicUnity.CrossRepo.RoadCrossRootLeafTree

/-!
# CROSS-ROOT: the exact reader without a budget, in a form that runs

The number `budget U` is far too large to be the length of a list, and `pickT` runs through
`List.range` of its fuel. `pickQ` searches only up to the length of the target, with the same
result (`navQ_eq`). `leafQ`, `smallQ` are the leaf readers built on it: `leafQ_eq`, `smallQ_eq`:
they are `leafG`, `smallG` at every budget. `readL` is the text of `readT` (`TreeRead`) with the
leaf readers as arguments.

* `treeT U`: the total reader. **`treeT_eq`**: `treeT U = treeD (budget U) U`.
* `descT`: `treeT` after a try with the fast reader. **`descT_iff`**, `descT_of`, `descT_class`.
* **`Decidable (TreeBase U)`**, by a run of `descT`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (pathLeaf readName expo)
variable {U X P Q : Pat} {D E : Desc} {n : ℕ}

/-! ## The leaves -/

def pickQ (P X : Pat) (b : ℕ) : Option ℕ := pickT P X (min b (X.length+1))

theorem pickQ_eq (v : Valid P) (b : ℕ) : pickQ P X b = pickT P X b := by
  unfold pickQ
  cases h : pickT P X b with
  | some m =>
    have a := (pickT_iff.mp h).1
    have := pickT_le v h
    exact pickT_less h (by omega)
  | none =>
    cases q : pickT P X (min b (X.length+1)) with
    | none => rfl
    | some m => rw [pickT_mono (Nat.min_le_left _ _) q] at h; cases h

def navQ : ℕ → Pat → Pat → Option (List Step)
  | 0,P,X => if P = X then some [] else none
  | f+1,P,X =>
    if P = X then some [] else
      (if lcp P X = X.length then some (Step.cut X.length)
        else if lcp P X + 1 < P.length then some (.cut (lcp P X + 1))
        else (pickQ P X (f+1)).map .call).bind fun s =>
          (cstep P s).bind fun R => (navQ f R X).map (s :: ·)

theorem navQ_eq : ∀ (f : ℕ) {P : Pat}, Root P → navQ f P X = navT f P X
  | 0,_,_ => rfl
  | f+1,P,h => by
    rw [navQ,navT,pickQ_eq h.valid,navTStep]
    split
    · rfl
    refine Option.bind_congr fun s _ => Option.bind_congr fun R hR => ?_
    rw [navQ_eq f (cstep_root h hR)]

def endpointQ (n : ℕ) (P : Pat) : Option CutAddr :=
  let r := rootFor epsStep P
  (navQ n (family epsStep r) P).map fun ms => (r,ms)

theorem endpointQ_eq (n : ℕ) (P : Pat) : endpointQ n P = endpointE epsStep n P := by
  rw [endpointQ,endpointE,navQ_eq n (rootAt epsilon_jump _).1]

def pathQ (n : ℕ) (U : Pat) : Option Tm :=
  if U.all formOK then (endpointQ n (stem++U)).bind (readName epsStep n) else none

theorem pathQ_eq (n : ℕ) : pathQ n = pathLeaf epsStep n := by
  funext U
  rw [pathQ,endpointQ_eq]; rfl

def leafQ (n : ℕ) (U : Pat) : Option Desc :=
  ((describe (epsStep 5) (stem ++ U)).map pureD).orElse fun _ =>
    (expo (pathQ n) (U.length+1) U).bind fun
      | .ep f .z => some (.low f)
      | _ => none

theorem leafQ_eq (n : ℕ) : leafQ n = leafG n := by
  funext U
  unfold leafQ leafG
  rw [pathQ_eq]
  congr 1

def smallQ (n : ℕ) (X : Pat) : Option NONote := (expo (pathQ n) (X.length+1) X).bind toNote

theorem smallQ_eq (n : ℕ) : smallQ n = smallG n := by
  funext X
  rw [smallQ,smallG,pathQ_eq]

/-! ## The reader over given leaf readers; the text is that of `TreeRead` -/

def atomL (sm : Pat → Option NONote) (g : Pat → Option Desc) (D : Desc) (h : Option Pat) (k : SKey) (x : SCand)
    (j : ℕ) (S : Pat) : Option Cnf :=
  if S = x.step j then if wants h (fun Y => x.has Y) = true then absorbS D k x.key [(none,0)] else none
  else
    let X := unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length)
    if S = Product.placed x.step X j then
      (if wants h (fun Y => x.has Y || decide (X = Y)) = true then
        ((g X).bind asExpr).bind fun w => absorbS D k x.key [(some w,0)] else none).orElse fun _ =>
      if wants h (fun Y => x.has Y) = true then
        (sm X).bind fun f => absorbS D k x.key [(none,f)] else none else none

def shutL (sm : Pat → Option NONote) (rec : Bool → Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc)
    (b : Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) : Option Cnf :=
  cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
    let fin := fun (c : Cnf) (f : NONote) =>
      if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c f)
    let T := S.dropLast
    let W := T.dropLast
    (if S = T ++ [nodeRow j (j+T.length)] then (rec false h x.key j T).bind fun c => fin c nOne
      else none).orElse fun _ =>
    (if T = W ++ [nodeRow j (j+W.length)] then
      (if S = T ++ [nodeRow (j+W.length) (j+W.length+1)] then
        (rec false h x.key j W).bind fun c => fin c omegaNote else none).orElse fun _ =>
      (List.range W.length).findSome? fun q =>
        if S = T ++ [nodeRow (j+q) (j+W.length+1)] then (splits h).findSome? fun t =>
          (rec false t.1 x.key j (W.take q)).bind fun a =>
            (rec false t.2 x.key (j+q) (W.drop q)).bind fun b => fin (cnfAdd a b) omegaNote
        else none
    else none).orElse fun _ =>
    ((List.range S.length).findSome? fun m =>
      let X := unl (j-3) (j-4+m) (S.drop m)
      if S = S.take m ++ relabel (j-3) (j-4+m) X then (sm X).bind fun f =>
        if f = 0 then none else (rec false h x.key j (S.take m)).bind fun c => fin c f
      else none).orElse fun _ =>
    let R := W.dropLast
    ((List.range R.length).findSome? fun q =>
      if T = R ++ [nodeRow (j+q) (j+R.length)] ++ [nodeRow j (j+R.length+1)] then
        (List.range (R.drop q).length).findSome? fun p =>
          if S = T ++ [nodeRow (j+q+p) (j+R.length+2)] then
            (splits h).findSome? fun t => (splits t.1).findSome? fun u =>
              (rec false u.1 x.key j (R.take q)).bind fun a =>
                (rec false u.2 x.key (j+q) ((R.drop q).take p)).bind fun b =>
                  (rec false t.2 x.key (j+q+p) ((R.drop q).drop p)).bind fun c =>
                    fin (cnfAdd (cnfAdd a b) c) towNote
          else none
      else none).orElse fun _ =>
    ((List.range S.length).findSome? fun q =>
      let g := (S.drop q).map fun r => r.1.getD 3 0
      if 3 ≤ g.length ∧ S = S.take q ++ zr g.dropLast (j+q) ++
          [nodeRow (g.getLastD 0) (j+q+(g.length-1))] then
        (readSp (fun h j S => rec false h x.key j S) (g.dropLast.reverse ++ [g.getLastD 0]) h j
          (S.take q)).bind fun c => fin c (towN (g.length-3))
      else none).orElse fun _ =>
    let a := (S.getLastD ([],0)).1.getD 3 0
    (List.range S.length).findSome? fun q =>
      let V := S.take q
      let v := S.length-q-1
      if S = V ++ rowsTo a (j+q) (v+1) then (List.range S.length).findSome? fun d =>
        (List.range S.length).findSome? fun z =>
          (rdT (rec false) cs D (q+1) d z h x.key j V a).bind fun c => fin c (rpN d (z+v))
      else none

def wordL (sm : Pat → Option NONote) (g : Pat → Option Desc) (cs : List SCand) (D : Desc) :
    ℕ → Bool → Option Pat → SKey → ℕ → Pat → Option Cnf
  | 0, _, _, _, _, _ => none
  | f+1, b, h, k, j, S =>
    (cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
      atomL sm g D h k x j S).orElse fun _ =>
    (shutL sm (wordL sm g cs D f) cs D b h k j S).orElse fun _ =>
    (List.range S.length).findSome? fun m => (splits h).findSome? fun t =>
      (wordL sm g cs D f false t.1 k j (S.take m)).bind fun a =>
        (wordL sm g cs D f b t.2 k (j+m) (S.drop m)).map fun b => cnfAdd a b

def rowL (sm : Pat → Option NONote) (g : Pat → Option Desc) (o : Op) (D : Desc) (j : ℕ) (S : Pat) : Option Desc :=
  let cs : List SCand := none :: (cands g j S).map some
  (cs.findSome? fun x => (wordL sm g cs D (S.length+1) (decide (o = .opn)) none x.key j S).bind
    (finS o x.key D)).orElse fun _ =>
  (boundsT cs j S).findSome? fun X => ((g X).bind asExpr).bind fun w =>
    if (cmpG D (pureD w) != .gt) = true then cs.findSome? fun x =>
      (if o = .opn then
        shutL sm (wordL sm g cs (pureD w) (S.length+1)) cs (pureD w) true (some X) x.key j S
      else wordL sm g cs (pureD w) (S.length+1) false (some X) x.key j S).bind
        (finS o x.key (pureD w))
    else none

def readL (lf : Pat → Option Desc) (sm : Pat → Option NONote) : ℕ → Pat → Option Desc
  | 0, _ => none
  | k+1, U =>
    (lf U).orElse fun _ => (srcG U).orElse fun _ =>
    (if U = innRows (U.take (U.length-3)) then
      (readL lf sm k (U.take (U.length-3))).map fun D => D.add [(none,omegaNote)] else none).orElse fun _ =>
    (List.range U.length).findSome? fun m => [Op.opn,Op.cls,Op.inn].findSome? fun o =>
      (cutOp o m U).bind fun S => (readL lf sm k (U.take m)).bind fun D =>
        rowL sm (readL lf sm k) o D (slot (U.take m)) S

def treeL (lf : Pat → Option Desc) (sm : Pat → Option NONote) (U : Pat) : Option Desc :=
  (List.range (U.length+1)).findSome? fun k => readL lf sm (k+1) U

theorem wordL_eq (n : ℕ) (g : Pat → Option Desc) (cs : List SCand) (D : Desc) : ∀ f,
    wordL (smallG n) g cs D f = wordT n g cs D f
  | 0 => by funext b h k j S; rw [wordL,wordT]
  | f+1 => by funext b h k j S; rw [wordL,wordT,wordL_eq n g cs D f]; rfl

theorem rowL_eq (n : ℕ) : rowL (smallG n) = rowT n := by
  funext g o D j S
  unfold rowL rowT
  simp only [wordL_eq]
  rfl

theorem readL_eq (n : ℕ) : ∀ k, readL (leafG n) (smallG n) k = readT n k
  | 0 => by funext U; rw [readL,readT]
  | k+1 => by funext U; rw [readL,readT,readL_eq n k,rowL_eq]

/-- **The exact reader without a budget.** -/
def treeT (U : Pat) : Option Desc := treeL (leafQ (budget U)) (smallQ (budget U)) U

theorem treeT_eq (U : Pat) : treeT U = treeD (budget U) U := by
  unfold treeT treeL treeD
  simp only [leafQ_eq,smallQ_eq,readL_eq]

/-- The description of a tape of the class: the fast reader first, at one small budget. -/
def descT (U : Pat) : Option Desc := (treeF 60 U).orElse fun _ => treeT U

/-- **`descT` returns exactly the descriptions of the trees with the given rows.** -/
theorem descT_iff (U : Pat) (D : Desc) : descT U = some D ↔
    ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  constructor
  · intro h
    rcases orElse_split h with h|h
    · exact treeF_tree h
    · exact (treeD_budget U D).mp (treeT_eq U ▸ h)
  · rintro ⟨s,e,h⟩
    have t : treeT U = some D := treeT_eq U ▸ (treeD_budget U D).mpr ⟨s,e,h⟩
    unfold descT
    cases q : treeF 60 U with
    | none => exact t
    | some E =>
      have r := s.reads h
      rw [e] at r
      rw [(treeF_sound q).unique r]; rfl

theorem descT_sound (h : descT U = some D) : Reads U D := by
  obtain ⟨s,e,h⟩ := (descT_iff U D).mp h
  exact e ▸ s.reads h

theorem descT_class (U : Pat) : (descT U).isSome = true ↔ TreeBase U := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨s,e,h⟩ := (descT_iff U D).mp h
    exact ⟨s,e,by rw [h]; rfl⟩
  · rintro ⟨s,e,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨D,(descT_iff U D).mpr ⟨s,e,h⟩⟩

/-- **Membership in the recursive class is decided** by a run of the reader. -/
instance decTreeBase (U : Pat) : Decidable (TreeBase U) := decidable_of_iff _ (descT_class U)

/-- Any run of the reader with a positive answer, at any budget, gives the answer of `descT`. -/
theorem descT_of (h : treeD n U = some D) : descT U = some D := by
  obtain ⟨s,_,e,h⟩ := (treeD_iff _ _ _).mp h
  exact (descT_iff U D).mpr ⟨s,e,h⟩

/-! ## Comparison without a budget -/

/-- Compare two tapes by their descriptions; no budget. -/
def cmpT (U V : Pat) : Option Ordering := (descT U).bind fun D => (descT V).map fun E => cmpG D E

/-- **It answers on every pair of the class, and the answer is the order of the ranks.** -/
theorem cmpT_spec {V : Pat} {x y : O} (hU : TreeBase U) (hV : TreeBase V)
    (r : HasRankRaw (stem ++ U) x) (s : HasRankRaw (stem ++ V) y) :
    ∃ o, cmpT U V = some o ∧ o.Compares x y := by
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr hU)
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp ((descT_class V).mpr hV)
  have a := descT_sound hD
  have b := descT_sound hE
  refine ⟨cmpG D E,by rw [cmpT,hD,hE]; rfl,?_⟩
  rw [hasRankRaw_unique r a.block.rank,hasRankRaw_unique s b.block.rank]
  exact cmpG_spec a.ok b.ok

/-- It answers on no other pair. -/
theorem cmpT_class (U V : Pat) : (cmpT U V).isSome = true ↔ TreeBase U ∧ TreeBase V := by
  rw [← descT_class,← descT_class,cmpT]
  cases descT U <;> cases descT V <;> simp

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeT_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpT_spec
