import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.RoadCrossRootJointWide

/-!
# CROSS-ROOT: limit laws with path codes as clauses of the joint recursion

A clause of the older form returns the code of a path and may read a table of child names.
If its answer does not depend on the table, it extends to the closure of its class.

* `callsOf`, `denotesE_code`: a coded address as an address with calls.
* `true_table`: every limit target has a full table of correct child names.
* `ofCode`, `code_extends`: the adapter.
* `covered13_extends`: the instance with all thirteen older clauses.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open BOPath.Notation (pathOf number path_number)
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack
variable {P Q U D : Pat} {x y : O} {K : Pat → Prop} {f : LimitCode}

/-! ## Addresses -/

/-- The path code as a list of calls. -/
def callsOf (i : Calc.Address) : CutAddr := (i.1,(pathOf i.2).map .call)

theorem denotesE_code {i : Calc.Address} (d : denotes epsStep i x) :
    denotesE epsStep (toE (callsOf i)) x := by
  refine denotesE_of ?_
  obtain ⟨Q,w,c,r⟩ := d
  exact ⟨Q,(cwalk_plain _ _).trans w,c,r⟩

/-! ## A true table exists -/

theorem first_exists (l : x < PointerCover.Stack.height (fun a => ε_ a)) :
    ∃ i, FirstName epsStep i x := by
  classical
  obtain ⟨⟨a,b⟩,h⟩ := (spectrum epsilon_jump x).mpr l
  have e1 : ∃ m, ∃ c, denotes epsStep (m,c) x := ⟨a,b,h⟩
  have e2 := Nat.find_spec e1
  refine ⟨(Nat.find e1,Nat.find e2),Nat.find_spec e2,?_⟩
  rintro ⟨c,d⟩ k
  refine ⟨Nat.find_min' e1 ⟨d,k⟩,fun q => ?_⟩
  have q : Nat.find e1 = c := q
  exact Nat.find_min' e2 (q ▸ k)

theorem true_table (t : Target P x) (c : Raw.case P = .limit) :
    ∃ s : Answers, TrueTable P s ∧ ∀ k, Filled s k := by
  classical
  have h : ∀ j, ∃ i, CorrectAt P j i := by
    intro j
    obtain ⟨Q,q,_⟩ := limit_E_total t.1 c (j+1)
    have e : rawStep P j = some Q := by simpa only [rawStep,c] using q
    obtain ⟨y,p⟩ := t.child e
    obtain ⟨i,n⟩ := first_exists p.2.2
    exact ⟨i,Q,y,e,p.2.1,n⟩
  choose s hs using h
  refine ⟨fun j => some (s j),fun j i e => ?_,fun _ _ _ => rfl⟩
  obtain rfl := Option.some.inj e
  exact hs j

/-! ## The adapter -/

/-- The clause ignores the table of child names. -/
def Blind (f : LimitCode) : Prop := ∀ P n s t, f P n s = f P n t

def ofCode (f : LimitCode) : Clause := fun n P =>
  if patternSyntax P = true ∧ Raw.case P = .limit then
    (f P n fun _ => none).map fun i => toE (callsOf i)
  else none

theorem ofCode_sound (h : LimitLawOn K f) : SoundOn Low (ofCode f) := by
  rintro P n i ⟨x,r,l⟩ e
  unfold ofCode at e
  split at e
  next v =>
    obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨x,r,denotesE_code (h.safe ⟨valid_iff_syntax.mpr v.1,r,l⟩ v.2
      (fun _ _ q => by cases q) e')⟩
  next => cases e

theorem ofCode_settles (h : LimitLawOn K f) (b : Blind f) :
    SettlesOn (fun P => Valid P ∧ Low P ∧ Raw.case P = .limit ∧ K P) (ofCode f) := by
  rintro P ⟨v,⟨x,r,l⟩,c,k⟩
  have t : Target P x := ⟨v,r,l⟩
  obtain ⟨s,ts,fs⟩ := true_table t c
  obtain ⟨N,h⟩ := h.solves t c k
  refine ⟨N,fun n hn => ?_⟩
  dsimp only
  rw [ofCode,if_pos ⟨valid_iff_syntax.mp v,c⟩,Option.isSome_map,b P n _ s]
  exact h n hn s ts (fs N)

/-- Below the height, the extra leaves are below the height. -/
theorem low_leaves (h : JointInput K P) (l : Low P) :
    JointInput (fun P => Valid P ∧ Low P ∧ K P) P := by
  induction h with
  | mixed r => exact .mixed r
  | path r => exact .path r
  | pure v q => exact .pure v q
  | block p => exact .block p
  | extra v k => exact .extra v ⟨v,l,k⟩
  | add hu hv s d u v =>
    obtain ⟨a,b⟩ := low_closed.sum hu.valid s hv.valid d l
    exact .add (u a) (v b) s d
  | times hu s d p u => exact .times (u (low_closed.body hu.valid s d p l)) s d p
  | back _ v w q => exact .back (q (low_closed.unary v w l)) v w

/-- **Every coded limit law that ignores the table extends to the closure of its class.** -/
theorem code_extends (h : LimitLawOn K f) (b : Blind f)
    (c : JointInput (fun P => Raw.case P = .limit ∧ K P) P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameJ (ofCode f) fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (ofCode_sound h) (ofCode_settles h b)
    (low_leaves c low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameJ_sound low_closed (ofCode_sound h) low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

theorem blind13 : Blind allCode13 := fun _ _ _ _ => rfl

/-- **All thirteen older clauses, at every depth of the joint recursion.** -/
theorem covered13_extends (c : JointInput (fun P => Raw.case P = .limit ∧ Covered13 P) P)
    (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel →
      ∃ i, nameJ (ofCode allCode13) fuel P = some i ∧ denotesE epsStep i x :=
  code_extends all_law13 blind13 c t

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
