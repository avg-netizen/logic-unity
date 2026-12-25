import LogicUnity.CrossRepo.RoadCrossRootNamesMoreB
/-!
# CROSS-ROOT: what the main question asks beyond the classes

`Finds K K'`: one partial recursive function maps every valid tape of `K` with a rank below the height to a valid tape of `K'` with the same rank.

* **`names_iff_finds`**: `Names K ↔ Finds K InChainCone`, for every class `K`, with no hypothesis. So the main question is: find by a program, for every such tape, a tape in one of the chain cones with the same rank
  (`mainQuestion_iff_cone`). That such a tape exists is known (`same_rank_exists`); the question is the program only.
* **`mainQuestion_iff`**: `MainQuestion ↔ NamesC ∧ Finds (all tapes) OrdC`; `mainQuestion_iff_with`: the same with `OrdB` and any further operation with `OpOk` instead of `OrdC`.
* **`mainQuestion_iff_outside`**: `MainQuestion ↔ NamesC ∧ Names (tapes outside OrdB)`, by the test for `OrdB`.
* `mainQuestion_of_all`: "every such tape is in the class" is enough, with `NamesC`; it says more than is needed.
* `mainQuestion_iff_right`: if the valid tapes with a rank below the height are recursively enumerable, `MainQuestion` holds exactly if that class is well named.

`NamesC` and `MainQuestion` are open. `mainQuestion_iff_outside` uses `names_union_of_test` of `GeminiCrossRootNamesBridge`; `InChainCone` is defined there.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.More
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open Back (OrdB)
open LogicUnity.CrossRepo.GeminiCrossRootNamesBridge (InChainCone names_union_of_test)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q : Pat} {x y : O} {K K' : Pat → Prop} {i : CutAddr}

/-- **A program finds tapes of `K'` with the same rank.** -/
def Finds (K K' : Pat → Prop) : Prop :=
  ∃ f : Pat →. Pat, Partrec f ∧ ∀ P x, K P → Valid P → HasRankRaw P x → x < height εF → ∃ Q ∈ f P, K' Q ∧ Valid Q ∧ HasRankRaw Q x

/-- The tape of a name. -/
def tapeOf (i : CutAddr) : Option Pat := cwalk (RoadCrossRoot.family epsStep i.1) i.2
theorem tapeOf_computable : Computable tapeOf := by unfold tapeOf; comp
theorem tapeOf_spec (h : Nm i x) : ∃ Q, tapeOf i = some Q ∧ InChainCone Q ∧ Valid Q ∧ HasRankRaw Q x := by
  obtain ⟨Q,e,r⟩ := h
  have c : Reaches (RoadCrossRoot.family epsStep i.1) Q := cwalk_reach (rootAt epsilon_jump i.1).1 e
  exact ⟨Q,e,⟨_,c⟩,(show OrdK Q from Joint.JointInput.path c).valid,r⟩
theorem cone_ordC (h : InChainCone Q) : OrdC Q := let ⟨_,r⟩ := h; Joint.JointInput.path r

/-- **That a tape with the same rank exists in a chain cone is known**, for every tape with a rank below the height. -/
theorem same_rank_exists (_ : HasRankRaw P x) (l : x < height εF) : ∃ Q, InChainCone Q ∧ Valid Q ∧ HasRankRaw Q x := by
  obtain ⟨i,h⟩ := CtoA.ex_name l
  obtain ⟨Q,_,h⟩ := tapeOf_spec h
  exact ⟨Q,h⟩

theorem Finds.mono (h : Finds K K') {L L' : Pat → Prop} (l : ∀ P, L P → K P) (l' : ∀ P, K' P → L' P) : Finds L L' :=
  h.imp fun _ h => ⟨h.1,fun P x k v r b => let ⟨Q,m,q,s⟩ := h.2 P x (l P k) v r b; ⟨Q,m,l' Q q,s⟩⟩
/-- A program that finds tapes of a class with names gives names. -/
theorem Finds.names (h : Finds K K') (n : Names K') : Names K := by
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨g,cg,hg⟩ := n
  refine ⟨fun P => (f P).bind g,cf.bind (cg.comp Computable.snd).to₂,fun P x k v r l => ?_⟩
  obtain ⟨Q,m,k',v',r'⟩ := hf P x k v r l
  obtain ⟨i,m',n⟩ := hg Q x k' v' r' l
  exact ⟨i,Part.mem_bind m m',n⟩
theorem finds_of_names (h : Names K) : Finds K InChainCone := by
  obtain ⟨f,cf,hf⟩ := h
  refine ⟨fun P => (f P).bind fun i => (tapeOf i : Part Pat),cf.bind (Computable.ofOption (tapeOf_computable.comp .snd)).to₂,fun P x k v r l => ?_⟩
  obtain ⟨i,m,n⟩ := hf P x k v r l
  obtain ⟨Q,e,s⟩ := tapeOf_spec n
  exact ⟨Q,Part.mem_bind m (Part.mem_ofOption.mpr e),s⟩
theorem names_cone : Names InChainCone := Names.mono (K':=OrdK) ⟨_,run_partrec nameCl_computable,ordK_known⟩ fun _ ⟨_,r⟩ => Joint.JointInput.path r

/-- **Names are the same as tapes in the chain cones with the same rank, found by a program.** -/
theorem names_iff_finds : Names K ↔ Finds K InChainCone := ⟨finds_of_names,fun h => h.names names_cone⟩
/-- If the names of `K'` are known and `K'` contains the chain cones, `K'` may stand for the cones. -/
theorem names_iff_finds_in (c : ∀ Q, InChainCone Q → K' Q) (n : Names K') : Names K ↔ Finds K K' :=
  ⟨fun h => (finds_of_names h).mono (fun _ k => k) c,fun h => h.names n⟩

/-- Operations on whole tapes, over the tapes of `OrdB`: the same theorem. -/
theorem names_with_tapes (h : NamesC) {D : Pat → List Pat → Prop} (d : OpOk TN D) : Right TN (Cls fun P ps => (ps = [] ∧ OrdB P) ∨ D P ps) := ((right_ordB h).leaf.or d).cls

/-! ## The main question -/

/-- **The main question, exactly**, with no hypothesis. -/
theorem mainQuestion_iff_cone : MainQuestion ↔ Finds (fun _ => True) InChainCone := names_iff_finds
/-- **Beyond `NamesC`**: a program that finds a tape of `OrdC` with the same rank. -/
theorem mainQuestion_iff : MainQuestion ↔ NamesC ∧ Finds (fun _ => True) OrdC :=
  ⟨fun h => ⟨namesA_namesC (main_namesA h),(finds_of_names h).mono (fun _ k => k) fun _ => cone_ordC⟩,fun h => h.2.names h.1⟩
/-- The same with `OrdB` and any further operation that has the condition. -/
theorem mainQuestion_iff_with {D : Pat → List Pat → Prop} (d : OpOk BN D) : MainQuestion ↔ NamesC ∧ Finds (fun _ => True) (OrdOf (BlkWith D)) :=
  ⟨fun h => ⟨(mainQuestion_iff.mp h).1,(mainQuestion_iff.mp h).2.mono (fun _ k => k) fun _ k => ordB_with (Wide.OrdA.toB (Wide.OrdC.toA k))⟩,
    fun h => h.2.names (names_with h.1 d).names⟩
/-- "Every tape is in the class" is enough. -/
theorem mainQuestion_of_all {D : Pat → List Pat → Prop} (d : OpOk BN D) (n : NamesC) (a : ∀ P, Valid P → Joint.Low P → OrdOf (BlkWith D) P) : MainQuestion := by
  obtain ⟨f,c,h⟩ := (names_with n d).names
  exact ⟨f,c,fun P x _ v r l => h P x (a P v ⟨x,r,l⟩) v r l⟩

/-- **Only the tapes outside `OrdB` are left.** -/
theorem mainQuestion_iff_outside : MainQuestion ↔ NamesC ∧ Names fun P => ¬ OrdB P := by
  refine ⟨fun h => ⟨(mainQuestion_iff.mp h).1,h.mono fun _ _ => trivial⟩,fun ⟨n,h⟩ => ?_⟩
  exact (names_union_of_test ordB_test (namesB_of_namesC n) h).mono fun P _ => Classical.em (OrdB P)
/-- And for them a program that finds a tape of `OrdB` with the same rank. -/
theorem mainQuestion_iff_out : MainQuestion ↔ NamesC ∧ Finds (fun P => ¬ OrdB P) OrdB := by
  rw [mainQuestion_iff_outside]
  exact and_congr_right fun n => names_iff_finds_in (fun _ c => Wide.OrdA.toB (Wide.OrdC.toA (cone_ordC c))) (namesB_of_namesC n)

/-- The form with rules: if the class of all these tapes is recursively enumerable, the main question says that it is well named. -/
theorem mainQuestion_iff_right (e : REPred fun P => Valid P ∧ Joint.Low P) : MainQuestion ↔ Right TN fun P => Valid P ∧ Joint.Low P := by
  rw [right_names e fun _ h => h]
  exact ⟨fun h => h.mono fun _ _ => trivial,fun ⟨f,c,h⟩ => ⟨f,c,fun P x _ v r l => h P x ⟨v,x,r,l⟩ v r l⟩⟩
end LogicUnity.CrossRepo.RoadCrossRoot.More
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.More.names_iff_finds
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.More.mainQuestion_iff_with
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.More.mainQuestion_iff_out
