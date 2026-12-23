import LogicUnity.CrossRepo.RoadCrossRootLeafLong
import LogicUnity.CrossRepo.RoadCrossRootTreeJoint

/-!
# CROSS-ROOT: names on the joint class without a budget

`nameZ fuel P` names the rank of `P` by a cut address. Here the fuel is searched for.

* `nameL P h t`: the name of a target in the closure `JointInput WideZ`. **`nameL_spec`**: it
  denotes the rank. `treeL`, `treeL_spec`: the same for `treeC` on the tapes of `TreeIn`.

The searches end by `nameZ_total` and `treeC_settles`; no bound for the fuel is computed. Outside
the class they are not defined.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (TreeIn treeC treeC_sound treeC_settles)

theorem nameZ_some (h : JointInput WideZ P) (t : Target P x) :
    ∃ n, (nameZ n P).isSome = true := by
  obtain ⟨N,a⟩ := nameZ_total h t
  obtain ⟨i,e,_⟩ := a N le_rfl
  exact ⟨N,by rw [e]; rfl⟩

/-- The first name found. -/
def nameL (P : Pat) (h : ∃ n, (nameZ n P).isSome = true) : CutAddr :=
  (nameZ (Nat.find h) P).get (Nat.find_spec h)

/-- **It is a name of the rank.** -/
theorem nameL_spec (h : JointInput WideZ P) (t : Target P x) :
    denotesE epsStep (nameL P (nameZ_some h t)) x := by
  obtain ⟨_,y,r,d⟩ := nameZ_sound ⟨x,t.2⟩ (Option.some_get (Nat.find_spec (nameZ_some h t))).symm
  exact hasRankRaw_unique t.2.1 r ▸ d

theorem treeC_some (h : TreeIn P) : ∃ n, (treeC n P).isSome = true := by
  obtain ⟨N,a⟩ := treeC_settles h
  exact ⟨N,a N le_rfl⟩

def treeL (P : Pat) (h : ∃ n, (treeC n P).isSome = true) : CutAddr :=
  (treeC (Nat.find h) P).get (Nat.find_spec h)

/-- **The same on the recursive class.** -/
theorem treeL_spec (h : TreeIn P) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep (treeL P (treeC_some h)) x :=
  treeC_sound (Option.some_get _).symm

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.treeL_spec
