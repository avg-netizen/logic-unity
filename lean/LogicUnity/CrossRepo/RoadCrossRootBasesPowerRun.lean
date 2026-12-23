import LogicUnity.CrossRepo.RoadCrossRootBasesTimes
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta
/-!
# Runs at `upgrade epsStep`: products and powers with `rootZero ++ dBase 5` on the left

`zetaStep` has rank `ζ = deriv ε 0`, the least fixed point of ε. The table of epsilon numbers gets one more
block of that rank, `zetaAtom`, whose advance lies in the cone (for Dot's `zetaRows` the search did not find it).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {L : List Pat} {x : O} {f : ℕ} {b : Bool} {U : Pat} {i : CutAddr}

def zetaAtom : Pat :=
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([3,4,5,7,8],2)]

/-- The walk to `stem ++ zetaAtom`. -/
def zetaAtomWalk : CutAddr := (0,[.cut 7,.call 0,.cut 7,.call 0,.call 0])

theorem zetaAtom_name : endpointE dBase 12 (stem++zetaAtom) = some zetaAtomWalk := by decide +kernel

theorem zetaAtom_eq : cmpE dBase zetaAtomWalk zetaWalk = .eq := by decide +kernel

theorem zetaAtom_linked : Linked zetaAtom := links_iff.mp (by decide +kernel)

/-- The rank of a block of the cone from the comparison of its name with a name of known rank. -/
theorem block_of_name {T : ℕ → Pat} {F : O → O} (g : Jumps T F) {j : CutAddr} (l : Linked U)
    (h : endpointE T f (stem++U) = some i) (c : cmpE T i j = .eq) (d : denotesE T j x) : Block U x := by
  obtain ⟨_,r,y,s,e⟩ := endpointE_sound g h
  have q : y = x := (cmpE_spec g e d).eq_eq.mp c
  exact ⟨l,r,q ▸ s⟩

theorem zetaAtom_block : Block zetaAtom (deriv (fun a => ε_ a) 0) :=
  block_of_name dBase_jump zetaAtom_linked zetaAtom_name zetaAtom_eq zetaWalk_rank

theorem zetaAtom_advance : (endpointE dBase 20 (stem++Product.advance zetaAtom)).isSome = true := by
  decide +kernel

theorem zeta_list : ListOk dBase [zetaAtom,rootZero] := by
  intro U m
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨a,e⟩ := eps_index (x:=deriv (fun a => ε_ a) 0) (by
      have := dBase_jump.eps 0
      exact this)
    obtain ⟨j,h⟩ := Option.isSome_iff_exists.mp zetaAtom_advance
    exact ⟨a,_,e ▸ zetaAtom_block,cwalk_reach (rootAt dBase_jump j.1).1 (endpointE_sound dBase_jump h).1⟩
  · rw [List.mem_singleton.mp m]; exact zero_atom dBase_jump

/-- The table of the runs. -/
def zetaAtoms : ℕ → Pat := atomTab [zetaAtom,rootZero] dBase dBase

theorem zetaAtoms_ok : AtomsOk dBase zetaAtoms :=
  atomTab_ok dBase_jump dBase_jump opens_eps.upgrade opens_eps.upgrade zeta_list

theorem zeta_cl : Cl zetaAtoms (deriv (fun a => ε_ a) 0) := cl_list List.mem_cons_self zetaAtom_block

/-- The value of the rule of the derived base is in the closure, below its first value and in the bands. -/
theorem zeta_next (h : x < deriv (fun a => ε_ a) 0 ∨ Band (deriv fun a => ε_ a) (deriv fun a => ε_ a) x) :
    Cl zetaAtoms (nextOf (deriv fun a => ε_ a) x) := by
  rcases h with h|h
  · rw [next_first dBase_jump.normal h]; exact zeta_cl
  · exact cl_next dBase_jump dBase_jump (feeds_self dBase) _ h

/-- The left block of the runs: a step that is new, in the class and with its rank in the closure. -/
theorem zeta_new : BlkN dBase dList [zetaRule] true zetaStep (deriv (fun a => ε_ a) 0) := by
  have l : ε₀ < deriv (fun a => ε_ a) 0 :=
    (base_step.normal.strictMono indexLimit.pos).trans (deriv_beyond epsilon_jump 0)
  obtain ⟨_,_,_,r⟩ := zero_atom dBase_jump
  have p : Blk dList rootZero ε₀ := .path (S:=dBase) List.mem_cons_self
    (links_iff.mp (by decide +kernel))
    (prefix_reach dBase_jump (by unfold Product.advance closeAt; rw [List.append_assoc]; exact List.prefix_append ..) r)
    rootZero_block.rank (base_step.normal.strictMono (opow_pos _ omega0_pos))
  have := BlkN.step (Rs:=[zetaRule]) (r:=zetaRule) List.mem_cons_self dBase_jump zetaRule_ok
    (.eps p (by decide +kernel) (omega0_opow_epsilon 0)) (zetaRule_covers (.inl l))
  rwa [next_first dBase_jump.normal l] at this

/-- **All products and powers of blocks of the class with `zetaStep`**, on either side. -/
theorem zeta_times {V : Pat} {y : O} (q : BlkP dBase dList [zetaRule] zetaAtoms V y) (hy : Cl zetaAtoms y) :
    (∃ i, Settles (fun f => nameP dBase dList [zetaRule] zetaAtoms f (stem++product zetaStep V)) i ∧
      HasRankRaw (stem++product zetaStep V) (deriv (fun a => ε_ a) 0*y) ∧
      denotesE dBase i (deriv (fun a => ε_ a) 0*y)) ∧
    ∃ i, Settles (fun f => nameP dBase dList [zetaRule] zetaAtoms f (stem++layer 1 zetaStep V)) i ∧
      HasRankRaw (stem++layer 1 zetaStep V) (deriv (fun a => ε_ a) 0^y) ∧
      denotesE dBase i (deriv (fun a => ε_ a) 0^y) :=
  products_settle dBase_jump dList_ok zetaRules_ok zetaAtoms_ok (.old zeta_new) q zeta_cl hy

/-! ## Kernel runs -/

/-- The name of ζ·ε₀. -/
def zetaMulWalk : CutAddr :=
  (0,[.cut 7,.call 0,.cut 7,.call 0,.call 1,.cut 8,.call 0,.call 0,.cut 8,.call 0,.cut 8,.call 0,.cut 10])

/-- The name of ζ^ζ. -/
def zetaPowWalk : CutAddr := (0,[.cut 7,.call 0,.cut 7,.call 0,.call 1,.cut 8,.call 0,.call 0,.cut 8])

set_option maxRecDepth 8192 in
/-- **The translator on ζ·ε₀**, with the new block on the left. -/
theorem zetaMul_is : nameP dBase dList [zetaRule] zetaAtoms 13 (stem++product zetaStep rootZero) =
    some zetaMulWalk := by decide +kernel

/-- The earlier translator gives nothing with the same budget. -/
theorem zetaMul_old : nameN dBase dList [zetaRule] 13 (stem++product zetaStep rootZero) = none := by
  decide +kernel

/-- **The translator on ζ^ζ.** -/
theorem zetaPow_is : nameP dBase dList [zetaRule] zetaAtoms 13 (stem++layer 1 zetaStep zetaStep) =
    some zetaPowWalk := by decide +kernel

theorem zetaMul_rank : denotesE dBase zetaMulWalk (deriv (fun a => ε_ a) 0*ε₀) := by
  obtain ⟨_,x,r,d⟩ := nameP_sound dBase_jump dList_ok zetaRules_ok zetaAtoms_ok zetaMul_is
  exact hasRankRaw_unique r (zetaStep_rank.mul rootZero_block).rank ▸ d

theorem zetaPow_rank : denotesE dBase zetaPowWalk
    (deriv (fun a => ε_ a) 0^deriv (fun a => ε_ a) 0) := by
  obtain ⟨_,x,r,d⟩ := nameP_sound dBase_jump dList_ok zetaRules_ok zetaAtoms_ok zetaPow_is
  exact hasRankRaw_unique r (zetaStep_rank.opow zetaStep_rank (by decide)).rank ▸ d

/-- ζ < ζ·ε₀ < ζ^ζ on the names. -/
theorem zetaMul_order : cmpE dBase zetaWalk zetaMulWalk = .lt ∧
    cmpE dBase zetaMulWalk zetaPowWalk = .lt := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaAtom_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaAtoms_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_new
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_old
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaPow_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaPow_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_order
