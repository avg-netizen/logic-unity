import LogicUnity.CrossRepo.Gain2HeadCountOmega
import LogicUnity.CrossRepo.Gain2HeadCountSpine

/-! **An inert copy-leaf-ready head below `block`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-HEADCOUNT-draft.md`).

`T15 = wrap (copy (copy nil L1) L1)`, `L1 = req 0 k' nil`, `k' = req 0 (unit nil nil) nil`,
is a `Step0`-descendant of `block` (15 root steps: the first ten are A-R1008's chain
`c0 … c10`). The inner head is inert (`Gain2HeadCountSpine.move_copy`, `lim_copy`): nothing
touches it until the outer head is consumed. When it is activated, its list `req 0 k' nil`
materializes the empty list of frame 0 and becomes the copy leaf `node k' nil`, whose
children are the chains `X n` over `k'`.

* `desc_T15`: the path.
* `T15_ev_inner`: the A-R994 valuation reads the inner head as one head with increment
  `incr L1` (a single diagonal at type level).
* **`wd_lt_gain_of_ptRank` (conditional):** if the rank of `T15` is at least the value with
  the inner head read per point (`Xω`, the supremum of the chains `X n` at every point),
  then `Wd < gain 2`. The hypothesis is the open blocking lemma. -/
namespace LogicUnity.CrossRepo.Gain2HeadCountWitness

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap)
open LogicUnity.CrossRepo.Gain2CalibrationStrict LogicUnity.CrossRepo.Gain2CalibrationChain
open LogicUnity.CrossRepo.Gain2StrictDesc
open LogicUnity.CrossRepo.Gain2HeadCountOmega (Xω ptStem_passes)
open LogicUnity.CrossRepo.Gain2Level2Upper (Wd)
open Relation

private abbrev O := Ordinal.{0}

theorem Step0.lim' {t u : Roots} {f : ℕ → Roots} (m : ℕ) (hl : Term.Lim t f) (h : f m = u) :
    Step0 t u := h ▸ Step0.lim m hl

def U0 : Items := .unit .nil .nil
def L1 : Items := .req 0 k' .nil

def u11 : Roots := wrap (.copy .nil (.req 0 (.req 0 (.req 0 (.req 0 U0 .nil) .nil) .nil) .nil))
def u12 : Roots := wrap (.copy .nil (.node (.req 0 (.req 0 (.req 0 U0 .nil) .nil) .nil) .nil))
def u13 : Roots := wrap (.copy .nil (.req 0 (.req 0 (.req 0 U0 .nil) .nil) .nil))
def u14 : Roots := wrap (.copy .nil (.node (.req 0 (.req 0 U0 .nil) .nil) .nil))
def T15 : Roots := wrap (.copy (.copy .nil L1) L1)

private def F0 : Cap := ⟨none, .nil⟩

theorem t10 : Step0 c10 u11 :=
  Step0.lim' 2 (.node (.node (.unit (.mark (.deep (.reqLeaf _ _ _)))))) rfl
theorem t11 : Step0 u11 u12 :=
  .move (.node (.node (.unit (.mark (.deep (.reqLeaf (fs := [F0]) (c := 0)
    (i := .req 0 (.req 0 (.req 0 U0 .nil) .nil) .nil) (of_decide_eq_true rfl)))))))
theorem t12 : Step0 u12 u13 :=
  Step0.lim' 0 (.node (.node (.unit (.mark (.copyLeaf _ _))))) rfl
theorem t13 : Step0 u13 u14 :=
  .move (.node (.node (.unit (.mark (.deep (.reqLeaf (fs := [F0]) (c := 0)
    (i := .req 0 (.req 0 U0 .nil) .nil) (of_decide_eq_true rfl)))))))
theorem t14 : Step0 u14 T15 :=
  Step0.lim' 1 (.node (.node (.unit (.mark (.copyLeaf _ _))))) rfl

/-- **`T15` is a `Step0`-descendant of `block`.** -/
theorem desc_T15 : ReflTransGen Step0 DeepRequests.Block.blockRoot T15 := by
  have a : Step0 c0 c1 := l0.2 ▸ Step0.lim 0 l0.1
  have b : Step0 c3 c4 := by
    obtain ⟨f, hf, e⟩ := l3
    exact e ▸ Step0.lim 0 hf
  have c : ReflTransGen Step c4 c10 :=
    (((((ReflTransGen.single s4).tail s5).tail s6).tail s7).tail s8).tail s9
  have d : ReflTransGen Step0 c10 T15 :=
    ((((ReflTransGen.single t10).tail t11).tail t12).tail t13).tail t14
  exact (((ReflTransGen.single a).trans (rtg_to0 chain1)).trans
    ((ReflTransGen.single b).trans (rtg_to0 c))).trans d

/-- The A-R994 valuation reads the inert inner head as a single head with increment
`incr L1`. -/
theorem T15_ev_inner :
    (ev (.copy .nil L1 : Body) []).stem = pStem (incr L1 []) Delta (fun _ => 0) := rfl

/-- The value of `T15` with the inert inner head read per point. -/
noncomputable def ptValue : O := deepStem (incr L1 [] 0) Xω 0 kfop 0

theorem Wd_lt_ptValue : Wd < ptValue := (ptStem_passes _).2.2.2

/-- **Conditional: gain 2 passes `Wd` if the rank of `T15` is at least its per-point
value.** -/
theorem wd_lt_gain_of_ptRank
    (H : ∀ β : O, HasRankRaw T15.rows β → ptValue ≤ β) : Wd < BOCutSeries.gain 2 := by
  obtain ⟨_, _, _, β, hβ, hr⟩ := desc0_inv desc_T15 DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact Wd_lt_ptValue.trans_le ((H β hr).trans hβ)

end LogicUnity.CrossRepo.Gain2HeadCountWitness

#print axioms LogicUnity.CrossRepo.Gain2HeadCountWitness.desc_T15
#print axioms LogicUnity.CrossRepo.Gain2HeadCountWitness.Wd_lt_ptValue
#print axioms LogicUnity.CrossRepo.Gain2HeadCountWitness.wd_lt_gain_of_ptRank
