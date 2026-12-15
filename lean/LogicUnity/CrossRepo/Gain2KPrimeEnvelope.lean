import LogicUnity.CrossRepo.Gain2CalibNest
import LogicUnity.CrossRepo.Gain2KPrimeLower

/-! A lower valuation allowing later choices of spine depth. -/
namespace LogicUnity.CrossRepo.Gain2KPrimeEnvelope

open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Top Cursor)
open LogicUnity.CrossRepo.DeepRequestsBound (wrap)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0 desc0_inv)
open LogicUnity.CrossRepo.Gain2CalibrationChain
open LogicUnity.CrossRepo.Gain2DepthWitness (nest to_nest)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot rootI Lx KP_lim desc_KP desc_KP_child)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child child_lt parent_cap w_lt_ptOmegaValue)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq evq_le_rank)
open LogicUnity.CrossRepo.Gain2CalibNest (nestValue Domega_le_nest ptOmegaValue_lt_nest)
open LogicUnity.CrossRepo.Gain2PtOmegaWitness (ptOmegaValue)

private abbrev O := Ordinal.{0}

/-- Evaluate after any finite descent. Include prefixes whose rank is controlled
by completeness, so the valuation also sees frozen earlier iterations. -/
def CanRead (t u : Roots) : Prop :=
  ∃ p : Roots, p.Ok Top 0 ∧ p.rows <+: t.rows ∧ ReflTransGen Step0 p u

noncomputable def envelope (t : Roots) : O :=
  ⨆ u : {u // CanRead t u}, (evq u.val []).val 0

theorem read_le {t u : Roots} (r : CanRead t u) : (evq u []).val 0 ≤ envelope t :=
  Ordinal.le_iSup (fun z : {z // CanRead t z} => (evq z.val []).val 0) ⟨u,r⟩

theorem dominates (t : Roots) (ok : t.Ok Top 0) : (evq t []).val 0 ≤ envelope t :=
  read_le ⟨t,ok,List.prefix_refl _,.refl⟩

theorem le_rank {t : Roots} (v : Valid t.rows) (s : Stable t.rows)
    {α : O} (r : HasRankRaw t.rows α) : envelope t ≤ α := by
  apply Ordinal.iSup_le
  rintro ⟨u,p,hp,pre,d⟩
  have two : 2 ≤ p.rows.length := by simp [Term.rows,base]
  obtain ⟨β,hβ,rβ⟩ := Gain2StrictPrefix.prefix_rank_le v s r pre two
  have vp := v.prefix (List.prefix_of_prefix_length_le v.starts pre (by simp [base,two])) pre
  obtain ⟨hu,_,_,γ,hγ,rγ⟩ := desc0_inv d hp vp (stable_prefix v s pre) rβ
  exact (evq_le_rank u hu rγ).trans (hγ.trans hβ)

/-- One iteration is exactly c4. Two moves and a positive-index limit
produce the deferred tower U 2. Its depth is still freely selectable. -/
theorem from_one (m : ℕ) :
    ReflTransGen Step0 (child 1) (wrap (.copy .nil (nest m))) := by
  have d : ReflTransGen Step0 c4 c7 :=
    ((ReflTransGen.single (Gain2StrictDesc.Step.to0 s4)).tail (Gain2StrictDesc.Step.to0 s5)).tail (Gain2StrictDesc.Step.to0 s6)
  exact d.trans (to_nest .nil m)

theorem prefix_step (n : ℕ) : (child n).rows <+: (child (n+1)).rows := by
  unfold child rootI
  rw [Term.rep_succ, DeepRequests.Block.rows_eq, DeepRequests.Block.rows_eq,
    Cursor.read_node, Cursor.read_node, Cursor.read_node, Cursor.read_node,
    Cursor.read_eq, Cursor.read_eq, Term.word]
  exact ⟨_, List.append_assoc ..⟩

theorem prefix_one (n : ℕ) : (child 1).rows <+: (child (n+1)).rows := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans (prefix_step (n+1))

theorem one_ok : (child 1).Ok Top 0 := (KP_lim.ok Gain2KPrimePath.KP_ok 0)

theorem child_bound (n : ℕ) : (⨆ m, nestValue m) ≤ envelope (child (n+1)) :=
  Ordinal.iSup_le fun m => read_le ⟨child 1,one_ok,prefix_one n,from_one m⟩

theorem parent_bound : (⨆ m, nestValue m) ≤ envelope KPRoot :=
  Ordinal.iSup_le fun m => read_le ⟨KPRoot,Gain2KPrimePath.KP_ok,List.prefix_refl _,
    (ReflTransGen.single (Step0.lim 0 KP_lim)).trans (from_one m)⟩

theorem gap {t : Roots} (cap : (evq t []).val 0 < ptOmegaValue)
    (bound : (⨆ m, nestValue m) ≤ envelope t) :
    (evq t []).val 0 < ptOmegaValue ∧ ptOmegaValue < envelope t ∧
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 ≤ envelope t :=
  ⟨cap,ptOmegaValue_lt_nest.trans_le ((Ordinal.le_iSup nestValue 2).trans bound),
    Domega_le_nest.trans bound⟩

theorem parent_gap :
    (evq KPRoot []).val 0 < ptOmegaValue ∧ ptOmegaValue < envelope KPRoot ∧
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 ≤ envelope KPRoot :=
  gap parent_cap parent_bound

theorem child_gap (n : ℕ) :
    (evq (child (n+1)) []).val 0 < ptOmegaValue ∧ ptOmegaValue < envelope (child (n+1)) ∧
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 ≤ envelope (child (n+1)) :=
  gap ((child_lt (n+1)).trans w_lt_ptOmegaValue) (child_bound n)

theorem actual {t : Roots} (d : ReflTransGen Step0 DeepRequests.Block.blockRoot t) :
    ∃ α ≤ BOCutSeries.gain 2, HasRankRaw t.rows α ∧ envelope t ≤ α := by
  obtain ⟨_,v,s,α,hα,r⟩ := desc0_inv d DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact ⟨α,hα,r,le_rank v s r⟩

theorem actual_child (m : ℕ) :
    ∃ α ≤ BOCutSeries.gain 2, HasRankRaw (child (2^m)).rows α ∧
      (⨆ i, nestValue i) ≤ α := by
  obtain ⟨α,hα,r,h⟩ := actual (desc_KP_child m)
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^m ≠ 0 by positivity)
  refine ⟨α,hα,r,le_trans ?_ h⟩
  change _ ≤ envelope (child (2^m))
  rw [e]
  exact child_bound n

#print axioms le_rank
#print axioms parent_gap
#print axioms child_gap
#print axioms actual_child
end LogicUnity.CrossRepo.Gain2KPrimeEnvelope
