import LogicUnity.CrossRepo.Gain2CalibrationStrict

/-! Strictness of the A-R1005 bound, reduced to two index-0 limit children
(draft `I1-GAIN2-CALIBRATION-draft.md`).

The descent of the Gemini memo of 2026-12-14 (A-R997 refutation, steps 1-5) in the request
grammar: thirteen root steps from `block` (`c0`) to
`c13 = wrap (copy (copy nil k') k')`, `k' = req 0 (unit nil nil) nil`. Eleven are root
moves or limit children `f 1`, which the raw rank sees (`Gain2CalibrationStrict.Step`).
Two are limit children of index 0 (`f 0 = E(p,0) = p.dropLast`): `block → child 0` and a
marker leaf. `HasRankRaw.lim` only ranges over `E(p, m+1)`, so these two need the
hypotheses `h0`, `h3` (the rank of the index-0 child does not exceed the parent's).

`gain_two_gt_of_index0`: under `h0` and `h3`, `D S F₀ 0 < gain 2`. -/
namespace LogicUnity.CrossRepo.Gain2CalibrationChain

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.DeepRequestsValue LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Top)
open LogicUnity.CrossRepo DepthHierarchy Gain2Calibration Gain2CalibrationStrict

private abbrev O := Ordinal.{0}
private noncomputable abbrev S := LogicUnity.Lanes.AstraA6.smallVeblenOrdinal

theorem Step.lim' {t u : Roots} {f : ℕ → Roots} (m : ℕ) (hl : Term.Lim t f) (h : f (m+1) = u) :
    Step t u := h ▸ Step.lim m hl

def c0 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil (.copy .nil (.node .nil .nil)))))))))
def c1 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil (.copy .nil .nil))))))))
def c2 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil (.req 0 .nil .nil))))))))
def c3 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil (.node .nil .nil))))))))
def c4 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil .nil)))))))
def c5 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.req 0 .nil .nil)))))))
def c6 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.node .nil .nil)))))))
def c7 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.unit (.unit .nil .nil) .nil))))))
def c8 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.req 0 (.unit .nil .nil) (.unit .nil .nil)))))))
def c9 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.req 0 (.unit .nil .nil) (.req 0 .nil .nil)))))))
def c10 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.req 0 (.unit .nil .nil) (.node .nil .nil)))))))
def c11 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.req 0 (.req 0 (.unit .nil .nil) .nil) .nil))))))
def c12 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil (.node (.req 0 (.unit .nil .nil) .nil) .nil))))))
def c13 : Roots := (.node .nil (.node .nil (.unit .nil (.mark .kf (.copy (.copy .nil (.req 0 (.unit .nil .nil) .nil)) (.req 0 (.unit .nil .nil) .nil))))))

theorem l0 : Term.Lim c0 DeepRequests.Block.child ∧ DeepRequests.Block.child 0 = c1 :=
  ⟨DeepRequests.Block.block_lim,rfl⟩
theorem s1 : Step c1 c2 := .move (.node (.node (.unit (.mark (.deep (.unit (.mark (.copy (gs := ([(⟨none, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (F := (⟨some 0, .nil⟩ : DeepRequests.Cap))))))))))
theorem s2 : Step c2 c3 := .move (.node (.node (.unit (.mark (.deep (.unit (.mark (.reqLeaf (fs := ([(⟨none, .nil⟩ : DeepRequests.Cap), (⟨some 0, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (c := 0) (i := .nil) (of_decide_eq_true rfl)))))))))
theorem l3 : ∃ f : ℕ → Roots, Term.Lim c3 f ∧ f 0 = c4 :=
  ⟨_,.node (.node (.unit (.mark (.deep (.unit (.markLeaf _ _)))))),rfl⟩
theorem s4 : Step c4 c5 := .move (.node (.node (.unit (.mark (.deep (.unit (.mark0 (gs := ([(⟨none, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (F := (⟨some 0, .nil⟩ : DeepRequests.Cap)))))))))
theorem s5 : Step c5 c6 := .move (.node (.node (.unit (.mark (.deep (.unit (.reqLeaf (fs := ([(⟨none, .nil⟩ : DeepRequests.Cap), (⟨some 0, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (c := 0) (i := .nil) (of_decide_eq_true rfl))))))))
theorem s6 : Step c6 c7 := Step.lim' 0 (.node (.node (.unit (.mark (.deep (.unitLeaf _ _)))))) rfl
theorem s7 : Step c7 c8 := .move (.node (.node (.unit (.mark (.deep .unit0)))))
theorem s8 : Step c8 c9 := .move (.node (.node (.unit (.mark (.deep (.req .unit0))))))
theorem s9 : Step c9 c10 := .move (.node (.node (.unit (.mark (.deep (.req (.reqLeaf (fs := ([(⟨none, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (c := 0) (i := .nil) (of_decide_eq_true rfl))))))))
theorem s10 : Step c10 c11 := Step.lim' 0 (.node (.node (.unit (.mark (.deep (.reqLeaf _ _ _)))))) rfl
theorem s11 : Step c11 c12 := .move (.node (.node (.unit (.mark (.deep (.reqLeaf (fs := ([(⟨none, .nil⟩ : DeepRequests.Cap)] : List DeepRequests.Cap)) (c := 0) (i := (.req 0 (.unit .nil .nil) .nil)) (of_decide_eq_true rfl)))))))
theorem s12 : Step c12 c13 := Step.lim' 0 (.node (.node (.unit (.mark (.copyLeaf _ _))))) rfl

theorem c0_eq : c0 = DeepRequests.Block.blockRoot := rfl

def k' : Items := .req 0 (.unit .nil .nil) .nil

theorem c13_eq : c13 = wrap (.copy (.copy .nil k') k') := rfl

open Relation in
theorem chain1 : ReflTransGen Step c1 c3 :=
  (ReflTransGen.single s1).tail s2

open Relation in
theorem chain2 : ReflTransGen Step c4 c13 :=
  ((((((((ReflTransGen.single s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail
    s11).tail s12

theorem ok_desc {t u : Roots} (h : Relation.ReflTransGen Step t u) (ht : t.Ok Top 0) :
    u.Ok Top 0 := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact hs.ok ih

/-- The overshoot at the end of the chain. -/
theorem c13_gt : D S F0 0 < (ev c13 []).val 0 := by
  rw [← ev_blockRoot_D,c13_eq]
  exact ev_nested_gt k' (incr_req _ _)

/-- **Gain 2 is strictly above `D S F₀ 0`, given that the two index-0 limit children on the
chain do not raise the rank.** -/
theorem gain_two_gt_of_index0
    (h0 : ∀ α : O, HasRankRaw c0.rows α → ∃ β ≤ α, HasRankRaw c1.rows β)
    (h3 : ∀ α : O, HasRankRaw c3.rows α → ∃ β ≤ α, HasRankRaw c4.rows β) :
    D S F0 0 < BOCutSeries.gain 2 := by
  have ok0 : c0.Ok Top 0 := DeepRequests.Block.blockRoot_ok
  obtain ⟨β1,b1,r1⟩ := h0 _ DeepRequests.Block.blockRoot_rank
  have ok1 : c1.Ok Top 0 := l0.2 ▸ l0.1.ok ok0 0
  obtain ⟨ok3,β3,b3,r3⟩ := rank_desc chain1 ok1 r1
  obtain ⟨β4,b4,r4⟩ := h3 _ r3
  obtain ⟨f,hf,e⟩ := l3
  have ok4 : c4.Ok Top 0 := e ▸ hf.ok ok3 0
  obtain ⟨ok13,β13,b13,r13⟩ := rank_desc chain2 ok4 r4
  exact c13_gt.trans_le ((ev_le_rank c13 ok13 r13).trans (b13.trans (b4.trans (b3.trans b1))))

/-- The same from the general statement that index-0 limit children of scoped root terms do
not raise the rank. -/
theorem gain_two_gt_of_index0_all
    (H : ∀ (t : Roots) (f : ℕ → Roots) (α : O), t.Ok Top 0 → Term.Lim t f →
      HasRankRaw t.rows α → ∃ β ≤ α, HasRankRaw (f 0).rows β) :
    D S F0 0 < BOCutSeries.gain 2 := by
  refine gain_two_gt_of_index0 (fun α h => ?_) (fun α h => ?_)
  · have := H _ _ α DeepRequests.Block.blockRoot_ok l0.1 h
    rwa [l0.2] at this
  · obtain ⟨f,hf,e⟩ := l3
    have ok1 : c1.Ok Top 0 := l0.2 ▸ l0.1.ok DeepRequests.Block.blockRoot_ok 0
    have ok3 : c3.Ok Top 0 := ok_desc chain1 ok1
    have := H _ _ α ok3 hf h
    rwa [e] at this

end LogicUnity.CrossRepo.Gain2CalibrationChain

#print axioms LogicUnity.CrossRepo.Gain2CalibrationChain.c13_gt
#print axioms LogicUnity.CrossRepo.Gain2CalibrationChain.gain_two_gt_of_index0
#print axioms LogicUnity.CrossRepo.Gain2CalibrationChain.gain_two_gt_of_index0_all
