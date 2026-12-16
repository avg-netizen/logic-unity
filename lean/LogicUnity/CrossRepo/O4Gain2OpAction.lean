import LogicUnity.CrossRepo.O4Gain2PinN

/-! A compositional lower semantics one level inside the kids action. -/
namespace LogicUnity.CrossRepo.O4Gain2OpAction
open Ordinal Relation LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Roots Top Cap)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot Lx P1 KP_lim)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq)
open LogicUnity.CrossRepo.O3Gain2KidsAction
open LogicUnity.CrossRepo.O3Gain2Bound
open LogicUnity.CrossRepo.Gain2CalibNest (nestValue)
private abbrev O := Ordinal.{0}
private abbrev Kids := Term .kids

/-- The descent is uniform under an ordinary item hole, without outer frames. -/
def Red (i j : Items) : Prop := ∀ c : ZCtx .items, c.fs = [] → c.own = none →
  ReflTransGen Step0 (c.plug i) (c.plug j)

/-- Lower readings. Supremum can be taken before a node duplicates its argument. -/
inductive Read : Items → O → Prop
  | nil : Read .nil 0
  | leaf {i x} : Read i x → Read (.node i .nil) (x+1)
  | red {i j x} : Red i j → Read j x → Read i x
  | sup {i x} (f : ℕ → O) : x ≤ ⨆ n, f n → (∀ n, Read i (f n)) → Read i x

theorem Read.weaken {i x y} (h : Read i y) (le : x ≤ y) : Read i x :=
  .sup (fun _ => y) (le.trans (Ordinal.le_iSup _ 0)) fun _ => h

theorem Read.sound {i x} (h : Read i x) {k : Kids} (g : Good (slot k i)) :
    r (box k) * ω ^ (ω ^ x) ≤ r (slot k i) := by
  induction h generalizing k with
  | nil => rw [opow_zero,opow_one]; exact repeat_bound g
  | @leaf i x _ ih =>
    have hx : 1 < (ω:O) ^ (ω ^ x) := by
      simpa only [opow_zero] using (isNormal_opow (one_lt_omega0 : (1:O) < ω)).strictMono
        (opow_pos x (omega0_pos : (0:O) < ω))
    rw [opow_add,opow_one,opow_mul]
    exact leaf_action hx g (fun _ _ h => ih h)
  | red d _ ih =>
    obtain ⟨p,l⟩ := g.down (d ((ZCtx.root.node .nil).node k) rfl rfl)
    exact (ih p).trans l
  | sup f le _ ih =>
    exact mul_sup (DeepRequestsLimit.push ((isNormal_opow one_lt_omega0).comp
      (isNormal_opow one_lt_omega0)) le) fun n => ih n g

theorem Red.node {i j} (d : Red i j) (a : Items) : Red (.node a i) (.node a j) :=
  fun c hf _ => d (c.node a) hf rfl

theorem Read.node {a i : Items} {x y : O} (ha : Read a x) (hi : Read i y) :
    Read (.node a i) (x + ω ^ y) := by
  induction hi generalizing a x with
  | nil => rw [opow_zero]; exact .leaf ha
  | @leaf i y _ ih =>
    rw [opow_add,opow_one]
    have stackRead (n : ℕ) : Read (Term.rep (fun j => .node j i) n a) (x + ω^y * (n : O)) := by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,add_zero]; exact ha
      | succ n hn => rw [Term.rep_succ,Nat.cast_succ,mul_add_one,← add_assoc]; exact ih hn
    refine .sup (fun n => x + ω^y * ((2^n : ℕ) : O)) ?_ (fun n =>
      .red (fun c _ _ => .single (c.lm n (Term.Lim.nodeLeaf a i))) (stackRead _))
    apply DeepRequestsLimit.push (isNormal_add_right x)
    apply DeepRequestsLimit.push (isNormal_mul_right (opow_pos y omega0_pos))
    apply le_of_forall_lt
    intro u hu
    obtain ⟨n,rfl⟩ := lt_omega0.1 hu
    exact (Nat.cast_lt.mpr (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun m => ((2^m : ℕ) : O)) n)
  | red d _ ih => exact .red (d.node a) (ih ha)
  | sup f le _ ih =>
    exact .sup _ (DeepRequestsLimit.push ((isNormal_add_right x).comp (isNormal_opow one_lt_omega0)) le)
      fun n => ih n ha

/-- Import all the point-reading estimates without requiring a new semantic
analysis of marked forests or of requests. -/
theorem read_evq {k i} (g : Good (slot k i)) : Read i ((evq i []).val 0) := by
  refine slot_induction (P := fun _ i => Read i ((evq i []).val 0)) ?_ g
  intro k a ga ih
  have ho := ga.ok.2.2
  rcases Term.classify (fs := []) (own := none) a ho (fun _ p => p.elim) (by simp) with
    rfl | ⟨j,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
  · exact .nil
  · have d : Step0 (slot k (.node j .nil)) (slot k j) :=
      (ZCtx.root.node .nil).lm 0 (Term.Lim.nodeLeaf (z := .kids) k j)
    change Read _ ((evq j []).val 0 + ω ^ (0:O))
    rw [opow_zero]; exact .leaf (ih k j (.single d) (ga.down (.single d)).1)
  · have d : Step0 (slot k a) (slot k u) := .move (.node (.node hm))
    have r : Red a u := by
      intro c hf hc
      exact .single (c.mv (by rw [hf,hc]; exact hm))
    have le := weight_factor.move a u ho hm
    unfold weight at le
    rw [opow_le_opow_iff_right one_lt_omega0,opow_le_opow_iff_right one_lt_omega0] at le
    exact .red r ((ih k u (.single d) (ga.down (.single d)).1).weaken le)
  · refine .sup _ ((Gain2PtOmegaValue.lim_le hl).1 [] 0) fun m => ?_
    have d : Step0 (slot k a) (slot k (f (m+1))) := .lim (m+1) (.node (.node hl))
    exact .red (j := f (m+1)) (fun c _ _ => .single (c.lm _ hl))
      (ih k _ (.single d) (ga.down (.single d)).1)

/-- N is a reading *inside* the first item, not just at its enclosing root. -/
theorem read_N (n : ℕ) : Read (iterLx (n+1)) N := by
  let t := fun m => (Term.unit (iterLx n) (O2Gain2Simulation.Nx 0 m))
  have d (m) : Red (iterLx (n+1)) (t m) := by
    intro c hf ho
    rw [iterLx_succ]
    have e := O2Gain2Simulation.expose c ho n m
    rw [hf,List.length_nil] at e
    exact e
  have g (m) : Good (slot .nil (t m)) :=
    ((child_good (n+1)).down (d m ((ZCtx.root.node .nil).node .nil) rfl rfl)).1
  let v := fun m => (evq (t m) []).val 0
  refine .sup v ?_ (fun m => .red (d m) (read_evq (g m)))
  by_contra! h
  have p : (ω:O) ^ (ω ^ (⨆ j, v j)) < N := by
    have step : ∀ {x : O}, x < N → ω ^ x < N := fun l =>
      ((isNormal_opow one_lt_omega0).strictMono l).trans_eq N_eps
    exact step (step h)
  refine p.not_ge (Ordinal.iSup_le fun j => ?_)
  have a : nestValue j ≤ weight (t j) := by rw [weight_eq]; exact nestValue_le_evq_retainedNest n j
  exact a.trans (opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (Ordinal.le_iSup v j)))

/-- The strict next epsilon point (not an epsilon index). -/
noncomputable def nextEps (x : O) := Hier (action 0) 1 x

theorem nextEps_spec (x : O) : IsLeast {z : O | x < z ∧ ω ^ z = z} (nextEps x) :=
  (calibrates 0).nextFixed x

theorem Read.unit0 {i x} (h : Read i x) : Read (.unit i .nil) (action 0 x) := by
  refine .red (j := .node i i) ?_ (h.node h)
  intro c hf ho
  exact .single (c.mv (by rw [ho]; exact .unit0))

/-- A forest leaf acts on the retained Items reading by the strict
next-epsilon operation, before passage to any kids factor. -/
theorem Read.unitLeaf {i x} (h : Read i x) : Read (.unit i (.node .nil .nil)) (nextEps x) := by
  let f : ℕ → O := fun n => (action 0)^[n] x
  have hr (n : ℕ) : Read (Term.rep (fun j => .unit j .nil) n i) (f n) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Term.rep_succ]; unfold f; rw [Function.iterate_succ_apply']; exact ih.unit0
  have hm : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    unfold f; rw [Function.iterate_succ_apply']; exact (calibrates 0).expansive _
  refine .sup (fun n => f (2^n)) ?_ fun n =>
    .red (fun c _ _ => .single (c.lm n (.unitLeaf i .nil))) (hr _)
  rw [nextEps,Gain2ClosedTypes.hier_one_eq]
  exact Ordinal.iSup_le fun n => (hm (Nat.lt_two_pow_self (n := n))).le.trans
    (Ordinal.le_iSup (fun m => f (2^m)) n)

#print axioms nextEps_spec
#print axioms Read.unit0
#print axioms Read.unitLeaf
#print axioms Read.sound
#print axioms Read.node
#print axioms read_evq
#print axioms read_N
end LogicUnity.CrossRepo.O4Gain2OpAction
