import LogicUnity.CrossRepo.O2Gain2Simulation

/-! Multiplicative action at a fixed kids prefix. The simulated item need not be ranked. -/
namespace LogicUnity.CrossRepo.O3Gain2KidsAction
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawNumericLeaves (value_rank)
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Top)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.O1Gain2PrefixAction (Below down_below)
open LogicUnity.CrossRepo.O2Gain2Simulation (Sim)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq evq_subLawful)
private abbrev O := Ordinal.{0}
private abbrev Kids := Term .kids

abbrev box (k : Kids) : Roots := .node .nil k
abbrev slot (k : Kids) (a : Items) : Roots := box (.node k a)

def stack (k : Kids) (a : Items) (n : ℕ) : Kids := Term.rep (fun j => .node j a) n k

theorem stack_succ (k : Kids) (a : Items) (n : ℕ) :
    stack k a (n+1) = .node (stack k a n) a := Term.rep_succ ..

theorem slot_induction {P : Kids → Items → Prop}
    (step : ∀ k a, Good (slot k a) →
      (∀ l b, TransGen Step0 (slot k a) (slot l b) → Good (slot l b) → P l b) → P k a)
    {k a} (g : Good (slot k a)) : P k a := by
  have acc := (raw_calls_accessible (value_rank g.ranked)).transGen
  suffices ∀ x : Pat, Acc O1Gain2PrefixAction.Below x → ∀ l b, (slot l b).rows = x → Good (slot l b) → P l b from
    this _ acc k a rfl g
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro l b eq gb
    subst x
    exact step l b gb fun l' b' d => ih _ (down_below gb d) l' b' rfl

/-- Erase a last item even if it is not one of the specially exposed lists. -/
theorem peel {k a} (g : Good (slot k a)) : TransGen Step0 (slot k a) (box k) := by
  refine slot_induction (P := fun k a => TransGen Step0 (slot k a) (box k)) ?_ g
  intro k a ga ih
  have take : ∀ b, Step0 (slot k a) (slot k b) → TransGen Step0 (slot k a) (box k) :=
    fun b d => (TransGen.single d).trans (ih k b (.single d) (ga.down (.single d)).1)
  rcases Term.classify (fs := []) (own := none) a ga.ok.2.2 (fun _ h => h.elim) (by simp) with
    rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
  · exact .single (ZCtx.root.lm 0 (Term.Lim.nodeLeaf (z := .roots) .nil k))
  · exact take i ((ZCtx.root.node .nil).lm 0 (Term.Lim.nodeLeaf (z := .kids) k i))
  · exact take u (.move (.node (.node hm)))
  · exact take (f 0) (.lim 0 (.node (.node hl)))

theorem mul_sup {b x z : O} {f : ℕ → O} (h : x ≤ ⨆ m, f m) (p : ∀ m, b * f m ≤ z) :
    b * x ≤ z := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ b) with e|hb
  · rw [← e,zero_mul]; exact zero_le
  exact (DeepRequestsLimit.push (isNormal_mul_right hb) h).trans (Ordinal.iSup_le p)

theorem dyadic {x : O} (hx : 1 < x) : x ^ ω ≤ ⨆ m : ℕ, x ^ (2^m : ℕ) := by
  apply le_of_forall_lt
  intro u hu
  obtain ⟨i,hi,h⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans hx).ne' isSuccLimit_omega0).1 hu
  obtain ⟨m,rfl⟩ := lt_omega0.1 hi
  have v := h.trans_le (opow_le_opow_right (zero_lt_one.trans hx)
    (Nat.cast_le.mpr (Nat.lt_two_pow_self (n := m)).le))
  rw [opow_natCast] at v
  exact v.trans_le (Ordinal.le_iSup (fun m : ℕ => x ^ (2^m : ℕ)) m)

/-- Multiply the factors of a finite stack, using descent to recover earlier prefixes. -/
theorem stack_bound {t : Roots} {a : Items} {x : O}
    (act : ∀ k, TransGen Step0 t (slot k a) → Good (slot k a) → r (box k) * x ≤ r (slot k a))
    (k : Kids) (n : ℕ) (d : TransGen Step0 t (box (stack k a n)))
    (g : Good (box (stack k a n))) : r (box k) * x ^ n ≤ r (box (stack k a n)) := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact le_rfl
  | succ n ih =>
    rw [stack_succ] at g d ⊢
    have e := peel g
    have h := ih (d.trans e) (g.down e.to_reflTransGen).1
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_left h _).trans (act _ d g)

/-- The kids leaf rule lifts a tail factor to its ω-th power. -/
theorem leaf_action {k a} {x : O} (hx : 1 < x) (g : Good (slot k (.node a .nil)))
    (act : ∀ l, TransGen Step0 (slot k (.node a .nil)) (slot l a) → Good (slot l a) →
      r (box l) * x ≤ r (slot l a)) : r (box k) * x ^ ω ≤ r (slot k (.node a .nil)) := by
  refine mul_sup (dyadic hx) fun m => ?_
  have d : Step0 (slot k (.node a .nil)) (box (stack k a (2^m))) :=
    (ZCtx.root.node .nil).lm m (Term.Lim.nodeLeaf (z := .kids) k a)
  obtain ⟨p,h⟩ := g.down (.single d)
  exact (stack_bound act _ _ (.single d) p).trans h

/-- Local lower laws for the entire multiplicative factor (not its double logarithm). -/
structure Factor (V : Items → O) : Prop where
  large : ∀ i, i.Ok Top 0 → 1 < V i
  nil : V .nil ≤ ω
  leaf : ∀ i, i.Ok Top 0 → V (.node i .nil) ≤ V i ^ ω
  move : ∀ i j, i.Ok Top 0 → Term.Move [] none i j → V i ≤ V j
  lim : ∀ i f, i.Ok Top 0 → Term.Lim i f → V i ≤ ⨆ m, V (f (m+1))

theorem kids_action {V : Items → O} (law : Factor V) {k a i} (g : Good (slot k a))
    (rel : Sim 0 true a i) (ok : i.Ok Top 0) : r (box k) * V i ≤ r (slot k a) := by
  revert i
  refine slot_induction (P := fun k a => ∀ {i}, Sim 0 true a i → i.Ok Top 0 →
    r (box k) * V i ≤ r (slot k a)) ?_ g
  intro k a ga ih i h ho
  let c := (ZCtx.root.node .nil).node k
  have take : ∀ j, O2Gain2Simulation.Follows c a j → j.Ok Top 0 → r (box k) * V j ≤ r (slot k a) := by
    rintro j ⟨b,d,hb⟩ hj
    obtain ⟨gb,le⟩ := ga.down d.to_reflTransGen
    exact (ih k b d gb hb hj).trans le
  rcases Term.classify (fs := []) (own := none) i ho (fun _ p => p.elim) (by simp) with
    rfl | ⟨j,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
  · cases h
    exact (mul_le_mul_right law.nil _).trans (repeat_bound ga)
  · obtain ⟨b,rfl,hb⟩ := h.leaf
    exact (mul_le_mul_right (law.leaf j ho.1) _).trans (leaf_action (law.large j ho.1) ga
      fun l d gb => ih l b d gb hb ho.1)
  · have hu : u.Ok Top 0 := (Term.Move.node (i := (.nil : Roots))
      (.node (i := (.nil : Kids)) hm) |>.ok DeepRequests.Ctx.root ⟨trivial,trivial,ho⟩).2.2
    exact (mul_le_mul_right (law.move i u ho hm) _).trans
      (take u (O2Gain2Simulation.move hm c ⟨rfl, by simp [c,ZCtx.node,ZCtx.root]⟩ rfl h) hu)
  · exact mul_sup (law.lim i f ho hl) fun m => take _ (O2Gain2Simulation.lim hl (m+1) c h) (hl.ok ho _)

noncomputable def weight (i : Items) : O := ω ^ (ω ^ (evq i []).val 0)

theorem weight_large (i : Items) : 1 < weight i :=
  one_lt_omega0.trans_le (by
    simpa only [weight,opow_one] using opow_le_opow_right (omega0_pos : (0:O) < ω)
      (Order.one_le_iff_pos.2 (opow_pos ((evq i []).val 0) omega0_pos)))

theorem weight_eq (i : Items) : weight i = (evq (slot .nil i) []).val 0 := by
  change weight i = 0 + ω ^ (0 + ω ^ (evq i []).val 0)
  rw [zero_add,zero_add]; rfl

theorem weight_factor : Factor weight where
  large i _ := weight_large i
  nil := by change (ω:O) ^ (ω ^ (0:O)) ≤ ω; rw [opow_zero,opow_one]
  leaf i _ := by
    change (ω:O) ^ (ω ^ ((evq i []).val 0 + ω ^ (0:O))) ≤ _
    rw [opow_zero,← Order.succ_eq_add_one,opow_succ,opow_mul]; exact le_rfl
  move i j ho hm := by
    rw [weight_eq,weight_eq]
    exact Gain2PtOmegaValue.evq_move_root (.node (.node hm)) ⟨trivial,trivial,ho⟩
  lim i f _ hl := DeepRequestsLimit.push ((isNormal_opow one_lt_omega0).comp
    (isNormal_opow one_lt_omega0)) ((Gain2PtOmegaValue.lim_le hl).1 [] 0)

theorem evq_action {k a i} (g : Good (slot k a)) (rel : Sim 0 true a i) (ok : i.Ok Top 0) :
    r (.node .nil k) * ω ^ (ω ^ (evq i []).val 0) ≤ r (.node .nil (.node k a)) :=
  kids_action weight_factor g rel ok

#print axioms peel
#print axioms stack_bound
#print axioms leaf_action
#print axioms kids_action
#print axioms weight_factor
#print axioms evq_action
end LogicUnity.CrossRepo.O3Gain2KidsAction
