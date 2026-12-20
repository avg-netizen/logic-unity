import LogicUnity.CrossRepo.ConeDownGlobalOrbit

/-!
# Body and stage iteration through the global family test

In both the body and the tree calculation the induction principle is
`rated_action`. At the base diagonal the current input is an allowed member
of its own family. Only this instance of the iteration result is selected.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobal

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

def Inc (g : U₁) : Prop := ∀ w : T₀, Incr (reply w) g

def Ext (c : C₁) : Prop := ∀ w : T₀, Extensive (reply w) c

def bodyOp (g : U₁) (c : C₁) := c g

def bodyObs : Observe C₁ :=
  fun w x c d => ∀ g, Inc g → opObs w x (c g) (d g)

def bodies : Low C₁ :=
  promote ground Inc bodyOp (uniform bodyObs)
    (fun _ _ _ _ _ => .refl _) (fun h g hg x => h x g hg)

theorem body_diagonal : Diagonal bodies bodyObs :=
  diagonal_lift (A := ground) (B := Inc) (op := bodyOp) rfl bodyObs
    (fun h g hg => h g hg) ground_diagonal

theorem mu_ext : Ext (muK 1) := fun _ => extensive_mu _

theorem pending_inc : Inc (pendingK 1 0) := fun _ => incr_pending_zero _

theorem bodies_mu : bodies.R 0 0 (one (muK 1)) := by
  intro q v G _ inc d
  rw [bill, opow_zero]
  intro r b X qr hb hX u hu
  have uv : u ≤ v := by
    rcases hu with rfl | ⟨l, _⟩
    · exact zero_le
    · exact Order.lt_add_one_iff.mp l
  apply rated_weaken _ le_rfl (nextRef_mono_left_any hb.high uv)
  apply rated_project (rated_orbit_zero d qr hb hX)
  rintro w _ _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, rfl⟩
  exact ⟨_, ⟨g, hg, x, hx, rfl⟩, (canonical_bounds (reply w)).f g (inc g hg w) x x⟩

theorem bodies_rise {p t : O} {K : Fam C₁} (hK : All Ext K) (d : bodies.R p t K) :
    bodies.R p (t + 1) (Next (fun c => nodeB c .z) K) := by
  refine action_succ (A := ground) (B := Inc) (op := bodyOp) ?_ ?_ d
  · exact fun _ hg c hc w => (hK c hc w).incr (hg w)
  · intro w g c n x
    exact Path.lim (fun j => dy c g j x) n

theorem body_nodes {p i : O} {X : Fam T₁} (h : Rated p i X) :
    Action bodies Ext (algsK 1).b p i X := by
  apply rated_action bodies Ext (algsK 1).b _ _ _ _ h
  · intro w x y l c hc v g hg
    exact path_b (canonical_equations 1) (canonical_bounds (reply w)) (hc w) (hg w) v l
  · intro q Y r v K _ hK d
    rw [bill, opow_zero]
    apply bodies.project (bodies_rise hK d)
    rintro w _ _ ⟨c, hc, y, _, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, fun x g hg =>
      (canonical_bounds (reply w)).b c (hK c hc w) y g (hg w) x⟩
  · exact fun _ hc y w => (canonical_bounds (reply w)).extensive (hc w) y
  · intro w c b n x g _
    unfold opObs
    rw [(canonical_equations 1).bsuc]
    exact Path.lim (fun j => dy (fun e => (algsK 1).b e b) c j g x) n

def treeObs : Observe T₂ := fun w x => Path (push (reply w) x)

theorem treeObs_refl (w : T₀) (v : T₂) : uniform treeObs w v v :=
  fun _ => .refl _

theorem treeObs_read {w : T₀} {x : T₁} {u v : T₂} (h : treeObs w x u v)
    (c : C₁) (hc : Ext c) :
    bodyObs w x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c v) :=
  fun _ hg => path_read (hc w) (hg w) h

theorem treeObs_i {w : T₀} {x : T₁} {u v : T₂} (h : treeObs w x u v) (d : T₂) :
    treeObs w x ((algsK 2).i d u) ((algsK 2).i d v) :=
  path_i (canonical_equations 2) (canonical_bounds (k := 2) (push (reply w) x)) d h

def stageBase : Low T₂ :=
  promote bodies Ext (readScoped (zeroK 1)) (uniform treeObs) treeObs_refl
    (fun h c hc x => treeObs_read (h x) c hc)

def stages : ℕ → {D : Low T₂ // D.r = uniform treeObs}
  | 0 => ⟨stageBase, rfl⟩
  | m + 1 => ⟨promote (stages m).1 Any (algsK 2).i (uniform treeObs) treeObs_refl
      (fun h d _ => by
        rw [(stages m).2]
        exact fun x => treeObs_i (h x) d), rfl⟩

abbrev stage (m : ℕ) := (stages m).1

theorem stage_rel (m : ℕ) : (stage m).r = uniform treeObs := (stages m).2

theorem stage_succ_R (m : ℕ) : (stage (m + 1)).R = Action (stage m) Any (algsK 2).i := rfl

theorem stage_diagonal (m : ℕ) : Diagonal (stage m) treeObs := by
  induction m with
  | zero =>
    exact diagonal_lift (A := bodies) (B := Ext) (op := readScoped (zeroK 1))
      rfl treeObs treeObs_read body_diagonal
  | succ m ih =>
    exact diagonal_lift (stage_succ_R m) treeObs (fun h d _ => treeObs_i h d) ih

theorem stage_rise (m : ℕ) {p t : O} {L : Fam T₂} (d : (stage m).R p t L) :
    (stage m).R p (t + 1) (Next Tree.s L) := by
  cases m with
  | zero =>
    refine action_succ (A := bodies) (B := Ext) (op := readScoped (zeroK 1)) ?_ ?_ d
    · exact fun _ hc y _ w => extensive_read (hc w) y
    · intro w c b n x g _
      exact Path.lim (fun j => dy (fun e => readScoped (zeroK 1) e b) c j g x) n
  | succ m =>
    rw [stage_succ_R] at d ⊢
    apply action_succ (fun _ _ _ _ => trivial) _ d
    intro w g b n
    rw [stage_rel, (canonical_equations 2).isuc]
    exact fun _ => Path.lim (dy (fun e => (algsK 2).i e b) g) n

def innerOp (d : T₂) (x : T₁) : T₂ := (innerAlgK 1).i d (weaken x)

theorem stage_nodes (m : ℕ) {p i : O} {X : Fam T₁} (h : Rated p i X) :
    Action (stage m) Any innerOp p i X := by
  apply rated_action (stage m) Any innerOp _ _ _ _ h
  · intro w u v l d _
    rw [stage_rel]
    intro x
    exact path_i (inner_equations 1) (inner_bounds (push (reply w) x)) d (Path.weaken l x)
  · intro q Y r v K _ _ d
    rw [bill, opow_zero]
    apply (stage m).project (stage_rise m d)
    rintro w _ _ ⟨k, hk, y, _, rfl⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    rw [stage_rel]
    exact fun x => (inner_bounds (push (reply w) x)).i k (weaken y)
  · exact fun _ _ _ => trivial
  · intro w d b n
    rw [stage_rel]
    have hs : innerOp d b.s = .lim (dy (fun e => innerOp e b) d) :=
      (inner_equations 1).isuc d (weaken b)
    rw [hs]
    exact fun _ => Path.lim (dy (fun e => innerOp e b) d) n

def Strong (t : O) (T : T₂) := ∀ m : ℕ, (stage m).R 0 t (one T)

/-- The level-two diagonal. Its base is the body operation and its successors
use the request to the newest owner. -/
theorem start : Strong (ΩN 2) .z := by
  intro m
  cases m with
  | zero =>
    intro q v K _ hK d
    apply body_diagonal (covers_id.bill v)
    intro s b X qs hb hX
    refine ⟨_, body_nodes hX le_rfl hK (bodies.weaken d qs le_rfl), ?_⟩
    rintro w _ x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ => .refl _⟩
  | succ m =>
    rw [stage_succ_R]
    intro q v G _ _ d
    apply stage_diagonal m (covers_id.bill v)
    intro s b X qs hb hX
    refine ⟨_, stage_nodes m hX le_rfl (all_any G) ((stage m).weaken d qs le_rfl), ?_⟩
    rintro w _ x hx _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨_, ⟨a, ha, x, hx, rfl⟩, inner_zero_path (reply w) x a⟩

#print axioms body_nodes
#print axioms stage_nodes
#print axioms start

end LogicUnity.CrossRepo.ConeDownGlobal
