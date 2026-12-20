import LogicUnity.CrossRepo.ConeDownGlobalUniformNodes

/-!
# The uniform collapse step for the compact dialogue

At a read, the caller's newest owner is precisely the argument of the
current operator. The remaining replies are unchanged. This lets every
earlier selection rule pass through the body action. The family rank of a
tree at the next level therefore supplies a read action of the same index.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownGlobal
  (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds
   canonical_bounds canonical_equations inner_bounds inner_equations path_i
   path_b read_path extensive_read path_read incr_seed extensive_mu
   pending_zero_path incr_pending_zero inner_zero_path)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {N k j : ℕ} {t : O}

def bodyOp {k : ℕ} (g : Op k) (c : Body k) := c g

def bodyObs (k : ℕ) : Observe (Body k) :=
  fun w c d => ∀ g, Inc g → opObs k w (c g) (d g)

def Bodies (N k : ℕ) : Score (Body k) := Action (Ground N k) Inc bodyOp

theorem body_preserves (k : ℕ) : Preserves (opObs k) (bodyObs k) Inc bodyOp :=
  fun _ _ _ h g hg => h g hg

theorem bodies_closed (N k : ℕ) : Closed (bodyObs k) (Bodies N k) :=
  action_closed (ground_closed N k) (fun _ _ _ _ => .refl _) (body_preserves k)

theorem bodies_diagonal (hj : j < k + 1) (hk : k < N) :
    Diagonal N j (Rated N j) (bodyObs k) (Bodies N k) :=
  action_diagonal (by omega) (ground_closed N k)
    (ground_diagonal (Nat.le_of_lt_succ hj) hk) (body_preserves k)

theorem bodies_mu (N k : ℕ) : Bodies N k 0 (one (muK k)) := by
  intro v G inc d
  rw [bill, opow_zero]
  intro b X hb hX u hu
  have uv : u ≤ v := by
    rcases hu with rfl | ⟨l, _⟩
    · exact zero_le
    · exact Order.lt_add_one_iff.mp l
  have e := rated_valid N k
  apply e.weaken _ (reflect_mono N hb uv)
  apply e.project (rated_orbit_zero d hb hX)
  rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, rfl⟩
  exact ⟨_, ⟨g, hg, x, hx, rfl⟩, fun w => (canonical_bounds (answers w k)).f g (inc g hg w) x x⟩

theorem bodies_rise {K : Fam (Body k)} (hK : All Ext K) (d : Bodies N k t K) :
    Bodies N k (t + 1) (Next (fun c => nodeB c .z) K) := by
  refine action_succ (ground_closed N k) (B := Inc) (op := bodyOp) ?_ ?_ d
  · exact fun _ hg c hc w => (hK c hc w).incr (hg w)
  · intro w g c n
    exact Path.lim (fun j => dy c g j (w k)) n

def readOp (k : ℕ) (c : Body k) (u : T (k + 1)) : Body k := readScoped (zeroK k) c u

/-- The zero case of a read contains at least a dyadic iteration of the body.
The same path persists through every constructor of the control tree. -/
theorem read_node_path {r : Answers (sig k)} {c : Body k} (hc : Extensive r c)
    (u : T (k + 1)) {g : Op k} (hg : Incr r g) (x : T k) :
    Path r (nodeB c .z g x) (readScoped (zeroK k) c u g x) := by
  induction u with
  | z => exact (canonical_bounds r).b c hc x g hg x
  | s u ih =>
    exact ih.trans ((read_path (extensive_read hc u) u hg x).trans
      (Path.lim (fun n => dy (fun e => readScoped (zeroK k) e u) c n g x) 0))
  | lim f ih =>
    exact (ih 1).trans (Path.lim (fun n => readScoped (zeroK k) c (f n) g x) 0)
  | ask i f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    split
    · exact ih _
    · rename_i j b _
      exact (ih (b (r j))).trans
        (Path.ask j (fun y => readScoped (zeroK k) c (f (b y)) g x))

theorem read_preserves (k : ℕ) :
    Preserves (bodyObs k) (treeObs (k + 1)) Ext (readOp k) := by
  intro w u v h c hc g hg
  exact path_read (hc w) (hg w) (x := w k) h

/-- The read operation is itself an admissible test for the next level. -/
theorem rated_read (hk : k < N) {X : Fam (T (k + 1))} (h : Rated N (k + 1) t X) :
    Action (Bodies N k) Ext (readOp k) t X := by
  have d := bodies_closed N k
  apply rated_action hk d (fun _ hj => bodies_diagonal hj hk)
    Ext (readOp k) (read_preserves k) _ _ _ h
  · intro Y v G hG e
    rw [bill, opow_zero]
    apply d.project (bodies_rise hG e)
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, fun w g hg => read_node_path (hG c hc w) y (hg w) (w k)⟩
  · exact fun _ hc y w => extensive_read (hc w) y
  · intro w c y n g _
    exact Path.lim (fun j => dy (fun e => readScoped (zeroK k) e y) c j g (w k)) n

theorem ground_of_read (hk : k < N) {n : ℕ}
    (h : Rated N (k + 1) t (one (pendingK (k + 1) n .z))) :
    Ground N k t (one (pendingK k (n + 1))) := by
  have d : Bodies N k (bill 0 t) (pair (readOp k) (one (muK k)) (one (pendingK (k + 1) n .z))) :=
    rated_read hk h (by rintro _ rfl; exact mu_ext k) (bodies_mu N k)
  have e : Ground N k (bill 0 (bill 0 t))
      (pair bodyOp (one (pendingK k n))
        (pair (readOp k) (one (muK k)) (one (pendingK (k + 1) n .z)))) :=
    d (by rintro _ rfl; exact pending_inc k n) (ground_pending hk.le n)
  have l (a : O) : a ≤ bill 0 a := (right_le_opow _ one_lt_omega0).trans le_add_self
  have c := ground_closed N k
  apply c.project (c.weaken e ((l t).trans (l _)))
  rintro _ rfl
  exact ⟨_, ⟨pendingK k n, rfl, _, ⟨muK k, rfl, pendingK (k + 1) n .z, rfl, rfl⟩, rfl⟩,
    fun w => c.refl w _⟩

theorem collapse (hk : k < N) {n : ℕ}
    (h : Rated N (k + 1) t (one (pendingK (k + 1) n .z))) :
    Rated N k (psiN N k t) (one (pendingK k (n + 2) .z)) := by
  have d := rated_valid N k
  obtain ⟨b, hb, hstart⟩ := entry hk (n + 1)
  have hx : Rated N k b (orbitAt (one (pendingK k (n + 1))) (one .z) 1) := by
    apply d.project hstart
    rintro _ ⟨_, rfl, _, rfl, rfl⟩
    exact ⟨_, rfl, fun _ => .refl _⟩
  apply d.weaken _ (psi_le_reflect N t hb)
  apply d.project (rated_orbit (ground_of_read hk h) hb hx)
  rintro _ rfl
  exact ⟨_, ⟨pendingK k (n + 1), rfl, .z, rfl, rfl⟩,
    fun w => pending_succ_path (n + 1) (pending_inc k (n + 1)) w .z⟩

#print axioms bodies_diagonal
#print axioms rated_read
#print axioms ground_of_read
#print axioms collapse

end LogicUnity.CrossRepo.ConeDownGlobalUniform
