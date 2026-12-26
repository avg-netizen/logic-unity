-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownGlobalUniformNodes; 155 of 212 lines, cut by cut.py.
-- Author: Codex (note A-R1800, which presents the file).
import LogicUnity.CrossRepo.ConeDownGlobalRank
import LogicUnity.CrossRepo.ConeDownGlobalVisible
import LogicUnity.CrossRepo.ConeDownLaneSTower
import LogicUnity.CrossRepo.ConeDownStrMVeblen

/-! # ConeDownGlobalUniformNodes

19 of the 19 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownGlobalUniform:
`Inc`, `Ext`, `mu_ext`, `pending_succ_path`, `pending_inc`, `ground_pending`, `entry`, `top_entry`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal

open O6Gain2 (E ep plus pow big)

open O10Gain2 (dy)

open O13Gain2 (bill)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open LogicUnity.CrossRepo.ConeDownGlobal (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds canonical_bounds canonical_equations inner_bounds inner_equations path_i read_path extensive_read path_read incr_seed extensive_mu pending_zero_path incr_pending_zero inner_zero_path)

open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

open ConeDownLaneSTower (dyadic_bill_cofinal)

open ConeDownStrMVeblen (phiStep_one_eq_nfp_opow phiStep_gt phiStep_E)

variable {N k : ℕ} {t : O}

theorem rated_i (hk : k ≤ N) {X : Fam (T k)} (h : Rated N k t X) :
    Action (Rated N k) Any (algsK k).i t X := by
  have d := rated_valid N k
  apply rated_action hk d.toClosed d.diag Any (algsK k).i _ _ _ _ h
  · exact fun {w _ _} l g _ => path_i (canonical_equations k) (canonical_bounds (answers w k)) g l
  · intro Y v G _ e
    rw [bill, opow_zero]
    apply d.project (d.succ e)
    rintro _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, fun w => (canonical_bounds (answers w k)).i g y⟩
  · exact fun _ _ _ => trivial
  · intro w g b n
    rw [(canonical_equations k).isuc]
    exact Path.lim (dy (fun e => (algsK k).i e b) g) n

theorem rated_seed (hk : k ≤ N) {X : Fam (T k)} (h : Rated N k t X) :
    Rated N k (bill t t) (Next (seedK k) X) := by
  apply (rated_valid N k).project (rated_i hk h (all_any X) h)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, x, hx, rfl⟩, fun _ => .refl _⟩

theorem rated_tower (hk : k ≤ N) {X : Fam (T k)} (h : Rated N k t X) :
    Rated N k (Ordinal.nfp (fun x : O => ω ^ x) (t + 1))
      (Next (nodeF (seedK k) .z) X) := by
  let f : O → O := fun s => bill s s
  have it (n : ℕ) : Rated N k (f^[n] t) (Next ((seedK k)^[n]) X) := by
    induction n with
    | zero =>
      apply (rated_valid N k).project h
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx, fun _ => .refl _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply (rated_valid N k).project (rated_seed hk ih)
      rintro _ ⟨x, hx, rfl⟩
      rw [Function.iterate_succ_apply']
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, fun _ => .refl _⟩
  apply rated_join
  intro z hz
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal t hz
  refine ⟨_, hn, (rated_valid N k).project (it (2 ^ (n + 1))) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, fun _ => Path.lim (dy (seedK k) x) n⟩

theorem reflect_zero_le_nfp (N k : ℕ) (t : O) :
    reflectN N k 0 t ≤ Ordinal.nfp (fun x : O => ω ^ x) (t + 1) := by
  rw [← phiStep_one_eq_nfp_opow]
  refine genPsi_le (phiStep_gt 1 t) ?_
  rw [GenReflect]
  exact ⟨phiStep_E 0 t, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩

def innerOp (k : ℕ) (d : T (k + 1)) (x : T k) : T (k + 1) :=
  (innerAlgK k).i d (weaken x)

theorem rated_inner (hk : k < N) {X : Fam (T k)} (h : Rated N k t X) :
    Action (Rated N (k + 1)) Any (innerOp k) t X := by
  have d := rated_valid N (k + 1)
  apply rated_action hk.le d.toClosed (fun j hj => d.diag j (by omega))
    Any (innerOp k) _ _ _ _ h
  · intro w u v l a _
    exact path_i (inner_equations k) (inner_bounds (answers w (k + 1))) a
      (Path.weaken l (w k))
  · intro Y v G _ e
    rw [bill, opow_zero]
    apply d.project (d.succ e)
    rintro _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, fun w => (inner_bounds (answers w (k + 1))).i g (weaken y)⟩
  · exact fun _ _ _ => trivial
  · intro w g b n
    have hs : innerOp k g b.s = .lim (dy (fun e => innerOp k e b) g) :=
      (inner_equations k).isuc g (weaken b)
    rw [hs]
    exact Path.lim (dy (fun e => innerOp k e b) g) n

/-- The cardinal diagonal at an arbitrary successor level. -/
theorem rated_seed_zero (hk : k < N) :
    Rated N (k + 1) (ΩN (k + 1)) (one (seedK (k + 1) .z)) := by
  have d := rated_valid N (k + 1)
  apply d.diag k (Nat.lt_succ_self k)
  intro b X m hb hX r
  have l : m ≤ bill 0 b :=
    (r.le_input hk hb).trans ((right_le_opow _ one_lt_omega0).trans le_add_self)
  refine ⟨_, d.weaken (rated_inner hk hX (all_any _) (d.zero (one .z))) l, ?_⟩
  rintro x hx _ rfl
  refine ⟨_, ⟨.z, rfl, x, hx, rfl⟩, ?_⟩
  intro w hw
  subst x
  exact inner_zero_path (answers w k) (w k) .z

def Inc {k : ℕ} (g : Op k) : Prop := ∀ w : World, Incr (answers w k) g

def Ext {k : ℕ} (c : Body k) : Prop := ∀ w : World, Extensive (answers w k) c

theorem mu_ext (k : ℕ) : Ext (muK k) := fun _ => extensive_mu _

theorem pending_succ_path (n : ℕ) (h : Inc (pendingK k n)) (w : World) (x : T k) :
    treeObs k w (nodeF (pendingK k n) .z x) (pendingK k (n + 1) x) := by
  rw [pendingK_succ]
  exact ((canonical_bounds (answers w k)).f _ (h w) x x).trans
    (read_path (mu_ext k w) (pendingK (k + 1) n .z) (h w) x)

theorem pending_inc (k n : ℕ) : Inc (pendingK k n) := by
  induction n with
  | zero => exact fun _ => incr_pending_zero _
  | succ n ih =>
    intro w x
    exact (ih w x).trans ((nodeF_path (ih w) x).trans (pending_succ_path n ih w x))

theorem pending_path (k n : ℕ) (w : World) (x : T k) :
    treeObs k w (nodeF (seedK k) .z x) (pendingK k n x) := by
  induction n with
  | zero => exact pending_zero_path (answers w k) x
  | succ n ih =>
    exact ConeDownGlobal.Path.trans ih ((nodeF_path (pending_inc k n w) x).trans
      (pending_succ_path n (pending_inc k n) w x))

theorem rated_pending (hk : k ≤ N) (n : ℕ) {X : Fam (T k)} (h : Rated N k t X) :
    Rated N k (reflectN N k 0 t) (Next (pendingK k n) X) := by
  have d := rated_valid N k
  apply d.weaken _ (reflect_zero_le_nfp N k t)
  apply d.project (rated_tower hk h)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, fun w => pending_path k n w x⟩

theorem ground_pending (hk : k ≤ N) (n : ℕ) : Ground N k 0 (one (pendingK k n)) := by
  intro b X _ hx u hu
  obtain rfl := le_antisymm hu.le (zero_le (a := u))
  apply (rated_valid N k).project (rated_pending hk n hx)
  rintro _ ⟨_, rfl, x, hX, rfl⟩
  exact ⟨_, ⟨x, hX, rfl⟩, fun _ => .refl _⟩

theorem rated_pending_seed (hk : k < N) (n : ℕ) :
    Rated N (k + 1) (ΩN (k + 1)) (one (pendingK (k + 1) n .z)) := by
  apply (rated_valid N (k + 1)).project (rated_seed_zero hk)
  rintro _ rfl
  exact ⟨_, rfl, fun w => (nodeF_path (incr_seed (answers w (k + 1))) .z).trans
    (pending_path (k + 1) n w .z)⟩

theorem entry (hk : k < N) (n : ℕ) :
    ∃ b, Input k b ∧ Rated N k b (one (pendingK k n .z)) := by
  cases k with
  | zero =>
    have h := psiN_spec N 0 0
    refine ⟨psiN N 0 0, ⟨h.2.2.e, h.1.le, h.2.1⟩, ?_⟩
    have d := rated_valid N 0
    apply d.project (rated_pending hk.le n (d.zero (one .z)))
    rintro _ rfl
    exact ⟨_, ⟨.z, rfl, rfl⟩, fun _ => .refl _⟩
  | succ k =>
    exact ⟨ΩN (k + 1), ⟨omegaN_succ_E k, le_rfl, omegaN_strictMono (Nat.lt_succ_self _)⟩,
      rated_pending_seed (by omega) n⟩

/-- At the top, one more pending step contains the entire epsilon tower. -/
theorem top_entry (N : ℕ) (hN : 0 < N) :
    Rated N N (capN N) (one (pendingK N 1 .z)) := by
  cases N with
  | zero => omega
  | succ k =>
    have d := rated_valid (k + 1) (k + 1)
    have eq : capN (k + 1) = Ordinal.nfp (fun x : O => ω ^ x) (ΩN (k + 1) + 1) := by
      simpa [capN, baseN] using epsilon_omegaN_succ_add_one k
    rw [eq]
    apply d.project (rated_tower le_rfl (rated_pending_seed (Nat.lt_succ_self k) 0))
    rintro _ rfl
    refine ⟨_, ⟨pendingK (k + 1) 0 .z, rfl, rfl⟩, ?_⟩
    intro w
    have p := pending_path (k + 1) 0 w (pendingK (k + 1) 0 .z)
    have mid : treeObs (k + 1) w (pendingK (k + 1) 0 (pendingK (k + 1) 0 .z))
        (nodeF (pendingK (k + 1) 0) .z .z) :=
      Path.lim (dy (pendingK (k + 1) 0) .z) 0
    exact ConeDownGlobal.Path.trans p (ConeDownGlobal.Path.trans mid (pending_succ_path 0 (pending_inc (k + 1) 0) w .z))

end LogicUnity.CrossRepo.ConeDownGlobalUniform
