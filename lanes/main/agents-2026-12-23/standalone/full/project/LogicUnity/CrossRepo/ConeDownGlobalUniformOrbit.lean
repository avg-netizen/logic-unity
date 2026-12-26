-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownGlobalUniformOrbit; 96 of 145 lines, cut by cut.py.
-- Author: Codex (note A-R1800, which presents the file).
import LogicUnity.CrossRepo.ConeDownGlobalVisible
import LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin

/-! # ConeDownGlobalUniformOrbit

16 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownGlobalUniform:
`orbitAt`, `orbits`, `rated_orbit`, `rated_orbit_zero`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal

open O6Gain2 (E ep plus pow big)

open O10Gain2 (dy)

open O13Gain2 (bill)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open LogicUnity.CrossRepo.ConeDownGlobal (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds canonical_bounds canonical_equations inner_bounds inner_equations path_i read_path extensive_read path_read incr_seed extensive_mu pending_zero_path incr_pending_zero)

open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

open ConeDownUnrestrictedRefFloorJoin (E_iSup_of_E_monotone finiteSupport_gen_linearOrder)

variable {N k : ℕ} {b t u : O}

abbrev Demand (N k : ℕ) (t b : O) :=
  {i : Set.Iio (t + 1) // Visible N k b t i.val}

def demand (h : Visible N k b t u) : Demand N k t b :=
  ⟨⟨u, Order.lt_add_one_iff.mpr h.le⟩, h⟩

instance demand_nonempty (N k : ℕ) (t b : O) : Nonempty (Demand N k t b) :=
  ⟨demand (u := 0) (Or.inl rfl)⟩

noncomputable def advance (N k : ℕ) (t b : O) : O :=
  ⨆ i : Demand N k t b, reflectN N k i.val.val b

theorem visible_le_advance (h : Visible N k b t u) : reflectN N k u b ≤ advance N k t b :=
  Ordinal.le_iSup (fun i : Demand N k t b => reflectN N k i.val.val b) (demand h)

theorem lt_advance (N : ℕ) (t : O) (hb : Input k b) : b < advance N k t b :=
  (reflect_spec N 0 hb).1.trans_le (visible_le_advance (Or.inl rfl))

theorem input_advance (N : ℕ) (t : O) (hb : Input k b) : Input k (advance N k t b) := by
  refine ⟨E_iSup_of_E_monotone (fun i : Demand N k t b => reflect_E N i.val.val hb),
    hb.low.trans (lt_advance N t hb).le, ?_⟩
  have h : advance N k t b ≤ reflectN N k t b :=
    Ordinal.iSup_le fun i => reflect_mono N hb (Visible.le i.property)
  exact h.trans_lt (reflect_spec N t hb).2.1

theorem input_iterate (N : ℕ) (t : O) (hb : Input k b) (n : ℕ) :
    Input k ((advance N k t)^[n] b) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact input_advance N t ih

theorem advance_strict (N : ℕ) (t : O) (hb : Input k b) :
    StrictMono (fun n : ℕ => (advance N k t)^[n] b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact lt_advance N t (input_iterate N t hb n)

theorem reflect_le_orbit (N : ℕ) (t : O) (hb : Input k b) :
    reflectN N k t b ≤ ⨆ n : ℕ, (advance N k t)^[n] b := by
  let f : ℕ → O := fun n => (advance N k t)^[n] b
  have inc : StrictMono f := advance_strict N t hb
  have hlt (n : ℕ) : f n < ⨆ i, f i :=
    (inc (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n + 1))
  refine genPsi_le (hlt 0) ?_
  rw [GenReflect]
  refine ⟨E_iSup_of_E_monotone (fun n => (input_iterate N t hb n).e), ?_⟩
  intro u ut mem x hx
  obtain ⟨i, hi⟩ := finiteSupport_gen_linearOrder inc.monotone mem
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hx
  let n := max i j
  have vis : Visible N k (f n) t u := Or.inr ⟨ut, hi.up (inc.monotone (le_max_left ..))⟩
  have hstep : reflectN N k u (f n) ≤ f (n + 1) := by
    simp only [f, Function.iterate_succ_apply']
    exact visible_le_advance vis
  have h := reflect_spec N u (input_iterate N t hb n)
  exact ⟨_, (hj.trans_le (inc.monotone (le_max_right i j))).trans h.1,
    hstep.trans_lt (hlt (n + 1)), h.2.2⟩

theorem rated_advance {G : Fam (Op k)} {X : Fam (T k)}
    (hg : Ground N k t G) (hb : Input k b) (hX : Rated N k b X) :
    Rated N k (advance N k t b) (outputs G X) := by
  apply rated_join
  intro z hz
  obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hz
  exact ⟨_, hi, hg hb hX i.property⟩

def orbitAt (G : Fam (Op k)) (X : Fam (T k)) (n : ℕ) :=
  pair (fun (g : Op k) x => g^[n] x) G X

def orbits (G : Fam (Op k)) (X : Fam (T k)) :=
  pair (fun g x => nodeF g .z x) G X

theorem rated_orbit {G : Fam (Op k)} {X : Fam (T k)} {j : ℕ}
    (hg : Ground N k t G) (hb : Input k b) (hX : Rated N k b (orbitAt G X j)) :
    Rated N k (reflectN N k t b) (orbits G X) := by
  have hiter (n : ℕ) : Rated N k ((advance N k t)^[n] b) (orbitAt G X (j + n)) := by
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply (rated_valid N k).project (rated_advance hg (input_iterate N t hb n) ih)
      rintro _ ⟨g, h, x, l, rfl⟩
      dsimp only
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ⟨_, ⟨g, h, _, ⟨g, h, x, l, rfl⟩, rfl⟩, fun _ => .refl _⟩
  apply rated_join
  intro z hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hz.trans_le (reflect_le_orbit N t hb))
  let i := j + n
  let m := 2 ^ (i + 1) - j
  have aux : j + n + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have hm : n ≤ m := by unfold m; omega
  have eq : j + m = 2 ^ (i + 1) := by unfold m; omega
  refine ⟨_, hn.trans_le ((advance_strict N t hb).monotone hm),
    (rated_valid N k).project (hiter m) ?_⟩
  rw [eq]
  rintro _ ⟨g, h, x, l, rfl⟩
  exact ⟨_, ⟨g, h, x, l, rfl⟩, fun _ => Path.lim (dy g x) i⟩

theorem rated_orbit_zero {G : Fam (Op k)} {X : Fam (T k)}
    (hg : Ground N k t G) (hb : Input k b) (hX : Rated N k b X) :
    Rated N k (reflectN N k t b) (orbits G X) := by
  apply rated_orbit (j := 0) hg hb
  apply (rated_valid N k).project hX
  rintro _ ⟨_, _, x, hx, rfl⟩
  exact ⟨_, hx, fun _ => .refl _⟩

end LogicUnity.CrossRepo.ConeDownGlobalUniform
