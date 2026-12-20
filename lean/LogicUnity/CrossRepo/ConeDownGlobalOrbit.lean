import LogicUnity.CrossRepo.ConeDownGlobalGround

/-!
# Iterating visible reflection

At an epsilon input, collect the next reflection points for all visible
indices. Iterating this step along the natural numbers sees every demand
of the limiting hull, by finite support. Thus the dyadic orbit reaches the
full reflection point, even if the index was never visible at any input.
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

abbrev Demand (t b : O) := {i : Set.Iio (t + 1) // Visible b t i.val}

def demand {t b u : O} (h : Visible b t u) : Demand t b :=
  ⟨⟨u, Order.lt_add_one_iff.mpr h.le⟩, h⟩

instance demand_nonempty (t b : O) : Nonempty (Demand t b) :=
  ⟨demand (u := 0) (Or.inl rfl)⟩

noncomputable def advance (t b : O) : O :=
  ⨆ i : Demand t b, nextRef i.val.val b

theorem visible_le_advance {t b u : O} (h : Visible b t u) : nextRef u b ≤ advance t b :=
  Ordinal.le_iSup (fun i : Demand t b => nextRef i.val.val b) (demand h)

theorem lt_advance (t : O) {b : O} (hb : Input b) : b < advance t b :=
  (nextRef_spec_any 0 hb.high).1.trans_le (visible_le_advance (Or.inl rfl))

theorem input_advance (t : O) {b : O} (hb : Input b) : Input (advance t b) := by
  refine ⟨E_iSup_of_E_monotone (fun i : Demand t b => nextRef_E_any i.val.val hb.high),
    hb.low.trans (lt_advance t hb).le, ?_⟩
  have h : advance t b ≤ nextRef t b :=
    Ordinal.iSup_le fun i => nextRef_mono_left_any hb.high (Visible.le i.property)
  exact h.trans_lt (nextRef_spec_any t hb.high).2.1

theorem input_iterate (t : O) {b : O} (hb : Input b) (n : ℕ) :
    Input ((advance t)^[n] b) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact input_advance t ih

theorem advance_strict (t : O) {b : O} (hb : Input b) :
    StrictMono (fun n : ℕ => (advance t)^[n] b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact lt_advance t (input_iterate t hb n)

/-- The index of the orbit is unrestricted. -/
theorem nextRef_le_orbit (t : O) {b : O} (hb : Input b) :
    nextRef t b ≤ ⨆ n : ℕ, (advance t)^[n] b := by
  let f : ℕ → O := fun n => (advance t)^[n] b
  have inc : StrictMono f := advance_strict t hb
  have hlt (n : ℕ) : f n < ⨆ i, f i :=
    (inc (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n + 1))
  refine nextRef_le (hlt 0) ?_
  rw [GenReflect]
  refine ⟨E_iSup_of_E_monotone (fun n => (input_iterate t hb n).e), ?_⟩
  intro u ut mem x hx
  obtain ⟨i, hi⟩ := finiteSupport_gen_linearOrder inc.monotone mem
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hx
  let n := max i j
  have vis : Visible (f n) t u := Or.inr ⟨ut, hi.up (inc.monotone (le_max_left ..))⟩
  have hstep : nextRef u (f n) ≤ f (n + 1) := by
    simp only [f, Function.iterate_succ_apply']
    exact visible_le_advance vis
  have h := nextRef_spec_any u (input_iterate t hb n).high
  exact ⟨_, (hj.trans_le (inc.monotone (le_max_right i j))).trans h.1,
    hstep.trans_lt (hlt (n + 1)), h.2.2⟩

theorem rated_advance {p q t b : O} {G : Fam U₁} {X : Fam T₁}
    (hg : Ground p t G) (pq : p ≤ q) (hb : Input b) (hX : Rated q b X) :
    Rated q (advance t b) (outputs G X) := by
  apply rated_cofinal
  intro z hz
  obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hz
  exact ⟨_, hi, hg pq hb hX i.property⟩

def orbitAt (G : Fam U₁) (X : Fam T₁) (n : ℕ) :=
  pair (fun (g : U₁) x => g^[n] x) G X

def orbits (G : Fam U₁) (X : Fam T₁) :=
  pair (fun g x => nodeF g .z x) G X

/-- Any finite initial segment may be used to reach the first epsilon input. -/
theorem rated_orbit {p q t b : O} {G : Fam U₁} {X : Fam T₁} {k : ℕ}
    (hg : Ground p t G) (pq : p ≤ q) (hb : Input b) (hX : Rated q b (orbitAt G X k)) :
    Rated q (nextRef t b) (orbits G X) := by
  have hiter (n : ℕ) : Rated q ((advance t)^[n] b) (orbitAt G X (k + n)) := by
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply rated_project (rated_advance hg pq (input_iterate t hb n) ih)
      rintro w _ _ ⟨g, h, x, l, rfl⟩
      dsimp only
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ⟨_, ⟨g, h, _, ⟨g, h, x, l, rfl⟩, rfl⟩, .refl _⟩
  apply rated_cofinal
  intro z hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hz.trans_le (nextRef_le_orbit t hb))
  let j := k + n
  let m := 2 ^ (j + 1) - k
  have aux : k + n + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  have hm : n ≤ m := by unfold m; omega
  have eq : k + m = 2 ^ (j + 1) := by unfold m; omega
  refine ⟨_, hn.trans_le ((advance_strict t hb).monotone hm), rated_project (hiter m) ?_⟩
  rw [eq]
  rintro w _ _ ⟨g, h, x, l, rfl⟩
  exact ⟨_, ⟨g, h, x, l, rfl⟩, Path.lim (dy g x) j⟩

theorem rated_orbit_zero {p q t b : O} {G : Fam U₁} {X : Fam T₁}
    (hg : Ground p t G) (pq : p ≤ q) (hb : Input b) (hX : Rated q b X) :
    Rated q (nextRef t b) (orbits G X) := by
  apply rated_orbit (k := 0) hg pq hb
  apply rated_project hX
  rintro _ _ _ ⟨_, _, x, hx, rfl⟩
  exact ⟨_, hx, .refl _⟩

#print axioms nextRef_le_orbit
#print axioms rated_orbit

end LogicUnity.CrossRepo.ConeDownGlobal
