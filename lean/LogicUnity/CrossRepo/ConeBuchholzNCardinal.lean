import LogicUnity.CrossRepo.DotBuchholzReferenceCompare
import LogicUnity.CrossRepo.Gain2Omega2Upper
import LogicUnity.CrossRepo.O14Gain2Exact
import LogicUnity.CrossRepo.ConePsiTranslation

/-!
# CONE: Uniform `N`-Cardinal Collapsing Upper Bounds on Carlson's Buchholz Cut Levels

Advances `ROADMAP.md` Active target `CONE` (`DotBuchholzReferenceCompare.calibration_cut_iff`,
A-R1524) by extending the one-cardinal `level 1` collapsing upper bound to:

1. A **uniform `N`-cardinal collapsing hierarchy** `psiN N k` over the regular cardinals
   `Ω_{k+1} = ω_{k+1}` for all `N : ℕ` and `k < N`, proved unconditionally in ZFC via a
   generic finite-operator collapsing builder (`GenHull`, `GenReflect`, `genPsi`).
2. Strict monotonicity of the `N`-level Buchholz evaluator `evalN N` on `IsOTBelow (.fin (N + 1))`,
   yielding unconditionally for every `N ≥ 1`:
     `index (level N) ≤ psiN N 0 (capN N) < ω₁`
   (together with `index (level 0) ≤ ε_ 0`, `psiN 1 0 (capN 1) ≤ howardThreshold`, and
   `O ≤ ⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1)) < ω₁`).
3. A **direct two-cardinal bound** against the repository's existing `Gain2Omega2Upper` system:
     `index (level 2) ≤ Gain2Omega2Upper.psi0 (Gain2Omega2Upper.band2 1) 0 < ω₁`.
4. The corresponding `calibration_cut_iff` lower-domination reduction.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzNCardinal

open Ordinal Order
open O6Gain2 (E ep plus pow big)
open O13Gain2 (Ω band bandNormal bandE)
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.Gain2Omega2Upper (Ω₁ Ω₂ band2 psi0 psi1 Hull0 Hull1 Reflect0 Reflect1
  psi0Spec psi1Spec psi0_le psi1_le psi0_lt_of_hull0 psi1_lt_of_hull1 omega1_lt_omega2
  omega2_pos band2E band2High)
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Uniform Cardinal Infrastructure (`ΩN`, `baseN`, `capN`) -/

section Cardinals

/-- The `k`-th initial ordinal `ω_k = Ordinal.omega k`. -/
noncomputable def ΩN (k : ℕ) : O := Ordinal.omega (k : Ordinal.{0})

/-- Base ordinal for level `k`: `baseN 0 = 0`, `baseN (k + 1) = ω_{k+1}`. -/
noncomputable def baseN : ℕ → O
  | 0 => 0
  | k + 1 => ΩN (k + 1)

/-- Upper cap for `evalN N` on `IsOTBelow (.fin (N + 1))`: `ε_0` for `N = 0`, `ε_(Ω_N + 1)` for `N ≥ 1`. -/
noncomputable def capN (N : ℕ) : O :=
  if N = 0 then ε_ 0 else ε_ (baseN N + 1)

theorem omegaN_strictMono : StrictMono ΩN := fun _ _ h =>
  Ordinal.omega_strictMono (Nat.cast_lt.mpr h)

theorem omegaN_pos (k : ℕ) : (0 : O) < ΩN k := Ordinal.omega_pos _

theorem omegaN_zero : ΩN 0 = ω := by simp [ΩN]

theorem omegaN_one : ΩN 1 = Ω₁ := by simp [ΩN, Ω₁]

theorem omegaN_two : ΩN 2 = Ω₂ := by simp [ΩN, Ω₂]

theorem omega0_lt_omegaN_succ (k : ℕ) : ω < ΩN (k + 1) := by
  rw [← omegaN_zero]; exact omegaN_strictMono (Nat.zero_lt_succ k)

theorem baseN_lt_omegaN_succ (k : ℕ) : baseN k < ΩN (k + 1) := by
  cases k with
  | zero => exact omegaN_pos 1
  | succ k => exact omegaN_strictMono (Nat.lt_succ_self (k + 1))

theorem baseN_strictMono : StrictMono baseN := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hab)
    | succ b => exact omegaN_pos (b + 1)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hab)
    | succ b => exact omegaN_strictMono hab

theorem baseN_mono : Monotone baseN := baseN_strictMono.monotone

theorem aleph_succ_isRegular (k : ℕ) : (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})).IsRegular := by
  rw [Nat.cast_succ, ← Cardinal.succ_aleph]
  exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph (k : Ordinal.{0}))

theorem aleph0_lt_aleph_succ (k : ℕ) : (ℵ₀ : Cardinal.{0}) < ℵ_ ((k + 1 : ℕ) : Ordinal.{0}) := by
  rw [← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.zero_lt_succ k)

theorem lt_omegaN_iff_card_lt {k : ℕ} {x : O} :
    x < ΩN k ↔ x.card < ℵ_ (k : Ordinal.{0}) :=
  Cardinal.lt_omega_iff_card_lt

theorem iSup_lt_omegaN_succ {k : ℕ} {ι : Type v}
    (hι : #ι < Cardinal.lift.{v, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})))
    {f : ι → O} (hf : ∀ i, f i < ΩN (k + 1)) : (⨆ i, f i) < ΩN (k + 1) := by
  rw [ΩN, ← Cardinal.ord_aleph] at hf ⊢
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hf
  rw [Cardinal.lift_ord, (aleph_succ_isRegular k).lift.cof_ord]
  simpa using hι

theorem omegaN_succ_add {k : ℕ} {x y : O} (hx : x < ΩN (k + 1)) (hy : y < ΩN (k + 1)) :
    x + y < ΩN (k + 1) := by
  rw [lt_omegaN_iff_card_lt, card_add]
  exact Cardinal.add_lt_of_lt (aleph0_lt_aleph_succ k).le
    (lt_omegaN_iff_card_lt.mp hx) (lt_omegaN_iff_card_lt.mp hy)

theorem omegaN_succ_pow {k : ℕ} {x : O} (hx : x < ΩN (k + 1)) : ω ^ x < ΩN (k + 1) := by
  rw [lt_omegaN_iff_card_lt]
  apply (card_opow_le ..).trans_lt
  exact max_lt (aleph0_lt_aleph_succ k)
    (max_lt (lt_omegaN_iff_card_lt.mp (omega0_lt_omegaN_succ k)) (lt_omegaN_iff_card_lt.mp hx))

theorem omegaN_succ_succ {k : ℕ} {x : O} (hx : x < ΩN (k + 1)) : x + 1 < ΩN (k + 1) := by
  rw [lt_omegaN_iff_card_lt, card_add, card_one]
  exact Cardinal.add_lt_of_lt (aleph0_lt_aleph_succ k).le (lt_omegaN_iff_card_lt.mp hx)
    (Cardinal.one_lt_aleph0.trans (aleph0_lt_aleph_succ k))

theorem omegaN_succ_E (k : ℕ) : E (ΩN (k + 1)) := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
  obtain ⟨y, hy, hm⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) (omegaN_pos (k + 1)) h
  exact (hm _ (lt_add_one y)).not_ge (omegaN_succ_pow (omegaN_succ_succ hy)).le

theorem capN_E (N : ℕ) : E (capN N) := by
  unfold capN
  split_ifs <;> exact omega0_opow_epsilon _

theorem baseN_lt_capN (N : ℕ) : baseN N < capN N := by
  cases N with
  | zero =>
    simp only [baseN, capN, ↓reduceIte]
    exact ep (omega0_opow_epsilon 0)
  | succ k =>
    simp only [capN, Nat.succ_ne_zero, ↓reduceIte]
    exact (lt_add_one (baseN (k + 1))).trans_le
      ((show Order.IsNormal epsilon from isNormal_veblen _).strictMono.id_le _)

theorem capN_one : capN 1 = band 1 := by
  simp [capN, baseN, ΩN, band, Ω]

theorem capN_two : capN 2 = band2 1 := by
  simp [capN, baseN, ΩN, band2, Ω₂]

theorem E_isPrincipal_add {a : O} (ha : E a) : Ordinal.IsPrincipal (· + ·) a := by
  have h : ω ^ a = a := ha
  rw [← h]
  exact isPrincipal_add_omega0_opow a

end Cardinals

/-! ### Section 2: Generic Single-Step Collapsing Builder & Uniform `N`-Cardinal `psiN` -/

section GenericCollapse

/-- Hull generated from `Iio b`, a finite list of constants `const`, and a finite list of
unary functions `fs`, closed under `+` and `ω^·`. -/
inductive GenHull (const : List O) (fs : List (O → O)) (b : O) : O → Prop
  | old {x : O} : x < b → GenHull const fs b x
  | c {x : O} : x ∈ const → GenHull const fs b x
  | add {x y : O} : GenHull const fs b x → GenHull const fs b y → GenHull const fs b (x + y)
  | exp {x : O} : GenHull const fs b x → GenHull const fs b (ω ^ x)
  | app {f : O → O} {x : O} : f ∈ fs → GenHull const fs b x → GenHull const fs b (f x)

theorem GenHull.up {const : List O} {fs : List (O → O)} {a b t : O}
    (d : GenHull const fs a t) (h : a ≤ b) : GenHull const fs b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | c hc => exact .c hc
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | app hf _ r => exact .app hf r

private theorem finiteSupport_gen {const : List O} {fs : List (O → O)} {f : ℕ → O}
    (m : Monotone f) {t : O} (d : GenHull const fs (⨆ n, f n) t) :
    ∃ n, GenHull const fs (f n) t := by
  induction d with
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | c hc => exact ⟨0, .c hc⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .add (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .exp hj⟩
  | app hf _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .app hf hj⟩

private def listUnionImg (fs : List (O → O)) (s : Set O) : Set O :=
  match fs with
  | [] => ∅
  | f :: rest => f '' s ∪ listUnionImg rest s

private theorem mem_listUnionImg {fs : List (O → O)} {s : Set O} {f : O → O} {x : O}
    (hf : f ∈ fs) (hx : x ∈ s) : f x ∈ listUnionImg fs s := by
  induction fs with
  | nil => simp at hf
  | cons g rest ih =>
    rcases List.mem_cons.mp hf with rfl | hrest
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (ih hrest)

private theorem card_listUnionImg_lt {k : ℕ} (fs : List (O → O)) {s : Set O}
    (hs : #s < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))) :
    #(listUnionImg fs s) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
  let A : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))
  have hinf : (ℵ₀ : Cardinal.{1}) ≤ A := by
    have h1 : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < A :=
      Cardinal.lift_lt.mpr (aleph0_lt_aleph_succ k)
    simpa using h1.le
  induction fs with
  | nil =>
    change #(∅ : Set Ordinal.{0}) < A
    simpa using (Cardinal.aleph0_pos).trans_le hinf
  | cons g rest ih =>
    change #((g '' s ∪ listUnionImg rest s : Set Ordinal.{0})) < A
    apply (Cardinal.mk_union_le (g '' s) (listUnionImg rest s)).trans_lt
    exact Cardinal.add_lt_of_lt hinf (Cardinal.mk_image_le.trans_lt hs) ih

private theorem card_listMem_lt {k : ℕ} (const : List O) :
    #({x : O | x ∈ const} : Set O) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
  let A : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))
  have ha0 : (ℵ₀ : Cardinal.{1}) < A := by
    have h1 : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < A :=
      Cardinal.lift_lt.mpr (aleph0_lt_aleph_succ k)
    simpa using h1
  have hfin : ({x : O | x ∈ const} : Set O).Finite := const.finite_toSet
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr hfin).trans ha0

private theorem card_genHull_lt (k : ℕ) (const : List O) (fs : List (O → O))
    {b : O} (hb : b < ΩN (k + 1)) :
    #{t : O // GenHull const fs b t} < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
  let A : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))
  have hc0 : #(Set.Iio b) < A := by
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp hb)
  have ha0 : (ℵ₀ : Cardinal.{1}) < A := by
    have h1 : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < A :=
      Cardinal.lift_lt.mpr (aleph0_lt_aleph_succ k)
    simpa using h1
  have hinf : (ℵ₀ : Cardinal.{1}) ≤ A := ha0.le
  let step (s : Set O) : Set O :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ listUnionImg fs s
  let f (n : ℕ) : Set O := step^[n] (Set.Iio b ∪ {x : O | x ∈ const})
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ h => Or.inl (Or.inl (Or.inl h))
  have hfn (n : ℕ) : #(f n) < A := by
    induction n with
    | zero =>
      apply (Cardinal.mk_union_le _ _).trans_lt
      exact Cardinal.add_lt_of_lt hinf hc0 (card_listMem_lt const)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      have h1 : #(Set.image2 (· + ·) (f n) (f n)) < A :=
        (Cardinal.mk_image2_le (f := (· + ·))).trans_lt (Cardinal.mul_lt_of_lt hinf ih ih)
      have h2 : #((fun z => ω ^ z) '' f n) < A := Cardinal.mk_image_le.trans_lt ih
      have h3 : #(listUnionImg fs (f n)) < A := card_listUnionImg_lt fs ih
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h3
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h2
      apply (Cardinal.mk_union_le _ _).trans_lt
      exact Cardinal.add_lt_of_lt hinf ih h1
  have hsub : {t : O | GenHull const fs b t} ⊆ ⋃ n, f n := by
    intro z hz; apply Set.mem_iUnion.mpr
    change GenHull const fs b z at hz
    induction hz with
    | old l => exact ⟨0, Or.inl l⟩
    | c hc => exact ⟨0, Or.inr hc⟩
    | add _ _ r s =>
      obtain ⟨j, hj⟩ := r; obtain ⟨m, hm'⟩ := s
      refine ⟨max j m + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inl (Or.inl (Or.inr ⟨_, hm (le_max_left j m) hj, _, hm (le_max_right j m) hm', rfl⟩))
    | exp _ r =>
      obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
    | app hf _ r =>
      obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inr (mem_listUnionImg hf hj)
  have hsub' : {t : O | GenHull const fs b t} ⊆ ⋃ n : ULift.{1} ℕ, f n.down := by
    intro z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hz)
    exact Set.mem_iUnion.mpr ⟨ULift.up n, hn⟩
  apply (Cardinal.mk_le_mk_of_subset hsub').trans_lt
  apply (Cardinal.mk_iUnion_le (fun n : ULift.{1} ℕ => f n.down)).trans_lt
  have hmk : #(ULift.{1} ℕ) = ℵ₀ := by simp
  refine Cardinal.mul_lt_of_lt hinf (hmk.symm ▸ ha0) ?_
  have hsucc : A = Order.succ (Cardinal.lift.{1, 0} (ℵ_ (k : Ordinal.{0}))) := by
    dsimp [A]
    rw [Nat.cast_succ, ← Cardinal.succ_aleph, Cardinal.lift_succ]
  change ⨆ i : ULift.{1} ℕ, #(f i.down) < A
  rw [hsucc]
  exact (ciSup_le fun n => Order.le_of_lt_succ (hsucc ▸ hfn n.down)).trans_lt (Order.lt_succ _)

/-- Generic reflection predicate for `GenHull const fs`. -/
def GenReflect (const : List O) (fs : List (O → O)) (b t : O) : Prop :=
  E b ∧ ∀ u < t, GenHull const fs b u → ∀ x < b, ∃ c, x < c ∧ ∃ _ : c < b, GenReflect const fs c u
termination_by b

theorem GenReflect.e {const : List O} {fs : List (O → O)} {b t : O}
    (r : GenReflect const fs b t) : E b := by
  rw [GenReflect] at r; exact r.1

theorem GenReflect.down {const : List O} {fs : List (O → O)} {b t u : O}
    (r : GenReflect const fs b t) (h : u ≤ t) : GenReflect const fs b u := by
  rw [GenReflect] at r ⊢; exact ⟨r.1, fun _ k => r.2 _ (k.trans_le h)⟩

theorem GenReflect.sub {const : List O} {fs : List (O → O)} {b t u x : O}
    (r : GenReflect const fs b t) (h : u < t) (c : GenHull const fs b u) (l : x < b) :
    ∃ c', x < c' ∧ c' < b ∧ GenReflect const fs c' u := by
  rw [GenReflect] at r; obtain ⟨c', m, n, g⟩ := r.2 u h c x l; exact ⟨c', m, n, g⟩

private theorem genExistsCap (k : ℕ) (const : List O) (fs : List (O → O))
    (t x : O) (l : x < ΩN (k + 1)) :
    ∃ b, x < b ∧ b < ΩN (k + 1) ∧ GenReflect const fs b t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio (ΩN (k + 1))) :
        ∃ z : Set.Iio (ΩN (k + 1)), y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, GenHull const fs y.val u → ∃ c, y.val < c ∧ c < z.val ∧ GenReflect const fs c u := by
      let s : Set O := {u : O | GenHull const fs y.val u ∧ u < t}
      have hs : #s < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) :=
        (Cardinal.mk_le_mk_of_subset (show s ⊆ {u : O | GenHull const fs y.val u} from fun _ d => d.1)).trans_lt
          (card_genHull_lt k const fs y.2)
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < ΩN (k + 1) := iSup_lt_omegaN_succ hs fun u => omegaN_succ_succ (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaN_succ_succ (omegaN_succ_pow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      have hbdd : BddAbove (Set.range fun i : s => f i + 1) :=
        ⟨ΩN (k + 1), Set.forall_mem_range.mpr fun i => (omegaN_succ_succ (hf i).2.1).le⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((le_ciSup hbdd j).trans (le_max_right ..)),
        (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ k
    refine ⟨_, low 0, iSup_lt_omegaN_succ hnat (fun n => (seq n).2), ?_⟩
    rw [GenReflect]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupport_gen m.monotone c
    obtain ⟨i, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j i
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

/-- Generic collapsing function for `GenReflect const fs`. -/
noncomputable def genPsi (const : List O) (fs : List (O → O)) (t x : O) : O :=
  sInf {b | x < b ∧ GenReflect const fs b t}

theorem genPsi_spec (k : ℕ) (const : List O) (fs : List (O → O)) (t : O) {x : O}
    (l : x < ΩN (k + 1)) :
    x < genPsi const fs t x ∧ genPsi const fs t x < ΩN (k + 1) ∧
    GenReflect const fs (genPsi const fs t x) t := by
  obtain ⟨b, h, hlt, r⟩ := genExistsCap k const fs t x l
  have m : b ∈ {b | x < b ∧ GenReflect const fs b t} := ⟨h, r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1, (csInf_le (OrderBot.bddBelow _) m).trans_lt hlt, d.2⟩

theorem genPsi_le {const : List O} {fs : List (O → O)} {t x b : O}
    (h : x < b) (r : GenReflect const fs b t) : genPsi const fs t x ≤ b :=
  csInf_le (OrderBot.bddBelow _) ⟨h, r⟩

theorem genPsi_lt_of_hull (k : ℕ) (const : List O) (fs : List (O → O)) {u t x : O}
    (hut : u < t) (lx : x < ΩN (k + 1))
    (hu : GenHull const fs (genPsi const fs t x) u) :
    genPsi const fs u x < genPsi const fs t x := by
  have hs := genPsi_spec k const fs t lx
  obtain ⟨c, hxc, hcb, hrc⟩ := hs.2.2.sub hut hu hs.1
  exact (genPsi_le hxc hrc).trans_lt hcb

/-- Downward stack of higher collapsing operators for an `N`-cardinal system. -/
noncomputable def psiStack (N : ℕ) : ℕ → List (O → O)
  | 0 => []
  | d + 1 => (fun γ => genPsi [baseN N] (psiStack N d) γ (baseN (N - 1 - d))) :: psiStack N d

/-- The higher collapsing operators available at level `k` inside the `N`-cardinal system. -/
noncomputable def fsN (N k : ℕ) : List (O → O) := psiStack N (N - 1 - k)

/-- The level-`k` collapsing function of the `N`-cardinal system (for `k < N`), collapsing
into `(baseN k, ΩN (k + 1))`. -/
noncomputable def psiN (N k : ℕ) (γ : O) : O :=
  genPsi [baseN N] (fsN N k) γ (baseN k)

theorem psiStack_subset {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ∀ {f : O → O}, f ∈ psiStack N d₁ → f ∈ psiStack N d₂ := by
  induction h with
  | refl => exact fun hf => hf
  | step _ ih => exact fun hf => List.mem_cons_of_mem _ (ih hf)

theorem psiN_mem_fsN {N k j : ℕ} (hkj : k < j) (hjN : j < N) :
    psiN N j ∈ fsN N k := by
  have h1 : N - 1 - j + 1 ≤ N - 1 - k := by omega
  have h2 : N - 1 - (N - 1 - j) = j := by omega
  have hmem : psiN N j ∈ psiStack N (N - 1 - j + 1) := by
    simp only [psiStack, h2]
    exact List.mem_cons_self ..
  exact psiStack_subset h1 hmem

theorem psiN_spec (N k : ℕ) (γ : O) :
    baseN k < psiN N k γ ∧ psiN N k γ < ΩN (k + 1) ∧
    GenReflect [baseN N] (fsN N k) (psiN N k γ) γ :=
  genPsi_spec k [baseN N] (fsN N k) γ (baseN_lt_omegaN_succ k)

theorem psiN_E (N k : ℕ) (γ : O) : E (psiN N k γ) := (psiN_spec N k γ).2.2.e

theorem psiN_lt_of_hull {N k : ℕ} {u t : O} (hut : u < t)
    (hu : GenHull [baseN N] (fsN N k) (psiN N k t) u) :
    psiN N k u < psiN N k t :=
  genPsi_lt_of_hull k [baseN N] (fsN N k) hut (baseN_lt_omegaN_succ k) hu

end GenericCollapse

/-! ### Section 3: Uniform `N`-Level Evaluator `evalN` and `index (level N) ≤ psiN N 0 (capN N)` -/

section UniformEval

mutual
/-- `N`-cardinal collapsing semantics of principal Buchholz terms in `OT(N + 1)`. -/
noncomputable def evalNP (N : ℕ) : PTerm → O
  | .D (.fin k) a =>
      if k < N then psiN N k (evalN N a)
      else ω ^ (baseN N + evalN N a)
  | .D .omega _ => 0

/-- `N`-cardinal collapsing semantics of general Buchholz terms in `OT(N + 1)`. -/
noncomputable def evalN (N : ℕ) : Term → O
  | [] => 0
  | x :: xs => evalNP N x + evalN N xs
end

theorem evalNP_isPrincipal_add (N : ℕ) {x : PTerm} (hx : x.SubscriptsLt (.fin (N + 1))) :
    Ordinal.IsPrincipal (· + ·) (evalNP N x) := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    simp only [evalNP]
    split_ifs with hk
    · exact E_isPrincipal_add (psiN_E N k (evalN N a))
    · exact isPrincipal_add_omega0_opow _

theorem evalNP_pos (N : ℕ) {x : PTerm} (hx : x.SubscriptsLt (.fin (N + 1))) :
    0 < evalNP N x := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    simp only [evalNP]
    split_ifs with hk
    · exact (zero_le (a := baseN k)).trans_lt (psiN_spec N k (evalN N a)).1
    · exact opow_pos _ omega0_pos

theorem evalNP_lt_baseN_succ (N : ℕ) {k : ℕ} (hk : k < N) (a : Term) :
    evalNP N (.D (.fin k) a) < baseN (k + 1) := by
  simp only [evalNP, if_pos hk, baseN]
  exact (psiN_spec N k (evalN N a)).2.1

theorem baseN_lt_evalNP_of_lt (N : ℕ) {k : ℕ} (hk : k < N) (a : Term) :
    baseN k < evalNP N (.D (.fin k) a) := by
  simp only [evalNP, if_pos hk]
  exact (psiN_spec N k (evalN N a)).1

theorem baseN_le_evalNP_top (N : ℕ) (a : Term) :
    baseN N ≤ evalNP N (.D (.fin N) a) := by
  simp only [evalNP, lt_irrefl, ↓reduceIte]
  exact le_self_add.trans (right_le_opow _ one_lt_omega0)

theorem evalNP_lt_capN_aux (N : ℕ) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin (N + 1)) → evalNP N x < capN N) ∧
    (∀ a : Term, Term.wt a ≤ n → Term.SubscriptsLt (.fin (N + 1)) a → evalN N a < capN N) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha _ => ?_⟩
    cases a with
    | nil => exact ep (capN_E N)
    | cons _ _ => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hsub.1)
      | fin k =>
        have hkN : k ≤ N := Nat.lt_succ_iff.mp ((OrdIdx.fin_lt_fin k (N + 1)).1 hsub.1)
        simp only [evalNP]
        split_ifs with hk
        · exact (psiN_spec N k (evalN N a)).2.1.trans_le
            (by
              have hle : k + 1 ≤ N := hk
              exact (baseN_mono hle).trans (baseN_lt_capN N).le)
        · have ha_lt : evalN N a < capN N := ih.2 a (by omega) hsub.2
          exact pow (capN_E N) (plus (capN_E N) (baseN_lt_capN N) ha_lt)
    · intro a ha hsub
      cases a with
      | nil => exact ep (capN_E N)
      | cons x xs =>
        simp only [Term.wt] at ha
        exact plus (capN_E N) (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem evalN_lt_capN (N : ℕ) {a : Term} (ha : Term.SubscriptsLt (.fin (N + 1)) a) :
    evalN N a < capN N :=
  (evalNP_lt_capN_aux N (Term.wt a)).2 a le_rfl ha

theorem evalN_lt_of_forall_lt (N : ℕ) {a : Term} {y : O}
    (hy : Ordinal.IsPrincipal (· + ·) y) (hy0 : 0 < y)
    (hmem : ∀ x ∈ a, evalNP N x < y) : evalN N a < y := by
  induction a with
  | nil => exact hy0
  | cons x xs ih =>
    exact hy (hmem x List.mem_cons_self) (ih fun z hz => hmem z (List.mem_cons_of_mem _ hz))

/-- Simultaneous strong `wt`-induction proving `evalNP`/`evalN` strict monotonicity on
`IsOTBelow (.fin (N + 1))`. -/
theorem evalN_strictMono_aux (N : ℕ) : ∀ M,
    (∀ a b : PTerm, a.wt + b.wt ≤ M →
      IsOTPBelow (.fin (N + 1)) a → IsOTPBelow (.fin (N + 1)) b →
      PLT a b → evalNP N a < evalNP N b) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ M →
      IsOTBelow (.fin (N + 1)) a → IsOTBelow (.fin (N + 1)) b →
      TLT a b → evalN N a < evalN N b) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h _ _ hlt => ?_⟩
    cases b with
    | nil => exact False.elim (not_TLT_nil a hlt)
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    have hP : ∀ a b : PTerm, a.wt + b.wt ≤ M + 1 →
        IsOTPBelow (.fin (N + 1)) a → IsOTPBelow (.fin (N + 1)) b →
        PLT a b → evalNP N a < evalNP N b := by
      intro a b hwt ha hb hlt
      cases a with | D u as =>
      cases b with | D v bs =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ ha.2.1)
      | fin ku =>
        cases v with
        | omega => exact False.elim (OrdIdx.not_omega_lt _ hb.2.1)
        | fin kv =>
          have hku : ku ≤ N := Nat.lt_succ_iff.mp ((OrdIdx.fin_lt_fin ku (N + 1)).1 ha.2.1)
          have hkv : kv ≤ N := Nat.lt_succ_iff.mp ((OrdIdx.fin_lt_fin kv (N + 1)).1 hb.2.1)
          rw [PLT_iff] at hlt
          rcases hlt with huv | ⟨heq, hab⟩
          · have hlt_k : ku < kv := (OrdIdx.fin_lt_fin ku kv).1 huv
            have hku_lt : ku < N := by omega
            have h1 : evalNP N (.D (.fin ku) as) < baseN (ku + 1) := evalNP_lt_baseN_succ N hku_lt as
            have h2 : baseN (ku + 1) ≤ baseN kv := baseN_mono hlt_k
            by_cases hkv_lt : kv < N
            · exact (h1.trans_le h2).trans (baseN_lt_evalNP_of_lt N hkv_lt bs)
            · have hkv_eq : kv = N := by omega
              rw [hkv_eq] at h2 ⊢
              exact (h1.trans_le h2).trans_le (baseN_le_evalNP_top N bs)
          · injection heq with hk_eq
            subst hk_eq
            simp only [PTerm.wt] at hwt
            have has_bs : evalN N as < evalN N bs :=
              ih.2 as bs (by omega) ⟨ha.1.1, ha.2.2⟩ ⟨hb.1.1, hb.2.2⟩ hab
            simp only [evalNP]
            split_ifs with hku_lt
            · -- `ku < N`: `psiN N ku (evalN N as) < psiN N ku (evalN N bs)`
              apply psiN_lt_of_hull has_bs
              -- Inner structural induction showing `GenHull [baseN N] (fsN N ku) (psiN N ku (evalN N bs)) (evalN N t)`
              -- for all `t` with `t.wt ≤ as.wt`, `IsOTBelow (.fin (N + 1)) t`, and `∀ c ∈ G_ku t, TLT c bs`.
              have hull_aux : ∀ n,
                  (∀ x : PTerm, x.wt ≤ n → x.wt ≤ Term.wt as →
                    IsOTPBelow (.fin (N + 1)) x →
                    (∀ c ∈ x.G (.fin ku), TLT c bs) →
                    GenHull [baseN N] (fsN N ku) (psiN N ku (evalN N bs)) (evalNP N x)) ∧
                  (∀ t : Term, Term.wt t ≤ n → Term.wt t ≤ Term.wt as →
                    IsOTBelow (.fin (N + 1)) t →
                    (∀ c ∈ Term.G (.fin ku) t, TLT c bs) →
                    GenHull [baseN N] (fsN N ku) (psiN N ku (evalN N bs)) (evalN N t)) := by
                intro n
                induction n with
                | zero =>
                  refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ _ _ => ?_⟩
                  cases t with
                  | nil =>
                    exact .old ((zero_le (a := baseN ku)).trans_lt (psiN_spec N ku (evalN N bs)).1)
                  | cons _ _ => simp [Term.wt] at ht
                | succ n ihn =>
                  constructor
                  · intro x hxn hxas hx hG
                    cases x with | D w ds =>
                    simp only [PTerm.wt] at hxn hxas
                    cases w with
                    | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
                    | fin kw =>
                      have hkw : kw ≤ N := Nat.lt_succ_iff.mp ((OrdIdx.fin_lt_fin kw (N + 1)).1 hx.2.1)
                      by_cases hlt_w : kw < ku
                      · -- `kw < ku`: value `< baseN (kw + 1) ≤ baseN ku < psiN N ku (evalN N bs)`
                        have hlt_v : evalNP N (.D (.fin kw) ds) < psiN N ku (evalN N bs) :=
                          ((evalNP_lt_baseN_succ N (by omega) ds).trans_le (baseN_mono hlt_w)).trans
                            (psiN_spec N ku (evalN N bs)).1
                        exact .old hlt_v
                      · have hnotlt : ¬ (OrdIdx.fin kw < OrdIdx.fin ku) := by
                          simpa [OrdIdx.fin_lt_fin] using hlt_w
                        have hds_G : ∀ c ∈ Term.G (.fin ku) ds, TLT c bs := fun c hc =>
                          hG c (by simp [PTerm.G, hnotlt, hc])
                        have hds_hull : GenHull [baseN N] (fsN N ku) (psiN N ku (evalN N bs)) (evalN N ds) :=
                          ihn.2 ds (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ hds_G
                        by_cases heq_w : kw = ku
                        · subst heq_w
                          have hds_lt_bs : TLT ds bs := hG ds (by simp [PTerm.G, hnotlt])
                          have hval_lt : evalN N ds < evalN N bs :=
                            ih.2 ds bs (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hb.1.1, hb.2.2⟩ hds_lt_bs
                          simp only [evalNP, if_pos hku_lt]
                          exact .old (psiN_lt_of_hull hval_lt hds_hull)
                        · by_cases hkw_lt : kw < N
                          · -- `ku < kw < N`: `psiN N kw ∈ fsN N ku`
                            simp only [evalNP, if_pos hkw_lt]
                            exact .app (psiN_mem_fsN (by omega) hkw_lt) hds_hull
                          · -- `kw = N`: `ω ^ (baseN N + evalN N ds)`
                            have hkw_eq : kw = N := by omega
                            subst hkw_eq
                            simp only [evalNP, lt_irrefl, ↓reduceIte]
                            exact .exp (.add (.c (List.mem_cons_self ..)) hds_hull)
                  · intro t htn htas ht hG
                    cases t with
                    | nil =>
                      exact .old ((zero_le (a := baseN ku)).trans_lt (psiN_spec N ku (evalN N bs)).1)
                    | cons x xs =>
                      simp only [Term.wt] at htn htas
                      have hxG : ∀ c ∈ x.G (.fin ku), TLT c bs := fun c hc =>
                        hG c (by simp [Term.G, hc])
                      have hxsG : ∀ c ∈ Term.G (.fin ku) xs, TLT c bs := fun c hc =>
                        hG c (by simp [Term.G, hc])
                      exact .add
                        (ihn.1 x (by omega) (by omega) ⟨ht.1.1, ht.2.1⟩ hxG)
                        (ihn.2 xs (by omega) (by omega) ⟨ht.1.2.1, ht.2.2⟩ hxsG)
              exact (hull_aux (Term.wt as)).2 as le_rfl le_rfl ⟨ha.1.1, ha.2.2⟩
                (fun c hc => TLT_trans (ha.1.2 c hc) hab)
            · -- `ku = N`: `ω ^ (baseN N + evalN N as) < ω ^ (baseN N + evalN N bs)`
              exact (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left (baseN N)).mpr has_bs)
    refine ⟨hP, fun a b hwt ha hb hlt => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons y ys =>
        exact (evalNP_pos N hb.2.1).trans_le le_self_add
    | cons x xs =>
      cases b with
      | nil => exact False.elim (not_TLT_nil _ hlt)
      | cons y ys =>
        simp only [Term.wt] at hwt
        rw [TLT_cons_cons] at hlt
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · have hxy_val : evalNP N x < evalNP N y :=
            hP x y (by omega) ⟨ha.1.1, ha.2.1⟩ ⟨hb.1.1, hb.2.1⟩ hxy
          have hxs_lt : evalN N xs < evalNP N y := by
            apply evalN_lt_of_forall_lt N (evalNP_isPrincipal_add N hb.2.1) (evalNP_pos N hb.2.1)
            intro z hz
            have hz_sub : z.SubscriptsLt (.fin (N + 1)) := Term.subscriptsLt_mem ha.2.2 hz
            have hz_ot : IsOTP z := isOT_mem ha.1.2.1 hz
            have hz_le : PLE z x := ha.1.2.2 z hz
            have hz_lt : PLT z y := by
              rcases hz_le with hzx | rfl
              · exact PLT_trans hzx hxy
              · exact hxy
            have hz_wt : z.wt ≤ Term.wt xs := by
              clear hz_sub hz_ot hz_le hz_lt hxy hxy_val ha hb hwt
              induction xs with
              | nil => simp at hz
              | cons w ws ihw =>
                rcases List.mem_cons.mp hz with rfl | hz'
                · simp [Term.wt]; omega
                · have := ihw hz'; simp [Term.wt]; omega
            exact hP z y (by omega) ⟨hz_ot, hz_sub⟩ ⟨hb.1.1, hb.2.1⟩ hz_lt
          exact (evalNP_isPrincipal_add N hb.2.1 hxy_val hxs_lt).trans_le le_self_add
        · exact (add_lt_add_iff_left (evalNP N x)).mpr
            (ih.2 xs ys (by omega) ⟨ha.1.2.1, ha.2.2⟩ ⟨hb.1.2.1, hb.2.2⟩ hxs)

theorem evalN_strictMono (N : ℕ) {a b : Term}
    (ha : IsOTBelow (.fin (N + 1)) a) (hb : IsOTBelow (.fin (N + 1)) b)
    (hlt : TLT a b) : evalN N a < evalN N b :=
  (evalN_strictMono_aux N (Term.wt a + Term.wt b)).2 a b le_rfl ha hb hlt

/-- Every `SubscriptsLt (.fin (N + 1))` term has `evalN N t` inside `GenHull [baseN N] (fsN N 0) (psiN N 0 (capN N))`
for `1 ≤ N`. -/
theorem evalN_mem_genHull_capN {N : ℕ} (hN : 1 ≤ N) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin (N + 1)) →
      GenHull [baseN N] (fsN N 0) (psiN N 0 (capN N)) (evalNP N x)) ∧
    (∀ t : Term, Term.wt t ≤ n → Term.SubscriptsLt (.fin (N + 1)) t →
      GenHull [baseN N] (fsN N 0) (psiN N 0 (capN N)) (evalN N t)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ => ?_⟩
    cases t with
    | nil => exact .old (psiN_spec N 0 (capN N)).1
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u d =>
      simp only [PTerm.wt] at hx
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hsub.1)
      | fin k =>
        have hkN : k ≤ N := Nat.lt_succ_iff.mp ((OrdIdx.fin_lt_fin k (N + 1)).1 hsub.1)
        have hd_hull : GenHull [baseN N] (fsN N 0) (psiN N 0 (capN N)) (evalN N d) :=
          ih.2 d (by omega) hsub.2
        cases k with
        | zero =>
          simp only [evalNP, if_pos (by omega : 0 < N)]
          exact .old (psiN_lt_of_hull (evalN_lt_capN N hsub.2) hd_hull)
        | succ k' =>
          by_cases hk_lt : k' + 1 < N
          · simp only [evalNP, if_pos hk_lt]
            exact .app (psiN_mem_fsN (Nat.zero_lt_succ k') hk_lt) hd_hull
          · have heq : k' + 1 = N := by omega
            rw [heq]
            simp only [evalNP, lt_irrefl, ↓reduceIte]
            exact .exp (.add (.c (List.mem_cons_self ..)) hd_hull)
    · intro t ht hsub
      cases t with
      | nil => exact .old (psiN_spec N 0 (capN N)).1
      | cons x xs =>
        simp only [Term.wt] at ht
        exact .add (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem evalN_lt_psiN_capN {N : ℕ} (hN : 1 ≤ N) {a : Cut} (ha : CutLt a (level N)) :
    evalN N a.val < psiN N 0 (capN N) := by
  have h42 := lemma_4_2_2 a.2.1 ha
  have hE := psiN_E N 0 (capN N)
  apply evalN_lt_of_forall_lt N (E_isPrincipal_add hE) (ep hE)
  intro x hx
  have hx_sub : x.SubscriptsLt (.fin (N + 1)) := Term.subscriptsLt_mem h42.2.2 hx
  have hx_ord : x.ord = .fin 0 := by
    cases hval : a.val with
    | nil => simp [hval] at hx
    | cons y ys =>
      rw [hval] at h42 hx
      have hy0 : y.ord = .fin 0 := h42.1
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hy0
      · have ha_ot : IsOT (y :: ys) := by rw [← hval]; exact a.2.1
        have hle : x.ord ≤ y.ord := ord_le_of_PLE (ha_ot.2.2 x hxs)
        rw [hy0] at hle
        rcases hle with hlt | heq
        · cases x with | D w _ => cases w <;> simp [PTerm.ord] at hlt
        · exact heq
  cases x with | D u d =>
  simp only [PTerm.ord] at hx_ord
  subst hx_ord
  simp only [evalNP, if_pos (by omega : 0 < N)]
  exact psiN_lt_of_hull (evalN_lt_capN N hx_sub.2)
    ((evalN_mem_genHull_capN hN (Term.wt d)).2 d le_rfl hx_sub.2)

theorem index_le_evalN (N : ℕ) : ∀ a : Cut, CutLt a (level N) → index a ≤ evalN N a.val := by
  intro a
  induction a using WellFounded.induction cut_wf with
  | h a ih =>
    intro ha
    have h42a := lemma_4_2_2 a.2.1 ha
    refine not_lt.mp fun hlt => ?_
    obtain ⟨b, hb⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt a))
    have hba : CutLt b a := (Ordinal.typein_lt_typein CutLt).1 (hb.symm ▸ hlt)
    have hbN : CutLt b (level N) := CutLt.trans hba ha
    have h42b := lemma_4_2_2 b.2.1 hbN
    have hcontra : index b < evalN N a.val :=
      (ih b hba hbN).trans_lt (evalN_strictMono N h42b.2 h42a.2 hba)
    exact hcontra.ne hb

/-- **Uniform `N`-cardinal collapsing upper bound** for all `N ≥ 1`:
`index (level N) ≤ psiN N 0 (capN N)`. -/
theorem index_level_le_psiN {N : ℕ} (hN : 1 ≤ N) :
    index (level N) ≤ psiN N 0 (capN N) := by
  refine not_lt.mp fun hlt => ?_
  obtain ⟨a, ha_eq⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt (level N)))
  have ha : CutLt a (level N) := (Ordinal.typein_lt_typein CutLt).1 (ha_eq.symm ▸ hlt)
  have hcontra : index a < psiN N 0 (capN N) :=
    (index_le_evalN N a ha).trans_lt (evalN_lt_psiN_capN hN ha)
  exact hcontra.ne ha_eq

/-- Base case `N = 0`: `index (level 0) ≤ ε_ 0`. -/
theorem index_level_zero_le_eps0 : index (level 0) ≤ ε_ 0 := by
  refine not_lt.mp fun hlt => ?_
  obtain ⟨a, ha_eq⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt (level 0)))
  have ha : CutLt a (level 0) := (Ordinal.typein_lt_typein CutLt).1 (ha_eq.symm ▸ hlt)
  have h42 := lemma_4_2_2 a.2.1 ha
  have hlt' := evalN_lt_capN 0 h42.2.2
  simp only [capN, ↓reduceIte] at hlt'
  have hcontra : index a < ε_ 0 := (index_le_evalN 0 a ha).trans_lt hlt'
  exact hcontra.ne ha_eq

theorem psiN_zero_lt_omega_one (N : ℕ) (γ : O) : psiN N 0 γ < ω₁ := by
  simpa [ΩN] using (psiN_spec N 0 γ).2.1

/-- Global countable collapsing upper bound on Carlson's Buchholz ordinal `O`:
`DotBuchholzReference.O ≤ ⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1)) < ω₁`. -/
theorem O_le_iSup_psiN :
    DotBuchholzReference.O ≤ ⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1)) := by
  rw [level_sup]
  refine Ordinal.iSup_le fun n => ?_
  cases n with
  | zero =>
    have h01 : index (level 0) < index (level 1) :=
      (Ordinal.typein_lt_typein CutLt).2 (by
        change TLT [.D (.fin 0) [.D (.fin 1) []]] [.D (.fin 0) [.D (.fin 2) []]]
        exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
          (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))))⟩))))
    exact (h01.le.trans (index_level_le_psiN (N := 1) le_rfl)).trans
      (Ordinal.le_iSup (fun N : ℕ => psiN (N + 1) 0 (capN (N + 1))) 0)
  | succ k =>
    exact (index_level_le_psiN (N := k + 1) (Nat.succ_pos k)).trans
      (Ordinal.le_iSup (fun N : ℕ => psiN (N + 1) 0 (capN (N + 1))) k)

theorem iSup_psiN_lt_omega_one :
    (⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1))) < ω₁ :=
  Ordinal.iSup_lt_omega_one fun N => psiN_zero_lt_omega_one (N + 1) (capN (N + 1))

end UniformEval


/-! ### Section 4: Calibration Comparisons (`howardThreshold`, `Gain2Omega2Upper`, `calibration_cut_iff`) -/

section CalibrationComparisons

/-! #### 4.1 Level 1 agrees with the `O13Gain2` / `howardThreshold` bound -/

theorem fsN_one_zero : fsN 1 0 = [] := by
  simp [fsN, psiStack]

theorem genHull_one_to_O13 {b u : O} (h : GenHull [baseN 1] (fsN 1 0) b u) :
    O13Gain2.Hull b u := by
  induction h with
  | old l => exact .old l
  | c hc =>
    simp only [List.mem_singleton] at hc
    rw [hc]
    change O13Gain2.Hull b (ΩN 1)
    simpa [ΩN, O13Gain2.Ω] using O13Gain2.Hull.top
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | exp _ ih => exact .exp ih
  | app hf =>
    rw [fsN_one_zero] at hf
    simp at hf

theorem O13_reflect_to_genReflect_one {a t : O} (h : O13Gain2.Reflect a t) :
    GenReflect [baseN 1] (fsN 1 0) a t := by
  induction a using WellFoundedLT.induction generalizing t with
  | ind a ih =>
    rw [GenReflect]
    refine ⟨h.e, fun u hut hu x hxa => ?_⟩
    obtain ⟨b, hxb, hba, hb⟩ := h.sub hut (genHull_one_to_O13 hu) hxa
    exact ⟨b, hxb, hba, ih b hba hb⟩

theorem omega1_pos : (0 : O) < Ω₁ := Ordinal.omega_pos _

/-- At `N = 1`, the uniform collapsing cap `psiN 1 0 (capN 1)` is bounded above by
`howardThreshold = O13Gain2.psi (band 1) 0`. -/
theorem psiN_one_le_howard : psiN 1 0 (capN 1) ≤ howardThreshold := by
  rw [← O14Gain2.howard, capN_one]
  have hspec := O13Gain2.psiSpec (band 1) (show (0 : O) < Ω from Ordinal.omega_pos _)
  exact genPsi_le (by simpa [baseN] using hspec.1) (O13_reflect_to_genReflect_one hspec.2.2)

/-- Corollary: `index (level 1) ≤ howardThreshold` via the uniform `N = 1` specialization. -/
theorem index_level_one_le_howard : index (level 1) ≤ howardThreshold :=
  (index_level_le_psiN (N := 1) le_rfl).trans psiN_one_le_howard

/-! #### 4.2 Direct two-cardinal upper bound against `Gain2Omega2Upper` -/

mutual
/-- Direct two-cardinal Buchholz evaluator into `Gain2Omega2Upper`'s `psi0`/`psi1`/`Ω₂`. -/
noncomputable def eval2P : PTerm → O
  | .D (.fin 0) a => psi0 (eval2 a) 0
  | .D (.fin 1) a => psi1 (eval2 a) Ω₁
  | .D (.fin 2) a => ω ^ (Ω₂ + eval2 a)
  | .D _ _ => 0

noncomputable def eval2 : Term → O
  | [] => 0
  | x :: xs => eval2P x + eval2 xs
end

theorem eval2P_isPrincipal_add {x : PTerm} (hx : x.SubscriptsLt (.fin 3)) :
    Ordinal.IsPrincipal (· + ·) (eval2P x) := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    have hk : k < 3 := (OrdIdx.fin_lt_fin k 3).1 hx.1
    match k with
    | 0 => exact E_isPrincipal_add (psi0Spec (eval2 a) omega1_pos).2.2.e
    | 1 => exact E_isPrincipal_add (psi1Spec (eval2 a) omega1_lt_omega2).2.2.e
    | 2 => exact isPrincipal_add_omega0_opow (Ω₂ + eval2 a)
    | k + 3 => omega

theorem eval2P_pos {x : PTerm} (hx : x.SubscriptsLt (.fin 3)) : 0 < eval2P x := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    have hk : k < 3 := (OrdIdx.fin_lt_fin k 3).1 hx.1
    match k with
    | 0 => exact (psi0Spec (eval2 a) omega1_pos).1
    | 1 => exact omega1_pos.trans (psi1Spec (eval2 a) omega1_lt_omega2).1
    | 2 => exact Ordinal.opow_pos (Ω₂ + eval2 a) omega0_pos
    | k + 3 => omega

theorem eval2_lt_of_forall_lt {a : Term} {y : O}
    (hy : Ordinal.IsPrincipal (· + ·) y) (hy0 : 0 < y)
    (hmem : ∀ x ∈ a, eval2P x < y) : eval2 a < y := by
  induction a with
  | nil => exact hy0
  | cons x xs ih =>
    exact hy (hmem x List.mem_cons_self) (ih fun z hz => hmem z (List.mem_cons_of_mem _ hz))

theorem omega2_lt_band2_one : Ω₂ < band2 1 :=
  (lt_add_one Ω₂).trans_le ((show Order.IsNormal epsilon from isNormal_veblen _).strictMono.id_le _)

theorem eval2P_lt_band2_one_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin 3) → eval2P x < band2 1) ∧
    (∀ a : Term, Term.wt a ≤ n → Term.SubscriptsLt (.fin 3) a → eval2 a < band2 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha _ => ?_⟩
    cases a with
    | nil => exact ep (band2E 1)
    | cons _ _ => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hsub.1)
      | fin k =>
        have hk : k < 3 := (OrdIdx.fin_lt_fin k 3).1 hsub.1
        match k with
        | 0 => exact ((psi0Spec (eval2 a) omega1_pos).2.1.trans omega1_lt_omega2).trans omega2_lt_band2_one
        | 1 => exact (psi1Spec (eval2 a) omega1_lt_omega2).2.1.trans omega2_lt_band2_one
        | 2 => exact pow (band2E 1) (plus (band2E 1) omega2_lt_band2_one (ih.2 a (by omega) hsub.2))
        | k + 3 => omega
    · intro a ha hsub
      cases a with
      | nil => exact ep (band2E 1)
      | cons x xs =>
        simp only [Term.wt] at ha
        exact plus (band2E 1) (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem eval2_lt_band2_one {a : Term} (ha : Term.SubscriptsLt (.fin 3) a) :
    eval2 a < band2 1 :=
  (eval2P_lt_band2_one_aux (Term.wt a)).2 a le_rfl ha

theorem eval2_strictMono_aux : ∀ M,
    (∀ a b : PTerm, a.wt + b.wt ≤ M →
      IsOTPBelow (.fin 3) a → IsOTPBelow (.fin 3) b →
      PLT a b → eval2P a < eval2P b) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ M →
      IsOTBelow (.fin 3) a → IsOTBelow (.fin 3) b →
      TLT a b → eval2 a < eval2 b) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h _ _ hlt => ?_⟩
    cases b with
    | nil => exact False.elim (not_TLT_nil a hlt)
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    have hP : ∀ a b : PTerm, a.wt + b.wt ≤ M + 1 →
        IsOTPBelow (.fin 3) a → IsOTPBelow (.fin 3) b →
        PLT a b → eval2P a < eval2P b := by
      intro a b hwt ha hb hlt
      cases a with | D u as =>
      cases b with | D v bs =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ ha.2.1)
      | fin ku =>
        cases v with
        | omega => exact False.elim (OrdIdx.not_omega_lt _ hb.2.1)
        | fin kv =>
          have hku : ku < 3 := (OrdIdx.fin_lt_fin ku 3).1 ha.2.1
          have hkv : kv < 3 := (OrdIdx.fin_lt_fin kv 3).1 hb.2.1
          rw [PLT_iff] at hlt
          rcases hlt with huv | ⟨heq, hab⟩
          · have hlt_k : ku < kv := (OrdIdx.fin_lt_fin ku kv).1 huv
            match ku, kv with
            | 0, 1 =>
              exact (psi0Spec (eval2 as) omega1_pos).2.1.trans (psi1Spec (eval2 bs) omega1_lt_omega2).1
            | 0, 2 =>
              exact ((psi0Spec (eval2 as) omega1_pos).2.1.trans omega1_lt_omega2).trans_le
                (le_self_add.trans (right_le_opow _ one_lt_omega0))
            | 1, 2 =>
              exact (psi1Spec (eval2 as) omega1_lt_omega2).2.1.trans_le
                (le_self_add.trans (right_le_opow _ one_lt_omega0))
            | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
          · injection heq with hk_eq
            subst hk_eq
            simp only [PTerm.wt] at hwt
            have has_bs : eval2 as < eval2 bs :=
              ih.2 as bs (by omega) ⟨ha.1.1, ha.2.2⟩ ⟨hb.1.1, hb.2.2⟩ hab
            match ku with
            | 0 =>
              apply psi0_lt_of_hull0 has_bs omega1_pos
              have hull0_aux : ∀ n,
                  (∀ x : PTerm, x.wt ≤ n → x.wt ≤ Term.wt as →
                    IsOTPBelow (.fin 3) x → (∀ c ∈ x.G (.fin 0), TLT c bs) →
                    Hull0 (psi0 (eval2 bs) 0) (eval2P x)) ∧
                  (∀ t : Term, Term.wt t ≤ n → Term.wt t ≤ Term.wt as →
                    IsOTBelow (.fin 3) t → (∀ c ∈ Term.G (.fin 0) t, TLT c bs) →
                    Hull0 (psi0 (eval2 bs) 0) (eval2 t)) := by
                intro n
                induction n with
                | zero =>
                  refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ _ _ => ?_⟩
                  cases t with
                  | nil => exact .old (psi0Spec (eval2 bs) omega1_pos).1
                  | cons _ _ => simp [Term.wt] at ht
                | succ n ihn =>
                  constructor
                  · intro x hxn hxas hx hG
                    cases x with | D w ds =>
                    simp only [PTerm.wt] at hxn hxas
                    cases w with
                    | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
                    | fin kw =>
                      have hkw : kw < 3 := (OrdIdx.fin_lt_fin kw 3).1 hx.2.1
                      have hnotlt : ¬ (OrdIdx.fin kw < OrdIdx.fin 0) := by
                        simp [OrdIdx.fin_lt_fin]
                      have hds_G : ∀ c ∈ Term.G (.fin 0) ds, TLT c bs := fun c hc =>
                        hG c (by simp [PTerm.G, hnotlt, hc])
                      have hds_hull : Hull0 (psi0 (eval2 bs) 0) (eval2 ds) :=
                        ihn.2 ds (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ hds_G
                      match kw with
                      | 0 =>
                        have hds_lt_bs : TLT ds bs := hG ds (by simp [PTerm.G, hnotlt])
                        have hval_lt : eval2 ds < eval2 bs :=
                          ih.2 ds bs (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hb.1.1, hb.2.2⟩ hds_lt_bs
                        exact .old (psi0_lt_of_hull0 hval_lt omega1_pos hds_hull)
                      | 1 =>
                        exact .p1 hds_hull .om1
                      | 2 =>
                        exact .exp (.add .om2 hds_hull)
                      | kw + 3 => omega
                  · intro t htn htas ht hG
                    cases t with
                    | nil => exact .old (psi0Spec (eval2 bs) omega1_pos).1
                    | cons x xs =>
                      simp only [Term.wt] at htn htas
                      exact .add
                        (ihn.1 x (by omega) (by omega) ⟨ht.1.1, ht.2.1⟩ (fun c hc => hG c (by simp [Term.G, hc])))
                        (ihn.2 xs (by omega) (by omega) ⟨ht.1.2.1, ht.2.2⟩ (fun c hc => hG c (by simp [Term.G, hc])))
              exact (hull0_aux (Term.wt as)).2 as le_rfl le_rfl ⟨ha.1.1, ha.2.2⟩
                (fun c hc => TLT_trans (ha.1.2 c hc) hab)
            | 1 =>
              apply psi1_lt_of_hull1 has_bs omega1_lt_omega2
              have hull1_aux : ∀ n,
                  (∀ x : PTerm, x.wt ≤ n → x.wt ≤ Term.wt as →
                    IsOTPBelow (.fin 3) x → (∀ c ∈ x.G (.fin 1), TLT c bs) →
                    Hull1 (psi1 (eval2 bs) Ω₁) (eval2P x)) ∧
                  (∀ t : Term, Term.wt t ≤ n → Term.wt t ≤ Term.wt as →
                    IsOTBelow (.fin 3) t → (∀ c ∈ Term.G (.fin 1) t, TLT c bs) →
                    Hull1 (psi1 (eval2 bs) Ω₁) (eval2 t)) := by
                intro n
                induction n with
                | zero =>
                  refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ _ _ => ?_⟩
                  cases t with
                  | nil => exact .old (omega1_pos.trans (psi1Spec (eval2 bs) omega1_lt_omega2).1)
                  | cons _ _ => simp [Term.wt] at ht
                | succ n ihn =>
                  constructor
                  · intro x hxn hxas hx hG
                    cases x with | D w ds =>
                    simp only [PTerm.wt] at hxn hxas
                    cases w with
                    | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
                    | fin kw =>
                      have hkw : kw < 3 := (OrdIdx.fin_lt_fin kw 3).1 hx.2.1
                      match kw with
                      | 0 =>
                        exact .old ((psi0Spec (eval2 ds) omega1_pos).2.1.trans
                          (psi1Spec (eval2 bs) omega1_lt_omega2).1)
                      | 1 =>
                        have hnotlt : ¬ (OrdIdx.fin 1 < OrdIdx.fin 1) := by
                          simp [OrdIdx.fin_lt_fin]
                        have hds_G : ∀ c ∈ Term.G (.fin 1) ds, TLT c bs := fun c hc =>
                          hG c (by simp [PTerm.G, hnotlt, hc])
                        have hds_hull : Hull1 (psi1 (eval2 bs) Ω₁) (eval2 ds) :=
                          ihn.2 ds (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ hds_G
                        have hds_lt_bs : TLT ds bs := hG ds (by simp [PTerm.G, hnotlt])
                        have hval_lt : eval2 ds < eval2 bs :=
                          ih.2 ds bs (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hb.1.1, hb.2.2⟩ hds_lt_bs
                        exact .old (psi1_lt_of_hull1 hval_lt omega1_lt_omega2 hds_hull)
                      | 2 =>
                        have hnotlt : ¬ (OrdIdx.fin 2 < OrdIdx.fin 1) := by
                          simp [OrdIdx.fin_lt_fin]
                        have hds_G : ∀ c ∈ Term.G (.fin 1) ds, TLT c bs := fun c hc =>
                          hG c (by simp [PTerm.G, hnotlt, hc])
                        have hds_hull : Hull1 (psi1 (eval2 bs) Ω₁) (eval2 ds) :=
                          ihn.2 ds (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ hds_G
                        exact .exp (.add .om2 hds_hull)
                      | kw + 3 => omega
                  · intro t htn htas ht hG
                    cases t with
                    | nil => exact .old (omega1_pos.trans (psi1Spec (eval2 bs) omega1_lt_omega2).1)
                    | cons x xs =>
                      simp only [Term.wt] at htn htas
                      exact .add
                        (ihn.1 x (by omega) (by omega) ⟨ht.1.1, ht.2.1⟩ (fun c hc => hG c (by simp [Term.G, hc])))
                        (ihn.2 xs (by omega) (by omega) ⟨ht.1.2.1, ht.2.2⟩ (fun c hc => hG c (by simp [Term.G, hc])))
              exact (hull1_aux (Term.wt as)).2 as le_rfl le_rfl ⟨ha.1.1, ha.2.2⟩
                (fun c hc => TLT_trans (ha.1.2 c hc) hab)
            | 2 =>
              exact (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left Ω₂).mpr has_bs)
            | ku + 3 => omega
    refine ⟨hP, fun a b hwt ha hb hlt => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons y ys => exact (eval2P_pos hb.2.1).trans_le le_self_add
    | cons x xs =>
      cases b with
      | nil => exact False.elim (not_TLT_nil _ hlt)
      | cons y ys =>
        simp only [Term.wt] at hwt
        rw [TLT_cons_cons] at hlt
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · have hxy_val : eval2P x < eval2P y :=
            hP x y (by omega) ⟨ha.1.1, ha.2.1⟩ ⟨hb.1.1, hb.2.1⟩ hxy
          have hxs_lt : eval2 xs < eval2P y := by
            apply eval2_lt_of_forall_lt (eval2P_isPrincipal_add hb.2.1) (eval2P_pos hb.2.1)
            intro z hz
            have hz_sub : z.SubscriptsLt (.fin 3) := Term.subscriptsLt_mem ha.2.2 hz
            have hz_ot : IsOTP z := isOT_mem ha.1.2.1 hz
            have hz_le : PLE z x := ha.1.2.2 z hz
            have hz_lt : PLT z y := by
              rcases hz_le with hzx | rfl
              · exact PLT_trans hzx hxy
              · exact hxy
            have hz_wt : z.wt ≤ Term.wt xs := by
              clear hz_sub hz_ot hz_le hz_lt hxy hxy_val ha hb hwt
              induction xs with
              | nil => simp at hz
              | cons w ws ihw =>
                rcases List.mem_cons.mp hz with rfl | hz'
                · simp [Term.wt]; omega
                · have := ihw hz'; simp [Term.wt]; omega
            exact hP z y (by omega) ⟨hz_ot, hz_sub⟩ ⟨hb.1.1, hb.2.1⟩ hz_lt
          exact (eval2P_isPrincipal_add hb.2.1 hxy_val hxs_lt).trans_le le_self_add
        · exact (add_lt_add_iff_left (eval2P x)).mpr
            (ih.2 xs ys (by omega) ⟨ha.1.2.1, ha.2.2⟩ ⟨hb.1.2.1, hb.2.2⟩ hxs)

theorem eval2_strictMono {a b : Term} (ha : IsOTBelow (.fin 3) a) (hb : IsOTBelow (.fin 3) b)
    (hlt : TLT a b) : eval2 a < eval2 b :=
  (eval2_strictMono_aux (Term.wt a + Term.wt b)).2 a b le_rfl ha hb hlt

theorem eval2_mem_hull0_band2_one : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin 3) → Hull0 (psi0 (band2 1) 0) (eval2P x)) ∧
    (∀ t : Term, Term.wt t ≤ n → Term.SubscriptsLt (.fin 3) t → Hull0 (psi0 (band2 1) 0) (eval2 t)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ => ?_⟩
    cases t with
    | nil => exact .old (psi0Spec (band2 1) omega1_pos).1
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u d =>
      simp only [PTerm.wt] at hx
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hsub.1)
      | fin k =>
        have hk : k < 3 := (OrdIdx.fin_lt_fin k 3).1 hsub.1
        have hd_hull : Hull0 (psi0 (band2 1) 0) (eval2 d) := ih.2 d (by omega) hsub.2
        match k with
        | 0 => exact .old (psi0_lt_of_hull0 (eval2_lt_band2_one hsub.2) omega1_pos hd_hull)
        | 1 => exact .p1 hd_hull .om1
        | 2 => exact .exp (.add .om2 hd_hull)
        | k + 3 => omega
    · intro t ht hsub
      cases t with
      | nil => exact .old (psi0Spec (band2 1) omega1_pos).1
      | cons x xs =>
        simp only [Term.wt] at ht
        exact .add (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem eval2_lt_psi0_band2_one {a : Cut} (ha : CutLt a (level 2)) :
    eval2 a.val < psi0 (band2 1) 0 := by
  have h42 := lemma_4_2_2 a.2.1 ha
  have hE := (psi0Spec (band2 1) omega1_pos).2.2.e
  apply eval2_lt_of_forall_lt (E_isPrincipal_add hE) (ep hE)
  intro x hx
  have hx_sub : x.SubscriptsLt (.fin 3) := Term.subscriptsLt_mem h42.2.2 hx
  have hx_ord : x.ord = .fin 0 := by
    cases hval : a.val with
    | nil => simp [hval] at hx
    | cons y ys =>
      rw [hval] at h42 hx
      have hy0 : y.ord = .fin 0 := h42.1
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hy0
      · have ha_ot : IsOT (y :: ys) := by rw [← hval]; exact a.2.1
        have hle : x.ord ≤ y.ord := ord_le_of_PLE (ha_ot.2.2 x hxs)
        rw [hy0] at hle
        rcases hle with hlt | heq
        · cases x with | D w _ => cases w <;> simp [PTerm.ord] at hlt
        · exact heq
  cases x with | D u d =>
  simp only [PTerm.ord] at hx_ord
  subst hx_ord
  exact psi0_lt_of_hull0 (eval2_lt_band2_one hx_sub.2) omega1_pos
    ((eval2_mem_hull0_band2_one (Term.wt d)).2 d le_rfl hx_sub.2)

theorem index_le_eval2 : ∀ a : Cut, CutLt a (level 2) → index a ≤ eval2 a.val := by
  intro a
  induction a using WellFounded.induction cut_wf with
  | h a ih =>
    intro ha
    have h42a := lemma_4_2_2 a.2.1 ha
    refine not_lt.mp fun hlt => ?_
    obtain ⟨b, hb⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt a))
    have hba : CutLt b a := (Ordinal.typein_lt_typein CutLt).1 (hb.symm ▸ hlt)
    have hb2 : CutLt b (level 2) := CutLt.trans hba ha
    have h42b := lemma_4_2_2 b.2.1 hb2
    have hcontra : index b < eval2 a.val :=
      (ih b hba hb2).trans_lt (eval2_strictMono h42b.2 h42a.2 hba)
    exact hcontra.ne hb

/-- **Direct two-cardinal upper bound against `Gain2Omega2Upper`**:
`index (level 2) ≤ Gain2Omega2Upper.psi0 (Gain2Omega2Upper.band2 1) 0 < ω₁`. -/
theorem index_level_two_le_psi0_band2_one :
    index (level 2) ≤ psi0 (band2 1) 0 := by
  refine not_lt.mp fun hlt => ?_
  obtain ⟨a, ha_eq⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt (level 2)))
  have ha : CutLt a (level 2) := (Ordinal.typein_lt_typein CutLt).1 (ha_eq.symm ▸ hlt)
  have hcontra : index a < psi0 (band2 1) 0 :=
    (index_le_eval2 a ha).trans_lt (eval2_lt_psi0_band2_one ha)
  exact hcontra.ne ha_eq

theorem psi0_band2_one_lt_omega_one : psi0 (band2 1) 0 < ω₁ :=
  (psi0Spec (band2 1) omega1_pos).2.1

/-! #### 4.3 `calibration_cut_iff` reduction via the uniform `N`-cardinal upper bounds -/

/-- Sufficient condition for `HasRankRaw Named.bo DotBuchholzReference.O` using the uniform
`N`-cardinal collapsing upper bounds `psiN (N + 1) 0 (capN (N + 1))` in place of `index (level n)`
on the lower-domination half of `DotBuchholzReference.calibration_cut_iff`. -/
theorem hasRankRaw_bo_of_psiN_domination
    (hup : ∀ m, ∃ n, fundamentalGain m < index (level n))
    (hdn : ∀ N : ℕ, ∃ m, psiN (N + 1) 0 (capN (N + 1)) < fundamentalGain m) :
    HasRankRaw Named.bo DotBuchholzReference.O := by
  rw [calibration_cut_iff]
  refine ⟨hup, fun n => ?_⟩
  cases n with
  | zero =>
    obtain ⟨m, hm⟩ := hdn 0
    have h01 : index (level 0) < index (level 1) :=
      (Ordinal.typein_lt_typein CutLt).2 (by
        change TLT [.D (.fin 0) [.D (.fin 1) []]] [.D (.fin 0) [.D (.fin 2) []]]
        exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
          (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))))⟩))))
    exact ⟨m, (h01.le.trans (index_level_le_psiN (N := 1) le_rfl)).trans_lt hm⟩
  | succ k =>
    obtain ⟨m, hm⟩ := hdn k
    exact ⟨m, (index_level_le_psiN (N := k + 1) (Nat.succ_pos k)).trans_lt hm⟩

end CalibrationComparisons

#print axioms index_level_zero_le_eps0
#print axioms index_level_le_psiN
#print axioms O_le_iSup_psiN
#print axioms iSup_psiN_lt_omega_one
#print axioms psiN_one_le_howard
#print axioms index_level_one_le_howard
#print axioms index_level_two_le_psi0_band2_one
#print axioms psi0_band2_one_lt_omega_one
#print axioms hasRankRaw_bo_of_psiN_domination

end LogicUnity.CrossRepo.ConeBuchholzNCardinal
