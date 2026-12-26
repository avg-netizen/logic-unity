-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeBuchholzNCardinal; 324 of 1299 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotBuchholzReferenceCut
import LogicUnity.CrossRepo.O11Gain2Rules

/-! # ConeBuchholzNCardinal

47 of the 91 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeBuchholzNCardinal:
`O`, `ΩN`, `baseN`, `capN`, `omegaN_strictMono`, `omegaN_pos`, `omega0_lt_omegaN_succ`,
`baseN_lt_omegaN_succ`, `baseN_mono`, `aleph_succ_isRegular`, `aleph0_lt_aleph_succ`, `lt_omegaN_iff_card_lt`,
`iSup_lt_omegaN_succ`, `omegaN_succ_add`, `omegaN_succ_pow`, `omegaN_succ_succ`, `omegaN_succ_E`, `capN_E`,
`baseN_lt_capN`, `E_isPrincipal_add` and 16 more.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzNCardinal

open Ordinal Order

open O6Gain2 (E ep plus pow big)

open LogicUnity.CrossRepo.DotBuchholzReferenceSource

open LogicUnity.CrossRepo.DotBuchholzReference

open LogicUnity.TrackA LogicUnity.TrackA.Raw

open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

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

end LogicUnity.CrossRepo.ConeBuchholzNCardinal
