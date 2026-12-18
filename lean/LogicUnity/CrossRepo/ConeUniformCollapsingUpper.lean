import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.BOFixedPoint
import R1Calculator

/-!
# CONE Up: Uniform `N`-Cardinal Binary Collapsing Upper Bound on `compactTree n` and `Bheight`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Up direction: `B ≤ O` / `Bheight ≤ O`) by proving
an unconditional ZFC uniform `N`-cardinal binary collapsing upper bound on `DotConeCompactRank.compactTree n`
and `DotConeCompactRank.fundamentalTree m`:

1. **Section 1**: Uniform `N`-cardinal binary collapsing hierarchy `GenHull2`, `GenReflect2`,
   `genPsi2`, `psiB N k γ x` over the regular cardinals `ΩN (k + 1) = ω_{k+1}` for all `N : ℕ`
   and `k < N`, proved unconditionally in ZFC.
2. **Section 2**: Scope-indexed `InTree` bound for `DotConeOwnerComposition.Tree (sig r)`,
   height dominance (`InTree → height ≤ a`), `weaken` / `Ready.push` preservation, and
   `InTree` hull-intersection invariance (`InTree_inter_hull_iff`).
3. **Section 3**: Uniform closure of `nodeI`/`nodeF`/`nodeB`, `foldReqI`/`foldReqF`/`foldReqB`,
   `Ready.alg`, `boundedAlgs`, `seed`, `mu`, `zero`, `singleHead`, `singleton`, and the
   `readScoped` collapsing theorem (stably across the pushed owner in `pendingPositive`).
4. **Section 4**: Unconditional uniform upper bounds on `pendingPositive`, `compactTree n`,
   `fundamentalTree m`, `Bheight`, and `HasRankRaw Named.bo`, together with the reduction of
   `CONE Up` (`Bheight ≤ O`) to the Buchholz-side lower bound
   `∀ N, ∃ k, psiB (N + 1) 0 (capN (N + 1)) 0 ≤ index (level k)`.
5. **Section 5**: `R1Calculator` `by decide` corroboration for `< ε₀` base values and
   `#print axioms` verification.
-/

namespace LogicUnity.CrossRepo.ConeUniformCollapsingUpper

open Ordinal Order
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy rep)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
  (ΩN baseN capN omegaN_strictMono omegaN_pos omegaN_zero omegaN_one
   omega0_lt_omegaN_succ baseN_lt_omegaN_succ baseN_strictMono baseN_mono
   aleph_succ_isRegular aleph0_lt_aleph_succ lt_omegaN_iff_card_lt
   iSup_lt_omegaN_succ omegaN_succ_add omegaN_succ_pow omegaN_succ_succ
   omegaN_succ_E capN_E baseN_lt_capN capN_one E_isPrincipal_add)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.DotConeCompactRank
open LogicUnity.CrossRepo.DotBuchholzReference (level index level_sup)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Uniform `N`-Cardinal Binary Collapsing Hierarchy (`psiB`) -/

section BinaryCollapse

/-- Hull generated from `Iio b`, a finite list of constants `const`, and a finite list of
binary functions `fs`, closed under `+` and `ω^·`. -/
inductive GenHull2 (const : List O) (fs : List (O → O → O)) (b : O) : O → Prop
  | old {x : O} : x < b → GenHull2 const fs b x
  | c {x : O} : x ∈ const → GenHull2 const fs b x
  | add {x y : O} : GenHull2 const fs b x → GenHull2 const fs b y → GenHull2 const fs b (x + y)
  | exp {x : O} : GenHull2 const fs b x → GenHull2 const fs b (ω ^ x)
  | app2 {f : O → O → O} {x y : O} : f ∈ fs →
      GenHull2 const fs b x → GenHull2 const fs b y → GenHull2 const fs b (f x y)

theorem GenHull2.up {const : List O} {fs : List (O → O → O)} {a b t : O}
    (d : GenHull2 const fs a t) (h : a ≤ b) : GenHull2 const fs b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | c hc => exact .c hc
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | app2 hf _ _ r s => exact .app2 hf r s

theorem GenHull2.mono_fs {const : List O} {fs₁ fs₂ : List (O → O → O)} {b t : O}
    (hfs : ∀ f ∈ fs₁, f ∈ fs₂) (d : GenHull2 const fs₁ b t) : GenHull2 const fs₂ b t := by
  induction d with
  | old l => exact .old l
  | c hc => exact .c hc
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | app2 hf _ _ r s => exact .app2 (hfs _ hf) r s

theorem GenHull2.natCast {const : List O} {fs : List (O → O → O)} {b : O}
    (h0 : (0 : O) ∈ const) : ∀ n : ℕ, GenHull2 const fs b (n : O)
  | 0 => by simpa using GenHull2.c h0
  | n + 1 => by
    rw [Nat.cast_succ]
    refine GenHull2.add (GenHull2.natCast h0 n) ?_
    simpa [opow_zero] using GenHull2.exp (GenHull2.c h0)

theorem GenHull2.mul_nat {const : List O} {fs : List (O → O → O)} {b x : O}
    (h0 : (0 : O) ∈ const) (hx : GenHull2 const fs b x) :
    ∀ n : ℕ, GenHull2 const fs b (x * (n : O))
  | 0 => by simpa using GenHull2.c h0
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact GenHull2.add (GenHull2.mul_nat h0 hx n) hx

theorem GenHull2.finiteSupport_iSup {const : List O} {fs : List (O → O → O)} {f : ℕ → O}
    (m : Monotone f) {t : O} (d : GenHull2 const fs (⨆ n, f n) t) :
    ∃ n, GenHull2 const fs (f n) t := by
  induction d with
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | c hc => exact ⟨0, .c hc⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .add (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .exp hj⟩
  | app2 hf _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .app2 hf (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩

theorem GenHull2.finiteSupport_limit {const : List O} {fs : List (O → O → O)} {b t : O}
    (hb : E b) (d : GenHull2 const fs b t) :
    ∃ m < b, GenHull2 const fs m t := by
  have hbpos : (0 : O) < b := ep hb
  induction d with
  | old l =>
    have h1 : (1 : O) < b := by
      rw [← hb, ← opow_zero (ω : O)]
      exact (isNormal_opow one_lt_omega0).strictMono hbpos
    exact ⟨_ + 1, E_isPrincipal_add hb l h1, .old (lt_add_one _)⟩
  | c hc => exact ⟨0, hbpos, .c hc⟩
  | add _ _ r s =>
    obtain ⟨m₁, hm₁, h₁⟩ := r; obtain ⟨m₂, hm₂, h₂⟩ := s
    exact ⟨max m₁ m₂, max_lt hm₁ hm₂, .add (h₁.up (le_max_left ..)) (h₂.up (le_max_right ..))⟩
  | exp _ r => obtain ⟨m, hm, h⟩ := r; exact ⟨m, hm, .exp h⟩
  | app2 hf _ _ r s =>
    obtain ⟨m₁, hm₁, h₁⟩ := r; obtain ⟨m₂, hm₂, h₂⟩ := s
    exact ⟨max m₁ m₂, max_lt hm₁ hm₂, .app2 hf (h₁.up (le_max_left ..)) (h₂.up (le_max_right ..))⟩

private def listUnionImg2 (fs : List (O → O → O)) (s : Set O) : Set O :=
  match fs with
  | [] => ∅
  | f :: rest => Set.image2 f s s ∪ listUnionImg2 rest s

private theorem mem_listUnionImg2 {fs : List (O → O → O)} {s : Set O} {f : O → O → O} {x y : O}
    (hf : f ∈ fs) (hx : x ∈ s) (hy : y ∈ s) : f x y ∈ listUnionImg2 fs s := by
  induction fs with
  | nil => simp at hf
  | cons g rest ih =>
    rcases List.mem_cons.mp hf with rfl | hrest
    · exact Or.inl ⟨x, hx, y, hy, rfl⟩
    · exact Or.inr (ih hrest)

private theorem card_listUnionImg2_lt {k : ℕ} (fs : List (O → O → O)) {s : Set O}
    (hs : #s < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))) :
    #(listUnionImg2 fs s) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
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
    change #((Set.image2 g s s ∪ listUnionImg2 rest s : Set Ordinal.{0})) < A
    apply (Cardinal.mk_union_le (Set.image2 g s s) (listUnionImg2 rest s)).trans_lt
    have h1 : #(Set.image2 g s s) < A :=
      (Cardinal.mk_image2_le (f := g)).trans_lt (Cardinal.mul_lt_of_lt hinf hs hs)
    exact Cardinal.add_lt_of_lt hinf h1 ih

private theorem card_listMem_lt {k : ℕ} (const : List O) :
    #({x : O | x ∈ const} : Set O) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
  let A : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0}))
  have ha0 : (ℵ₀ : Cardinal.{1}) < A := by
    have h1 : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < A :=
      Cardinal.lift_lt.mpr (aleph0_lt_aleph_succ k)
    simpa using h1
  have hfin : ({x : O | x ∈ const} : Set O).Finite := const.finite_toSet
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr hfin).trans ha0

private theorem card_genHull2_lt (k : ℕ) (const : List O) (fs : List (O → O → O))
    {b : O} (hb : b < ΩN (k + 1)) :
    #{t : O // GenHull2 const fs b t} < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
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
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ listUnionImg2 fs s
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
      have h3 : #(listUnionImg2 fs (f n)) < A := card_listUnionImg2_lt fs ih
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h3
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h2
      apply (Cardinal.mk_union_le _ _).trans_lt
      exact Cardinal.add_lt_of_lt hinf ih h1
  have hsub : {t : O | GenHull2 const fs b t} ⊆ ⋃ n, f n := by
    intro z hz; apply Set.mem_iUnion.mpr
    change GenHull2 const fs b z at hz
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
    | app2 hf _ _ r s =>
      obtain ⟨j, hj⟩ := r; obtain ⟨m, hm'⟩ := s
      refine ⟨max j m + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inr (mem_listUnionImg2 hf (hm (le_max_left j m) hj) (hm (le_max_right j m) hm'))
  have hsub' : {t : O | GenHull2 const fs b t} ⊆ ⋃ n : ULift.{1} ℕ, f n.down := by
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

/-- Generic reflection predicate for `GenHull2 const fs`. -/
def GenReflect2 (const : List O) (fs : List (O → O → O)) (b t : O) : Prop :=
  E b ∧ ∀ u < t, GenHull2 const fs b u → ∀ x < b, ∃ c, x < c ∧ ∃ _ : c < b, GenReflect2 const fs c u
termination_by b

theorem GenReflect2.e {const : List O} {fs : List (O → O → O)} {b t : O}
    (r : GenReflect2 const fs b t) : E b := by
  rw [GenReflect2] at r; exact r.1

theorem GenReflect2.down {const : List O} {fs : List (O → O → O)} {b t u : O}
    (r : GenReflect2 const fs b t) (h : u ≤ t) : GenReflect2 const fs b u := by
  rw [GenReflect2] at r ⊢; exact ⟨r.1, fun _ k => r.2 _ (k.trans_le h)⟩

theorem GenReflect2.sub {const : List O} {fs : List (O → O → O)} {b t u x : O}
    (r : GenReflect2 const fs b t) (h : u < t) (c : GenHull2 const fs b u) (l : x < b) :
    ∃ c', x < c' ∧ c' < b ∧ GenReflect2 const fs c' u := by
  rw [GenReflect2] at r; obtain ⟨c', m, n, g⟩ := r.2 u h c x l; exact ⟨c', m, n, g⟩

theorem GenReflect2.sub_with_hull {const : List O} {fs : List (O → O → O)} {b t u x : O}
    (r : GenReflect2 const fs b t) (h : u < t) (hu : GenHull2 const fs b u) (l : x < b) :
    ∃ c', x < c' ∧ c' < b ∧ GenReflect2 const fs c' u ∧ GenHull2 const fs c' u := by
  obtain ⟨m, hmb, hm⟩ := hu.finiteSupport_limit r.e
  obtain ⟨c', hc'1, hc'2, hrc'⟩ := r.sub h hu (max_lt l hmb)
  exact ⟨c', (le_max_left x m).trans_lt hc'1, hc'2, hrc',
    hm.up ((le_max_right x m).trans_lt hc'1).le⟩

private theorem genExistsCap2 (k : ℕ) (const : List O) (fs : List (O → O → O))
    (t x : O) (l : x < ΩN (k + 1)) :
    ∃ b, x < b ∧ b < ΩN (k + 1) ∧ GenReflect2 const fs b t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio (ΩN (k + 1))) :
        ∃ z : Set.Iio (ΩN (k + 1)), y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, GenHull2 const fs y.val u → ∃ c, y.val < c ∧ c < z.val ∧ GenReflect2 const fs c u := by
      let s : Set O := {u : O | GenHull2 const fs y.val u ∧ u < t}
      have hs : #s < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) :=
        (Cardinal.mk_le_mk_of_subset (show s ⊆ {u : O | GenHull2 const fs y.val u} from fun _ d => d.1)).trans_lt
          (card_genHull2_lt k const fs y.2)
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
    rw [GenReflect2]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := GenHull2.finiteSupport_iSup m.monotone c
    obtain ⟨i, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j i
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

/-- Generic binary collapsing function for `GenReflect2 const fs`. -/
noncomputable def genPsi2 (const : List O) (fs : List (O → O → O)) (t x : O) : O :=
  sInf {b | x < b ∧ GenReflect2 const fs b t}

theorem genPsi2_spec (k : ℕ) (const : List O) (fs : List (O → O → O)) (t : O) {x : O}
    (l : x < ΩN (k + 1)) :
    x < genPsi2 const fs t x ∧ genPsi2 const fs t x < ΩN (k + 1) ∧
    GenReflect2 const fs (genPsi2 const fs t x) t := by
  obtain ⟨b, h, hlt, r⟩ := genExistsCap2 k const fs t x l
  have m : b ∈ {b | x < b ∧ GenReflect2 const fs b t} := ⟨h, r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1, (csInf_le (OrderBot.bddBelow _) m).trans_lt hlt, d.2⟩

theorem genPsi2_le {const : List O} {fs : List (O → O → O)} {t x b : O}
    (h : x < b) (r : GenReflect2 const fs b t) : genPsi2 const fs t x ≤ b :=
  csInf_le (OrderBot.bddBelow _) ⟨h, r⟩

/-- Constant list `[baseN 0, baseN 1, ..., baseN N]` for the `N`-cardinal binary system. -/
noncomputable def constB (N : ℕ) : List O :=
  List.ofFn (fun i : Fin (N + 1) => baseN i.val)

theorem baseN_mem_constB {N k : ℕ} (hk : k ≤ N) : baseN k ∈ constB N := by
  unfold constB
  rw [List.mem_ofFn]
  exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

theorem zero_mem_constB (N : ℕ) : (0 : O) ∈ constB N :=
  baseN_mem_constB (Nat.zero_le N)

/-- Downward stack of higher binary collapsing operators for an `N`-cardinal system. -/
noncomputable def psiStackB (N : ℕ) : ℕ → List (O → O → O)
  | 0 => []
  | d + 1 =>
    (fun γ x => genPsi2 (constB N) (psiStackB N d) γ (max (baseN (N - 1 - d)) x)) ::
      psiStackB N d

/-- Higher binary collapsing operators available at level `k` in the `N`-cardinal system. -/
noncomputable def fsB (N k : ℕ) : List (O → O → O) := psiStackB N (N - 1 - k)

/-- Binary level-`k` collapsing function `psiB N k γ x` (`k < N`), collapsing into
`(max (baseN k) x, ΩN (k + 1))`. -/
noncomputable def psiB (N k : ℕ) (γ x : O) : O :=
  genPsi2 (constB N) (fsB N k) γ (max (baseN k) x)

theorem psiStackB_subset {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ∀ {f : O → O → O}, f ∈ psiStackB N d₁ → f ∈ psiStackB N d₂ := by
  induction h with
  | refl => exact fun hf => hf
  | step _ ih => exact fun hf => List.mem_cons_of_mem _ (ih hf)

theorem fsB_subset {N k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ∀ {f : O → O → O}, f ∈ fsB N k₂ → f ∈ fsB N k₁ :=
  psiStackB_subset (Nat.sub_le_sub_left h (N - 1))

theorem psiB_mem_fsB {N k j : ℕ} (hkj : k < j) (hjN : j < N) :
    psiB N j ∈ fsB N k := by
  have hd : N - 1 - j + 1 ≤ N - 1 - k := by omega
  apply psiStackB_subset hd
  have heq : N - 1 - (N - 1 - j) = j := by omega
  show psiB N j ∈ psiStackB N (N - 1 - j + 1)
  unfold psiStackB
  rw [List.mem_cons]
  left
  funext γ x
  unfold psiB fsB
  rw [heq]

theorem psiB_spec {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    max (baseN k) x < psiB N k γ x ∧
    psiB N k γ x < ΩN (k + 1) ∧
    GenReflect2 (constB N) (fsB N k) (psiB N k γ x) γ :=
  genPsi2_spec k (constB N) (fsB N k) γ (max_lt (baseN_lt_omegaN_succ k) hx)

theorem baseN_lt_psiB {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    baseN k < psiB N k γ x :=
  (le_max_left ..).trans_lt (psiB_spec γ hx).1

theorem lt_psiB {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    x < psiB N k γ x :=
  (le_max_right ..).trans_lt (psiB_spec γ hx).1

theorem psiB_lt_omegaN {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    psiB N k γ x < ΩN (k + 1) :=
  (psiB_spec γ hx).2.1

theorem psiB_reflect {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    GenReflect2 (constB N) (fsB N k) (psiB N k γ x) γ :=
  (psiB_spec γ hx).2.2

theorem psiB_E {N k : ℕ} (γ : O) {x : O} (hx : x < ΩN (k + 1)) :
    E (psiB N k γ x) :=
  (psiB_reflect γ hx).e

theorem psiB_le {N k : ℕ} {γ x b : O}
    (hb : baseN k < b) (hx : x < b) (hr : GenReflect2 (constB N) (fsB N k) b γ) :
    psiB N k γ x ≤ b :=
  genPsi2_le (max_lt hb hx) hr

/-- Level-`k` hull below `b` inside the `N`-cardinal binary collapsing system. -/
def HullN (N k : ℕ) (b : O) : Set O := {u : O | GenHull2 (constB N) (fsB N k) b u}

/-- Parameter-free core hull at level `k` (`b = 0`). -/
def CoreHull (N k : ℕ) : Set O := HullN N k 0

theorem coreHull_subset_hullN (N k : ℕ) (b : O) : CoreHull N k ⊆ HullN N k b :=
  fun _ hu => hu.up zero_le

theorem hullN_mono_fs {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (b : O) :
    HullN N k₂ b ⊆ HullN N k₁ b :=
  fun _ hu => hu.mono_fs (fun _ hf => fsB_subset hk hf)

theorem psiB_lt_of_hull {N k : ℕ} {u t x : O}
    (hut : u < t) (hx : x < ΩN (k + 1))
    (hu : u ∈ HullN N k (psiB N k t x)) :
    psiB N k u x < psiB N k t x := by
  have hs := psiB_spec (N := N) t hx
  obtain ⟨c, hxc, hcb, hrc⟩ := hs.2.2.sub hut hu hs.1
  exact (genPsi2_le hxc hrc).trans_lt hcb

theorem psiB_lt_of_reflect {N k : ℕ} {u t x b : O}
    (hut : u < t) (hb : baseN k < b) (hx : x < b)
    (hr : GenReflect2 (constB N) (fsB N k) b t)
    (hu : u ∈ HullN N k b) :
    psiB N k u x < b := by
  obtain ⟨c, hxc, hcb, hrc⟩ := hr.sub hut hu (max_lt hb hx)
  exact (genPsi2_le hxc hrc).trans_lt hcb

theorem psiB_mono_left {N k : ℕ} {t₁ t₂ x : O} (ht : t₁ ≤ t₂) (hx : x < ΩN (k + 1)) :
    psiB N k t₁ x ≤ psiB N k t₂ x := by
  have hs := psiB_spec (N := N) t₂ hx
  exact genPsi2_le hs.1 (hs.2.2.down ht)

end BinaryCollapse

/-! ### Section 2: Scope-Indexed `InTree` Bounds, `weaken`, and `ReadyOk` -/

section TreeBounds

theorem sig_len (r : ℕ) : (sig r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sig, extend, ih]

theorem sig_get : ∀ (r : ℕ) (j : Fin (sig r).length), (sig r).get j = Tree (sig j.val)
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    by_cases h : j.val < (sig r).length
    · have hj : j = oldSlot ⟨j.val, h⟩ := Fin.ext rfl
      rw [hj]
      change (extend (sig r)).get (oldSlot ⟨j.val, h⟩) = _
      rw [oldSlot_get]
      exact sig_get r ⟨j.val, h⟩
    · have hj : j = newSlot (sig r) := eq_newSlot_of_not_old j h
      rw [hj]
      change (extend (sig r)).get (newSlot (sig r)) = Tree (sig (newSlot (sig r)).val)
      rw [newSlot_get]
      have hlen : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      rw [hlen]

/-- Intersection of all level-`m` hulls below `M m` for `m < r`. -/
def HullBelow (N r : ℕ) (M : ℕ → O) : Set O :=
  {u : O | ∀ m < r, GenHull2 (constB N) (fsB N m) (M m) u}

theorem hullBelow_mono {N r : ℕ} {M₁ M₂ : ℕ → O} (hM : ∀ m < r, M₁ m ≤ M₂ m) :
    HullBelow N r M₁ ⊆ HullBelow N r M₂ :=
  fun _ hu m hm => (hu m hm).up (hM m hm)

theorem hullBelow_antitone {N r₁ r₂ : ℕ} {M : ℕ → O} (hr : r₁ ≤ r₂) :
    HullBelow N r₂ M ⊆ HullBelow N r₁ M :=
  fun _ hu m hm => hu m (hm.trans_le hr)

theorem hullBelow_zero (N : ℕ) (M : ℕ → O) (u : O) : u ∈ HullBelow N 0 M :=
  fun _ hm => False.elim (Nat.not_lt_zero _ hm)

theorem hullBelow_baseN {N r k : ℕ} (hk : k ≤ N) (M : ℕ → O) :
    baseN k ∈ HullBelow N r M :=
  fun _ _ => GenHull2.c (baseN_mem_constB hk)

theorem hullBelow_zero_mem (N r : ℕ) (M : ℕ → O) : (0 : O) ∈ HullBelow N r M :=
  hullBelow_baseN (Nat.zero_le N) M

theorem hullBelow_add {N r : ℕ} {M : ℕ → O} {x y : O}
    (hx : x ∈ HullBelow N r M) (hy : y ∈ HullBelow N r M) :
    x + y ∈ HullBelow N r M :=
  fun m hm => GenHull2.add (hx m hm) (hy m hm)

theorem hullBelow_exp {N r : ℕ} {M : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r M) :
    ω ^ x ∈ HullBelow N r M :=
  fun m hm => GenHull2.exp (hx m hm)

theorem hullBelow_one (N r : ℕ) (M : ℕ → O) : (1 : O) ∈ HullBelow N r M := by
  simpa [opow_zero] using hullBelow_exp (hullBelow_zero_mem N r M)

theorem hullBelow_natCast (N r : ℕ) (M : ℕ → O) (n : ℕ) : (n : O) ∈ HullBelow N r M :=
  fun _ _ => GenHull2.natCast (zero_mem_constB N) n

theorem hullBelow_mul_nat {N r : ℕ} {M : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r M) (n : ℕ) : x * (n : O) ∈ HullBelow N r M :=
  fun m hm => GenHull2.mul_nat (zero_mem_constB N) (hx m hm) n

theorem hullBelow_psiB {N r k : ℕ} {M : ℕ → O} {γ x : O}
    (hrk : r ≤ k) (hkN : k < N)
    (hγ : γ ∈ HullBelow N r M) (hx : x ∈ HullBelow N r M) :
    psiB N k γ x ∈ HullBelow N r M :=
  fun m hm => GenHull2.app2 (psiB_mem_fsB (hm.trans_le hrk) hkN) (hγ m hm) (hx m hm)

theorem hullBelow_succ_of_lt {N r : ℕ} {M : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r M) (hlt : x < M r) :
    x ∈ HullBelow N (r + 1) M := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
  · exact hx m hlt'
  · exact GenHull2.old hlt

/-- Admissibility of a floor sequence `M : ℕ → O` up to level `r`. -/
def ValidM (N r : ℕ) (M : ℕ → O) : Prop :=
  ∀ k < r, baseN k < M k ∧ M k < ΩN (k + 1) ∧ M k ∈ HullBelow N k M

theorem validM_mono_r {N r₁ r₂ : ℕ} {M : ℕ → O} (hr : r₁ ≤ r₂) (hM : ValidM N r₂ M) :
    ValidM N r₁ M :=
  fun k hk => hM k (hk.trans_le hr)

theorem hullBelow_congr {N r : ℕ} {M₁ M₂ : ℕ → O} (hM : ∀ m < r, M₁ m = M₂ m) :
    HullBelow N r M₁ = HullBelow N r M₂ := by
  ext u
  constructor
  · intro hu m hm; rw [← hM m hm]; exact hu m hm
  · intro hu m hm; rw [hM m hm]; exact hu m hm

theorem validM_update_top {N r : ℕ} {M : ℕ → O} {c : O}
    (hM : ValidM N r M) (hc1 : baseN r < c) (hc2 : c < ΩN (r + 1))
    (hcH : c ∈ HullBelow N r M) :
    ValidM N (r + 1) (Function.update M r c) := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · have hne : k ≠ r := Nat.ne_of_lt hlt
    rw [Function.update_of_ne hne]
    have hcongr : HullBelow N k (Function.update M r c) = HullBelow N k M :=
      hullBelow_congr fun m hm => Function.update_of_ne (Nat.ne_of_lt (hm.trans hlt)) c M
    rw [hcongr]
    exact hM k hlt
  · rw [Function.update_self]
    have hcongr : HullBelow N k (Function.update M k c) = HullBelow N k M :=
      hullBelow_congr fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) c M
    rw [hcongr]
    exact ⟨hc1, hc2, hcH⟩

/-- Structural step for `InTree` at a fixed scope depth `r`. -/
def InTreeAux (N r : ℕ)
    (sub : ∀ j < r, (ℕ → O) → O → Tree (sig j) → Prop)
    (M : ℕ → O) (a : O) : Tree (sig r) → Prop
  | .z => True
  | .s t => ∃ b ∈ HullBelow N r M, b < a ∧ InTreeAux N r sub M b t
  | .lim f => ∀ n, InTreeAux N r sub M a (f n)
  | .ask j f =>
      ∀ (M' : ℕ → O), (∀ m < r, M m ≤ M' m) → ValidM N r M' →
        ∀ (x : Tree (sig j.val)),
          (∃ b < M' j.val, b < ΩN (j.val + 1) ∧
            sub j.val (Nat.lt_of_lt_of_eq j.isLt (sig_len r)) M' b x) →
          InTreeAux N r sub M' a (f (cast (sig_get r j).symm x))

/-- Scope-indexed ordinal bound on `Tree (sig r)` with Kripke-monotone floor `M : ℕ → O`. -/
def InTree (N : ℕ) (r : ℕ) : (ℕ → O) → O → Tree (sig r) → Prop :=
  InTreeAux N r (fun j _ => InTree N j)
termination_by r

theorem inTree_z (N r : ℕ) (M : ℕ → O) (a : O) : InTree N r M a .z := by
  rw [InTree]; trivial

theorem inTree_s_iff {N r : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig r)} :
    InTree N r M a (.s t) ↔ ∃ b ∈ HullBelow N r M, b < a ∧ InTree N r M b t := by
  rw [InTree]; rfl

theorem inTree_lim_iff {N r : ℕ} {M : ℕ → O} {a : O} {f : ℕ → Tree (sig r)} :
    InTree N r M a (.lim f) ↔ ∀ n, InTree N r M a (f n) := by
  rw [InTree]; rfl

theorem inTree_ask_iff {N r : ℕ} {M : ℕ → O} {a : O}
    {j : Fin (sig r).length} {f : (sig r).get j → Tree (sig r)} :
    InTree N r M a (.ask j f) ↔
      ∀ (M' : ℕ → O), (∀ m < r, M m ≤ M' m) → ValidM N r M' →
        ∀ (x : Tree (sig j.val)),
          (∃ b < M' j.val, b < ΩN (j.val + 1) ∧ InTree N j.val M' b x) →
          InTree N r M' a (f (cast (sig_get r j).symm x)) := by
  rw [InTree]; rfl

theorem InTree.mono_ord {N r : ℕ} {M : ℕ → O} {a₁ a₂ : O} {t : Tree (sig r)}
    (ha : a₁ ≤ a₂) (ht : InTree N r M a₁ t) : InTree N r M a₂ t := by
  induction t generalizing a₁ a₂ M with
  | z => exact inTree_z N r M a₂
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hbH, hba.trans_le ha, hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro M' hM' hV x hx
    exact ih _ ha (ht M' hM' hV x hx)

theorem InTree.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hM : ∀ m < r, M₁ m ≤ M₂ m) (ht : InTree N r M₁ a t) : InTree N r M₂ a t := by
  induction t generalizing M₁ M₂ a with
  | z => exact inTree_z N r M₂ a
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_mono hM hbH, hba, ih hM hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n hM (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro M' hM' hV x hx
    exact ht M' (fun m hm => (hM m hm).trans (hM' m hm)) hV x hx

theorem InTree.congr_M {N r : ℕ} {M₁ M₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hM : ∀ m < r, M₁ m = M₂ m) : InTree N r M₁ a t ↔ InTree N r M₂ a t :=
  ⟨InTree.mono_M fun m hm => (hM m hm).le, InTree.mono_M fun m hm => (hM m hm).ge⟩

theorem height_le_of_inTree {N : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig 0)}
    (ht : InTree N 0 M a t) : DotConeCompactRank.height t ≤ a := by
  induction t generalizing a with
  | z => simp [DotConeCompactRank.height]
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b, _, hba, hbt⟩ := ht
    change DotConeCompactRank.height t + 1 ≤ a
    exact Order.succ_le_of_lt ((ih hbt).trans_lt hba)
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change (⨆ n, DotConeCompactRank.height (f (n + 1))) ≤ a
    exact Ordinal.iSup_le fun n => ih (n + 1) (ht (n + 1))
  | ask j _ => exact Fin.elim0 j

theorem InTree.cast_r {N r₁ r₂ : ℕ} {M : ℕ → O} {b : O} (h : r₁ = r₂)
    {x : Tree (sig r₁)} (hx : InTree N r₁ M b x) :
    InTree N r₂ M b (cast (by rw [h]) x) := by
  subst h; exact hx

theorem InTree.weaken {N r : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig r)}
    (ha : a ≤ M r) (ht : InTree N r M a t) : InTree N (r + 1) M a (DotConeOwnerComposition.weaken t) := by
  induction t generalizing M a with
  | z => exact inTree_z N (r + 1) M a
  | s t ih =>
    rw [inTree_s_iff] at ht
    change InTree N (r + 1) M a (.s (DotConeOwnerComposition.weaken t))
    rw [inTree_s_iff]
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_succ_of_lt hbH (hba.trans_le ha), hba, ih (hba.le.trans ha) hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N (r + 1) M a (.lim fun n => DotConeOwnerComposition.weaken (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N (r + 1) M a (.ask (oldSlot j) fun y =>
      DotConeOwnerComposition.weaken (f (cast (oldSlot_get j) y)))
    rw [inTree_ask_iff]
    intro M' hM' hV x hx
    have hM'r : ∀ m < r, M m ≤ M' m := fun m hm => hM' m (Nat.lt_succ_of_lt hm)
    have ha' : a ≤ M' r := ha.trans (hM' r (Nat.lt_succ_self r))
    have hfx : InTree N r M' a (f (cast (sig_get r j).symm x)) :=
      ht M' hM'r (validM_mono_r (Nat.le_succ r) hV) x hx
    have hres := ih _ ha' hfx
    have hcast :
        cast (oldSlot_get j) (cast (sig_get (r + 1) (oldSlot j)).symm x) =
        cast (sig_get r j).symm x := by
      exact cast_cast _ _ x
    exact hcast.symm ▸ hres

/-- Reply-lifting invariant for `Ready G` over `sig r`. -/
def ReadyOk (N r : ℕ) {G : Config (sig r)} (R : Ready G) : Prop :=
  ∀ (M : ℕ → O) (j : Fin (sig r).length) (x : Tree (sig j.val)) (b : O),
    (∀ k < r, baseN k < M k) → b < M j.val → b < ΩN (j.val + 1) →
    InTree N j.val M b x →
    InTree N r M b (R.liftReply j (cast (sig_get r j).symm x))

theorem readyOk_R0 (N : ℕ) : ReadyOk N 0 R0 :=
  fun _ j => Fin.elim0 j

theorem ReadyOk.push {N r : ℕ} {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    ReadyOk N (r + 1) (R.push o ho) := by
  intro M i x b hM hbM hbΩ hx
  by_cases hi : i.val < (sig r).length
  · have hir : i.val < r := Nat.lt_of_lt_of_eq hi (sig_len r)
    have hbMr : b ≤ M r := by
      have h1 : ΩN (i.val + 1) ≤ baseN r := by
        cases r with
        | zero => omega
        | succ r' =>
          change ΩN (i.val + 1) ≤ ΩN (r' + 1)
          exact omegaN_strictMono.monotone (by omega)
      exact (hbΩ.trans_le h1).trans (hM r (Nat.lt_succ_self r)) |>.le
    have hsub := hR M ⟨i.val, hi⟩ x b (fun k hk => hM k (Nat.lt_succ_of_lt hk)) hbM hbΩ hx
    have hweak := hsub.weaken hbMr
    have hcast :
        cast (castSlotOld i hi) (cast (sig_get (r + 1) i).symm x) =
        cast (sig_get r ⟨i.val, hi⟩).symm x := by
      rw [cast_cast]
    change InTree N (r + 1) M b
      (if h : i.val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨i.val, h⟩ (cast (castSlotOld i h) (cast (sig_get (r + 1) i).symm x)))
      else
        DotConeOwnerComposition.weaken (cast (castSlotNew i h) (cast (sig_get (r + 1) i).symm x)))
    rw [dif_pos hi, hcast]
    exact hweak
  · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
    subst heq
    have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
    have hbMr : b ≤ M r := by rw [← hval]; exact hbM.le
    change InTree N (r + 1) M b
      (if h : (newSlot (sig r)).val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨(newSlot (sig r)).val, h⟩ (cast (castSlotOld (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
      else
        DotConeOwnerComposition.weaken (cast (castSlotNew (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
    rw [dif_neg hi]
    have hcast :
        cast (castSlotNew (newSlot (sig r)) hi) (cast (sig_get (r + 1) (newSlot (sig r))).symm x) =
        cast (by rw [hval]) x := by
      rw [cast_cast]
    rw [hcast]
    exact (hx.cast_r hval).weaken hbMr

end TreeBounds

/-! ### Section 3: Uniform Reflection Closure of `Algs`, `seed`, `mu`, `zero`, `readScoped`, and `singleton` -/

section OperatorBounds

private theorem add_le_add_l (c : O) {a b : O} (h : a ≤ b) : c + a ≤ c + b :=
  (Ordinal.isNormal_add_right c).monotone h

private theorem add_lt_add_l (c : O) {a b : O} (h : a < b) : c + a < c + b :=
  (Ordinal.isNormal_add_right c).strictMono h

private theorem mul_lt_mul_l {c a b : O} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  (Ordinal.isNormal_mul_right hc).strictMono h

private theorem opow_add_one (a b : O) : a ^ (b + 1) = a ^ b * a := by
  rw [opow_add, opow_one]

private theorem add_mul_nat_lt_opow (a α b' b : O) (n : ℕ) (hb : b' < b) :
    a + ω ^ (α + b') * (n : O) < a + ω ^ (α + b) := by
  have h1 : ω ^ (α + b') * (n : O) < ω ^ (α + b') * ω :=
    mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 n)
  have h2 : ω ^ (α + b') * ω = ω ^ (α + b' + 1) := (opow_add_one ω (α + b')).symm
  have h3 : α + b' + 1 ≤ α + b := by
    rw [add_assoc]
    exact add_le_add_l α (Order.succ_le_of_lt hb)
  have h4 : ω ^ (α + b' + 1) ≤ ω ^ (α + b) :=
    (isNormal_opow one_lt_omega0).monotone h3
  exact add_lt_add_l a (h1.trans_le (h2.le.trans h4))

private theorem one_lt_of_E {b : O} (hb : E b) : (1 : O) < b := by
  rw [← hb, ← opow_zero (ω : O)]
  exact (isNormal_opow one_lt_omega0).strictMono (ep hb)

private theorem add_one_lt_of_E {a b : O} (hb : E b) (hab : a < b) : a + 1 < b :=
  E_isPrincipal_add hb hab (one_lt_of_E hb)

private theorem opow_lt_of_E {a b : O} (hb : E b) (hab : a < b) : ω ^ a < b := by
  rw [← hb]
  exact (isNormal_opow one_lt_omega0).strictMono hab

private theorem omegaN_succ_le_baseN {r j : ℕ} (hj : j < r) : ΩN (j + 1) ≤ baseN r := by
  cases r with
  | zero => omega
  | succ r' =>
    change ΩN (j + 1) ≤ ΩN (r' + 1)
    exact omegaN_strictMono.monotone (by omega)

/-- `u : U (sig r)` is bounded by `γ`-reflection at level `r < N`, Kripke-monotone in `M`. -/
def ReflectU (N r : ℕ) (M : ℕ → O) (γ : O) (u : U (sig r)) : Prop :=
  ∀ (M' : ℕ → O) (B : O),
    (∀ m < r + 1, M m ≤ M' m) →
    ValidM N (r + 1) M' →
    M' r < B → B < ΩN (r + 1) →
    GenReflect2 (constB N) (fsB N r) B γ →
    ∀ (a : O) (v : Tree (sig r)),
      a < B → a ∈ HullBelow N r M' → InTree N r M' a v →
      InTree N r M' B (u v)

theorem ReflectU.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {γ : O} {u : U (sig r)}
    (hM : ∀ m < r + 1, M₁ m ≤ M₂ m) (hu : ReflectU N r M₁ γ u) :
    ReflectU N r M₂ γ u :=
  fun M' B hM' => hu M' B (fun m hm => (hM m hm).trans (hM' m hm))

theorem ReflectU.mono_γ {N r : ℕ} {M : ℕ → O} {γ₁ γ₂ : O} {u : U (sig r)}
    (hγ : γ₁ ≤ γ₂) (hu : ReflectU N r M γ₁ u) :
    ReflectU N r M γ₂ u :=
  fun M' B hM' hV hMB hBΩ hR => hu M' B hM' hV hMB hBΩ (hR.down hγ)

/-- `c : C (sig r)` shifts reflection strength by `ω ^ δ`, Kripke-monotone in `M`. -/
def ReflectC (N r : ℕ) (M : ℕ → O) (δ : O) (c : C (sig r)) : Prop :=
  ∀ (M' : ℕ → O) (γ : O) (u : U (sig r)),
    (∀ m < r + 1, M m ≤ M' m) →
    γ ∈ HullBelow N (r + 1) M' →
    ReflectU N r M' γ u →
    ReflectU N r M' (γ + ω ^ δ) (c u)

theorem ReflectC.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {δ : O} {c : C (sig r)}
    (hM : ∀ m < r + 1, M₁ m ≤ M₂ m) (hc : ReflectC N r M₁ δ c) :
    ReflectC N r M₂ δ c :=
  fun M' γ u hM' => hc M' γ u (fun m hm => (hM m hm).trans (hM' m hm))

theorem ReflectC.mono_δ {N r : ℕ} {M : ℕ → O} {δ₁ δ₂ : O} {c : C (sig r)}
    (hδ : δ₁ ≤ δ₂) (hc : ReflectC N r M δ₁ c) :
    ReflectC N r M δ₂ c :=
  fun M' γ u hM' hγ hu =>
    (hc M' γ u hM' hγ hu).mono_γ (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hδ))

/-- Bump `M` at index `r` to `max (M r) (a + 1)` below an epsilon ordinal `B`. -/
private theorem validM_bump {N r : ℕ} {M : ℕ → O} {B a : O}
    (hV : ValidM N (r + 1) M) (hMB : M r < B) (hBΩ : B < ΩN (r + 1)) (hEB : E B)
    (haB : a < B) (haH : a ∈ HullBelow N r M) :
    let M2 := Function.update M r (max (M r) (a + 1))
    (∀ m < r + 1, M m ≤ M2 m) ∧
    ValidM N (r + 1) M2 ∧
    M2 r < B ∧
    a < M2 r := by
  have hVr := hV r (Nat.lt_succ_self r)
  have hc1 : baseN r < max (M r) (a + 1) := hVr.1.trans_le (le_max_left ..)
  have hcB : max (M r) (a + 1) < B := max_lt hMB (add_one_lt_of_E hEB haB)
  have hc2 : max (M r) (a + 1) < ΩN (r + 1) := hcB.trans hBΩ
  have hcH : max (M r) (a + 1) ∈ HullBelow N r M := by
    rcases le_total (M r) (a + 1) with hle | hle
    · rw [max_eq_right hle]; exact hullBelow_add haH (hullBelow_one N r M)
    · rw [max_eq_left hle]; exact hVr.2.2
  refine ⟨?_, validM_update_top (validM_mono_r (Nat.le_succ r) hV) hc1 hc2 hcH, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
    · rw [Function.update_self]; exact le_max_left ..
  · rw [Function.update_self]; exact hcB
  · rw [Function.update_self]; exact (lt_add_one a).trans_le (le_max_right ..)

/-- Lift an updated lower floor `M''` (agreeing with `ValidM N r`) by preserving `M' r` at index `r`. -/
private theorem validM_keep_top {N r : ℕ} {M' M'' : ℕ → O}
    (hM' : ∀ m < r, M' m ≤ M'' m)
    (hV' : ValidM N (r + 1) M')
    (hV'' : ValidM N r M'') :
    let M2 := Function.update M'' r (M' r)
    (∀ m < r, M2 m = M'' m) ∧
    (∀ m < r + 1, M' m ≤ M2 m) ∧
    ValidM N (r + 1) M2 ∧
    M2 r = M' r := by
  have hVr := hV' r (Nat.lt_succ_self r)
  have hcH : M' r ∈ HullBelow N r M'' := hullBelow_mono hM' hVr.2.2
  refine ⟨?_, ?_, validM_update_top hV'' hVr.1 hVr.2.1 hcH, Function.update_self r (M' r) M''⟩
  · intro m hm; exact Function.update_of_ne (Nat.ne_of_lt hm) (M' r) M''
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact hM' m hlt
    · rw [Function.update_self]

/-- Iterating a `γ`-reflecting operator `u` `k` times stays below any `(γ + 1)`-reflecting `B`. -/
private theorem reflectU_iter {N r : ℕ} (hrN : r < N) {M : ℕ → O} {γ : O} {u : U (sig r)}
    (hγH : γ ∈ HullBelow N (r + 1) M)
    (hu : ReflectU N r M γ u) :
    ReflectU N r M (γ + 1) (fun v => .lim (dy u v)) := by
  intro M' B hM' hV' hMB hBΩ hR a v haB haH hv
  rw [inTree_lim_iff]
  intro n
  have hγM' : γ ∈ HullBelow N (r + 1) M' := hullBelow_mono hM' hγH
  have hγr : γ ∈ HullBelow N r M' := hullBelow_antitone (Nat.le_succ r) hγM'
  have hγHB : γ ∈ HullN N r B := (hγM' r (Nat.lt_succ_self r)).up hMB.le
  have hVr := hV' r (Nat.lt_succ_self r)
  let step : O → O := fun x => psiB N r γ (max x (M' r))
  have hiter : ∀ k : ℕ,
      step^[k] a < B ∧ step^[k] a ∈ HullBelow N r M' ∧ InTree N r M' (step^[k] a) (u^[k] v) := by
    intro k
    induction k with
    | zero => exact ⟨haB, haH, hv⟩
    | succ k ih =>
      obtain ⟨hxB, hxH, hxt⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set c := max (step^[k] a) (M' r)
      have hcB : c < B := max_lt hxB hMB
      have hcΩ : c < ΩN (r + 1) := hcB.trans hBΩ
      have hcH : c ∈ HullBelow N r M' := by
        rcases le_total (step^[k] a) (M' r) with hle | hle
        · rw [show c = M' r from max_eq_right hle]; exact hVr.2.2
        · rw [show c = step^[k] a from max_eq_left hle]; exact hxH
      have hnextB : psiB N r γ c < B :=
        psiB_lt_of_reflect (lt_add_one γ) (hVr.1.trans hMB) hcB hR hγHB
      have hnextH : psiB N r γ c ∈ HullBelow N r M' :=
        hullBelow_psiB (le_refl r) hrN hγr hcH
      have hMnext : M' r < psiB N r γ c := (le_max_right ..).trans_lt (lt_psiB γ hcΩ)
      have hxnext : step^[k] a < psiB N r γ c := (le_max_left ..).trans_lt (lt_psiB γ hcΩ)
      have hnextT : InTree N r M' (psiB N r γ c) (u (u^[k] v)) :=
        hu M' (psiB N r γ c) hM' hV' hMnext (psiB_lt_omegaN γ hcΩ)
          (psiB_reflect γ hcΩ) (step^[k] a) (u^[k] v) hxnext hxH hxt
      exact ⟨hnextB, hnextH, hnextT⟩
  obtain ⟨hB', _, ht'⟩ := hiter (2 ^ n)
  exact ht'.mono_ord hB'.le

/-- Iterating a `ReflectC` operator `c` `k` times shifts reflection by `ω ^ (δ + 1)`. -/
private theorem reflectC_iter {N r : ℕ} {M : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c) :
    ReflectC N r M (δ + 1) (fun u v => .lim fun n => dy c u n v) := by
  intro M' γ u hM' hγH hu
  have hδM' : δ ∈ HullBelow N (r + 1) M' := hullBelow_mono hM' hδH
  have hstep : ∀ k : ℕ, ReflectU N r M' (γ + ω ^ δ * (k : O)) (c^[k] u) := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      have hkH : γ + ω ^ δ * (k : O) ∈ HullBelow N (r + 1) M' :=
        hullBelow_add hγH (hullBelow_mul_nat (hullBelow_exp hδM') k)
      exact hc M' (γ + ω ^ δ * (k : O)) (c^[k] u) hM' hkH ih
  intro M'' B hM'' hV'' hMB hBΩ hR a v haB haH hv
  rw [inTree_lim_iff]
  intro n
  have hlt : γ + ω ^ δ * ((2 ^ n : ℕ) : O) < γ + ω ^ (δ + 1) := by
    have h1 : ω ^ δ * ((2 ^ n : ℕ) : O) < ω ^ δ * ω :=
      mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 (2 ^ n))
    rw [opow_add_one]
    exact add_lt_add_l γ h1
  exact hstep (2 ^ n) M'' B hM'' hV'' hMB hBΩ (hR.down hlt.le) a v haB haH hv

/-- Safety invariant for the items component `A.i` (valid for all `r ≤ N`). -/
def SafeI (N r : ℕ) (α : O) (A : Algs (sig r)) : Prop :=
  ∀ (M : ℕ → O) (a b : O) (d t : Tree (sig r)),
    ValidM N r M → a ∈ HullBelow N r M →
    InTree N r M a d → InTree N r M b t →
    InTree N r M (a + ω ^ (α + b)) (A.i d t)

theorem SafeI.mono_α {N r : ℕ} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeI N r α₁ A) : SafeI N r α₂ A :=
  fun M a b d t hV haH hd ht =>
    (hA M a b d t hV haH hd ht).mono_ord
      (add_le_add_l a ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))

theorem safeI_nodeAlgs (N r : ℕ) : SafeI N r 0 (nodeAlgs (sig r)) := by
  intro M a b d t hV haH hd ht
  induction t generalizing M a b d with
  | z =>
    change InTree N r M (a + ω ^ (0 + b)) (.s d)
    rw [inTree_s_iff]
    refine ⟨a, haH, ?_, hd⟩
    simpa using add_lt_add_l a (opow_pos (0 + b) omega0_pos)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r M (a + ω ^ (0 + b)) (.lim (dy (fun u => nodeI u t) d))
    rw [inTree_lim_iff]
    intro n
    have hiter : ∀ k : ℕ,
        InTree N r M (a + ω ^ (0 + b') * (k : O)) ((fun u => nodeI u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (0 + b') * (k : O) ∈ HullBelow N r M :=
          hullBelow_add haH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hullBelow_zero_mem N r M) hb'H)) k)
        exact ih M (a + ω ^ (0 + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a 0 b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r M (a + ω ^ (0 + b)) (.lim fun n => nodeI d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n M a b d hV haH hd (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r M (a + ω ^ (0 + b)) (.ask j fun x => nodeI d (f x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    exact ih _ M' a b d hV' (hullBelow_mono hM' haH) (hd.mono_M hM') (ht M' hM' hV' x hx)

theorem safeI_reqAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α : O} {A : Algs (sig r)}
    (hα : α < ΩN (j.val + 1)) (hA : SafeI N r α A) :
    SafeI N r (ΩN (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  have hΩH : ∀ (M : ℕ → O), ΩN (j.val + 1) ∈ HullBelow N r M :=
    fun M => hullBelow_baseN hjN M
  intro M a b d t hV haH hd ht
  induction t generalizing M a b d with
  | z =>
    change InTree N r M (a + ω ^ (ΩN (j.val + 1) + b)) (.ask j fun x => A.i d (R.liftReply j x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
    have hlift : InTree N r M' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
      hR M' j x bx (fun k hk => (hV' k hk).1) hbxM hbxΩ hbxT
    have hres := hA M' a bx d _ hV' (hullBelow_mono hM' haH) (hd.mono_M hM') hlift
    have hlt : α + bx < ΩN (j.val + 1) := omegaN_succ_add hα hbxΩ
    have hpow : ω ^ (α + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
      (isNormal_opow one_lt_omega0).monotone (hlt.le.trans le_self_add)
    exact hres.mono_ord (add_le_add_l a hpow)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r M (a + ω ^ (ΩN (j.val + 1) + b))
      (.lim (dy (fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t) d))
    rw [inTree_lim_iff]
    intro n
    have hiter : ∀ k : ℕ,
        InTree N r M (a + ω ^ (ΩN (j.val + 1) + b') * (k : O))
          ((fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N r M :=
          hullBelow_add haH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hΩH M) hb'H)) k)
        exact ih M (a + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a (ΩN (j.val + 1)) b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r M (a + ω ^ (ΩN (j.val + 1) + b))
      (.lim fun n => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n M a b d hV haH hd (ht n)
  | ask j' f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r M (a + ω ^ (ΩN (j.val + 1) + b))
      (.ask j' fun x => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    exact ih _ M' a b d hV' (hullBelow_mono hM' haH) (hd.mono_M hM') (ht M' hM' hV' x hx)

theorem safeI_alg {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeI N r (ΩN (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeI_reqAlgs hrN hR j (omegaN_pos _) (safeI_nodeAlgs N r)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeI_reqAlgs hrN hR j (omegaN_strictMono (Nat.succ_lt_succ hlt)) hsub

theorem safeI_boundedAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeI N r (baseN r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeI_nodeAlgs N r).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeI_alg hrN hR ⟨j, hj⟩).mono_α (omegaN_succ_le_baseN hjr)

/-- Safety invariant for the forest/body components `A.f` and `A.b` (for `r < N`). -/
structure SafeFB (N r : ℕ) (α : O) (A : Algs (sig r)) : Prop where
  f_ok : ∀ (M : ℕ → O) (γ b : O) (u : U (sig r)) (t : Tree (sig r)),
    γ ∈ HullBelow N (r + 1) M → b ≤ M r →
    ReflectU N r M γ u → InTree N r M b t →
    ReflectU N r M (γ + ω ^ (α + b)) (A.f u t)
  b_ok : ∀ (M : ℕ → O) (δ b : O) (c : C (sig r)) (t : Tree (sig r)),
    δ ∈ HullBelow N (r + 1) M → b ≤ M r →
    ReflectC N r M δ c → InTree N r M b t →
    ReflectC N r M (δ + ω ^ (α + b)) (A.b c t)

theorem SafeFB.mono_α {N r : ℕ} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeFB N r α₁ A) : SafeFB N r α₂ A where
  f_ok M γ b u t hγH hbM hu ht :=
    (hA.f_ok M γ b u t hγH hbM hu ht).mono_γ
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))
  b_ok M δ b c t hδH hbM hc ht :=
    (hA.b_ok M δ b c t hδH hbM hc ht).mono_δ
      (add_le_add_l δ ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))

theorem safeFB_nodeAlgs {N r : ℕ} (hrN : r < N) : SafeFB N r 0 (nodeAlgs (sig r)) where
  f_ok := by
    intro M γ b u t hγH hbM hu ht
    induction t generalizing M γ b u with
    | z =>
      have h1 : γ + 1 ≤ γ + ω ^ (0 + b) :=
        add_le_add_l γ (by simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le : (0 : O) ≤ 0 + b))
      exact (reflectU_iter hrN hγH hu).mono_γ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectU N r M (γ + ω ^ (0 + b') * (k : O)) ((fun e => nodeF e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hγH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hullBelow_zero_mem N (r + 1) M) hb'H1)) k)
          exact ih M (γ + ω ^ (0 + b') * (k : O)) b' _ hkH hb'M ihk hbt
      intro M' B hM' hV' hMB hBΩ hR a v haB haH hv
      change InTree N r M' B (.lim fun n => dy (fun e => nodeF e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ 0 b' b (2 ^ n) hb'b
      exact hiter (2 ^ n) M' B hM' hV' hMB hBΩ (hR.down hlt.le) a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' B hM' hV' hMB hBΩ hR a v haB haH hv
      change InTree N r M' B (.lim fun n => nodeF u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n M γ b u hγH hbM hu (ht n) M' B hM' hV' hMB hBΩ hR a v haB haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro M' B hM' hV' hMB hBΩ hR a v haB haH hv
      change InTree N r M' B (.ask j fun x => nodeF u (f x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_M hcongr).mpr (ht M'' (fun m hm => (hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m hm)) hV'' x hx)
      have hres := ih _ M2 γ b u (hullBelow_mono hM2 hγH) (hbM.trans (hM2 r (Nat.lt_succ_self r)))
        (hu.mono_M hM2) hfx M2 B (fun _ _ => le_refl _)
        hV2 (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))
      exact (InTree.congr_M hcongr).mp hres
  b_ok := by
    intro M δ b c t hδH hbM hc ht
    induction t generalizing M δ b c with
    | z =>
      have h1 : δ + 1 ≤ δ + ω ^ (0 + b) :=
        add_le_add_l δ (by simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le : (0 : O) ≤ 0 + b))
      exact (reflectC_iter hδH hc).mono_δ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectC N r M (δ + ω ^ (0 + b') * (k : O)) ((fun e => nodeB e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hδH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hullBelow_zero_mem N (r + 1) M) hb'H1)) k)
          exact ih M (δ + ω ^ (0 + b') * (k : O)) b' _ hkH hb'M ihk hbt
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR a v haB haH hv
      change InTree N r M'' B (.lim fun n => dy (fun e => nodeB e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ 0 b' b (2 ^ n) hb'b
      have hR' : GenReflect2 (constB N) (fsB N r) B (γ + ω ^ (δ + ω ^ (0 + b') * ((2 ^ n : ℕ) : O))) :=
        hR.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
      exact hiter (2 ^ n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR a v haB haH hv
      change InTree N r M'' B (.lim fun n => nodeB c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n M δ b c hδH hbM hc (ht n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR a v haB haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR a v haB haH hv
      change InTree N r M'' B (.ask j fun x => nodeB c (f x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_M hcongr).mpr (ht M''' (fun m hm => ((hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m (Nat.lt_succ_of_lt hm))).trans (hM''' m hm)) hV''' x hx)
      have hres := ih _ M2 δ b c (hullBelow_mono hM2 hδH) (hbM.trans (hM2 r (Nat.lt_succ_self r)))
        (hc.mono_M hM2) hfx M2 γ u
        (fun _ _ => le_refl _) (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 B (fun _ _ => le_refl _) hV2
        (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact (InTree.congr_M hcongr).mp hres

theorem safeFB_reqAlgs {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α : O} {A : Algs (sig r)}
    (hα : α < ΩN (j.val + 1)) (hA : SafeFB N r α A) :
    SafeFB N r (ΩN (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  have hΩH : ∀ (M : ℕ → O), ΩN (j.val + 1) ∈ HullBelow N (r + 1) M :=
    fun M => hullBelow_baseN hjN M
  refine ⟨?_, ?_⟩
  · -- f_ok
    intro M γ b u t hγH hbM hu ht
    induction t generalizing M γ b u with
    | z =>
      intro M' B hM' hV' hMB hBΩ hR' a v haB haH hv
      change InTree N r M' B (.ask j fun x => A.f u (R.liftReply j x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hlift : InTree N r M'' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR M'' j x bx (fun k hk => (hV'' k hk).1) hbxM hbxΩ hbxT
      have hbxM2 : bx ≤ M2 r := by
        change bx ≤ Function.update M'' r (M' r) r
        rw [htop2]
        exact (hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans (hV' r (Nat.lt_succ_self r)).1 |>.le
      have hf := hA.f_ok M2 γ bx u _
        (hullBelow_mono hM2 hγH) hbxM2 (hu.mono_M hM2) ((InTree.congr_M hcongr).mpr hlift)
      have hpow : ω ^ (α + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone ((omegaN_succ_add hα hbxΩ).le.trans le_self_add)
      have hres := hf M2 B (fun _ _ => le_refl _) hV2
        (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ (hR'.down (add_le_add_l γ hpow)) a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))
      exact (InTree.congr_M hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectU N r M (γ + ω ^ (ΩN (j.val + 1) + b') * (k : O))
            ((fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hγH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hΩH M) hb'H1)) k)
          exact ih M (γ + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hkH hb'M ihk hbt
      intro M' B hM' hV' hMB hBΩ hR' a v haB haH hv
      change InTree N r M' B
        (.lim fun n => dy (fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ (ΩN (j.val + 1)) b' b (2 ^ n) hb'b
      exact hiter (2 ^ n) M' B hM' hV' hMB hBΩ (hR'.down hlt.le) a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' B hM' hV' hMB hBΩ hR' a v haB haH hv
      change InTree N r M' B
        (.lim fun n => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n M γ b u hγH hbM hu (ht n) M' B hM' hV' hMB hBΩ hR' a v haB haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro M' B hM' hV' hMB hBΩ hR' a v haB haH hv
      change InTree N r M' B
        (.ask j' fun x => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_M hcongr).mpr (ht M'' (fun m hm => (hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m hm)) hV'' x hx)
      have hres := ih _ M2 γ b u (hullBelow_mono hM2 hγH) (hbM.trans (hM2 r (Nat.lt_succ_self r)))
        (hu.mono_M hM2) hfx M2 B (fun _ _ => le_refl _)
        hV2 (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))
      exact (InTree.congr_M hcongr).mp hres
  · -- b_ok
    intro M δ b c t hδH hbM hc ht
    induction t generalizing M δ b c with
    | z =>
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
      change InTree N r M'' B (.ask j fun x => A.b c (R.liftReply j x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hlift : InTree N r M''' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR M''' j x bx (fun k hk => (hV''' k hk).1) hbxM hbxΩ hbxT
      have hbxM2 : bx ≤ M2 r := by
        change bx ≤ Function.update M''' r (M'' r) r
        rw [htop2]
        exact (hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans (hV'' r (Nat.lt_succ_self r)).1 |>.le
      have hb := hA.b_ok M2 δ bx c _
        (hullBelow_mono hM2 hδH) hbxM2 (hc.mono_M hM2) ((InTree.congr_M hcongr).mpr hlift)
      have hpow : ω ^ (α + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone ((omegaN_succ_add hα hbxΩ).le.trans le_self_add)
      have hR2 : GenReflect2 (constB N) (fsB N r) B (γ + ω ^ (δ + ω ^ (α + bx))) :=
        hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow)))
      have hres := hb M2 γ u (fun _ _ => le_refl _)
        (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 B (fun _ _ => le_refl _) hV2
        (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR2 a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact (InTree.congr_M hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectC N r M (δ + ω ^ (ΩN (j.val + 1) + b') * (k : O))
            ((fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hδH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hΩH M) hb'H1)) k)
          exact ih M (δ + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hkH hb'M ihk hbt
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
      change InTree N r M'' B
        (.lim fun n => dy (fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ (ΩN (j.val + 1)) b' b (2 ^ n) hb'b
      have hR2 : GenReflect2 (constB N) (fsB N r) B
          (γ + ω ^ (δ + ω ^ (ΩN (j.val + 1) + b') * ((2 ^ n : ℕ) : O))) :=
        hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
      exact hiter (2 ^ n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR2 a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
      change InTree N r M'' B
        (.lim fun n => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n M δ b c hδH hbM hc (ht n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
      change InTree N r M'' B
        (.ask j' fun x => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_M hcongr).mpr (ht M''' (fun m hm => ((hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m (Nat.lt_succ_of_lt hm))).trans (hM''' m hm)) hV''' x hx)
      have hres := ih _ M2 δ b c (hullBelow_mono hM2 hδH) (hbM.trans (hM2 r (Nat.lt_succ_self r)))
        (hc.mono_M hM2) hfx M2 γ u
        (fun _ _ => le_refl _) (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 B (fun _ _ => le_refl _) hV2
        (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact (InTree.congr_M hcongr).mp hres

theorem safeFB_alg {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeFB N r (ΩN (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeFB_reqAlgs hrN hR j (omegaN_pos _) (safeFB_nodeAlgs hrN)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeFB_reqAlgs hrN hR j (omegaN_strictMono (Nat.succ_lt_succ hlt)) hsub

theorem safeFB_boundedAlgs {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeFB N r (baseN r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeFB_nodeAlgs hrN).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeFB_alg hrN hR ⟨j, hj⟩).mono_α (omegaN_succ_le_baseN hjr)

theorem reflectU_seed {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectU N r M 0 (seed R o ho) := by
  intro M' B _ hV' hMB _ hR' a v haB haH hv
  have hres := safeI_boundedAlgs (Nat.le_of_lt hrN) hR o ho M' a a v v
    (validM_mono_r (Nat.le_succ r) hV') haH hv hv
  have hbaseB : baseN r < B := (hV' r (Nat.lt_succ_self r)).1.trans hMB
  have hsumB : baseN r + a < B := E_isPrincipal_add hR'.e hbaseB haB
  have hpowB : ω ^ (baseN r + a) < B := opow_lt_of_E hR'.e hsumB
  have hlt : a + ω ^ (baseN r + a) < B := E_isPrincipal_add hR'.e haB hpowB
  exact hres.mono_ord hlt.le

theorem reflectC_mu {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectC N r M (ΩN (r + 1)) (mu R o ho) := by
  intro M' γ u _ hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
  obtain ⟨hle2, hV2, hM2B, haM2⟩ := validM_bump hV'' hMB hBΩ hR'.e haB haH
  let M2 := Function.update M'' r (max (M'' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
    fun m hm => (hM'' m hm).trans (hle2 m hm)
  have hf := (safeFB_boundedAlgs hrN hR o ho).f_ok M2 γ a u v
    (hullBelow_mono hM2' hγH) haM2.le (hu.mono_M hM2')
    ((InTree.congr_M hcongr).mpr hv)
  have hpow : ω ^ (baseN r + a) < ΩN (r + 1) :=
    omegaN_succ_pow (omegaN_succ_add (baseN_lt_omegaN_succ r) (haB.trans hBΩ))
  have hpow' : ω ^ (baseN r + a) ≤ ω ^ ΩN (r + 1) := by
    rw [omegaN_succ_E r]; exact hpow.le
  have hres := hf M2 B (fun _ _ => le_refl _)
    hV2 hM2B hBΩ (hR'.down (add_le_add_l γ hpow')) a v haB
    (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_M hcongr).mpr hv)
  exact (InTree.congr_M hcongr).mp hres

theorem reflectC_zero {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c) :
    ReflectC N r M (δ + ΩN (r + 1)) (zero R o ho c) := by
  intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
  obtain ⟨hle2, hV2, hM2B, haM2⟩ := validM_bump hV'' hMB hBΩ hR'.e haB haH
  let M2 := Function.update M'' r (max (M'' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
    fun m hm => (hM'' m hm).trans (hle2 m hm)
  have hM2 : ∀ m < r + 1, M m ≤ M2 m :=
    fun m hm => (hM' m hm).trans (hM2' m hm)
  have hb := (safeFB_boundedAlgs hrN hR o ho).b_ok M2 δ a c v
    (hullBelow_mono hM2 hδH) haM2.le (hc.mono_M hM2)
    ((InTree.congr_M hcongr).mpr hv)
  have hpow : ω ^ (baseN r + a) < ΩN (r + 1) :=
    omegaN_succ_pow (omegaN_succ_add (baseN_lt_omegaN_succ r) (haB.trans hBΩ))
  have hR2 : GenReflect2 (constB N) (fsB N r) B (γ + ω ^ (δ + ω ^ (baseN r + a))) :=
    hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow.le)))
  have hres := hb M2 γ u
    (fun _ _ => le_refl _) (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
    M2 B (fun _ _ => le_refl _)
    hV2 hM2B hBΩ hR2 a v haB
    (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_M hcongr).mpr hv)
  exact (InTree.congr_M hcongr).mp hres

/-- Scoped reading theorem: `readScoped (zero R o ho) c t` shifts `ReflectC` by `ω ^ (ΩN (r + 1) + e)`
whenever `t : Tree (sig (r + 1))` satisfies `InTree N (r + 1) M e t`. -/
theorem reflectC_readScoped {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {δ e : O} {c : C (sig r)} {t : Tree (sig (r + 1))}
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c)
    (ht : InTree N (r + 1) M e t) :
    ReflectC N r M (δ + ω ^ (ΩN (r + 1) + e)) (readScoped (zero R o ho) c t) := by
  have hΩH : ∀ (M0 : ℕ → O), ΩN (r + 1) ∈ HullBelow N (r + 1) M0 :=
    fun M0 => hullBelow_baseN hrN M0
  induction t generalizing M δ e c with
  | z =>
    have hle : δ + ΩN (r + 1) ≤ δ + ω ^ (ΩN (r + 1) + e) := by
      refine add_le_add_l δ ?_
      calc ΩN (r + 1) = ω ^ ΩN (r + 1) := (omegaN_succ_E r).symm
        _ ≤ ω ^ (ΩN (r + 1) + e) := (isNormal_opow one_lt_omega0).monotone le_self_add
    exact (reflectC_zero hrN hR o ho hδH hc).mono_δ hle
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨e', he'H, he'e, hte'⟩ := ht
    have hiter : ∀ k : ℕ,
        ReflectC N r M (δ + ω ^ (ΩN (r + 1) + e') * (k : O))
          ((fun d => readScoped (zero R o ho) d t)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : δ + ω ^ (ΩN (r + 1) + e') * (k : O) ∈ HullBelow N (r + 1) M :=
          hullBelow_add hδH (hullBelow_mul_nat (hullBelow_exp (hullBelow_add (hΩH M) he'H)) k)
        exact ih hkH ihk hte'
    intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
    change InTree N r M'' B
      (.lim fun n => dy (fun d => readScoped (zero R o ho) d t) c n u v)
    rw [inTree_lim_iff]
    intro n
    have hlt := add_mul_nat_lt_opow δ (ΩN (r + 1)) e' e (2 ^ n) he'e
    have hR2 : GenReflect2 (constB N) (fsB N r) B
        (γ + ω ^ (δ + ω ^ (ΩN (r + 1) + e') * ((2 ^ n : ℕ) : O))) :=
      hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
    exact hiter (2 ^ n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR2 a v haB haH hv
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
    change InTree N r M'' B (.lim fun n => readScoped (zero R o ho) c (f n) u v)
    rw [inTree_lim_iff]
    exact fun n => ih n hδH hc (ht n) M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
  | ask i f ih =>
    rw [inTree_ask_iff] at ht
    intro M' γ u hM' hγH hu M'' B hM'' hV'' hMB hBΩ hR' a v haB haH hv
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    by_cases hi : i.val < (sig r).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig r).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
      rw [ownerEnv_oldSlot]
      change InTree N r M'' B
        (.ask j fun b => readScoped (zero R o ho) c (f (cast (oldSlot_get j).symm b)) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      have hbxM2 : bx < M2 j.val := by
        change bx < Function.update M''' r (M'' r) j.val
        rw [Function.update_of_ne (Nat.ne_of_lt hjr)]
        exact hbxM
      have hbxT2 : InTree N j.val M2 bx x :=
        (InTree.congr_M fun m hm => hcongr m (hm.trans hjr)).mpr hbxT
      have hfx : InTree N (r + 1) M2 e
          (f (cast (sig_get (r + 1) (oldSlot j)).symm x)) :=
        ht M2 hM2 hV2 x ⟨bx, hbxM2, hbxΩ, hbxT2⟩
      have hcast :
          cast (oldSlot_get j).symm (cast (sig_get r j).symm x) =
          cast (sig_get (r + 1) (oldSlot j)).symm x :=
        cast_cast _ _ x
      have hres := ih _ (hullBelow_mono hM2 hδH) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _)
        (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 B (fun _ _ => le_refl _) hV2
        (by dsimp [M2]; rw [htop2]; exact hMB) hBΩ hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact hcast.symm ▸ (InTree.congr_M hcongr).mp hres
    · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      obtain ⟨hle2, hV2, hM2B, haM2⟩ := validM_bump hV'' hMB hBΩ hR'.e haB haH
      let M2 := Function.update M'' r (max (M'' r) (a + 1))
      have hcongr : ∀ m < r, M2 m = M'' m :=
        fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
        fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m :=
        fun m hm => (hM' m hm).trans (hM2' m hm)
      have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      have hv_cast : InTree N (newSlot (sig r)).val M2 a (cast (by rw [hval]) v) :=
        ((InTree.congr_M hcongr).mpr hv).cast_r hval.symm
      have hfx : InTree N (r + 1) M2 e
          (f (cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v))) :=
        ht M2 hM2 hV2 (cast (by rw [hval]) v)
          ⟨a, by rw [hval]; exact haM2, by rw [hval]; exact haB.trans hBΩ, hv_cast⟩
      have hcast :
          cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v) =
          cast (newSlot_get (sig r)).symm v :=
        cast_cast _ _ v
      rw [hcast] at hfx
      have hres := ih _ (hullBelow_mono hM2 hδH) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _)
        (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 B (fun _ _ => le_refl _)
        hV2 hM2B hBΩ hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact haH)
        ((InTree.congr_M hcongr).mpr hv)
      exact (InTree.congr_M hcongr).mp hres

theorem inTree_singleHead {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {a : O} {v : Tree (sig r)}
    (hV : ValidM N (r + 1) M) (haM : a ≤ M r) (hv : InTree N r M a v) :
    InTree N (r + 1) M (ω ^ (baseN (r + 1) + a)) (singleHead R o ho v) := by
  have hR' : ReadyOk N (r + 1) (R.push o ho) := hR.push o ho
  have ho' : Bounded (sig (r + 1)).length o := ho.mono (by simp [sig, extend])
  have hres := safeI_boundedAlgs (Nat.succ_le_of_lt hrN) hR' o ho' M 0 a .z
    (DotConeOwnerComposition.weaken v) hV (hullBelow_zero_mem N (r + 1) M)
    (inTree_z N (r + 1) M 0) (hv.weaken haM)
  rw [zero_add] at hres
  exact hres

theorem reflectU_singleton {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectU N r M (ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))) (singleton R o ho) := by
  intro M' B _ hV' hMB hBΩ hR' a v haB haH hv
  obtain ⟨hle2, hV2, hM2B, haM2⟩ := validM_bump hV' hMB hBΩ hR'.e haB haH
  let M2 := Function.update M' r (max (M' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hv2 : InTree N r M2 a v := (InTree.congr_M hcongr).mpr hv
  have hhead : InTree N (r + 1) M2 (ω ^ (baseN (r + 1) + a)) (singleHead R o ho v) :=
    inTree_singleHead hrN hR o ho hV2 haM2.le hv2
  have hmu : ReflectC N r M2 (ΩN (r + 1)) (mu R o ho) := reflectC_mu hrN hR o ho M2
  have hread := reflectC_readScoped hrN hR o ho (hullBelow_baseN hrN M2) hmu hhead
  have hseed : ReflectU N r M2 0 (seed R o ho) := reflectU_seed hrN hR o ho M2
  have hu := hread M2 0 (seed R o ho) (fun _ _ => le_refl _) (hullBelow_zero_mem N (r + 1) M2) hseed
  have hr1N : baseN (r + 1) ≤ baseN N := baseN_mono hrN
  have haN : a ≤ baseN N := (haB.trans hBΩ).le.trans hr1N
  have hle :
      0 + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + ω ^ (baseN (r + 1) + a))) ≤
      ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N))) := by
    rw [zero_add]
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add hr1N ?_
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add hr1N ?_
    exact (isNormal_opow one_lt_omega0).monotone (add_le_add hr1N haN)
  have hres := hu M2 B (fun _ _ => le_refl _) hV2 hM2B hBΩ (hR'.down hle) a v haB
    (by rw [hullBelow_congr hcongr]; exact haH) hv2
  exact (InTree.congr_M hcongr).mp hres

end OperatorBounds

/-! ### Section 4: Uniform Upper Bounds on `pendingPositive`, `compactTree`, `fundamentalTree`, and `Bheight` -/

section UniformBounds

/-- Closed-form ordinal bound `γBound N n < capN N` for `pendingPositive n` inside the `N`-cardinal
binary collapsing system. Built solely from `baseN N`, `+`, and `ω^(_)`, so it lies in `CoreHull N k`
and `HullBelow N k M` for every `k` and `M`. -/
noncomputable def γBound (N : ℕ) : ℕ → O
  | 0 => ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))
  | n + 1 => γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))

theorem γBound_mem_hullBelow (N k : ℕ) (M : ℕ → O) : ∀ n, γBound N n ∈ HullBelow N k M
  | 0 =>
    have hb : baseN N ∈ HullBelow N k M := hullBelow_baseN (le_refl N) M
    hullBelow_exp (hullBelow_add hb (hullBelow_exp (hullBelow_add hb (hullBelow_exp (hullBelow_add hb hb)))))
  | n + 1 =>
    have hb : baseN N ∈ HullBelow N k M := hullBelow_baseN (le_refl N) M
    hullBelow_add (γBound_mem_hullBelow N k M n)
      (hullBelow_exp (hullBelow_add hb (hullBelow_exp (hullBelow_add hb hb))))

theorem γBound_mem_coreHull (N k : ℕ) : ∀ n, γBound N n ∈ CoreHull N k
  | 0 =>
    have hb : baseN N ∈ CoreHull N k := GenHull2.c (baseN_mem_constB (le_refl N))
    GenHull2.exp (GenHull2.add hb (GenHull2.exp (GenHull2.add hb (GenHull2.exp (GenHull2.add hb hb)))))
  | n + 1 =>
    have hb : baseN N ∈ CoreHull N k := GenHull2.c (baseN_mem_constB (le_refl N))
    GenHull2.add (γBound_mem_coreHull N k n)
      (GenHull2.exp (GenHull2.add hb (GenHull2.exp (GenHull2.add hb hb))))

theorem γBound_lt_capN (N : ℕ) : ∀ n, γBound N n < capN N
  | 0 => by
    have hE := capN_E N
    have hb : baseN N < capN N := baseN_lt_capN N
    have h1 : baseN N + baseN N < capN N := E_isPrincipal_add hE hb hb
    have h2 : ω ^ (baseN N + baseN N) < capN N := opow_lt_of_E hE h1
    have h3 : baseN N + ω ^ (baseN N + baseN N) < capN N := E_isPrincipal_add hE hb h2
    have h4 : ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := opow_lt_of_E hE h3
    have h5 : baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := E_isPrincipal_add hE hb h4
    exact opow_lt_of_E hE h5
  | n + 1 => by
    have hE := capN_E N
    have hb : baseN N < capN N := baseN_lt_capN N
    have h1 : baseN N + baseN N < capN N := E_isPrincipal_add hE hb hb
    have h2 : ω ^ (baseN N + baseN N) < capN N := opow_lt_of_E hE h1
    have h3 : baseN N + ω ^ (baseN N + baseN N) < capN N := E_isPrincipal_add hE hb h2
    have h4 : ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := opow_lt_of_E hE h3
    exact E_isPrincipal_add hE (γBound_lt_capN N n) h4

/-- Main inductive reflection bound on `pendingPositive n` for all `r + n < N`. -/
theorem reflectU_pendingPositive (N : ℕ) :
    ∀ (n r : ℕ), r + n < N →
    ∀ {G : Config (sig r)} (R : Ready G), ReadyOk N r R →
    ∀ (o : DotConeForest.Form) (ho : Bounded (sig r).length o) (M : ℕ → O),
      ReflectU N r M (γBound N n) (pendingPositive n R o ho)
  | 0, r, hrN, _, R, hR, o, ho, M =>
    reflectU_singleton hrN hR o ho M
  | n + 1, r, hrnN, G, R, hR, o, ho, M => by
    have hrN : r < N := by omega
    have hr1nN : (r + 1) + n < N := by omega
    have hr1N : r + 1 < N := by omega
    have hr2N : r + 2 ≤ N := by omega
    have ih_cur : ReflectU N r M (γBound N n) (pendingPositive n R o ho) :=
      reflectU_pendingPositive N n r (by omega) R hR o ho M
    intro M' B hM' hV' hMB hBΩ hR' a v haB haH hv
    -- Evaluate the pushed pendingPositive at scope r + 1 using a valid floor M1 extending M'
    let M1 := Function.update M' (r + 1) (baseN (r + 1) + 1)
    have hcongr1 : ∀ m < r + 1, M1 m = M' m :=
      fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
    have hc1 : baseN (r + 1) < baseN (r + 1) + 1 := lt_add_one _
    have hc2 : baseN (r + 1) + 1 < ΩN (r + 2) :=
      add_one_lt_of_E (omegaN_succ_E (r + 1)) (baseN_lt_omegaN_succ (r + 1))
    have hcH : baseN (r + 1) + 1 ∈ HullBelow N (r + 1) M' :=
      hullBelow_add (hullBelow_baseN (Nat.le_of_lt hr1N) M') (hullBelow_one N (r + 1) M')
    have hV1 : ValidM N (r + 2) M1 := validM_update_top hV' hc1 hc2 hcH
    set B1 := psiB N (r + 1) (γBound N n) (baseN (r + 1) + 1)
    have hM1B1 : M1 (r + 1) < B1 := by
      change Function.update M' (r + 1) (baseN (r + 1) + 1) (r + 1) < B1
      rw [Function.update_self]
      exact lt_psiB (γBound N n) hc2
    have hB1Ω : B1 < ΩN (r + 2) := psiB_lt_omegaN (γBound N n) hc2
    have hB1R : GenReflect2 (constB N) (fsB N (r + 1)) B1 (γBound N n) :=
      psiB_reflect (γBound N n) hc2
    have ih_push : ReflectU N (r + 1) M1 (γBound N n)
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o)) :=
      reflectU_pendingPositive N n (r + 1) hr1nN (R.push o ho) (hR.push o ho)
        (active G o) (active_bounded G o) M1
    have h0B1 : (0 : O) < B1 := ep hB1R.e
    have ht1 : InTree N (r + 1) M1 B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      ih_push M1 B1 (fun _ _ => le_refl _) hV1 hM1B1 hB1Ω hB1R 0 .z h0B1
        (hullBelow_zero_mem N (r + 1) M1) (inTree_z N (r + 1) M1 0)
    have ht' : InTree N (r + 1) M' B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      (InTree.congr_M hcongr1).mp ht1
    have hmu : ReflectC N r M' (ΩN (r + 1)) (mu R o ho) := reflectC_mu hrN hR o ho M'
    have hread := reflectC_readScoped hrN hR o ho (hullBelow_baseN hrN M') hmu ht'
    have hu := hread M' (γBound N n) (pendingPositive n R o ho) (fun _ _ => le_refl _)
      (γBound_mem_hullBelow N (r + 1) M' n) (ih_cur.mono_M hM')
    have hB1N : B1 ≤ baseN N := hB1Ω.le.trans (baseN_mono hr2N)
    have hr1le : ΩN (r + 1) ≤ baseN N := baseN_mono hrN
    have hle :
        γBound N n + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + B1)) ≤ γBound N (n + 1) := by
      change γBound N n + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + B1)) ≤
        γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))
      refine add_le_add_l (γBound N n) ((isNormal_opow one_lt_omega0).monotone ?_)
      exact add_le_add hr1le ((isNormal_opow one_lt_omega0).monotone (add_le_add hr1le hB1N))
    exact hu M' B (fun _ _ => le_refl _) hV' hMB hBΩ (hR'.down hle) a v haB haH hv

/-- Unconditional ZFC uniform collapsing upper bound on `DotConeCompactRank.compactTree (n + 1)`. -/
theorem compactTree_succ_height_lt_psiB (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) <
      psiB (n + 1) 0 (capN (n + 1)) 0 := by
  let M : ℕ → O := fun _ => 1
  have h1Ω : (1 : O) < ΩN 1 := by
    have h01 : (1 : O) < ω := by simp
    exact h01.trans (omega0_lt_omegaN_succ 0)
  have hV : ValidM (n + 1) 1 M := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨by simp [baseN, M], h1Ω, hullBelow_zero (n + 1) M 1⟩
  have href := reflectU_pendingPositive (n + 1) n 0 (by omega) R0 (readyOk_R0 (n + 1))
    none (bounded_none 0) M
  set B := psiB (n + 1) 0 (γBound (n + 1) n) 1
  have hMB : M 0 < B := lt_psiB (γBound (n + 1) n) h1Ω
  have hBΩ : B < ΩN 1 := psiB_lt_omegaN (γBound (n + 1) n) h1Ω
  have hBR : GenReflect2 (constB (n + 1)) (fsB (n + 1) 0) B (γBound (n + 1) n) :=
    psiB_reflect (γBound (n + 1) n) h1Ω
  have ht : InTree (n + 1) 0 M B (DotConeCompactRank.compactTree (n + 1)) :=
    href M B (fun _ _ => le_refl _) hV hMB hBΩ hBR 0 .z (ep hBR.e)
      (hullBelow_zero (n + 1) M 0) (inTree_z (n + 1) 0 M 0)
  have hle : DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) ≤ B :=
    height_le_of_inTree ht
  have hBlt : B < psiB (n + 1) 0 (capN (n + 1)) 0 := by
    have hspec := psiB_spec (N := n + 1) (k := 0) (capN (n + 1)) (omegaN_pos 1)
    have h1lt : (1 : O) < psiB (n + 1) 0 (capN (n + 1)) 0 := one_lt_of_E hspec.2.2.e
    have hbase : baseN 0 < psiB (n + 1) 0 (capN (n + 1)) 0 := baseN_lt_psiB _ (omegaN_pos 1)
    have hγH : γBound (n + 1) n ∈ HullN (n + 1) 0 (psiB (n + 1) 0 (capN (n + 1)) 0) :=
      coreHull_subset_hullN (n + 1) 0 _ (γBound_mem_coreHull (n + 1) 0 n)
    exact psiB_lt_of_reflect (γBound_lt_capN (n + 1) n) hbase h1lt hspec.2.2 hγH
  exact hle.trans_lt hBlt

/-- Base case `compactTree 0`: exact height `1`, strictly below `psiB 1 0 (capN 1) 0`. -/
theorem compactTree_zero_height :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) = 1 := by
  simp [DotConeCompactRank.compactTree, pendingExact, seed, boundedAlgs, nodeAlgs, nodeI,
    DotConeCompactRank.height]

theorem compactTree_zero_height_lt_psiB :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) < psiB 1 0 (capN 1) 0 := by
  rw [compactTree_zero_height]
  exact one_lt_of_E (psiB_E (N := 1) (k := 0) (capN 1) (omegaN_pos 1))

/-- Uniform collapsing upper bound on every `DotConeCompactRank.compactTree n`. -/
theorem compactTree_height_lt_psiB (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree n) <
      psiB (max n 1) 0 (capN (max n 1)) 0 := by
  cases n with
  | zero => simpa using compactTree_zero_height_lt_psiB
  | succ n =>
    have hmax : max (n + 1) 1 = n + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le n))
    rw [hmax]
    exact compactTree_succ_height_lt_psiB n

/-- Uniform collapsing upper bound on every fundamental tree `DotConeCompactRank.fundamentalTree m`. -/
theorem fundamentalTree_height_lt_psiB (m : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.fundamentalTree m) <
      psiB (2 ^ (m + 1)) 0 (capN (2 ^ (m + 1))) 0 := by
  unfold DotConeCompactRank.fundamentalTree
  have hpos : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hsub : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
  rw [← hsub]
  exact compactTree_succ_height_lt_psiB (2 ^ (m + 1) - 1)

/-- Uniform countable supremum bound on `DotConeCompactRank.Bheight`. -/
theorem Bheight_le_iSup_psiB :
    DotConeCompactRank.Bheight ≤ ⨆ N : ℕ, psiB (N + 1) 0 (capN (N + 1)) 0 := by
  unfold DotConeCompactRank.Bheight
  refine Ordinal.iSup_le fun m => ?_
  have hpos : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hlt := fundamentalTree_height_lt_psiB m
  have hsub : (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
  rw [← hsub] at hlt
  exact hlt.le.trans (Ordinal.le_iSup (fun N : ℕ => psiB (N + 1) 0 (capN (N + 1)) 0) (2 ^ (m + 1) - 1))

/-- Unconditional ZFC proof that `⨆ N, psiB (N + 1) 0 (capN (N + 1)) 0 < ω₁` and hence `Bheight < ω₁`. -/
theorem iSup_psiB_lt_omega1 :
    (⨆ N : ℕ, psiB (N + 1) 0 (capN (N + 1)) 0) < ΩN 1 := by
  have hnat : Cardinal.mk ℕ < Cardinal.lift.{0, 0} (Cardinal.aleph ((0 + 1 : ℕ) : O)) := by
    simp
  exact iSup_lt_omegaN_succ hnat fun N => psiB_lt_omegaN (capN (N + 1)) (omegaN_pos 1)

theorem Bheight_lt_omega1 : DotConeCompactRank.Bheight < ΩN 1 :=
  Bheight_le_iSup_psiB.trans_lt iSup_psiB_lt_omega1

/-- **CONE Up Reduction**: `DotConeCompactRank.Bheight ≤ DotBuchholzReference.O` reduces directly
to the Buchholz-side comparison `∀ N, ∃ k, psiB (N + 1) 0 (capN (N + 1)) 0 ≤ index (level k)`. -/
theorem Bheight_le_O_of_psiB_le_level
    (hBuchholz : ∀ N : ℕ, ∃ k : ℕ,
      psiB (N + 1) 0 (capN (N + 1)) 0 ≤
        DotBuchholzReference.index (DotBuchholzReference.level k)) :
    DotConeCompactRank.Bheight ≤ DotBuchholzReference.O := by
  refine Bheight_le_iSup_psiB.trans ?_
  refine Ordinal.iSup_le fun N => ?_
  obtain ⟨k, hk⟩ := hBuchholz N
  exact hk.trans (Ordinal.typein_lt_type _ _).le

/-- Combined with `BOFixedPoint.bo_iff_height`, any lower bound `O ≤ Bheight` plus the Buchholz-side
`psiB ≤ index (level k)` bound yields `HasRankRaw Named.bo O`. -/
theorem hasRankRaw_bo_O_of_bounds
    (hLower : DotBuchholzReference.O ≤ DotConeCompactRank.Bheight)
    (hBuchholz : ∀ N : ℕ, ∃ k : ℕ,
      psiB (N + 1) 0 (capN (N + 1)) 0 ≤
        DotBuchholzReference.index (DotBuchholzReference.level k)) :
    LogicUnity.TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.Named.bo DotBuchholzReference.O :=
  BOFixedPoint.bo_iff_height.mpr (le_antisymm (Bheight_le_O_of_psiB_le_level hBuchholz) hLower)

end UniformBounds

/-! ### Section 5: `R1Calculator` Check & Axiom Audit -/

theorem r1_endpoint_one :
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 := by
  decide

#print axioms compactTree_zero_height
#print axioms compactTree_succ_height_lt_psiB
#print axioms compactTree_height_lt_psiB
#print axioms fundamentalTree_height_lt_psiB
#print axioms Bheight_le_iSup_psiB
#print axioms Bheight_lt_omega1
#print axioms Bheight_le_O_of_psiB_le_level
#print axioms hasRankRaw_bo_O_of_bounds
#print axioms r1_endpoint_one

end LogicUnity.CrossRepo.ConeUniformCollapsingUpper
