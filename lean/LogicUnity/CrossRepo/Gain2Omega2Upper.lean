import LogicUnity.CrossRepo.O15Gain2Ceiling

/-!
# Unconditional Two-Cardinal (`ω₁, ω₂`) Collapsing Upper Bound on `BOCutSeries.gain 2`

Closes Front 1's open problem of an unconditional informative upper bound on `BOCutSeries.gain 2`
strictly below `ω₁` directly in ZFC from `O15Gain2.blockExact`:
  `BOCutSeries.gain 2 = mass (ht (O12Gain2.run inner .z))`.

We construct a clean two-cardinal ordinal collapsing system (`Ω₁ = ω₁`, `Ω₂ = ω₂`,
`band2 δ = ε_(Ω₂ + δ)`, `psi1` collapsing `< ω₃` into `< Ω₂`, and `psi0` collapsing `< ω₂`
into `< Ω₁`), lift `O13Gain2`'s cap semantics to `psi0` (`All0`, `runCap0`), build a
non-circular structural `D`-bound `BoundD → All0` together with higher-order bounds `BoundU`
(on `U = D → D`) and `BoundC` (on `C = U → U`), calibrate `seed`, `wood`, `query`, `mu`,
`bark`, `queryB`, `nu`, and `inner`, and prove unconditionally in ZFC:

  `BOCutSeries.gain 2 ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 < ω₁`.
-/

namespace LogicUnity.CrossRepo.Gain2Omega2Upper

open Ordinal Order O6Gain2 O10Gain2 O13Gain2
open O12Gain2 (Fan View)
open O15Gain2 (U C wood bark query queryB seed mu nu inner)
open scoped Ordinal Cardinal

/-! ### Section 1: Level-1 Collapsing Function `psi1` at `Ω₂ = ω₂` -/

noncomputable abbrev Ω₁ : O := ω₁
noncomputable abbrev Ω₂ : O := Ordinal.omega (2 : Ordinal.{0})
noncomputable def band2 (δ : O) : O := ε_ (Ω₂ + δ)

theorem omega1_lt_omega2 : Ω₁ < Ω₂ := by
  change Ordinal.omega (1 : Ordinal.{0}) < Ordinal.omega (2 : Ordinal.{0})
  exact Ordinal.omega_strictMono (by norm_num)

theorem omega2_pos : (0 : O) < Ω₂ := (omega_pos 1).trans omega1_lt_omega2

theorem omega0_lt_omega2 : ω < Ω₂ := omega0_lt_omega_one.trans omega1_lt_omega2

theorem omega2_isRegular : (ℵ_ (2 : Ordinal.{0})).IsRegular := by
  have h : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
  rw [h, ← Cardinal.succ_aleph]
  exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)

theorem lt_omega2_iff_card_lt {x : O} : x < Ω₂ ↔ x.card < ℵ_ (2 : Ordinal.{0}) :=
  Cardinal.lt_omega_iff_card_lt

theorem iSup_lt_omega2 {ι : Type v} (hι : #ι < Cardinal.lift.{v, 0} (ℵ_ (2 : Ordinal.{0}))) {f : ι → O}
    (hf : ∀ i, f i < Ω₂) : ⨆ i, f i < Ω₂ := by
  rw [Ω₂, ← Cardinal.ord_aleph] at hf ⊢
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hf
  rw [Cardinal.lift_ord, omega2_isRegular.lift.cof_ord]
  simpa using hι

theorem omega2Pow {x : O} (h : x < Ω₂) : ω ^ x < Ω₂ := by
  rw [lt_omega2_iff_card_lt]
  apply (card_opow_le ..).trans_lt
  have ha0 : ℵ₀ < ℵ_ (2 : Ordinal.{0}) := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact max_lt ha0 (max_lt (lt_omega2_iff_card_lt.mp omega0_lt_omega2) (lt_omega2_iff_card_lt.mp h))

theorem omega2Succ {x : O} (h : x < Ω₂) : x + 1 < Ω₂ := by
  rw [lt_omega2_iff_card_lt, card_add, card_one]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 2) (lt_omega2_iff_card_lt.mp h)
    (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph 2))

theorem omega2E : E Ω₂ := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
  obtain ⟨y, hy, hm⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) omega2_pos h
  exact (hm _ (lt_add_one y)).not_ge (omega2Pow (omega2Succ hy)).le

theorem band2Normal : Order.IsNormal band2 :=
  (show Order.IsNormal epsilon from isNormal_veblen _).comp (isNormal_add_right Ω₂)

theorem band2E (δ : O) : E (band2 δ) := omega0_opow_epsilon _

theorem band2High (δ : O) : Ω₂ ≤ band2 δ :=
  le_self_add.trans ((show Order.IsNormal epsilon from isNormal_veblen _).strictMono.id_le _)

inductive Hull1 (b : O) : O → Prop
  | old {x : O} : x < b → Hull1 b x
  | om2 : Hull1 b Ω₂
  | add {x y : O} : Hull1 b x → Hull1 b y → Hull1 b (x + y)
  | exp {x : O} : Hull1 b x → Hull1 b (ω ^ x)
  | b2 {δ : O} : Hull1 b δ → Hull1 b (band2 δ)

theorem Hull1.up {a b t : O} (d : Hull1 a t) (h : a ≤ b) : Hull1 b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | om2 => exact .om2
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | b2 _ r => exact .b2 r

private theorem finiteSupport1 {f : ℕ → O} (m : Monotone f) {t : O} (d : Hull1 (⨆ n, f n) t) :
    ∃ n, Hull1 (f n) t := by
  induction d with
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | om2 => exact ⟨0, .om2⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .add (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .exp hj⟩
  | b2 _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .b2 hj⟩

private theorem card_hull1_lt_aleph2 {b : O} (hb : b < Ω₂) :
    #{t : O // Hull1 b t} < Cardinal.lift.{1, 0} (ℵ_ (2 : Ordinal.{0})) := by
  let A2 : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ (2 : Ordinal.{0}))
  have hc0 : #(Set.Iio b) < A2 := by
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_lt.mpr (lt_omega2_iff_card_lt.mp hb)
  have ha0 : ℵ₀ < A2 := by
    have h0 : (ℵ₀ : Cardinal.{0}) < ℵ_ (2 : Ordinal.{0}) := by
      rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
    have h1 : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < A2 := Cardinal.lift_lt.mpr h0
    simpa using h1
  have hinf : ℵ₀ ≤ A2 := ha0.le
  let step (s : Set O) : Set O :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ band2 '' s
  let f (n : ℕ) : Set O := step^[n] (Set.Iio b ∪ {Ω₂})
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ h => Or.inl (Or.inl (Or.inl h))
  have hfn (n : ℕ) : #(f n) < A2 := by
    induction n with
    | zero =>
      apply (Cardinal.mk_union_le _ _).trans_lt
      exact Cardinal.add_lt_of_lt hinf hc0 ((by simp : #({Ω₂} : Set O) = 1).trans_lt
        (Cardinal.one_lt_aleph0.trans ha0))
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      have h1 : #(Set.image2 (· + ·) (f n) (f n)) < A2 := by
        apply (Cardinal.mk_image2_le (f := (· + ·))).trans_lt
        exact Cardinal.mul_lt_of_lt hinf ih ih
      have h2 : #((fun z => ω ^ z) '' f n) < A2 :=
        Cardinal.mk_image_le.trans_lt ih
      have h3 : #(band2 '' f n) < A2 :=
        Cardinal.mk_image_le.trans_lt ih
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h3
      apply (Cardinal.mk_union_le _ _).trans_lt
      refine Cardinal.add_lt_of_lt hinf ?_ h2
      apply (Cardinal.mk_union_le _ _).trans_lt
      exact Cardinal.add_lt_of_lt hinf ih h1
  have hsub : {t : O | Hull1 b t} ⊆ ⋃ n, f n := by
    intro z hz; apply Set.mem_iUnion.mpr
    change Hull1 b z at hz
    induction hz with
    | old l => exact ⟨0, Or.inl l⟩
    | om2 => exact ⟨0, Or.inr rfl⟩
    | add _ _ r s =>
      obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
      refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inl (Or.inl (Or.inr ⟨_, hm (le_max_left j k) hj, _, hm (le_max_right j k) hk, rfl⟩))
    | exp _ r =>
      obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
    | b2 _ r =>
      obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
      exact Or.inr ⟨_, hj, rfl⟩
  have hsub' : {t : O | Hull1 b t} ⊆ ⋃ n : ULift.{1} ℕ, f n.down := by
    intro z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hz)
    exact Set.mem_iUnion.mpr ⟨ULift.up n, hn⟩
  apply (Cardinal.mk_le_mk_of_subset hsub').trans_lt
  apply (Cardinal.mk_iUnion_le (fun n : ULift.{1} ℕ => f n.down)).trans_lt
  have hmk : #(ULift.{1} ℕ) = ℵ₀ := by simp
  refine Cardinal.mul_lt_of_lt hinf (hmk.symm ▸ ha0) ?_
  have hsucc : A2 = Order.succ (Cardinal.lift.{1, 0} (ℵ_ (1 : Ordinal.{0}))) := by
    dsimp [A2]
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, ← Cardinal.succ_aleph, Cardinal.lift_succ]
  change ⨆ i : ULift.{1} ℕ, #(f i.down) < A2
  rw [hsucc]
  exact (ciSup_le fun n => Order.le_of_lt_succ (hsucc ▸ hfn n.down)).trans_lt (Order.lt_succ _)

def Reflect1 (b t : O) : Prop :=
  E b ∧ ∀ u < t, Hull1 b u → ∀ x < b, ∃ c, x < c ∧ ∃ _ : c < b, Reflect1 c u
termination_by b

theorem Reflect1.e {b t : O} (r : Reflect1 b t) : E b := by rw [Reflect1] at r; exact r.1

theorem Reflect1.down {b t u : O} (r : Reflect1 b t) (h : u ≤ t) : Reflect1 b u := by
  rw [Reflect1] at r ⊢; exact ⟨r.1, fun _ k => r.2 _ (k.trans_le h)⟩

theorem Reflect1.sub {b t u x : O} (r : Reflect1 b t) (h : u < t) (c : Hull1 b u) (l : x < b) :
    ∃ c', x < c' ∧ c' < b ∧ Reflect1 c' u := by
  rw [Reflect1] at r; obtain ⟨c', m, n, g⟩ := r.2 u h c x l; exact ⟨c', m, n, g⟩

private theorem existsCap1 (t x : O) (l : x < Ω₂) : ∃ b, x < b ∧ b < Ω₂ ∧ Reflect1 b t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω₂) : ∃ z : Set.Iio Ω₂, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, Hull1 y.val u → ∃ c, y.val < c ∧ c < z.val ∧ Reflect1 c u := by
      let s : Set O := {u : O | Hull1 y.val u ∧ u < t}
      have hs : #s < Cardinal.lift.{1, 0} (ℵ_ (2 : Ordinal.{0})) :=
        (Cardinal.mk_le_mk_of_subset (show s ⊆ {u : O | Hull1 y.val u} from fun _ d => d.1)).trans_lt
          (card_hull1_lt_aleph2 y.2)
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω₂ := iSup_lt_omega2 hs fun u => omega2Succ (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omega2Succ (omega2Pow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      have hbdd : BddAbove (Set.range fun k : s => f k + 1) :=
        ⟨Ω₂, Set.forall_mem_range.mpr fun k => (omega2Succ (hf k).2.1).le⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((le_ciSup hbdd j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ (2 : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat, ← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
    refine ⟨_, low 0, iSup_lt_omega2 hnat (fun n => (seq n).2), ?_⟩
    rw [Reflect1]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupport1 m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

noncomputable def psi1 (t x : O) : O := sInf {b | x < b ∧ Reflect1 b t}

theorem psi1Spec (t : O) {x : O} (l : x < Ω₂) :
    x < psi1 t x ∧ psi1 t x < Ω₂ ∧ Reflect1 (psi1 t x) t := by
  obtain ⟨b, h, k, r⟩ := existsCap1 t x l
  have m : b ∈ {b | x < b ∧ Reflect1 b t} := ⟨h, r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1, (csInf_le (OrderBot.bddBelow _) m).trans_lt k, d.2⟩

theorem psi1_le {t x b : O} (h : x < b) (r : Reflect1 b t) : psi1 t x ≤ b :=
  csInf_le (OrderBot.bddBelow _) ⟨h, r⟩

theorem psi1_mono_left {t u x : O} (h : t ≤ u) (lx : x < Ω₂) : psi1 t x ≤ psi1 u x :=
  psi1_le (psi1Spec u lx).1 ((psi1Spec u lx).2.2.down h)

theorem psi1_mono_right {t x y : O} (h : x ≤ y) (ly : y < Ω₂) : psi1 t x ≤ psi1 t y :=
  psi1_le (h.trans_lt (psi1Spec t ly).1) (psi1Spec t ly).2.2

theorem psi1_lt_of_hull1 {u t x : O} (hut : u < t) (lx : x < Ω₂)
    (hu : Hull1 (psi1 t x) u) : psi1 u x < psi1 t x := by
  have hs := psi1Spec t lx
  obtain ⟨c, hxc, hcb, hrc⟩ := hs.2.2.sub hut hu hs.1
  exact (psi1_le hxc hrc).trans_lt hcb

/-! ### Section 2: Level-0 Collapsing Function `psi0` at `Ω₁ = ω₁` -/

inductive Hull0 (a : O) : O → Prop
  | old {x : O} : x < a → Hull0 a x
  | om1 : Hull0 a Ω₁
  | om2 : Hull0 a Ω₂
  | b1 {i : O} : i < a → Hull0 a (band i)
  | add {x y : O} : Hull0 a x → Hull0 a y → Hull0 a (x + y)
  | exp {x : O} : Hull0 a x → Hull0 a (ω ^ x)
  | b2 {δ : O} : Hull0 a δ → Hull0 a (band2 δ)
  | p1 {γ r : O} : Hull0 a γ → Hull0 a r → Hull0 a (psi1 γ r)

theorem Hull0.up {a b t : O} (d : Hull0 a t) (h : a ≤ b) : Hull0 b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | om1 => exact .om1
  | om2 => exact .om2
  | b1 l => exact .b1 (l.trans_le h)
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | b2 _ r => exact .b2 r
  | p1 _ _ r s => exact .p1 r s

theorem Hull0.of_o13 {a t : O} (d : O13Gain2.Hull a t) : Hull0 a t := by
  induction d with
  | old l => exact .old l
  | top => exact .om1
  | new l => exact .b1 l
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r

private theorem finiteSupport0 {f : ℕ → O} (m : Monotone f) {t : O} (d : Hull0 (⨆ n, f n) t) :
    ∃ n, Hull0 (f n) t := by
  induction d with
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | om1 => exact ⟨0, .om1⟩
  | om2 => exact ⟨0, .om2⟩
  | b1 l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .b1 k⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .add (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .exp hj⟩
  | b2 _ r => obtain ⟨j, hj⟩ := r; exact ⟨j, .b2 hj⟩
  | p1 _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    exact ⟨max j k, .p1 (hj.up (m (le_max_left ..))) (hk.up (m (le_max_right ..)))⟩

private theorem smallHull0 {a : O} (h : a < Ω₁) : Set.Countable {t | Hull0 a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (s : Set O) :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ band2 '' s ∪ Set.image2 psi1 s s
  let f (n : ℕ) := step^[n] (Set.Iio a ∪ {Ω₁} ∪ {Ω₂} ∪ band '' Set.Iio a)
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl (Or.inl l)))
  have d (n) : (f n).Countable := by
    induction n with
    | zero =>
      exact (((c.union (Set.countable_singleton _)).union (Set.countable_singleton _)).union
        (c.image _))
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union (ih.image _)).union
        (ih.image2 ih _)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change Hull0 a z at hz
  induction hz with
  | old l => exact ⟨0, Or.inl (Or.inl (Or.inl l))⟩
  | om1 => exact ⟨0, Or.inl (Or.inl (Or.inr rfl))⟩
  | om2 => exact ⟨0, Or.inl (Or.inr rfl)⟩
  | b1 l => exact ⟨0, Or.inr ⟨_, l, rfl⟩⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩)))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩))
  | b2 _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  | p1 _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩

def Reflect0 (a t : O) : Prop :=
  E a ∧ ∀ u < t, Hull0 a u → ∀ x < a, ∃ b, x < b ∧ ∃ _ : b < a, Reflect0 b u
termination_by a

theorem Reflect0.e {a t : O} (r : Reflect0 a t) : E a := by rw [Reflect0] at r; exact r.1

theorem Reflect0.down {a t u : O} (r : Reflect0 a t) (h : u ≤ t) : Reflect0 a u := by
  rw [Reflect0] at r ⊢; exact ⟨r.1, fun _ k => r.2 _ (k.trans_le h)⟩

theorem Reflect0.sub {a t u x : O} (r : Reflect0 a t) (h : u < t) (c : Hull0 a u) (l : x < a) :
    ∃ b, x < b ∧ b < a ∧ Reflect0 b u := by
  rw [Reflect0] at r; obtain ⟨b, m, n, g⟩ := r.2 u h c x l; exact ⟨b, m, n, g⟩

theorem Reflect0.to_o13 {a t : O} (r : Reflect0 a t) : O13Gain2.Reflect a t := by
  induction a using WellFoundedLT.induction generalizing t with
  | ind a ih =>
    rw [O13Gain2.Reflect]
    refine ⟨r.e, fun u hu hc x hx => ?_⟩
    obtain ⟨b, hxb, hba, hrb⟩ := r.sub hu (.of_o13 hc) hx
    exact ⟨b, hxb, hba, ih b hba hrb⟩

private theorem existsCap0 (t x : O) (l : x < Ω₁) : ∃ a, x < a ∧ a < Ω₁ ∧ Reflect0 a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω₁) : ∃ z : Set.Iio Ω₁, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, Hull0 y.val u → ∃ b, y.val < b ∧ b < z.val ∧ Reflect0 b u := by
      let s := {u | Hull0 y.val u ∧ u < t}
      haveI : Countable s := ((smallHull0 y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω₁ := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaSucc (omegaPow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k + 1) j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_, low 0, Ordinal.iSup_lt_omega_one (fun n => (seq n).2), ?_⟩
    rw [Reflect0]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupport0 m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

noncomputable def psi0 (t x : O) : O := sInf {a | x < a ∧ Reflect0 a t}

theorem psi0Spec (t : O) {x : O} (l : x < Ω₁) :
    x < psi0 t x ∧ psi0 t x < Ω₁ ∧ Reflect0 (psi0 t x) t := by
  obtain ⟨a, h, k, r⟩ := existsCap0 t x l
  have m : a ∈ {a | x < a ∧ Reflect0 a t} := ⟨h, r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1, (csInf_le (OrderBot.bddBelow _) m).trans_lt k, d.2⟩

theorem psi0_le {t x a : O} (h : x < a) (r : Reflect0 a t) : psi0 t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) ⟨h, r⟩

theorem psi0_mono_left {t u x : O} (h : t ≤ u) (lx : x < Ω₁) : psi0 t x ≤ psi0 u x :=
  psi0_le (psi0Spec u lx).1 ((psi0Spec u lx).2.2.down h)

theorem psi0_lt_of_hull0 {u t x : O} (hut : u < t) (lx : x < Ω₁)
    (hu : Hull0 (psi0 t x) u) : psi0 u x < psi0 t x := by
  have hs := psi0Spec t lx
  obtain ⟨b, hxb, hba, hrb⟩ := hs.2.2.sub hut hu hs.1
  exact (psi0_le hxb hrb).trans_lt hba

theorem o13_psi_le_psi0 (t : O) {x : O} (lx : x < Ω₁) : O13Gain2.psi t x ≤ psi0 t x := by
  have hs := psi0Spec t lx
  exact csInf_le (OrderBot.bddBelow _) ⟨hs.1, hs.2.2.to_o13⟩

/-! ### Section 3: Level-0 Cap Semantics (`All0`, `runCap0`) -/

abbrev Paid0 (p t : O) := Hull0 (p + 1) t
abbrev Test0 (α : Type) := O → O → α → Prop

structure Cap0 (α : Type) where
  sees : View α
  same : ∀ x v, sees x v (fun _ => v)
  ok : Test0 α
  up : ∀ {p q t v}, p ≤ q → ok p t v → ok q t v
  more : ∀ {p t w v}, t ≤ w → ok p t v → ok p w v
  join : ∀ {p t v}, (∀ x, ht x < Ω₁ → ∃ w, sees x v w ∧ ∀ n, ok (max p (ht x)) t (w n)) → ok p t v

def Safe0 : Test0 F := fun p t g => ∀ ⦃a⦄, a < Ω₁ → p < a → Reflect0 a t →
  ∀ x, ht x < a → ht (g x) ≤ a

def floorCap0 : Cap0 F where
  sees x g w := ht (g x) ≤ ⨆ n, ht (w n x)
  same _ _ := Ordinal.le_iSup _ 0
  ok := Safe0
  up l h := fun _ k j => h k (l.trans_lt j)
  more l h := fun _ k j b => h k j (b.down l)
  join := by
    intro p t g sub a k pa b x l
    obtain ⟨w, r, h⟩ := sub x (l.trans k)
    exact r.trans (Ordinal.iSup_le fun n => h n k (max_lt pa l) b x l)

def Apply0 (A : Cap0 α) (op : α → β → α) : Test0 β := fun p t b =>
  ∀ ⦃q v g⦄, p ≤ q → Paid0 q v → A.ok q v g → A.ok q (v + ω ^ t) (op g b)

def promote0 (A : Cap0 α) (op : α → β → α) (r : View β) (re : ∀ x v, r x v (fun _ => v))
    (mo : ∀ {x v w}, r x v w → ∀ g, A.sees x (op g v) (fun n => op g (w n))) : Cap0 β where
  sees := r
  same := re
  ok := Apply0 A op
  up := by intro p q t v pq d j u g l; exact d (pq.trans l)
  more := by
    intro p t w v l d q u g pq f h
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l)) (d pq f h)
  join := by
    intro p t v sub q u g pq f h
    apply A.join; intro x l
    obtain ⟨w, rw, d⟩ := sub x l
    exact ⟨_, mo rw g, fun n => d n (max_le_max pq le_rfl)
      (f.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) h)⟩

def stems0 : Cap0 B := promote0 floorCap0 (fun g b => b g)
  (fun x b w => ∀ g, floorCap0.sees x (b g) (fun n => w n g))
  (fun x b g => floorCap0.same x (b g)) (fun h => h)

private theorem fanCopy0 {x v w} (h : Fan x v w) (b : B) :
    stems0.sees x (copy b v) (fun n => copy b (w n)) := by
  induction h with
  | same => exact stems0.same x _
  | lim w => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_3, ht]
  | ask _ ih => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_4]; exact ih g

private theorem fanReq0 {x v w} (h : Fan x v w) (u : D) :
    Fan x (request u v) (fun n => request u (w n)) := by
  induction h with
  | same => exact .same _
  | lim w => rw [request.eq_3]; exact .lim _
  | ask _ ih => rw [request.eq_4]; exact .ask ih

def levels0 : ℕ → {A : Cap0 D // A.sees = Fan}
  | 0 => ⟨promote0 stems0 copy Fan (fun _ => Fan.same) fanCopy0, rfl⟩
  | n + 1 => ⟨promote0 (levels0 n).1 request Fan (fun _ => Fan.same)
      (by rw [(levels0 n).2]; exact fanReq0), rfl⟩

abbrev dialog0 (n : ℕ) := (levels0 n).1

theorem fan0 (n : ℕ) : (dialog0 n).sees = Fan := (levels0 n).2

private theorem repeatCap0 (A : Cap0 α) (f : α → α) {p t w : O} {g} (c : Paid0 p t) (d : A.ok p t g)
    (u : Paid0 p w) (step : ∀ {v h}, Paid0 p v → A.ok p v h → A.ok p (v + ω ^ w) (f h)) (n : ℕ) :
    A.ok p (t + ω ^ (w + 1)) (f^[n] g) := by
  have h : Paid0 p (t + ω ^ w * (n : O)) ∧ A.ok p (t + ω ^ w * (n : O)) (f^[n] g) := by
    induction n with
    | zero => simpa using And.intro c d
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
      exact ⟨.add ih.1 (.exp u), step ih.1 ih.2⟩
  rw [opow_add_one]
  exact A.more (add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 n).le _)) h.2

private theorem rise0 (A : Cap0 α) (op : α → β → α) {p t : O} {b c : β} (u : Paid0 p t)
    (d : Apply0 A op p t b) (sel : ∀ x g, A.sees x (op g c) (dy (fun v => op v b) g)) :
    Apply0 A op p (t + 1) c := by
  intro q v g pq f h
  apply A.join; intro x _
  exact ⟨_, sel x g, fun n => A.up (le_max_left ..) (repeatCap0 A _ f h
    (u.up (add_le_add pq le_rfl)) (fun j r => d pq j r) (2 ^ n))⟩

structure Nodes0 (A : Cap0 α) (op : α → S → α) : Prop where
  lim : ∀ x g v, A.sees x (op g (.lim v)) (fun n => op g (v n))
  suc : ∀ x g y, A.sees x (op g (.s y)) (dy (fun u => op u y) g)
  zero : ∀ {p t g}, Paid0 p t → A.ok p t g → A.ok p (t + 1) (op g .z)

private theorem indexed0 {A : Cap0 α} {op : α → S → α} (m : Nodes0 A op) {p t : O} {y : S}
    (l : ht y ≤ p) {g : α} (c : Paid0 p t) (d : A.ok p t g) : A.ok p (t + ω ^ ht y) (op g y) := by
  induction y generalizing t g with
  | z => rw [ht, opow_zero]; exact m.zero c d
  | s y ih =>
    have j : ht y ≤ p := (lt_add_one _).le.trans l
    rw [ht]; apply A.join; intro x _
    exact ⟨_, m.suc x g y, fun n => A.up (le_max_left ..) (repeatCap0 A _ c d
      (.old (j.trans_lt (lt_add_one _))) (fun f r => ih j f r) (2 ^ n))⟩
  | lim v ih =>
    apply A.join; intro x _
    refine ⟨_, m.lim x g v, fun n => A.up (le_max_left ..) ?_⟩
    have j : ht (v n) ≤ ht (.lim v) := Ordinal.le_iSup (fun i => ht (v i)) n
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone j)) (ih n (j.trans l) c d)

private theorem diagonal0 {A : Cap0 α} {op : α → S → α} (m : Nodes0 A op) {p t : O} {g v : α}
    (c : Paid0 p t) (d : A.ok p t g) (sel : ∀ x, A.sees x v (fun _ => op g x)) :
    A.ok p (t + ω ^ Ω₁) v := by
  apply A.join; intro x l
  exact ⟨_, sel x, fun _ => A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l.le))
    (indexed0 m (le_max_right ..) (c.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) d))⟩

private theorem forests0 : Nodes0 floorCap0 forest := by
  constructor
  · intro x g v; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_3, ht]
  · intro x g y; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_2, ht]
  intro p t g c d a k pa r x xa
  have l (j : ℕ) : ht (g^[j] x) < a := by
    induction j with
    | zero => exact xa
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨b, h, ba, s⟩ := r.sub (lt_add_one _) (c.up (add_one_le_of_lt pa)) (max_lt pa ih)
      exact (d (ba.trans k) ((le_max_left ..).trans_lt h) s _ ((le_max_right ..).trans_lt h)).trans_lt ba
  rw [forest, ht]; exact Ordinal.iSup_le fun n => (l (2 ^ n)).le

private theorem bodies0 : Nodes0 stems0 body := by
  constructor
  · intro x b v g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_3, ht]
  · intro x b y g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_2, ht]
  intro p t b c d
  exact rise0 floorCap0 (fun g (b : B) => b g) c d (fun x g => by
    change ht _ ≤ ⨆ n, ht _; rw [body.eq_1, ht])

private theorem hanging0 (k : ℕ) : Nodes0 (dialog0 k) hang := by
  constructor
  · rw [fan0]; intro x u v; rw [hang.eq_3]; exact .lim _
  · rw [fan0]; intro x u y; rw [hang.eq_2]; exact .lim _
  intro p t u c d
  rw [hang]
  cases k with
  | zero => exact rise0 stems0 copy c d (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2, ht])
  | succ k => exact rise0 (dialog0 k) request c d (fun x v => by
      rw [fan0, request.eq_2]; exact .lim _)

theorem deltaCap0 : stems0.ok 0 Ω₁ delta := by
  intro p v g _ t d; exact diagonal0 forests0 t d (fun x => floorCap0.same x (forest g x))

theorem origin0 (k : ℕ) : (dialog0 k).ok 0 Ω₁ D.z := by
  cases k with
  | zero =>
    intro p t b _ c d
    apply diagonal0 bodies0 c d
    intro x g; change ht _ ≤ ⨆ n, ht _; rw [copy]; exact Ordinal.le_iSup _ 0
  | succ k =>
    intro p t u _ c d
    apply diagonal0 (hanging0 k) c d
    intro x; rw [fan0, request]; exact .ask (.same _)

theorem kCap0 : Safe0 0 kBill K := by
  have baseCap : Safe0 0 Ω₁ base := by
    intro a _ _ r x l; rw [base, O12Gain2.nodeEq]; exact (plus r.e l (pow r.e l)).le
  have z : (dialog0 0).ok 0 (Ω₁ + ω ^ Ω₁) (.ask (hang .z)) := by
    apply diagonal0 (hanging0 0) .om1 (origin0 0)
    intro x; rw [fan0]; exact .ask (.same _)
  have h := z (q := 0) le_rfl .om1 deltaCap0
  have r := h (q := 0) le_rfl .om1 baseCap
  intro a e pa b x l
  have j := r e pa b x l
  rw [copy.eq_4] at j; exact j

abbrev All0 (p t : O) (u : D) := ∀ k, (dialog0 k).ok p t u

theorem all0_succ {p t : O} {v : D} (c : Paid0 p t) (d : All0 p t v) : All0 p (t + 1) (.s v) := by
  intro k
  cases k with
  | zero =>
    exact rise0 stems0 copy c (d 0) (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2, ht])
  | succ k =>
    exact rise0 (dialog0 k) request c (d (k + 1)) (fun x u => by
      rw [fan0, request.eq_2]; exact .lim _)

theorem runCap0 {p t : O} {u : D} (d : All0 p t u) :
    Safe0 p (bill kBill (bill Ω₁ t)) (O12Gain2.run u) := by
  have r : Apply0 stems0 copy p t u := d 0
  have h := r le_rfl .om1 (stems0.up zero_le deltaCap0)
  exact h le_rfl (.add .om1 (.exp (.add .om1 (.exp (.add .om1 (.exp .om1))))))
    (floorCap0.up zero_le kCap0)

/-! ### Section 4: Structural `BoundD` Predicate and `BoundD → All0` -/

inductive BoundD : O → O → D → Prop
  | z {p α : O} : Ω₁ ≤ α → BoundD p α .z
  | s {p α β : O} {v : D} : β < α → Paid0 p β → BoundD p β v → BoundD p α (.s v)
  | lim {p α : O} {f : ℕ → D} : (∀ n, BoundD p α (f n)) → BoundD p α (.lim f)
  | ask {p α : O} {f : S → D} :
      (∀ x : S, ht x < Ω₁ → BoundD (max p (ht x)) α (f x)) → BoundD p α (.ask f)
  | up {p q α : O} {v : D} : p ≤ q → BoundD p α v → BoundD q α v
  | more {p α β : O} {v : D} : α ≤ β → BoundD p α v → BoundD p β v

theorem boundD_to_all0 {p α : O} {d : D} (h : BoundD p α d) : All0 p α d := by
  induction h with
  | z hα =>
    intro k
    exact (dialog0 k).more hα ((dialog0 k).up zero_le (origin0 k))
  | s hβα hp _ ih =>
    intro k
    exact (dialog0 k).more (Order.add_one_le_of_lt hβα) (all0_succ hp ih k)
  | lim _ ih =>
    intro k
    apply (dialog0 k).join; intro x _
    refine ⟨_, ?_, fun n => (dialog0 k).up (le_max_left ..) (ih n k)⟩
    rw [fan0]; exact .lim _
  | @ask _ _ f _ ih =>
    intro k
    apply (dialog0 k).join; intro x hx
    refine ⟨fun _ => f x, ?_, fun _ => ih x hx k⟩
    rw [fan0]; exact .ask (.same _)
  | up hpq _ ih =>
    intro k
    exact (dialog0 k).up hpq (ih k)
  | more hαβ _ ih =>
    intro k
    exact (dialog0 k).more hαβ (ih k)

private theorem paid0_add_opow_mul_nat {p α γ : O} (hα : Paid0 p α) (hγ : Paid0 p γ) (n : ℕ) :
    Paid0 p (α + ω ^ γ * (n : O)) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hγ)

private theorem paid1_add_opow_mul_nat {r α γ : O} (hα : Hull1 (r + 1) α) (hγ : Hull1 (r + 1) γ)
    (n : ℕ) : Hull1 (r + 1) (α + ω ^ γ * (n : O)) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hγ)

theorem boundD_hang {p α : O} {u : D} {y : S} (hα : Paid0 p α) (hu : BoundD p α u)
    (hy : ht y ≤ p) : BoundD p (α + ω ^ ht y) (hang u y) := by
  induction y generalizing α u with
  | z =>
    rw [ht, opow_zero, hang]
    exact .s (lt_add_one α) hα hu
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    rw [hang]
    apply BoundD.lim; intro n
    have hiter : ∀ k : ℕ, BoundD p (α + ω ^ ht y * (k : O)) ((fun w => hang w y)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paid0_add_opow_mul_nat hα (.old (hy'.trans_lt (lt_add_one _))) k) ihk hy'
    refine .more ?_ (hiter (2 ^ n))
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    rw [hang]
    apply BoundD.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn))
      (ih n hα hu (hn.trans hy))

theorem boundD_request {p q α β : O} {u d : D} (hpq : p ≤ q) (hα : Paid0 q α) (hu : BoundD q α u)
    (hd : BoundD p β d) : BoundD q (α + ω ^ β) (request u d) := by
  induction hd generalizing q α u with
  | z hβ =>
    rw [request]
    apply BoundD.ask; intro x hx
    have h1 := boundD_hang (hα.up (add_le_add (le_max_left q (ht x)) le_rfl))
      (.up (le_max_left q (ht x)) hu) (le_max_right q (ht x))
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ))) h1
  | @s p' β' γ v hγβ hγ0 hv ih =>
    rw [request]
    apply BoundD.lim; intro n
    have hγq : Paid0 q γ := hγ0.up (add_le_add hpq le_rfl)
    have hiter : ∀ k : ℕ, BoundD q (α + ω ^ γ * (k : O)) ((fun a => request a v)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih hpq (paid0_add_opow_mul_nat hα hγq k) ihk
    refine .more ?_ (hiter (2 ^ n))
    have hle : ω ^ γ * (2 ^ n : ℕ) ≤ ω ^ β' :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω γ).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hγβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    rw [request]
    exact .lim fun n => ih n hpq hα hu
  | ask _ ih =>
    rw [request]
    apply BoundD.ask; intro x hx
    exact ih x hx (max_le_max hpq le_rfl)
      (hα.up (add_le_add (le_max_left q (ht x)) le_rfl)) (.up (le_max_left q (ht x)) hu)
  | up hp _ ih =>
    exact ih (hp.trans hpq) hα hu
  | more hβ _ ih =>
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ)) (ih hpq hα hu)

theorem boundD_seed {p α : O} {v : D} (hα : Paid0 p α) (hv : BoundD p α v) :
    BoundD p (α + ω ^ α) (seed v) := by
  unfold seed; rw [send]
  apply BoundD.ask; intro x _
  exact .up (le_max_left p (ht x)) (boundD_request le_rfl hα hv hv)

/-! ### Section 5: Higher-Order Upper Bounds `BoundU`, `BoundC`, and Calibration of `inner` -/

abbrev Paid1 (r t : O) := Hull1 (r + 1) t

def BoundU (p r t : O) (u : U) : Prop :=
  ∀ ⦃q r' γ : O⦄ ⦃v : D⦄,
    p ≤ q → r ≤ r' → r' < Ω₂ →
    Paid0 q r' → Paid0 q γ → Paid1 r' γ →
    BoundD q (psi1 γ r') v →
    BoundD q (psi1 (γ + ω ^ t) r') (u v)

theorem BoundU.mono {p₁ p₂ r₁ r₂ t₁ t₂ : O} {u : U}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (ht : t₁ ≤ t₂) (hu : BoundU p₁ r₁ t₁ u) :
    BoundU p₂ r₂ t₂ u := by
  intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
  exact .more
    (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ht)) hr2)
    (hu (hp.trans hpq) (hr.trans hrr) hr2 h0r h0γ h1γ hv)

theorem boundU_seed : BoundU 0 Ω₁ 0 seed := by
  intro q r' γ v _ _ hr2 h0r h0γ h1γ hv
  have hs := psi1Spec (γ + 1) hr2
  have hlt : psi1 γ r' < psi1 (γ + 1) r' :=
    psi1_lt_of_hull1 (lt_add_one γ) hr2 (h1γ.up (Order.add_one_le_of_lt hs.1))
  have hbound : psi1 γ r' + ω ^ psi1 γ r' ≤ psi1 (γ + 1) r' :=
    (plus hs.2.2.e hlt (pow hs.2.2.e hlt)).le
  rw [opow_zero]
  exact .more hbound (boundD_seed (.p1 h0γ h0r) hv)

theorem boundU_wood {p r t : O} {u : U} {y : S}
    (hr : Ω₁ ≤ r) (ht0 : Paid0 p t) (ht1 : Paid1 r t) (hu : BoundU p r t u) (hy : ht y ≤ p) :
    BoundU p r (t + ω ^ ht y) (wood u y) := by
  induction y generalizing t u with
  | z =>
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [ht, opow_zero, wood]
    apply BoundD.lim; intro n
    have hiter : ∀ k : ℕ,
        BoundD q (psi1 (γ + ω ^ t * (k : O)) r') (u^[k] v) := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact hu hpq hrr hr2 h0r
          (paid0_add_opow_mul_nat h0γ (ht0.up (add_le_add hpq le_rfl)) k)
          (paid1_add_opow_mul_nat h1γ (ht1.up (add_le_add hrr le_rfl)) k)
          ihk
    refine .more (psi1_mono_left ?_ hr2) (hiter (2 ^ n))
    rw [opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hy0 : Paid0 p (ht y) := .old (hy'.trans_lt (lt_add_one _))
    have hy1 : Paid1 r (ht y) := .old (((htSmall y).le.trans hr).trans_lt (lt_add_one _))
    have hiter : ∀ k : ℕ,
        BoundU p r (t + ω ^ ht y * (k : O)) ((fun a => wood a y)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paid0_add_opow_mul_nat ht0 hy0 k) (paid1_add_opow_mul_nat ht1 hy1 k) ihk hy'
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [wood]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_)) hr2)
      hstep
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [wood]
    apply BoundD.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    have hstep := ih n ht0 ht1 hu (hn.trans hy) hpq hrr hr2 h0r h0γ h1γ hv
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn)))) hr2) hstep

theorem boundU_query {p p' r t β : O} {u : U} {d : D}
    (hr : Ω₁ ≤ r) (hp' : p' ≤ p) (ht0 : Paid0 p t) (ht1 : Paid1 r t)
    (hu : BoundU p r t u) (hd : BoundD p' β d) :
    BoundU p (max r β) (t + ω ^ β) (query u d) := by
  induction hd generalizing p r t u with
  | z hβ =>
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [query]
    apply BoundD.ask; intro x hx
    have hwx := boundU_wood hr
      (ht0.up (add_le_add (hpq.trans (le_max_left q (ht x))) le_rfl))
      ht1
      (hu.mono (hpq.trans (le_max_left q (ht x))) le_rfl le_rfl)
      (le_max_right q (ht x))
    have hstep := hwx le_rfl ((le_max_left r _).trans hrr) hr2
      (h0r.up (add_le_add (le_max_left q (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q (ht x)) hv)
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ))))) hr2) hstep
  | @s p₁ β₁ δ v₁ hδβ hδ0 hv₁ ih =>
    have hδp : Paid0 p δ := hδ0.up (add_le_add hp' le_rfl)
    have hδ1 : Paid1 (max r β₁) δ := .old (hδβ.trans_le ((le_max_right r β₁).trans (lt_add_one _).le))
    have ht1' : Paid1 (max r β₁) t := ht1.up (add_le_add (le_max_left r β₁) le_rfl)
    have hr' : Ω₁ ≤ max r β₁ := hr.trans (le_max_left r β₁)
    have hiter : ∀ k : ℕ,
        BoundU p (max r β₁) (t + ω ^ δ * (k : O)) ((fun a => query a v₁)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu.mono le_rfl (le_max_left r β₁) le_rfl
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        have hstep := ih hr' hp'
          (paid0_add_opow_mul_nat ht0 hδp k)
          (paid1_add_opow_mul_nat ht1' hδ1 k) ihk
        have hmax : max (max r β₁) δ = max r β₁ :=
          max_eq_left (hδβ.le.trans (le_max_right r β₁))
        rwa [hmax] at hstep
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [query]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_)) hr2)
      hstep
    have hle : ω ^ δ * (2 ^ n : ℕ) ≤ ω ^ β₁ :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω δ).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hδβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [query]
    exact .lim fun n => ih n hr hp' ht0 ht1 hu hpq hrr hr2 h0r h0γ h1γ hv
  | ask _ ih =>
    intro q r' γ v hpq hrr hr2 h0r h0γ h1γ hv
    rw [query]
    apply BoundD.ask; intro x hx
    exact ih x hx hr (max_le_max (hp'.trans hpq) le_rfl)
      (ht0.up (add_le_add (hpq.trans (le_max_left q (ht x))) le_rfl))
      ht1
      (hu.mono (hpq.trans (le_max_left q (ht x))) le_rfl le_rfl)
      le_rfl hrr hr2
      (h0r.up (add_le_add (le_max_left q (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q (ht x)) hv)
  | up hp _ ih =>
    exact ih hr (hp.trans hp') ht0 ht1 hu
  | more hβ _ ih =>
    exact (ih hr hp' ht0 ht1 hu).mono le_rfl (max_le_max le_rfl hβ)
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ))

def BoundC (p r0 s : O) (c : C) : Prop :=
  ∀ ⦃q r δ : O⦄ ⦃u : U⦄,
    p ≤ q → r0 ≤ r → r < Ω₂ →
    Paid0 q r → Paid0 q δ → Paid1 r δ →
    BoundU q r (band2 δ) u →
    BoundU q r (band2 (δ + ω ^ s)) (c u)

theorem BoundC.mono {p₁ p₂ r₁ r₂ s₁ s₂ : O} {c : C}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (hc : BoundC p₁ r₁ s₁ c) :
    BoundC p₂ r₂ s₂ c := by
  intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu
  exact (hc (hp.trans hpq) (hr.trans hrr) hr2 h0r h0δ h1δ hu).mono le_rfl le_rfl
    (band2Normal.monotone (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hs)))

theorem boundC_mu : BoundC 0 Ω₁ 0 mu := by
  intro q r δ u _ hrΩ _ _ h0δ h1δ hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  rw [opow_zero]
  unfold mu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hq := boundU_query (hrΩ.trans hrr) le_rfl
    (.b2 (h0δ.up (add_le_add hqq le_rfl)))
    (.b2 (h1δ.up (add_le_add hrr le_rfl)))
    (hu.mono hqq hrr le_rfl) hv
  have hmax : max r' β = β := max_eq_right hr'β.le
  rw [hmax] at hq
  have hstep := hq le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  -- Absorb `band2 δ + ω ^ β < band2 (δ + 1)` and drop `β` back to `r'` via `psi1_le`.
  let target := γ + ω ^ band2 (δ + 1)
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  have hbd_lt : band2 δ + ω ^ β < band2 (δ + 1) := by
    have h1 : band2 δ < band2 (δ + 1) := band2Normal.strictMono (lt_add_one δ)
    have h2 : ω ^ β < band2 (δ + 1) :=
      (omega2Pow hβ2).trans_le (band2High (δ + 1))
    exact plus (band2E (δ + 1)) h1 h2
  have hprice_le : γ + ω ^ (band2 δ + ω ^ β) ≤ target :=
    add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hbd_lt.le)
  have hpsi_le : psi1 (γ + ω ^ (band2 δ + ω ^ β)) β ≤ psi1 target r' :=
    psi1_le hβ_lt_b (htspec.2.2.down hprice_le)
  exact .more hpsi_le hstep

theorem boundC_bark {p r0 s : O} {c : C} {y : S}
    (hr : Ω₁ ≤ r0) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s) (hc : BoundC p r0 s c) (hy : ht y ≤ p) :
    BoundC p r0 (s + ω ^ ht y) (bark c y) := by
  induction y generalizing s c with
  | z =>
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu
    have hiter : ∀ k : ℕ,
        BoundU q r (band2 (δ + ω ^ s * (k : O))) (c^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact hc hpq hrr hr2 h0r
          (paid0_add_opow_mul_nat h0δ (hs0.up (add_le_add hpq le_rfl)) k)
          (paid1_add_opow_mul_nat h1δ (hs1.up (add_le_add hrr le_rfl)) k)
          ihk
    intro q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [ht, opow_zero, bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (band2Normal.monotone ?_))) hr2') hstep
    rw [opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hy0 : Paid0 p (ht y) := .old (hy'.trans_lt (lt_add_one _))
    have hy1 : Paid1 r0 (ht y) := .old (((htSmall y).le.trans hr).trans_lt (lt_add_one _))
    have hiter : ∀ k : ℕ,
        BoundC p r0 (s + ω ^ ht y * (k : O)) ((fun a => bark a y)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paid0_add_opow_mul_nat hs0 hy0 k) (paid1_add_opow_mul_nat hs1 hy1 k) ihk hy'
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0δ h1δ hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (band2Normal.monotone (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_))))) hr2')
      hstep
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    have hstep := ih n hs0 hs1 hc (hn.trans hy) hpq hrr hr2 h0r h0δ h1δ hu hqq hrr' hr2' h0r' h0γ h1γ hv
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (band2Normal.monotone (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn))))))) hr2') hstep

theorem boundC_queryB {p p' r0 s β : O} {c : C} {d : D}
    (hr : Ω₁ ≤ r0) (hp' : p' ≤ p) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s)
    (hc : BoundC p r0 s c) (hd : BoundD p' β d) :
    BoundC p (max r0 β) (s + ω ^ β) (queryB c d) := by
  induction hd generalizing p r0 s c with
  | z hβ =>
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    have hbx := boundC_bark hr
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      (le_max_right q' (ht x))
    have hstep := hbx le_rfl ((le_max_left r0 _).trans hrr) hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0δ.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1δ
      (hu.mono (hqq.trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr' hr2'
      (h0r'.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q' (ht x)) hv)
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (band2Normal.monotone (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ)))))))) hr2')
      hstep
  | @s p₁ β₁ η v₁ hηβ hη0 hv₁ ih =>
    have hηp : Paid0 p η := hη0.up (add_le_add hp' le_rfl)
    have hη1 : Paid1 (max r0 β₁) η := .old (hηβ.trans_le ((le_max_right r0 β₁).trans (lt_add_one _).le))
    have hs1' : Paid1 (max r0 β₁) s := hs1.up (add_le_add (le_max_left r0 β₁) le_rfl)
    have hr' : Ω₁ ≤ max r0 β₁ := hr.trans (le_max_left r0 β₁)
    have hiter : ∀ k : ℕ,
        BoundC p (max r0 β₁) (s + ω ^ η * (k : O)) ((fun a => queryB a v₁)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc.mono le_rfl (le_max_left r0 β₁) le_rfl
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        have hstep := ih hr' hp'
          (paid0_add_opow_mul_nat hs0 hηp k)
          (paid1_add_opow_mul_nat hs1' hη1 k) ihk
        have hmax : max (max r0 β₁) η = max r0 β₁ :=
          max_eq_left (hηβ.le.trans (le_max_right r0 β₁))
        rwa [hmax] at hstep
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0δ h1δ hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (band2Normal.monotone (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_))))) hr2')
      hstep
    have hle : ω ^ η * (2 ^ n : ℕ) ≤ ω ^ β₁ :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω η).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hηβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    exact .lim fun n => ih n hr hp' hs0 hs1 hc hpq hrr hr2 h0r h0δ h1δ hu hqq hrr' hr2' h0r' h0γ h1γ hv
  | ask _ ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h1δ hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    exact ih x hx hr (max_le_max (hp'.trans (hpq.trans hqq)) le_rfl)
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0δ.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1δ
      (hu.mono (hqq.trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr' hr2'
      (h0r'.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q' (ht x)) hv)
  | up hp _ ih =>
    exact ih hr (hp.trans hp') hs0 hs1 hc
  | more hβ _ ih =>
    exact (ih hr hp' hs0 hs1 hc).mono le_rfl (max_le_max le_rfl hβ)
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ))

private theorem paid0_omega2_mul_nat (q : O) (k : ℕ) : Paid0 q (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull0.old (zero_le.trans_lt (lt_add_one q))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

private theorem paid1_omega2_mul_nat (r : O) (k : ℕ) : Paid1 r (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull1.old (zero_le.trans_lt (lt_add_one r))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

theorem boundC_nu_step {k : ℕ} {c : C} (hc : BoundC 0 Ω₁ (Ω₂ * (k : O)) c) :
    BoundC 0 Ω₁ (Ω₂ * ((k + 1 : ℕ) : O)) (nu c) := by
  intro q r δ u _ hrΩ _ _ h0δ h1δ hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  unfold nu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hqb := boundC_queryB le_rfl (le_rfl : q' ≤ q')
    (paid0_omega2_mul_nat q' k) (paid1_omega2_mul_nat Ω₁ k)
    (hc.mono (zero_le : (0 : O) ≤ q') le_rfl le_rfl) hv
  have hmax : max Ω₁ β = β := max_eq_right ((hrΩ.trans hrr).trans hr'β.le)
  rw [hmax] at hqb
  have hle_s : Ω₂ * (k : O) + ω ^ β ≤ Ω₂ * ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact add_le_add le_rfl (omega2Pow hβ2).le
  have hqb' := hqb.mono le_rfl le_rfl hle_s
  have hstep := hqb' le_rfl le_rfl hβ2 (.p1 h0γ h0r')
    (h0δ.up (add_le_add hqq le_rfl))
    (h1δ.up (add_le_add (hrr.trans hr'β.le) le_rfl))
    (hu.mono hqq (hrr.trans hr'β.le) le_rfl)
    le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  -- Drop `β` back to `r'` via `psi1_le`.
  let target := γ + ω ^ band2 (δ + ω ^ (Ω₂ * ((k + 1 : ℕ) : O)))
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  exact .more (psi1_le hβ_lt_b htspec.2.2) hstep

theorem boundC_nu_iter (k : ℕ) : BoundC 0 Ω₁ (Ω₂ * (k : O)) (nu^[k] mu) := by
  induction k with
  | zero => simpa using boundC_mu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact boundC_nu_step ih

/-! ### Section 6: Headline Unconditional Upper Bounds on `BOCutSeries.gain 2` -/

theorem boundD_inner : BoundD 0 (psi1 (band2 (band2 1)) Ω₁) O15Gain2.inner := by
  unfold O15Gain2.inner
  apply BoundD.lim; intro n
  have hc := boundC_nu_iter (2 ^ n)
  have hseed : BoundU 0 Ω₁ (band2 0) seed :=
    boundU_seed.mono le_rfl le_rfl zero_le
  have h0_paid0 : Paid0 0 0 := .old (lt_add_one 0)
  have h0_paid1 : Paid1 Ω₁ 0 := .old (zero_le.trans_lt (lt_add_one Ω₁))
  have hu := hc le_rfl le_rfl omega1_lt_omega2 .om1 h0_paid0 h0_paid1 hseed
  have hz : BoundD 0 (psi1 0 Ω₁) D.z := .z (psi1Spec 0 omega1_lt_omega2).1.le
  have hstep := hu le_rfl le_rfl omega1_lt_omega2 .om1 h0_paid0 h0_paid1 hz
  refine .more (psi1_mono_left ?_ omega1_lt_omega2) hstep
  rw [zero_add, zero_add]
  have hmul : Ω₂ * ((2 ^ n : ℕ) : O) < band2 1 := by
    have h1 : Ω₂ < band2 1 := (band2High 0).trans_lt (band2Normal.strictMono one_pos)
    have hnat : ∀ m : ℕ, Ω₂ * (m : O) < band2 1 := by
      intro m
      induction m with
      | zero => simpa using omega2_pos.trans h1
      | succ m ihm =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact plus (band2E 1) ihm h1
    exact hnat (2 ^ n)
  have hop : ω ^ (Ω₂ * ((2 ^ n : ℕ) : O)) < band2 1 := pow (band2E 1) hmul
  have hbd : band2 (ω ^ (Ω₂ * ((2 ^ n : ℕ) : O))) < band2 (band2 1) :=
    band2Normal.strictMono hop
  exact (pow (band2E (band2 1)) hbd).le

theorem run_inner_le_psi0 :
    ht (O12Gain2.run O15Gain2.inner .z) ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 := by
  have hall : All0 0 (psi1 (band2 (band2 1)) Ω₁) O15Gain2.inner := boundD_to_all0 boundD_inner
  have hsafe := runCap0 hall
  let t := psi1 (band2 (band2 1)) Ω₁
  have ht_spec := psi1Spec (band2 (band2 1)) omega1_lt_omega2
  have hΩ1_lt_t : Ω₁ < t := ht_spec.1
  have ht_e : E t := ht_spec.2.2.e
  have hk_lt_t : kBill < t :=
    plus ht_e hΩ1_lt_t (pow ht_e (plus ht_e hΩ1_lt_t (pow ht_e
      (plus ht_e hΩ1_lt_t (pow ht_e hΩ1_lt_t)))))
  have heq : O13Gain2.bill kBill (O13Gain2.bill Ω₁ t) = t := by
    unfold O13Gain2.bill
    rw [add_omega0_opow (hΩ1_lt_t.trans_eq ht_e.symm), ht_e,
        add_omega0_opow (hk_lt_t.trans_eq ht_e.symm), ht_e]
  rw [heq] at hsafe
  have hs0 := psi0Spec t (omega_pos 1)
  exact hsafe hs0.2.1 hs0.1 hs0.2.2 .z (by rw [ht]; exact hs0.1)

theorem gain2_le_psi0_explicit :
    BOCutSeries.gain 2 ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 := by
  rw [O15Gain2.blockExact]
  have hs0 := psi0Spec (psi1 (band2 (band2 1)) Ω₁) (omega_pos 1)
  have hle := run_inner_le_psi0
  have he := hs0.2.2.e
  change ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z)) ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0
  calc
    ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z))
        ≤ ω ^ (ω ^ psi0 (psi1 (band2 (band2 1)) Ω₁) 0) :=
          (isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone hle)
    _ = psi0 (psi1 (band2 (band2 1)) Ω₁) 0 := by rw [he, he]

theorem psi0_explicit_lt_psi0_omega2 :
    psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 := by
  have hs := psi0Spec Ω₂ (omega_pos 1)
  have h1_lt : (1 : O) < psi0 Ω₂ 0 := by
    have h0 : (0 : O) < psi0 Ω₂ 0 := hs.1
    have hge : ω ≤ psi0 Ω₂ 0 := by
      have h1 : (1 : O) ≤ psi0 Ω₂ 0 := by simpa using Order.add_one_le_of_lt h0
      have := (isNormal_opow one_lt_omega0).monotone h1
      rw [opow_one, hs.2.2.e] at this
      exact this
    exact one_lt_omega0.trans_le hge
  have hhull : Hull0 (psi0 Ω₂ 0) (psi1 (band2 (band2 1)) Ω₁) :=
    .p1 (.b2 (.b2 (.old h1_lt))) .om1
  exact psi0_lt_of_hull0 (psi1Spec (band2 (band2 1)) omega1_lt_omega2).2.1 (omega_pos 1) hhull

theorem gain2_lt_psi0_omega2 :
    BOCutSeries.gain 2 < psi0 Ω₂ 0 :=
  gain2_le_psi0_explicit.trans_lt psi0_explicit_lt_psi0_omega2

theorem psi0_omega2_lt_omega_one :
    psi0 Ω₂ 0 < ω₁ :=
  (psi0Spec Ω₂ (omega_pos 1)).2.1

theorem gain2_sandwich_omega2 :
    ∀ t : O, O13Gain2.psi t 0 < BOCutSeries.gain 2 ∧
      BOCutSeries.gain 2 ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 ∧
      psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 ∧
      psi0 Ω₂ 0 < ω₁ :=
  fun t => ⟨O15Gain2.noPrice t, gain2_le_psi0_explicit,
    psi0_explicit_lt_psi0_omega2, psi0_omega2_lt_omega_one⟩

#print axioms psi1Spec
#print axioms psi0Spec
#print axioms o13_psi_le_psi0
#print axioms boundD_to_all0
#print axioms boundU_seed
#print axioms boundC_mu
#print axioms boundC_nu_iter
#print axioms boundD_inner
#print axioms run_inner_le_psi0
#print axioms gain2_le_psi0_explicit
#print axioms psi0_explicit_lt_psi0_omega2
#print axioms gain2_lt_psi0_omega2
#print axioms psi0_omega2_lt_omega_one
#print axioms gain2_sandwich_omega2

end LogicUnity.CrossRepo.Gain2Omega2Upper
