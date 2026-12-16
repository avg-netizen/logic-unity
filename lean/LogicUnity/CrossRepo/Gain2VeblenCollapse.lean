import LogicUnity.CrossRepo.O15Gain2Ceiling

/-!
# Veblen and Feferman–Schütte (`Γ(Ω + 1)`) Collapse Calibration of `O15Gain2.inner` and `BOCutSeries.gain 2`

Advances Front 1 (`Gain 2` / A-R1099 open step) unconditionally in ZFC by calibrating
`O15Gain2.query` and `O15Gain2.queryB` at **non-`.z`** dialogue arguments (`d : D`):
1. Constructs a Veblen-and-`Γ`-closed collapsing function `psiV` at `Ω = ω₁` (`HullV` closed under
   `0`, `< a`, `Ω`, `+`, `ω^·`, `vebΩ α β := veblen (1 + α) (Ω + β)`, and
   `gammaΩ β := deriv (fun α => veblen α 0) (Ω + β)`).
2. Generalizes `O14Gain2`'s `Test`/`promote`/`Scheme`/`Strong` lower semantics to arbitrary
   `Branch`-based base tests (`IsBaseV`, `StrongAll`).
3. Shows `promoteV (woodTest Φ) query` is itself an admissible base test (`IsBaseV (queryTest Φ)`)
   for every normal, `HullV`-interpolating `Φ` (`band`, `vebΩ α`, `bigVeb`, `gammaΩ`).
4. Calibrates `mu`, `bark`, `queryB`, `nu`, and `O15Gain2.inner` unconditionally, proving:
   `howardThreshold < r KPRoot = psi (band Ω) 0 < psiV (band (band 1)) 0 < psiV (vebΩ 1 1) 0`
   `< psiV (vebΩ ω 1) 0 < psiV (vebΩ Ω 0) 0 < psiV (bigVeb 0) 0 < psiV (gammaΩ 1) 0`
   `< psiV (gammaΩ (gammaΩ 1)) 0 < psiV (deriv gammaΩ 0) 0 ≤ BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2VeblenCollapse

open Ordinal Order O6Gain2 O10Gain2 O13Gain2 O14Gain2 O15Gain2
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open scoped Ordinal

/-! ### Section 1: Veblen and `Γ` arithmetic above `Ω = ω₁` -/

noncomputable def vebΩ (α β : O) : O := veblen (1 + α) (Ω + β)

noncomputable def bigVeb (γ : O) : O := veblen (Ω + 1 + γ) 0

noncomputable def gammaΩ (β : O) : O := deriv (fun α => veblen α 0) (Ω + β)

theorem one_add_Omega : (1 : O) + Ω = Ω := by
  have hE : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have hlt : (1 : O) < ω ^ Ω := by rw [hE]; exact one_lt_omega0.trans omega0_lt_omega_one
  rw [← hE, add_omega0_opow hlt]

theorem veblen_one_eq_epsilon (x : O) : veblen 1 x = ε_ x := by
  rw [show (1 : O) = 0 + 1 by simp, veblen_add_one, epsilon_eq_deriv]
  congr 1; funext a; exact veblen_zero_apply a

theorem vebΩ_zero (β : O) : vebΩ 0 β = band β := by
  rw [vebΩ, add_zero, veblen_one_eq_epsilon, band]

theorem vebΩ_normal (α : O) : IsNormal (vebΩ α) :=
  (isNormal_veblen (1 + α)).comp (isNormal_add_right Ω)

theorem vebΩ_ge_Omega (α β : O) : Ω ≤ vebΩ α β :=
  le_self_add.trans ((isNormal_veblen (1 + α)).strictMono.id_le _)

theorem vebΩ_E (α β : O) : E (vebΩ α β) := by
  have h1 : (0 : O) < 1 + α := lt_of_lt_of_le zero_lt_one le_self_add
  have hfix := veblen_veblen_of_lt (o₁ := 0) (o₂ := 1 + α) h1 (Ω + β)
  simpa [vebΩ, veblen_zero_apply] using hfix

theorem vebΩ_gt_Omega_of_pos (α : O) {β : O} (hβ : 0 < β) : Ω < vebΩ α β := by
  calc Ω < Ω + β := lt_add_of_pos_right Ω hβ
    _ ≤ vebΩ α β := (isNormal_veblen (1 + α)).strictMono.id_le _

theorem veblen_zero_normal : IsNormal (fun α : O => veblen α 0) :=
  isNormal_veblen_zero

theorem bigVeb_normal : IsNormal bigVeb :=
  veblen_zero_normal.comp (isNormal_add_right (Ω + 1))

theorem bigVeb_gt_Omega (γ : O) : Ω < bigVeb γ := by
  calc Ω < Ω + 1 := lt_add_one Ω
    _ ≤ Ω + 1 + γ := le_self_add
    _ ≤ veblen (Ω + 1 + γ) 0 := veblen_zero_normal.strictMono.id_le _

theorem bigVeb_E (γ : O) : E (bigVeb γ) := by
  have h1 : (0 : O) < Ω + 1 + γ := lt_trans (omega_pos 1) (lt_of_lt_of_le (lt_add_one Ω) le_self_add)
  have hfix := veblen_veblen_of_lt (o₁ := 0) (o₂ := Ω + 1 + γ) h1 0
  simpa [bigVeb, veblen_zero_apply] using hfix

theorem gammaΩ_normal : IsNormal gammaΩ :=
  (isNormal_deriv (fun α => veblen α 0)).comp (isNormal_add_right Ω)

theorem gammaΩ_ge_Omega (β : O) : Ω ≤ gammaΩ β :=
  le_self_add.trans ((isNormal_deriv (fun α => veblen α 0)).strictMono.id_le _)

theorem gammaΩ_gt_Omega_of_pos {β : O} (hβ : 0 < β) : Ω < gammaΩ β :=
  (lt_add_of_pos_right Ω hβ).trans_le ((isNormal_deriv (fun α => veblen α 0)).strictMono.id_le _)

theorem gammaΩ_fix_veblen_zero (β : O) : veblen (gammaΩ β) 0 = gammaΩ β :=
  deriv_fp veblen_zero_normal (Ω + β)

theorem gammaΩ_fix_veblen {α β : O} (h : α < gammaΩ β) : veblen α (gammaΩ β) = gammaΩ β := by
  rw [← gammaΩ_fix_veblen_zero β]
  exact veblen_veblen_of_lt h 0

theorem gammaΩ_E (β : O) : E (gammaΩ β) := by
  have hpos : (0 : O) < gammaΩ β := (omega_pos 1).trans_le (gammaΩ_ge_Omega β)
  simpa [veblen_zero_apply] using gammaΩ_fix_veblen hpos

theorem veblen_lt_gammaΩ {α x β : O} (hα : α < gammaΩ β) (hx : x < gammaΩ β) :
    veblen α x < gammaΩ β := by
  rw [← gammaΩ_fix_veblen hα]
  exact (isNormal_veblen α).strictMono hx

theorem isPrincipal_add_of_E {x : O} (hx : E x) {a b : O} (ha : a < x) (hb : b < x) :
    a + b < x := plus hx ha hb

theorem opow_lt_of_E {x : O} (hx : E x) {a : O} (ha : a < x) : ω ^ a < x :=
  pow hx ha

theorem veblen_Omega_zero_eq : veblen Ω 0 = Ω := by
  have count_veb (α : O) (hα : α < Ω) : ∀ β < Ω, veblen α β < Ω := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have small_nfp {f : O → O} (hf : ∀ x < Ω, f x < Ω) {x : O} (hx : x < Ω) : nfp f x < Ω := by
        apply lt_of_le_of_lt (nfp_le (fun n => Ordinal.le_iSup (fun j : ℕ => f^[j] x) n))
        apply Ordinal.iSup_lt_omega_one; intro n
        induction n with
        | zero => exact hx
        | succ n ihn => rw [Function.iterate_succ_apply']; exact hf _ ihn
      have closed_deriv {f : O → O} (hf : ∀ x < Ω, f x < Ω) :
          ∀ β < Ω, deriv f β < Ω := by
        intro β hβ
        induction β using Ordinal.limitRecOn with
        | zero => rw [deriv_zero_right]; exact small_nfp hf (omega_pos 1)
        | add_one β ihβ =>
          rw [deriv_add_one]
          exact small_nfp hf (omegaSucc (ihβ ((lt_add_one _).trans hβ)))
        | limit β lβ ihβ =>
          haveI : Countable (Set.Iio β) := by
            apply Cardinal.mk_le_aleph0_iff.mp
            rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
            exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hβ)
          rw [(isNormal_deriv f).apply_of_isSuccLimit lβ]
          exact Ordinal.iSup_lt_omega_one fun k => ihβ k k.2 (k.2.trans hβ)
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
      · intro β hβ; rw [veblen_zero_apply]; exact omegaPow hβ
      · intro β hβ
        rw [Order.succ_eq_add_one, veblen_add_one]
        exact closed_deriv (ih γ (lt_add_one γ) ((lt_add_one γ).trans hα)) β hβ
      · intro β hβ
        haveI : Countable (Set.Iio α) := by
          apply Cardinal.mk_le_aleph0_iff.mp
          rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
          exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hα)
        have hveb : veblen α β = derivFamily (fun i : Set.Iio α => veblen i.1) β := by
          rw [veblen_of_ne_zero hlim.ne_bot]
        have small_nfpF {x : O} (hx : x < Ω) :
            nfpFamily (fun i : Set.Iio α => veblen i.1) x < Ω := by
          apply lt_of_le_of_lt (nfpFamily_le (fun l => Ordinal.le_iSup
            (fun l : List (Set.Iio α) => l.foldr (fun i y => veblen i.1 y) x) l))
          apply Ordinal.iSup_lt_omega_one; intro l
          induction l with
          | nil => exact hx
          | cons hd tl ihtl =>
            exact ih hd.1 hd.2 (hd.2.trans hα) _ ihtl
        have hdf : ∀ b < Ω, derivFamily (fun i : Set.Iio α => veblen i.1) b < Ω := by
          intro b hb
          induction b using Ordinal.limitRecOn with
          | zero => rw [derivFamily_zero]; exact small_nfpF (omega_pos 1)
          | add_one b ihb =>
            rw [derivFamily_add_one]
            exact small_nfpF (omegaSucc (ihb ((lt_add_one _).trans hb)))
          | limit b lb ihb =>
            haveI : Countable (Set.Iio b) := by
              apply Cardinal.mk_le_aleph0_iff.mp
              rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
              exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hb)
            rw [(isNormal_derivFamily _).apply_of_isSuccLimit lb]
            exact Ordinal.iSup_lt_omega_one fun k => ihb k k.2 (k.2.trans hb)
        rw [hveb]; exact hdf β hβ
  refine le_antisymm ?_ (veblen_zero_normal.strictMono.id_le Ω)
  apply le_of_not_gt; intro h
  obtain ⟨y, hy, hm⟩ := pre veblen_zero_normal (omega_pos 1) h
  exact (hm _ (lt_add_one y)).not_ge (count_veb _ (omegaSucc hy) 0 (omega_pos 1)).le

theorem vebΩ_Omega_zero_gt_Omega : Ω < vebΩ Ω 0 := by
  rw [vebΩ, add_zero, one_add_Omega]
  calc Ω = veblen Ω 0 := veblen_Omega_zero_eq.symm
    _ < veblen Ω Ω := (isNormal_veblen Ω).strictMono (omega_pos 1)

theorem vebΩ_lt_bigVeb_zero {α β : O} (hα : α < Ω) (hβ : β < bigVeb 0) :
    vebΩ α β < bigVeb 0 := by
  have h1 : 1 + α < Ω + 1 + 0 := by
    rw [add_zero]
    exact (isPrincipal_add_omega 1 (one_lt_omega0.trans omega0_lt_omega_one) hα).trans (lt_add_one Ω)
  have hfix : veblen (1 + α) (bigVeb 0) = bigVeb 0 :=
    veblen_veblen_of_lt h1 0
  rw [vebΩ, ← hfix]
  exact (isNormal_veblen (1 + α)).strictMono
    (isPrincipal_add_of_E (bigVeb_E 0) (bigVeb_gt_Omega 0) hβ)

theorem vebΩ_Omega_zero_lt_bigVeb_zero : vebΩ Ω 0 < bigVeb 0 := by
  have hlt : Ω < Ω + 1 + 0 := by rw [add_zero]; exact lt_add_one Ω
  have hfix : veblen Ω (bigVeb 0) = bigVeb 0 := veblen_veblen_of_lt hlt 0
  rw [vebΩ, add_zero, one_add_Omega, ← hfix]
  exact (isNormal_veblen Ω).strictMono (bigVeb_gt_Omega 0)

theorem Omega_add_one_lt_gammaΩ_one : Ω + 1 < gammaΩ 1 :=
  isPrincipal_add_of_E (gammaΩ_E 1) (gammaΩ_gt_Omega_of_pos zero_lt_one) (big (gammaΩ_E 1))

theorem bigVeb_zero_lt_gammaΩ_one : bigVeb 0 < gammaΩ 1 := by
  rw [bigVeb, add_zero]
  exact veblen_lt_gammaΩ Omega_add_one_lt_gammaΩ_one
    ((omega_pos 1).trans (gammaΩ_gt_Omega_of_pos zero_lt_one))

theorem gammaΩ_zero_eq : gammaΩ 0 = Ω := by
  have small_nfp {x : O} (hx : x < Ω) : nfp (fun α => veblen α 0) x < Ω := by
    apply lt_of_le_of_lt (nfp_le (fun n => Ordinal.le_iSup
      (fun j : ℕ => (fun α : O => veblen α 0)^[j] x) n))
    apply Ordinal.iSup_lt_omega_one; intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (veblen_zero_normal.strictMono ih).trans_eq veblen_Omega_zero_eq
  have count (j : O) (hj : j < Ω) : deriv (fun α => veblen α 0) j < Ω := by
    induction j using Ordinal.limitRecOn with
    | zero => rw [deriv_zero_right]; exact small_nfp (omega_pos 1)
    | add_one j ihj =>
      rw [deriv_add_one]; exact small_nfp (omegaSucc (ihj ((lt_add_one _).trans hj)))
    | limit j lj ihj =>
      haveI : Countable (Set.Iio j) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hj)
      rw [(isNormal_deriv _).apply_of_isSuccLimit lj]
      exact Ordinal.iSup_lt_omega_one fun k => ihj k k.2 (k.2.trans hj)
  refine le_antisymm ?_ (gammaΩ_ge_Omega 0)
  rw [gammaΩ, add_zero]; apply le_of_not_gt; intro h
  obtain ⟨y, hy, hm⟩ := pre (isNormal_deriv _) (omega_pos 1) h
  exact (hm _ (lt_add_one y)).not_ge (count _ (omegaSucc hy)).le

theorem gammaΩ_succ (β : O) : gammaΩ (β + 1) = nfp (fun α => veblen α 0) (gammaΩ β + 1) := by
  rw [gammaΩ, ← add_assoc, deriv_add_one, gammaΩ]

theorem bigVeb_succ (γ : O) : bigVeb (γ + 1) = nfp (veblen (Ω + 1 + γ)) 0 := by
  rw [bigVeb, ← add_assoc, veblen_add_one, deriv_zero_right]

/-! ### Section 2: Veblen-and-`Γ`-closed collapsing function `psiV` -/

inductive HullV (a : O) : O → Prop
  | zero : HullV a 0
  | old {x : O} : x < a → HullV a x
  | top : HullV a Ω
  | add {x y : O} : HullV a x → HullV a y → HullV a (x + y)
  | exp {x : O} : HullV a x → HullV a (ω ^ x)
  | veb {α β : O} : HullV a α → HullV a β → HullV a (vebΩ α β)
  | gam {β : O} : HullV a β → HullV a (gammaΩ β)

theorem HullV.up {a b t : O} (d : HullV a t) (h : a ≤ b) : HullV b t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ r s => exact .veb r s
  | gam _ r => exact .gam r

theorem HullV.band {a β : O} (h : HullV a β) : HullV a (band β) := by
  rw [← vebΩ_zero]; exact .veb .zero h

theorem HullV.one {a : O} : HullV a 1 := by
  rw [← opow_zero (ω : O)]; exact .exp .zero

theorem HullV.nat {a : O} (n : ℕ) : HullV a (n : O) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [Nat.cast_succ]; exact .add ih .one

theorem HullV.omega {a : O} : HullV a ω := by
  rw [← opow_one (ω : O)]; exact .exp .one

theorem HullV.of_oldHull {a t : O} (d : Hull a t) : HullV a t := by
  induction d with
  | old l => exact .old l
  | top => exact .top
  | new l => exact .band (.old l)
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r

private theorem finiteSupportV {f : ℕ → O} (m : Monotone f) {t : O}
    (d : HullV (⨆ n, f n) t) : ∃ n, HullV (f n) t := by
  induction d with
  | zero => exact ⟨0, .zero⟩
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | top => exact ⟨0, .top⟩
  | add _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .exp h⟩
  | veb _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .veb (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | gam _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .gam h⟩

private theorem smallHullV {a : O} (h : a < Ω) : Set.Countable {t | HullV a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (s : Set O) :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ Set.image2 vebΩ s s ∪ gammaΩ '' s
  let f (n : ℕ) := step^[n] ({0} ∪ Set.Iio a ∪ {Ω})
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl (Or.inl l)))
  have d (n : ℕ) : (f n).Countable := by
    induction n with
    | zero => exact ((Set.countable_singleton _).union c).union (Set.countable_singleton _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union (ih.image2 ih _)).union (ih.image _)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change HullV a z at hz
  induction hz with
  | zero => exact ⟨0, Or.inl (Or.inl rfl)⟩
  | old l => exact ⟨0, Or.inl (Or.inr l)⟩
  | top => exact ⟨0, Or.inr rfl⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩)))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩))
  | veb _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩)
  | gam _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨_, hj, rfl⟩

theorem oldHullV {a z : O} (e : E a) (d : HullV a z) (l : z < Ω) : z < a := by
  induction d with
  | zero => exact ep e
  | old b => exact b
  | top => exact False.elim l.false
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | veb _ _ _ _ => exact False.elim (l.not_ge (vebΩ_ge_Omega _ _))
  | gam _ _ => exact False.elim (l.not_ge (gammaΩ_ge_Omega _))

theorem interpolateV {a z t : O} (_e : E a) (d : HullV a z) (p : 0 < t) (v : O)
    (l : z < v + ω ^ t) : ∃ y < t, HullV a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : HullV a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, HullV a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, p, .zero, b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction d generalizing v with
  | zero =>
    exact ⟨0, p, .zero, (opow_pos _ omega0_pos).trans_le le_add_self⟩
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y, u, m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    have h : ω ^ Ω = Ω := bandZero ▸ bandE 0
    simpa only [h] using atom .top (u := v) (by rwa [h])
  | exp c _ => exact atom c l
  | @veb α β cα cβ _ _ =>
    have h : ω ^ vebΩ α β = vebΩ α β := vebΩ_E α β
    simpa only [h] using atom (.veb cα cβ) (u := v) (by rwa [h])
  | @gam β cβ _ =>
    have h : ω ^ gammaΩ β = gammaΩ β := gammaΩ_E β
    simpa only [h] using atom (.gam cβ) (u := v) (by rwa [h])
  | @add x y _ _ r s =>
    rcases le_total x v with b | b
    · have k : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := s _ k
      exact ⟨w, m, c, by simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
        (add_lt_add_iff_left x).mpr g⟩
    have k : y < 0 + ω ^ t := by
      rw [zero_add]; exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt l)
    obtain ⟨i, u, c, f⟩ := r v (le_self_add.trans_lt l)
    obtain ⟨j, w, g, m⟩ := s _ k
    rw [zero_add] at m
    have inc {b d : O} (h : b ≤ d) : ω ^ (b + 1) ≤ ω ^ (d + 1) :=
      opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j, max_lt u w, by rcases le_total i j with h | h; rw [max_eq_right h]; exact g; rw [max_eq_left h]; exact c, ?_⟩
    have f' : x < v + ω ^ (max i j + 1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x - v < ω ^ (max i j + 1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q (m.trans_le (inc (le_max_right ..))))

/-- Abstract interpolation property for normal target functions `Φ`. -/
structure InterpΦ (Φ : O → O) : Prop where
  normal : IsNormal Φ
  interp : ∀ {a z t v}, E a → HullV a z → 0 < t → z < Φ (v + ω ^ t) →
    ∃ y < t, HullV a y ∧ z < Φ (v + ω ^ (y + 1))

theorem interpΦ_vebΩ (α : O) : InterpΦ (vebΩ α) where
  normal := vebΩ_normal α
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < vebΩ α (v + ω ^ (y + 1)) :=
      vebΩ_gt_Omega_of_pos α (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ Ω + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ vebΩ α (v + ω ^ (x + 1)) := (isNormal_veblen (1 + α)).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre ((vebΩ_normal α).comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (vebΩ_E α _)
        (l₁.trans_le ((vebΩ_normal α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))))
        (l₂.trans_le ((vebΩ_normal α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (vebΩ_E α _) l⟩
    | @veb α' β' cα' cβ' _ ihβ' =>
      rcases lt_trichotomy α' α with hlt | heq | hgtα
      · have hβlt : β' < vebΩ α (v + ω ^ t) :=
          (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
        obtain ⟨y, hy, hc, l⟩ := ihβ' hβlt
        have hfix : veblen (1 + α') (vebΩ α (v + ω ^ (y + 1))) = vebΩ α (v + ω ^ (y + 1)) :=
          veblen_veblen_of_lt ((isNormal_add_right 1).strictMono hlt) _
        refine ⟨y, hy, hc, ?_⟩
        rw [vebΩ, ← hfix]
        exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (vebΩ_E α _) (hgt y) l)
      · subst heq
        have hβlt : β' < v + ω ^ t := (vebΩ_normal α').strictMono.lt_iff_lt.mp hz
        obtain ⟨y, hy, hc, l⟩ := interpolateV e cβ' p v hβlt
        exact ⟨y, hy, hc, (vebΩ_normal α').strictMono l⟩
      · have hfix : veblen (1 + α) (vebΩ α' β') = vebΩ α' β' :=
          veblen_veblen_of_lt ((isNormal_add_right 1).strictMono hgtα) _
        have hlt2 : vebΩ α' β' < Ω + v + ω ^ t := by
          rw [add_assoc]
          exact (isNormal_veblen (1 + α)).strictMono.lt_iff_lt.mp (by rwa [hfix])
        obtain ⟨y, hy, hc, l⟩ := interpolateV e (.veb cα' cβ') p (Ω + v) hlt2
        refine ⟨y, hy, hc, ?_⟩
        rw [add_assoc] at l
        exact l.trans_le ((isNormal_veblen (1 + α)).strictMono.id_le _)
    | @gam β' cβ' _ =>
      rcases le_or_gt (gammaΩ β') (1 + α) with hle | hgtγ
      · refine ⟨0, p, .zero, ?_⟩
        have hlt0 : veblen (1 + α) 0 < vebΩ α (v + ω ^ ((0 : O) + 1)) :=
          (isNormal_veblen (1 + α)).strictMono ((omega_pos 1).trans_le le_self_add)
        exact (hle.trans (veblen_zero_normal.strictMono.id_le _)).trans_lt hlt0
      · have hfix : veblen (1 + α) (gammaΩ β') = gammaΩ β' := gammaΩ_fix_veblen hgtγ
        have hlt2 : gammaΩ β' < Ω + v + ω ^ t := by
          rw [add_assoc]
          exact (isNormal_veblen (1 + α)).strictMono.lt_iff_lt.mp (by rwa [hfix])
        obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') p (Ω + v) hlt2
        refine ⟨y, hy, hc, ?_⟩
        rw [add_assoc] at l
        exact l.trans_le ((isNormal_veblen (1 + α)).strictMono.id_le _)

theorem interpΦ_band : InterpΦ band := by
  have h : band = vebΩ 0 := by funext β; exact (vebΩ_zero β).symm
  rw [h]; exact interpΦ_vebΩ 0

theorem interpΦ_bigVeb : InterpΦ bigVeb where
  normal := bigVeb_normal
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < bigVeb (v + ω ^ (y + 1)) := by
      calc Ω < Ω + 1 := lt_add_one Ω
        _ ≤ Ω + 1 + (v + ω ^ (y + 1)) := le_self_add
        _ ≤ bigVeb (v + ω ^ (y + 1)) := veblen_zero_normal.strictMono.id_le _
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ Ω + 1 + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ bigVeb (v + ω ^ (x + 1)) := veblen_zero_normal.strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre (bigVeb_normal.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (bigVeb_E _)
        (l₁.trans_le (bigVeb_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))))
        (l₂.trans_le (bigVeb_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (bigVeb_E _) l⟩
    | @veb α' β' cα' cβ' _ ihβ' =>
      have hαlt : 1 + α' < Ω + 1 + (v + ω ^ t) := by
        by_contra! hle
        have hge : bigVeb (v + ω ^ t) ≤ vebΩ α' β' :=
          (veblen_zero_normal.monotone hle).trans ((isNormal_veblen (1 + α')).monotone (zero_le (a := _)))
        exact hz.not_ge hge
      have hc1 : HullV a (1 + α') := by
        have h1 : HullV a 1 := by simpa only [opow_zero] using HullV.exp (a := a) .zero
        exact .add h1 cα'
      have hαlt' : 1 + α' < Ω + 1 + v + ω ^ t := by rwa [add_assoc]
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateV e hc1 p (Ω + 1 + v) hαlt'
      have hβlt : β' < bigVeb (v + ω ^ t) :=
        (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullV a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullV a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullV a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : 1 + α' < Ω + 1 + (v + ω ^ (y + 1)) := by
        rw [← add_assoc]
        exact l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
      have l₂' : β' < bigVeb (v + ω ^ (y + 1)) :=
        l₂.trans_le (bigVeb_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl))))
      have hfix : veblen (1 + α') (bigVeb (v + ω ^ (y + 1))) = bigVeb (v + ω ^ (y + 1)) :=
        veblen_veblen_of_lt l₁' 0
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩ, ← hfix]
      exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (bigVeb_E _) (hgt y) l₂')
    | @gam β' cβ' _ =>
      have hlt' : gammaΩ β' < Ω + 1 + v + ω ^ t := by
        rw [add_assoc]
        exact veblen_zero_normal.strictMono.lt_iff_lt.mp (by rwa [gammaΩ_fix_veblen_zero])
      obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') p (Ω + 1 + v) hlt'
      refine ⟨y, hy, hc, ?_⟩
      rw [add_assoc] at l
      exact l.trans_le (veblen_zero_normal.strictMono.id_le _)

theorem interpΦ_gammaΩ : InterpΦ gammaΩ where
  normal := gammaΩ_normal
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < gammaΩ (v + ω ^ (y + 1)) :=
      gammaΩ_gt_Omega_of_pos (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ Ω + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ gammaΩ (v + ω ^ (x + 1)) := (isNormal_deriv (fun α => veblen α 0)).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre (gammaΩ_normal.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (gammaΩ_E _)
        (l₁.trans_le (gammaΩ_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))))
        (l₂.trans_le (gammaΩ_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (gammaΩ_E _) l⟩
    | @veb α' β' _ _ ihα' ihβ' =>
      have hαlt : α' < gammaΩ (v + ω ^ t) := by
        calc α' ≤ 1 + α' := le_add_self
          _ ≤ veblen (1 + α') 0 := veblen_zero_normal.strictMono.id_le _
          _ ≤ vebΩ α' β' := (isNormal_veblen (1 + α')).monotone (zero_le (a := _))
          _ < gammaΩ (v + ω ^ t) := hz
      have hβlt : β' < gammaΩ (v + ω ^ t) :=
        (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihα' hαlt
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullV a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullV a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullV a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : α' < gammaΩ (v + ω ^ (y + 1)) :=
        l₁.trans_le (gammaΩ_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl))))
      have l₂' : β' < gammaΩ (v + ω ^ (y + 1)) :=
        l₂.trans_le (gammaΩ_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl))))
      have h1lt : (1 : O) < gammaΩ (v + ω ^ (y + 1)) :=
        (one_lt_omega0.trans omega0_lt_omega_one).trans (hgt y)
      have h1α : 1 + α' < gammaΩ (v + ω ^ (y + 1)) :=
        isPrincipal_add_of_E (gammaΩ_E _) h1lt l₁'
      have hfix : veblen (1 + α') (gammaΩ (v + ω ^ (y + 1))) = gammaΩ (v + ω ^ (y + 1)) :=
        gammaΩ_fix_veblen h1α
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩ, ← hfix]
      exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (gammaΩ_E _) (hgt y) l₂')
    | @gam β' cβ' _ =>
      have hβlt : β' < v + ω ^ t := gammaΩ_normal.strictMono.lt_iff_lt.mp hz
      obtain ⟨y, hy, hc, l⟩ := interpolateV e cβ' p v hβlt
      exact ⟨y, hy, hc, gammaΩ_normal.strictMono l⟩

/-! ### Section 2b: Veblen-and-`Γ`-closed reflection `ReflectV` and collapsing function `psiV` -/

def ReflectV (a t : O) : Prop :=
  E a ∧ ∀ ⦃z⦄, z < t → HullV a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectV b z
termination_by t

theorem reflectV_iff {a t : O} :
    ReflectV a t ↔ E a ∧ ∀ ⦃z⦄, z < t → HullV a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectV b z := by
  rw [ReflectV]

theorem ReflectV.e {a t : O} (h : ReflectV a t) : E a := (reflectV_iff.mp h).1

theorem ReflectV.sub {a t : O} (h : ReflectV a t) {z : O} (hz : z < t) (c : HullV a z) {x : O}
    (hx : x < a) : ∃ b, x < b ∧ b < a ∧ ReflectV b z :=
  (reflectV_iff.mp h).2 hz c hx

theorem ReflectV.down {a s t : O} (h : ReflectV a t) (hst : s ≤ t) : ReflectV a s :=
  reflectV_iff.mpr ⟨h.e, fun _ hz c _ hx => h.sub (hz.trans_le hst) c hx⟩

theorem ReflectV.toReflect {a t : O} (h : ReflectV a t) : Reflect a t := by
  induction t using WellFoundedLT.induction generalizing a with
  | ind t ih =>
    rw [Reflect]
    refine ⟨h.e, fun z hz c x hx => ?_⟩
    obtain ⟨b, xb, ba, rb⟩ := h.sub hz (HullV.of_oldHull c) hx
    exact ⟨b, xb, ba, ih z hz rb⟩

theorem existsCapV (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ ReflectV a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, HullV y.val u → ∃ b, y.val < b ∧ b < z.val ∧ ReflectV b u := by
      let s := {u | HullV y.val u ∧ u < t}
      haveI : Countable s := ((smallHullV y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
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
    rw [reflectV_iff]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupportV m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

noncomputable def psiV (t x : O) : O := sInf {a | x < a ∧ ReflectV a t}

theorem psiVSpec (t : O) {x : O} (hx : x < Ω) :
    x < psiV t x ∧ psiV t x < Ω ∧ ReflectV (psiV t x) t := by
  obtain ⟨a, hxa, ha, hra⟩ := existsCapV t x hx
  have hmem : psiV t x ∈ {b | x < b ∧ ReflectV b t} := csInf_mem ⟨a, hxa, hra⟩
  exact ⟨hmem.1, (csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectV b t} from ⟨hxa, hra⟩)).trans_lt ha, hmem.2⟩

theorem leastV {a x t : O} (hx : x < a) (hr : ReflectV a t) : psiV t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectV b t} from ⟨hx, hr⟩)

theorem psi_le_psiV (t : O) {x : O} (hx : x < Ω) : psi t x ≤ psiV t x :=
  least (psiVSpec t hx).1 (psiVSpec t hx).2.2.toReflect

theorem psiV_mono {s t x : O} (hst : s ≤ t) (hx : x < Ω) : psiV s x ≤ psiV t x :=
  leastV (psiVSpec t hx).1 ((psiVSpec t hx).2.2.down hst)

theorem psiV_strictMono_of_hull {s t x : O} (hst : s < t) (hx : x < Ω) (hs : HullV (psiV t x) s) :
    psiV s x < psiV t x := by
  have hspec := psiVSpec t hx
  obtain ⟨b, hxb, hba, hrb⟩ := hspec.2.2.sub hst hs hspec.1
  exact (leastV hxb hrb).trans_lt hba

/-! ### Section 3: Generalized `HullV`-based lower semantics (`TestV`, `IsBaseV`, `StrongAll`) -/

section LowerSemanticsV

variable {α β : Type} {p q t w i : O} {P : Fam α} {L : Fam β}

structure TestV (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, Part r R P b w) →
    (∀ a, E a → p < a → ∀ z < t, HullV a z → ∃ q < a, ∃ w, z < w ∧ Part r R P q w) → R p t P

theorem TestV.project (A : TestV α) (d : A.R p t P) {Q} (l : Drop A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem TestV.weaken (A : TestV α) (d : A.R p t P) (h : p ≤ q) (k : w ≤ t) : A.R q w P := by
  have u : Part A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ z _ => ⟨p, h.trans_lt l, t, z.trans_le k, u⟩

def LiftV (A : TestV α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promoteV (A : TestV α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : TestV β where
  r := r
  refl := re
  R := LiftV A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part r (LiftV A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolateV e c k v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, bill v w, m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))), sub s (le_max_left ..) (le_max_right ..)⟩

def BaseV : Check F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → ReflectV a t

def groundV : TestV F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := BaseV
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) BaseV G q w) :
        ReflectV a w := by
      obtain ⟨J, j, k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [reflectV_iff]; refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa z hz f
    obtain ⟨b, h, k, r⟩ := (close qa v).sub j f l
    exact ⟨b, h, k, r⟩

def bodiesV : TestV B := promoteV groundV (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem throughV {x v w} (h : Branch x v w) (b : B) : bodiesV.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem viaV {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

theorem rollV (A : TestV α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (t + w * ((2 ^ n : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ n)
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa z hz _
  obtain ⟨j, h⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p, pa, _, h, sub j⟩

theorem riseV (A : TestV α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (d : LiftV A op p t L) : LiftV A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [O13Gain2.bill, opow_add_one]
  refine rollV A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

structure SchemeV (A : TestV α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (· = .z))

theorem nodesV {A : TestV α} {op : α → S → α} (m : SchemeV A op) (i : O)
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]; apply A.project (m.zero d)
    rintro x _ _ ⟨g, hg, y, _, rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine rollV A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y, lt_add_one_iff.mp k, m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w, hw, r⟩ := hv b bh
      exact ⟨w, hw, m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y, hy, b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonalV {A : TestV α} {op : α → S → α} (m : SchemeV A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesV m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y, hy, f, b⟩ := interpolateV e c (omega_pos 1) t hz
  have ya := plus e (oldHullV e f hy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

private theorem orbitV {G : Fam F} (d : BaseV p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ ReflectV (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest, ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest, ht] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, _, h.le, ?_⟩
  simpa only [v, dy, Function.iterate_succ_apply'] using bound (2 ^ n + 1)

private theorem groveV : SchemeV groundV forest := by
  refine ⟨fun l h => le_trans l h, ?_, ?_, ?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest, ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change BaseV p (t + 1) _
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx; exact (orbitV d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ ReflectV b t := by
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, b⟩ := c _ (max_lt pa h)
    obtain ⟨l, r⟩ := orbitV d hg ((le_max_left ..).trans hx)
    exact ⟨_, b, ((le_max_right ..).trans hx).trans_lt l, r⟩
  rw [reflectV_iff]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y, hy, m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b, ba, yb, r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b, k, m, r⟩ := co x l
  exact ⟨b, m, k, r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRankV : bodiesV.R 0 Ω (one delta) := by
  change LiftV groundV (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonalV groveV r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, groundV.refl ..⟩

private theorem stemsV : SchemeV bodiesV body := by
  refine ⟨fun l h g => le_trans (l g) (h g), ?_, ?_, ?_⟩
  · intro x g v n b; rw [body.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body, ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := riseV groundV (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body, ht]; exact Ordinal.le_iSup _ n) d
  apply bodiesV.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, bodiesV.refl _ _⟩

def stageV0 : TestV D := promoteV bodiesV copy Branch (fun _ _ => .same _) throughV

/-- Admissible base test for the `request` tower: `Branch`-ordered, diagonalizes `.z` to `Ω`,
and advances `D.s` by `+1`. -/
structure IsBaseV (A : TestV D) : Prop where
  rel : A.r = Branch
  zero : A.R 0 Ω (one .z)
  succ : ∀ {p t P}, A.R p t P → A.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b)

theorem stageV0_isBaseV : IsBaseV stageV0 where
  rel := rfl
  zero := by
    change LiftV bodiesV copy _ _ _
    intro p v G _ r
    apply diagonalV stemsV r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, fun b => by rw [copy]⟩
  succ := fun d => riseV bodiesV copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d

def towerV (A : TestV D) (hrel : A.r = Branch) : ℕ → {B : TestV D // B.r = Branch}
  | 0 => ⟨A, hrel⟩
  | n + 1 => ⟨promoteV (towerV A hrel n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(towerV A hrel n).2]; exact viaV h u), rfl⟩

private theorem hangingV (A : TestV D) (hA : IsBaseV A) (n : ℕ) :
    SchemeV (towerV A hA.rel n).1 hang := by
  constructor
  · rw [(towerV A hA.rel n).2]; exact fun a b => chain a b
  · rw [(towerV A hA.rel n).2]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [(towerV A hA.rel n).2]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (towerV A hA.rel n).1.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact hA.succ d
    | succ n =>
      exact riseV (towerV A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerV A hA.rel n).2, request]; exact .lim (n := k) (.same _)) d
  apply (towerV A hA.rel n).1.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (towerV A hA.rel n).1.refl ..⟩

/-- Universal dialogue strength: `u` satisfies `(towerV A hA.rel n).1.R 0 t (one u)` for every
admissible base test `A` and every tower level `n`. -/
def StrongAll (t : O) (u : D) : Prop :=
  ∀ (A : TestV D) (hA : IsBaseV A) (n : ℕ), (towerV A hA.rel n).1.R 0 t (one u)

theorem StrongAll.base {t : O} {u : D} (d : StrongAll t u) (A : TestV D) (hA : IsBaseV A) :
    A.R 0 t (one u) := d A hA 0

theorem StrongAll.weaken {s t : O} {u : D} (d : StrongAll t u) (hst : s ≤ t) : StrongAll s u :=
  fun A hA n => (towerV A hA.rel n).1.weaken (d A hA n) le_rfl hst

theorem StrongAll.project {t : O} {u v : D} (d : StrongAll t u) (h : ∀ x, Branch x u v) :
    StrongAll t v := by
  intro A hA n
  apply (towerV A hA.rel n).1.project (d A hA n)
  rintro x _ _ rfl; rw [(towerV A hA.rel n).2]; exact ⟨_, rfl, h x⟩

theorem startAll : StrongAll Ω .z := by
  intro A hA n
  cases n with
  | zero => exact hA.zero
  | succ n =>
    change LiftV (towerV A hA.rel n).1 request _ _ _
    intro p v G _ r
    apply diagonalV (hangingV A hA n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    rw [(towerV A hA.rel n).2, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem boostAll {t : O} {u : D} (d : StrongAll t u) (y : S) :
    StrongAll (bill t t) (send u y) := by
  intro A hA n
  have f : LiftV (towerV A hA.rel n).1 request 0 t (one u) := d A hA (n + 1)
  apply (towerV A hA.rel n).1.project (f le_rfl (d A hA n))
  rintro x _ _ rfl; rw [(towerV A hA.rel n).2]; refine ⟨_, ⟨_, rfl, _, rfl, rfl⟩, ?_⟩
  induction y with
  | z => rw [send]; exact .ask (.same _)
  | s y ih => rw [send]; exact .lim (n := 0) ih
  | lim v ih => rw [send]; exact .lim (n := 0) (ih 0)

theorem passAll {t : O} {v : D} {f : ℕ → D} {w : ℕ → O}
    (h : ∀ n, StrongAll (w n) (f n)) (s : ∀ x n, Branch x (f n) v)
    (c : ∀ z < t, ∃ n, z < w n) : StrongAll t v := by
  intro A hA k
  have sub (n) : Part (towerV A hA.rel k).1.r (towerV A hA.rel k).1.R (one v) 0 (w n) := by
    refine ⟨_, h n A hA k, ?_⟩
    rintro x _ _ rfl; rw [(towerV A hA.rel k).2]; exact ⟨_, rfl, s x n⟩
  refine (towerV A hA.rel k).1.join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro _ _ l z hz _; obtain ⟨n, r⟩ := c z hz; exact ⟨0, l, _, r, sub n⟩

theorem runRankV {t : O} {u : D} (d : StrongAll t u) : BaseV 0 t (one (run u)) := by
  have k : BaseV 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [reflectV_iff]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : LiftV bodiesV copy 0 t (one u) := d stageV0 stageV0_isBaseV 0
  have b : LiftV groundV (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRankV
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply groundV.project (groundV.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

theorem projectRunV {u v : D} {x : S} (h : Branch x u v) : ht (run u x) ≤ ht (run v x) := by
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => unfold run; rw [copy.eq_3, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => unfold run; rw [copy.eq_4]; exact ih

theorem strongAll_to_reflectV {t : O} {u : D} (d : StrongAll t u) :
    ReflectV (ht (run (send u (.s .z)) .z)) t :=
  (runRankV d).2 (by simpa [ht] using grows (send u (.s .z)) .z) (closed u .z .z 0)

theorem strongAll_to_psiV {t : O} {u : D} (d : StrongAll t u) :
    psiV t 0 ≤ ht (run (send u (.s .z)) .z) :=
  leastV (by simpa [ht] using grows (send u (.s .z)) .z) (strongAll_to_reflectV d)

end LowerSemanticsV

/-! ### Section 4: `Branch` monotonicity, `univD`, `woodTest`, `queryTest`, and `mu` amplification -/

section BranchAndWood

def woodRel : Rel U := fun x u₁ u₂ => ∀ v, Branch x (u₁ v) (u₂ v)
def barkRel : Rel C := fun x c₁ c₂ => ∀ u v, Branch x (c₁ u v) (c₂ u v)

theorem wood_ge_zero (x : S) (u : U) (y : S) (v : D) : Branch x (wood u .z v) (wood u y v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [wood]; exact chain ih (.lim (n := 0) (.same _))
  | lim f ih => rw [wood]; exact chain (ih 0) (.lim (n := 0) (.same _))

theorem bark_ge_zero (x : S) (c : C) (y : S) (u : U) (v : D) :
    Branch x (bark c .z u v) (bark c y u v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [bark]; exact chain ih (.lim (n := 0) (.same _))
  | lim f ih => rw [bark]; exact chain (ih 0) (.lim (n := 0) (.same _))

theorem query_ge_wood_zero (x : S) (u : U) (d w : D) : Branch x (wood u .z w) (query u d w) := by
  induction d with
  | z => rw [query]; exact .ask (wood_ge_zero x u x w)
  | s y ih => rw [query]; exact chain ih (.lim (n := 0) (.same _))
  | lim f ih => rw [query]; exact chain (ih 0) (.lim (n := 0) (.same _))
  | ask f ih => rw [query]; exact .ask (ih x)

theorem queryB_ge_bark_self (x : S) (c : C) (d : D) (u : U) (w : D) :
    Branch x (bark c x u w) (queryB c d u w) := by
  induction d with
  | z => rw [queryB]; exact .ask (.same _)
  | s y ih => rw [queryB]; exact chain ih (.lim (n := 0) (.same _))
  | lim f ih => rw [queryB]; exact chain (ih 0) (.lim (n := 0) (.same _))
  | ask f ih => rw [queryB]; exact .ask (ih x)

theorem queryB_ge_bark_zero (x : S) (c : C) (d : D) (u : U) (w : D) :
    Branch x (bark c .z u w) (queryB c d u w) :=
  chain (bark_ge_zero x c x u w) (queryB_ge_bark_self x c d u w)

theorem bark_zero_ge_self (x : S) (c : C) (u : U) (w : D) :
    Branch x (c u w) (bark c .z u w) := by
  rw [bark]; exact .lim (n := 0) (.same _)

theorem nu_ge_self (x : S) (c : C) (u : U) (w : D) : Branch x (c u w) (nu c u w) :=
  chain (bark_zero_ge_self x c u w) (queryB_ge_bark_zero x c w u w)

theorem mu_ge_wood_zero (x : S) (u : U) (w : D) : Branch x (wood u .z w) (mu u w) :=
  query_ge_wood_zero x u w w

theorem wood_zero_ge_self (x : S) (u : U) (w : D) : Branch x (u w) (wood u .z w) := by
  rw [wood]; exact .lim (n := 0) (.same _)

theorem mu_ge_self (x : S) (u : U) (w : D) : Branch x (u w) (mu u w) :=
  chain (wood_zero_ge_self x u w) (mu_ge_wood_zero x u w)

theorem nu_iter_ge (x : S) (c : C) {j k : ℕ} (h : j ≤ k) (u : U) (w : D) :
    Branch x ((nu^[j] c) u w) ((nu^[k] c) u w) := by
  induction h with
  | refl => exact .same _
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact chain ih (nu_ge_self x (nu^[m] c) u w)

theorem wood_seed_zero_eq_send (v : D) : wood seed .z v = send v (.s .z) := by
  rw [wood, send]; rfl

theorem send_succ_le_mu_seed (x : S) (v : D) : Branch x (send v (.s .z)) (mu seed v) := by
  rw [← wood_seed_zero_eq_send]; exact mu_ge_wood_zero x seed v

theorem branch_send_dy_nu_mu_inner (n : ℕ) (x : S) :
    Branch x (send (dy nu mu n seed .z) (.s .z)) O15Gain2.inner := by
  let c := dy nu mu n
  have hc_ge_mu : ∀ u w, Branch x (mu u w) (c u w) := fun u w =>
    nu_iter_ge x mu (Nat.zero_le (2 ^ n)) u w
  have h1 : Branch x (send (c seed .z) (.s .z)) (mu seed (c seed .z)) :=
    send_succ_le_mu_seed x (c seed .z)
  have h2 : Branch x (mu seed (c seed .z)) (c seed (c seed .z)) :=
    hc_ge_mu seed (c seed .z)
  have h3 : Branch x (c seed (c seed .z)) (wood (c seed) .z .z) := by
    rw [wood]; exact .lim (n := 1) (.same _)
  have h4 : Branch x (wood (c seed) .z .z) (mu (c seed) .z) :=
    mu_ge_wood_zero x (c seed) .z
  have h5 : Branch x (mu (c seed) .z) (c (c seed) .z) :=
    hc_ge_mu (c seed) .z
  have h6 : Branch x (c (c seed) .z) (bark c .z seed .z) := by
    rw [bark]; exact .lim (n := 1) (.same _)
  have h7 : Branch x (bark c .z seed .z) (nu c seed .z) :=
    queryB_ge_bark_zero x c .z seed .z
  have h8 : Branch x (nu c seed .z) (dy nu mu (n + 1) seed .z) := by
    have hnu : nu c = nu^[2 ^ n + 1] mu := (Function.iterate_succ_apply' nu (2 ^ n) mu).symm
    rw [hnu]; change Branch x ((nu^[2 ^ n + 1] mu) seed .z) ((nu^[2 ^ (n + 1)] mu) seed .z)
    apply nu_iter_ge x mu
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have h9 : Branch x (dy nu mu (n + 1) seed .z) O15Gain2.inner := by
    rw [O15Gain2.inner]; exact .lim (n := n + 1) (.same _)
  exact chain h1 (chain h2 (chain h3 (chain h4 (chain h5 (chain h6 (chain h7 (chain h8 h9)))))))

theorem strongAll_dy_nu_mu_to_gain2 {t : O} {n : ℕ} (d : StrongAll t (dy nu mu n seed .z)) :
    psiV t 0 ≤ BOCutSeries.gain 2 := by
  calc psiV t 0 ≤ ht (run (send (dy nu mu n seed .z) (.s .z)) .z) := strongAll_to_psiV d
    _ ≤ ht (run O15Gain2.inner .z) := projectRunV (branch_send_dy_nu_mu_inner n .z)
    _ ≤ O9Gain2.mass (ht (run O15Gain2.inner .z)) := O9Gain2.massStrict.id_le _
    _ = BOCutSeries.gain 2 := O15Gain2.blockExact.symm

theorem query_branch_mono {v w : D} {s : S} (h : Branch s v w) (u : U) :
    woodRel s (query u v) (query u w) := by
  intro d
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [query]; exact .lim (n := n) ih
  | ask _ ih => rw [query]; exact .ask ih

theorem queryB_branch_mono {v w : D} {s : S} (h : Branch s v w) (c : C) :
    barkRel s (queryB c v) (queryB c w) := by
  intro u d
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [queryB]; exact .lim (n := n) ih
  | ask _ ih => rw [queryB]; exact .ask ih

/-- Universal `StrongAllFam` test on dialogues `D`. -/
def StrongAllFam (p t : O) (G : Fam D) : Prop :=
  ∀ (A : TestV D) (hA : IsBaseV A) (n : ℕ), (towerV A hA.rel n).1.R p t G

def univD : TestV D where
  r := Branch
  refl := fun _ _ => .same _
  R := StrongAllFam
  join := by
    intro p t P first co A hA n
    have liftPart {b w} (h : Part Branch StrongAllFam P b w) :
        Part (towerV A hA.rel n).1.r (towerV A hA.rel n).1.R P b w := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨L, l A hA n, ?_⟩
      rw [(towerV A hA.rel n).2]; exact s
    obtain ⟨b, bp, w, h⟩ := first
    refine (towerV A hA.rel n).1.join ⟨b, bp, w, liftPart h⟩ ?_
    intro a e pa z hz c
    obtain ⟨q, qa, w', j, s⟩ := co a e pa z hz c
    exact ⟨q, qa, w', j, liftPart s⟩

theorem univD_isBaseV : IsBaseV univD where
  rel := rfl
  zero := startAll
  succ := by
    intro p t P d A hA n
    cases n with
    | zero => exact hA.succ (d A hA 0)
    | succ n =>
      exact riseV (towerV A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerV A hA.rel n).2, request]; exact .lim (n := k) (.same _)) (d A hA (n + 1))

theorem univD_to_base {p t : O} {G : Fam D} (d : univD.R p t G) (A : TestV D) (hA : IsBaseV A) :
    A.R p t G := d A hA 0

theorem strongAll_iff_univD {t : O} {u : D} : StrongAll t u ↔ univD.R 0 t (one u) := Iff.rfl

/-- `woodTest Φ hΦ` tests `U = D → D` against any normal, `HullV`-interpolating target `Φ`. -/
def woodTest (Φ : O → O) (hΦ : InterpΦ Φ) : TestV U where
  r := woodRel
  refl := fun _ _ _ => .same _
  R := fun p t L =>
    ∀ ⦃q β G⦄, p ≤ q → univD.R q (Φ β) G →
      univD.R q (Φ (bill β t)) (pair (fun v u => u v) G L)
  join := by
    intro p t P first co q β G pq d
    have sub {b w} (h : Part woodRel (fun p t L => ∀ ⦃q β G⦄, p ≤ q → univD.R q (Φ β) G →
        univD.R q (Φ (bill β t)) (pair (fun v u => u v) G L)) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part univD.r univD.R (pair (fun v u => u v) G P) c (Φ (bill β w)) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (univD.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univD.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (hΦ.normal.monotone (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u))))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := hΦ.interp e c k hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, Φ (bill β w), m.trans_le (hΦ.normal.monotone (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j)))), sub s (le_max_left ..) (le_max_right ..)⟩

theorem woodScheme (Φ : O → O) (hΦ : InterpΦ Φ) : SchemeV (woodTest Φ hΦ) wood where
  trans := fun h₁ h₂ v => chain (h₁ v) (h₂ v)
  lim := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P d q β G pq r
    have aux (j : ℕ) : ∃ H, univD.R q (Φ (β + ω ^ t * (j : O))) H ∧
        ∀ g, G g → ∀ u, P u → H (u^[j] g) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨G, r, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d pq hr, fun g hg u hu => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh g hg u hu, u, hu, rfl⟩
    have sub (n : ℕ) : Part univD.r univD.R
        (pair (fun v u => u v) G (pair wood P (· = .z))) q (Φ (β + ω ^ t * ((2 ^ n : ℕ) : O))) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨H, hr, ?_⟩
      rintro x _ _ ⟨g, hg, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨_, hh g hg u hu, ?_⟩
      rw [wood]; exact .lim (n := n) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univD.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨j, hj⟩ := dyCof (hΦ.normal.comp ((isNormal_add_right β).comp
      (isNormal_mul_right (opow_pos t omega0_pos)))) hz
    exact ⟨q, qa, _, hj, sub j⟩

def queryTest (Φ : O → O) (hΦ : InterpΦ Φ) : TestV D :=
  promoteV (woodTest Φ hΦ) query Branch (fun _ _ => .same _) (fun h u => query_branch_mono h u)

theorem queryTest_isBaseV (Φ : O → O) (hΦ : InterpΦ Φ) : IsBaseV (queryTest Φ hΦ) where
  rel := rfl
  zero := by
    change LiftV (woodTest Φ hΦ) query _ _ _
    intro p v G _ r
    apply diagonalV (woodScheme Φ hΦ) r
    rintro x _ _ ⟨u, hu, _, rfl, rfl⟩
    refine ⟨u, hu, fun w => ?_⟩
    rw [query]; exact .ask (.same _)
  succ := fun d => riseV (woodTest Φ hΦ) query D.s (fun _ _ _ n _ => by
    rw [query]; exact .lim (n := n) (.same _)) d

/-- Master `mu` amplification theorem: for any `Φ` with `InterpΦ Φ` and `∀ β, E (Φ β)`,
if `L` advances `Φ` by `+1`, then `mu` applied to `L` advances `Φ β` to `Φ (β + Φ β)`. -/
theorem mu_step_woodTest {Φ : O → O} (hΦ : InterpΦ Φ) (hΦE : ∀ β, E (Φ β))
    {p q β : O} {L : Fam U} {G : Fam D} (pq : p ≤ q)
    (hu : (woodTest Φ hΦ).R p 0 L) (hg : univD.R q (Φ β) G) :
    univD.R q (Φ (β + Φ β)) (pair (fun v u => mu u v) G L) := by
  have hq : LiftV (woodTest Φ hΦ) query q (Φ β) G :=
    univD_to_base hg (queryTest Φ hΦ) (queryTest_isBaseV Φ hΦ)
  have hqu : (woodTest Φ hΦ).R q (O13Gain2.bill 0 (Φ β)) (pair query L G) :=
    hq le_rfl ((woodTest Φ hΦ).weaken hu pq le_rfl)
  have hbill : O13Gain2.bill 0 (Φ β) = Φ β := by rw [O13Gain2.bill, zero_add, hΦE β]
  rw [hbill] at hqu
  have hres := hqu le_rfl hg
  have hbill2 : O13Gain2.bill β (Φ β) = β + Φ β := by rw [O13Gain2.bill, hΦE β]
  rw [hbill2] at hres
  apply univD.project hres
  rintro x _ _ ⟨v, hv, u, huL, rfl⟩
  exact ⟨mu u v, ⟨v, hv, query u v, ⟨u, huL, v, hv, rfl⟩, rfl⟩, .same _⟩

/-- `veblen α` satisfies `InterpΦ (veblen α)` for every `α ≥ Ω`. -/
theorem veblen_ge_Omega_of_ge {α : O} (hα : Ω ≤ α) (β : O) : Ω ≤ veblen α β :=
  hα.trans ((veblen_zero_normal.strictMono.id_le α).trans ((isNormal_veblen α).monotone (zero_le (a := _))))

theorem veblen_gt_Omega_of_pos {α : O} (hα : Ω ≤ α) {β : O} (hβ : 0 < β) : Ω < veblen α β :=
  (hα.trans (veblen_zero_normal.strictMono.id_le α)).trans_lt ((isNormal_veblen α).strictMono hβ)

theorem veblen_E_of_ge {α : O} (hα : Ω ≤ α) (β : O) : E (veblen α β) := by
  have hpos : (0 : O) < α := (omega_pos 1).trans_le hα
  simpa [veblen_zero_apply] using veblen_veblen_of_lt (o₁ := 0) (o₂ := α) hpos β

theorem interpΦ_veblen {α : O} (hα : Ω ≤ α) : InterpΦ (veblen α) where
  normal := isNormal_veblen α
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < veblen α (v + ω ^ (y + 1)) :=
      veblen_gt_Omega_of_pos hα (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ veblen α (v + ω ^ (x + 1)) := (isNormal_veblen α).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre ((isNormal_veblen α).comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (veblen_E_of_ge hα _)
        (l₁.trans_le ((isNormal_veblen α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))))
        (l₂.trans_le ((isNormal_veblen α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (veblen_E_of_ge hα _) l⟩
    | @veb α' β' cα' cβ' _ ihβ' =>
      rcases lt_trichotomy (1 + α') α with hlt | heq | hgtα
      · have hβlt : β' < veblen α (v + ω ^ t) :=
          (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
        obtain ⟨y, hy, hc, l⟩ := ihβ' hβlt
        have hfix : veblen (1 + α') (veblen α (v + ω ^ (y + 1))) = veblen α (v + ω ^ (y + 1)) :=
          veblen_veblen_of_lt hlt _
        refine ⟨y, hy, hc, ?_⟩
        rw [vebΩ, ← hfix]
        exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (veblen_E_of_ge hα _) (hgt y) l)
      · have hlt' : Ω + β' < v + ω ^ t := by
          rw [vebΩ, heq] at hz
          exact (isNormal_veblen α).strictMono.lt_iff_lt.mp hz
        obtain ⟨y, hy, hc, l⟩ := interpolateV e (.add .top cβ') p v hlt'
        refine ⟨y, hy, hc, ?_⟩
        rw [vebΩ, heq]
        exact (isNormal_veblen α).strictMono l
      · have hfix : veblen α (vebΩ α' β') = vebΩ α' β' := veblen_veblen_of_lt hgtα _
        have hlt2 : vebΩ α' β' < v + ω ^ t :=
          (isNormal_veblen α).strictMono.lt_iff_lt.mp (by rwa [hfix])
        obtain ⟨y, hy, hc, l⟩ := interpolateV e (.veb cα' cβ') p v hlt2
        exact ⟨y, hy, hc, l.trans_le ((isNormal_veblen α).strictMono.id_le _)⟩
    | @gam β' cβ' _ =>
      rcases le_or_gt (gammaΩ β') α with hle | hgtγ
      · refine ⟨0, p, .zero, ?_⟩
        have hlt0 : veblen α 0 < veblen α (v + ω ^ ((0 : O) + 1)) :=
          (isNormal_veblen α).strictMono (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
        exact (hle.trans (veblen_zero_normal.strictMono.id_le α)).trans_lt hlt0
      · have hfix : veblen α (gammaΩ β') = gammaΩ β' := gammaΩ_fix_veblen hgtγ
        have hlt2 : gammaΩ β' < v + ω ^ t :=
          (isNormal_veblen α).strictMono.lt_iff_lt.mp (by rwa [hfix])
        obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') p v hlt2
        exact ⟨y, hy, hc, l.trans_le ((isNormal_veblen α).strictMono.id_le _)⟩

end BranchAndWood

/-! ### Section 5: Veblen fixed-point arithmetic and `vebReachTest` -/

section VeblenFixedPoints

theorem veblen_mono_left {α₁ α₂ : O} (h : α₁ ≤ α₂) (β : O) : veblen α₁ β ≤ veblen α₂ β := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [← veblen_veblen_of_lt hlt]
    exact (isNormal_veblen α₁).monotone ((isNormal_veblen α₂).strictMono.id_le β)

private theorem iio_countable_of_lt_Omega {y : O} (hy : y < Ω) : Countable (Set.Iio y) := by
  apply Set.countable_coe_iff.mp
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hy)

private theorem normal_apply_le_of_limit {f : O → O} (hf : IsNormal f) {lam B : O}
    (hpos : 0 < lam) (hlim : ∀ x < lam, x + 1 < lam) (hbound : ∀ x < lam, f x ≤ B) :
    f lam ≤ B := by
  by_contra! hgt
  obtain ⟨y, hy, hm⟩ := pre hf hpos hgt
  exact (hm (y + 1) (lt_add_one y)).not_ge (hbound (y + 1) (hlim y hy))

theorem veblen_lt_Omega {α x : O} (hα : α < Ω) (hx : x < Ω) : veblen α x < Ω := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_ne α 0 with rfl | hne
    · rw [veblen_zero_apply]; exact omegaPow hx
    · rw [veblen_of_ne_zero hne]
      haveI : Countable (Set.Iio α) := iio_countable_of_lt_Omega hα
      haveI : Countable (List (Set.Iio α)) := inferInstance
      have hfold : ∀ z < Ω, ∀ l : List (Set.Iio α), l.foldr (fun γ => veblen γ.1) z < Ω := by
        intro z hz l
        induction l with
        | nil => exact hz
        | cons γ l ihl => exact ih γ.1 γ.2 (γ.2.trans hα) ihl
      have hcard : ∀ y < Ω, derivFamily (fun γ : Set.Iio α => veblen γ.1) y < Ω := by
        intro y hy
        induction y using Ordinal.limitRecOn with
        | zero =>
          rw [derivFamily_zero]
          exact Ordinal.iSup_lt_omega_one (hfold 0 (omega_pos 1))
        | add_one y ihy =>
          rw [derivFamily_add_one]
          have h0 : derivFamily (fun γ : Set.Iio α => veblen γ.1) y + 1 < Ω :=
            omegaSucc (ihy ((lt_add_one y).trans hy))
          exact Ordinal.iSup_lt_omega_one (hfold _ h0)
        | limit y ly ihy =>
          haveI : Countable (Set.Iio y) := iio_countable_of_lt_Omega hy
          have hsup : ⨆ z : Set.Iio y, derivFamily (fun γ : Set.Iio α => veblen γ.1) z.1 < Ω :=
            Ordinal.iSup_lt_omega_one fun z => ihy z.1 z.2 (z.2.trans hy)
          have hle : derivFamily (fun γ : Set.Iio α => veblen γ.1) y ≤
              ⨆ z : Set.Iio y, derivFamily (fun γ : Set.Iio α => veblen γ.1) z.1 :=
            normal_apply_le_of_limit (isNormal_derivFamily _) ly.pos (fun z hz => ly.add_one_lt hz)
              (fun z hz => Ordinal.le_iSup
                (fun w : Set.Iio y => derivFamily (fun γ : Set.Iio α => veblen γ.1) w.1) ⟨z, hz⟩)
          exact hle.trans_lt hsup
      exact hcard x hx

theorem veblen_Omega_zero : veblen Ω 0 = Ω := by
  refine le_antisymm ?_ (veblen_zero_normal.strictMono.id_le Ω)
  rw [veblen_of_ne_zero (omega_pos 1).ne', derivFamily_zero]
  refine nfpFamily_le fun l => ?_
  induction l with
  | nil => exact zero_le (a := _)
  | cons γ l ihl =>
    simp only [List.foldr_cons]
    rcases ihl.eq_or_lt with heq | hstrict
    · rw [heq]
      exact normal_apply_le_of_limit (isNormal_veblen γ.1) (omega_pos 1)
        (fun x hx => omegaSucc hx) (fun x hx => (veblen_lt_Omega γ.2 hx).le)
    · exact (veblen_lt_Omega γ.2 hstrict).le

theorem gammaΩ_zero : gammaΩ 0 = Ω := by
  refine le_antisymm ?_ (gammaΩ_ge_Omega 0)
  rw [gammaΩ, add_zero]
  have hfold : ∀ z < Ω, ∀ l : List Unit, l.foldr (fun _ α => veblen α 0) z < Ω := by
    intro z hz l
    induction l with
    | nil => exact hz
    | cons _ l ihl => exact veblen_lt_Omega ihl (omega_pos 1)
  have hlt_Omega : ∀ y < Ω, deriv (fun α => veblen α 0) y < Ω := by
    intro y hy
    induction y using Ordinal.limitRecOn with
    | zero =>
      rw [deriv_zero_right]
      exact Ordinal.iSup_lt_omega_one (hfold 0 (omega_pos 1))
    | add_one y ihy =>
      rw [deriv_add_one]
      have h0 : deriv (fun α => veblen α 0) y + 1 < Ω := omegaSucc (ihy ((lt_add_one y).trans hy))
      exact Ordinal.iSup_lt_omega_one (hfold _ h0)
    | limit y ly ihy =>
      haveI : Countable (Set.Iio y) := iio_countable_of_lt_Omega hy
      have hsup : ⨆ z : Set.Iio y, deriv (fun α => veblen α 0) z.1 < Ω :=
        Ordinal.iSup_lt_omega_one fun z => ihy z.1 z.2 (z.2.trans hy)
      have hle : deriv (fun α => veblen α 0) y ≤ ⨆ z : Set.Iio y, deriv (fun α => veblen α 0) z.1 :=
        normal_apply_le_of_limit (isNormal_deriv (fun α => veblen α 0)) ly.pos
          (fun z hz => ly.add_one_lt hz)
          (fun z hz => Ordinal.le_iSup (fun w : Set.Iio y => deriv (fun α => veblen α 0) w.1) ⟨z, hz⟩)
      exact hle.trans_lt hsup
  exact normal_apply_le_of_limit (isNormal_deriv (fun α => veblen α 0)) (omega_pos 1)
    (fun z hz => omegaSucc hz) (fun z hz => (hlt_Omega z hz).le)

/-- For any positive limit-like `lam` (with `∀ γ < lam, γ + 1 < lam`),
`veblen lam (β + 1) ≤ ⨆ γ : Set.Iio lam, veblen γ.1 (veblen lam β + 1)`. -/
theorem veblen_add_one_le_iSup_of_limit {lam : O} (hpos : 0 < lam)
    (hlim : ∀ γ < lam, γ + 1 < lam) (β : O) :
    veblen lam (β + 1) ≤ ⨆ γ : Set.Iio lam, veblen γ.1 (veblen lam β + 1) := by
  let L := ⨆ γ : Set.Iio lam, veblen γ.1 (veblen lam β + 1)
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hpos⟩⟩
  have hle0 : veblen lam β + 1 ≤ L :=
    ((isNormal_veblen 0).strictMono.id_le _).trans
      (Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (veblen lam β + 1)) ⟨0, hpos⟩)
  have hfix : ∀ γ : Set.Iio lam, veblen γ.1 L = L := by
    intro γ
    refine le_antisymm ?_ ((isNormal_veblen γ.1).strictMono.id_le L)
    rw [Order.IsNormal.map_iSup (isNormal_veblen γ.1) Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun δ => ?_
    rcases lt_or_ge γ.1 δ.1 with hlt | hge
    · rw [veblen_veblen_of_lt hlt]
      exact Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (veblen lam β + 1)) δ
    · have hsucc : γ.1 + 1 < lam := hlim γ.1 γ.2
      have h1 : veblen δ.1 (veblen lam β + 1) ≤ veblen (γ.1 + 1) (veblen lam β + 1) :=
        veblen_mono_left (hge.trans (lt_add_one γ.1).le) _
      calc veblen γ.1 (veblen δ.1 (veblen lam β + 1))
          ≤ veblen γ.1 (veblen (γ.1 + 1) (veblen lam β + 1)) := (isNormal_veblen γ.1).monotone h1
        _ = veblen (γ.1 + 1) (veblen lam β + 1) := veblen_veblen_of_lt (lt_add_one γ.1) _
        _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (veblen lam β + 1)) ⟨γ.1 + 1, hsucc⟩
  conv_lhs => rw [veblen_of_ne_zero hpos.ne', derivFamily_add_one, ← veblen_of_ne_zero hpos.ne']
  refine nfpFamily_le fun l => ?_
  induction l with
  | nil => exact hle0
  | cons γ l ihl =>
    simp only [List.foldr_cons]
    exact ((isNormal_veblen γ.1).monotone ihl).trans_eq (hfix γ)

/-- Interpolation for `veblen (α + ω ^ t) (β + 1)` at `0 < t` and `Ω ≤ α`. -/
theorem interpVebStep {α β t a z : O} (hα : Ω ≤ α) (ht : 0 < t) (e : E a) (d : HullV a z)
    (hz : z < veblen (α + ω ^ t) (β + 1)) :
    ∃ y < t, HullV a y ∧ z < veblen (α + ω ^ (y + 1)) (veblen (α + ω ^ t) β + 1) := by
  let x := veblen (α + ω ^ t) β
  have hαt : Ω ≤ α + ω ^ t := hα.trans le_self_add
  have hlam_pos : 0 < α + ω ^ t := (omega_pos 1).trans_le hαt
  have hlam : ∀ γ < α + ω ^ t, γ + 1 < α + ω ^ t := by
    intro γ hγ
    by_cases hlim : ∀ y < t, y + 1 < t
    · obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_opow one_lt_omega0).strictMono (hlim y hy)))
    · push Not at hlim
      obtain ⟨s, hs, hle⟩ := hlim
      have ht_eq : t = s + 1 := le_antisymm hle (add_one_le_of_lt hs)
      rw [ht_eq, opow_add_one] at hγ ⊢
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos s omega0_pos)))
        omega0_pos hγ
      have hy1 : y + 1 < ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hy
        exact_mod_cast natCast_lt_omega0 (n + 1)
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos s omega0_pos)).strictMono hy1))
  have hx_lt (y : O) : x < veblen (α + ω ^ (y + 1)) (x + 1) :=
    (lt_add_one x).trans_le ((isNormal_veblen _).strictMono.id_le _)
  have hΩ_lt (y : O) : Ω < veblen (α + ω ^ (y + 1)) (x + 1) :=
    (veblen_ge_Omega_of_ge hαt β).trans_lt (hx_lt y)
  have hE (y : O) : E (veblen (α + ω ^ (y + 1)) (x + 1)) :=
    veblen_E_of_ge (hα.trans le_self_add) _
  have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
      veblen (α + ω ^ (y₁ + 1)) (x + 1) ≤ veblen (α + ω ^ (y₂ + 1)) (x + 1) :=
    veblen_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) _
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ α + ω ^ (u + 1) := le_add_self
        _ ≤ veblen (α + ω ^ (u + 1)) 0 := veblen_zero_normal.strictMono.id_le _
        _ ≤ veblen (α + ω ^ (u + 1)) (x + 1) := (isNormal_veblen _).monotone (zero_le (a := _))
    · have hz' := hz.trans_le (veblen_add_one_le_iSup_of_limit hlam_pos hlam β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      exact ⟨y, hy, .old (hy.trans (k.trans_lt hu)),
        hltγ.trans_le (veblen_mono_left (hm (y + 1) (lt_add_one y)).le _)⟩
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @veb α' β' cα' cβ' _ ihβ' =>
    rcases lt_trichotomy (1 + α') (α + ω ^ t) with hlt | heq | hgtα
    · obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateV e (.add .one cα') ht α hlt
      have hβlt : β' < veblen (α + ω ^ t) (β + 1) :=
        (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullV a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullV a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullV a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : 1 + α' < α + ω ^ (y + 1) :=
        l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
      have l₂' : β' < veblen (α + ω ^ (y + 1)) (x + 1) := l₂.trans_le (hmono (le_max_right ..))
      have hfix : veblen (1 + α') (veblen (α + ω ^ (y + 1)) (x + 1)) = veblen (α + ω ^ (y + 1)) (x + 1) :=
        veblen_veblen_of_lt l₁' _
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩ, ← hfix]
      exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
    · refine ⟨0, ht, .zero, ?_⟩
      have hβ' : Ω + β' < β + 1 := by
        rw [vebΩ, heq] at hz; exact (isNormal_veblen _).strictMono.lt_iff_lt.mp hz
      have hle : vebΩ α' β' ≤ x := by
        rw [vebΩ, heq]; exact (isNormal_veblen _).monotone (lt_add_one_iff.mp hβ')
      exact hle.trans_lt (hx_lt 0)
    · refine ⟨0, ht, .zero, ?_⟩
      have hfix : veblen (α + ω ^ t) (vebΩ α' β') = vebΩ α' β' := veblen_veblen_of_lt hgtα _
      have hlt' : vebΩ α' β' < β + 1 :=
        (isNormal_veblen _).strictMono.lt_iff_lt.mp (by rwa [hfix])
      exact ((lt_add_one_iff.mp hlt').trans ((isNormal_veblen _).strictMono.id_le β)).trans_lt (hx_lt 0)
  | @gam β' cβ' _ =>
    rcases lt_trichotomy (gammaΩ β') (α + ω ^ t) with hlt | heq | hgtγ
    · obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') ht α hlt
      exact ⟨y, hy, hc, l.trans_le ((veblen_zero_normal.strictMono.id_le _).trans
        ((isNormal_veblen _).monotone (zero_le (a := _))))⟩
    · refine ⟨0, ht, .zero, ?_⟩
      have hle : gammaΩ β' ≤ x := by
        rw [heq]; exact (veblen_zero_normal.strictMono.id_le _).trans
          ((isNormal_veblen _).monotone (zero_le (a := _)))
      exact hle.trans_lt (hx_lt 0)
    · refine ⟨0, ht, .zero, ?_⟩
      have hfix : veblen (α + ω ^ t) (gammaΩ β') = gammaΩ β' := gammaΩ_fix_veblen hgtγ
      have hlt' : gammaΩ β' < β + 1 :=
        (isNormal_veblen _).strictMono.lt_iff_lt.mp (by rwa [hfix])
      exact ((lt_add_one_iff.mp hlt').trans ((isNormal_veblen _).strictMono.id_le β)).trans_lt (hx_lt 0)

theorem interpΦ_veblen_zero_shift {α : O} (hα : Ω ≤ α) :
    InterpΦ (fun γ => veblen (α + γ) 0) where
  normal := veblen_zero_normal.comp (isNormal_add_right α)
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < veblen (α + (v + ω ^ (y + 1))) 0 := by
      have hpos : (0 : O) < v + ω ^ (y + 1) := lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self
      calc Ω ≤ α := hα
        _ < α + (v + ω ^ (y + 1)) := lt_add_of_pos_right α hpos
        _ ≤ veblen (α + (v + ω ^ (y + 1))) 0 := veblen_zero_normal.strictMono.id_le _
    have hE (y : O) : E (veblen (α + (v + ω ^ (y + 1))) 0) :=
      veblen_E_of_ge (hα.trans le_self_add) 0
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | @old u hu =>
      rcases lt_or_ge u t with k | k
      · refine ⟨u, k, .old hu, ?_⟩
        calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (u + 1) := le_add_self
          _ ≤ α + (v + ω ^ (u + 1)) := le_add_self
          _ ≤ veblen (α + (v + ω ^ (u + 1))) 0 := veblen_zero_normal.strictMono.id_le _
      · obtain ⟨y, u', m⟩ := pre ((veblen_zero_normal.comp (isNormal_add_right α)).comp
          ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u', .old (u'.trans (k.trans_lt hu)), m _ (lt_add_one _)⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (hE _)
        (l₁.trans_le (veblen_zero_normal.monotone (add_le_add le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl))))))
        (l₂.trans_le (veblen_zero_normal.monotone (add_le_add le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl))))))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
    | @veb α' β' cα' cβ' _ ihβ' =>
      have hαlt : 1 + α' < α + (v + ω ^ t) := by
        by_contra! hle
        exact hz.not_ge ((veblen_zero_normal.monotone hle).trans ((isNormal_veblen (1 + α')).monotone (zero_le (a := _))))
      have hαlt' : 1 + α' < α + v + ω ^ t := by rwa [add_assoc]
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateV e (.add .one cα') p (α + v) hαlt'
      have hβlt : β' < veblen (α + (v + ω ^ t)) 0 :=
        (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullV a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullV a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullV a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : 1 + α' < α + (v + ω ^ (y + 1)) := by
        rw [← add_assoc]
        exact l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
      have l₂' : β' < veblen (α + (v + ω ^ (y + 1))) 0 :=
        l₂.trans_le (veblen_zero_normal.monotone (add_le_add le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))))
      have hfix : veblen (1 + α') (veblen (α + (v + ω ^ (y + 1))) 0) = veblen (α + (v + ω ^ (y + 1))) 0 :=
        veblen_veblen_of_lt l₁' 0
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩ, ← hfix]
      exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (hE y) (hgt y) l₂')
    | @gam β' cβ' _ =>
      have hlt' : gammaΩ β' < α + v + ω ^ t := by
        rw [add_assoc]
        exact veblen_zero_normal.strictMono.lt_iff_lt.mp (by rwa [gammaΩ_fix_veblen_zero])
      obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') p (α + v) hlt'
      refine ⟨y, hy, hc, ?_⟩
      rw [add_assoc] at l
      exact l.trans_le (veblen_zero_normal.strictMono.id_le _)

/-! ### Section 5b: `nextVeb`, `nextVebTest`, and the `C_k := nu^[k] mu` tower -/

/-- Least common fixed point of `{veblen δ | δ < γ}` strictly above `β`. -/
noncomputable def nextVeb (γ β : O) : O :=
  nfpFamily (fun δ : Set.Iio γ => veblen δ.1) (β + 1)

theorem lt_nextVeb (γ β : O) : β < nextVeb γ β :=
  (lt_add_one β).trans_le (le_nfpFamily _ _)

theorem add_one_le_nextVeb (γ β : O) : β + 1 ≤ nextVeb γ β :=
  le_nfpFamily _ _

theorem veblen_nextVeb {γ β δ : O} (h : δ < γ) : veblen δ (nextVeb γ β) = nextVeb γ β := by
  refine le_antisymm ?_ ((isNormal_veblen δ).strictMono.id_le _)
  rw [nextVeb, nfpFamily, Order.IsNormal.map_iSup (isNormal_veblen δ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun l => ?_
  exact Ordinal.le_iSup (fun l : List (Set.Iio γ) => l.foldr (fun x => veblen x.1) (β + 1)) (⟨δ, h⟩ :: l)

theorem nextVeb_le_of_fix {γ β x : O} (hβ : β + 1 ≤ x)
    (hfix : ∀ δ < γ, veblen δ x = x) : nextVeb γ β ≤ x := by
  refine nfpFamily_le fun l => ?_
  induction l with
  | nil => exact hβ
  | cons δ l ihl =>
    simp only [List.foldr_cons]
    exact ((isNormal_veblen δ.1).monotone ihl).trans_eq (hfix δ.1 δ.2)

theorem nextVeb_mono_left {γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) (β : O) : nextVeb γ₁ β ≤ nextVeb γ₂ β :=
  nextVeb_le_of_fix (add_one_le_nextVeb γ₂ β) (fun _ hδ => veblen_nextVeb (hδ.trans_le h))

theorem nextVeb_E {γ β : O} (hγ : 0 < γ) : E (nextVeb γ β) := by
  simpa [veblen_zero_apply] using veblen_nextVeb (β := β) hγ

theorem nextVeb_add_one_eq_nfp (α β : O) :
    nextVeb (α + 1) β = ⨆ n : ℕ, (veblen α)^[n] (β + 1) := by
  refine le_antisymm ?_ ?_
  · let L := ⨆ n : ℕ, (veblen α)^[n] (β + 1)
    have h0 : β + 1 ≤ L := Ordinal.le_iSup (fun n : ℕ => (veblen α)^[n] (β + 1)) 0
    have hfixα : veblen α L = L := by
      refine le_antisymm ?_ ((isNormal_veblen α).strictMono.id_le L)
      rw [Order.IsNormal.map_iSup (isNormal_veblen α) Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      rw [← Function.iterate_succ_apply' (veblen α) n (β + 1)]
      exact Ordinal.le_iSup (fun n : ℕ => (veblen α)^[n] (β + 1)) (n + 1)
    refine nextVeb_le_of_fix h0 fun δ hδ => ?_
    rcases (lt_add_one_iff.mp hδ).eq_or_lt with rfl | hlt
    · exact hfixα
    · change veblen δ L = L
      rw [← hfixα, veblen_veblen_of_lt hlt]
  · refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero => exact add_one_le_nextVeb (α + 1) β
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((isNormal_veblen α).monotone ih).trans_eq (veblen_nextVeb (lt_add_one α))

theorem nextVeb_one_eq_nfp (β : O) :
    nextVeb 1 β = ⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (β + 1) := by
  have h1 : (1 : O) = 0 + 1 := (zero_add 1).symm
  conv_lhs => rw [h1, nextVeb_add_one_eq_nfp]
  congr 1; funext n; congr 1; funext x; exact veblen_zero_apply x

theorem nextVeb_veblen {γ : O} (hγ : 0 < γ) (δ : O) :
    nextVeb γ (veblen γ δ) = veblen γ (δ + 1) := by
  rw [veblen_of_ne_zero hγ.ne', derivFamily_add_one, ← veblen_of_ne_zero hγ.ne', nextVeb]

theorem nextVeb_le_iSup_of_limit {lam : O} (hpos : 0 < lam)
    (hlim : ∀ γ < lam, γ + 1 < lam) (β : O) :
    nextVeb lam β ≤ ⨆ γ : Set.Iio lam, veblen γ.1 (β + 1) := by
  let L := ⨆ γ : Set.Iio lam, veblen γ.1 (β + 1)
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hpos⟩⟩
  have h0 : β + 1 ≤ L :=
    ((isNormal_veblen 0).strictMono.id_le _).trans
      (Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (β + 1)) ⟨0, hpos⟩)
  refine nextVeb_le_of_fix h0 fun γ hγ => ?_
  refine le_antisymm ?_ ((isNormal_veblen γ).strictMono.id_le L)
  rw [Order.IsNormal.map_iSup (isNormal_veblen γ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun δ => ?_
  rcases lt_or_ge γ δ.1 with hlt | hge
  · rw [veblen_veblen_of_lt hlt]
    exact Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (β + 1)) δ
  · have hsucc : γ + 1 < lam := hlim γ hγ
    have h1 : veblen δ.1 (β + 1) ≤ veblen (γ + 1) (β + 1) :=
      veblen_mono_left (hge.trans (lt_add_one γ).le) _
    calc veblen γ (veblen δ.1 (β + 1))
        ≤ veblen γ (veblen (γ + 1) (β + 1)) := (isNormal_veblen γ).monotone h1
      _ = veblen (γ + 1) (β + 1) := veblen_veblen_of_lt (lt_add_one γ) _
      _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => veblen γ.1 (β + 1)) ⟨γ + 1, hsucc⟩

theorem veblen_Omega_of_lt {α : O} (hα : α < Ω) : veblen α Ω = Ω := by
  refine le_antisymm ?_ ((isNormal_veblen α).strictMono.id_le Ω)
  exact normal_apply_le_of_limit (isNormal_veblen α) (omega_pos 1)
    (fun z hz => omegaSucc hz) (fun z hz => (veblen_lt_Omega hα hz).le)

theorem exists_veblen_eq_of_fix {α x : O} (hα : 0 < α)
    (hfix : ∀ δ < α, veblen δ x = x) : ∃ γ, veblen α γ = x := by
  let S : Set O := {γ | x ≤ veblen α γ}
  have hne : S.Nonempty := ⟨x, (isNormal_veblen α).strictMono.id_le x⟩
  have hmem : x ≤ veblen α (sInf S) := csInf_mem hne
  refine ⟨sInf S, le_antisymm ?_ hmem⟩
  generalize hγeq : sInf S = γ
  rw [hγeq] at hmem
  by_contra! hlt
  induction γ using Ordinal.limitRecOn with
  | zero =>
    have h0 : veblen α 0 ≤ x := by
      rw [veblen_of_ne_zero hα.ne', derivFamily_zero]
      refine nfpFamily_le fun l => ?_
      induction l with
      | nil => exact zero_le (a := x)
      | cons δ l ihl =>
        simp only [List.foldr_cons]
        exact ((isNormal_veblen δ.1).monotone ihl).trans_eq (hfix δ.1 δ.2)
    exact hlt.not_ge h0
  | add_one γ' _ =>
    have hlt' : veblen α γ' < x := by
      by_contra! hge
      have hle' : sInf S ≤ γ' := csInf_le (OrderBot.bddBelow S) hge
      rw [hγeq] at hle'
      exact (lt_add_one γ').not_ge hle'
    have h1 : veblen α (γ' + 1) ≤ x := by
      rw [← nextVeb_veblen hα]
      exact nextVeb_le_of_fix (add_one_le_of_lt hlt') hfix
    exact hlt.not_ge h1
  | limit γ' hlim _ =>
    have hle' : veblen α γ' ≤ x :=
      normal_apply_le_of_limit (isNormal_veblen α) hlim.pos
        (fun z hz => hlim.add_one_lt hz)
        (fun z hz => by
          by_contra! hgt
          have hle_z : sInf S ≤ z := csInf_le (OrderBot.bddBelow S) hgt.le
          rw [hγeq] at hle_z
          exact hz.not_ge hle_z)
    exact hlt.not_ge hle'

/-- Interpolation for `nextVeb (α + ω ^ t) β` at `1 ≤ α`, `Ω ≤ β`, and `0 < t`. -/
theorem interpNextVeb {α β t a z : O} (hα : 1 ≤ α) (hβ : Ω ≤ β) (ht : 0 < t)
    (e : E a) (d : HullV a z) (hz : z < nextVeb (α + ω ^ t) β) :
    ∃ y < t, HullV a y ∧ z < nextVeb (α + ω ^ (y + 1)) β := by
  have hαt_pos : 0 < α + ω ^ t := lt_of_lt_of_le (zero_lt_one) (hα.trans le_self_add)
  have hlam : ∀ γ < α + ω ^ t, γ + 1 < α + ω ^ t := by
    intro γ hγ
    by_cases hlim : ∀ y < t, y + 1 < t
    · obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_opow one_lt_omega0).strictMono (hlim y hy)))
    · push Not at hlim
      obtain ⟨s, hs, hle⟩ := hlim
      have ht_eq : t = s + 1 := le_antisymm hle (add_one_le_of_lt hs)
      rw [ht_eq, opow_add_one] at hγ ⊢
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos s omega0_pos)))
        omega0_pos hγ
      have hy1 : y + 1 < ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hy
        exact_mod_cast natCast_lt_omega0 (n + 1)
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos s omega0_pos)).strictMono hy1))
  have hΩ_lt (y : O) : Ω < nextVeb (α + ω ^ (y + 1)) β := hβ.trans_lt (lt_nextVeb _ β)
  have hE (y : O) : E (nextVeb (α + ω ^ (y + 1)) β) :=
    nextVeb_E (lt_of_lt_of_le zero_lt_one (hα.trans le_self_add))
  have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
      nextVeb (α + ω ^ (y₁ + 1)) β ≤ nextVeb (α + ω ^ (y₂ + 1)) β :=
    nextVeb_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) β
  have hlim_y (y : O) : ∀ γ < α + ω ^ (y + 1), γ + 1 < α + ω ^ (y + 1) := by
    intro γ hγ
    rw [opow_add_one] at hγ ⊢
    obtain ⟨w, hw, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos y omega0_pos)))
      omega0_pos hγ
    have hw1 : w + 1 < ω := by
      obtain ⟨n, rfl⟩ := lt_omega0.mp hw
      exact_mod_cast natCast_lt_omega0 (n + 1)
    exact (add_one_le_of_lt (hm (w + 1) (lt_add_one w))).trans_lt
      ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos y omega0_pos)).strictMono hw1))
  have hlt_of_lt_idx {y γ : O} (hγ : γ < α + ω ^ (y + 1)) : γ < nextVeb (α + ω ^ (y + 1)) β := by
    have hγ1 : γ + 1 < α + ω ^ (y + 1) := hlim_y y γ hγ
    calc γ < γ + 1 := lt_add_one γ
      _ ≤ veblen (γ + 1) 0 := veblen_zero_normal.strictMono.id_le _
      _ ≤ veblen (γ + 1) (nextVeb (α + ω ^ (y + 1)) β) := (isNormal_veblen _).monotone (zero_le (a := _))
      _ = nextVeb (α + ω ^ (y + 1)) β := veblen_nextVeb hγ1
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, hlt_of_lt_idx ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ α + ω ^ (u + 1) := le_add_self
    · have hz' := hz.trans_le (nextVeb_le_iSup_of_limit hαt_pos hlam β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      have hγ' : γ < α + ω ^ (y + 1) := hm (y + 1) (lt_add_one y)
      refine ⟨y, hy, .old (hy.trans (k.trans_lt hu)), ?_⟩
      calc u < veblen γ (β + 1) := hltγ
        _ ≤ veblen γ (nextVeb (α + ω ^ (y + 1)) β) := (isNormal_veblen γ).monotone (add_one_le_nextVeb _ β)
        _ = nextVeb (α + ω ^ (y + 1)) β := veblen_nextVeb hγ'
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @veb α' β' cα' cβ' _ ihβ' =>
    rcases lt_or_ge (1 + α') (α + ω ^ t) with hlt | hge
    · obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateV e (.add .one cα') ht α hlt
      have hβlt : β' < nextVeb (α + ω ^ t) β :=
        (le_add_self.trans ((isNormal_veblen (1 + α')).strictMono.id_le _)).trans_lt hz
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullV a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullV a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullV a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : 1 + α' < α + ω ^ (y + 1) :=
        l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
      have l₂' : β' < nextVeb (α + ω ^ (y + 1)) β := l₂.trans_le (hmono (le_max_right ..))
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩ, ← veblen_nextVeb l₁']
      exact (isNormal_veblen (1 + α')).strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
    · refine ⟨0, ht, .zero, ?_⟩
      have hle : vebΩ α' β' ≤ β := by
        by_contra! hgt
        have hfix : ∀ δ < α + ω ^ t, veblen δ (vebΩ α' β') = vebΩ α' β' :=
          fun δ hδ => veblen_veblen_of_lt (hδ.trans_le hge) _
        exact hz.not_ge (nextVeb_le_of_fix (add_one_le_of_lt hgt) hfix)
      exact hle.trans_lt (lt_nextVeb _ β)
  | @gam β' cβ' _ =>
    rcases lt_or_ge (gammaΩ β') (α + ω ^ t) with hlt | hge
    · obtain ⟨y, hy, hc, l⟩ := interpolateV e (.gam cβ') ht α hlt
      exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
    · refine ⟨0, ht, .zero, ?_⟩
      have hle : gammaΩ β' ≤ β := by
        by_contra! hgt
        have hfix : ∀ δ < α + ω ^ t, veblen δ (gammaΩ β') = gammaΩ β' :=
          fun δ hδ => gammaΩ_fix_veblen (hδ.trans_le hge)
        exact hz.not_ge (nextVeb_le_of_fix (add_one_le_of_lt hgt) hfix)
      exact hle.trans_lt (lt_nextVeb _ β)

/-- `InterpΦ id` (the identity function on ordinals). -/
theorem interpΦ_id : InterpΦ id where
  normal := Order.IsNormal.id
  interp := fun e d p hz => interpolateV e d p _ hz

/-- `seed` (`fun v => send v .z`) advances `univD` by at least `+1` everywhere
(in fact from `β` to `bill β β`, via `request` in the `towerV` hierarchy). -/
theorem woodTest_id_seed : (woodTest id interpΦ_id).R 0 0 (one seed) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero, id_eq]
  have hreq : univD.R q (O13Gain2.bill β β) (pair request G G) := by
    intro A hA n
    exact d A hA (n + 1) le_rfl (d A hA n)
  have hle : β + 1 ≤ O13Gain2.bill β β :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos β omega0_pos))
  apply univD.project (univD.weaken hreq le_rfl hle)
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨request v v, ⟨v, hv, v, hv, rfl⟩, ?_⟩
  change Branch x (request v v) (send v .z)
  rw [send]
  exact .ask (.same _)

/-- `mu seed` maps `univD.R q β G` to `univD.R q (β + ω ^ (ω ^ β))`. -/
theorem mu_seed_step {q β : O} {G : Fam D} (d : univD.R q β G) :
    univD.R q (β + ω ^ (ω ^ β)) (pair (fun v u => mu u v) G (one seed)) := by
  have hq : LiftV (woodTest id interpΦ_id) query q β G :=
    univD_to_base d (queryTest id interpΦ_id) (queryTest_isBaseV id interpΦ_id)
  have hqu := hq le_rfl ((woodTest id interpΦ_id).weaken woodTest_id_seed (zero_le (a := q)) le_rfl)
  rw [O13Gain2.bill, zero_add] at hqu
  have hres := hqu le_rfl d
  rw [O13Gain2.bill, id_eq] at hres
  apply univD.project hres
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  exact ⟨mu seed v, ⟨v, hv, query seed v, ⟨seed, rfl, v, hv, rfl⟩, rfl⟩, .same _⟩

/-- Uniform `nextVeb`-advancing property on `U = D → D`. -/
def nextVebWood (γ : O) (p : O) (L : Fam U) : Prop :=
  ∀ ⦃q β G⦄, p ≤ q → Ω ≤ β → univD.R q β G →
    univD.R q (nextVeb γ β) (pair (fun v u => u v) G L)

/-- The `nu`-iteration tower `C_k := nu^[k] mu`. -/
def C_iter (k : ℕ) : C := nu^[k] mu

theorem C_iter_le_of_le {j k : ℕ} (h : j ≤ k) (x : S) (u : U) (w : D) :
    Branch x (C_iter j u w) (C_iter k u w) :=
  nu_iter_ge x mu h u w

theorem C_double_le_succ (k : ℕ) (x : S) (u : U) (w : D) :
    Branch x (C_iter k (C_iter k u) w) (C_iter (k + 1) u w) := by
  have h1 : Branch x (C_iter k (C_iter k u) w) (bark (C_iter k) .z u w) := by
    rw [bark]; exact .lim (n := 1) (.same _)
  have h2 : Branch x (bark (C_iter k) .z u w) (nu (C_iter k) u w) :=
    queryB_ge_bark_zero x (C_iter k) w u w
  have hsucc : C_iter (k + 1) = nu (C_iter k) := Function.iterate_succ_apply' nu k mu
  rw [hsucc]
  exact chain h1 h2

/-- `wood (mu seed) .z` (hence `C_iter 1 seed`) satisfies `nextVebWood 1 0`. -/
theorem C1_seed_nextVebWood : nextVebWood 1 0 (one (C_iter 1 seed)) := by
  intro q β _G _ _ d
  let f : O → O := fun y => y + ω ^ (ω ^ y)
  have hf_ge_succ (y : O) : y + 1 ≤ f y :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  have hf_ge_opow (y : O) : ω ^ y ≤ f y :=
    (opow_le_opow_right omega0_pos (right_le_opow y one_lt_omega0)).trans le_add_self
  have aux (k : ℕ) : ∃ H, univD.R q (f^[k] β) H ∧ ∀ g, _G g → H ((mu seed)^[k] g) := by
    induction k with
    | zero => exact ⟨_G, d, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, mu_seed_step hr, fun g hg => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu seed)^[k] g, hh g hg, seed, rfl, rfl⟩
  have hpow_le (k : ℕ) : (fun x : O => ω ^ x)^[k] (β + 1) ≤ f^[k + 1] β := by
    induction k with
    | zero => exact hf_ge_succ β
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (k + 1) β]
      exact (opow_le_opow_right omega0_pos ih).trans (hf_ge_opow _)
  have sub (n : ℕ) : Part univD.r univD.R
      (pair (fun v u => u v) _G (one (C_iter 1 seed))) q (f^[2 ^ n] β) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    refine ⟨(mu seed)^[2 ^ n] g, hh g hg, ?_⟩
    have h1 : Branch x ((mu seed)^[2 ^ n] g) (wood (mu seed) .z g) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (mu seed) .z g) (mu (mu seed) g) := mu_ge_wood_zero x (mu seed) g
    have h3 : Branch x (mu (mu seed) g) (C_iter 1 seed g) := C_double_le_succ 0 x seed g
    exact chain h1 (chain h2 h3)
  have hmono_iter : ∀ {j k : ℕ}, j ≤ k → f^[j] β ≤ f^[k] β := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans le_self_add
  rw [nextVeb_one_eq_nfp]
  refine univD.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  exact ⟨q, qa, _, hk.trans_le ((hpow_le k).trans (hmono_iter hle)), sub (k + 1)⟩

/-- Helper: `nextVebWood α p L` implies `(woodTest (vebΩ (α - 1))).R p 0 L` for `1 ≤ α`. -/
theorem nextVebWood_to_woodTest_vebΩ {α p : O} {L : Fam U} (hα : 1 ≤ α)
    (hL : nextVebWood α p L) :
    (woodTest (vebΩ (α - 1)) (interpΦ_vebΩ (α - 1))).R p 0 L := by
  intro q γ G pq d
  have hα_eq : 1 + (α - 1) = α := Ordinal.add_sub_cancel_of_le hα
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rw [O13Gain2.bill, opow_zero]
  have hres := hL pq (vebΩ_ge_Omega (α - 1) γ) d
  have heq : nextVeb α (vebΩ (α - 1) γ) = vebΩ (α - 1) (γ + 1) := by
    rw [vebΩ, vebΩ, hα_eq, ← add_assoc]
    exact nextVeb_veblen hα_pos (Ω + γ)
  rwa [heq] at hres

/-- Helper: `nextVebWood α p L` implies `(woodTest (veblen α)).R p 0 L` for `Ω ≤ α`. -/
theorem nextVebWood_to_woodTest_veblen {α p : O} {L : Fam U} (hα : Ω ≤ α)
    (hL : nextVebWood α p L) :
    (woodTest (veblen α) (interpΦ_veblen hα)).R p 0 L := by
  intro q γ G pq d
  have hα_pos : 0 < α := (omega_pos 1).trans_le hα
  rw [O13Gain2.bill, opow_zero]
  have hres := hL pq (veblen_ge_Omega_of_ge hα γ) d
  rwa [nextVeb_veblen hα_pos γ] at hres

/-- Derivative step on `nextVebWood`: `mu (mu ·)` advances `nextVebWood α` to `nextVebWood (α + 1)`
for every `α ≥ 1`. -/
theorem nextVebWood_mu_mu {α p : O} {L : Fam U} (hα : 1 ≤ α) (hL : nextVebWood α p L) :
    nextVebWood (α + 1) p (pair (fun u _ => mu (mu u)) L (· = (D.z : D))) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  intro q β G pq hβ d
  let x₀ := nextVeb α β
  have hx₀_ge : β + 1 ≤ x₀ := add_one_le_nextVeb α β
  have hx₀_gt_Ω : Ω < x₀ := hβ.trans_lt (lt_nextVeb α β)
  obtain ⟨δ₀, hδ₀⟩ := exists_veblen_eq_of_fix (x := x₀) hα_pos (fun δ hδ => veblen_nextVeb hδ)
  -- Step 1: `mu u` maps `G` at `β` to `H₁` at `x₀`.
  have hstep1 : univD.R q x₀ (pair (fun v u => mu u v) G L) := by
    apply univD.project (hL pq hβ d)
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
  -- Build an iterator `g : O → O` with `g 0 = x₀` and `g (k+1) ≥ veblen α (g k)`
  -- such that `(mu u)^[k+1]` reaches `g k`.
  have hiter : ∃ g : ℕ → O, g 0 = x₀ ∧ (∀ k, veblen α (g k) ≤ g (k + 1)) ∧
      (∀ k, g k ≤ g (k + 1)) ∧
      (∀ k, ∃ H, univD.R q (g k) H ∧ ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v)) := by
    rcases lt_or_ge α Ω with hαlt | hαge
    · have hΩlt : Ω < δ₀ := by
        by_contra! hle
        have h1 : x₀ ≤ Ω := by
          rw [← hδ₀]
          exact ((isNormal_veblen α).monotone hle).trans_eq (veblen_Omega_of_lt hαlt)
        exact hx₀_gt_Ω.not_ge h1
      let γ₀ := δ₀ - Ω
      have hα_eq : 1 + (α - 1) = α := Ordinal.add_sub_cancel_of_le hα
      have hveb_eq (γ : O) : vebΩ (α - 1) γ = veblen α (Ω + γ) := by rw [vebΩ, hα_eq]
      have hγ₀ : vebΩ (α - 1) γ₀ = x₀ := by
        rw [hveb_eq, Ordinal.add_sub_cancel_of_le hΩlt.le, hδ₀]
      let seq : ℕ → O := Nat.rec γ₀ (fun _ γ => γ + vebΩ (α - 1) γ)
      refine ⟨fun k => vebΩ (α - 1) (seq k), hγ₀, ?_, ?_, ?_⟩
      · intro k
        change veblen α (vebΩ (α - 1) (seq k)) ≤ vebΩ (α - 1) (seq k + vebΩ (α - 1) (seq k))
        rw [hveb_eq (seq k + vebΩ (α - 1) (seq k))]
        exact (isNormal_veblen α).monotone (le_add_self.trans le_add_self)
      · intro k
        change vebΩ (α - 1) (seq k) ≤ vebΩ (α - 1) (seq k + vebΩ (α - 1) (seq k))
        exact (interpΦ_vebΩ (α - 1)).normal.monotone le_self_add
      · intro k
        induction k with
        | zero =>
          refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
          change univD.R q (vebΩ (α - 1) γ₀) _
          rwa [hγ₀]
        | succ k ih =>
          obtain ⟨H, hr, hh⟩ := ih
          have hwt := nextVebWood_to_woodTest_vebΩ hα hL
          have hr' := mu_step_woodTest (interpΦ_vebΩ (α - 1)) (vebΩ_E (α - 1)) pq hwt hr
          refine ⟨_, hr', fun v hv u hu => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
    · let seq : ℕ → O := Nat.rec δ₀ (fun _ δ => δ + veblen α δ)
      refine ⟨fun k => veblen α (seq k), hδ₀, ?_, ?_, ?_⟩
      · intro k
        change veblen α (veblen α (seq k)) ≤ veblen α (seq k + veblen α (seq k))
        exact (isNormal_veblen α).monotone le_add_self
      · intro k
        change veblen α (seq k) ≤ veblen α (seq k + veblen α (seq k))
        exact (isNormal_veblen α).monotone le_self_add
      · intro k
        induction k with
        | zero =>
          refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
          change univD.R q (veblen α δ₀) _
          rwa [hδ₀]
        | succ k ih =>
          obtain ⟨H, hr, hh⟩ := ih
          have hwt := nextVebWood_to_woodTest_veblen hαge hL
          have hr' := mu_step_woodTest (interpΦ_veblen hαge) (veblen_E_of_ge hαge) pq hwt hr
          refine ⟨_, hr', fun v hv u hu => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  obtain ⟨g, hg0, hgstep, hgmono, hguniv⟩ := hiter
  have hveb_le (k : ℕ) : (veblen α)^[k] (β + 1) ≤ g k := by
    induction k with
    | zero => rw [hg0]; exact hx₀_ge
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((isNormal_veblen α).monotone ih).trans (hgstep k)
  have hg_le_of_le {j k : ℕ} (h : j ≤ k) : g j ≤ g k := by
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hgmono m)
  have sub (n : ℕ) : Part univD.r univD.R
      (pair (fun v u => u v) G (pair (fun u _ => mu (mu u)) L (· = (D.z : D)))) q (g (2 ^ n - 1)) := by
    obtain ⟨H, hr, hh⟩ := hguniv (2 ^ n - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(mu u)^[2 ^ n] v, hpow ▸ hh v hv u hu, ?_⟩
    have h1 : Branch x ((mu u)^[2 ^ n] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    exact chain h1 (mu_ge_wood_zero x (mu u) v)
  rw [nextVeb_add_one_eq_nfp]
  refine univD.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q, qa, _, hk.trans_le ((hveb_le k).trans (hg_le_of_le hle)), sub (k + 1)⟩

/-- `nextVebTest` tests `C = U → U` as a Veblen-index transformer on `nextVebWood`. -/
def nextVebTest : TestV C where
  r := barkRel
  refl := fun _ _ _ _ => .same _
  R := fun p t K =>
    ∀ ⦃q α L⦄, p ≤ q → 1 ≤ α → nextVebWood α q L →
      nextVebWood (bill α t) q (pair (fun u c => c u) L K)
  join := by
    intro p t P first co q α L pq hα hL q' β G qq' hβ d
    have sub {b w} (h : Part barkRel
        (fun p t K => ∀ ⦃q α L⦄, p ≤ q → 1 ≤ α → nextVebWood α q L →
          nextVebWood (bill α t) q (pair (fun u c => c u) L K)) P b w)
        {c} (bc : b ≤ c) (qc : q' ≤ c) :
        Part univD.r univD.R (pair (fun v u => u v) G (pair (fun u c => c u) L P))
          c (nextVeb (bill α w) β) := by
      obtain ⟨K, hk, s⟩ := h
      have hL' : nextVebWood α c L := fun q'' β'' G'' cq'' hβ'' d'' =>
        hL (qq'.trans (qc.trans cq'')) hβ'' d''
      refine ⟨_, hk bc hα hL' le_rfl hβ (univD.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, y, hy, rfl⟩, rfl⟩
      obtain ⟨k, hkK, le⟩ := s (bc.trans hx) hy
      exact ⟨k u v, ⟨v, hv, k u, ⟨u, hu, k, hkK, rfl⟩, rfl⟩, le u v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univD.join ⟨q', le_rfl, _, sub h (bp.trans (pq.trans qq')) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q', qa, _, hz.trans_le (nextVeb_mono_left (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u)))) β),
        sub h (bp.trans (pq.trans qq')) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpNextVeb hα hβ k e c hz
    obtain ⟨b, ba, w, j, s⟩ := co a e ((pq.trans qq').trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, nextVeb (bill α w) β,
      m.trans_le (nextVeb_mono_left (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (add_one_le_of_lt j))) β),
      sub s (le_max_left ..) (le_max_right ..)⟩

theorem nextVebScheme : SchemeV nextVebTest bark where
  trans := fun h₁ h₂ u v => chain (h₁ u v) (h₂ u v)
  lim := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P d q α L pq hα hL q' β G qq' hβ dG
    have aux (j : ℕ) : ∃ M, nextVebWood (α + ω ^ t * (j : O)) q' M ∧
        ∀ u, L u → ∀ c, P c → M (c^[j] u) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨L, fun q'' β'' G'' cq'' => hL (qq'.trans cq''), fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨M, hM, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d (pq.trans qq') (hα.trans le_self_add) hM, fun u hu c hc => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh u hu c hc, c, hc, rfl⟩
    have sub (n : ℕ) : Part univD.r univD.R
        (pair (fun v u => u v) G (pair (fun u c => c u) L (pair bark P (· = .z))))
        q' (nextVeb (α + ω ^ t * ((2 ^ n : ℕ) : O)) β) := by
      obtain ⟨M, hM, hh⟩ := aux (2 ^ n)
      refine ⟨_, hM le_rfl hβ dG, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c^[2 ^ n] u v, ⟨v, hv, c^[2 ^ n] u, hh u hu c hc, rfl⟩, ?_⟩
      rw [bark]; exact .lim (n := n) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univD.join ⟨q', le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    have hlam_pos : 0 < α + ω ^ t * ω := lt_of_lt_of_le zero_lt_one (hα.trans le_self_add)
    have hlam : ∀ γ < α + ω ^ t * ω, γ + 1 < α + ω ^ t * ω := by
      intro γ hγ
      obtain ⟨w, hw, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos)))
        omega0_pos hγ
      have hw1 : w + 1 < ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hw
        exact_mod_cast natCast_lt_omega0 (n + 1)
      exact (add_one_le_of_lt (hm (w + 1) (lt_add_one w))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos t omega0_pos)).strictMono hw1))
    have hz' := hz.trans_le (nextVeb_le_iSup_of_limit hlam_pos hlam β)
    obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
    obtain ⟨j, hj⟩ := dyCof ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos))) hγ
    refine ⟨q', qa, _, ?_, sub j⟩
    calc z < veblen γ (β + 1) := hltγ
      _ ≤ veblen γ (nextVeb (α + ω ^ t * ((2 ^ j : ℕ) : O)) β) :=
        (isNormal_veblen γ).monotone (add_one_le_nextVeb _ β)
      _ = nextVeb (α + ω ^ t * ((2 ^ j : ℕ) : O)) β := veblen_nextVeb hj

def queryBNextVeb : TestV D :=
  promoteV nextVebTest queryB Branch (fun _ _ => .same _) (fun h c => queryB_branch_mono h c)

theorem queryBNextVeb_isBaseV : IsBaseV queryBNextVeb where
  rel := rfl
  zero := by
    change LiftV nextVebTest queryB _ _ _
    intro p v G _ r
    apply diagonalV nextVebScheme r
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨c, hc, fun u w => ?_⟩
    rw [queryB]; exact .ask (.same _)
  succ := fun d => riseV nextVebTest queryB D.s (fun _ _ _ n _ _ => by
    rw [queryB]; exact .lim (n := n) (.same _)) d

/-- `C_iter 1` (`nu mu`) satisfies `nextVebTest.R 0 0 (one (C_iter 1))`. -/
theorem C1_nextVebTest : nextVebTest.R 0 0 (one (C_iter 1)) := by
  intro q α L _ hα hL q' β G qq' hβ dG
  rw [O13Gain2.bill, opow_zero]
  have hres := nextVebWood_mu_mu hα hL qq' hβ dG
  apply univD.project hres
  rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
  exact ⟨mu (mu u) v, ⟨v, hv, mu (mu u), ⟨u, hu, .z, rfl, rfl⟩, rfl⟩, C_double_le_succ 0 x u v⟩

end VeblenFixedPoints

/-! ### Section 6: Climbing to `gammaΩ`, `deriv gammaΩ 0`, and headline lower bounds on `gain 2` -/

section Gain2LowerBounds

theorem C2_seed_nextVebWood : nextVebWood 1 0 (one (C_iter 2 seed)) := by
  intro q β G pq hβ d
  apply univD.project (C1_seed_nextVebWood pq hβ d)
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  exact ⟨C_iter 1 seed v, ⟨v, hv, C_iter 1 seed, rfl, rfl⟩, C_iter_le_of_le (by omega) x seed v⟩

/-- `C_iter 3 seed` advances any `t ≥ Ω` to `nextVeb t t`. -/
theorem C3_seed_nextVeb {q t : O} {G : Fam D} (ht : Ω ≤ t) (d : univD.R q t G) :
    univD.R q (nextVeb t t) (pair (fun v u => u v) G (one (C_iter 3 seed))) := by
  have hq : LiftV nextVebTest queryB q t G :=
    univD_to_base d queryBNextVeb queryBNextVeb_isBaseV
  have hqc : nextVebTest.R q (O13Gain2.bill 0 t) (pair queryB (one (C_iter 1)) G) :=
    hq le_rfl (nextVebTest.weaken C1_nextVebTest (zero_le (a := q)) le_rfl)
  let α₁ := O13Gain2.bill 1 (O13Gain2.bill 0 t)
  have h1 : nextVebWood α₁ q
      (pair (fun u c => c u) (one (C_iter 2 seed)) (pair queryB (one (C_iter 1)) G)) :=
    hqc le_rfl le_rfl (fun q' β' G' _ => C2_seed_nextVebWood (zero_le (a := q')))
  have hres := h1 le_rfl ht d
  have ht_le : t ≤ α₁ := by
    dsimp only [α₁, O13Gain2.bill]
    rw [zero_add]
    exact ((right_le_opow t one_lt_omega0).trans (right_le_opow _ one_lt_omega0)).trans le_add_self
  have hres' := univD.weaken hres le_rfl (nextVeb_mono_left ht_le t)
  apply univD.project hres'
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨queryB (C_iter 1) v (C_iter 2 seed) v,
    ⟨v, hv, queryB (C_iter 1) v (C_iter 2 seed),
      ⟨C_iter 2 seed, rfl, queryB (C_iter 1) v, ⟨C_iter 1, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have hnu : queryB (C_iter 1) v (C_iter 2 seed) v = C_iter 2 (C_iter 2 seed) v := by
    have hsucc : C_iter 2 = nu (C_iter 1) := Function.iterate_succ_apply' nu 1 mu
    rw [hsucc, nu]
  rw [hnu]
  exact C_double_le_succ 2 x seed v

/-- Iterating `C_iter 3 seed` via `wood` (hence `C_iter 4 seed`) advances `gammaΩ β` to `gammaΩ (β + 1)`. -/
theorem C4_seed_woodTest_gammaΩ :
    (woodTest gammaΩ interpΦ_gammaΩ).R 0 0 (one (C_iter 4 seed)) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero]
  let g : O → O := fun x => nextVeb x x
  have hg_ge_Omega : ∀ {x : O}, Ω ≤ x → Ω ≤ g x := fun hx => hx.trans (lt_nextVeb _ _).le
  have hg_succ_lt : ∀ {x : O}, Ω ≤ x → x + 1 < g x := by
    intro x hx
    have hE : E (g x) := nextVeb_E ((omega_pos 1).trans_le hx)
    exact isPrincipal_add_of_E hE (lt_nextVeb x x)
      ((one_lt_omega0.trans (omega0_lt_omega_one)).trans_le (hg_ge_Omega hx))
  have hgg_ge_veb : ∀ {x : O}, Ω ≤ x → veblen (x + 1) 0 ≤ g (g x) := by
    intro x hx
    calc veblen (x + 1) 0
        ≤ veblen (x + 1) (g (g x)) := (isNormal_veblen _).monotone (zero_le (a := _))
      _ = g (g x) := veblen_nextVeb (hg_succ_lt hx)
  have hiter_ge_Omega : ∀ k, Ω ≤ g^[k] (gammaΩ β) := by
    intro k
    induction k with
    | zero => exact gammaΩ_ge_Omega β
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg_ge_Omega ih
  have aux (k : ℕ) : ∃ H, univD.R q (g^[k] (gammaΩ β)) H ∧
      ∀ v, G v → H ((C_iter 3 seed)^[k] v) := by
    induction k with
    | zero => exact ⟨G, d, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, C3_seed_nextVeb (hiter_ge_Omega k) hr, fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(C_iter 3 seed)^[k] v, hh v hv, C_iter 3 seed, rfl, rfl⟩
  have hmono_g : ∀ {j k : ℕ}, j ≤ k → g^[j] (gammaΩ β) ≤ g^[k] (gammaΩ β) := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_nextVeb _ _).le
  have hfp_le (k : ℕ) : (fun x => veblen x 0)^[k] (gammaΩ β + 1) ≤ g^[2 * (k + 1)] (gammaΩ β) := by
    induction k with
    | zero =>
      calc gammaΩ β + 1 ≤ g (gammaΩ β) := (hg_succ_lt (gammaΩ_ge_Omega β)).le
        _ ≤ g (g (gammaΩ β)) := (lt_nextVeb _ _).le
    | succ k ih =>
      have hstep : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      have h1 : veblen ((fun x => veblen x 0)^[k] (gammaΩ β + 1)) 0 ≤
          veblen (g^[2 * (k + 1)] (gammaΩ β) + 1) 0 :=
        veblen_zero_normal.monotone (ih.trans (lt_add_one _).le)
      exact h1.trans (hgg_ge_veb (hiter_ge_Omega (2 * (k + 1))))
  have sub (n : ℕ) : Part univD.r univD.R
      (pair (fun v u => u v) G (one (C_iter 4 seed))) q (g^[2 ^ n] (gammaΩ β)) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    refine ⟨(C_iter 3 seed)^[2 ^ n] v, hh v hv, ?_⟩
    have h1 : Branch x ((C_iter 3 seed)^[2 ^ n] v) (wood (C_iter 3 seed) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (C_iter 3 seed) .z v) (mu (C_iter 3 seed) v) :=
      mu_ge_wood_zero x (C_iter 3 seed) v
    have h3 : Branch x (mu (C_iter 3 seed) v) (C_iter 3 (C_iter 3 seed) v) :=
      C_iter_le_of_le (Nat.zero_le 3) x (C_iter 3 seed) v
    have h4 : Branch x (C_iter 3 (C_iter 3 seed) v) (C_iter 4 seed v) :=
      C_double_le_succ 3 x seed v
    exact chain h1 (chain h2 (chain h3 h4))
  have hfold_eq : ∀ (f : O → O) (a : O) (l : List Unit), l.foldr (fun _ => f) a = f^[l.length] a := by
    intro f a l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  have hgam_eq : gammaΩ (β + 1) = nfp (fun x => veblen x 0) (gammaΩ β + 1) := by
    rw [gammaΩ, ← add_assoc, deriv_add_one]; rfl
  rw [hgam_eq, nfp, nfpFamily]
  refine univD.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp hz
  rw [hfold_eq] at hl
  have hle : 2 * (l.length + 1) ≤ 2 ^ (l.length + 2) := by
    have : l.length + 1 ≤ 2 ^ (l.length + 1) := Nat.lt_two_pow_self.le
    rw [Nat.pow_succ]; omega
  exact ⟨q, qa, _, hl.trans_le ((hfp_le l.length).trans (hmono_g hle)), sub (l.length + 2)⟩

/-- `dy nu mu 3 seed .z` (`C_iter 8 seed .z`) has `StrongAll (deriv gammaΩ 0)`. -/
theorem dy_nu_mu_3_strongAll_deriv_gammaΩ :
    StrongAll (deriv gammaΩ 0) (dy nu mu 3 seed .z) := by
  let seq : ℕ → O := Nat.rec 0 (fun _ β => β + gammaΩ β)
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → gammaΩ (seq j) ≤ gammaΩ (seq k) := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact ih.trans (interpΦ_gammaΩ.normal.monotone le_self_add)
  have hiter_le (k : ℕ) : gammaΩ^[k] 0 ≤ gammaΩ (seq k) := by
    induction k with
    | zero => exact zero_le (a := _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change gammaΩ (gammaΩ^[k] 0) ≤ gammaΩ (seq k + gammaΩ (seq k))
      exact interpΦ_gammaΩ.normal.monotone (ih.trans le_add_self)
  have aux (k : ℕ) : ∃ H, univD.R 0 (gammaΩ (seq k)) H ∧ H ((mu (C_iter 4 seed))^[k] .z) := by
    induction k with
    | zero =>
      refine ⟨one .z, ?_, rfl⟩
      change univD.R 0 (gammaΩ 0) (one .z)
      rw [gammaΩ_zero]; exact startAll
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTest interpΦ_gammaΩ gammaΩ_E le_rfl C4_seed_woodTest_gammaΩ hr
      refine ⟨_, hr', ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu (C_iter 4 seed))^[k] .z, hh, C_iter 4 seed, rfl, rfl⟩
  have sub (n : ℕ) : Part univD.r univD.R
      (one (dy nu mu 3 seed .z)) 0 (gammaΩ (seq (2 ^ n))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ rfl
    refine ⟨(mu (C_iter 4 seed))^[2 ^ n] .z, hh, ?_⟩
    have h1 : Branch x ((mu (C_iter 4 seed))^[2 ^ n] .z) (wood (mu (C_iter 4 seed)) .z .z) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (mu (C_iter 4 seed)) .z .z) (mu (mu (C_iter 4 seed)) .z) :=
      mu_ge_wood_zero x (mu (C_iter 4 seed)) .z
    have h3 : Branch x (mu (mu (C_iter 4 seed)) .z) (C_iter 1 (C_iter 4 seed) .z) :=
      C_double_le_succ 0 x (C_iter 4 seed) .z
    have h4 : Branch x (C_iter 1 (C_iter 4 seed) .z) (C_iter 4 (C_iter 4 seed) .z) :=
      C_iter_le_of_le (by omega) x (C_iter 4 seed) .z
    have h5 : Branch x (C_iter 4 (C_iter 4 seed) .z) (C_iter 5 seed .z) :=
      C_double_le_succ 4 x seed .z
    have h6 : Branch x (C_iter 5 seed .z) (dy nu mu 3 seed .z) :=
      C_iter_le_of_le (by norm_num : 5 ≤ 2 ^ 3) x seed .z
    exact chain h1 (chain h2 (chain h3 (chain h4 (chain h5 h6))))
  have hfold_eq : ∀ (l : List Unit), l.foldr (fun _ => gammaΩ) 0 = gammaΩ^[l.length] 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  rw [strongAll_iff_univD, deriv_zero_right, nfp, nfpFamily]
  refine univD.join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp hz
  rw [hfold_eq] at hl
  have hle : l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
  exact ⟨0, qa, _, hl.trans_le ((hiter_le l.length).trans (hseq_mono hle)), sub l.length⟩

/-- **Headline Theorem**: `psiV (deriv gammaΩ 0) 0 ≤ BOCutSeries.gain 2`.
Unconditional in ZFC (only `propext`, `Classical.choice`, `Quot.sound`). -/
theorem gain2_ge_psiV_deriv_gammaΩ :
    psiV (deriv gammaΩ 0) 0 ≤ BOCutSeries.gain 2 :=
  strongAll_dy_nu_mu_to_gain2 dy_nu_mu_3_strongAll_deriv_gammaΩ

/-! ### Strict separation chain from `howardThreshold` and `r KPRoot` up to `psiV (deriv gammaΩ 0) 0` -/

theorem hullV_zero_band {x : O} (hx : HullV 0 x) : HullV 0 (band x) := by
  rw [← vebΩ_zero]; exact .veb .zero hx

theorem band_Omega_lt_band_band_one : band Ω < band (band 1) := by
  have h1 : Ω < band 1 := by
    rw [← vebΩ_zero, vebΩ, add_zero]
    exact (veblen_Omega_of_lt (one_lt_omega0.trans omega0_lt_omega_one)).symm.trans_lt
      ((isNormal_veblen 1).strictMono (lt_add_of_pos_right Ω zero_lt_one))
  exact interpΦ_band.normal.strictMono h1

theorem band_band_one_lt_vebΩ_one_one : band (band 1) < vebΩ 1 1 := by
  have hfix : veblen 1 (vebΩ 1 1) = vebΩ 1 1 :=
    veblen_veblen_of_lt (o₁ := 1) (o₂ := 1 + 1) (lt_add_one 1) (Ω + 1)
  have hΩ_lt : Ω < vebΩ 1 1 := by
    rw [vebΩ]
    have h2 : (1 + 1 : O) < Ω := by
      calc (1 + 1 : O) = (2 : ℕ) := by norm_num
        _ < ω := natCast_lt_omega0 2
        _ < Ω := omega0_lt_omega_one
    exact (veblen_Omega_of_lt h2).symm.trans_lt
      ((isNormal_veblen (1 + 1)).strictMono (lt_add_of_pos_right Ω zero_lt_one))
  have hΩ1 : Ω + 1 < vebΩ 1 1 :=
    isPrincipal_add_of_E (vebΩ_E 1 1) hΩ_lt (one_lt_omega0.trans (omega0_lt_omega_one.trans hΩ_lt))
  have hlt1 : band 1 < vebΩ 1 1 := by
    rw [← vebΩ_zero, vebΩ, add_zero, ← hfix]
    exact (isNormal_veblen 1).strictMono hΩ1
  rw [← vebΩ_zero, vebΩ, add_zero, ← hfix]
  exact (isNormal_veblen 1).strictMono (isPrincipal_add_of_E (vebΩ_E 1 1) hΩ_lt hlt1)

theorem vebΩ_one_one_lt_vebΩ_omega_one : vebΩ 1 1 < vebΩ ω 1 := by
  have hlt_idx : (1 + 1 : O) < 1 + ω := (add_lt_add_iff_left 1).mpr one_lt_omega0
  have hfix : veblen (1 + 1) (vebΩ ω 1) = vebΩ ω 1 := veblen_veblen_of_lt hlt_idx (Ω + 1)
  have hΩ : Ω < vebΩ ω 1 := by
    rw [vebΩ]
    exact (veblen_Omega_of_lt (by rw [one_add_omega0]; exact omega0_lt_omega_one)).symm.trans_lt
      ((isNormal_veblen (1 + ω)).strictMono (lt_add_of_pos_right Ω zero_lt_one))
  have hΩ1 : Ω + 1 < vebΩ ω 1 :=
    isPrincipal_add_of_E (vebΩ_E ω 1) hΩ (one_lt_omega0.trans (omega0_lt_omega_one.trans hΩ))
  rw [vebΩ, ← hfix]
  exact (isNormal_veblen (1 + 1)).strictMono hΩ1

theorem vebΩ_omega_one_lt_vebΩ_Omega_zero : vebΩ ω 1 < vebΩ Ω 0 := by
  have hlt_idx : (1 + ω : O) < 1 + Ω := (add_lt_add_iff_left 1).mpr omega0_lt_omega_one
  have hfix : veblen (1 + ω) (vebΩ Ω 0) = vebΩ Ω 0 := veblen_veblen_of_lt hlt_idx (Ω + 0)
  have hΩ : Ω < vebΩ Ω 0 := by
    rw [vebΩ, add_zero]
    calc Ω = veblen Ω 0 := veblen_Omega_zero.symm
      _ < veblen Ω Ω := (isNormal_veblen Ω).strictMono (omega_pos 1)
      _ ≤ veblen (1 + Ω) Ω := veblen_mono_left le_add_self Ω
  have hΩ1 : Ω + 1 < vebΩ Ω 0 :=
    isPrincipal_add_of_E (vebΩ_E Ω 0) hΩ (one_lt_omega0.trans (omega0_lt_omega_one.trans hΩ))
  rw [vebΩ, ← hfix]
  exact (isNormal_veblen (1 + ω)).strictMono hΩ1

theorem gammaΩ_one_lt_gammaΩ_gammaΩ_one : gammaΩ 1 < gammaΩ (gammaΩ 1) :=
  interpΦ_gammaΩ.normal.strictMono
    (one_lt_omega0.trans (omega0_lt_omega_one.trans_le (gammaΩ_ge_Omega 1)))

theorem gammaΩ_gammaΩ_one_lt_deriv_gammaΩ_zero : gammaΩ (gammaΩ 1) < deriv gammaΩ 0 := by
  have h1 : (1 : O) < gammaΩ 0 :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans_le (gammaΩ_ge_Omega 0)
  have h2 : gammaΩ 1 < gammaΩ (gammaΩ 0) := interpΦ_gammaΩ.normal.strictMono h1
  have h3 : gammaΩ (gammaΩ 1) < gammaΩ (gammaΩ (gammaΩ 0)) := interpΦ_gammaΩ.normal.strictMono h2
  have h4 : gammaΩ (gammaΩ (gammaΩ 0)) ≤ deriv gammaΩ 0 := by
    rw [deriv_zero_right, nfp, nfpFamily]
    exact Ordinal.le_iSup (fun l : List Unit => l.foldr (fun _ => gammaΩ) 0) [(), (), ()]
  exact h3.trans_le h4

/-- Strict separation chain of landmarks strictly below `BOCutSeries.gain 2`,
culminating in `psiV (deriv gammaΩ 0) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_strict_landmark_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (band Ω) 0 ∧
    psiV (band Ω) 0 < psiV (band (band 1)) 0 ∧
    psiV (band (band 1)) 0 < psiV (vebΩ 1 1) 0 ∧
    psiV (vebΩ 1 1) 0 < psiV (vebΩ ω 1) 0 ∧
    psiV (vebΩ ω 1) 0 < psiV (vebΩ Ω 0) 0 ∧
    psiV (vebΩ Ω 0) 0 < psiV (bigVeb 0) 0 ∧
    psiV (bigVeb 0) 0 < psiV (gammaΩ 1) 0 ∧
    psiV (gammaΩ 1) 0 < psiV (gammaΩ (gammaΩ 1)) 0 ∧
    psiV (gammaΩ (gammaΩ 1)) 0 < psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 ≤ BOCutSeries.gain 2 := by
  have hHull_bandΩ : HullV 0 (band Ω) := hullV_zero_band .top
  have hHull_band_band1 : HullV 0 (band (band 1)) := hullV_zero_band (hullV_zero_band .one)
  have hHull_veb11 : HullV 0 (vebΩ 1 1) := .veb .one .one
  have hHull_omega : HullV 0 ω := by rw [← opow_one ω]; exact .exp .one
  have hHull_vebω1 : HullV 0 (vebΩ ω 1) := .veb hHull_omega .one
  have hHull_vebΩ0 : HullV 0 (vebΩ Ω 0) := .veb .top .zero
  have hHull_vebΩ10 : HullV 0 (vebΩ (Ω + 1) 0) := .veb (.add .top .one) .zero
  have hHull_gam1 : HullV 0 (gammaΩ 1) := .gam .one
  have hHull_gam_gam1 : HullV 0 (gammaΩ (gammaΩ 1)) := .gam (.gam .one)
  have hbig_le : bigVeb 0 ≤ vebΩ (Ω + 1) 0 := by
    rw [bigVeb, vebΩ, add_zero, add_zero, ← add_assoc, one_add_Omega]
    exact (isNormal_veblen (Ω + 1)).monotone (zero_le (a := _))
  have hvebΩ10_lt_gam1 : vebΩ (Ω + 1) 0 < gammaΩ 1 := by
    have hΩ1 : Ω < gammaΩ 1 :=
      gammaΩ_zero.symm.trans_lt (interpΦ_gammaΩ.normal.strictMono zero_lt_one)
    have hlt_idx : (1 + (Ω + 1) : O) < gammaΩ 1 :=
      isPrincipal_add_of_E (gammaΩ_E 1)
        (one_lt_omega0.trans (omega0_lt_omega_one.trans hΩ1))
        (isPrincipal_add_of_E (gammaΩ_E 1) hΩ1 (one_lt_omega0.trans (omega0_lt_omega_one.trans hΩ1)))
    have hfix : veblen (1 + (Ω + 1)) (gammaΩ 1) = gammaΩ 1 := gammaΩ_fix_veblen hlt_idx
    rw [vebΩ, add_zero, ← hfix]
    exact (isNormal_veblen (1 + (Ω + 1))).strictMono hΩ1
  have hHull_lift : ∀ {a x}, HullV 0 x → HullV a x := by
    intro a x h
    induction h with
    | zero => exact .zero
    | old hlt => exact False.elim ((zero_le (a := _)).not_gt hlt)
    | top => exact .top
    | add _ _ ih1 ih2 => exact .add ih1 ih2
    | exp _ ih => exact .exp ih
    | veb _ _ ih1 ih2 => exact .veb ih1 ih2
    | gam _ ih => exact .gam ih
  have h0Ω : (0 : O) < Ω := omega_pos 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gain2_ge_psiV_deriv_gammaΩ⟩
  · rw [← O14Gain2.howard, O14Gain2.rootExact]
    obtain ⟨h0, _, hr⟩ := psiSpec (band Ω) h0Ω
    have h1 : (1 : O) < psi (band Ω) 0 := by
      rw [← opow_zero ω, ← hr.e]; exact (isNormal_opow one_lt_omega0).strictMono h0
    obtain ⟨b, hb0, hblt, hrb⟩ := hr.sub
      (interpΦ_band.normal.strictMono (one_lt_omega0.trans omega0_lt_omega_one)) (.new h1) h0
    exact (least hb0 hrb).trans_lt hblt
  · rw [O14Gain2.rootExact]; exact psi_le_psiV (band Ω) h0Ω
  · exact psiV_strictMono_of_hull band_Omega_lt_band_band_one h0Ω (hHull_lift hHull_bandΩ)
  · exact psiV_strictMono_of_hull band_band_one_lt_vebΩ_one_one h0Ω (hHull_lift hHull_band_band1)
  · exact psiV_strictMono_of_hull vebΩ_one_one_lt_vebΩ_omega_one h0Ω (hHull_lift hHull_veb11)
  · exact psiV_strictMono_of_hull vebΩ_omega_one_lt_vebΩ_Omega_zero h0Ω (hHull_lift hHull_vebω1)
  · exact psiV_strictMono_of_hull vebΩ_Omega_zero_lt_bigVeb_zero h0Ω (hHull_lift hHull_vebΩ0)
  · exact (psiV_mono hbig_le h0Ω).trans_lt
      (psiV_strictMono_of_hull hvebΩ10_lt_gam1 h0Ω (hHull_lift hHull_vebΩ10))
  · exact psiV_strictMono_of_hull gammaΩ_one_lt_gammaΩ_gammaΩ_one h0Ω (hHull_lift hHull_gam1)
  · exact psiV_strictMono_of_hull gammaΩ_gammaΩ_one_lt_deriv_gammaΩ_zero h0Ω (hHull_lift hHull_gam_gam1)

end Gain2LowerBounds

#print axioms gain2_ge_psiV_deriv_gammaΩ
#print axioms gain2_strict_landmark_chain
#print axioms dy_nu_mu_3_strongAll_deriv_gammaΩ
#print axioms C4_seed_woodTest_gammaΩ
#print axioms C3_seed_nextVeb
#print axioms C1_nextVebTest
#print axioms psi_le_psiV
#print axioms psiV_strictMono_of_hull

end LogicUnity.CrossRepo.Gain2VeblenCollapse
