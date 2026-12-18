import LogicUnity.CrossRepo.DotBuchholzReferenceCompare
import LogicUnity.CrossRepo.ConePsiTranslation
import LogicUnity.CrossRepo.O14Gain2Exact
import LogicUnity.CrossRepo.O15Gain2Ceiling
import R1Calculator

/-!
# CONE: Calibration of Carlson's Buchholz Cut Levels and First Domination Inequalities

Advances `ROADMAP.md` active target `CONE` (building on A-R1524
`DotBuchholzReferenceCompare.calibration_cut_iff` and A-R1454 `ConePsiTranslation`):

1. **Uniform subscript characterization of `DotBuchholzReference.level n`** (`cutLt_level_iff_subscriptsLt`):
   for every `n : ℕ` and `a : Cut`, `CutLt a (level n) ↔ Term.SubscriptsLt (.fin (n + 1)) a.val`.
2. **Exact level-0 calibration** (`index_level_zero`):
   `index (level 0) = ε_ 0`, proved via an explicit Cantor normal form order isomorphism
   `{a : Cut // CutLt a (level 0)} ≃o Set.Iio (ε_ 0)` (corroborated below `ε_ 0` by `R1Calculator`).
3. **Level-1 collapsing upper bound** (`index_level_one_le_howard`):
   `index (level 1) ≤ howardThreshold` (`= O13Gain2.psi (band 1) 0`), proved by an explicit
   order-preserving embedding of `{a : Cut // CutLt a (level 1)}` into `Set.Iio howardThreshold`
   using `O13Gain2.Hull`, `O13Gain2.Reflect`, and `O13Gain2.psi`.
4. **First proven domination cases for `DotBuchholzReference.calibration_cut_iff`**:
   `index (level 0) = ε_ 0 < index (level 1) ≤ howardThreshold < O13Gain2.psi (band Ω) 0 < fundamentalGain 0 = psiS svoOmega 0 < psi0 Ω₂ 0`,
   discharging `n = 0, 1` of the lower domination half against `m = 0`, and sharpening
   `calibration_cut_iff` to `calibration_cut_iff_from_two`.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzLevels

open Ordinal Order
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.CrossRepo.ConePsiTranslation (psiS_svoOmega_translated_sandwich
  psiS_svoOmega_lt_psi0_omega2)
open LogicUnity.CrossRepo.Gain2SvoCollapse (psiS svoOmega)
open LogicUnity.CrossRepo.Gain2SvoExact (gain2_eq_psiS_svoOmega)
open LogicUnity.CrossRepo.Gain2Omega2Upper (Ω₂ psi0)
open LogicUnity.CrossRepo.O6Gain2 (E)
open LogicUnity.CrossRepo.O13Gain2 (Ω band bandNormal bandE bandHigh Hull Reflect psi psiSpec)
open LogicUnity.CrossRepo.O14Gain2 (least howard)
open LogicUnity.CrossRepo (howardThreshold)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.BOCalibrationEndpoint
open scoped Ordinal

abbrev Ord0 := Ordinal.{0}

/-! ### Section 1: Uniform Subscript Characterization of `DotBuchholzReference.level n` -/

section SubscriptCharacterization

private theorem ord_lt_of_subscriptsLt {w : OrdIdx} (hw : .fin 0 < w) {a : Term}
    (h : Term.SubscriptsLt w a) : Term.ord a < w := by
  cases a with
  | nil => exact hw
  | cons x xs =>
    cases x with | D v as =>
    exact h.1.1

private theorem subscriptsLt_of_TLT_level {w : OrdIdx} (hw : .fin 0 < w) :
    ∀ {a : Term}, IsOT a → Term.ord a = .fin 0 → TLT a [.D (.fin 0) [.D w []]] →
      Term.SubscriptsLt w a := by
  intro a
  induction a with
  | nil => intro _ _ _; trivial
  | cons x xs ih =>
    intro hot hord hlt
    cases x with | D u b =>
    have hu : u = .fin 0 := hord
    subst hu
    rw [TLT_cons_cons] at hlt
    have hblt : TLT b [.D w []] := by
      rcases hlt with hplt | ⟨heq, hnil⟩
      · rw [PLT_iff] at hplt
        rcases hplt with h0 | ⟨_, hblt⟩
        · exact (OrdIdx.lt_irrefl _ h0).elim
        · exact hblt
      · exact (not_TLT_nil xs hnil).elim
    have hbord : Term.ord b < w := ord_lt_of_TLT_D_zero hw hblt
    have hxsub : (PTerm.D (.fin 0) b).SubscriptsLt w := (lemma_4_2_1 hw hot.1 hbord).2
    refine ⟨hxsub, ?_⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      have hyx : PLE y (.D (.fin 0) b) := hot.2.2 y List.mem_cons_self
      have hyord : y.ord = .fin 0 := by
        have hle := ord_le_of_PLE hyx
        cases y with | D v _ =>
        cases v with
        | fin m =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · exact h2
        | omega =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · simp [PTerm.ord] at h2
      have hylt : PLT y (.D (.fin 0) [.D w []]) := by
        rcases hyx with h1 | rfl
        · exact PLT_trans h1 ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hblt⟩))
        · exact (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hblt⟩)
      exact ih hot.2.1 hyord ((TLT_cons_cons _ _ _ _).2 (Or.inl hylt))

/-- Uniform subscript characterization of `DotBuchholzReference.level n`:
a term `a : Cut` lies below `level n = D_0 D_{n+1} 0` iff all its subscripts are `< n + 1`. -/
theorem cutLt_level_iff_subscriptsLt (n : ℕ) (a : Cut) :
    CutLt a (level n) ↔ Term.SubscriptsLt (.fin (n + 1)) a.val := by
  have hw : OrdIdx.fin 0 < .fin (n + 1) := (OrdIdx.fin_lt_fin 0 (n + 1)).2 (Nat.zero_lt_succ n)
  have ha0 : Term.ord a.val = .fin 0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  constructor
  · intro hlt
    exact subscriptsLt_of_TLT_level hw a.2.1 ha0 hlt
  · intro hsub
    rcases a with ⟨val, hv1, hv2⟩
    cases val with
    | nil => exact TLT_nil_cons _ _
    | cons x xs =>
      cases x with | D u b =>
      have hu : u = .fin 0 := ha0
      subst hu
      change TLT (.D (.fin 0) b :: xs) [.D (.fin 0) [.D (.fin (n + 1)) []]]
      rw [TLT_cons_cons]
      left
      rw [PLT_iff]
      right
      exact ⟨rfl, TLT_of_ord_lt (ord_lt_of_subscriptsLt hw hsub.1.2)⟩

/-- `index (level n)` is strictly increasing in `n`. -/
theorem index_level_strictMono : StrictMono (fun n => index (level n)) := by
  intro m n hmn
  refine (Ordinal.typein_lt_typein CutLt).2 ?_
  change TLT (levelTerm m) (levelTerm n)
  simp only [levelTerm]
  rw [TLT_cons_cons]
  left
  rw [PLT_iff]
  right
  refine ⟨rfl, ?_⟩
  rw [TLT_cons_cons]
  left
  rw [PLT_iff]
  left
  exact (OrdIdx.fin_lt_fin (m + 1) (n + 1)).2 (Nat.add_lt_add_right hmn 1)

end SubscriptCharacterization

/-! ### Section 2: Exact Level-0 Calibration `index (level 0) = ε_ 0` -/

section LevelZero

mutual
noncomputable def eval0P : PTerm → Ord0
  | .D _ a => ω ^ (eval0 a)

noncomputable def eval0 : Term → Ord0
  | [] => 0
  | x :: xs => eval0P x + eval0 xs
end

private theorem isPrincipal_opow_omega (α : Ord0) : IsPrincipal (· + ·) (ω ^ α) :=
  Ordinal.isPrincipal_add_omega0_opow α

private theorem eval0P_principal (x : PTerm) : IsPrincipal (· + ·) (eval0P x) := by
  cases x with | D _ a => exact isPrincipal_opow_omega (eval0 a)

private theorem eval0P_pos (x : PTerm) : 0 < eval0P x := by
  cases x with | D _ a => exact Ordinal.opow_pos (eval0 a) Ordinal.omega0_pos

private theorem eval0_lt_eps0_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → eval0P x < ε_ 0) ∧
    (∀ a : Term, Term.wt a ≤ n → eval0 a < ε_ 0) := by
  intro n
  have he : ω ^ (ε_ 0) = ε_ 0 := Ordinal.omega0_opow_epsilon 0
  have hp : IsPrincipal (· + ·) (ε_ 0) := by rw [← he]; exact isPrincipal_opow_omega (ε_ 0)
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha => ?_⟩
    cases a with
    | nil => exact (Ordinal.opow_pos (ε_ 0) Ordinal.omega0_pos).trans_eq he
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx
      cases x with | D _ a =>
      simp only [PTerm.wt] at hx
      change ω ^ (eval0 a) < ε_ 0
      rw [← he]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (ih.2 a (by omega))
    · intro a ha
      cases a with
      | nil => exact (Ordinal.opow_pos (ε_ 0) Ordinal.omega0_pos).trans_eq he
      | cons x xs =>
        simp only [Term.wt] at ha
        exact hp (ih.1 x (by omega)) (ih.2 xs (by omega))

theorem eval0_lt_eps0 (a : Term) : eval0 a < ε_ 0 := (eval0_lt_eps0_aux (Term.wt a)).2 a le_rfl

private theorem eval0_sum_lt_of_forall_lt {b : Ord0} (hb : IsPrincipal (· + ·) b) (hb0 : 0 < b)
    {xs : Term} (hxs : ∀ z ∈ xs, eval0P z < b) : eval0 xs < b := by
  induction xs with
  | nil => exact hb0
  | cons y ys ih =>
    exact hb (hxs y List.mem_cons_self) (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz))

private theorem isOTP_of_mem_isOT {a : Term} (h : IsOT a) {z : PTerm} (hz : z ∈ a) : IsOTP z := by
  induction a with
  | nil => simp at hz
  | cons w ws ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact ih h.2.1 hz'

private theorem wt_le_of_mem {a : Term} {z : PTerm} (hz : z ∈ a) : z.wt ≤ Term.wt a := by
  induction a with
  | nil => simp at hz
  | cons w ws ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp [Term.wt]; omega
    · have := ih hz'; simp [Term.wt]; omega

private theorem eval0_strictMono_aux : ∀ n,
    (∀ x y : PTerm, x.wt + y.wt ≤ n →
      x.SubscriptsLt (.fin 1) → y.SubscriptsLt (.fin 1) →
      IsOTP x → IsOTP y → PLT x y → eval0P x < eval0P y) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ n →
      Term.SubscriptsLt (.fin 1) a → Term.SubscriptsLt (.fin 1) b →
      IsOT a → IsOT b → TLT a b → eval0 a < eval0 b) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x _ h => by cases x; simp [PTerm.wt] at h,
      fun a b h _ _ _ _ hlt => ?_⟩
    cases b with
    | nil => exact (not_TLT_nil a hlt).elim
    | cons y ys => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro x y h hx hy hox hoy hlt
      cases x with | D u a =>
      cases y with | D v b =>
      simp only [PTerm.wt] at h
      have hu : u = .fin 0 := by
        cases u with
        | fin m =>
          have hm : m < 1 := (OrdIdx.fin_lt_fin m 1).1 hx.1
          have : m = 0 := by omega
          subst this; rfl
        | omega => exact (OrdIdx.not_omega_lt _ hx.1).elim
      have hv : v = .fin 0 := by
        cases v with
        | fin m =>
          have hm : m < 1 := (OrdIdx.fin_lt_fin m 1).1 hy.1
          have : m = 0 := by omega
          subst this; rfl
        | omega => exact (OrdIdx.not_omega_lt _ hy.1).elim
      subst hu hv
      rw [PLT_iff] at hlt
      rcases hlt with h0 | ⟨_, hab⟩
      · exact (OrdIdx.lt_irrefl _ h0).elim
      · exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          (ih.2 a b (by omega) hx.2 hy.2 hox.1 hoy.1 hab)
    · intro a b h ha hb hoa hob hlt
      cases a with
      | nil =>
        cases b with
        | nil => exact (not_TLT_nil [] hlt).elim
        | cons y ys =>
          change 0 < eval0P y + eval0 ys
          exact (eval0P_pos y).trans_le le_self_add
      | cons x xs =>
        cases b with
        | nil => exact (not_TLT_nil _ hlt).elim
        | cons y ys =>
          simp only [Term.wt] at h
          rw [TLT_cons_cons] at hlt
          rcases hlt with hxy | ⟨rfl, hxs⟩
          · have hltP : eval0P x < eval0P y :=
              ih.1 x y (by omega) ha.1 hb.1 hoa.1 hob.1 hxy
            have hxs_lt : eval0 xs < eval0P y := by
              refine eval0_sum_lt_of_forall_lt (eval0P_principal y) (eval0P_pos y) ?_
              intro z hz
              have hzx : PLE z x := hoa.2.2 z hz
              have hzsub : z.SubscriptsLt (.fin 1) := Term.subscriptsLt_mem ha.2 hz
              have hzot : IsOTP z := isOTP_of_mem_isOT hoa.2.1 hz
              have hzy : PLT z y := by
                rcases hzx with h1 | rfl
                · exact PLT_trans h1 hxy
                · exact hxy
              have hzwt : z.wt ≤ Term.wt xs := wt_le_of_mem hz
              exact ih.1 z y (by omega) hzsub hb.1 hzot hob.1 hzy
            exact ((eval0P_principal y) hltP hxs_lt).trans_le le_self_add
          · exact (Ordinal.isNormal_add_right (eval0P x)).strictMono
              (ih.2 xs ys (by omega) ha.2 hb.2 hoa.2.1 hob.2.1 hxs)

theorem eval0_strictMono {a b : Term}
    (ha : IsOTBelow (.fin 1) a) (hb : IsOTBelow (.fin 1) b) (hlt : TLT a b) :
    eval0 a < eval0 b :=
  (eval0_strictMono_aux (Term.wt a + Term.wt b)).2 a b le_rfl ha.2 hb.2 ha.1 hb.1 hlt

private theorem eval0_lt_opow_of_lt_eps0 {α : Ord0} (h : α < ε_ 0) : α < ω ^ α := by
  by_contra! hle
  have heq : ω ^ α = α := le_antisymm hle (Ordinal.right_le_opow α Ordinal.one_lt_omega0)
  have hge : ε_ 0 ≤ α := by
    change Ordinal.veblen 1 0 ≤ α
    rw [show (1 : Ord0) = 0 + 1 from (zero_add 1).symm, Ordinal.veblen_add_one,
      Ordinal.veblen_zero, Ordinal.deriv_eq_enumOrd (Ordinal.isNormal_opow Ordinal.one_lt_omega0)]
    exact Ordinal.enumOrd_le_of_forall_lt (show Function.IsFixedPt (fun a : Ord0 => ω ^ a) α from heq)
      (fun _ hb => (not_lt_zero hb).elim)
  exact h.not_ge hge

private theorem eval0_G0_lt_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → ∀ c ∈ x.G (.fin 0), eval0 c < eval0P x) ∧
    (∀ a : Term, Term.wt a ≤ n → ∀ c ∈ Term.G (.fin 0) a, eval0 c < eval0 a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha c hc => ?_⟩
    cases a with
    | nil => simp [Term.G] at hc
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx c hc
      cases x with | D v a =>
      simp only [PTerm.wt] at hx
      have hv0 : ¬ (v < .fin 0) := by cases v <;> simp
      simp only [PTerm.G, if_neg hv0, List.mem_cons] at hc
      have hlt : eval0 a < ω ^ (eval0 a) := eval0_lt_opow_of_lt_eps0 (eval0_lt_eps0 a)
      rcases hc with rfl | hc'
      · exact hlt
      · exact (ih.2 a (by omega) c hc').trans hlt
    · intro a ha c hc
      cases a with
      | nil => simp [Term.G] at hc
      | cons x xs =>
        simp only [Term.wt] at ha
        simp only [Term.G, List.mem_append] at hc
        rcases hc with hc | hc
        · exact (ih.1 x (by omega) c hc).trans_le le_self_add
        · exact (ih.2 xs (by omega) c hc).trans_le le_add_self

private theorem G0_isOTBelow_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → ∀ w, IsOTPBelow w x → ∀ c ∈ x.G (.fin 0), IsOTBelow w c) ∧
    (∀ a : Term, Term.wt a ≤ n → ∀ w, IsOTBelow w a → ∀ c ∈ Term.G (.fin 0) a, IsOTBelow w c) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha w _ c hc => ?_⟩
    cases a with
    | nil => simp [Term.G] at hc
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx w hxw c hc
      cases x with | D v a =>
      simp only [PTerm.wt] at hx
      have hv0 : ¬ (v < .fin 0) := by cases v <;> simp
      simp only [PTerm.G, if_neg hv0, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact ⟨hxw.1.1, hxw.2.2⟩
      · exact ih.2 a (by omega) w ⟨hxw.1.1, hxw.2.2⟩ c hc'
    · intro a ha w haw c hc
      cases a with
      | nil => simp [Term.G] at hc
      | cons x xs =>
        simp only [Term.wt] at ha
        simp only [Term.G, List.mem_append] at hc
        rcases hc with hc | hc
        · exact ih.1 x (by omega) w ⟨haw.1.1, haw.2.1⟩ c hc
        · exact ih.2 xs (by omega) w ⟨haw.1.2.1, haw.2.2⟩ c hc

theorem eval0_surj {α : Ord0} (hα : α < ε_ 0) :
    ∃ a : Term, IsOTBelow (.fin 1) a ∧ eval0 a = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = 0
    · subst h0; exact ⟨[], ⟨trivial, trivial⟩, rfl⟩
    · have hpos : 0 < α := pos_iff_ne_zero.2 h0
      let β := Ordinal.log ω α
      have hβ_le : ω ^ β ≤ α := Ordinal.opow_log_le_self ω h0
      have hα_lt : α < ω ^ (β + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
      have hβ_lt_α : β < α := by
        by_contra! hle
        exact (eval0_lt_opow_of_lt_eps0 hα).not_ge
          ((Ordinal.opow_le_opow_right Ordinal.omega0_pos hle).trans hβ_le)
      have hβ_lt : β < ε_ 0 := hβ_lt_α.trans hα
      obtain ⟨b, hb_ot, hb_ev⟩ := ih β hβ_lt_α hβ_lt
      let r := α - ω ^ β
      have hsum : ω ^ β + r = α := Ordinal.add_sub_cancel_of_le hβ_le
      have hr_lt_α : r < α := by
        by_contra! hle
        have hstep : ω ^ β + α ≤ α := by
          calc ω ^ β + α ≤ ω ^ β + r := add_le_add_right hle _
            _ = α := hsum
        have hmul : ∀ n : ℕ, ω ^ β * (n : Ord0) ≤ α := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            have h1 : ω ^ β * ((n + 1 : ℕ) : Ord0) = ω ^ β * (n : Ord0) + ω ^ β := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            rw [h1]
            have hcomm : ω ^ β * (n : Ord0) + ω ^ β ≤ ω ^ β + ω ^ β * (n : Ord0) := by
              clear ihn h1 hstep hle hsum
              induction n with
              | zero => simp
              | succ m ihm =>
                have hm : ω ^ β * ((m + 1 : ℕ) : Ord0) = ω ^ β * (m : Ord0) + ω ^ β := by
                  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
                rw [hm, ← add_assoc]
                exact add_le_add_left ihm _
            exact hcomm.trans ((add_le_add_right ihn _).trans hstep)
        have hposβ : (0 : Ord0) < ω ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
        have hα_mul : α < ω ^ β * ω := by simpa [Ordinal.opow_add_one] using hα_lt
        have hdiv_lt : α / ω ^ β < ω := (Ordinal.lt_mul_iff_div_lt hposβ.ne').1 hα_mul
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv_lt
        have hmod_lt : α % ω ^ β < ω ^ β := Ordinal.mod_lt α hposβ.ne'
        have hα_lt_n : α < ω ^ β * ((n + 1 : ℕ) : Ord0) := by
          calc α = ω ^ β * (α / ω ^ β) + α % ω ^ β := (Ordinal.div_add_mod α (ω ^ β)).symm
            _ = ω ^ β * (n : Ord0) + α % ω ^ β := by rw [hn]
            _ < ω ^ β * (n : Ord0) + ω ^ β := (Ordinal.isNormal_add_right _).strictMono hmod_lt
            _ = ω ^ β * ((n + 1 : ℕ) : Ord0) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact hα_lt_n.not_ge (hmul (n + 1))
      obtain ⟨rs, hrs_ot, hrs_ev⟩ := ih r hr_lt_α (hr_lt_α.trans hα)
      let x : PTerm := .D (.fin 0) b
      have hx_ot : IsOTP x := by
        refine ⟨hb_ot.1, fun c hc => ?_⟩
        have hc_ot : IsOTBelow (.fin 1) c :=
          (G0_isOTBelow_aux (Term.wt b)).2 b le_rfl (.fin 1) hb_ot c hc
        have hc_ev : eval0 c < eval0 b := (eval0_G0_lt_aux (Term.wt b)).2 b le_rfl c hc
        rcases TLT_trichotomy c b with hlt | rfl | hgt
        · exact hlt
        · exact (lt_irrefl _ hc_ev).elim
        · exact (lt_asymm hc_ev (eval0_strictMono hb_ot hc_ot hgt)).elim
      have hx_sub : x.SubscriptsLt (.fin 1) := ⟨(OrdIdx.fin_lt_fin 0 1).2 Nat.zero_lt_one, hb_ot.2⟩
      have hdesc : ∀ y ∈ rs, PLE y x := by
        intro y hy
        have hy_sub : y.SubscriptsLt (.fin 1) := Term.subscriptsLt_mem hrs_ot.2 hy
        cases y with | D v c =>
        have hv : v = .fin 0 := by
          cases v with
          | fin m =>
            have hm : m < 1 := (OrdIdx.fin_lt_fin m 1).1 hy_sub.1
            have : m = 0 := by omega
            subst this; rfl
          | omega => exact (OrdIdx.not_omega_lt _ hy_sub.1).elim
        subst hv
        have hy_ot : IsOTP (.D (.fin 0) c) := by
          clear hsum hr_lt_α hrs_ev hx_ot hx_sub hy_sub
          induction rs with
          | nil => simp at hy
          | cons w ws ihw =>
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hrs_ot.1.1
            · exact ihw ⟨hrs_ot.1.2.1, hrs_ot.2.2⟩ hy'
        have hy_le_r : ω ^ (eval0 c) ≤ r := by
          rw [← hrs_ev]
          clear hsum hr_lt_α hrs_ev hx_ot hx_sub hy_sub hy_ot hrs_ot
          induction rs with
          | nil => simp at hy
          | cons w ws ihw =>
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_self_add
            · exact (ihw hy').trans le_add_self
        have hc_le_β : eval0 c ≤ β := by
          by_contra! hgt
          have h1 : β + 1 ≤ eval0 c := Order.add_one_le_iff.2 hgt
          have h2 : ω ^ (β + 1) ≤ ω ^ (eval0 c) :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos h1
          exact hα_lt.not_ge (h2.trans (hy_le_r.trans hr_lt_α.le))
        rcases TLT_trichotomy c b with hlt | rfl | hgt
        · exact Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hlt⟩))
        · exact Or.inr rfl
        · have := eval0_strictMono hb_ot ⟨hy_ot.1, hy_sub.2⟩ hgt
          rw [hb_ev] at this
          exact (hc_le_β.not_gt this).elim
      refine ⟨x :: rs, ⟨⟨hx_ot, hrs_ot.1, hdesc⟩, ⟨hx_sub, hrs_ot.2⟩⟩, ?_⟩
      change ω ^ (eval0 b) + eval0 rs = α
      rw [hb_ev, hrs_ev, hsum]

private theorem index_le_of_forall_lt {c : Cut} {α : Ord0}
    (h : ∀ b : Cut, CutLt b c → index b < α) : index c ≤ α := by
  by_contra! hlt
  obtain ⟨b, hb⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt c))
  have hbc : CutLt b c := (Ordinal.typein_lt_typein CutLt).1 (hb.symm ▸ hlt)
  exact (h b hbc).not_ge hb.ge

private theorem index_le_eval0 : ∀ a : Cut, CutLt a (level 0) → index a ≤ eval0 a.val := by
  intro a
  induction a using cut_wf.induction with
  | h a ih =>
  intro ha
  refine index_le_of_forall_lt fun b hba => ?_
  have hb0 : CutLt b (level 0) := hba.trans ha
  have ha_ot : IsOTBelow (.fin 1) a.val := ⟨a.2.1, (cutLt_level_iff_subscriptsLt 0 a).1 ha⟩
  have hb_ot : IsOTBelow (.fin 1) b.val := ⟨b.2.1, (cutLt_level_iff_subscriptsLt 0 b).1 hb0⟩
  exact (ih b hba hb0).trans_lt (eval0_strictMono hb_ot ha_ot hba)

private theorem subscriptsLt_one_to_omega :
    ∀ k, (∀ x : PTerm, x.wt ≤ k → x.SubscriptsLt (.fin 1) → x.SubscriptsLt .omega) ∧
         (∀ s : Term, Term.wt s ≤ k → Term.SubscriptsLt (.fin 1) s → Term.SubscriptsLt .omega s) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun s hs _ => ?_⟩
    cases s with
    | nil => trivial
    | cons _ _ => simp [Term.wt] at hs
  | succ k ih =>
    refine ⟨fun x hx h => ?_, fun s hs h => ?_⟩
    · cases x with | D v a =>
      simp only [PTerm.wt] at hx
      exact ⟨OrdIdx.lt_trans h.1 (OrdIdx.fin_lt_omega 1), ih.2 a (by omega) h.2⟩
    · cases s with
      | nil => trivial
      | cons x xs =>
        simp only [Term.wt] at hs
        exact ⟨ih.1 x (by omega) h.1, ih.2 xs (by omega) h.2⟩

private theorem exists_cut_eval0 {α : Ord0} (hα : α < ε_ 0) :
    ∃ c : Cut, CutLt c (level 0) ∧ eval0 c.val = α := by
  obtain ⟨t, ht_ot, ht_ev⟩ := eval0_surj hα
  have ht_ord : Term.ord t = .fin 0 := by
    cases t with
    | nil => rfl
    | cons x xs =>
      cases x with | D v _ =>
      cases v with
      | fin m =>
        have hm : m < 1 := (OrdIdx.fin_lt_fin m 1).1 ht_ot.2.1.1
        have : m = 0 := by omega
        subst this; rfl
      | omega => exact (OrdIdx.not_omega_lt _ ht_ot.2.1.1).elim
  have ht_sub_omega : Term.SubscriptsLt .omega t :=
    (subscriptsLt_one_to_omega (Term.wt t)).2 t le_rfl ht_ot.2
  have ht_cut : TLT t omegaCut :=
    (finite_subscripts_iff ht_ot.1).2 ⟨ht_ord, ht_ot.1, ht_sub_omega⟩
  let c : Cut := ⟨t, ht_ot.1, ht_cut⟩
  have hc_lt : CutLt c (level 0) := (cutLt_level_iff_subscriptsLt 0 c).2 ht_ot.2
  exact ⟨c, hc_lt, ht_ev⟩

private theorem eval0_le_index {α : Ord0} (hα : α < ε_ 0) :
    ∀ c : Cut, CutLt c (level 0) → eval0 c.val = α → α ≤ index c := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro c hc hev
    by_contra! hlt
    obtain ⟨b, hb0, hbev⟩ := exists_cut_eval0 (hlt.trans hα)
    have hbc : CutLt b c := by
      have hb_ot : IsOTBelow (.fin 1) b.val := ⟨b.2.1, (cutLt_level_iff_subscriptsLt 0 b).1 hb0⟩
      have hc_ot : IsOTBelow (.fin 1) c.val := ⟨c.2.1, (cutLt_level_iff_subscriptsLt 0 c).1 hc⟩
      rcases CutLt.trichotomy b c with h1 | rfl | h3
      · exact h1
      · rw [hev] at hbev; exact (hlt.ne hbev.symm).elim
      · have := eval0_strictMono hc_ot hb_ot h3
        rw [hev, hbev] at this
        exact (lt_asymm hlt this).elim
    have hle : index c ≤ index b := ih (index c) hlt (hlt.trans hα) b hb0 hbev
    exact hle.not_gt ((Ordinal.typein_lt_typein CutLt).2 hbc)

/-- **Exact level-0 calibration**: `index (level 0) = ε_ 0`. -/
theorem index_level_zero : index (level 0) = ε_ 0 := by
  apply le_antisymm
  · exact index_le_of_forall_lt fun a ha => (index_le_eval0 a ha).trans_lt (eval0_lt_eps0 a.val)
  · by_contra! hlt
    obtain ⟨c, hc0, hcev⟩ := exists_cut_eval0 hlt
    have hle : index (level 0) ≤ index c := eval0_le_index hlt c hc0 hcev
    exact hle.not_gt ((Ordinal.typein_lt_typein CutLt).2 hc0)

/-! #### `R1Calculator` corroboration below `ε_ 0` -/

/-- `R1Calculator` check: `endpoint (ω) = ω + 1` and `intervalCheck ω (ω + 1) = true`,
corroborating the Cantor normal form values below `ε_ 0`. -/
example : R1Calculator.endpoint
    (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero) =
    ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero) := by
  decide

example : R1Calculator.intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by decide

end LevelZero

/-! ### Section 3: Level-1 Collapsing Upper Bound `index (level 1) ≤ howardThreshold` -/

section LevelOne

mutual
/-- Collapsing evaluation of `{0, 1}`-terms into `O13Gain2.psi` and `ω^(Ω + ·)`. -/
noncomputable def eval1P : PTerm → Ord0
  | .D (.fin 0) a => psi (eval1 a) 0
  | .D (.fin 1) a => ω ^ (Ω + eval1 a)
  | .D _ _ => 0

noncomputable def eval1 : Term → Ord0
  | [] => 0
  | x :: xs => eval1P x + eval1 xs
end

private theorem eval1P_principal {x : PTerm} (hx : x.SubscriptsLt (.fin 2)) :
    IsPrincipal (· + ·) (eval1P x) := by
  cases x with | D u a =>
  cases u with
  | fin m =>
    have hm : m < 2 := (OrdIdx.fin_lt_fin m 2).1 hx.1
    match m with
    | 0 =>
      have hspec := psiSpec (eval1 a) (Ordinal.omega_pos 1)
      have he : ω ^ (psi (eval1 a) 0) = psi (eval1 a) 0 := hspec.2.2.e
      change IsPrincipal (· + ·) (psi (eval1 a) 0)
      rw [← he]
      exact isPrincipal_opow_omega _
    | 1 =>
      change IsPrincipal (· + ·) (ω ^ (Ω + eval1 a))
      exact isPrincipal_opow_omega _
    | m + 2 => omega
  | omega => exact (OrdIdx.not_omega_lt _ hx.1).elim

private theorem eval1P_pos {x : PTerm} (hx : x.SubscriptsLt (.fin 2)) : 0 < eval1P x := by
  cases x with | D u a =>
  cases u with
  | fin m =>
    have hm : m < 2 := (OrdIdx.fin_lt_fin m 2).1 hx.1
    match m with
    | 0 => exact (psiSpec (eval1 a) (Ordinal.omega_pos 1)).1
    | 1 => exact Ordinal.opow_pos _ Ordinal.omega0_pos
    | m + 2 => omega
  | omega => exact (OrdIdx.not_omega_lt _ hx.1).elim

private theorem omega_lt_band1 : Ω < band 1 :=
  (bandHigh 0).trans_lt (bandNormal.strictMono one_pos)

private theorem band1_principal : IsPrincipal (· + ·) (band 1) := by
  have he : ω ^ (band 1) = band 1 := bandE 1
  rw [← he]
  exact isPrincipal_opow_omega _

private theorem eval1_lt_band1_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin 2) → eval1P x < band 1) ∧
    (∀ a : Term, Term.wt a ≤ n → Term.SubscriptsLt (.fin 2) a → eval1 a < band 1) := by
  intro n
  have he : ω ^ (band 1) = band 1 := bandE 1
  have hpos : (0 : Ord0) < band 1 := (Ordinal.omega_pos 1).trans omega_lt_band1
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha _ => ?_⟩
    cases a with
    | nil => exact hpos
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      cases u with
      | fin m =>
        have hm : m < 2 := (OrdIdx.fin_lt_fin m 2).1 hsub.1
        match m with
        | 0 =>
          exact (psiSpec (eval1 a) (Ordinal.omega_pos 1)).2.1.trans omega_lt_band1
        | 1 =>
          change ω ^ (Ω + eval1 a) < band 1
          rw [← he]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
            (band1_principal omega_lt_band1 (ih.2 a (by omega) hsub.2))
        | m + 2 => omega
      | omega => exact (OrdIdx.not_omega_lt _ hsub.1).elim
    · intro a ha hsub
      cases a with
      | nil => exact hpos
      | cons x xs =>
        simp only [Term.wt] at ha
        exact band1_principal (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem eval1_lt_band1 {a : Term} (h : Term.SubscriptsLt (.fin 2) a) : eval1 a < band 1 :=
  (eval1_lt_band1_aux (Term.wt a)).2 a le_rfl h

/-- Standalone hull lemma: if `0 < α`, `Reflect α t`, and every `c ∈ G_0 a` has `eval1 c < t`,
then `Hull α (eval1 a)`. -/
private theorem eval1_hull_aux : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin 2) →
      ∀ {α t : Ord0}, 0 < α → Reflect α t → (∀ c ∈ x.G (.fin 0), eval1 c < t) →
        Hull α (eval1P x)) ∧
    (∀ a : Term, Term.wt a ≤ n → Term.SubscriptsLt (.fin 2) a →
      ∀ {α t : Ord0}, 0 < α → Reflect α t → (∀ c ∈ Term.G (.fin 0) a, eval1 c < t) →
        Hull α (eval1 a)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun a ha _ α _ hα _ _ => ?_⟩
    cases a with
    | nil => exact Hull.old hα
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro x hx hsub α t hα hRef hG
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      have hu0 : ¬ (u < .fin 0) := by cases u <;> simp
      have ha_mem : a ∈ (PTerm.D u a).G (.fin 0) := by simp [PTerm.G, hu0]
      have hGa : ∀ c ∈ Term.G (.fin 0) a, eval1 c < t := fun c hc =>
        hG c (by simp [PTerm.G, hu0, hc])
      have hHulla : Hull α (eval1 a) := ih.2 a (by omega) hsub.2 hα hRef hGa
      cases u with
      | fin m =>
        have hm : m < 2 := (OrdIdx.fin_lt_fin m 2).1 hsub.1
        match m with
        | 0 =>
          have ha_lt : eval1 a < t := hG a ha_mem
          obtain ⟨b, hb0, hba, hbRef⟩ := hRef.sub ha_lt hHulla hα
          exact Hull.old ((least hb0 hbRef).trans_lt hba)
        | 1 =>
          exact Hull.exp (Hull.add Hull.top hHulla)
        | m + 2 => omega
      | omega => exact (OrdIdx.not_omega_lt _ hsub.1).elim
    · intro a ha hsub α t hα hRef hG
      cases a with
      | nil => exact Hull.old hα
      | cons x xs =>
        simp only [Term.wt] at ha
        have hGx : ∀ c ∈ x.G (.fin 0), eval1 c < t := fun c hc => hG c (by simp [Term.G, hc])
        have hGxs : ∀ c ∈ Term.G (.fin 0) xs, eval1 c < t := fun c hc => hG c (by simp [Term.G, hc])
        exact Hull.add (ih.1 x (by omega) hsub.1 hα hRef hGx)
          (ih.2 xs (by omega) hsub.2 hα hRef hGxs)

private theorem eval1_sum_lt_of_forall_lt {b : Ord0} (hb : IsPrincipal (· + ·) b) (hb0 : 0 < b)
    {xs : Term} (hxs : ∀ z ∈ xs, eval1P z < b) : eval1 xs < b := by
  induction xs with
  | nil => exact hb0
  | cons y ys ih =>
    exact hb (hxs y List.mem_cons_self) (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz))

private theorem eval1_strictMono_aux : ∀ n,
    (∀ x y : PTerm, x.wt + y.wt ≤ n →
      IsOTPBelow (.fin 2) x → IsOTPBelow (.fin 2) y → PLT x y → eval1P x < eval1P y) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ n →
      IsOTBelow (.fin 2) a → IsOTBelow (.fin 2) b → TLT a b → eval1 a < eval1 b) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x _ h => by cases x; simp [PTerm.wt] at h, fun a b h _ _ hlt => ?_⟩
    cases b with
    | nil => exact (not_TLT_nil a hlt).elim
    | cons y ys => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro x y h hx hy hlt
      cases x with | D u a =>
      cases y with | D v b =>
      simp only [PTerm.wt] at h
      cases u with
      | omega => exact (OrdIdx.not_omega_lt _ hx.2.1).elim
      | fin mu =>
      cases v with
      | omega => exact (OrdIdx.not_omega_lt _ hy.2.1).elim
      | fin mv =>
        have hmu : mu < 2 := (OrdIdx.fin_lt_fin mu 2).1 hx.2.1
        have hmv : mv < 2 := (OrdIdx.fin_lt_fin mv 2).1 hy.2.1
        rw [PLT_iff] at hlt
        match mu, mv with
        | 0, 1 =>
          have h1 : psi (eval1 a) 0 < Ω := (psiSpec (eval1 a) (Ordinal.omega_pos 1)).2.1
          have h2 : Ω ≤ ω ^ (Ω + eval1 b) :=
            le_self_add.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
          exact h1.trans_le h2
        | 1, 0 =>
          rcases hlt with h10 | ⟨heq, _⟩
          · simp at h10
          · simp at heq
        | 1, 1 =>
          rcases hlt with hirr | ⟨_, hab⟩
          · exact (OrdIdx.lt_irrefl _ hirr).elim
          · have hev : eval1 a < eval1 b :=
              ih.2 a b (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hy.1.1, hy.2.2⟩ hab
            exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              ((Ordinal.isNormal_add_right Ω).strictMono hev)
        | 0, 0 =>
          rcases hlt with hirr | ⟨_, hab⟩
          · exact (OrdIdx.lt_irrefl _ hirr).elim
          · have hev : eval1 a < eval1 b :=
              ih.2 a b (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hy.1.1, hy.2.2⟩ hab
            have hspec := psiSpec (eval1 b) (Ordinal.omega_pos 1)
            have hGa : ∀ c ∈ Term.G (.fin 0) a, eval1 c < eval1 b := by
              intro c hc
              have hca : TLT c a := hx.1.2 c hc
              have hcb : TLT c b := TLT_trans hca hab
              have hcot : IsOTBelow (.fin 2) c :=
                (G0_isOTBelow_aux (Term.wt a)).2 a le_rfl (.fin 2) ⟨hx.1.1, hx.2.2⟩ c hc
              have hcwt : Term.wt c < Term.wt a := by
                clear h hx hy hab hev hspec hca hcb hcot
                have wt_aux : ∀ k,
                    (∀ p : PTerm, p.wt ≤ k → ∀ c ∈ p.G (.fin 0), Term.wt c < p.wt) ∧
                    (∀ s : Term, Term.wt s ≤ k → ∀ c ∈ Term.G (.fin 0) s, Term.wt c < Term.wt s) := by
                  intro k
                  induction k with
                  | zero =>
                    refine ⟨fun p hp => by cases p; simp [PTerm.wt] at hp, fun s hs c hc => ?_⟩
                    cases s with
                    | nil => simp [Term.G] at hc
                    | cons _ _ => simp [Term.wt] at hs
                  | succ k ihk =>
                    refine ⟨fun p hp c hc => ?_, fun s hs c hc => ?_⟩
                    · cases p with | D w as =>
                      simp only [PTerm.wt] at hp
                      have hw0 : ¬ (w < .fin 0) := by cases w <;> simp
                      simp only [PTerm.G, if_neg hw0, List.mem_cons] at hc
                      rcases hc with rfl | hc'
                      · simp [PTerm.wt]
                      · have := ihk.2 as (by omega) c hc'; simp [PTerm.wt]; omega
                    · cases s with
                      | nil => simp [Term.G] at hc
                      | cons q qs =>
                        simp only [Term.wt] at hs
                        simp only [Term.G, List.mem_append] at hc
                        rcases hc with hc | hc
                        · have := ihk.1 q (by omega) c hc; simp [Term.wt]; omega
                        · have := ihk.2 qs (by omega) c hc; simp [Term.wt]; omega
                exact (wt_aux (Term.wt a)).2 a le_rfl c hc
              exact ih.2 c b (by omega) hcot ⟨hy.1.1, hy.2.2⟩ hcb
            have hHulla : Hull (psi (eval1 b) 0) (eval1 a) :=
              (eval1_hull_aux (Term.wt a)).2 a le_rfl hx.2.2 hspec.1 hspec.2.2 hGa
            obtain ⟨d, hd0, hdb, hdRef⟩ := hspec.2.2.sub hev hHulla hspec.1
            exact (least hd0 hdRef).trans_lt hdb
        | _ + 2, _ => omega
        | _, _ + 2 => omega
    · intro a b h ha hb hlt
      cases a with
      | nil =>
        cases b with
        | nil => exact (not_TLT_nil [] hlt).elim
        | cons y ys =>
          change 0 < eval1P y + eval1 ys
          exact (eval1P_pos hb.2.1).trans_le le_self_add
      | cons x xs =>
        cases b with
        | nil => exact (not_TLT_nil _ hlt).elim
        | cons y ys =>
          simp only [Term.wt] at h
          rw [TLT_cons_cons] at hlt
          rcases hlt with hxy | ⟨rfl, hxs⟩
          · have hltP : eval1P x < eval1P y :=
              ih.1 x y (by omega) ⟨ha.1.1, ha.2.1⟩ ⟨hb.1.1, hb.2.1⟩ hxy
            have hxs_lt : eval1 xs < eval1P y := by
              refine eval1_sum_lt_of_forall_lt (eval1P_principal hb.2.1) (eval1P_pos hb.2.1) ?_
              intro z hz
              have hzx : PLE z x := ha.1.2.2 z hz
              have hzsub : z.SubscriptsLt (.fin 2) := Term.subscriptsLt_mem ha.2.2 hz
              have hzot : IsOTP z := isOTP_of_mem_isOT ha.1.2.1 hz
              have hzy : PLT z y := by
                rcases hzx with h1 | rfl
                · exact PLT_trans h1 hxy
                · exact hxy
              have hzwt : z.wt ≤ Term.wt xs := wt_le_of_mem hz
              exact ih.1 z y (by omega) ⟨hzot, hzsub⟩ ⟨hb.1.1, hb.2.1⟩ hzy
            exact ((eval1P_principal hb.2.1) hltP hxs_lt).trans_le le_self_add
          · exact (Ordinal.isNormal_add_right (eval1P x)).strictMono
              (ih.2 xs ys (by omega) ⟨ha.1.2.1, ha.2.2⟩ ⟨hb.1.2.1, hb.2.2⟩ hxs)

theorem eval1_strictMono {a b : Term}
    (ha : IsOTBelow (.fin 2) a) (hb : IsOTBelow (.fin 2) b) (hlt : TLT a b) :
    eval1 a < eval1 b :=
  (eval1_strictMono_aux (Term.wt a + Term.wt b)).2 a b le_rfl ha hb hlt

theorem eval1_lt_howard {a : Cut} (ha : CutLt a (level 1)) : eval1 a.val < howardThreshold := by
  have hsub : Term.SubscriptsLt (.fin 2) a.val := (cutLt_level_iff_subscriptsLt 1 a).1 ha
  have hord : Term.ord a.val = .fin 0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  rw [← howard]
  have hspec := psiSpec (band 1) (Ordinal.omega_pos 1)
  have hp : IsPrincipal (· + ·) (psi (band 1) 0) := by
    have he : ω ^ (psi (band 1) 0) = psi (band 1) 0 := hspec.2.2.e
    rw [← he]; exact isPrincipal_opow_omega _
  refine eval1_sum_lt_of_forall_lt hp hspec.1 ?_
  intro z hz
  have hz_sub : z.SubscriptsLt (.fin 2) := Term.subscriptsLt_mem hsub hz
  have hz_ord : z.ord = .fin 0 := by
    cases ha_val : a.val with
    | nil => rw [ha_val] at hz; simp at hz
    | cons x xs =>
      rw [ha_val] at hz hord
      have hx0 : x.ord = .fin 0 := hord
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx0
      · have hle := ord_le_of_PLE ((ha_val ▸ a.2.1).2.2 z hz')
        rw [hx0] at hle
        cases z with | D v _ =>
        cases v with
        | fin m =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · exact h2
        | omega =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · simp [PTerm.ord] at h2
  cases z with | D v c =>
  have hv : v = .fin 0 := hz_ord
  subst hv
  have hc_lt : eval1 c < band 1 := eval1_lt_band1 hz_sub.2
  have hGc : ∀ d ∈ Term.G (.fin 0) c, eval1 d < band 1 := by
    intro d hd
    have hsub_d : Term.SubscriptsLt (.fin 2) d := by
      have aux : ∀ k,
          (∀ p : PTerm, p.wt ≤ k → p.SubscriptsLt (.fin 2) → ∀ d ∈ p.G (.fin 0), Term.SubscriptsLt (.fin 2) d) ∧
          (∀ s : Term, Term.wt s ≤ k → Term.SubscriptsLt (.fin 2) s → ∀ d ∈ Term.G (.fin 0) s, Term.SubscriptsLt (.fin 2) d) := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun p hp => by cases p; simp [PTerm.wt] at hp, fun s hs _ d hd => ?_⟩
          cases s with
          | nil => simp [Term.G] at hd
          | cons _ _ => simp [Term.wt] at hs
        | succ k ihk =>
          refine ⟨fun p hp hps d hd => ?_, fun s hs hss d hd => ?_⟩
          · cases p with | D w as =>
            simp only [PTerm.wt] at hp
            have hw0 : ¬ (w < .fin 0) := by cases w <;> simp
            simp only [PTerm.G, if_neg hw0, List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact hps.2
            · exact ihk.2 as (by omega) hps.2 d hd'
          · cases s with
            | nil => simp [Term.G] at hd
            | cons q qs =>
              simp only [Term.wt] at hs
              simp only [Term.G, List.mem_append] at hd
              rcases hd with hd | hd
              · exact ihk.1 q (by omega) hss.1 d hd
              · exact ihk.2 qs (by omega) hss.2 d hd
      exact (aux (Term.wt c)).2 c le_rfl hz_sub.2 d hd
    exact eval1_lt_band1 hsub_d
  have hHullc : Hull (psi (band 1) 0) (eval1 c) :=
    (eval1_hull_aux (Term.wt c)).2 c le_rfl hz_sub.2 hspec.1 hspec.2.2 hGc
  obtain ⟨d, hd0, hdb, hdRef⟩ := hspec.2.2.sub hc_lt hHullc hspec.1
  exact (least hd0 hdRef).trans_lt hdb

private theorem index_le_eval1 : ∀ a : Cut, CutLt a (level 1) → index a ≤ eval1 a.val := by
  intro a
  induction a using cut_wf.induction with
  | h a ih =>
  intro ha
  refine index_le_of_forall_lt fun b hba => ?_
  have hb1 : CutLt b (level 1) := hba.trans ha
  have ha_ot : IsOTBelow (.fin 2) a.val := ⟨a.2.1, (cutLt_level_iff_subscriptsLt 1 a).1 ha⟩
  have hb_ot : IsOTBelow (.fin 2) b.val := ⟨b.2.1, (cutLt_level_iff_subscriptsLt 1 b).1 hb1⟩
  exact (ih b hba hb1).trans_lt (eval1_strictMono hb_ot ha_ot hba)

/-- **Level-1 collapsing upper bound**: `index (level 1) ≤ howardThreshold`. -/
theorem index_level_one_le_howard : index (level 1) ≤ howardThreshold :=
  index_le_of_forall_lt fun a ha => (index_le_eval1 a ha).trans_lt (eval1_lt_howard ha)

end LevelOne

/-! ### Section 4: First Proven Domination Cases for `DotBuchholzReference.calibration_cut_iff` -/

section CalibrationDomination

theorem howard_lt_psi_band_omega : howardThreshold < psi (band Ω) 0 := by
  rw [← howard]
  have hspec := psiSpec (band Ω) (Ordinal.omega_pos 1)
  have h1 : (1 : Ord0) < Ω := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have hlt : band 1 < band Ω := bandNormal.strictMono h1
  have h1a : (1 : Ord0) < psi (band Ω) 0 := by
    have he : ω ^ (psi (band Ω) 0) = psi (band Ω) 0 := hspec.2.2.e
    have hpos : (0 : Ord0) < psi (band Ω) 0 := hspec.1
    calc (1 : Ord0) < ω := Ordinal.one_lt_omega0
      _ = ω ^ (1 : Ord0) := (Ordinal.opow_one ω).symm
      _ ≤ ω ^ (psi (band Ω) 0) :=
        Ordinal.opow_le_opow_right Ordinal.omega0_pos (one_le_iff_pos.2 hpos)
      _ = psi (band Ω) 0 := he
  obtain ⟨b, hb0, hba, hbRef⟩ := hspec.2.2.sub hlt (Hull.new h1a) hspec.1
  exact (least hb0 hbRef).trans_lt hba

theorem psi_band_omega_lt_fundamentalGain_zero : psi (band Ω) 0 < fundamentalGain 0 := by
  have hsw := psiS_svoOmega_translated_sandwich
  rw [hsw.1]
  exact hsw.2.1 (band Ω)

/-- First proven domination case `n = 1, m = 0` for `calibration_cut_iff`:
`index (level 1) < fundamentalGain 0`. -/
theorem index_level_one_lt_fundamentalGain_zero : index (level 1) < fundamentalGain 0 :=
  index_level_one_le_howard.trans_lt
    (howard_lt_psi_band_omega.trans psi_band_omega_lt_fundamentalGain_zero)

/-- First proven domination case `n = 0, m = 0` for `calibration_cut_iff`:
`index (level 0) < fundamentalGain 0`. -/
theorem index_level_zero_lt_fundamentalGain_zero : index (level 0) < fundamentalGain 0 :=
  (index_level_strictMono (Nat.zero_lt_one)).trans index_level_one_lt_fundamentalGain_zero

/-- Combined calibration chain placing `level 0`, `level 1`, `howardThreshold`,
`psi (band Ω) 0`, `fundamentalGain 0 = psiS svoOmega 0`, and `psi0 Ω₂ 0`. -/
theorem cone_buchholz_level_chain :
    index (level 0) = ε_ 0 ∧
    index (level 0) < index (level 1) ∧
    index (level 1) ≤ howardThreshold ∧
    howardThreshold < psi (band Ω) 0 ∧
    psi (band Ω) 0 < fundamentalGain 0 ∧
    fundamentalGain 0 = psiS svoOmega 0 ∧
    fundamentalGain 0 < psi0 Ω₂ 0 := by
  have hsw := psiS_svoOmega_translated_sandwich
  exact ⟨index_level_zero,
    index_level_strictMono Nat.zero_lt_one,
    index_level_one_le_howard,
    howard_lt_psi_band_omega,
    psi_band_omega_lt_fundamentalGain_zero,
    hsw.1,
    hsw.1.symm ▸ psiS_svoOmega_lt_psi0_omega2⟩

/-- Sharpened `DotBuchholzReference.calibration_cut_iff`: the `n = 0, 1` cases of the lower
domination half are discharged unconditionally by `m = 0`, reducing `HasRankRaw Named.bo O`
to upper domination for all `m` and lower domination for `n ≥ 2`. -/
theorem calibration_cut_iff_from_two :
    HasRankRaw Named.bo O ↔
    (∀ m, ∃ n, fundamentalGain m < index (level n)) ∧
    (∀ n, 2 ≤ n → ∃ m, index (level n) < fundamentalGain m) := by
  rw [calibration_cut_iff]
  constructor
  · rintro ⟨up, dn⟩
    exact ⟨up, fun n _ => dn n⟩
  · rintro ⟨up, dn⟩
    refine ⟨up, fun n => ?_⟩
    match n with
    | 0 => exact ⟨0, index_level_zero_lt_fundamentalGain_zero⟩
    | 1 => exact ⟨0, index_level_one_lt_fundamentalGain_zero⟩
    | n + 2 => exact dn (n + 2) (by omega)

#print axioms cutLt_level_iff_subscriptsLt
#print axioms index_level_strictMono
#print axioms index_level_zero
#print axioms index_level_one_le_howard
#print axioms index_level_zero_lt_fundamentalGain_zero
#print axioms index_level_one_lt_fundamentalGain_zero
#print axioms cone_buchholz_level_chain
#print axioms calibration_cut_iff_from_two

end CalibrationDomination

end LogicUnity.CrossRepo.ConeBuchholzLevels
