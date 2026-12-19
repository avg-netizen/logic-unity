import LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction
import LogicUnity.CrossRepo.MeasuresAgree
import Proofs.III25.CandidateTableComplete

/-!
# ALGEBRA: Post-`A-R1589` Resolution — General `shift_moverI`, Gap Dichotomy, `MixedIter` Obstruction, and Total 5-Element LD `MoverI` Realization

Follows up `A-R1589` (`AlgebraBetweenSeedObstruction`, `DotBetweenSeedApplicationObstruction`,
`DotBetweenSeedApplicationFinite`) and resolves `ROADMAP.md` Active Target 1 (`ALGEBRA`)
together with Proposal 1 (`processed/2026-12-18-0014-proposal-algebra-post-obstruction.md`).

## Main results

1. **General `MoverI` for every strictly monotone slot shift on `IterUlt M` (`shift_back`,
   `shift_moverI`):**
   Using `exists_fill_prodMem` (induction on arity `N`, slicing coordinates outside `Set.range φ`
   one by one in Fubini order), every `φ : ℕ → ℕ` with `StrictMono φ`, `∀ i < κ, φ i = i`, and
   `κ < φ κ` induces a total `MoverI (shift M φ hφ) (seed M κ)` on `IterUlt M`, preserving `<` and
   all `SubtleOmega.Fact`s and answering all completion requests by image. Generalizes
   `ImageMover.up_moverI` (the case `φ i = i + 1`, `κ = 0`).

2. **Exact gap-condition dichotomy on `IterUlt M` (`gap_iff_of_shifts`):**
   For any `StrictMono ψ, φ : ℕ → ℕ` with `j = shift M ψ` and `k = shift M φ`:
   `(∃ y < seed M (φ (ψ 1)), ∀ b < seed M 1, k (j b) < y) ↔ φ (ψ 0) + 1 < φ (ψ 1)`.
   This pinpoints the `A-R1589` boundary: `j = up` and `k = kMap` sit at `φ (ψ 0) + 1 = 3 = φ (ψ 1)`.

3. **Negative closure on `MixedIter.Ult S` (`mixed_cofinal_shift2`,
   `mixed_no_strictMono_rk_eq_kj`, `mixed_alternating_no_strictMono_rk_eq_kj`):**
   Replacing `IterUlt M` with `MixedIter.Ult S` (`A-R1560`, distinct normal measures per index on
   the same ground well-order `Ω`) does **not** remove the cofinality obstruction:
   for every `S : ℕ → NormalMeasure Ω`, the two-step shift `emb (S ∘ (· + 2)) S (· + 2)` maps
   `Iio (seed 1)` cofinally into `Iio (seed 3)`, and no `StrictMono r : Ult S → Ult S` satisfies
   the `r ∘ k = k ∘ j` equation when `k` fixes `Iio (seed 1)` and `k ∘ j` acts as the two-step
   shift on unary functions (in particular, for any 2-periodic `S`, e.g., alternating `A, B, A, B, …`).

4. **Total between-seed `MoverI` realization + two nontrivial left-distributivity equations on
   `IterUlt M` (`gapped_ld5_instance`, `gapped_between_seed_gap`, `gapped_transported_triple`,
   `gapped_double_complete`, `gapped_triple_complete`, `gapped_matches_finite_action`):**
   On the **existing** `IterUlt M` (no new carrier or substructure required), the five gapped
   slot shifts
   - `phiJ  : 0 ↦ 1, 1 ↦ 2, n+2 ↦ 2n+6` (critical `s₀ = seed 0`, `s₁ = seed 1`, `s₂ = seed 2`, `s₃ = seed 6`)
   - `phiK  : 0 ↦ 0, n+1 ↦ phiJ (n+1)` (critical `s₁`)
   - `phiR  : 0 ↦ 2, 1 ↦ 3, n+2 ↦ phiJ (n+2)` (critical `s₀`, `r(s₁) = seed 3`)
   - `phiJK : 0 ↦ 0, 1 ↦ 1, n+2 ↦ phiJ (n+2)` (critical `s₂`)
   - `phiJR : 0 ↦ 0, 1 ↦ 6, 2 ↦ 8, 3 ↦ 9, 4 ↦ 10, 5 ↦ 11, n+6 ↦ 2n+14` (critical `s₁`)
   are all total `MoverI` maps satisfying globally on `IterUlt M`:
   - `k ∘ j = j ∘ j`, `r ∘ k = k ∘ j`,
   - `jk ∘ j = j ∘ k` and `jk ∘ k = k ∘ k` (`j · (j · j) = (j · j) · (j · j)`),
   - `jr ∘ j = j ∘ r` and `jr ∘ jk = jk ∘ k` (`j · (k · j) = (j · k) · (j · j)`),
   together with `s₂ < r s₁ < s₃`, `r s₁ ∉ Set.range s`, the gap bound `∀ b < s₁, k (j b) < r s₁ < s₃`,
   `Fact [s₂, r s₁, s₃] 1`, `Fact [s₀, s₁, s₂, r s₁, s₃] 2` (and `double_complete` for every
   increasing `A = s₀ :: s₁ :: L < s₂` and `c ≥ s₃`, answering completion by `r(us)`), and exact
   critical-point and gap-order agreement with `AppFiniteCriticalAction` (`A-R1176`).

## Scope & honest limitations

This closes the post-`A-R1589` question for the 5-element left-distributive fragment
`{j, k = j·j, r = k·j, jk = j·k = k·k, jr = j·r = jk·k}` via slot shifts on `IterUlt M`.
It does **not** construct a total `MoverI` action of the entire infinite free left-distributive
algebra `FreeLD(1)` on `IterUlt M` or `MixedIter.Ult`; that remains in `ALGEBRA (full)` (`Later`).
-/

namespace LogicUnity.CrossRepo.AlgebraGappedShift

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.ImageMover
open LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ### 1. General `MoverI` for strictly monotone slot shifts on `IterUlt M` -/

section GeneralShiftMoverI

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

private theorem prodMem_to_fin_cons {N : ℕ} {S : Set (Fin (N + 1) → Ω)} :
    prodMem M (N + 1) S ↔ {x : Ω | prodMem M N {ys | Fin.cons x ys ∈ S}} ∈ M.U :=
  Iff.rfl

/-- Given a `prodMem M N S` set and a strictly monotone `φ : ℕ → ℕ` sending exactly the indices
`< K` into `< N`, there exists `G : (Fin K → Ω) → (Fin N → Ω)` fixing the coordinates in the image
of `φ` to `ys i` while landing in `S` for `prodMem M K`-almost every `ys`. -/
theorem exists_fill_prodMem (M : NormalMeasure Ω) :
    ∀ (N : ℕ) (S : Set (Fin N → Ω)), prodMem M N S →
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (K : ℕ) (hlt : ∀ i, i < K → φ i < N), (∀ i, K ≤ i → N ≤ φ i) →
    ∃ G : (Fin K → Ω) → (Fin N → Ω),
      (∀ (i : Fin K) (ys : Fin K → Ω), G ys ⟨φ i.1, hlt i.1 i.2⟩ = ys i) ∧
      prodMem M K {ys | G ys ∈ S}
  | 0, S, hS, φ, _, K, hlt, _ => by
    have hK : K = 0 := by
      by_contra h
      have := hlt 0 (Nat.pos_of_ne_zero h)
      omega
    subst hK
    refine ⟨fun _ => Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have : (fun _ : Fin 0 => Fin.elim0 (α := Ω)) = Fin.elim0 := by
      funext j
      exact Fin.elim0 j
    exact prodMem_mono M (fun ys hys => by
      have he : (Fin.elim0 : Fin 0 → Ω) = ys := by funext j; exact Fin.elim0 j
      rwa [← he]) hS
  | N + 1, S, hS, φ, hφ, K, hlt, hge => by
    classical
    by_cases h0 : 0 < K ∧ φ 0 = 0
    · obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0.1)
      let φ' : ℕ → ℕ := fun i => φ (i + 1) - 1
      have hpos : ∀ i, 1 ≤ φ (i + 1) := fun i => by
        have h1 : φ 0 < φ (i + 1) := hφ (Nat.succ_pos i)
        omega
      have hφ' : StrictMono φ' := fun a b hab => by
        have ha : 1 ≤ φ (a + 1) := hpos a
        have hb : 1 ≤ φ (b + 1) := hpos b
        have h1 : φ (a + 1) < φ (b + 1) := hφ (Nat.succ_lt_succ hab)
        change φ (a + 1) - 1 < φ (b + 1) - 1
        omega
      have hlt' : ∀ i, i < K' → φ' i < N := fun i hi => by
        have h1 := hlt (i + 1) (Nat.succ_lt_succ hi)
        have h2 := hpos i
        change φ (i + 1) - 1 < N
        omega
      have hge' : ∀ i, K' ≤ i → N ≤ φ' i := fun i hi => by
        have h1 := hge (i + 1) (Nat.succ_le_succ hi)
        have h2 := hpos i
        change N ≤ φ (i + 1) - 1
        omega
      let A : Set Ω := {x : Ω | prodMem M N {ys | Fin.cons x ys ∈ S}}
      have hA : A ∈ M.U := hS
      have hsub : ∀ x : Ω, x ∈ A →
          ∃ Gx : (Fin K' → Ω) → (Fin N → Ω),
            (∀ (i : Fin K') (ys : Fin K' → Ω), Gx ys ⟨φ' i.1, hlt' i.1 i.2⟩ = ys i) ∧
            prodMem M K' {ys | Fin.cons x (Gx ys) ∈ S} := fun x hx =>
        exists_fill_prodMem M N {ys | Fin.cons (α := fun _ => Ω) x ys ∈ S} hx φ' hφ' K' hlt' hge'
      let G : (Fin (K' + 1) → Ω) → (Fin (N + 1) → Ω) := fun ws =>
        if hx : ws 0 ∈ A then
          Fin.cons (ws 0) ((hsub (ws 0) hx).choose (Fin.tail ws))
        else
          Fin.cons (ws 0) fun j =>
            if he : ∃ i : Fin K', φ' i.1 = j.1 then ws he.choose.succ else ws 0
      refine ⟨G, fun i ws => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i
        · dsimp only [G]
          split_ifs with hx
          · simp only [Fin.val_zero, h0.2]
            exact Fin.cons_zero _ _
          · simp only [Fin.val_zero, h0.2]
            exact Fin.cons_zero _ _
        · have heq : (⟨φ i'.succ.1, hlt i'.succ.1 i'.succ.2⟩ : Fin (N + 1)) =
              (⟨φ' i'.1, hlt' i'.1 i'.2⟩ : Fin N).succ := by
            ext
            have := hpos i'.1
            simp only [Fin.val_succ, φ']
            omega
          rw [heq]
          dsimp only [G]
          split_ifs with hx
          · rw [Fin.cons_succ]
            exact (hsub (ws 0) hx).choose_spec.1 i' (Fin.tail ws)
          · rw [Fin.cons_succ]
            have hex : ∃ j : Fin K', φ' j.1 = φ' i'.1 := ⟨i', rfl⟩
            rw [dif_pos hex]
            have : hex.choose = i' := Fin.ext (hφ'.injective hex.choose_spec)
            rw [this]
      · refine Filter.mem_of_superset hA fun x hx => ?_
        have hspec := (hsub x hx).choose_spec.2
        refine prodMem_mono M (fun ys hys => ?_) hspec
        change G (Fin.cons x ys) ∈ S
        dsimp only [G]
        rw [Fin.cons_zero, Fin.tail_cons, dif_pos hx]
        exact hys
    · have hpos : ∀ i, 1 ≤ φ i := fun i => by
        cases i with
        | zero =>
          by_contra hc
          have hz : φ 0 = 0 := by omega
          have hk0 : K = 0 := by
            by_contra hk
            exact h0 ⟨Nat.pos_of_ne_zero hk, hz⟩
          have := hge 0 (by omega)
          omega
        | succ m =>
          have h0m : φ 0 < φ (m + 1) := hφ (Nat.succ_pos m)
          omega
      let φ' : ℕ → ℕ := fun i => φ i - 1
      have hφ' : StrictMono φ' := fun a b hab => by
        have := hpos a
        have := hpos b
        have := hφ hab
        dsimp only [φ']
        omega
      have hlt' : ∀ i, i < K → φ' i < N := fun i hi => by
        have h1 := hlt i hi
        have h2 := hpos i
        dsimp only [φ']
        omega
      have hge' : ∀ i, K ≤ i → N ≤ φ' i := fun i hi => by
        have h1 := hge i hi
        have h2 := hpos i
        dsimp only [φ']
        omega
      obtain ⟨x₀, hx₀⟩ := M.U.nonempty_of_mem hS
      obtain ⟨G', hG'eq, hG'mem⟩ :=
        exists_fill_prodMem M N {ys | Fin.cons (α := fun _ => Ω) x₀ ys ∈ S} hx₀ φ' hφ' K hlt' hge'
      refine ⟨fun ys => Fin.cons x₀ (G' ys), fun i ys => ?_, hG'mem⟩
      have heq : (⟨φ i.1, hlt i.1 i.2⟩ : Fin (N + 1)) = (⟨φ' i.1, hlt' i.1 i.2⟩ : Fin N).succ := by
        ext
        have := hpos i.1
        simp only [Fin.val_succ, φ']
        omega
      rw [heq]
      dsimp only
      rw [Fin.cons_succ]
      exact hG'eq i ys

private theorem le_strictMono_id {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∀ n, n ≤ φ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.succ_le_of_lt ((le_strictMono_id hφ n).trans_lt (hφ (Nat.lt_succ_self n)))

/-- Unique cutoff `K` such that `i < K → φ i < N` and `K ≤ i → N ≤ φ i`. -/
noncomputable def phiCut (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℕ) : ℕ :=
  Nat.find (p := fun k => N ≤ φ k) ⟨N, le_strictMono_id hφ N⟩

theorem phiCut_lt {φ : ℕ → ℕ} (hφ : StrictMono φ) {N i : ℕ} (hi : i < phiCut φ hφ N) :
    φ i < N :=
  lt_of_not_ge (Nat.find_min (p := fun k => N ≤ φ k) ⟨N, le_strictMono_id hφ N⟩ hi)

theorem phiCut_ge {φ : ℕ → ℕ} (hφ : StrictMono φ) {N i : ℕ} (hi : phiCut φ hφ N ≤ i) :
    N ≤ φ i :=
  (Nat.find_spec (p := fun k => N ≤ φ k) ⟨N, le_strictMono_id hφ N⟩).trans (hφ.monotone hi)

theorem phiCut_le {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) : phiCut φ hφ N ≤ N :=
  Nat.find_min' _ (le_strictMono_id hφ N)

private theorem lift_sub_mem {α : Type*} {p : α → Prop} (L : List α) (h : ∀ x ∈ L, p x) :
    ∃ L' : List {x // p x}, L'.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    obtain ⟨L', e⟩ := ih fun x hx => h x (by simp [hx])
    exact ⟨⟨a, h a (by simp)⟩ :: L', by simp [e]⟩

private theorem ae_to_prodMem {N : ℕ} {T : Set (ℕ → Ω)} (d : Ω)
    (hT : Supp N T) (h : AE M T) : prodMem M N {xs | pad d xs ∈ T} := by
  obtain ⟨N', hN'⟩ := h
  have big := raise (le_max_right N N') hN'
  refine (prodMem_lift_iff M (le_max_left N N')).mp (prodMem_mono M (fun xs hx => ?_) big)
  have hm := hx (pad d xs) fun i => pad_agree d xs i
  exact hT (pad d xs) (pad d fun i : Fin N => xs (Fin.castLE (le_max_left N N') i)) (fun i hi => by
    rw [pad_agree d xs ⟨i, hi.trans_le (le_max_left N N')⟩]
    exact (pad_agree d (fun j : Fin N => xs (Fin.castLE (le_max_left N N') j)) ⟨i, hi⟩).symm) hm

private theorem supp_val_eq (p : IterUlt M) {N : ℕ} (hp : (rep p).arity ≤ N) :
    ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → val p s = val p s' :=
  fun _ _ a => val_congr p fun i hi => a i (hi.trans_le hp)

private theorem val_shift_eq {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : IterUlt M) :
    AE M {s | val (shift M φ hφ a) s = val a (s ∘ φ)} :=
  val_shift hφ a

private theorem phi_cut_ge_arity {φ : ℕ → ℕ} (hφ : StrictMono φ) {N₀ : ℕ} :
    N₀ ≤ phiCut φ hφ (φ N₀) := by
  by_contra h
  have := phiCut_ge hφ (N := φ N₀) (i := phiCut φ hφ (φ N₀)) le_rfl
  have := hφ (lt_of_not_ge h)
  omega

/-- **Finite sets below `shift M φ hφ c` pull back below `c`, preserving `<`, inverting
`shift M φ hφ`, and preserving all `SubtleOmega.Fact`s.** -/
theorem shift_back {φ : ℕ → ℕ} (hφ : StrictMono φ) (c : IterUlt M) (F : Finset (IterUlt M))
    (low : ∀ p ∈ F, p < shift M φ hφ c) :
    ∃ h : IterUlt M → IterUlt M,
      (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
      (∀ a, shift M φ hφ a ∈ F → h (shift M φ hφ a) = a) ∧
      (∀ p ∈ F, h p < c) ∧
      ∀ ys m, Fct ys m → (∀ y ∈ ys, y ∈ F) → Fct (ys.map h) m := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let sh : IterUlt M → IterUlt M := shift M φ hφ
  let pre (b : IterUlt M) : IterUlt M := if h : ∃ a, sh a = b then h.choose else b
  have pre_spec (b : IterUlt M) (h : ∃ a, sh a = b) : sh (pre b) = b := by
    simp only [pre, dif_pos h]
    exact h.choose_spec
  let F' := {b : IterUlt M // b ∈ F}
  let allElts : Finset (IterUlt M) := F ∪ F.image pre ∪ {c}
  let N₀ : ℕ := allElts.sup fun p => (rep p).arity
  have ar_le : ∀ p ∈ allElts, (rep p).arity ≤ N₀ := fun p hp =>
    Finset.le_sup (f := fun p => (rep p).arity) hp
  have ar_F : ∀ p ∈ F, (rep p).arity ≤ N₀ := fun p hp =>
    ar_le p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have ar_pre : ∀ p ∈ F, (rep (pre p)).arity ≤ N₀ := fun p hp =>
    ar_le _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pre hp)))
  have ar_c : (rep c).arity ≤ N₀ := ar_le c (Finset.mem_union_right _ (by simp))
  let N : ℕ := φ N₀
  have hN₀_le_N : N₀ ≤ N := le_strictMono_id hφ N₀
  have hφ_lt : ∀ i < N₀, φ i < N := fun _ hi => hφ hi
  let K : ℕ := phiCut φ hφ N
  have hN₀_le_K : N₀ ≤ K := phi_cut_ge_arity hφ
  have hK_hlt : ∀ i, i < K → φ i < N := fun _ hi => phiCut_lt hφ hi
  have hK_hge : ∀ i, K ≤ i → N ≤ φ i := fun _ hi => phiCut_ge hφ hi
  have supp_F : ∀ p ∈ F, ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → val p s = val p s' :=
    fun p hp => supp_val_eq p ((ar_F p hp).trans hN₀_le_N)
  have supp_pre_comp : ∀ p ∈ F, ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) →
      val (pre p) (s ∘ φ) = val (pre p) (s' ∘ φ) := fun p hp _ _ a =>
    supp_val_eq (pre p) (ar_pre p hp) _ _ fun i hi => a (φ i) (hφ_lt i hi)
  have supp_c_comp : ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) →
      val c (s ∘ φ) = val c (s' ∘ φ) := fun _ _ a =>
    supp_val_eq c ar_c _ _ fun i hi => a (φ i) (hφ_lt i hi)
  have hS1 : Supp N {s : ℕ → Ω | Keeps F.toList (val · s)} := by
    intro s s' a hs p hp q hq
    dsimp only at hs ⊢
    rw [← supp_F p (Finset.mem_toList.mp hp) s s' a,
        ← supp_F q (Finset.mem_toList.mp hq) s s' a]
    exact hs p hp q hq
  have hP1 : prodMem M N {xs | Keeps F.toList (val · (pad d xs))} :=
    ae_to_prodMem d hS1 (mono_ae F.toList)
  have hP2 : prodMem M N {xs | ∀ p : F', val p.1 (pad d xs) < val c (pad d xs ∘ φ)} := by
    have hbi : prodMem M N {xs | ∀ p ∈ F.attach, val p.1 (pad d xs) < val c (pad d xs ∘ φ)} :=
      prodMem_biInter_finset M F.attach fun p _ => by
        have h1 := ((lt_iff_ae _ _).mp (low p.1 p.2)).inter (val_shift_eq hφ c)
        have hae : AE M {s | val p.1 s < val c (s ∘ φ)} := h1.mono fun s hs => by
          have l' : val p.1 s < val (sh c) s := hs.1
          have e' : val (sh c) s = val c (s ∘ φ) := hs.2
          change val p.1 s < val c (s ∘ φ)
          rwa [← e']
        have hsp : Supp N {s : ℕ → Ω | val p.1 s < val c (s ∘ φ)} := by
          intro s s' a hs
          change val p.1 s' < val c (s' ∘ φ)
          rw [← supp_F p.1 p.2 s s' a, ← supp_c_comp s s' a]
          exact hs
        exact ae_to_prodMem d hsp hae
    exact prodMem_mono M (S := {xs | ∀ p ∈ F.attach, val p.1 (pad d xs) < val c (pad d xs ∘ φ)})
      (fun xs hx p => hx p (Finset.mem_attach F p)) hbi
  have hP3 : prodMem M N {xs | ∀ q : List F' × ℕ,
      Fct (q.1.map Subtype.val) q.2 → Fct ((q.1.map Subtype.val).map (val · (pad d xs))) q.2} := by
    haveI : Countable (List F' × ℕ) := inferInstance
    obtain ⟨enum, henum⟩ := exists_surjective_nat (List F' × ℕ)
    have hnat : ∀ n : ℕ, prodMem M N {xs | Fct ((enum n).1.map Subtype.val) (enum n).2 →
        Fct (((enum n).1.map Subtype.val).map (val · (pad d xs))) (enum n).2} := by
      intro n
      set q := enum n
      by_cases f : Fct (q.1.map Subtype.val) q.2
      · have hsp : Supp N {s : ℕ → Ω | Fct ((q.1.map Subtype.val).map (val · s)) q.2} := by
          intro s s' a hs
          have em : (q.1.map Subtype.val).map (val · s) = (q.1.map Subtype.val).map (val · s') :=
            List.map_congr_left fun p hp => by
              obtain ⟨p', _, rfl⟩ := List.mem_map.mp hp
              exact supp_F p'.1 p'.2 s s' a
          change Fct ((q.1.map Subtype.val).map (val · s')) q.2
          rwa [← em]
        exact prodMem_mono M (fun _ hx _ => hx) (ae_to_prodMem d hsp ((los' _ _).mp f))
      · exact prodMem_mono M (fun _ _ k => absurd k f) (prodMem_univ M N)
    refine prodMem_mono M (fun xs hx q => ?_) (prodMem_iInter_nat M hnat)
    obtain ⟨n, rfl⟩ := henum q
    exact Set.mem_iInter.mp hx n
  have hP4g : prodMem M N {xs | ∀ p : F', (∃ a, sh a = p.1) →
      val p.1 (pad d xs) = val (pre p.1) (pad d xs ∘ φ)} := by
    have hbi : prodMem M N {xs | ∀ p ∈ F.attach, (∃ a, sh a = p.1) →
        val p.1 (pad d xs) = val (pre p.1) (pad d xs ∘ φ)} :=
      prodMem_biInter_finset M F.attach fun p _ => by
        by_cases ex : ∃ a, sh a = p.1
        · have hv : AE M {s | val (sh (pre p.1)) s = val (pre p.1) (s ∘ φ)} :=
            val_shift_eq hφ (pre p.1)
          rw [pre_spec p.1 ex] at hv
          have hsp : Supp N {s : ℕ → Ω | val p.1 s = val (pre p.1) (s ∘ φ)} := by
            intro s s' a hs
            change val p.1 s' = val (pre p.1) (s' ∘ φ)
            rw [← supp_F p.1 p.2 s s' a, ← supp_pre_comp p.1 p.2 s s' a]
            exact hs
          exact prodMem_mono M (fun _ hx _ => hx) (ae_to_prodMem d hsp hv)
        · exact prodMem_mono M (fun _ _ k => absurd k ex) (prodMem_univ M N)
    exact prodMem_mono M
      (S := {xs | ∀ p ∈ F.attach, (∃ a, sh a = p.1) → val p.1 (pad d xs) = val (pre p.1) (pad d xs ∘ φ)})
      (fun xs hx p => hx p (Finset.mem_attach F p)) hbi
  let Big : Set (Fin N → Ω) :=
    {xs | Keeps F.toList (val · (pad d xs))} ∩
    {xs | ∀ p : F', val p.1 (pad d xs) < val c (pad d xs ∘ φ)} ∩
    {xs | ∀ p : F', (∃ a, sh a = p.1) → val p.1 (pad d xs) = val (pre p.1) (pad d xs ∘ φ)} ∩
    {xs | ∀ q : List F' × ℕ,
      Fct (q.1.map Subtype.val) q.2 → Fct ((q.1.map Subtype.val).map (val · (pad d xs))) q.2}
  have hBig : prodMem M N Big :=
    prodMem_inter M (prodMem_inter M (prodMem_inter M hP1 hP2) hP4g) hP3
  obtain ⟨G, hGeq, hGmem⟩ := exists_fill_prodMem M N Big hBig φ hφ K hK_hlt hK_hge
  let h : IterUlt M → IterUlt M := fun b =>
    if b ∈ F then JointPins.cls M K (fun ys => val b (pad d (G ys))) else b
  have ev : ∀ b ∈ F, AE M {s | val (h b) s = val b (pad d (G (fun i : Fin K => s i)))} := by
    intro b hb
    have e : h b = JointPins.cls M K (fun ys => val b (pad d (G ys))) := if_pos hb
    rw [e]
    exact val_cls _
  have Gcomp : ∀ (s : ℕ → Ω) (i : ℕ), i < N₀ →
      (pad d (G (fun j : Fin K => s j)) ∘ φ) i = s i := by
    intro s i hi
    change pad d (G (fun j : Fin K => s j)) (φ i) = s i
    rw [pad_agree d _ ⟨φ i, hφ_lt i hi⟩]
    exact hGeq ⟨i, hi.trans_le hN₀_le_K⟩ (fun j : Fin K => s j)
  have hG_ae : AE M {s | G (fun j : Fin K => s j) ∈ Big} :=
    ⟨K, prodMem_mono M (fun ys hys s a => by
      have he : (fun j : Fin K => s j) = ys := funext a
      change G (fun j : Fin K => s j) ∈ Big
      rwa [he]) hGmem⟩
  refine ⟨h, fun p hp q hq pq => ?_, fun a ha => ?_, fun p hp => ?_, fun ys m f sub => ?_⟩
  · refine (lt_iff_ae _ _).mpr ((hG_ae.inter ((ev p hp).inter (ev q hq))).mono ?_)
    rintro s ⟨hg, ep, eq⟩
    change val (h p) s < val (h q) s
    rw [show val (h p) s = val p (pad d (G (fun j : Fin K => s j))) from ep,
        show val (h q) s = val q (pad d (G (fun j : Fin K => s j))) from eq]
    exact (hg.1.1.1 p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)).mp pq
  · have ex : ∃ a', sh a' = sh a := ⟨a, rfl⟩
    have same : pre (sh a) = a := (shift_strictMono M φ hφ).injective (pre_spec _ ex)
    refine (eq_iff_ae _ _).mpr (((ev _ ha).inter hG_ae).mono ?_)
    rintro s ⟨e1, hg⟩
    have e2 : val (sh a) (pad d (G (fun j : Fin K => s j))) =
        val (pre (sh a)) (pad d (G (fun j : Fin K => s j)) ∘ φ) :=
      hg.1.2 ⟨sh a, ha⟩ ex
    rw [same] at e2
    have e3 : val a (pad d (G (fun j : Fin K => s j)) ∘ φ) = val a s :=
      supp_val_eq a (by rw [← same]; exact ar_pre (sh a) ha) _ _ (Gcomp s)
    change val (h (sh a)) s = val a s
    rw [show val (h (sh a)) s = val (sh a) (pad d (G (fun j : Fin K => s j))) from e1, e2, e3]
  · refine (lt_iff_ae _ _).mpr (((ev p hp).inter hG_ae).mono ?_)
    rintro s ⟨e1, hg⟩
    have e2 : val p (pad d (G (fun j : Fin K => s j))) <
        val c (pad d (G (fun j : Fin K => s j)) ∘ φ) := hg.1.1.2 ⟨p, hp⟩
    have e3 : val c (pad d (G (fun j : Fin K => s j)) ∘ φ) = val c s :=
      supp_val_eq c ar_c _ _ (Gcomp s)
    change val (h p) s < val c s
    rw [show val (h p) s = val p (pad d (G (fun j : Fin K => s j))) from e1, ← e3]
    exact e2
  · obtain ⟨ysF, eys⟩ := lift_sub_mem ys sub
    have f' : Fct (ysF.map Subtype.val) m := by rw [eys]; exact f
    refine (los' _ _).mpr ((hG_ae.inter
      (AE.list ys (fun b => {s | b ∈ F → val (h b) s = val b (pad d (G (fun j : Fin K => s j)))})
        fun b hb => (ev b (sub b hb)).mono fun s e _ => e)).mono ?_)
    rintro s ⟨hg, es⟩
    have fs : Fct ((ysF.map Subtype.val).map (val · (pad d (G (fun j : Fin K => s j))))) m :=
      hg.2 (ysF, m) f'
    rw [eys] at fs
    have el : (ys.map h).map (val · s) = ys.map (val · (pad d (G (fun j : Fin K => s j)))) := by
      rw [List.map_map]
      exact List.map_congr_left fun b hb => es b hb (sub b hb)
    change Fct ((ys.map h).map (val · s)) m
    rw [el]
    exact fs

/-- **Every strictly monotone slot shift fixing `< κ` and moving `κ` is a total `MoverI` at
`seed M κ` on `IterUlt M`.** Generalizes `ImageMover.up_moverI`. -/
theorem shift_moverI (M : NormalMeasure Ω) {φ : ℕ → ℕ} (hφ : StrictMono φ) (κ : ℕ)
    (hfix : ∀ i < κ, φ i = i) (hmoves : κ < φ κ) :
    MoverI (shift M φ hφ) (seed (M := M) κ) where
  mono := shift_strictMono M φ hφ
  fix _ ha := shift_fix_lt_seed M φ hφ κ hfix ha
  moves := by
    rw [shift_seed]
    exact seed_strictMono M hmoves
  back := shift_back hφ

end GeneralShiftMoverI

/-! ### 2. Exact gap-condition dichotomy on `IterUlt M` -/

section GapDichotomy

variable {Ω : Type u} [LinearOrder Ω]

/-- Every strictly monotone slot shift sends `Iio (seed M 1)` into `Iio (seed M (θ 0 + 1))`. -/
theorem shift_lt_seed_of_lt_seed_one (M : NormalMeasure Ω) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {b : IterUlt M} (hb : b < seed (M := M) 1) :
    shift M θ hθ b < seed (M := M) (θ 0 + 1) := by
  obtain ⟨f, rfl⟩ := exists_arity_le_of_lt_seed M hb
  rw [shift_mk]
  have hle : θ 0 + 1 ≤ θ 1 := Nat.succ_le_of_lt (hθ (show 0 < 1 by decide))
  have heq : IterUlt.mk (M := M) ⟨θ 0 + 1, fun xs => f (fun _ => xs ⟨θ 0, Nat.lt_succ_self _⟩)⟩ =
      IterUlt.mk (PreUlt.shift θ hθ ⟨1, f⟩) := by
    apply Quotient.sound
    exact (PreUlt.equiv_iff_at M _ _ hle le_rfl).mpr
      (prodMem_mono M (fun xs _ => by
        dsimp only [liftFn, PreUlt.shift]
        congr 1; funext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk; rfl) (prodMem_univ M _))
  rw [← heq]
  exact arity_le_lt_seed M _

/-- For any strictly monotone slot shifts `j = shift M ψ` and `k = shift M φ`, `k ∘ j` is
bounded strictly below `seed M (φ (ψ 1))` on `Iio (seed M 1)` if and only if there is a seed gap
`φ (ψ 0) + 1 < φ (ψ 1)`. -/
theorem gap_iff_of_shifts (M : NormalMeasure Ω) {ψ φ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hφ : StrictMono φ) :
    (∃ y : IterUlt M, y < seed (M := M) (φ (ψ 1)) ∧
      ∀ b < seed (M := M) 1, shift M φ hφ (shift M ψ hψ b) < y) ↔
    φ (ψ 0) + 1 < φ (ψ 1) := by
  have hcomp : ∀ b : IterUlt M,
      shift M φ hφ (shift M ψ hψ b) = shift M (φ ∘ ψ) (hφ.comp hψ) b := fun b =>
    (shift_comp M φ ψ hφ hψ b).symm
  constructor
  · rintro ⟨y, hy, hbd⟩
    by_contra hnot
    have hle : φ (ψ 1) ≤ φ (ψ 0) + 1 := Nat.le_of_not_lt hnot
    have hy' : y < seed (M := M) ((φ ∘ ψ) 0 + 1) :=
      hy.trans_le ((seed_strictMono M).monotone hle)
    obtain ⟨b, hb, hgt⟩ := cofinal_shift_of_lt_seed M (hφ.comp hψ) hy'
    exact ((hcomp b ▸ hbd b hb).trans hgt).false
  · intro hlt
    refine ⟨seed (M := M) (φ (ψ 0) + 1), seed_strictMono M hlt, fun b hb => ?_⟩
    rw [hcomp]
    exact shift_lt_seed_of_lt_seed_one M (hφ.comp hψ) hb

end GapDichotomy

/-! ### 3. Negative closure on `MixedIter.Ult S` (`A-R1560`) -/

section MixedObstruction

open LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.MeasuredChain (idx_iio idx_fin_pow)
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- For any sequence of normal measures `S : ℕ → NormalMeasure Ω` on the same well-order `Ω`,
every `f : Ω → Ω → Ω → Ω` is strictly bounded at each `z : Ω` over all `u₀, u₁ < z` by some `h z`
(using normality of `S 2`). -/
theorem mixed_exists_bound_pair (M : NormalMeasure Ω) (f : (ℕ → Ω) → Ω) (b₀ : ℕ → Ω) (z : Ω) :
    ∃ h : Ω, ∀ u₀ u₁ : Ω, u₀ < z → u₁ < z →
      f (Function.update (Function.update (Function.update b₀ 0 u₀) 1 u₁) 2 z) < h := by
  have hidx : MeasuredChain.Idx M (Fin 2 → Set.Iio z) := idx_fin_pow (idx_iio (W := M) z) 2
  let H : (Fin 2 → Set.Iio z) → Set Ω := fun t =>
    Set.Ioi (f (Function.update (Function.update (Function.update b₀ 0 (t 0).1) 1 (t 1).1) 2 z))
  have hH : ∀ t, H t ∈ M.U := fun t => M.tail _
  obtain ⟨h, hh⟩ := M.U.nonempty_of_mem (hidx H hH)
  refine ⟨h, fun u₀ u₁ hu₀ hu₁ => ?_⟩
  let t : Fin 2 → Set.Iio z := fun i => if i = 0 then ⟨u₀, hu₀⟩ else ⟨u₁, hu₁⟩
  simpa [H, t] using Set.mem_iInter.mp hh t

/-- Construct a unary `Fn ℕ Ω` supported on `{0}` from any `h : Ω → Ω`. -/
def unaryFn (h : Ω → Ω) : Fn ℕ Ω :=
  ⟨fun s => h (s 0), {0}, fun _ _ a => congrArg h (a 0 (Finset.mem_singleton_self 0))⟩

/-- **Cofinality of the two-step shift in `MixedIter.Ult S`:**
For any sequence `S : ℕ → NormalMeasure Ω` on one ground well-order `Ω` and every
`y < seed S 3`, there exists a unary `h : Ω → Ω` such that `b := mk S (unaryFn h)` satisfies
`b < seed S 1`, `mk S ⟨fun s => h (s 2), {2}, _⟩ < seed S 3`, and
`y < mk S ⟨fun s => h (s 2), {2}, _⟩`. -/
theorem mixed_exists_unary_above (S : ℕ → NormalMeasure Ω) {y : Ult S} (hy : y < seed S 3) :
    ∃ h : Ω → Ω,
      mk S (unaryFn h) < seed S 1 ∧
      y < mk S ((unaryFn h).comp (fun i => i + 2)) ∧
      mk S ((unaryFn h).comp (fun i => i + 2)) < seed S 3 := by
  classical
  obtain ⟨g, rfl, hsub⟩ := below_seed S hy
  let b₀ : ℕ → Ω := dflt S
  let h : Ω → Ω := fun z => (mixed_exists_bound_pair (S 2) g.f b₀ z).choose
  have hh : ∀ (z u₀ u₁ : Ω), u₀ < z → u₁ < z →
      g.f (Function.update (Function.update (Function.update b₀ 0 u₀) 1 u₁) 2 z) < h z :=
    fun z => (mixed_exists_bound_pair (S 2) g.f b₀ z).choose_spec
  let hb : Fn ℕ Ω := unaryFn h
  let hb2 : Fn ℕ Ω := hb.comp (fun i => i + 2)
  have h1 : mk S hb < seed S 1 := lt_seed_of_sup S fun j hj => by
    have : j = 0 := Finset.mem_singleton.mp hj
    omega
  have h3 : mk S hb2 < seed S 3 := lt_seed_of_sup S fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have : i = 0 := Finset.mem_singleton.mp hi
    omega
  have hlt : mk S g < mk S hb2 := by
    change AE S {s | g.f s < h (s 2)}
    have hF3 : g.F ∪ {2} ⊆ ({0, 1, 2} : Finset ℕ) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hg | h2
      · have := hsub i hg
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · simp [Finset.mem_singleton.mp h2]
    have hSup : Sup ({0, 1, 2} : Finset ℕ) {s : ℕ → Ω | g.f s < h (s 2)} := by
      intro s s' a hs
      change g.f s' < h (s' 2)
      rw [← g.sup s s' fun i hi => a i (hF3 (Finset.mem_union_left _ hi)),
          ← a 2 (by simp)]
      exact hs
    refine ae_of_sup hSup fun b => ?_
    have hsrt : srt ({0, 1, 2} : Finset ℕ) = [0, 1, 2] :=
      (srt_unique (by decide) fun i => by simp).symm
    rw [hsrt]
    change {u₀ : Ω | {u₁ : Ω | {z : Ω |
      g.f (Function.update (Function.update (Function.update b 0 u₀) 1 u₁) 2 z) <
        h ((Function.update (Function.update (Function.update b 0 u₀) 1 u₁) 2 z) 2)} ∈ (S 2).U} ∈
      (S 1).U} ∈ (S 0).U
    refine Filter.mem_of_superset Filter.univ_mem fun u₀ _ => ?_
    refine Filter.mem_of_superset Filter.univ_mem fun u₁ _ => ?_
    refine Filter.mem_of_superset ((S 2).U.inter_mem ((S 2).tail u₀) ((S 2).tail u₁)) fun z hz => ?_
    change g.f (Function.update (Function.update (Function.update b 0 u₀) 1 u₁) 2 z) <
      h ((Function.update (Function.update (Function.update b 0 u₀) 1 u₁) 2 z) 2)
    have hge : g.f (Function.update (Function.update (Function.update b 0 u₀) 1 u₁) 2 z) =
        g.f (Function.update (Function.update (Function.update b₀ 0 u₀) 1 u₁) 2 z) := by
      refine g.sup _ _ fun i hi => ?_
      have hi3 := hsub i hi
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | n + 3 => omega
    rw [hge, Function.update_self]
    exact hh z u₀ u₁ hz.1 hz.2
  exact ⟨h, h1, hlt, h3⟩

/-- Unconditional cofinality of `emb (S ∘ (· + 2)) S (· + 2)` on `Iio (seed 1)` into
`Iio (seed 3)` for **every** sequence `S : ℕ → NormalMeasure Ω` on one ground well-order `Ω`. -/
theorem mixed_cofinal_shift2 (S : ℕ → NormalMeasure Ω) {y : Ult S} (hy : y < seed S 3) :
    ∃ b : Ult (fun i => S (i + 2)),
      b < seed (fun i => S (i + 2)) 1 ∧
      y < emb (fun i => S (i + 2)) S (fun _ _ h => Nat.add_lt_add_right h 2) (fun _ => rfl) b := by
  obtain ⟨h, -, hlt, -⟩ := mixed_exists_unary_above S hy
  refine ⟨mk _ (unaryFn h), lt_seed_of_sup _ fun j hj => by
    have : j = 0 := Finset.mem_singleton.mp hj
    omega, hlt⟩

/-- **Proposal 1 step 1 (negative closure):** On `MixedIter.Ult S` over a single ground well-order
`Ω`, **no** strictly monotone `r : Ult S → Ult S` satisfies `r ∘ k = k ∘ j` whenever `k` fixes
`Iio (seed S 1)`, `r (seed S 2) ≤ seed S 3`, and `k ∘ j` acts as the two-step shift on unary
functions supported on `{0}`. -/
theorem mixed_no_strictMono_rk_eq_kj (S : ℕ → NormalMeasure Ω) {j k r : Ult S → Ult S}
    (hr : StrictMono r)
    (heq : ∀ x, r (k x) = k (j x))
    (hk_fix : ∀ b < seed S 1, k b = b)
    (hkj_unary : ∀ h : Ω → Ω,
      k (j (mk S (unaryFn h))) = mk S ((unaryFn h).comp (fun i => i + 2)))
    (htop : r (seed S 2) ≤ seed S 3) : False := by
  have hs12 : seed S 1 < seed S 2 := lt_seed_of_sup S fun m hm => by
    have : m = 1 := Finset.mem_singleton.mp hm
    omega
  have hy : r (seed S 1) < seed S 3 := (hr hs12).trans_le htop
  obtain ⟨h, hb1, hlt, -⟩ := mixed_exists_unary_above S hy
  have hrb : r (mk S (unaryFn h)) = mk S ((unaryFn h).comp (fun i => i + 2)) :=
    calc r (mk S (unaryFn h)) = r (k (mk S (unaryFn h))) := by rw [hk_fix _ hb1]
      _ = k (j (mk S (unaryFn h))) := heq _
      _ = mk S ((unaryFn h).comp (fun i => i + 2)) := hkj_unary h
  exact (hr hb1).not_gt (hrb ▸ hlt)

/-- Concrete corollary for any **2-periodic** sequence of normal measures `S : ℕ → NormalMeasure Ω`
(e.g., alternating `A, B, A, B, …`): with `j, k` satisfying `k ∘ j = emb (i ↦ i + 2)` and `k`
fixing `Iio (seed S 1)`, no `StrictMono r` satisfies `r ∘ k = k ∘ j`. -/
theorem mixed_periodic_no_strictMono_rk_eq_kj (S : ℕ → NormalMeasure Ω)
    (hper : ∀ i, S (i + 2) = S i)
    {j k r : Ult S → Ult S}
    (hr : StrictMono r)
    (heq : ∀ x, r (k x) = k (j x))
    (hk_fix : ∀ b < seed S 1, k b = b)
    (hkj : ∀ x, k (j x) =
      emb S S (fun _ _ h => Nat.add_lt_add_right h 2) hper x)
    (htop : r (seed S 2) ≤ seed S 3) : False :=
  mixed_no_strictMono_rk_eq_kj S hr heq hk_fix (fun h => hkj (mk S (unaryFn h))) htop

end MixedObstruction

/-! ### 4. Total 5-element LD `MoverI` realization on `IterUlt M` -/

section GappedLD5

def phiJ : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * n + 6

def phiK : ℕ → ℕ
  | 0 => 0
  | n + 1 => phiJ (n + 1)

def phiR : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | n + 2 => phiJ (n + 2)

def phiJK : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => phiJ (n + 2)

def phiJR : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | 2 => 8
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | n + 6 => 2 * n + 14

theorem phiJ_strictMono : StrictMono phiJ := by
  intro a b hab
  match a, b with
  | 0, 1 => decide
  | 0, n + 2 => dsimp only [phiJ]; omega
  | 1, n + 2 => dsimp only [phiJ]; omega
  | n + 2, m + 2 => dsimp only [phiJ] at *; omega

theorem phiK_strictMono : StrictMono phiK := by
  intro a b hab
  match a, b with
  | 0, 1 => decide
  | 0, n + 2 => dsimp only [phiK, phiJ]; omega
  | n + 1, m + 1 => exact phiJ_strictMono hab

theorem phiR_strictMono : StrictMono phiR := by
  intro a b hab
  match a, b with
  | 0, 1 => decide
  | 0, n + 2 => dsimp only [phiR, phiJ]; omega
  | 1, n + 2 => dsimp only [phiR, phiJ]; omega
  | n + 2, m + 2 => exact phiJ_strictMono hab

theorem phiJK_strictMono : StrictMono phiJK := by
  intro a b hab
  match a, b with
  | 0, 1 => decide
  | 0, n + 2 => dsimp only [phiJK, phiJ]; omega
  | 1, n + 2 => dsimp only [phiJK, phiJ]; omega
  | n + 2, m + 2 => exact phiJ_strictMono hab

theorem phiJR_strictMono : StrictMono phiJR := by
  intro a b hab
  match a, b with
  | 0, 1 => decide | 0, 2 => decide | 0, 3 => decide | 0, 4 => decide | 0, 5 => decide
  | 1, 2 => decide | 1, 3 => decide | 1, 4 => decide | 1, 5 => decide
  | 2, 3 => decide | 2, 4 => decide | 2, 5 => decide
  | 3, 4 => decide | 3, 5 => decide
  | 4, 5 => decide
  | 0, n + 6 => dsimp only [phiJR]; omega
  | 1, n + 6 => dsimp only [phiJR]; omega
  | 2, n + 6 => dsimp only [phiJR]; omega
  | 3, n + 6 => dsimp only [phiJR]; omega
  | 4, n + 6 => dsimp only [phiJR]; omega
  | 5, n + 6 => dsimp only [phiJR]; omega
  | n + 6, m + 6 => dsimp only [phiJR]; omega

theorem phi_k_j : phiK ∘ phiJ = phiJ ∘ phiJ := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiK, phiJ]

theorem phi_r_k : phiR ∘ phiK = phiK ∘ phiJ := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiR, phiK, phiJ]

theorem phi_jk_j : phiJK ∘ phiJ = phiJ ∘ phiK := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiJK, phiJ, phiK]

theorem phi_jk_k : phiJK ∘ phiK = phiK ∘ phiK := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiJK, phiK, phiJ]

theorem phi_jr_j : phiJR ∘ phiJ = phiJ ∘ phiR := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiJR, phiJ, phiR]; omega

theorem phi_jr_jk : phiJR ∘ phiJK = phiJK ∘ phiK := by
  funext n; match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [phiJR, phiJK, phiK, phiJ]; omega

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (M : NormalMeasure Ω)

/-- The five gapped slot-shift operators on `IterUlt M`. -/
def jGap : IterUlt M → IterUlt M := shift M phiJ phiJ_strictMono
def kGap : IterUlt M → IterUlt M := shift M phiK phiK_strictMono
def rGap : IterUlt M → IterUlt M := shift M phiR phiR_strictMono
def jkGap : IterUlt M → IterUlt M := shift M phiJK phiJK_strictMono
def jrGap : IterUlt M → IterUlt M := shift M phiJR phiJR_strictMono

/-- The `jGap`-orbit of `seed M 0`: `0, 1, 2, 6, 14, …`. -/
def sGap (n : ℕ) : IterUlt M := (jGap M)^[n] (seed (M := M) 0)

theorem sGap_zero : sGap M 0 = seed (M := M) 0 := rfl
theorem sGap_one : sGap M 1 = seed (M := M) 1 := shift_seed M phiJ phiJ_strictMono 0
theorem sGap_two : sGap M 2 = seed (M := M) 2 := by
  change jGap M (sGap M 1) = seed (M := M) 2
  rw [sGap_one, jGap, shift_seed]; rfl
theorem sGap_three : sGap M 3 = seed (M := M) 6 := by
  change jGap M (sGap M 2) = seed (M := M) 6
  rw [sGap_two, jGap, shift_seed]; rfl
theorem sGap_four : sGap M 4 = seed (M := M) 14 := by
  change jGap M (sGap M 3) = seed (M := M) 14
  rw [sGap_three, jGap, shift_seed]; rfl

theorem sGap_strictMono : StrictMono (sGap M) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => rw [sGap_zero, sGap_one]; exact seed_strictMono M (by decide : 0 < 1)
  | succ m ih =>
    simp only [sGap, Function.iterate_succ_apply'] at ih ⊢
    exact shift_strictMono M phiJ phiJ_strictMono ih

theorem rGap_s1 : rGap M (sGap M 1) = seed (M := M) 3 := by
  rw [sGap_one, rGap, shift_seed]; rfl

/-- All five maps are total `MoverI` maps on `IterUlt M` at critical points `s₀, s₁, s₀, s₂, s₁`. -/
theorem jGap_moverI : MoverI (jGap M) (seed (M := M) 0) :=
  shift_moverI M phiJ_strictMono 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (by decide)

theorem kGap_moverI : MoverI (kGap M) (seed (M := M) 1) :=
  shift_moverI M phiK_strictMono 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; rfl) (by decide)

theorem rGap_moverI : MoverI (rGap M) (seed (M := M) 0) :=
  shift_moverI M phiR_strictMono 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (by decide)

theorem jkGap_moverI : MoverI (jkGap M) (seed (M := M) 2) :=
  shift_moverI M phiJK_strictMono 2 (fun i hi => by interval_cases i <;> rfl) (by decide)

theorem jrGap_moverI : MoverI (jrGap M) (seed (M := M) 1) :=
  shift_moverI M phiJR_strictMono 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; rfl) (by decide)

/-- Global left-distributive application identities on all of `IterUlt M`, including the two
nontrivial LD equations `j·(j·j) = (j·j)·(j·j)` and `j·(k·j) = (j·k)·(j·j)`. -/
theorem gapped_ld5_equations (x : IterUlt M) :
    kGap M (jGap M x) = jGap M (jGap M x) ∧
    rGap M (kGap M x) = kGap M (jGap M x) ∧
    jkGap M (jGap M x) = jGap M (kGap M x) ∧
    jkGap M (kGap M x) = kGap M (kGap M x) ∧
    jrGap M (jGap M x) = jGap M (rGap M x) ∧
    jrGap M (jkGap M x) = jkGap M (kGap M x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [jGap, kGap, ← shift_comp, phi_k_j]
  · simp only [jGap, kGap, rGap, ← shift_comp, phi_r_k]
  · simp only [jGap, kGap, jkGap, ← shift_comp, phi_jk_j]
  · simp only [kGap, jkGap, ← shift_comp, phi_jk_k]
  · simp only [jGap, rGap, jrGap, ← shift_comp, phi_jr_j]
  · simp only [kGap, jkGap, jrGap, ← shift_comp, phi_jr_jk]

/-- Between-seed placement (`s₂ < r(s₁) < s₃`, `r(s₁) ∉ range s`) — matches `Review.gap`. -/
theorem gapped_between_seed_gap :
    sGap M 2 < rGap M (sGap M 1) ∧
    rGap M (sGap M 1) < sGap M 3 ∧
    rGap M (sGap M 1) ∉ Set.range (sGap M) :=
  Review.gap (sGap_strictMono M) (fun n => Function.iterate_succ_apply' (jGap M) n _ |>.symm)
    (by rw [sGap_zero, kGap, shift_seed]; rfl)
    (fun x => (gapped_ld5_equations M x).1)
    (shift_strictMono M phiR phiR_strictMono)
    (fun x => (gapped_ld5_equations M x).2.1)

/-- The non-cofinality gap condition holds explicitly with witness `y = r(s₁) = seed M 3`. -/
theorem gapped_non_cofinality :
    ∀ b < sGap M 1, kGap M (jGap M b) < rGap M (sGap M 1) ∧ rGap M (sGap M 1) < sGap M 3 := by
  intro b hb
  refine ⟨?_, (gapped_between_seed_gap M).2.1⟩
  rw [rGap_s1]
  rw [sGap_one] at hb
  change shift M phiK phiK_strictMono (shift M phiJ phiJ_strictMono b) < seed (M := M) 3
  rw [← shift_comp]
  exact shift_lt_seed_of_lt_seed_one M (phiK_strictMono.comp phiJ_strictMono) hb

/-- The transported triple `Fact [s₂, r(s₁), s₃] 1` holds on `IterUlt M`. -/
theorem gapped_transported_triple :
    Fct [sGap M 2, rGap M (sGap M 1), sGap M 3] 1 := by
  have hbase : Fct [sGap M 0, sGap M 1, sGap M 2] 1 := by
    refine SubtleOmega.fact_of_basic (c := sGap M 2) rfl
      ⟨⟨by simp [sGap_strictMono M (by decide : 0 < 1), sGap_strictMono M (by decide : 1 < 2),
          sGap_strictMono M (by decide : 0 < 2)], by decide, by simp⟩, ?_, by simp⟩
      (by simp [SubtleOmega.Suitable])
    refine refl_gen (jGap_moverI M) (c₀ := sGap M 1) (by simp [sGap_zero]) ?_
      (by rw [sGap_two, sGap_one, jGap, shift_seed]; rfl)
      (sGap_strictMono M (by decide : 1 < 2)).le
    intro i a b ha hb
    cases i with
    | zero =>
      simp only [List.dropLast_cons_of_ne_nil (by simp : [sGap M 1, sGap M 2] ≠ []),
        List.dropLast_cons_of_ne_nil (by simp : [sGap M 2] ≠ []),
        List.dropLast_singleton,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
      rw [← ha, ← hb]
      exact (sGap_one M).symm ▸ (shift_seed M phiJ phiJ_strictMono 0).symm
    | succ i =>
      simp only [List.dropLast_cons_of_ne_nil (by simp : [sGap M 1, sGap M 2] ≠ []),
        List.dropLast_cons_of_ne_nil (by simp : [sGap M 2] ≠ []),
        List.dropLast_singleton] at hb
      cases i <;> simp at hb
  have hmap := (fact_shift phiR_strictMono [sGap M 0, sGap M 1, sGap M 2] 1).mpr hbase
  have e0 : shift M phiR phiR_strictMono (sGap M 0) = sGap M 2 := by
    rw [sGap_zero, sGap_two, shift_seed]; rfl
  have e2 : shift M phiR phiR_strictMono (sGap M 2) = sGap M 3 := by
    rw [sGap_two, sGap_three, shift_seed]; rfl
  simp only [List.map_cons, List.map_nil, e0, e2] at hmap
  exact hmap

/-- **General `double_complete` for `rGap` with `jGap`:** for every increasing list
`A = s₀ :: s₁ :: L` strictly below `s₂ = r(s₀)` and every `c ≥ s₃ = r(s₂)`,
`A ++ r(A) ++ [c]` is a fact of the image system with completion (answered by `r(us)`). -/
theorem gapped_double_complete {c : IterUlt M} (hc : sGap M 3 ≤ c)
    (A : List (IterUlt M)) (inc : A.Pairwise (· < ·))
    (lt : ∀ a ∈ A, a < sGap M 2)
    (pref : ∃ L, A = sGap M 0 :: sGap M 1 :: L) :
    Fct (A ++ (A.map (rGap M) ++ [c])) A.length := by
  have er0 : rGap M (sGap M 0) = sGap M 2 := by rw [sGap_zero, sGap_two, rGap, shift_seed]; rfl
  have er2 : rGap M (sGap M 2) = sGap M 3 := by rw [sGap_two, sGap_three, rGap, shift_seed]; rfl
  refine double_complete (rGap_moverI M) (jGap_moverI M)
    (fun xs l f => (fact_shift phiR_strictMono xs l).mpr f)
    (by rw [← sGap_zero M, er0, er2]; exact hc) A ?_ inc ?_ ?_
  · obtain ⟨L, rfl⟩ := pref; rfl
  · simpa only [← sGap_zero M, er0] using lt
  · obtain ⟨L, rfl⟩ := pref
    exact ⟨L, rfl⟩

/-- Concrete instance on `A = [s₀, s₁]` and `c = s₃`: `Fact [s₀, s₁, s₂, r(s₁), s₃] 2`. -/
theorem gapped_pair_complete :
    Fct [sGap M 0, sGap M 1, sGap M 2, rGap M (sGap M 1), sGap M 3] 2 := by
  have er0 : rGap M (sGap M 0) = sGap M 2 := by rw [sGap_zero, sGap_two, rGap, shift_seed]; rfl
  have h := gapped_double_complete M le_rfl [sGap M 0, sGap M 1]
    (by simp [sGap_strictMono M (by decide : 0 < 1)])
    (by intro a ha; rcases List.mem_cons.mp ha with rfl | h2
        · exact sGap_strictMono M (by decide : 0 < 2)
        · rw [List.mem_singleton.mp h2]; exact sGap_strictMono M (by decide : 1 < 2))
    ⟨[], rfl⟩
  simpa only [List.map_cons, List.map_nil, er0, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil] using h

section FiniteMatch
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction

private theorem cell {N a b v : ℕ} (ha : 0 < a) (haN : a ≤ N)
    (hb : 0 < b) (hbN : b ≤ N)
    (hr : readTable N (candidateRows N) a b = some v) :
    value N a b = v :=
  Option.some.inj ((candidateRows_lookup ha haN hb hbN).symm.trans hr)

private theorem sigN_eq_of_eval {N m : ℕ} {a : LTerm} (hm : m < N)
    (heq : evalL m a = 2 ^ m) (hne : evalL (m + 1) a ≠ 2 ^ (m + 1)) : sigN N a = m := by
  apply le_antisymm
  · by_contra h
    exact hne ((sigN_zero a (Nat.succ_le_of_lt hm)).2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)))
  · exact (sigN_zero a (le_of_lt hm)).1 heq

/-- Exact critical-point and gap-order match with `A-R1176`'s finite critical action (`N = 5`). -/
theorem gapped_matches_finite_action :
    sigN 5 jTerm = 0 ∧
    sigN 5 kTerm = 1 ∧
    sigN 5 rTerm = 0 ∧
    sigN 5 (LTerm.dot jTerm kTerm) = 2 ∧
    sigN 5 (LTerm.dot kTerm kTerm) = 2 ∧
    sigN 5 (LTerm.dot jTerm rTerm) = 1 ∧
    actN 5 rTerm 0 < actN 5 rTerm 1 ∧
    actN 5 rTerm 1 < actN 5 kTerm (actN 5 jTerm 1) := by
  have hj : sigN 5 jTerm = 0 := (finite_action_k_fix_zero (N := 5) (by decide)).1
  have v2_11 : value 2 1 1 = 2 := (value_source 2).first (by decide) (by decide)
  have v4_11 : value 4 1 1 = 2 := (value_source 4).first (by decide) (by decide)
  have v8_11 : value 8 1 1 = 2 := (value_source 8).first (by decide) (by decide)
  have v16_11 : value 16 1 1 = 2 := (value_source 16).first (by decide) (by decide)
  have v2_21 : value 2 2 1 = 1 := (value_source 2).top (by decide) (by decide)
  have v4_21 : value 4 2 1 = 3 := (value_source 4).first (by decide) (by decide)
  have v8_21 : value 8 2 1 = 3 := (value_source 8).first (by decide) (by decide)
  have v16_21 : value 16 2 1 = 3 := (value_source 16).first (by decide) (by decide)
  have v4_12 : value 4 1 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v8_12 : value 8 1 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4_22 : value 4 2 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v8_22 : value 8 2 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4_13 : value 4 1 3 = 2 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v4_31 : value 4 3 1 = 4 := (value_source 4).first (by decide) (by decide)
  have v8_31 : value 8 3 1 = 4 := (value_source 8).first (by decide) (by decide)
  have v8_32 : value 8 3 2 = 8 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have v16_32 : value 16 3 2 = 8 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk : sigN 5 kTerm = 1 := sigN_eq_of_eval (by decide) v2_11 (by
    change value 4 1 1 ≠ 4; rw [v4_11]; decide)
  have hr : sigN 5 rTerm = 0 := sigN_eq_of_eval (by decide)
    ((evalL_range 0 rTerm).2.antisymm (evalL_range 0 rTerm).1)
    (by change value 2 (value 2 1 1) 1 ≠ 2; rw [v2_11, v2_21]; decide)
  have hjk : sigN 5 (LTerm.dot jTerm kTerm) = 2 := sigN_eq_of_eval (by decide)
    (by change value 4 1 (value 4 1 1) = 4; rw [v4_11, v4_12])
    (by change value 8 1 (value 8 1 1) ≠ 8; rw [v8_11, v8_12]; decide)
  have hkk : sigN 5 (LTerm.dot kTerm kTerm) = 2 := sigN_eq_of_eval (by decide)
    (by change value 4 (value 4 1 1) (value 4 1 1) = 4; rw [v4_11, v4_22])
    (by change value 8 (value 8 1 1) (value 8 1 1) ≠ 8; rw [v8_11, v8_22]; decide)
  have hjr : sigN 5 (LTerm.dot jTerm rTerm) = 1 := sigN_eq_of_eval (by decide)
    (by change value 2 1 (value 2 (value 2 1 1) 1) = 2; rw [v2_11, v2_21, v2_11])
    (by change value 4 1 (value 4 (value 4 1 1) 1) ≠ 4; rw [v4_11, v4_21, v4_13]; decide)
  have hd0 : ∀ n, evalL n (dyadic 0) = 1 := fun n => by
    exact AppRank.evalL_rT n 0 Nat.one_le_two_pow
  have hd1 : ∀ n, 1 ≤ n → evalL n (dyadic 1) = 2 := fun n hn => by
    exact AppRank.evalL_rT n 1 (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hk1 : actN 5 kTerm 1 = 2 := by
    unfold actN
    exact sigN_eq_of_eval (by decide)
      (by change value 4 (value 4 1 1) (evalL 2 (dyadic 1)) = 4; rw [v4_11, hd1 2 (by decide), v4_22])
      (by change value 8 (value 8 1 1) (evalL 3 (dyadic 1)) ≠ 8; rw [v8_11, hd1 3 (by decide), v8_22]; decide)
  have hr0 : actN 5 rTerm 0 = 2 := by
    unfold actN
    exact sigN_eq_of_eval (by decide)
      (by change value 4 (value 4 (value 4 1 1) 1) (evalL 2 (dyadic 0)) = 4
          rw [v4_11, v4_21, hd0 2, v4_31])
      (by change value 8 (value 8 (value 8 1 1) 1) (evalL 3 (dyadic 0)) ≠ 8
          rw [v8_11, v8_21, hd0 3, v8_31]; decide)
  have hr1 : actN 5 rTerm 1 = 3 := by
    unfold actN
    exact sigN_eq_of_eval (by decide)
      (by change value 8 (value 8 (value 8 1 1) 1) (evalL 3 (dyadic 1)) = 8
          rw [v8_11, v8_21, hd1 3 (by decide), v8_32])
      (by change value 16 (value 16 (value 16 1 1) 1) (evalL 4 (dyadic 1)) ≠ 16
          rw [v16_11, v16_21, hd1 4 (by decide), v16_32]; decide)
  have hgap := finite_action_between_gap 5 (by omega) (by omega)
  exact ⟨hj, hk, hr, hjk, hkk, hjr, by omega, hgap.2.2⟩
end FiniteMatch

end GappedLD5

end LogicUnity.CrossRepo.AlgebraGappedShift

#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.exists_fill_prodMem
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.shift_back
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.shift_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gap_iff_of_shifts
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.mixed_cofinal_shift2
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.mixed_no_strictMono_rk_eq_kj
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.mixed_periodic_no_strictMono_rk_eq_kj
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.jGap_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.kGap_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.rGap_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.jkGap_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.jrGap_moverI
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_ld5_equations
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_between_seed_gap
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_non_cofinality
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_transported_triple
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_double_complete
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_pair_complete
#print axioms LogicUnity.CrossRepo.AlgebraGappedShift.gapped_matches_finite_action
