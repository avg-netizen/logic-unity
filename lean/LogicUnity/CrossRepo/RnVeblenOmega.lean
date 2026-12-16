import LogicUnity.CrossRepo.RnSigmaOmegaOmega
import LogicUnity.CrossRepo.RnSigmaRefutation
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

/-!
# Finite forks and the Veblen bound for P₃

Generalizes the pure-`R₂` `Pat`/`Cov` rank-and-κ-index engine from `ε`-towers (`n = 1`) to
arbitrary finite-level and `ω`-level Veblen terms `VTm` (`φ(n, a)` for all `n : ℕ` and
`φ(ω, a)`), unconditionally from `presents (· ≤ 2) false rows`:

1. **General `n`-ary and `ω`-level Veblen rank & κ-index bounds:**
   - `veblen_dvd_source`, `veblen_le_source`, `veblen_dvd_idxBelow`, `veblen_le_idxBelow`:
     `PatPos rows k a c e → veblen (k + 1) (val a) ∣ c ∧ veblen (k + 1) (val a) ≤ c`
     (and `∣ idxBelow c`, `≤ idxBelow c` below `coreBound`).
   - `veblen_omega_dvd_source`, `veblen_omega_le_source`, `veblen_omega_dvd_idxBelow`,
     `veblen_omega_le_idxBelow`:
     `PatOmega rows a c e → veblen ω (val a) ∣ c ∧ veblen ω (val a) ≤ c`
     (and `∣ idxBelow c`, `≤ idxBelow c` below `coreBound`).
2. **All `(n + 1)`-forks reach `φ(n + 1, 0)`:**
   - `fork_dvd_source`, `fork_le_source`, `fork_dvd_idxBelow`, `fork_le_idxBelow`:
     every `(n + 1)`-fork (`ForkPos rows n c b`, i.e. `c <₂ b₁ < ... < b_{n+1}`) satisfies
     `veblen (n + 1) 0 ∣ c`, `veblen (n + 1) 0 ≤ c`, and below `coreBound`
     `veblen (n + 1) 0 ∣ idxBelow c`, `veblen (n + 1) 0 ≤ idxBelow c`.
3. **`P₃` (`c <₂ b <₁ d`) reaches `φ(ω, 0)` (Wilken 2021 §3.1):**
   - `exists_forkPos_below`: every `c <₂ b <₁ d` produces `(n + 1)`-forks below `b` for all `n`.
   - `p3_dvd_source`, `p3_le_source`, `p3_dvd_idxBelow`, `p3_le_idxBelow`.
   - `veblen_omega_zero_lt_p3Value`, `veblen_omega_zero_le_valueIndex_p3`,
     `veblen_omega_zero_lt_canonicalAnswer`, `veblen_omega_zero_lt_unmarkedOrderType`.
-/

namespace LogicUnity.CrossRepo.RnVeblenOmega

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnAllRowCore313
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnSigmaRefutation

variable {rows : Rows}

/-! ### 1. Veblen ordinal helper lemmas -/

theorem opow_veblen_of_pos {o : Ord} (ho : 0 < o) (a : Ord) :
    ω ^ veblen o a = veblen o a := by
  have h := veblen_veblen_of_lt ho a
  rwa [veblen_zero_apply] at h

theorem isSuccLimit_veblen_of_pos {o : Ord} (ho : 0 < o) (a : Ord) :
    Order.IsSuccLimit (veblen o a) := by
  rw [← opow_veblen_of_pos ho a]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos (o := o) (a := a)).ne'

theorem succ_lt_veblen_of_pos {o : Ord} (ho : 0 < o) {a x : Ord} (hx : x < veblen o a) :
    Order.succ x < veblen o a :=
  (isSuccLimit_veblen_of_pos ho a).succ_lt hx

theorem iterate_veblen_lt {o a x : Ord} (hx : x < veblen (o + 1) a) :
    ∀ k : ℕ, (veblen o)^[k] x < veblen (o + 1) a
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have hlt : o < o + 1 := Order.lt_add_one_iff.2 le_rfl
    calc veblen o ((veblen o)^[k] x)
        < veblen o (veblen (o + 1) a) := (veblen_lt_veblen_iff_right).2 (iterate_veblen_lt hx k)
      _ = veblen (o + 1) a := veblen_veblen_of_lt hlt a

theorem veblen_succ_split (o α β : Ord) (hβ : β < veblen (o + 1) α) :
    β < veblen (o + 1) 0 ∨ ∃ ν < α, β < veblen (o + 1) (Order.succ ν) := by
  rcases eq_or_ne α 0 with rfl | hne
  · exact Or.inl hβ
  · rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨ν, rfl⟩ | hlim
    · exact absurd rfl hne
    · exact Or.inr ⟨ν, Order.lt_succ ν, hβ⟩
    · by_contra h
      push Not at h
      have hle : veblen (o + 1) α ≤ β :=
        (Order.isNormal_iff.1 (isNormal_veblen (o + 1))).2 α hlim β
          fun ν hν => ((veblen_le_veblen_iff_right).2 (Order.le_succ ν)).trans (h.2 ν hν)
      exact not_lt.2 hle hβ

theorem veblen_omega_split (α β : Ord) (hβ : β < veblen ω α) :
    β < veblen ω 0 ∨ ∃ ν < α, β < veblen ω (Order.succ ν) := by
  rcases eq_or_ne α 0 with rfl | hne
  · exact Or.inl hβ
  · rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨ν, rfl⟩ | hlim
    · exact absurd rfl hne
    · exact Or.inr ⟨ν, Order.lt_succ ν, hβ⟩
    · by_contra h
      push Not at h
      have hle : veblen ω α ≤ β :=
        (Order.isNormal_iff.1 (isNormal_veblen ω)).2 α hlim β
          fun ν hν => ((veblen_le_veblen_iff_right).2 (Order.le_succ ν)).trans (h.2 ν hν)
      exact not_lt.2 hle hβ

theorem veblen_add_one_zero_eq_iSup (o : Ord) :
    veblen (o + 1) 0 = ⨆ k : ℕ, (veblen o)^[k] 0 := by
  rw [veblen_add_one, deriv_zero_right]
  apply le_antisymm
  · refine le_of_forall_lt fun β hβ => ?_
    rw [lt_nfp_iff] at hβ
    obtain ⟨k, hk⟩ := hβ
    exact hk.trans_le (Ordinal.le_iSup (fun k : ℕ => (veblen o)^[k] 0) k)
  · refine Ordinal.iSup_le fun k => ?_
    exact le_of_forall_lt fun β hβ => lt_nfp_iff.2 ⟨k, hβ⟩

theorem veblen_omega_zero_eq_iSup :
    veblen ω 0 = ⨆ n : ℕ, veblen ((n : Ord) + 1) 0 := by
  apply le_antisymm
  · refine (Order.isNormal_iff.1 isNormal_veblen_zero).2 ω isSuccLimit_omega0 _ fun x hx => ?_
    obtain ⟨n, rfl⟩ := lt_omega0.1 hx
    exact (veblen_zero_le_veblen_zero.2 le_self_add).trans
      (Ordinal.le_iSup (fun n : ℕ => veblen ((n : Ord) + 1) 0) n)
  · refine Ordinal.iSup_le fun n => veblen_zero_le_veblen_zero.2 ?_
    have h : ((n + 1 : ℕ) : Ord) < ω := natCast_lt_omega0 (n + 1)
    simp only [Nat.cast_succ] at h
    exact h.le

theorem veblen_omega_succ_eq_iSup (ν : Ord) :
    veblen ω (Order.succ ν) = ⨆ n : ℕ, veblen ((n : Ord) + 1) (Order.succ (veblen ω ν)) := by
  let θ : Ord := ⨆ n : ℕ, veblen ((n : Ord) + 1) (Order.succ (veblen ω ν))
  apply le_antisymm
  · have hmem : θ ∈ Set.range (veblen ω) := by
      rw [mem_range_veblen omega0_pos.ne']
      intro b hb
      obtain ⟨k, rfl⟩ := lt_omega0.1 hb
      apply le_antisymm
      · have hmono : Monotone (fun n : ℕ => veblen ((n : Ord) + 1) (Order.succ (veblen ω ν))) :=
          fun i j hij => veblen_left_monotone _ (add_le_add (Nat.cast_le.2 hij) le_rfl)
        have hθ_eq : θ = ⨆ n : ℕ, veblen (((n + k : ℕ) : Ord) + 1) (Order.succ (veblen ω ν)) := by
          apply le_antisymm
          · exact Ordinal.iSup_le fun n =>
              (hmono (Nat.le_add_right n k)).trans
                (Ordinal.le_iSup (fun n : ℕ => veblen (((n + k : ℕ) : Ord) + 1) (Order.succ (veblen ω ν))) n)
          · exact Ordinal.iSup_le fun n =>
              Ordinal.le_iSup (fun m : ℕ => veblen ((m : Ord) + 1) (Order.succ (veblen ω ν))) (n + k)
        rw [hθ_eq, (isNormal_veblen (k : Ord)).map_iSup Ordinal.bddAbove_of_small]
        refine Ordinal.iSup_le fun n => ?_
        have hlt : (k : Ord) < ((n + k : ℕ) : Ord) + 1 :=
          (Nat.cast_le.2 (Nat.le_add_left k n)).trans_lt (Order.lt_add_one_iff.2 le_rfl)
        rw [veblen_veblen_of_lt hlt]
        exact Ordinal.le_iSup
          (fun m : ℕ => veblen (((m + k : ℕ) : Ord) + 1) (Order.succ (veblen ω ν))) n
      · exact right_le_veblen _ _
    obtain ⟨γ, hγ⟩ := hmem
    have hlt : veblen ω ν < θ :=
      (Order.lt_succ _).trans_le
        ((right_le_veblen ((0 : ℕ) + 1) _).trans
          (Ordinal.le_iSup (fun n : ℕ => veblen ((n : Ord) + 1) (Order.succ (veblen ω ν))) 0))
    rw [← hγ, veblen_lt_veblen_iff_right] at hlt
    change veblen ω (Order.succ ν) ≤ θ
    rw [← hγ]
    exact veblen_le_veblen_iff_right.2 (Order.succ_le_of_lt hlt)
  · refine Ordinal.iSup_le fun n => ?_
    have hlt : ((n : Ord) + 1) < ω := by
      have h : ((n + 1 : ℕ) : Ord) < ω := natCast_lt_omega0 (n + 1)
      simp only [Nat.cast_succ] at h
      exact h
    calc veblen ((n : Ord) + 1) (Order.succ (veblen ω ν))
        ≤ veblen ((n : Ord) + 1) (veblen ω (Order.succ ν)) :=
          veblen_le_veblen_iff_right.2 (Order.succ_le_of_lt (veblen_lt_veblen_iff_right.2 (Order.lt_succ ν)))
      _ = veblen ω (Order.succ ν) := veblen_veblen_of_lt hlt _

/-! ### 2. `ForkPos`, `VTm`, `Cov`, `PatPos`, `PatOmega`, and `val` -/

/-- A `(k + 1)`-fork `c <₂ b₁ < ... < b_{k+1} = b`. -/
def ForkPos (rows : Rows) : ℕ → Ord → Ord → Prop
  | 0 => fun c b => c < b ∧ rows 2 c b
  | k + 1 => fun c b => (∃ b', ForkPos rows k c b' ∧ b' < b) ∧ rows 2 c b

theorem ForkPos.lt : ∀ {k : ℕ} {c b : Ord}, ForkPos rows k c b → c < b
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨⟨_, hf, hlt⟩, _⟩ => (ForkPos.lt hf).trans hlt

theorem ForkPos.rowTwo : ∀ {k : ℕ} {c b : Ord}, ForkPos rows k c b → rows 2 c b
  | 0, _, _, h => h.2
  | _ + 1, _, _, ⟨_, h2⟩ => h2

theorem ForkPos.ex : ∀ k : ℕ, Ex rows (ForkPos rows k)
  | 0 => Ex.lt.guard (k := 2) le_rfl
  | k + 1 => ((ForkPos.ex k).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) le_rfl

/-- Terms built from `0`, `φ(n, a) + r` (`n : ℕ`), and `φ(ω, a) + r`. -/
inductive VTm where
  | nil
  | veb (n : ℕ) (a r : VTm)
  | vebOmega (a r : VTm)

/-- Cover predicate for `VTm` in `(u, y]`. -/
def Cov (rows : Rows) : VTm → Ord → Ord → Prop
  | .nil => fun u y => u ≤ y
  | .veb 0 a r => fun u y =>
      ∃ z, (∃ x, u < x ∧ (Cov rows a x z ∧ rows 1 x z)) ∧ Cov rows r z y
  | .veb (k + 1) a r => fun u y =>
      ∃ e, (∃ c, u < c ∧ ((∃ b, ForkPos rows k c b ∧ Cov rows a b e) ∧ rows 1 c e)) ∧
        Cov rows r e y
  | .vebOmega a r => fun u y =>
      ∃ e, (∃ c, u < c ∧ ((∃ b, (c < b ∧ rows 2 c b) ∧
        ((∃ b', b < b' ∧ Cov rows a b' e) ∧ rows 1 b e)) ∧ rows 1 c e)) ∧
        Cov rows r e y

/-- A `(k + 1)`-fork pattern `(c, e)` carrying `Cov rows a` above its top `b`. -/
def PatPos (rows : Rows) (k : ℕ) (a : VTm) (c e : Ord) : Prop :=
  (∃ b, ForkPos rows k c b ∧ Cov rows a b e) ∧ rows 1 c e

/-- An `ω`-level pattern `(c, e)`: `c <₂ b <₁ e` carrying `Cov rows a` strictly above `b`. -/
def PatOmega (rows : Rows) (a : VTm) (c e : Ord) : Prop :=
  (∃ b, (c < b ∧ rows 2 c b) ∧ ((∃ b', b < b' ∧ Cov rows a b' e) ∧ rows 1 b e)) ∧ rows 1 c e

theorem Cov.le : ∀ {t : VTm} {u y : Ord}, Cov rows t u y → u ≤ y
  | .nil, _, _, h => h
  | .veb 0 _ _, _, _, ⟨_, ⟨_, h1, h2, _⟩, h3⟩ => (h1.le.trans (Cov.le h2)).trans (Cov.le h3)
  | .veb (_ + 1) _ _, _, _, ⟨_, ⟨_, h1, ⟨⟨_, hf, h3⟩, _⟩⟩, h4⟩ =>
      ((h1.le.trans (ForkPos.lt hf).le).trans (Cov.le h3)).trans (Cov.le h4)
  | .vebOmega _ _, _, _, ⟨_, ⟨_, h1, ⟨⟨_, ⟨h2, _⟩, ⟨⟨_, h3, h4⟩, _⟩⟩, _⟩⟩, h5⟩ =>
      (((h1.le.trans h2.le).trans h3.le).trans (Cov.le h4)).trans (Cov.le h5)

theorem PatPos.lt {k : ℕ} {a : VTm} {c e : Ord} : PatPos rows k a c e → c < e
  | ⟨⟨_, hf, hC⟩, _⟩ => (ForkPos.lt hf).trans_le hC.le

theorem PatOmega.lt {a : VTm} {c e : Ord} : PatOmega rows a c e → c < e
  | ⟨⟨_, ⟨hcb, _⟩, ⟨⟨_, hbb', hC⟩, _⟩⟩, _⟩ => (hcb.trans hbb').trans_le hC.le

theorem Cov.ex : ∀ t : VTm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .veb 0 a r =>
      (Ex.lt.comp ((Cov.ex a).guard (by decide)) (fun _ _ h => h.1.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)
  | .veb (k + 1) a r =>
      (Ex.lt.comp (((ForkPos.ex k).comp (Cov.ex a) (fun _ _ h => h.le)).guard (by decide))
        (fun _ _ h => (PatPos.lt h).le)).comp
        (Cov.ex r) (fun _ _ h => h.le)
  | .vebOmega a r =>
      (Ex.lt.comp
        (((Ex.lt.guard (k := 2) le_rfl).comp
          ((Ex.lt.comp (Cov.ex a) (fun _ _ h => h.le)).guard (by decide))
          (fun _ _ h => by rcases h with ⟨⟨_, h1, h2⟩, _⟩; exact h1.le.trans h2.le)).guard
          (by decide))
        (fun _ _ h => (PatOmega.lt h).le)).comp
        (Cov.ex r) (fun _ _ h => h.le)

theorem PatPos.ex (k : ℕ) (a : VTm) : Ex rows (PatPos rows k a) :=
  ((ForkPos.ex k).comp (Cov.ex a) (fun _ _ h => h.le)).guard (by decide)

theorem PatOmega.ex (a : VTm) : Ex rows (PatOmega rows a) :=
  ((Ex.lt.guard (k := 2) le_rfl).comp
    ((Ex.lt.comp (Cov.ex a) (fun _ _ h => h.le)).guard (by decide))
    (fun _ _ h => by rcases h with ⟨⟨_, h1, h2⟩, _⟩; exact h1.le.trans h2.le)).guard
    (by decide)

/-- Ordinal value of a term. -/
noncomputable def val : VTm → Ord
  | .nil => 0
  | .veb n a r => veblen (n : Ord) (val a) + val r
  | .vebOmega a r => veblen ω (val a) + val r

/-- `n` consecutive copies of `veb 0 c nil` (`ω^(val c) * n`). -/
def rep (c : VTm) : ℕ → VTm
  | 0 => .nil
  | n + 1 => .veb 0 c (rep c n)

theorem val_rep (c : VTm) : ∀ n : ℕ, val (rep c n) = ω ^ val c * (n : Ord)
  | 0 => by simp [rep, val]
  | n + 1 => by
    rw [rep, val, Nat.cast_zero, veblen_zero_apply, val_rep c n,
      RnSigmaOmegaOmega.natCast_succ_eq, mul_add, mul_one]

/-- `m`-fold iteration of `φ(k, ·)` starting at `s`. -/
def iterVeb (k : ℕ) (s : VTm) : ℕ → VTm
  | 0 => s
  | m + 1 => .veb k (iterVeb k s m) .nil

theorem val_iterVeb (k : ℕ) (s : VTm) :
    ∀ m : ℕ, val (iterVeb k s m) = (veblen (k : Ord))^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterVeb, val, val_iterVeb k s m, Function.iterate_succ_apply']
    simp [val]

/-- `m`-fold iteration of `φ(ω, ·)` starting at `0`. -/
def vebOmegaIter : ℕ → VTm
  | 0 => .nil
  | m + 1 => .vebOmega (vebOmegaIter m) .nil

theorem val_vebOmegaIter : ∀ m : ℕ, val (vebOmegaIter m) = (veblen ω)^[m] 0
  | 0 => rfl
  | m + 1 => by
    rw [vebOmegaIter, val, val_vebOmegaIter m, Function.iterate_succ_apply']
    simp [val]

/-! ### 3. Fork generation from `c <₂ b <₁ d`, `fork_iter_cofinal`, `dom`, and `rank` -/

/-- If `c <₂ b <₁ d`, then `<₂`-successors of `c` are cofinal below `b`. -/
theorem exists_rowTwo_between_of_rowOne_above (hR : presents (· ≤ 2) false rows)
    {c b d u : Ord} (hcb : c < b) (hbd : b < d) (hub : u < b)
    (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    ∃ b' < b, u < b' ∧ rows 2 c b' := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  -- Formula `∃ y, u < y ∧ R 2 c y` with parameters `v 0 = c < b`, `v 1 = u < b`.
  let mat : Matrix := .neg (.conj (.neg (.le 0 2)) (.row 2 1 0))
  have hscope : mat.inScope ([1].sum + 2) := by
    simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun i => if i = 0 then c else u
  have hv : ∀ i < 2, v i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [v, hcb, hub]
  have hsat_d : sigma rows (· ≤ 2) false d mat [1] v := by
    simp only [sigma]
    refine ⟨fun _ => b, fun _ => hbd, ?_⟩
    simp [mat, Matrix.eval, v, h2cb, not_le.mpr hub]
  have hsat_b : sigma rows (· ≤ 2) false b mat [1] v :=
    (((hR.2 1 Nat.one_pos h1 b d).mp h1bd).2 [1] (by simp) 2 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨w, hw, heval⟩ := hsat_b
  simp [mat, Matrix.eval, v] at heval
  exact ⟨w 0, hw 0, heval.1, heval.2⟩

/-- Every `P₃`-configuration `c <₂ b <₁ d` produces `(n + 1)`-forks below `b` for every `n`. -/
theorem exists_forkPos_below (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    ∀ n : ℕ, ∃ b' < b, ForkPos rows n c b'
  | 0 => by
    obtain ⟨b', hb'lt, hcb', h2⟩ :=
      exists_rowTwo_between_of_rowOne_above hR hcb hbd hcb h2cb h1bd
    exact ⟨b', hb'lt, hcb', h2⟩
  | n + 1 => by
    obtain ⟨b₁, hb₁lt, hf₁⟩ := exists_forkPos_below hR hcb hbd h2cb h1bd n
    obtain ⟨b₂, hb₂lt, hb₁b₂, h2⟩ :=
      exists_rowTwo_between_of_rowOne_above hR hcb hbd hb₁lt h2cb h1bd
    exact ⟨b₂, hb₂lt, ⟨b₁, hf₁, hb₁b₂⟩, h2⟩

theorem rowOne_refl (hR : presents (· ≤ 2) false rows) (x : Ord) : rows 1 x x :=
  (hR.2 1 Nat.one_pos (by decide) x x).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : VTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (Cov rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (Cov rows c x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((Cov.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem rep_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : VTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) :
    ∀ n : ℕ, ∀ u < x, ∃ y' < x, Cov rows (rep c n) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := rep_cofinal hR hxy hz hC n z' hz'
    exact ⟨y', hy', z', hx', h⟩

theorem cov_add_one_of_isSuccLimit (hR : presents (· ≤ 2) false rows) {c : Ord}
    (hlim : Order.IsSuccLimit c) {z : Ord} (hz : z < c) :
    ∃ y < c, Cov rows (.veb 0 .nil .nil) z y :=
  ⟨Order.succ z, hlim.succ_lt hz, Order.succ z,
    ⟨Order.succ z, Order.lt_succ z, le_rfl, rowOne_refl hR _⟩, le_rfl⟩

/-- **Uniform fork iteration lemma.** On any `(k + 1)`-fork `ForkPos rows k c b`, if `s` is
cofinally covered below `c` and below `b`, then `iterVeb k s m` is cofinally covered below `c`
and below `b` for every `m : ℕ`. -/
theorem fork_iter_cofinal (hR : presents (· ≤ 2) false rows) {k : ℕ} {c b : Ord}
    (hf : ForkPos rows k c b) {s : VTm}
    (hs : (∀ u < c, ∃ y < c, Cov rows s u y) ∧ (∀ u < b, ∃ y < b, Cov rows s u y)) :
    ∀ m : ℕ, (∀ u < c, ∃ y < c, Cov rows (iterVeb k s m) u y) ∧
      (∀ u < b, ∃ y < b, Cov rows (iterVeb k s m) u y)
  | 0 => hs
  | m + 1 => by
    have ih := fork_iter_cofinal hR hf hs m
    have h2 : rows 2 c b := ForkPos.rowTwo hf
    have h1 : rows 1 c b := rowOne_of_rowTwo hR h2
    have hcb : c < b := ForkPos.lt hf
    cases k with
    | zero =>
      have hc : ∀ u < c, ∃ y < c, Cov rows (iterVeb 0 s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 c hcb
        have hcz : rows 1 c z := rowOne_between hR (by decide) hCz.le hz.le h1
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (Cov rows (iterVeb 0 s m) x z ∧ rows 1 x z)) :=
          Ex.lt.comp ((Cov.ex (iterVeb 0 s m)).guard (by decide)) (fun _ _ h => h.1.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hCz, hcz⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (Cov.ex _).lift hR h2 hc⟩
    | succ j =>
      obtain ⟨⟨b', hfj, hb'b⟩, _⟩ := hf
      have hc : ∀ u < c, ∃ y < c, Cov rows (iterVeb (j + 1) s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 b' hb'b
        have hcz : rows 1 c z :=
          rowOne_between hR (by decide) ((ForkPos.lt hfj).le.trans hCz.le) hz.le h1
        have hP : PatPos rows j (iterVeb (j + 1) s m) c z := ⟨⟨b', hfj, hCz⟩, hcz⟩
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ PatPos rows j (iterVeb (j + 1) s m) x z) :=
          Ex.lt.comp (PatPos.ex j (iterVeb (j + 1) s m)) (fun _ _ h => h.lt.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hP⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (Cov.ex _).lift hR h2 hc⟩

/-- **Domination (by plain structural induction on `VTm`).**
If `t` is covered in `(u, y]` and `β < val t`, some term `s` with `β ≤ val s < val t`
is covered in `(u, z]` for some `z < y`. -/
theorem dom (hR : presents (· ≤ 2) false rows) : ∀ (t : VTm) (u y : Ord), Cov rows t u y →
    ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | veb n a r iha ihr =>
    cases n with
    | zero =>
      rintro u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
      rw [val, Nat.cast_zero, veblen_zero_apply] at hβ ⊢
      have hwa : ω ^ val a ≤ ω ^ val a + val r := le_self_add
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · rcases eq_or_ne (val a) 0 with h0 | h0
        · rw [h0, opow_zero] at h
          obtain rfl : β = 0 := Order.lt_one_iff.1 h
          refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
          exact (opow_pos _ omega0_pos).trans_le hwa
        · obtain ⟨γ, hγ, m, hm⟩ := (lt_omega0_opow h0).1 h
          obtain ⟨c, z, hγc, hca, hz, hCc⟩ := iha x z₁ hCa γ hγ
          obtain ⟨y', hy', hrep⟩ := rep_cofinal hR hx hz hCc m u hux
          refine ⟨rep c m, y', ?_, ?_, hy'.trans_le (hCa.le.trans hCr.le), hrep⟩
          · rw [val_rep]
            exact hm.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγc) le_rfl)
          · rw [val_rep]
            exact (opow_mul_lt_opow (natCast_lt_omega0 m) hca).trans_le hwa
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
        refine ⟨.veb 0 a s, z, ?_, ?_, hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
        · rw [val, Nat.cast_zero, veblen_zero_apply]; exact add_le_add le_rfl hs1
        · rw [val, Nat.cast_zero, veblen_zero_apply]; exact (add_lt_add_iff_left _).2 hs2
    | succ k =>
      rintro u y ⟨e, ⟨c, huc, hP⟩, hCr⟩ β hβ
      rw [val, Nat.cast_succ] at hβ ⊢
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
        have hcb : c < b := ForkPos.lt hf
        have h2 : rows 2 c b := ForkPos.rowTwo hf
        have hlimc : Order.IsSuccLimit c :=
          Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
        rcases veblen_succ_split (k : Ord) (val a) β h with h0 | ⟨ν, hν, hb⟩
        · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
          obtain ⟨m, hm⟩ := h0
          have hnil : (∀ w < c, ∃ z < c, Cov rows .nil w z) ∧
              (∀ w < b, ∃ z < b, Cov rows .nil w z) :=
            ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal hR hf hnil m).1 u huc
          refine ⟨iterVeb k .nil m, z, by rw [val_iterVeb, val]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [val_iterVeb, val]
          exact (iterate_veblen_lt (veblen_pos (o := (k : Ord) + 1) (a := val a)) m).trans_le
            le_self_add
        · obtain ⟨s₀, z₀, hνs, hsa, hz₀, hCs₀⟩ := iha b e hCa ν hν
          have h1z₀ : rows 1 c z₀ :=
            rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
          have hPs₀ : PatPos rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
          have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows k s₀ x z) :=
            Ex.lt.comp (PatPos.ex k s₀) (fun _ _ h => h.lt.le)
          let sb : VTm := .veb (k + 1) s₀ (.veb 0 .nil .nil)
          have hsb_val : val sb = Order.succ (veblen ((k : Ord) + 1) (val s₀)) := by
            simp [sb, val, Nat.cast_succ, Order.succ_eq_add_one]
          have hsb_c : ∀ w < c, ∃ z < c, Cov rows sb w z := by
            intro w hw
            obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
            obtain ⟨z₂, hz₂, hC1⟩ := cov_add_one_of_isSuccLimit hR hlimc hz₁
            exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
          have hsb_cof : (∀ w < c, ∃ z < c, Cov rows sb w z) ∧
              (∀ w < b, ∃ z < b, Cov rows sb w z) :=
            ⟨hsb_c, (Cov.ex sb).lift hR h2 hsb_c⟩
          have hb' : β < veblen ((k : Ord) + 1) (Order.succ (val s₀)) :=
            hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
          rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
          obtain ⟨m, hm⟩ := hb'
          rw [← veblen_add_one] at hm
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal hR hf hsb_cof m).1 u huc
          refine ⟨iterVeb k sb m, z, by rw [val_iterVeb, hsb_val]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [val_iterVeb, hsb_val]
          have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
          have hlt0 : Order.succ (veblen ((k : Ord) + 1) (val s₀)) <
              veblen ((k : Ord) + 1) (val a) :=
            succ_lt_veblen_of_pos hpos (veblen_lt_veblen_iff_right.2 hsa)
          exact (iterate_veblen_lt hlt0 m).trans_le le_self_add
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
        refine ⟨.veb (k + 1) a s, z, ?_, ?_, hz, e, ⟨c, huc, hP⟩, hCs⟩
        · rw [val, Nat.cast_succ]; exact add_le_add le_rfl hs1
        · rw [val, Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hs2
  | vebOmega a r iha ihr =>
    rintro u y ⟨e, ⟨c, huc, hP⟩, hCr⟩ β hβ
    rw [val] at hβ ⊢
    rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
    · obtain ⟨⟨b, ⟨hcb, h2⟩, ⟨⟨b', hbb', hCa⟩, h1be⟩⟩, h1ce⟩ := hP
      have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2
      have hbe : b < e := hbb'.trans_le hCa.le
      have hlimc : Order.IsSuccLimit c :=
        Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
      rcases veblen_omega_split (val a) β h with h0 | ⟨ν, hν, hb⟩
      · rw [veblen_omega_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
        obtain ⟨n, hn⟩ := h0
        obtain ⟨bn, hbn, hfn⟩ := exists_forkPos_below hR hcb hbe h2 h1be n
        have hPn : PatPos rows n .nil c bn :=
          ⟨⟨bn, hfn, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hfn)⟩
        have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows n .nil x z) :=
          Ex.lt.comp (PatPos.ex n .nil) (fun _ _ h => h.lt.le)
        obtain ⟨z, hzc, hx⟩ := hΦ.reflect hR h1cb huc ⟨bn, hbn, c, huc, hPn⟩
        refine ⟨.veb (n + 1) .nil .nil, z, ?_, ?_,
          hzc.trans ((hcb.trans hbe).trans_le hCr.le), z, hx, le_rfl⟩
        · simp only [val, Nat.cast_succ, add_zero]; exact hn.le
        · simp only [val, Nat.cast_succ, add_zero]
          have hltω : ((n : Ord) + 1) < ω := by
            have hh : ((n + 1 : ℕ) : Ord) < ω := natCast_lt_omega0 (n + 1)
            simpa [Nat.cast_succ] using hh
          exact ((veblen_zero_lt_veblen_zero.2 hltω).trans_le
            (veblen_le_veblen_iff_right.2 zero_le)).trans_le le_self_add
      · obtain ⟨s₀, z₀, hνs, hsa, hz₀, hCs₀⟩ := iha b' e hCa ν hν
        have h1bz₀ : rows 1 b z₀ :=
          rowOne_between hR (by decide) (hbb'.le.trans hCs₀.le) hz₀.le h1be
        have h1cz₀ : rows 1 c z₀ :=
          rowOne_between hR (by decide) ((hcb.trans hbb').le.trans hCs₀.le) hz₀.le h1ce
        have hPs₀ : PatOmega rows s₀ c z₀ :=
          ⟨⟨b, ⟨hcb, h2⟩, ⟨⟨b', hbb', hCs₀⟩, h1bz₀⟩⟩, h1cz₀⟩
        have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatOmega rows s₀ x z) :=
          Ex.lt.comp (PatOmega.ex s₀) (fun _ _ h => h.lt.le)
        let sb : VTm := .vebOmega s₀ (.veb 0 .nil .nil)
        have hsb_val : val sb = Order.succ (veblen ω (val s₀)) := by
          simp [sb, val, Order.succ_eq_add_one]
        have hsb_c : ∀ w < c, ∃ z < c, Cov rows sb w z := by
          intro w hw
          obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1ce hw ⟨z₀, hz₀, c, hw, hPs₀⟩
          obtain ⟨z₂, hz₂, hC1⟩ := cov_add_one_of_isSuccLimit hR hlimc hz₁
          exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
        have hsb_b : ∀ w < b, ∃ z < b, Cov rows sb w z :=
          (Cov.ex sb).lift hR h2 hsb_c
        have hb' : β < veblen ω (Order.succ (val s₀)) :=
          hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
        rw [veblen_omega_succ_eq_iSup, Ordinal.lt_iSup_iff] at hb'
        obtain ⟨n, hn⟩ := hb'
        obtain ⟨bn, hbn, hfn⟩ := exists_forkPos_below hR hcb hbe h2 h1be n
        obtain ⟨z₁, hz₁b, hCz₁⟩ := hsb_b bn hbn
        have h1cz₁ : rows 1 c z₁ :=
          rowOne_between hR (by decide) ((ForkPos.lt hfn).le.trans hCz₁.le) hz₁b.le h1cb
        have hPnsb : PatPos rows n sb c z₁ := ⟨⟨bn, hfn, hCz₁⟩, h1cz₁⟩
        have hΨ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows n sb x z) :=
          Ex.lt.comp (PatPos.ex n sb) (fun _ _ h => h.lt.le)
        obtain ⟨z, hzc, hx⟩ := hΨ.reflect hR h1cb huc ⟨z₁, hz₁b, c, huc, hPnsb⟩
        refine ⟨.veb (n + 1) sb .nil, z, ?_, ?_,
          hzc.trans ((hcb.trans hbe).trans_le hCr.le), z, hx, le_rfl⟩
        · simp only [val, Nat.cast_succ, add_zero, hsb_val]; exact hn.le
        · simp only [val, Nat.cast_succ, add_zero, hsb_val]
          have hltω : ((n : Ord) + 1) < ω := by
            have hh : ((n + 1 : ℕ) : Ord) < ω := natCast_lt_omega0 (n + 1)
            simpa [Nat.cast_succ] using hh
          have hstep : veblen ((n : Ord) + 1) (Order.succ (veblen ω (val s₀))) <
              veblen ω (val a) := by
            calc veblen ((n : Ord) + 1) (Order.succ (veblen ω (val s₀)))
                < veblen ((n : Ord) + 1) (veblen ω (val a)) :=
                  veblen_lt_veblen_iff_right.2
                    (succ_lt_veblen_of_pos omega0_pos (veblen_lt_veblen_iff_right.2 hsa))
              _ = veblen ω (val a) := veblen_veblen_of_lt hltω (val a)
          exact hstep.trans_le le_self_add
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
      refine ⟨.vebOmega a s, z, ?_, ?_, hz, e, ⟨c, huc, hP⟩, hCs⟩
      · rw [val]; exact add_le_add le_rfl hs1
      · rw [val]; exact (add_lt_add_iff_left _).2 hs2

/-- **General Veblen rank lemma.** If `x ≤₁ y` and `Cov rows t x y`, then `ω ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : VTm, val t = v →
    ∀ x y, rows 1 x y → Cov rows t x y → ω ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect hR hxy hz hCs hu
    exact ⟨x', hux, hCx.le.trans_lt hz', (opow_dvd_opow ω hs1).trans
      (IH (val s) (ht ▸ hs2) s rfl x' z' hx hCx)⟩

/-- Helper: if `PatPos rows k a c e` holds and `β < veblen (k + 1) (val a)`, then some
term `s` with `β ≤ val s` is covered in `[c, z₂]` for some `z₂ < b` (where `b` is the
fork top). -/
theorem patPos_dominate_at_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm}
    {c e : Ord} (hP : PatPos rows k a c e) {β : Ord}
    (hβ : β < veblen ((k : Ord) + 1) (val a)) :
    ∃ b, ForkPos rows k c b ∧ ∃ s : VTm, β ≤ val s ∧ ∃ z₂ < b, Cov rows s c z₂ := by
  obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
  have hcb : c < b := ForkPos.lt hf
  have h2 : rows 2 c b := ForkPos.rowTwo hf
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
  refine ⟨b, hf, ?_⟩
  rcases veblen_succ_split (k : Ord) (val a) β hβ with h0 | ⟨ν, hν, hb⟩
  · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hnil : (∀ w < c, ∃ z < c, Cov rows .nil w z) ∧
        (∀ w < b, ∃ z < b, Cov rows .nil w z) :=
      ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal hR hf hnil m).2 c hcb
    exact ⟨iterVeb k .nil m, by rw [val_iterVeb, val]; exact hm.le, z₂, hz₂, hCz₂⟩
  · obtain ⟨s₀, z₀, hνs, -, hz₀, hCs₀⟩ := dom hR a b e hCa ν hν
    have h1z₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
    have hPs₀ : PatPos rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
    have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows k s₀ x z) :=
      Ex.lt.comp (PatPos.ex k s₀) (fun _ _ h => h.lt.le)
    let sb : VTm := .veb (k + 1) s₀ (.veb 0 .nil .nil)
    have hsb_val : val sb = Order.succ (veblen ((k : Ord) + 1) (val s₀)) := by
      simp [sb, val, Nat.cast_succ, Order.succ_eq_add_one]
    have hsb_c : ∀ w < c, ∃ z < c, Cov rows sb w z := by
      intro w hw
      obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
      obtain ⟨z₂, hz₂, hC1⟩ := cov_add_one_of_isSuccLimit hR hlimc hz₁
      exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
    have hsb_cof : (∀ w < c, ∃ z < c, Cov rows sb w z) ∧
        (∀ w < b, ∃ z < b, Cov rows sb w z) :=
      ⟨hsb_c, (Cov.ex sb).lift hR h2 hsb_c⟩
    have hb' : β < veblen ((k : Ord) + 1) (Order.succ (val s₀)) :=
      hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
    rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
    obtain ⟨m, hm⟩ := hb'
    rw [← veblen_add_one] at hm
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal hR hf hsb_cof m).2 c hcb
    exact ⟨iterVeb k sb m, by rw [val_iterVeb, hsb_val]; exact hm.le, z₂, hz₂, hCz₂⟩

/-- `PatPos rows k a c e → veblen (k + 1) (val a) ∣ c`. -/
theorem veblen_dvd_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm} {c e : Ord}
    (hP : PatPos rows k a c e) : veblen ((k : Ord) + 1) (val a) ∣ c := by
  have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  rw [← opow_veblen_of_pos hpos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, hf, s, hβs, z₂, hz₂, hCz₂⟩ := patPos_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR (ForkPos.rowTwo hf)
  obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect hR h1' hz₂ hCz₂ hu
  exact ⟨x', hux, hCx.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' hx hCx)⟩

/-- `PatPos rows k a c e → veblen (k + 1) (val a) ≤ c`. -/
theorem veblen_le_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm} {c e : Ord}
    (hP : PatPos rows k a c e) : veblen ((k : Ord) + 1) (val a) ≤ c := by
  have ⟨⟨b, hf, _⟩, _⟩ := hP
  have hne : c ≠ 0 :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hf) (ForkPos.rowTwo hf)).bot_lt.ne'
  exact Ordinal.le_of_dvd hne (veblen_dvd_source hR hP)

/-- Helper: if `PatOmega rows a c e` holds and `β < veblen ω (val a)`, then some
term `s` with `β ≤ val s` is covered in `[c, z₂]` for some `z₂ < b` (with `c <₂ b`). -/
theorem patOmega_dominate_at_source (hR : presents (· ≤ 2) false rows) {a : VTm}
    {c e : Ord} (hP : PatOmega rows a c e) {β : Ord} (hβ : β < veblen ω (val a)) :
    ∃ b, (c < b ∧ rows 2 c b) ∧ ∃ s : VTm, β ≤ val s ∧ ∃ z₂ < b, Cov rows s c z₂ := by
  obtain ⟨⟨b, ⟨hcb, h2⟩, ⟨⟨b', hbb', hCa⟩, h1be⟩⟩, h1ce⟩ := hP
  have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2
  have hbe : b < e := hbb'.trans_le hCa.le
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
  refine ⟨b, ⟨hcb, h2⟩, ?_⟩
  rcases veblen_omega_split (val a) β hβ with h0 | ⟨ν, hν, hb⟩
  · rw [veblen_omega_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
    obtain ⟨n, hn⟩ := h0
    obtain ⟨bn, hbn, hfn⟩ := exists_forkPos_below hR hcb hbe h2 h1be n
    have hPn : PatPos rows n .nil c bn :=
      ⟨⟨bn, hfn, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hfn)⟩
    have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows n .nil x z) :=
      Ex.lt.comp (PatPos.ex n .nil) (fun _ _ h => h.lt.le)
    have hc_cof : ∀ w < c, ∃ z < c, Cov rows (.veb (n + 1) .nil .nil) w z := by
      intro w hw
      obtain ⟨z, hzc, hx⟩ := hΦ.reflect hR h1cb hw ⟨bn, hbn, c, hw, hPn⟩
      exact ⟨z, hzc, z, hx, le_rfl⟩
    obtain ⟨z₂, hz₂, hCz₂⟩ := (Cov.ex (.veb (n + 1) .nil .nil)).lift hR h2 hc_cof c hcb
    exact ⟨.veb (n + 1) .nil .nil, by simp [val, Nat.cast_succ]; exact hn.le, z₂, hz₂, hCz₂⟩
  · obtain ⟨s₀, z₀, hνs, -, hz₀, hCs₀⟩ := dom hR a b' e hCa ν hν
    have h1bz₀ : rows 1 b z₀ :=
      rowOne_between hR (by decide) (hbb'.le.trans hCs₀.le) hz₀.le h1be
    have h1cz₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) ((hcb.trans hbb').le.trans hCs₀.le) hz₀.le h1ce
    have hPs₀ : PatOmega rows s₀ c z₀ :=
      ⟨⟨b, ⟨hcb, h2⟩, ⟨⟨b', hbb', hCs₀⟩, h1bz₀⟩⟩, h1cz₀⟩
    have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatOmega rows s₀ x z) :=
      Ex.lt.comp (PatOmega.ex s₀) (fun _ _ h => h.lt.le)
    let sb : VTm := .vebOmega s₀ (.veb 0 .nil .nil)
    have hsb_val : val sb = Order.succ (veblen ω (val s₀)) := by
      simp [sb, val, Order.succ_eq_add_one]
    have hsb_c : ∀ w < c, ∃ z < c, Cov rows sb w z := by
      intro w hw
      obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1ce hw ⟨z₀, hz₀, c, hw, hPs₀⟩
      obtain ⟨z₂, hz₂, hC1⟩ := cov_add_one_of_isSuccLimit hR hlimc hz₁
      exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
    have hsb_b : ∀ w < b, ∃ z < b, Cov rows sb w z :=
      (Cov.ex sb).lift hR h2 hsb_c
    have hb' : β < veblen ω (Order.succ (val s₀)) :=
      hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
    rw [veblen_omega_succ_eq_iSup, Ordinal.lt_iSup_iff] at hb'
    obtain ⟨n, hn⟩ := hb'
    obtain ⟨bn, hbn, hfn⟩ := exists_forkPos_below hR hcb hbe h2 h1be n
    obtain ⟨z₁, hz₁b, hCz₁⟩ := hsb_b bn hbn
    have h1cz₁ : rows 1 c z₁ :=
      rowOne_between hR (by decide) ((ForkPos.lt hfn).le.trans hCz₁.le) hz₁b.le h1cb
    have hPnsb : PatPos rows n sb c z₁ := ⟨⟨bn, hfn, hCz₁⟩, h1cz₁⟩
    have hΨ : Ex rows (fun w z => ∃ x, w < x ∧ PatPos rows n sb x z) :=
      Ex.lt.comp (PatPos.ex n sb) (fun _ _ h => h.lt.le)
    have hc_cof : ∀ w < c, ∃ z < c, Cov rows (.veb (n + 1) sb .nil) w z := by
      intro w hw
      obtain ⟨z, hzc, hx⟩ := hΨ.reflect hR h1cb hw ⟨z₁, hz₁b, c, hw, hPnsb⟩
      exact ⟨z, hzc, z, hx, le_rfl⟩
    obtain ⟨z₂, hz₂, hCz₂⟩ := (Cov.ex (.veb (n + 1) sb .nil)).lift hR h2 hc_cof c hcb
    exact ⟨.veb (n + 1) sb .nil, by simp [val, Nat.cast_succ, hsb_val]; exact hn.le,
      z₂, hz₂, hCz₂⟩

/-- `PatOmega rows a c e → veblen ω (val a) ∣ c`. -/
theorem veblen_omega_dvd_source (hR : presents (· ≤ 2) false rows) {a : VTm} {c e : Ord}
    (hP : PatOmega rows a c e) : veblen ω (val a) ∣ c := by
  rw [← opow_veblen_of_pos omega0_pos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, ⟨_, h2⟩, s, hβs, z₂, hz₂, hCz₂⟩ := patOmega_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR h2
  obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect hR h1' hz₂ hCz₂ hu
  exact ⟨x', hux, hCx.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' hx hCx)⟩

/-- `PatOmega rows a c e → veblen ω (val a) ≤ c`. -/
theorem veblen_omega_le_source (hR : presents (· ≤ 2) false rows) {a : VTm} {c e : Ord}
    (hP : PatOmega rows a c e) : veblen ω (val a) ≤ c := by
  have ⟨⟨b, ⟨hcb, h2⟩, _⟩, _⟩ := hP
  have hne : c ≠ 0 :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2).bot_lt.ne'
  exact Ordinal.le_of_dvd hne (veblen_omega_dvd_source hR hP)

/-! ### 4. `idxBelow` and the κ-index rank lemmas -/

/-- Number of canonical values strictly below `x`. Equals `valueIndex v` on canonical values. -/
noncomputable def idxBelow (x : Ord) : Ord :=
  ⨆ w : Set.Iio x, if h : w.1 ∈ canonicalRange 2 then Order.succ (valueIndex ⟨w.1, h⟩) else 0

theorem le_idxBelow {x : Ord} (w : canonicalRange 2) (hw : w.1 < x) :
    Order.succ (valueIndex w) ≤ idxBelow x := by
  have h := Ordinal.le_iSup
    (fun u : Set.Iio x => if h : u.1 ∈ canonicalRange 2 then Order.succ (valueIndex ⟨u.1, h⟩) else 0)
    ⟨w.1, hw⟩
  dsimp only at h
  rw [dif_pos w.2] at h
  exact h

theorem lt_idxBelow_iff {x α : Ord} :
    α < idxBelow x ↔ ∃ w : canonicalRange 2, w.1 < x ∧ α < Order.succ (valueIndex w) := by
  rw [idxBelow, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, hlt⟩
    by_cases hm : u ∈ canonicalRange 2
    · simp only [dif_pos hm] at hlt
      exact ⟨⟨u, hm⟩, hu, hlt⟩
    · simp only [dif_neg hm] at hlt
      exact absurd hlt (not_lt.2 zero_le)
  · rintro ⟨w, hwx, hlt⟩
    refine ⟨⟨w.1, hwx⟩, ?_⟩
    simpa [w.2] using hlt

theorem idxBelow_mono : Monotone idxBelow := by
  intro x y hxy
  refine Ordinal.iSup_le fun w => ?_
  by_cases hm : w.1 ∈ canonicalRange 2
  · simp only [dif_pos hm]
    exact le_idxBelow ⟨w.1, hm⟩ (w.2.trans_le hxy)
  · simp only [dif_neg hm]; exact zero_le

theorem idxBelow_canonical (v : canonicalRange 2) : idxBelow v.1 = valueIndex v := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun w => ?_
    by_cases hm : w.1 ∈ canonicalRange 2
    · simp only [dif_pos hm]
      exact Order.succ_le_of_lt ((idx_lt ⟨w.1, hm⟩ v).2 w.2)
    · simp only [dif_neg hm]; exact zero_le
  · apply le_of_forall_lt
    intro ξ hξ
    obtain ⟨w, hw⟩ := valueIndex_surjective_below (hξ.trans (valueIndex_lt_answer v))
    have hwv : w < v := (idx_lt w v).1 (hw.symm ▸ hξ)
    exact (Order.lt_succ ξ).trans_le (hw ▸ le_idxBelow w hwv)

theorem idxBelow_lt_of_lt_root (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (hx : x < coreBound) (hy : y < root (rows 1) x) : idxBelow y < idxBelow x := by
  have hL := laws hR
  have hC := closed hR
  have hmin : Min1 (rows 1) (root (rows 1) y) := root_min hL y
  have hry_lt : root (rows 1) y < root (rows 1) x := (root_le hL y).trans_lt hy
  obtain ⟨H', hW', hH'lt, hH'root⟩ := exists_wall_of_min_lt_root hL hC hmin hry_lt
  have hH'mem : H' ∈ canonicalRange 2 := (mem_canonicalRange_iff hR).2 ⟨hH'lt.trans hx, hW'⟩
  let v' : canonicalRange 2 := ⟨H', hH'mem⟩
  have hy_le_H' : y ≤ H' := by
    have h1 : rows 1 (root (rows 1) y) y := root_mem hL y
    rw [← hH'root] at h1
    exact (hW'.isLh_root hL).2 h1
  calc idxBelow y ≤ idxBelow v'.1 := idxBelow_mono hy_le_H'
    _ = valueIndex v' := idxBelow_canonical v'
    _ < Order.succ (valueIndex v') := Order.lt_succ _
    _ ≤ idxBelow x := le_idxBelow v' hH'lt

theorem not_zero_rowOne_pos (hR : presents (· ≤ 2) false rows) {y : Ord} (hy : 0 < y) :
    ¬ rows 1 0 y := by
  intro h1
  let mat : Matrix := .neg (.le 0 0)
  have hscope : mat.inScope ([1].sum + 0) := by simp [mat, Matrix.inScope]
  have hsat : sigma rows (· ≤ 2) false y mat [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hy, by simp [sigma, mat, Matrix.eval]⟩
  have h0 := (((hR.2 1 Nat.one_pos (by decide) 0 y).1 h1).2 [1] (by simp) 0 mat hscope
    (fun _ => 0) (fun _ h => absurd h (Nat.not_lt_zero _))).2 hsat
  obtain ⟨w, hw, _⟩ := h0
  exact (not_lt.2 zero_le) (hw 0)

theorem idxBelow_ne_zero_of_pos (hR : presents (· ≤ 2) false rows) {c : Ord}
    (hc : c < coreBound) (hc_pos : 0 < c) : idxBelow c ≠ 0 := by
  have h0mem : (0 : Ord) ∈ canonicalRange 2 := by
    rw [mem_canonicalRange_iff hR]
    refine ⟨hc_pos.trans hc, fun u hu y hy h1 => ?_⟩
    obtain rfl : u = 0 := nonpos_iff_eq_zero.1 hu
    exact not_zero_rowOne_pos hR hy h1
  have hpos : 0 < idxBelow c :=
    (lt_of_le_of_lt zero_le (Order.lt_succ _)).trans_le (le_idxBelow ⟨0, h0mem⟩ hc_pos)
  exact hpos.ne'

/-- **General Veblen κ-index rank lemma.** Below `coreBound`, if `x ≤₁ y` and `Cov rows t x y`,
then `ω ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : VTm, val t = v →
    ∀ x y, x < coreBound → rows 1 x y → Cov rows t x y → ω ^ v ∣ idxBelow x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hx hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx_lt, hw_lt⟩ := lt_idxBelow_iff.1 hα
    have hL := laws hR
    have hwx : w.1 < root (rows 1) x := by
      by_contra hge
      exact canonical_hardWall hR w (root (rows 1) x) (not_lt.1 hge) x hwx_lt (root_mem hL x)
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    have hr1y : rows 1 (root (rows 1) x) y := hL.trans (root_mem hL x) hxy
    have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
      Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
    have h1xz : rows 1 x z := rowOne_between hR (by decide) hCs.le hz.le hxy
    obtain ⟨z', hz', x', hwx', hCx', hx'⟩ :=
      hΦ.reflect hR hr1y hwx ⟨z, hz, x, hwx.trans_le (root_le hL x), hCs, h1xz⟩
    have hx'root : x' < root (rows 1) x := hCx'.le.trans_lt hz'
    have hx'lt : x' < coreBound := (hx'root.trans_le (root_le hL x)).trans hx
    have hα_lt : α < idxBelow x' := hw_lt.trans_le (le_idxBelow w hwx')
    exact ⟨idxBelow x', hα_lt, idxBelow_lt_of_lt_root hR hx hx'root,
      (opow_dvd_opow ω hs1).trans (IH (val s) (ht ▸ hs2) s rfl x' z' hx'lt hx' hCx')⟩

/-- Below `coreBound`, `PatPos rows k a c e → veblen (k + 1) (val a) ∣ idxBelow c`. -/
theorem veblen_dvd_idxBelow (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm} {c e : Ord}
    (hc : c < coreBound) (hP : PatPos rows k a c e) :
    veblen ((k : Ord) + 1) (val a) ∣ idxBelow c := by
  have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  rw [← opow_veblen_of_pos hpos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc_lt, hw_lt⟩ := lt_idxBelow_iff.1 hα
  have hL := laws hR
  have hwc : w.1 < root (rows 1) c := by
    by_contra hge
    exact canonical_hardWall hR w (root (rows 1) c) (not_lt.1 hge) c hwc_lt (root_mem hL c)
  obtain ⟨b, hf, s, hβs, z₂, hz₂, hCz₂⟩ := patPos_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR (ForkPos.rowTwo hf)
  have hrcb : rows 1 (root (rows 1) c) b := hL.trans (root_mem hL c) h1'
  have hwc_c : w.1 < c := hwc.trans_le (root_le hL c)
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1'
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz', x', hwx', hCx', hx'⟩ :=
    hΦ.reflect hR hrcb hwc ⟨z₂, hz₂, c, hwc_c, hCz₂, h1cz₂⟩
  have hx'root : x' < root (rows 1) c := hCx'.le.trans_lt hz'
  have hx'lt : x' < coreBound := (hx'root.trans_le (root_le hL c)).trans hc
  have hα_lt : α < idxBelow x' := hw_lt.trans_le (le_idxBelow w hwx')
  exact ⟨idxBelow x', hα_lt, idxBelow_lt_of_lt_root hR hc hx'root,
    (opow_dvd_opow ω hβs).trans (rank_idx hR (val s) s rfl x' z' hx'lt hx' hCx')⟩

/-- Below `coreBound`, `PatPos rows k a c e → veblen (k + 1) (val a) ≤ idxBelow c`. -/
theorem veblen_le_idxBelow (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm} {c e : Ord}
    (hc : c < coreBound) (hP : PatPos rows k a c e) :
    veblen ((k : Ord) + 1) (val a) ≤ idxBelow c := by
  have ⟨⟨b, hf, _⟩, _⟩ := hP
  have hc_pos : 0 < c :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hf) (ForkPos.rowTwo hf)).bot_lt
  exact Ordinal.le_of_dvd (idxBelow_ne_zero_of_pos hR hc hc_pos) (veblen_dvd_idxBelow hR hc hP)

/-- Below `coreBound`, `PatOmega rows a c e → veblen ω (val a) ∣ idxBelow c`. -/
theorem veblen_omega_dvd_idxBelow (hR : presents (· ≤ 2) false rows) {a : VTm} {c e : Ord}
    (hc : c < coreBound) (hP : PatOmega rows a c e) : veblen ω (val a) ∣ idxBelow c := by
  rw [← opow_veblen_of_pos omega0_pos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc_lt, hw_lt⟩ := lt_idxBelow_iff.1 hα
  have hL := laws hR
  have hwc : w.1 < root (rows 1) c := by
    by_contra hge
    exact canonical_hardWall hR w (root (rows 1) c) (not_lt.1 hge) c hwc_lt (root_mem hL c)
  obtain ⟨b, ⟨_, h2⟩, s, hβs, z₂, hz₂, hCz₂⟩ := patOmega_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR h2
  have hrcb : rows 1 (root (rows 1) c) b := hL.trans (root_mem hL c) h1'
  have hwc_c : w.1 < c := hwc.trans_le (root_le hL c)
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1'
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz', x', hwx', hCx', hx'⟩ :=
    hΦ.reflect hR hrcb hwc ⟨z₂, hz₂, c, hwc_c, hCz₂, h1cz₂⟩
  have hx'root : x' < root (rows 1) c := hCx'.le.trans_lt hz'
  have hx'lt : x' < coreBound := (hx'root.trans_le (root_le hL c)).trans hc
  have hα_lt : α < idxBelow x' := hw_lt.trans_le (le_idxBelow w hwx')
  exact ⟨idxBelow x', hα_lt, idxBelow_lt_of_lt_root hR hc hx'root,
    (opow_dvd_opow ω hβs).trans (rank_idx hR (val s) s rfl x' z' hx'lt hx' hCx')⟩

/-- Below `coreBound`, `PatOmega rows a c e → veblen ω (val a) ≤ idxBelow c`. -/
theorem veblen_omega_le_idxBelow (hR : presents (· ≤ 2) false rows) {a : VTm} {c e : Ord}
    (hc : c < coreBound) (hP : PatOmega rows a c e) : veblen ω (val a) ≤ idxBelow c := by
  have ⟨⟨b, ⟨hcb, h2⟩, _⟩, _⟩ := hP
  have hc_pos : 0 < c :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2).bot_lt
  exact Ordinal.le_of_dvd (idxBelow_ne_zero_of_pos hR hc hc_pos)
    (veblen_omega_dvd_idxBelow hR hc hP)

/-! ### 5. Main Theorems: `(n + 1)`-forks (`φ(n+1, 0)`), `P₃` (`φ(ω, 0)`), and `G₀` (`φ(ω+1, 0)`) -/

/-- Every `(n + 1)`-fork `ForkPos rows n c b` satisfies `φ(n + 1, 0) ∣ c`. -/
theorem fork_dvd_source (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hf : ForkPos rows n c b) : veblen ((n : Ord) + 1) 0 ∣ c :=
  veblen_dvd_source hR (a := .nil) ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩

/-- Every `(n + 1)`-fork `ForkPos rows n c b` satisfies `φ(n + 1, 0) ≤ c`. -/
theorem fork_le_source (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hf : ForkPos rows n c b) : veblen ((n : Ord) + 1) 0 ≤ c :=
  veblen_le_source hR (a := .nil) ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩

/-- Below `coreBound`, every `(n + 1)`-fork satisfies `φ(n + 1, 0) ∣ idxBelow c`. -/
theorem fork_dvd_idxBelow (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hc : c < coreBound) (hf : ForkPos rows n c b) : veblen ((n : Ord) + 1) 0 ∣ idxBelow c :=
  veblen_dvd_idxBelow hR hc (a := .nil) ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩

/-- Below `coreBound`, every `(n + 1)`-fork satisfies `φ(n + 1, 0) ≤ idxBelow c`. -/
theorem fork_le_idxBelow (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hc : c < coreBound) (hf : ForkPos rows n c b) : veblen ((n : Ord) + 1) 0 ≤ idxBelow c :=
  veblen_le_idxBelow hR hc (a := .nil) ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩

/-- Every `P₃`-configuration `c <₂ b <₁ d` satisfies `φ(ω, 0) ∣ c`. -/
theorem p3_dvd_source (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 ∣ c := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  exact veblen_omega_dvd_source hR (a := .nil)
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩

/-- Every `P₃`-configuration `c <₂ b <₁ d` satisfies `φ(ω, 0) ≤ c`. -/
theorem p3_le_source (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 ≤ c := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  exact veblen_omega_le_source hR (a := .nil)
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩

/-- Below `coreBound`, every `P₃`-configuration `c <₂ b <₁ d` satisfies `φ(ω, 0) ∣ idxBelow c`. -/
theorem p3_dvd_idxBelow (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound) (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 ∣ idxBelow c := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  exact veblen_omega_dvd_idxBelow hR hc (a := .nil)
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩

/-- Below `coreBound`, every `P₃`-configuration `c <₂ b <₁ d` satisfies `φ(ω, 0) ≤ idxBelow c`. -/
theorem p3_le_idxBelow (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound) (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 ≤ idxBelow c := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  exact veblen_omega_le_idxBelow hR hc (a := .nil)
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩

/-- `V(P₃)` as a canonical value in `canonicalRange 2`. -/
noncomputable def p3Canon : canonicalRange 2 :=
  ⟨p3Value, p3Code, p3Code_pattern, rfl⟩

/-- **`φ(ω, 0) < V(P₃)` unconditionally.** -/
theorem veblen_omega_zero_lt_p3Value : veblen ω 0 < p3Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := p3Value_attained hR
  exact ((p3_le_source hR
    (hf.1 (by decide : (0 : Fin 3) < 1))
    (hf.1 (by decide : (1 : Fin 3) < 2))
    hf.2.1 hf.2.2).trans_lt
    (hf.1 (by decide : (0 : Fin 3) < 2))).trans_eq htop

/-- **`φ(ω, 0) ≤ ι(V(P₃))` unconditionally.** -/
theorem veblen_omega_zero_le_valueIndex_p3 : veblen ω 0 ≤ valueIndex p3Canon := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := p3Value_attained hR
  have hp3_lt : p3Value < coreBound := canonical_lt_coreBound p3Canon
  have hf0_lt_p3 : f 0 < p3Value := (hf.1 (by decide : (0 : Fin 3) < 2)).trans_eq htop
  have hf0_lt : f 0 < coreBound := hf0_lt_p3.trans hp3_lt
  calc veblen ω 0 ≤ idxBelow (f 0) :=
        p3_le_idxBelow hR hf0_lt
          (hf.1 (by decide : (0 : Fin 3) < 1))
          (hf.1 (by decide : (1 : Fin 3) < 2))
          hf.2.1 hf.2.2
    _ ≤ idxBelow p3Canon.1 := idxBelow_mono hf0_lt_p3.le
    _ = valueIndex p3Canon := idxBelow_canonical p3Canon

/-- **`φ(ω, 0) < canonicalAnswer 2` unconditionally.** -/
theorem veblen_omega_zero_lt_canonicalAnswer : veblen ω 0 < canonicalAnswer 2 :=
  veblen_omega_zero_le_valueIndex_p3.trans_lt (valueIndex_lt_answer p3Canon)

/-- **`φ(ω, 0) < unmarkedOrderType` unconditionally.** -/
theorem veblen_omega_zero_lt_unmarkedOrderType :
    veblen ω 0 < RnUnmarkedCore313.unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact veblen_omega_zero_lt_canonicalAnswer

theorem veblen_omega_zero_lt_dlimValue : veblen ω 0 < dlimValue := by
  have hR := RnWilken313.presents_rows
  rw [← p3Value_eq_dlimValue hR]
  exact veblen_omega_zero_lt_p3Value

#print axioms dom
#print axioms rank
#print axioms rank_idx
#print axioms veblen_dvd_source
#print axioms veblen_le_source
#print axioms veblen_dvd_idxBelow
#print axioms veblen_le_idxBelow
#print axioms veblen_omega_dvd_source
#print axioms veblen_omega_le_source
#print axioms veblen_omega_dvd_idxBelow
#print axioms veblen_omega_le_idxBelow
#print axioms fork_dvd_source
#print axioms fork_le_idxBelow
#print axioms exists_forkPos_below
#print axioms p3_dvd_source
#print axioms p3_le_idxBelow
#print axioms veblen_omega_zero_lt_p3Value
#print axioms veblen_omega_zero_le_valueIndex_p3
#print axioms veblen_omega_zero_lt_canonicalAnswer
#print axioms veblen_omega_zero_lt_unmarkedOrderType
#print axioms veblen_omega_zero_lt_dlimValue

end LogicUnity.CrossRepo.RnVeblenOmega
