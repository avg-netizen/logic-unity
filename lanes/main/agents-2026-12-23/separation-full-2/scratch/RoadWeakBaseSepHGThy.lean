import RoadWeakBaseSepHDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCond
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen

/-!
# WEAK BASE: ACA₀ with induction for all formulas and transfinite induction along the system M

* `lm s t`: "s and t are in the system M and s is before t", from the formula `Gts.SepH.lam` of `RoadWeakBaseSepHDrv`. `tiF φ`: ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x). A number x that is not in M has no y before it, so for such x the premise contains φ(x).
* **`TMo`**: `SOx` and the closure of `tiF φ` for every formula φ, set variables and quantifiers over sets included. `tmo_nat`: true on ℕ.
* **`tmo_mo`**: `TMo` derives `moSent`, that no sequence in M descends: take "x is no value of f" for φ. So also `foSent` and `swSent` (`tmo_fo`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepHG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gts.SepH (lam sat_lam ar_lam Lam)
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx sox_nat)
open LogicUnity.CrossRepo.WeakBase.Uni (Df DfF)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
/-- s is before t. -/
def lm {n k : ℕ} (s t : Tm n) : Fml Tm n k := lam.sub (cns s (cns t nil)) nil
theorem sat_lm (𝔐 : Model.{0}) [RCA0 𝔐] {n k : ℕ} (s t : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (lm s t : Fml Tm n k) v V ↔ Lam (s.val v) (t.val v) :=
  ((sat_sub _ _ _ _ _).trans (iff_of_eq (congrArg₂ (Sat lam) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) (funext fun i => i.elim0)))).trans (sat_lam 𝔐 (cns (s.val v) (cns (t.val v) nil)) nil)
theorem ar_lm {n k : ℕ} (s t : Tm n) : Ar (lm s t : Fml Tm n k) = true := (ar_sub _ _ _).trans ar_lam
/-- φ(y) below ∀x∀y. -/
def wk1 {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm (m+2) k := φ.sub (cns (.var 0) fun i => .var i.succ.succ) id
theorem sat_wk1 {𝔐 : Model.{0}} {m k : ℕ} (φ : Fml Tm (m+1) k) (x y : 𝔐.N) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (wk1 φ) (cns y (cns x p)) V ↔ Sat φ (cns y p) V := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
/-- ∀x(∀y(y before x → φ(y)) → φ(x)). -/
def prog {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm m k := .all (.all (lm (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ)
/-- **Transfinite induction for φ along the system M**, before the closure. -/
def tiF {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm m k := prog φ ⟹ .all φ
theorem sat_tiF (𝔐 : Model.{0}) [RCA0 𝔐] {m k : ℕ} (φ : Fml Tm (m+1) k) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (tiF φ) p V ↔
    ((∀ x, (∀ y, Lam y x → Sat φ (cns y p) V) → Sat φ (cns x p) V) → ∀ x, Sat φ (cns x p) V) := by
  simp only [tiF, prog, sat_imp, sat_all, sat_lm, sat_wk1]; rfl
/-- **`SOx` with transfinite induction along the system M**, for every formula. -/
def TMo : Set Sentence := SOx ∪ {χ | ∃ m k, ∃ φ : Fml Tm (m+1) k, χ = (tiF φ).cl}
theorem sox_tmo : SOx ⊆ TMo := Set.subset_union_left
/-- **The axioms are true on ℕ.** -/
theorem tmo_nat : Mod standard TMo := by
  rintro χ (h | ⟨m, k, φ, rfl⟩)
  · exact sox_nat χ h
  · refine (sat_cl _).mpr fun V p => (sat_tiF standard φ p _).mpr fun h x => ?_
    by_contra c
    have step (z : ℕ) (hz : ¬ Sat (𝔐 := standard) φ (cns z p) V) : ∃ y : ℕ, Lam (𝔐 := standard) y z ∧ ¬ Sat (𝔐 := standard) φ (cns y p) V := by
      by_contra q; push Not at q; exact hz (h z q)
    choose! g hg using step
    let f : ℕ → ℕ := fun n => g^[n] x
    have bad (n : ℕ) : ¬ Sat (𝔐 := standard) φ (cns (f n) p) V := by
      induction n with
      | zero => exact c
      | succ n ih => simp only [f, Function.iterate_succ_apply']; exact (hg _ ih).2
    have low (n : ℕ) : Lam (𝔐 := standard) (f (n+1)) (f n) := by
      have := (hg _ (bad n)).1; simp only [f, Function.iterate_succ_apply'] at this ⊢; exact this
    let F : Set standard.N := {z | ∃ n : ℕ, z = pair (𝔐 := standard) n (f n)}
    have hF : IsFun (𝔐 := standard) F := ⟨Set.mem_univ _, fun n => ⟨f n, n, rfl⟩, by
      rintro n y z ⟨a, e⟩ ⟨b, e'⟩
      obtain ⟨rfl, rfl⟩ := pair_inj e
      obtain ⟨rfl, rfl⟩ := pair_inj e'
      rfl⟩
    have v (n : ℕ) : hF.val n = f n := hF.val_eq.mpr ⟨n, rfl⟩
    exact (Uni.tru_moSent standard).mp Uni.moSent_nat ⟨F, hF, fun n => by rw [v]; exact (low n).2.1, fun n => (congrArg₂ (cE (𝔐 := standard)) (v (Nat.succ n)) (v n)).trans (low n).2.2⟩

/-- `TMo` derives what RCA₀ derives. -/
theorem of_rca {φ : Sentence} (h : Prv RCA φ) : Prv TMo φ := Unprov.Prv.mono (fun _ h => .inl (.inl (.inl h))) h
/-- Modus ponens in `TMo`, with an implication that RCA₀ derives. -/
theorem tmo_mp {φ ψ : Sentence} (i : Prv RCA (φ ⟹ ψ)) (p : Prv TMo φ) : Prv TMo ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((of_rca i).sound 𝔐 M) (p.sound 𝔐 M)

/-- "x is no value of the function f", as a formula. -/
def dNo : Df (n := 1) (k := 1) fun 𝔐 _ v V => ¬ ∃ n, pair n (v 0) ∈ (V 0).1 :=
  .not (.ex (R := fun 𝔐 _ v n V => pair n (v 0) ∈ (V 0).1) (.mem (.pair (.var 0) (.var 1)) 0))
/-- **`TMo` derives that no sequence in M descends.** -/
theorem tmo_mo : Prv TMo Uni.moSent := prv_iff.{0}.mpr fun 𝔐 M => by
  have : RCA0 𝔐 := rca_iff.mp fun χ h => M χ (.inl (.inl (.inl h)))
  refine (Uni.tru_moSent 𝔐).mpr fun ⟨F, f, c, d⟩ => ?_
  have t := (sat_tiF 𝔐 dNo.φ nil (cns ⟨F, f.mem⟩ nil)).mp ((sat_cl _).mp (M _ (.inr ⟨0, 1, dNo.φ, rfl⟩)) (cns ⟨F, f.mem⟩ nil) nil)
  have e (x : 𝔐.N) : Sat dNo.φ (cns x nil) (cns ⟨F, f.mem⟩ nil) ↔ ¬ ∃ n, pair n x ∈ F := dNo.sat 𝔐 _ _
  simp only [e] at t
  refine t (fun x h => ?_) (f.val 0) ⟨0, f.pair_val 0⟩
  rintro ⟨n, m⟩
  have m := f.val_eq.mpr m
  exact h (f.val (n+1)) ⟨c _, m ▸ c n, m ▸ d n⟩ ⟨n+1, f.pair_val _⟩
/-- From an equivalence that RCA₀ derives. -/
theorem prv_l {α β : Sentence} (i : Prv RCA (α ⟺ β)) : Prv RCA (α ⟹ β) ∧ Prv RCA (β ⟹ α) := let ⟨Γ, m, d⟩ := i; ⟨⟨Γ, m, d.andL⟩, ⟨Γ, m, d.andR⟩⟩
/-- The same for Kruskal's theorem for the terms over c, g, h, f, without and with exchange in h. -/
theorem tmo_fo : Prv TMo Uni.foSent ∧ Prv TMo Uni.swSent := ⟨tmo_mp (prv_l Uni.fo_mo_iff_prv).2 tmo_mo, tmo_mp (prv_l Uni.sw_mo_iff_prv).2 tmo_mo⟩
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepHG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_fo
