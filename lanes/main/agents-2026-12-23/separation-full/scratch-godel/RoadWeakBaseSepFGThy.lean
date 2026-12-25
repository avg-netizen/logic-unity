import RoadWeakBaseSepFDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCond
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc
import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff

/-!
# WEAK BASE: ACA₀ with induction for all formulas and transfinite induction along the canonical codes

* `lm s t`: "s and t are canonical codes and s is before t", from the formula `Gts.SepF.lam` of `RoadWeakBaseSepFDrv`. `tiF φ`: ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x). A number x that is no code has no y before it, so for such x the premise contains φ(x).
* **`TCo`**: `SOx` and the closure of `tiF φ` for every formula φ, set variables and quantifiers over sets included. `tco_nat`: true on ℕ.
* **`tco_nd`**: `TCo` derives `ndSent`, that no sequence of canonical codes descends: take "x is no value of f" for φ. So also `gfSent` and `codSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepFG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gts.SepF (lam sat_lam ar_lam Lam)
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
/-- **Transfinite induction for φ along the canonical codes**, before the closure. -/
def tiF {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm m k := prog φ ⟹ .all φ
theorem sat_tiF (𝔐 : Model.{0}) [RCA0 𝔐] {m k : ℕ} (φ : Fml Tm (m+1) k) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (tiF φ) p V ↔
    ((∀ x, (∀ y, Lam y x → Sat φ (cns y p) V) → Sat φ (cns x p) V) → ∀ x, Sat φ (cns x p) V) := by
  simp only [tiF, prog, sat_imp, sat_all, sat_lm, sat_wk1]; rfl
/-- **`SOx` with transfinite induction along the canonical codes**, for every formula. -/
def TCo : Set Sentence := SOx ∪ {χ | ∃ m k, ∃ φ : Fml Tm (m+1) k, χ = (tiF φ).cl}
theorem sox_tco : SOx ⊆ TCo := Set.subset_union_left
/-- **The axioms are true on ℕ.** -/
theorem tco_nat : Mod standard TCo := by
  rintro χ (h | ⟨m, k, φ, rfl⟩)
  · exact sox_nat χ h
  · refine (sat_cl _).mpr fun V p => (sat_tiF standard φ p _).mpr fun h x => ?_
    by_contra c
    have nd : NoDescent {U : standard.N | Cod U} (relSet fun U V : standard.N => cLt U V) := by
      have := (Uni.tru_ndSent _).mp Uni.lsrcSent_nat.2
      unfold NoDescent; simpa only [less_cod, Set.mem_setOf_eq] using this
    have w : WO {U : standard.N | Cod U} (relSet fun U V : standard.N => cLt U V) := { cod_lin with nd := nd }
    have k0 : Cod (𝔐 := standard) x := by
      by_contra q
      exact c (h x fun y l => absurd l.2.1 q)
    obtain ⟨z, ⟨a, b⟩, d⟩ := w.min (S := fun z => Cod z ∧ ¬ Sat (𝔐 := standard) φ (cns z p) V) (Sig0.mem (X := {z | Cod z ∧ ¬ Sat (𝔐 := standard) φ (cns z p) V}) (Set.mem_univ _) (.var 0)) (fun _ h => h.1) ⟨k0, c⟩
    refine b (h z fun y l => ?_)
    by_contra g
    exact d y ⟨l.1, g⟩ (less_cod.mpr l.2.2)

/-- `TCo` derives what RCA₀ derives. -/
theorem of_rca {φ : Sentence} (h : Prv RCA φ) : Prv TCo φ := Unprov.Prv.mono (fun _ h => .inl (.inl (.inl h))) h
/-- Modus ponens in `TCo`, with an implication that RCA₀ derives. -/
theorem tco_mp {φ ψ : Sentence} (i : Prv RCA (φ ⟹ ψ)) (p : Prv TCo φ) : Prv TCo ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((of_rca i).sound 𝔐 M) (p.sound 𝔐 M)

/-- "x is no value of the function f", as a formula. -/
def dNo : Df (n := 1) (k := 1) fun 𝔐 _ v V => ¬ ∃ n, pair n (v 0) ∈ (V 0).1 :=
  .not (.ex (R := fun 𝔐 _ v n V => pair n (v 0) ∈ (V 0).1) (.mem (.pair (.var 0) (.var 1)) 0))
/-- **`TCo` derives that no sequence of canonical codes descends.** -/
theorem tco_nd : Prv TCo Uni.ndSent := prv_iff.{0}.mpr fun 𝔐 M => by
  have : RCA0 𝔐 := rca_iff.mp fun χ h => M χ (.inl (.inl (.inl h)))
  refine (Uni.tru_ndSent 𝔐).mpr fun ⟨F, f, c, d⟩ => ?_
  have t := (sat_tiF 𝔐 dNo.φ nil (cns ⟨F, f.mem⟩ nil)).mp ((sat_cl _).mp (M _ (.inr ⟨0, 1, dNo.φ, rfl⟩)) (cns ⟨F, f.mem⟩ nil) nil)
  have e (x : 𝔐.N) : Sat dNo.φ (cns x nil) (cns ⟨F, f.mem⟩ nil) ↔ ¬ ∃ n, pair n x ∈ F := dNo.sat 𝔐 _ _
  simp only [e] at t
  refine t (fun x h => ?_) (f.val 0) ⟨0, f.pair_val 0⟩
  rintro ⟨n, m⟩
  have m := f.val_eq.mpr m
  exact h (f.val (n+1)) ⟨c _, m ▸ c n, m ▸ d n⟩ ⟨n+1, f.pair_val _⟩
/-- The same for Kruskal's theorem for the terms over c, g, f, and for "the canonical codes are a well-order". -/
theorem tco_gf : Prv TCo Uni.gfSent ∧ Prv TCo Uni.codSent := by
  have g : Prv TCo Uni.gfSent := tco_mp Uni.nd_gf_prv tco_nd
  exact ⟨g, tco_mp Uni.gf_cod_prv g⟩
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepFG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.tco_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.tco_gf
