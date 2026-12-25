import RoadWeakBaseSepMDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons
import LogicUnity.CrossRepo.RoadWeakBaseCovOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseClrAny

/-!
# Over the system M in place of the canonical codes. WEAK BASE, the separation: Peano arithmetic with transfinite induction along N₀, and what ACA₀ with "N₀ is a well-order" derives about numbers

Made from `RoadWeakBaseSepGThy` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portg.py); N, N₀ stand here for N(M), N₀(M).

* `lm s t`: "s is before t in N₀", from the formula `MSep.lam` of `RoadWeakBaseSepDrv`. `tiF φ`: ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x). A number x outside N₀ has no y before it, so for such x the premise contains φ(x).
* **`TLx`**: `PAx` and the closure of `tiF φ` for each formula φ without set variables. `tlx_nat`: its axioms are true on ℕ; `ar_tlx`: they have no set variables.
* `exm_wo`: over a model of `TLx` the sets given by formulas without set variables form a model of ACA₀ in which N₀ is a well-order.
* **`cons_tl`**: so what ACA₀ with `mnzerWOSent` derives and has no set variable, is derivable from `TLx`.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.MSep (lam sat_lam ar_lam Lam)
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub)
open LogicUnity.CrossRepo.WeakBase.NxE.Cvo (N0)
open LogicUnity.CrossRepo.WeakBase.Clr (wo_of_min)
open LogicUnity.CrossRepo.WeakBase.Unprov (PAx ar_pax ar_and ar_clN exm exm_rca exm_aca exm_sca Num tru_wth sat_wth pax_nat)

set_option autoImplicit false

noncomputable section
/-- s is before t in N₀. -/
def lm {n k : ℕ} (s t : Tm n) : Fml Tm n k := lam.sub (cns s (cns t nil)) nil
theorem sat_lmF {𝔐 : Model.{0}} {n k : ℕ} (s t : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (lm s t : Fml Tm n k) v V ↔ Sat lam (cns (s.val v) (cns (t.val v) nil)) (nil : Fin 0 → 𝔐.sets) := by
  refine (sat_sub _ _ _ _ _).trans (iff_of_eq (congrArg₂ (Sat lam) (funext fun i => ?_) (funext fun i => i.elim0)))
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
theorem sat_lm (𝔐 : Model.{0}) [RCA0 𝔐] {n k : ℕ} (s t : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (lm s t : Fml Tm n k) v V ↔ Lam (s.val v) (t.val v) :=
  (sat_lmF s t v V).trans (sat_lam 𝔐 _ _)
theorem ar_lm {n k : ℕ} (s t : Tm n) : Ar (lm s t : Fml Tm n k) = true := (ar_sub _ _ _).trans ar_lam
/-- φ(y) below ∀x∀y. -/
def wk1 {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm (m+2) k := φ.sub (cns (.var 0) fun i => .var i.succ.succ) id
theorem sat_wk1 {𝔐 : Model.{0}} {m k : ℕ} (φ : Fml Tm (m+1) k) (x y : 𝔐.N) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (wk1 φ) (cns y (cns x p)) V ↔ Sat φ (cns y p) V := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
/-- ∀x(∀y(y before x → φ(y)) → φ(x)). -/
def prog {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm m k := .all (.all (lm (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ)
/-- **Transfinite induction for φ along N₀**, before the closure. -/
def tiF {m k : ℕ} (φ : Fml Tm (m+1) k) : Fml Tm m k := prog φ ⟹ .all φ
theorem sat_tiF {𝔐 : Model.{0}} {m k : ℕ} (φ : Fml Tm (m+1) k) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Sat (tiF φ) p V ↔
    ((∀ x, (∀ y, Sat lam (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets) → Sat φ (cns y p) V) → Sat φ (cns x p) V) → ∀ x, Sat φ (cns x p) V) := by
  simp only [tiF, prog, sat_imp, sat_all, sat_lmF, sat_wk1]; rfl
/-- **`PAx` with transfinite induction along N₀**, for every formula without set variables. -/
def TLx : Set Sentence := PAx ∪ {χ | ∃ m, ∃ φ : Fml Tm (m+1) 0, Ar φ = true ∧ χ = (tiF φ).clN}
theorem pax_tlx : PAx ⊆ TLx := Set.subset_union_left
theorem ar_tiF {m k : ℕ} {φ : Fml Tm (m+1) k} (h : Ar φ = true) : Ar (tiF φ) = true := by
  have a : Ar (wk1 φ) = true := (ar_sub _ _ _).trans h
  simp only [tiF, prog, Fml.imp, Ar, ar_lm, a, h, Bool.and_self]
theorem ar_tlx : ∀ χ ∈ TLx, Ar χ = true := by
  rintro χ (h | ⟨m, φ, h, rfl⟩)
  exacts [ar_pax χ h, (ar_clN _).trans (ar_tiF h)]
/-- **The axioms are true on ℕ.** -/
theorem tlx_nat : Mod standard TLx := by
  rintro χ (h | ⟨m, φ, -, rfl⟩)
  · exact pax_nat χ h
  · refine (sat_clN _).mpr fun p => (sat_tiF φ p _).mpr fun h x => ?_
    by_contra c
    have w := (Uni.tru_mnzerWOSent standard).mp Uni.mnextSent_nat.2.2.2
    have k0 : N0 (𝔐 := standard) x := by
      by_contra k
      exact c (h x fun y l => absurd ((sat_lam standard _ _).mp l).2.1 k)
    obtain ⟨z, ⟨a, b⟩, d⟩ := w.min (S := fun z => N0 z ∧ ¬ Sat (𝔐 := standard) φ (cns z p) nil) (Sig0.mem (X := {z | N0 z ∧ ¬ Sat (𝔐 := standard) φ (cns z p) nil}) (Set.mem_univ _) (.var 0)) (fun _ h => h.1) ⟨k0, c⟩
    refine b (h z fun y l => ?_)
    have l := (sat_lam standard _ _).mp l
    by_contra g
    exact d y ⟨l.1, g⟩ (NxE.Cvo.less_nLt.mpr l.2.2)

section
variable {𝔐 : Model.{0}}
/-- **In a model of `TLx` transfinite induction holds for the relations given by formulas without set variables.** -/
theorem num_ti (M : Mod 𝔐 TLx) {P : 𝔐.N → Prop} (h : Num 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (s : ∀ x, (∀ y, Sat lam (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets) → P y) → P x) (x : 𝔐.N) : P x := by
  obtain ⟨m, φ, a, σ, e⟩ := h.fml
  let ρ : Fin m → Tm (m + 1) := fun i => Sum.elim (fun _ => v0) (fun _ => .var i.succ) (σ i)
  let p : Fin m → 𝔐.N := fun i => Sum.elim (fun _ => 0) id (σ i)
  have q (x : 𝔐.N) : P x ↔ Sat (φ.sub ρ id) (cns x p) nil := by
    refine (e fun _ => x).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)
    congr 1; funext i
    simp only [ρ, val]
    rcases q : σ i with j | c
    · rfl
    · simp [Tm.val, p, q]
  obtain rfl : P = fun x => Sat (φ.sub ρ id) (cns x p) nil := funext fun x => propext (q x)
  exact (sat_tiF _ p _).mp ((sat_clN _).mp (M _ (.inr ⟨m, _, (ar_sub _ _ _).trans a, rfl⟩)) p) s x
/-- **Over a model of `TLx` stands a model of ACA₀ in which N₀ is a well-order.** -/
theorem exm_wo (M : Mod 𝔐 TLx) : Mod (exm 𝔐) (ACA ∪ {Uni.mnzerWOSent}) := by
  have M' : Mod 𝔐 PAx := fun φ h => M φ (pax_tlx h)
  haveI := exm_rca M'
  rintro χ (h | rfl)
  · exact exm_aca M' χ h
  refine (Uni.tru_mnzerWOSent (exm 𝔐)).mpr (wo_of_min NxE.Cvo.n0_lin fun S hS ⟨a, ha⟩ sub => ?_)
  by_contra c
  push Not at c
  refine num_ti M (P := fun x => x ∉ S) (Num.not hS) (fun x h hx => ?_) a ha
  obtain ⟨y, hy, l⟩ := c x hx
  refine h y ?_ hy
  exact (sat_wth (𝔐 := 𝔐) lam ar_lam _ nil nil).mp ((sat_lam (exm 𝔐) (cns y (cns x nil)) nil).mpr ⟨sub _ hy, sub _ hx, NxE.Cvo.less_nLt.mp l⟩)
end
/-- **What ACA₀ with "N₀ is a well-order" derives and has no set variable, is derivable from `TLx`.** -/
theorem cons_tl {φ : Sentence} (h : Prv (ACA ∪ {Uni.mnzerWOSent}) φ) (a : Ar φ = true) : Prv TLx φ := prv_iff.{0}.mpr fun _ M => (tru_wth a).mp (h.sound _ (exm_wo M))
end
end LogicUnity.CrossRepo.WeakBase.MSepG
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.cons_tl
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.tlx_nat
