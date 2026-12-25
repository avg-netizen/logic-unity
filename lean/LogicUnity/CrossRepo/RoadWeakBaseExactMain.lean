import LogicUnity.CrossRepo.RoadWeakBaseExactTree
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain

/-!
# WEAK BASE, the exact strength, part 3: the finite statement follows from the truth of derivable ∃-sentences

* `psiS`: the sentence ∀k ∀c (`Ub k c` ⟹ `Nd c` ⟹ ∃n `Dk k n`). **`psi_prv`**: ACA₀ derives it. So S derives it on codes, in every model of RCA₀, and also at the numerals of any k and c (`psi_at`).
* **`Ext1 P`**: P holds of the codes that S derives, is closed under modus ponens, and holds of "no sequence of codes below c descends" at the numeral of each canonical code c of the model.
* **`dk_of_ext`**: then P holds of ∃n `Dk k n` at the numeral of each k. **`fnd_of_ext`**: if moreover each instance of this one formula ∃x θ for which P holds is true, then the finite statement `Fnd` holds in the model.
Every model of RCA₀, nonstandard numbers k, c included.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Gts.Unp RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (Fnd fndSent tru_fndSent)
open LogicUnity.CrossRepo.WeakBase.Gtz (Or')
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd)
open LogicUnity.CrossRepo.WeakBase.Unprov (nm cd_nm gc cd_cons gen sig_comp SOx cT)

set_option autoImplicit false
set_option linter.unusedVariables false

theorem Ub.cod {𝔐 : Model.{0}} [RCA0 𝔐] {k c : 𝔐.N} (h : Ub k c) : Cod c := h.1
attribute [local irreducible] Dk Ub Nd

noncomputable section

/-! ### The sentence, in ACA₀ -/

/-- `Nd c`, c the number variable 0. -/
def ndF : Fml Tm 1 0 := dNdc.φ
/-- ∃n `Dk k n`, k the number variable 0. -/
def dkF : Fml Tm 1 0 := dkSg.θ.ex
/-- `Ub k c`: c is the number variable 0, k number 1. -/
def ubF : Fml Tm 2 0 := pUb.pos.θ.ex
def psi : Fml Tm 2 0 := ubF ⟹ (ndF.sub (fun _ => .var 0) id ⟹ dkF.sub (fun _ => .var 1) id)
def psiS : Sentence := psi.all.all

theorem sat_ndF (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 1 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat ndF v V ↔ Nd (v 0) := dNdc.sat 𝔐 v V
theorem sat_dkF (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 1 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat dkF v V ↔ ∃ n, Dk (v 0) n := sat_ex.trans (dkSg.sat 𝔐 v V).symm
theorem sat_ubF (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat ubF v V ↔ Ub (v 1) (v 0) := sat_ex.trans (pUb.pos.sat 𝔐 v V).symm

theorem dkF_eq : dkF = dkSg.θ.ex := rfl
theorem ubF_eq : ubF = pUb.pos.θ.ex := rfl
theorem ar_ubF : Gtz.Ar ubF = true := show Gtz.Ar pUb.pos.θ = true from Fnf.Pit.ar_bdd pUb.pos.b rfl
attribute [irreducible] ndF dkF ubF

/-- **ACA₀ derives: if no code with at most k rows is above c, and no sequence of codes below c descends, then the finite descents from k have bounded length.** -/
theorem psi_prv : Prv ACA psiS := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  refine sat_all.mpr fun k => sat_all.mpr fun c => ?_
  refine sat_imp.mpr fun h => sat_imp.mpr fun w => ?_
  rw [sat_sub] at w ⊢
  have h : Ub k c := (sat_ubF 𝔐 _ _).mp h
  have w : Nd c := (sat_ndF 𝔐 _ _).mp w
  obtain ⟨n, d⟩ := tree A h w
  exact (sat_dkF 𝔐 _ _).mpr ⟨n, d⟩

/-! ### On codes -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k c : 𝔐.N}

/-- The code of a formula with one number variable, at the numeral of x. -/
def at1 (φ : Fml Tm 1 0) (x : 𝔐.N) : 𝔐.N := gC (nil : Fin 0 → 𝔐.N) (fun _ => nm x) φ
theorem cdx0 : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
theorem cd1 (x : 𝔐.N) : ∀ i : Fin 1, Cd ((fun _ => nm x : Fin 1 → 𝔐.N) i) := fun _ => cd_nm x
theorem fm_at1 (φ : Fml Tm 1 0) (x : 𝔐.N) : Gts.Fm 0 0 (at1 φ x) := fm_gC (cd1 x) cdx0 φ
/-- The numerals of c and k. -/
def nms (k c : 𝔐.N) : Fin 2 → 𝔐.N := fun i => nm ((cns c (cns k nil) : Fin 2 → 𝔐.N) i)
theorem cd2 (k c : 𝔐.N) : ∀ i, Cd (nms k c i) := fun _ => cd_nm _

/-- **S derives the statement at the numerals of k and c.** -/
theorem psi_at (k c : 𝔐.N) : Dv {gC (nil : Fin 0 → 𝔐.N) (nms k c) psi} := by
  have a : Dv {(sC psiS : 𝔐.N)} := dv_of_prv (Unprov.Prv.mono (fun _ h => .inl h) psi_prv)
  have e0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have b := Dv.inst (Γ := ∅) e0 cdx0 psi.all (cd_nm k) (a.mono (by rintro X rfl; exact .inl rfl))
  have d := Dv.inst (Γ := ∅) (cd_cons e0 (cd_nm k)) cdx0 psi (cd_nm c) b
  have e : (Fin.cons (nm c) (Fin.cons (nm k) nil) : Fin 2 → 𝔐.N) = nms k c := by
    funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
  rw [e] at d
  exact d.mono (by rintro X (rfl | h); exacts [rfl, h.elim])
/-- **S derives `Ub k c` where it is true.** -/
theorem ub_at (h : Ub k c) : Dv {gC (nil : Fin 0 → 𝔐.N) (nms k c) ubF} := by
  have a := (sat_ubF 𝔐 (cns c (cns k nil)) nil).mpr h
  rw [gC_ar (cd2 k c) ubF ar_ubF]
  rw [ubF_eq] at a ⊢
  exact dv_emb (sig_comp gen pUb.pos.b (cns c (cns k nil)) a)

/-- **P extends S**: it holds of what S derives, is closed under modus ponens, and holds of "no sequence of codes below c descends" for each canonical code c. -/
structure Ext1 (P : 𝔐.N → Prop) : Prop where
  s : ∀ A, Dv {A} → P A
  mp : ∀ A B, Gts.Fm 0 0 A → Gts.Fm 0 0 B → P (Or' (Gts.ng A) B) → P A → P B
  nd : ∀ c, Cod c → P (at1 ndF c)

/-- **P holds of ∃n `Dk k n`, for each k.** -/
theorem dk_of_ext {P : 𝔐.N → Prop} (E : Ext1 P) (k : 𝔐.N) : P (at1 dkF k) := by
  obtain ⟨c, h⟩ := ub_ex k
  have a := E.s _ (psi_at k c)
  have f := fun φ => fm_gC (cd2 k c) cdx0 φ
  rw [psi, gC_imp] at a
  have b := E.mp _ _ (f _) (f _) a (E.s _ (ub_at h))
  rw [gC_imp, gC_sub, gC_sub] at b
  exact E.mp _ _ (fm_at1 ndF c) (fm_at1 dkF k) b (E.nd c h.cod)
/-- **The finite statement**, if the instances of ∃n `Dk k n` for which P holds are true. -/
theorem fnd_of_ext {P : 𝔐.N → Prop} (E : Ext1 P) (t : ∀ k, P (at1 dkF k) → Sat dkF (fun _ => k) nil) : Fnd 𝔐 :=
  fnd_iff.mpr fun k => by
    have a := (sat_dkF 𝔐 (fun _ => k) nil).mp (t k (dk_of_ext E k))
    exact a
/-- The same with all formulas ∃x θ, θ bounded with one parameter. -/
theorem fnd_of_one {P : 𝔐.N → Prop} (E : Ext1 P) (t : ∀ θ : Fml Tm 2 0, Bdd θ → ∀ y, P (at1 θ.ex y) → Sat θ.ex (fun _ => y) nil) : Syn.Tru 𝔐 fndSent :=
  (tru_fndSent 𝔐).mpr (fnd_of_ext E fun k => by rw [dkF_eq]; exact t _ dkSg.b k)
end
end
end LogicUnity.CrossRepo.WeakBase.Exact
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.fnd_of_one
