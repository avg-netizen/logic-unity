import LogicUnity.CrossRepo.RoadWeakBaseExactMain
import LogicUnity.CrossRepo.RoadWeakBaseSoundSen

/-!
# WEAK BASE, the exact strength, part 4: the system S with "the codes below c are a well-order" for each code c, and the sentence

* **`TP x`**: x is derivable from S and the formulas `Nd c` at the numerals of canonical codes c: there is a derivation of S whose end sequent has only x and negations of such formulas. **`tp_ext`**: `TP` has the properties `Ext1`.
* `pcG`: the code of a formula with set variables, as a function of the codes for its variables, in the class `PfF`. `tpSg θ`: "∃x θ(x, numeral of y) is derivable from S and the `Nd c`", in the form ∃x θ', θ' bounded.
* **`RfT θ`**: the sentence ∀y ("∃x θ(x, numeral of y) is derivable from S and the `Nd c`" ⟹ ∃x θ(x, y)), for θ bounded. `tru_RfT`: what it says in every model of RCA₀.
* **`rft_fnd_prv`**, **`rft_ftm_prv`**: RCA₀ derives `RfT θ ⟹ fndSent` and `RfT θ ⟹ ftmSent` for one bounded θ, that of `dkSg`. `rft_fnd_pa`: the same derivation in Peano arithmetic, since no set variable occurs.

S has induction for all formulas. Not claimed: the converse; one sentence for all θ together.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Gts.Unp RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (Fnd fndSent tru_fndSent ar_fnd ftm_of_fnd ftm_fnd_iff_prv)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.Gtz (Or' Mem mem_lt L Ar)
open LogicUnity.CrossRepo.WeakBase.Unprov (nm cd_nm dnm cT bnd PAx cons_rca ar_and)
open LogicUnity.CrossRepo.WeakBase.Gts.Pit (sDer sfnee sfng)
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (hL hnd)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The system -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- The negations of the formulas "no sequence of codes below c descends". -/
def Nds (𝔐 : Model.{0}) [RCA0 𝔐] : Set 𝔐.N := {X | ∃ c, Cod c ∧ X = Gts.ng (at1 ndF c)}
/-- **x is derivable from S and the formulas `Nd c`, c a canonical code.** -/
def TP (x : 𝔐.N) : Prop := Dv (insert x (Nds 𝔐))
theorem tp_ext : Ext1 (TP (𝔐 := 𝔐)) where
  s A h := h.mono (by rintro X rfl; exact .inl rfl)
  mp A B a b h k := by
    refine Dv.cut (C := A) (h := k.mono ?_) (Dv.impE h a b) a
    rintro X (e | m); exacts [.inl e, .inr (.inr m)]
  nd c h := Dv.idn (fm_at1 ndF c) (.inl rfl) (.inr ⟨c, h, rfl⟩)
end

noncomputable section

/-! ### The codes as functions of the model -/

/-- A number given by the variables, in all models. -/
abbrev Vf (n k : ℕ) := ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N
section
variable {n k : ℕ}
def pcT {m : ℕ} (e : Fin m → Vf n k) (h : ∀ i, PfF (e i)) : (t : Syn.Tm m) → PfF fun 𝔐 _ v V => cT (fun i => e i 𝔐 v V) t
  | .var i => h i
  | .zero => hnd 0 .zero .zero
  | .one => hnd 3 (hnd 0 .zero .zero) .zero
  | .add s t => hnd 4 (pcT e h s) (pcT e h t)
  | .mul s t => hnd 5 (pcT e h s) (pcT e h t)
/-- **The code of φ**, from the codes for its variables. -/
def pcG : {m l : ℕ} → (φ : Fml Syn.Tm m l) → (e : Fin m → ℕ → Vf n k) → (E : Fin l → ℕ → Vf n k) → (d D : ℕ) → (∀ i j, PfF (e i j)) → (∀ i j, PfF (E i j)) →
    PfF fun 𝔐 _ v V => cG (fun i j => e i j 𝔐 v V) (fun i j => E i j 𝔐 v V) d D φ
  | _, _, .eq s t, e, E, d, D, h, H => hnd 6 (pcT (fun i => e i d) (fun i => h i d) s) (pcT (fun i => e i d) (fun i => h i d) t)
  | _, _, .lt s t, e, E, d, D, h, H => hnd 11 (hnd 6 (hnd 4 (pcT (fun i => e i (d+1)) (fun i => h i (d+1)) s) (hnd 3 (hnd 2 (hL 0) .zero) .zero)) (pcT (fun i => e i (d+1)) (fun i => h i (d+1)) t)) .zero
  | _, _, .mem t X, e, E, d, D, h, H => hnd 15 (pcT (fun i => e i d) (fun i => h i d) t) (H X D)
  | _, _, .not φ, e, E, d, D, h, H => sfng (pcG φ e E d D h H)
  | _, _, .and φ ψ, e, E, d, D, h, H => hnd 8 (pcG φ e E d D h H) (pcG ψ e E d D h H)
  | _, _, .all φ, e, E, d, D, h, H => (hnd 10 (pcG φ (Fin.cons (fun j 𝔐 _ _ _ => bnd d j) e) E (d+1) D (fun i j => Fin.cases (hnd 2 (hL (j - d - 1)) .zero) (fun i => h i j) i) H) .zero).cast fun 𝔐 _ v V => by
      rw [cG]; congr 2; funext i j; exact Fin.cases rfl (fun _ => rfl) i
  | _, _, .allS φ, e, E, d, D, h, H => (hnd 17 (pcG φ e (Fin.cons (fun j 𝔐 _ _ _ => bnX D j) E) d (D+1) h fun i j => Fin.cases (hnd 14 (hL (j - D - 1)) .zero) (fun i => H i j) i) .zero).cast fun 𝔐 _ v V => by
      rw [cG]; congr 2; funext i j; exact Fin.cases rfl (fun _ => rfl) i
def pat1 (φ : Fml Tm 1 0) {F : Vf n k} (h : PfF F) : PfF fun 𝔐 _ v V => at1 φ (F 𝔐 v V) :=
  (pcG φ (fun _ _ 𝔐 _ v V => nm (F 𝔐 v V)) (fun i => i.elim0) 0 0 (fun _ _ => .app1 (F := fun _ _ x => nm x) dnm h) fun i => i.elim0).cast fun 𝔐 _ v V => by
    rw [at1, gC]; congr 1; funext i; exact i.elim0
end

/-! ### The sentence -/

/-- "x is derivable from S and the `Nd c`." -/
def tpS : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => TP (v 0) :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => ∃ b, (Der d ∧ b = nee d) ∧ ∀ X, X < b → (¬ Mem X b ∨ (X = v 0 ∨ ∃ c, Cod c ∧ X = Gts.ng (at1 ndF c))))
    (Sg.ex (n := 2) (k := 0) (R := fun 𝔐 _ v b _ => (Der (v 0) ∧ b = nee (v 0)) ∧ ∀ X, X < b → (¬ Mem X b ∨ (X = v 1 ∨ ∃ c, Cod c ∧ X = Gts.ng (at1 ndF c))))
      (.and (Pf.and (.ap1 (P := fun _ _ x => Der x) sDer (.var 1)) (.eqF (.var 0) (sfnee (.var 1)))).pos
        (Sg.ball (n := 3) (k := 0) (R := fun 𝔐 _ v X _ => ¬ Mem X (v 0) ∨ (X = v 2 ∨ ∃ c, Cod c ∧ X = Gts.ng (at1 ndF c)))
          (.or (Pf.not (Fnf.Pit.afMem (.var 0) (.var 1))).pos (.or (Pf.eqF (.var 0) (.var 3)).pos
            (Sg.ex (n := 4) (k := 0) (R := fun 𝔐 _ v c _ => Cod c ∧ v 0 = Gts.ng (at1 ndF c)) (Pf.and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 0)) (.eqF (.var 1) (sfng (pat1 ndF (.var 0))))).pos))) 0)))).cast fun 𝔐 _ v _ => by
    refine exists_congr fun d => ?_
    constructor
    · rintro ⟨b, ⟨hd, rfl⟩, h⟩
      exact ⟨hd, fun X m => by rw [der_nee hd] at m; exact (h X (mem_lt m)).resolve_left fun q => q m⟩
    · rintro ⟨hd, h⟩
      refine ⟨_, ⟨hd, rfl⟩, fun X _ => or_iff_not_imp_left.mpr fun q => h X ?_⟩
      rw [der_nee hd]; exact not_not.mp q
/-- The same for ∃x θ(x, numeral of y), y the number variable 0. -/
def tpSg (θ : Fml Tm 2 0) : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => TP (at1 θ.ex (v 0)) :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v x _ => x = at1 θ.ex (v 0) ∧ TP x) ((Pf.eqF (.var 0) (pat1 θ.ex (.var 1))).pos.and (tpS.ren (fun _ => 0) id))).cast fun _ _ _ _ => exists_eq_left
/-- **∀y ("∃x θ(x, numeral of y) is derivable from S and the `Nd c`" ⟹ ∃x θ(x, y)).** -/
def RfT (θ : Fml Tm 2 0) : Sentence := ((tpSg θ).θ.ex ⟹ θ.ex).all
/-- **What it says in a model of RCA₀.** -/
theorem tru_RfT (𝔐 : Model.{0}) [RCA0 𝔐] (θ : Fml Tm 2 0) : Syn.Tru 𝔐 (RfT θ) ↔ ∀ y : 𝔐.N, TP (at1 θ.ex y) → Sat θ.ex (fun _ => y) nil := by
  refine sat_all.trans (forall_congr' fun y => sat_imp.trans ?_)
  have e : (cns y nil : Fin 1 → 𝔐.N) = fun _ => y := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  rw [e]
  exact imp_congr (sat_ex.trans ((tpSg θ).sat 𝔐 (fun _ => y) nil).symm) Iff.rfl
theorem ar_RfT {θ : Fml Tm 2 0} (b : Bdd θ) : Ar (RfT θ) = true := ar_and.mpr ⟨show Ar (tpSg θ).θ = true from Fnf.Pit.ar_bdd (tpSg θ).b rfl, show Ar θ = true from Fnf.Pit.ar_bdd b rfl⟩

/-- The bounded formula of the finite statement. -/
def dkT : Fml Tm 2 0 := dkSg.θ
theorem dkT_bdd : Bdd dkT := dkSg.b
/-- **RCA₀ derives the finite statement from the truth of the derivable instances of one formula ∃x θ.** -/
theorem rft_fnd_prv : Prv RCA (RfT dkT ⟹ fndSent) := Fnf.Pit.prv_impl fun 𝔐 _ h =>
  (tru_fndSent 𝔐).mpr (fnd_of_ext tp_ext fun k p => by rw [dkF_eq] at p ⊢; exact (tru_RfT 𝔐 dkT).mp h k p)
/-- **The finite form of the tree theorem for terms**, from the same. -/
theorem rft_ftm_prv : Prv RCA (RfT dkT ⟹ ftmSent) := Fnf.Pit.prv_impl fun 𝔐 M h =>
  (sat_iff.mp (ftm_fnd_iff_prv.sound 𝔐 (rca_iff.mpr M))).mpr (sat_imp.mp (rft_fnd_prv.sound 𝔐 (rca_iff.mpr M)) h)
/-- **The derivation in Peano arithmetic.** -/
theorem rft_fnd_pa : Prv PAx (RfT dkT ⟹ fndSent) := cons_rca rft_fnd_prv (ar_and.mpr ⟨ar_RfT dkT_bdd, ar_fnd⟩)
end
end LogicUnity.CrossRepo.WeakBase.Exact
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rft_ftm_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rft_fnd_pa
