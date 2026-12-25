import LogicUnity.CrossRepo.RoadWeakBaseGtzAri
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc
import LogicUnity.CrossRepo.RoadWeakBaseForParse

/-!
# WEAK BASE: one formula without a set variable for all models of RCA₀

`Af P`, `AfF F`, `AfO F`: as `Df`, `DfF`, `DfO` of `RoadWeakBaseLinDfn` (a formula that says P, or gives the graph of F, in every model of RCA₀), together with the proof that the formula has no set variable (`Ar` of `RoadWeakBaseGtzAri`). The rules have the same names and the same form as there, and so have the tactics `aff`, `afr`; so a definition is carried over by a change of names.

* **`AfF.rec1`**: a function given by its clause F x = T F x, where T uses F only at arguments y with μ(y) < μ(x) and y < B(x). The formula says: there is a number s that codes a finite table with an entry at x such that, for each entry z of s and each table s' that extends s, s(z) = T s' z. B is not in the formula; that some function B of the model exists is enough.
* `AfF.rec2`, `AfF.rec3`, `AfF.recp`, `AfF.recq`: more arguments, with bounds for each of them. `Af.rec2`: relations.

Not claimed: a bound on the number of quantifiers of these formulas.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub)

set_option autoImplicit false
set_option linter.unusedVariables false

theorem ar_gr {k : ℕ} : ∀ {m : ℕ} (t : XTm m) {n : ℕ} (ρ : Fin m → Tm n) (y : Tm n), Ar (gr (k := k) t ρ y) = true
  | _, .var i, _, ρ, y => by simp [gr, Ar]
  | _, .zero, _, ρ, y => by simp [gr, Ar]
  | _, .one, _, ρ, y => by simp [gr, Ar]
  | _, .add s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
  | _, .mul s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
  | _, .fst s, _, ρ, y => by simp [gr, Ar, Fml.ex, Fml.or, ar_gr s]
  | _, .snd s, _, ρ, y => by simp [gr, Ar, Fml.ex, Fml.or, ar_gr s]
  | _, .rem s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
/-- The translation into the pure language brings in no set variable. -/
theorem ar_tr : ∀ {n k : ℕ} (φ : Fml XTm n k), Ar (tr φ) = Ar φ
  | _, _, .eq s t => by simp [tr, Ar, Fml.ex, ar_gr]
  | _, _, .lt s t => by simp [tr, Ar, Fml.ex, ar_gr]
  | _, _, .mem t X => by simp [tr, Ar, Fml.ex]
  | _, _, .not φ => ar_tr φ
  | _, _, .and φ ψ => congrArg₂ _ (ar_tr φ) (ar_tr ψ)
  | _, _, .all φ => ar_tr φ
  | _, _, .allS φ => rfl

noncomputable section

/-- **One formula without a set variable for P in all models of RCA₀.** -/
structure Af {n k : ℕ} (P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop) where
  φ : Fml Tm n k
  sat : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), Sat φ v V ↔ P 𝔐 v V
  ar : Ar φ = true
/-- **One formula for the graph of F in all models of RCA₀.** The value is the variable number 0. -/
structure AfF {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N) where
  d : Af (n := n+1) (k := k) fun 𝔐 _ w V => w 0 = F 𝔐 (fun i => w i.succ) V
/-- The same for functions with the values <, ≡, >. -/
structure AfO {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering) where
  d : ∀ r, Af (n := n) (k := k) fun 𝔐 _ v V => F 𝔐 v V = r
section
variable {n k m l : ℕ}

namespace Af
variable {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop}
/-- The formula in the class `Df`. -/
def df (h : Af P) : Uni.Df P := ⟨h.φ, h.sat⟩
theorem ar2 {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by rw [h, k]; rfl
/-- The same formula for an equivalent relation. -/
def cast (h : Af P) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : Af Q := ⟨h.φ, fun 𝔐 _ v V => (h.sat 𝔐 v V).trans (e 𝔐 v V), h.ar⟩
/-- A formula of the readable layer. -/
def ofX (φ : Fml XTm n k) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Sat φ v V ↔ P 𝔐 v V) (a : Ar φ = true := by rfl) : Af P := ⟨tr φ, fun 𝔐 _ v V => (sat_tr φ v V).trans (e 𝔐 v V), (ar_tr φ).trans a⟩
def not (h : Af P) : Af fun 𝔐 _ v V => ¬ P 𝔐 v V := ⟨∼h.φ, h.df.not.sat, h.ar⟩
def and (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ∧ Q 𝔐 v V := ⟨h.φ ⋏ k.φ, (h.df.and k.df).sat, ar2 h.ar k.ar⟩
def or (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ∨ Q 𝔐 v V := ⟨h.φ ⋎ k.φ, (h.df.or k.df).sat, ar2 h.ar k.ar⟩
def imp (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V → Q 𝔐 v V := ⟨h.φ ⟹ k.φ, (h.df.imp k.df).sat, ar2 h.ar k.ar⟩
def iff (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ↔ Q 𝔐 v V := ⟨h.φ ⟺ k.φ, (h.df.iff k.df).sat, ar2 (ar2 h.ar k.ar) (ar2 k.ar h.ar)⟩
def tru : Af (n := n) (k := k) fun _ _ _ _ => True := .ofX (0 ≐ 0) fun _ _ _ _ => iff_of_true rfl trivial
section
variable {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (h : Af (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V)
include h
def all : Af fun 𝔐 _ v V => ∀ x, R 𝔐 v x V := ⟨h.φ.all, (Uni.Df.all h.df).sat, h.ar⟩
def ex : Af fun 𝔐 _ v V => ∃ x, R 𝔐 v x V := ⟨h.φ.ex, (Uni.Df.ex h.df).sat, h.ar⟩
end
/-- Other variables. -/
def ren (h : Af P) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : Af (n := m) (k := l) fun 𝔐 _ v V => P 𝔐 (fun i => v (σ i)) fun i => V (τ i) :=
  ⟨h.φ.sub (fun i => .var (σ i)) τ, (h.df.ren σ τ).sat, (ar_sub _ _ _).trans h.ar⟩
end Af

namespace AfF
variable {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def cast (h : AfF F) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, F 𝔐 v V = G 𝔐 v V) : AfF G := ⟨h.d.cast fun 𝔐 _ w V => by rw [e]⟩
/-- Room for a new variable number 0. -/
def up (h : AfF F) : AfF (n := n+1) (k := k) fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ) V := ⟨h.d.ren (m := n+2) (Fin.cons 0 fun i => i.succ.succ) id⟩
/-- A value of a function in place of a variable: "there is a y that is the value, and …". -/
def elim (h : AfF F) {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (r : Af (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) :
    Af fun 𝔐 _ v V => R 𝔐 v (F 𝔐 v V) V :=
  (Af.ex (R := fun 𝔐 _ v y V => y = F 𝔐 v V ∧ R 𝔐 v y V) (h.d.and r)).cast fun 𝔐 _ v V => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩
def var (i : Fin n) : AfF (k := k) fun _ _ v _ => v i := ⟨.ofX (XTm.var 0 ≐ XTm.var i.succ) fun _ _ _ _ => Iff.rfl⟩
def zero : AfF (n := n) (k := k) fun _ _ _ _ => 0 := ⟨.ofX (XTm.var 0 ≐ 0) fun _ _ _ _ => Iff.rfl⟩
def one : AfF (n := n) (k := k) fun _ _ _ _ => 1 := ⟨.ofX (XTm.var 0 ≐ 1) fun _ _ _ _ => Iff.rfl⟩
end AfF

/-! ### One function in another -/

section
variable {a b c d e f g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Af.ap1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (h : Af (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (ha : AfF a) : Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ _ x _ => P 𝔐 x) (h.ren (m := n+1) (l := k) ![0] Fin.elim0)
def Af.ap2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (h : Af (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1)) (ha : AfF a) (hb : AfF b) : Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ v x V => P 𝔐 x (b 𝔐 v V)) (hb.up.elim (R := fun 𝔐 _ w y _ => P 𝔐 (w 0) y) (h.ren (m := n+2) (l := k) ![1, 0] Fin.elim0))
def Af.ap3 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Af (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2)) (ha : AfF a) (hb : AfF b) (hc : AfF c) :
    Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x )
    (h.ren (m := n+3) (l := k) ![2, 1, 0] Fin.elim0)))
def Af.ap4 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Af (n := 4) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) :
    Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x )
    (h.ren (m := n+4) (l := k) ![3, 2, 1, 0] Fin.elim0))))
def Af.ap5 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Af (n := 5) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) (he : AfF e) :
    Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+5) (l := k) ![4, 3, 2, 1, 0] Fin.elim0)))))
def Af.ap6 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Af (n := 6) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) (he : AfF e) (hf : AfF f) :
    Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+6) (l := k) ![5, 4, 3, 2, 1, 0] Fin.elim0))))))
def Af.ap7 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Af (n := 7) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) (he : AfF e) (hf : AfF f) (hg : AfF g) :
    Af fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) (g 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V) (g 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V) (g 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x (g 𝔐 (fun j => w j.succ.succ.succ.succ.succ) V))
    (hg.up.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 5) (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+7) (l := k) ![6, 5, 4, 3, 2, 1, 0] Fin.elim0)))))))

def AfF.app1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (h : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0)) (ha : AfF a) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) :=
  ⟨Af.ap2 (P := fun 𝔐 _ y x0 => y = F 𝔐 x0) h.d (.var 0) ha.up⟩
def AfF.app2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (h : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1)) (ha : AfF a) (hb : AfF b) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ⟨Af.ap3 (P := fun 𝔐 _ y x0 x1 => y = F 𝔐 x0 x1) h.d (.var 0) ha.up hb.up⟩
def AfF.app3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2)) (ha : AfF a) (hb : AfF b) (hc : AfF c) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ⟨Af.ap4 (P := fun 𝔐 _ y x0 x1 x2 => y = F 𝔐 x0 x1 x2) h.d (.var 0) ha.up hb.up hc.up⟩
def AfF.app4 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ⟨Af.ap5 (P := fun 𝔐 _ y x0 x1 x2 x3 => y = F 𝔐 x0 x1 x2 x3) h.d (.var 0) ha.up hb.up hc.up hd.up⟩
def AfF.app5 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : AfF (n := 5) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) (he : AfF e) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ⟨Af.ap6 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 => y = F 𝔐 x0 x1 x2 x3 x4) h.d (.var 0) ha.up hb.up hc.up hd.up he.up⟩
def AfF.app6 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : AfF (n := 6) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : AfF a) (hb : AfF b) (hc : AfF c) (hd : AfF d) (he : AfF e) (hf : AfF f) :
    AfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ⟨Af.ap7 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 x5 => y = F 𝔐 x0 x1 x2 x3 x4 x5) h.d (.var 0) ha.up hb.up hc.up hd.up he.up hf.up⟩
end
end

/-! ### Terms, cases -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
namespace AfF
/-- A term of the readable layer. -/
def ofT (t : XTm n) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v (V : Fin k → 𝔐.sets), ev t v = F 𝔐 v V) : AfF F :=
  ⟨.ofX (XTm.var 0 ≐ Syn.up t) fun 𝔐 _ w V => by rw [← e, ← Fin.cons_self_tail w]; exact iff_of_eq (congrArg _ (Syn.ev_up t _))⟩
def add (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => F 𝔐 v V + G 𝔐 v V := .app2 (F := fun _ _ x y => x + y) (.ofT (.var 0 + .var 1) fun _ _ _ _ => rfl) h l
def mul (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => F 𝔐 v V * G 𝔐 v V := .app2 (F := fun _ _ x y => x * y) (.ofT (.var 0 * .var 1) fun _ _ _ _ => rfl) h l
def pair (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => RCA0.pair (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ x y => RCA0.pair x y) (.ofT (xpair (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def ent (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => WeakBase.ent (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ x y => WeakBase.ent x y) (.ofT (xent (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def fst (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.fst (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.fst x) (.ofT (.fst (.var 0)) fun _ _ _ _ => rfl) h
def snd (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.snd (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.snd x) (.ofT (.snd (.var 0)) fun _ _ _ _ => rfl) h
def len (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.len (F 𝔐 v V) := h.fst
/-- Definition by cases. -/
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Af P) (h : AfF F) (l : AfF G) :
    AfF fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨(((p.ren (m := n+1) (l := k) Fin.succ id).and h.d).or ((p.ren (m := n+1) (l := k) Fin.succ id).not.and l.d)).cast fun 𝔐 _ w V => by
    by_cases c : P 𝔐 (fun i => w i.succ) V
    · rw [if_pos c]; exact ⟨fun h => h.elim And.right fun h => absurd c h.1, fun h => .inl ⟨c, h⟩⟩
    · rw [if_neg c]; exact ⟨fun h => h.elim (fun h => absurd h.1 c) And.right, fun h => .inr ⟨c, h⟩⟩⟩
end AfF
namespace Af
def eqF (h : AfF F) (l : AfF G) : Af fun 𝔐 _ v V => F 𝔐 v V = G 𝔐 v V := .ap2 (P := fun _ _ x y => x = y) (.ofX (XTm.var 0 ≐ XTm.var 1) fun _ _ _ _ => Iff.rfl) h l
def ltF (h : AfF F) (l : AfF G) : Af fun 𝔐 _ v V => F 𝔐 v V < G 𝔐 v V := .ap2 (P := fun _ _ x y => x < y) (.ofX (XTm.var 0 ≺ XTm.var 1) fun _ _ _ _ => Iff.rfl) h l
def leF (h : AfF F) (l : AfF G) : Af fun 𝔐 _ v V => F 𝔐 v V ≤ G 𝔐 v V := (ltF l h).not.cast fun _ _ _ _ => not_lt
end Af

/-- **The only y with the property R**, 0 if there is none. -/
def AfF.the {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (u : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V y z, R 𝔐 v y V → R 𝔐 v z V → y = z)
    (h : Af (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) : AfF fun 𝔐 _ v V => theOne fun y => R 𝔐 v y V :=
  ⟨(h.or ((Af.ex (n := n+1) (R := fun 𝔐 _ w z V => R 𝔐 (fun i => w i.succ) z V) (h.ren (m := n+2) (l := k) (Fin.cons 0 fun i => i.succ.succ) id)).not.and (.eqF (.var 0) .zero))).cast fun 𝔐 _ w V => by
    by_cases c : ∃ z, R 𝔐 (fun i => w i.succ) z V
    · have s : R 𝔐 (fun i => w i.succ) (theOne fun y => R 𝔐 (fun i => w i.succ) y V) V := by rw [theOne, dif_pos c]; exact c.choose_spec
      exact ⟨fun h => h.elim (fun h => u _ _ _ _ _ h s) fun h => absurd c h.1, fun e => .inl (e ▸ s)⟩
    · rw [theOne, dif_neg c]
      exact ⟨fun h => h.elim (fun h => absurd ⟨_, h⟩ c) And.right, fun e => .inr ⟨c, e⟩⟩⟩
end

/-! ### Sequences of values -/

section
variable {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Af.isSeq (h : AfF F) : Af fun 𝔐 _ v V => IsSeq (F 𝔐 v V) :=
  .ap1 (P := fun _ _ s => IsSeq s) (.all (R := fun 𝔐 _ v t _ => t < v 0 → ¬ (len t = len (v 0) ∧ ∀ i, i < len (v 0) → ent t i = ent (v 0) i)) (.imp (.ltF (.var 0) (.var 1)) (.not (.and (.eqF (.len (.var 0)) (.len (.var 1)))
    (.all (R := fun 𝔐 _ v i _ => i < len (v 1) → ent (v 0) i = ent (v 1) i) (.imp (.ltF (.var 0) (.len (.var 2))) (.eqF (.ent (.var 1) (.var 0)) (.ent (.var 2) (.var 0))))))))) h
/-- **The sequence g 0, …, g (B-1).** -/
def AfF.mkS (h : AfF F) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N} (hg : AfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) :
    AfF fun 𝔐 _ v V => WeakBase.mkS (F 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v s V => IsSeq s ∧ WeakBase.len s = F 𝔐 v V ∧ ∀ i, i < F 𝔐 v V → WeakBase.ent s i = g 𝔐 v V i)
    (fun _ _ _ _ _ _ h k => seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (k.2.2 i (h.2.1 ▸ hi)).symm)
    (.and (.isSeq (.var 0)) (.and (.eqF (.len (.var 0)) h.up) (.all (R := fun 𝔐 _ w i V => i < F 𝔐 (fun j => w j.succ) V → WeakBase.ent (w 0) i = g 𝔐 (fun j => w j.succ) V i)
      (.imp (.ltF (.var 0) h.up.up) (.eqF (.ent (.var 1) (.var 0)) ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩)))))
end

/-! ### More functions -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Af.neF (h : AfF F) (l : AfF G) : Af fun 𝔐 _ v V => F 𝔐 v V ≠ G 𝔐 v V := (Af.eqF h l).not
namespace AfF
def pd (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.pd (F 𝔐 v V) :=
  .app1 (F := fun _ _ x => WeakBase.pd x) ⟨(Af.or (.eqF (.var 1) (.add (.var 0) .one)) (.and (.eqF (.var 1) .zero) (.eqF (.var 0) .zero))).cast fun 𝔐 _ w _ => by
    change _ ↔ w 0 = WeakBase.pd (w 1)
    rcases RCA0.zero_or_succ (w 1) with e | ⟨y, e⟩
    · rw [e, pd_zero]; exact ⟨fun h => h.elim (fun h => absurd h.symm (RCA0.succ_ne_zero _)) And.right, fun h => .inr ⟨rfl, h⟩⟩
    · rw [e, pd_succ]; exact ⟨fun h => h.elim (fun h => (RCA0.succ_inj _ _ h).symm) fun h => absurd h.1 (RCA0.succ_ne_zero _), fun h => .inl (by rw [h])⟩⟩ h
def cons (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => WeakBase.cons (F 𝔐 v V) (G 𝔐 v V) := (h.pair l).add .one
def hd (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.hd (F 𝔐 v V) := h.pd.fst
def tl (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.tl (F 𝔐 v V) := h.pd.snd
def atom (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.atom (F 𝔐 v V) := .cons .zero h
def node (h : AfF F) (l : AfF G) (a : AfF H) (b : AfF K) : AfF fun 𝔐 _ v V => WeakBase.node (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons (h.add .one) (.cons l (.cons a b))
def lb (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.lb (F 𝔐 v V) := h.hd.pd
def t1 (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.t1 (F 𝔐 v V) := h.tl.hd
def t2 (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.t2 (F 𝔐 v V) := h.tl.tl.hd
def t3 (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.t3 (F 𝔐 v V) := h.tl.tl.tl
def op (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.op (F 𝔐 v V) := h.hd.hd
def xp (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.xp (F 𝔐 v V) := h.hd.tl
def ato (h : AfF F) : AfF fun 𝔐 _ v V => WeakBase.ato (F 𝔐 v V) := h.op.pd
def mv (h : AfF F) (l : AfF G) (a : AfF H) (b : AfF K) : AfF fun 𝔐 _ v V => WeakBase.mv (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons h (.cons l (.cons a b))
def tm (h : AfF F) (l : AfF G) (a : AfF H) : AfF fun 𝔐 _ v V => WeakBase.tm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons (.cons h l) a
end AfF
end

/-! ### Functions with the values <, ≡, > -/

section
variable {n k : ℕ} {A B C D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Af.prop (p : Prop) [Decidable p] : Af (n := n) (k := k) fun _ _ _ _ => p := if h : p then .cast .tru fun _ _ _ _ => iff_of_true trivial h else .cast (.not .tru) fun _ _ _ _ => iff_of_false (fun k => k trivial) h
namespace AfO
def const (r : Ordering) : AfO (n := n) (k := k) fun _ _ _ _ => r := ⟨fun s => .prop (r = s)⟩
def sel (h : AfO A) (a : AfO B) (b : AfO C) (c : AfO D) : AfO fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (B 𝔐 v V) (C 𝔐 v V) (D 𝔐 v V) :=
  ⟨fun r => (((h.d .lt).and (a.d r)).or (((h.d .eq).and (b.d r)).or ((h.d .gt).and (c.d r)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def swap (h : AfO A) : AfO fun 𝔐 _ v V => (A 𝔐 v V).swap := ⟨fun r => ((h.sel (.const .gt) (.const .eq) (.const .lt)).d r).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Af P) (h : AfO A) (l : AfO B) :
    AfO fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (A 𝔐 v V) (B 𝔐 v V) :=
  ⟨fun r => ((p.and (h.d r)).or (p.not.and (l.d r))).cast fun 𝔐 _ v V => by by_cases c : P 𝔐 v V <;> simp [c]⟩
def ofnum (h : AfF F) : AfO fun 𝔐 _ v V => WeakBase.ofnum (F 𝔐 v V) := .ite (.eqF h .zero) (.const _) (.ite (.eqF h .one) (.const _) (.const _))
/-- From the value as a number. -/
def ofF (h : AfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N)) : AfO A := ⟨fun r => ((ofnum h).d r).cast fun _ _ _ _ => by rw [ofnum_onum]⟩
def app2 {A : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Ordering} (h : AfO (n := 2) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0) (v 1)) (ha : AfF F) (hb : AfF G) : AfO fun 𝔐 _ v V => A 𝔐 (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨fun r => .ap2 (P := fun 𝔐 _ x y => A 𝔐 x y = r) (h.d r) ha hb⟩
end AfO
def Af.eqO (h : AfO A) (l : AfO B) : Af fun 𝔐 _ v V => A 𝔐 v V = B 𝔐 v V :=
  (((h.d .lt).and (l.d .lt)).or (((h.d .eq).and (l.d .eq)).or ((h.d .gt).and (l.d .gt)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> cases B 𝔐 v V <;> simp
/-- Cases on the value of a comparison, for numbers. -/
def AfF.sel (h : AfO A) (a : AfF F) (b : AfF G) (c : AfF H) : AfF fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (AfF.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .lt) (i := fun _ _ _ _ => inferInstance) (h.d .lt) a (.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .eq) (i := fun _ _ _ _ => inferInstance) (h.d .eq) b c)).cast
    fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp
def AfF.onum (h : AfO A) : AfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N) := .sel h .zero .one (.add .one .one)
end

/-! ### Tables -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- The value of the table s at z: an entry v + 1 says "the value is v", the entry 0 says "no value". -/
def tv (s z : 𝔐.N) : 𝔐.N := WeakBase.pd (WeakBase.ent s z)
def tv2 (s p x : 𝔐.N) : 𝔐.N := tv s (RCA0.pair p x)
def tv3 (s p q x : 𝔐.N) : 𝔐.N := tv s (RCA0.pair p (RCA0.pair q x))
end
section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def AfF.tv (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => Fnf.tv (F 𝔐 v V) (G 𝔐 v V) := (h.ent l).pd
def AfF.tv2 (h : AfF F) (l : AfF G) (m : AfF H) : AfF fun 𝔐 _ v V => Fnf.tv2 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := h.tv (l.pair m)
def AfF.tv3 (h : AfF F) (l : AfF G) (m : AfF H) (o : AfF K) : AfF fun 𝔐 _ v V => Fnf.tv3 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := h.tv (l.pair (m.pair o))
end

/-- **The formula for a relation or a function that is built from known ones.** The rules for new functions are given as arguments, as `[h.app2]` for `h : AfF fun 𝔐 _ v _ => F (v 0) (v 1)`. -/
syntax "aff" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| aff) => `(tactic| aff [])
  | `(tactic| aff [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| apply $t)
    `(tactic| repeat' first
      | assumption
      | exact AfF.var _
      | exact AfF.zero
      | exact AfF.one
      | exact AfO.const _
      $[| $alts:tactic]*
      | apply AfF.tv3
      | apply AfF.tv2
      | apply AfF.tv
      | apply AfF.node
      | apply AfF.atom
      | apply AfF.lb
      | apply AfF.t1
      | apply AfF.t2
      | apply AfF.t3
      | apply AfF.mv
      | apply AfF.tm
      | apply AfF.op
      | apply AfF.xp
      | apply AfF.ato
      | apply AfF.cons
      | apply AfF.hd
      | apply AfF.tl
      | apply AfF.pd
      | apply AfF.pair
      | apply AfF.add
      | apply AfF.mul
      | apply AfF.ite
      | apply AfF.sel
      | apply AfF.onum
      | apply AfO.ite
      | apply AfO.sel
      | apply AfO.swap
      | apply AfO.ofnum
      | apply Af.eqF
      | apply Af.neF
      | apply Af.ltF
      | apply Af.leF
      | apply Af.eqO
      | apply Af.and
      | apply Af.or
      | apply Af.iff
      | apply Af.not
      | apply Af.imp
      | apply Af.isSeq
      | apply AfF.ent
      | apply AfF.len
      | apply AfF.fst
      | apply AfF.snd
      | apply AfF.mkS
      | apply Af.all
      | apply Af.ex)
/-- `aff` with cheap unification: no definition is unfolded, so a rule that does not fit fails at once (except in the rules for cases, which come last, because of the decision procedures). The rules for named functions are given in the list. -/
syntax "afr" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| afr) => `(tactic| afr [])
  | `(tactic| afr [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact AfF.var _
      | with_reducible exact AfF.zero
      | with_reducible exact AfF.one
      | with_reducible exact AfO.const _
      $[| $alts:tactic]*
      | with_reducible apply AfF.tv3
      | with_reducible apply AfF.tv2
      | with_reducible apply AfF.tv
      | with_reducible apply AfF.node
      | with_reducible apply AfF.atom
      | with_reducible apply AfF.lb
      | with_reducible apply AfF.t1
      | with_reducible apply AfF.t2
      | with_reducible apply AfF.t3
      | with_reducible apply AfF.mv
      | with_reducible apply AfF.tm
      | with_reducible apply AfF.op
      | with_reducible apply AfF.xp
      | with_reducible apply AfF.ato
      | with_reducible apply AfF.cons
      | with_reducible apply AfF.hd
      | with_reducible apply AfF.tl
      | with_reducible apply AfF.pd
      | with_reducible apply AfF.pair
      | with_reducible apply AfF.add
      | with_reducible apply AfF.mul
      | with_reducible apply AfF.sel
      | with_reducible apply AfF.onum
      | with_reducible apply AfO.sel
      | with_reducible apply AfO.swap
      | with_reducible apply AfO.ofnum
      | with_reducible apply Af.eqF
      | with_reducible apply Af.neF
      | with_reducible apply Af.ltF
      | with_reducible apply Af.leF
      | with_reducible apply Af.eqO
      | with_reducible apply Af.and
      | with_reducible apply Af.or
      | with_reducible apply Af.iff
      | with_reducible apply Af.not
      | with_reducible apply Af.imp
      | with_reducible apply Af.isSeq
      | with_reducible apply AfF.ent
      | with_reducible apply AfF.len
      | with_reducible apply AfF.fst
      | with_reducible apply AfF.snd
      | with_reducible apply AfF.mkS
      | with_reducible apply Af.all
      | with_reducible apply Af.ex
      | apply AfF.ite
      | apply AfO.ite)
/-! ### Recursion -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- s' has the entries of s. -/
def Ext (s s' : 𝔐.N) : Prop := ∀ t, t < WeakBase.len s → WeakBase.ent s t ≠ 0 → WeakBase.ent s' t = WeakBase.ent s t
/-- Each entry of s satisfies the clause T, in each table that extends s. -/
def Goo (T : (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N) (s : 𝔐.N) : Prop := ∀ z, z < WeakBase.len s → WeakBase.ent s z ≠ 0 → ∀ s', Ext s s' → tv s z = T (tv s') z
/-- Iteration with growth: M 0 = x + 1, and B z ≤ M (j+1) for z < M j. -/
theorem grow_ex {B : 𝔐.N → 𝔐.N} (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0)) (x : 𝔐.N) :
    ∃ M : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => M (v 0)) ∧ M 0 = x + 1 ∧ (∀ j, M j ≤ M (j + 1)) ∧ ∀ j z, z < M j → B z ≤ M (j + 1) := by
  classical
  obtain ⟨G, hG, eG⟩ := rec_one (𝔐 := 𝔐) (H := fun b s => if b = 0 then 0 else WeakBase.ent s (WeakBase.pd b) + B (WeakBase.pd b)) (by rdd [hB.app1, fn_pd.app1])
  have G1 (b : 𝔐.N) : G (b + 1) = G b + B b := by
    obtain ⟨s, e, v⟩ := eG (b + 1)
    rw [e, if_neg (RCA0.succ_ne_zero _), pd_succ, v _ (lt_succ_self b)]
  have GB : ∀ b z, z < b → B z ≤ G b := by
    intro b
    refine RCA0.ind0 (P := fun b => ∀ z, z < b → B z ≤ G b) (fun z h => absurd h (RCA0.not_lt_zero z)) (fun b ih z h => ?_) b (by rdd [hB.app1, hG.app1])
    rw [G1]
    rcases ((lt_succ_le _ _).mp h).lt_or_eq with l | rfl
    · exact (ih z l).trans le_self_add
    · exact le_add_self
  obtain ⟨M, hM, eM⟩ := rec_one (𝔐 := 𝔐) (H := fun b s => if b = 0 then x + 1 else WeakBase.ent s (WeakBase.pd b) + G (WeakBase.ent s (WeakBase.pd b))) (by rdd [hG.app1, fn_pd.app1])
  have M1 (b : 𝔐.N) : M (b + 1) = M b + G (M b) := by
    obtain ⟨s, e, v⟩ := eM (b + 1)
    rw [e, if_neg (RCA0.succ_ne_zero _), pd_succ, v _ (lt_succ_self b)]
  refine ⟨M, hM, ?_, fun j => by rw [M1]; exact le_self_add, fun j z h => by rw [M1]; exact (GB _ _ h).trans le_add_self⟩
  obtain ⟨s, e, v⟩ := eM 0
  rw [e, if_pos rfl]
open Classical in
/-- **The values are given by finite tables.** -/
theorem tab_iff {T : (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N} {F μ B : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0))
    (cl : ∀ x, F x = T F x) (loc : ∀ G G' x, (∀ y, μ y < μ x → y < B x → G y = G' y) → T G x = T G' x) (x y : 𝔐.N) :
    (∃ s, Goo T s ∧ x < WeakBase.len s ∧ WeakBase.ent s x ≠ 0 ∧ y = tv s x) ↔ y = F x := by
  constructor
  · rintro ⟨s, g, l, e, rfl⟩
    have key : ∀ k z, μ z = k → z < WeakBase.len s → WeakBase.ent s z ≠ 0 → tv s z = F z := by
      refine strong2 (R := fun k z => μ z = k → z < WeakBase.len s → WeakBase.ent s z ≠ 0 → tv s z = F z) (by unfold tv; rdd [hμ.app1, hF.app1, fn_pd.app1]) ?_
      rintro k ih z rfl l e
      let t : 𝔐.N := WeakBase.mkS (WeakBase.len s + B z) fun t => if t < WeakBase.len s ∧ WeakBase.ent s t ≠ 0 then WeakBase.ent s t else F t + 1
      have ht (i : 𝔐.N) (h : i < WeakBase.len s + B z) : WeakBase.ent t i = if i < WeakBase.len s ∧ WeakBase.ent s i ≠ 0 then WeakBase.ent s i else F i + 1 :=
        (mkS_spec (g := fun t => if t < WeakBase.len s ∧ WeakBase.ent s t ≠ 0 then WeakBase.ent s t else F t + 1) (by rdd [hF.app1]) _).2.2 i h
      rw [g z l e t fun i h1 h2 => by rw [ht i (h1.trans_le le_self_add), if_pos ⟨h1, h2⟩], cl z]
      refine loc _ _ _ fun i h1 h2 => ?_
      have := ht i (h2.trans_le le_add_self)
      by_cases c : i < WeakBase.len s ∧ WeakBase.ent s i ≠ 0
      · rw [if_pos c] at this
        rw [← ih _ h1 i rfl c.1 c.2, tv, tv, this]
      · rw [if_neg c] at this
        rw [tv, this, pd_succ]
    exact key _ x rfl l e
  · rintro rfl
    obtain ⟨M, hM, M0, M1, M2⟩ := grow_ex hB x
    have mono : ∀ d j, M j ≤ M (j + d) := by
      intro d
      refine strong2 (R := fun d j => M j ≤ M (j + d)) (Fn.leF (hM.app1 (.var 1)) (hM.app1 (.add (.var 1) (.var 0)))) (fun d ih j => ?_) d
      rcases RCA0.zero_or_succ d with rfl | ⟨d, rfl⟩
      · rw [_root_.add_zero]
      · rw [← add_assoc]; exact (ih d (lt_succ_self d) j).trans (M1 _)
    let D (z : 𝔐.N) : Prop := ∃ j, j < μ x + 1 ∧ (μ z + j ≤ μ x ∧ z < M j)
    let g (z : 𝔐.N) : 𝔐.N := if D z then F z + 1 else 0
    have hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0) := .ite (Fn.exF (R := fun v j => μ (v 0) + j ≤ μ x ∧ v 0 < M j) (.const _) (by rdd [hμ.app1, hM.app1])) (by rdd [hF.app1]) (.const _)
    have sp := mkS_spec hg (M (μ x))
    have low {z : 𝔐.N} (h : D z) : z < M (μ x) := by
      obtain ⟨j, a, -, b⟩ := h
      obtain ⟨d, e⟩ := exists_add_of_le ((lt_succ_le _ _).mp a)
      rw [e]; exact b.trans_le (mono d j)
    have dx : D x := ⟨0, (lt_succ_le _ _).mpr _root_.zero_le, by rw [_root_.add_zero], by rw [M0]; exact lt_succ_self x⟩
    have vl {z : 𝔐.N} (h : D z) : WeakBase.ent (WeakBase.mkS (M (μ x)) g) z = F z + 1 := by rw [sp.2.2 _ (low h)]; exact if_pos h
    refine ⟨WeakBase.mkS (M (μ x)) g, fun z l e s' h => ?_, by rw [sp.2.1]; exact low dx, by rw [vl dx]; exact RCA0.succ_ne_zero _, by rw [tv, vl dx, pd_succ]⟩
    have dz : D z := by
      by_contra c
      rw [sp.2.1] at l
      exact e (by rw [sp.2.2 _ l]; exact if_neg c)
    rw [tv, vl dz, pd_succ, cl]
    refine loc _ _ _ fun i h1 h2 => ?_
    have di : D i := by
      obtain ⟨j, a, b, c⟩ := dz
      have q : μ i + (j + 1) ≤ μ x := by
        rw [add_comm j, ← add_assoc]; exact (add_le_add_left ((succ_le _ _).mpr h1) j).trans b
      exact ⟨j + 1, (lt_succ_le _ _).mpr (le_add_self.trans q), q, h2.trans_le (M2 _ _ c)⟩
    rw [tv, h i (by rw [sp.2.1]; exact low di) (by rw [vl di]; exact RCA0.succ_ne_zero _), vl di, pd_succ]
end

/-- **A function given by its clauses, without a set variable.** T uses the function only at arguments y with μ y < μ x and y < B x. -/
def AfF.rec1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N)
    (h : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv (v 1)) (v 0))
    (μ B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => μ 𝔐 (v 0)) (hB : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => B 𝔐 (v 0))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => F 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, F 𝔐 x = T 𝔐 (F 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' x, (∀ y, μ 𝔐 y < μ 𝔐 x → y < B 𝔐 x → G y = G' y) → T 𝔐 G x = T 𝔐 G' x) :
    AfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) :=
  ⟨(Af.ex (n := 2) (k := 0) (R := fun 𝔐 _ v s _ => (∀ z, z < WeakBase.len s → WeakBase.ent s z ≠ 0 → ∀ s', (∀ t, t < WeakBase.len s → WeakBase.ent s t ≠ 0 → WeakBase.ent s' t = WeakBase.ent s t) → Fnf.tv s z = T 𝔐 (Fnf.tv s') z) ∧
      v 1 < WeakBase.len s ∧ WeakBase.ent s (v 1) ≠ 0 ∧ v 0 = Fnf.tv s (v 1))
    (.and (.all (R := fun 𝔐 _ v z _ => z < WeakBase.len (v 0) → WeakBase.ent (v 0) z ≠ 0 → ∀ s', (∀ t, t < WeakBase.len (v 0) → WeakBase.ent (v 0) t ≠ 0 → WeakBase.ent s' t = WeakBase.ent (v 0) t) → Fnf.tv (v 0) z = T 𝔐 (Fnf.tv s') z)
        (.imp (.ltF (.var 0) (.len (.var 1))) (.imp (.neF (.ent (.var 1) (.var 0)) .zero)
          (.all (R := fun 𝔐 _ v s' _ => (∀ t, t < WeakBase.len (v 1) → WeakBase.ent (v 1) t ≠ 0 → WeakBase.ent s' t = WeakBase.ent (v 1) t) → Fnf.tv (v 1) (v 0) = T 𝔐 (Fnf.tv s') (v 0))
            (.imp (.all (R := fun 𝔐 _ v t _ => t < WeakBase.len (v 2) → WeakBase.ent (v 2) t ≠ 0 → WeakBase.ent (v 0) t = WeakBase.ent (v 2) t)
                (.imp (.ltF (.var 0) (.len (.var 3))) (.imp (.neF (.ent (.var 3) (.var 0)) .zero) (.eqF (.ent (.var 1) (.var 0)) (.ent (.var 3) (.var 0))))))
              (.eqF (.tv (.var 2) (.var 1)) ⟨h.d.ren (m := 6) (l := 0) ![0, 2, 1] id⟩))))))
      (.and (.ltF (.var 2) (.len (.var 0))) (.and (.neF (.ent (.var 0) (.var 2)) .zero) (.eqF (.var 1) (.tv (.var 0) (.var 2))))))).cast fun 𝔐 _ v _ =>
    tab_iff (fn 𝔐) (hμ 𝔐) (hB 𝔐) (cl 𝔐) (loc 𝔐) (v 1) (v 0)⟩

/-- **Two arguments.** T uses the function only at (q, y) with μ q y < μ p x and q, y ≤ b p x. -/
def AfF.rec2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1)) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => b 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → q ≤ b 𝔐 p x → y ≤ b 𝔐 p x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    AfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  (AfF.app1 (F := fun 𝔐 _ c => F 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (.rec1 (fun 𝔐 _ G c => T 𝔐 (fun x y => G (RCA0.pair x y)) (WeakBase.fst c) (WeakBase.snd c))
      ⟨(Af.ex (n := 3) (k := 0) (R := fun 𝔐 _ v x V => ∃ y, (x = WeakBase.fst (v 1) ∧ y = WeakBase.snd (v 1)) ∧ v 0 = T 𝔐 (Fnf.tv2 (v 2)) x y)
        (.ex (n := 4) (k := 0) (R := fun 𝔐 _ w y V => (w 0 = WeakBase.fst (w 2) ∧ y = WeakBase.snd (w 2)) ∧ w 1 = T 𝔐 (Fnf.tv2 (w 3)) (w 0) y)
          (.and (.and (.eqF (.var 1) (.fst (.var 3))) (.eqF (.var 0) (.snd (.var 3)))) (h.d.ren (m := 5) (l := 0) ![2, 1, 0, 4] id)))).cast fun _ _ _ _ => ⟨fun ⟨_, _, ⟨e, f⟩, t⟩ => by subst e f; exact t, fun t => ⟨_, _, ⟨rfl, rfl⟩, t⟩⟩⟩
      (fun 𝔐 _ c => μ 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ c => RCA0.pair (b 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (b 𝔐 (WeakBase.fst c) (WeakBase.snd c)) + 1)
      (fun 𝔐 _ => by have := hμ 𝔐; rdd [this.app2]) (fun 𝔐 _ => by have := hb 𝔐; rdd [this.app2]) (fun 𝔐 _ => by have := fn 𝔐; rdd [this.app2])
      (fun 𝔐 _ c => (cl 𝔐 _ _).trans (by simp only [fst_pair, snd_pair]))
      (fun 𝔐 _ G G' c l => loc 𝔐 _ _ _ _ fun x' y' k k1 k2 => l _ (by rwa [fst_pair, snd_pair]) ((lt_succ_le _ _).mpr (pair_mono k1 k2)))) (.pair (.var 0) (.var 1))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- **Three arguments.** -/
def AfF.rec3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv3 (v 3)) (v 0) (v 1) (v 2))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => μ 𝔐 (v 0) (v 1) (v 2)) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => b 𝔐 (v 0) (v 1) (v 2))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => F 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p q x, F 𝔐 p q x = T 𝔐 (F 𝔐) p q x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p q x, (∀ p' q' y, μ 𝔐 p' q' y < μ 𝔐 p q x → p' ≤ b 𝔐 p q x → q' ≤ b 𝔐 p q x → y ≤ b 𝔐 p q x → G p' q' y = G' p' q' y) → T 𝔐 G p q x = T 𝔐 G' p q x) :
    AfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) :=
  (AfF.app2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (.rec2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ G p c => T 𝔐 (fun p x y => G p (RCA0.pair x y)) p (WeakBase.fst c) (WeakBase.snd c))
      ⟨(Af.ex (n := 4) (k := 0) (R := fun 𝔐 _ v x V => ∃ y, (x = WeakBase.fst (v 2) ∧ y = WeakBase.snd (v 2)) ∧ v 0 = T 𝔐 (Fnf.tv3 (v 3)) (v 1) x y)
        (.ex (n := 5) (k := 0) (R := fun 𝔐 _ w y V => (w 0 = WeakBase.fst (w 3) ∧ y = WeakBase.snd (w 3)) ∧ w 1 = T 𝔐 (Fnf.tv3 (w 4)) (w 2) (w 0) y)
          (.and (.and (.eqF (.var 1) (.fst (.var 4))) (.eqF (.var 0) (.snd (.var 4)))) (h.d.ren (m := 6) (l := 0) ![2, 3, 1, 0, 5] id)))).cast fun _ _ _ _ => ⟨fun ⟨_, _, ⟨e, f⟩, t⟩ => by subst e f; exact t, fun t => ⟨_, _, ⟨rfl, rfl⟩, t⟩⟩⟩
      (fun 𝔐 _ p c => μ 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ p c => RCA0.pair (b 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (b 𝔐 p (WeakBase.fst c) (WeakBase.snd c)))
      (fun 𝔐 _ => Fn.app3 (F := μ 𝔐) (hμ 𝔐) (.var 0) (by rdd) (by rdd)) (fun 𝔐 _ => .pair (Fn.app3 (F := b 𝔐) (hb 𝔐) (.var 0) (by rdd) (by rdd)) (Fn.app3 (F := b 𝔐) (hb 𝔐) (.var 0) (by rdd) (by rdd))) (fun 𝔐 _ => Fn.app3 (F := F 𝔐) (fn 𝔐) (.var 0) (by rdd) (by rdd))
      (fun 𝔐 _ p c => by have e := cl 𝔐 p (WeakBase.fst c) (WeakBase.snd c); simpa only [fst_pair, snd_pair] using e)
      (fun 𝔐 _ G G' p c l => loc 𝔐 _ _ _ _ _ fun p' x' y' k k1 k2 k3 => l _ _ (by rwa [fst_pair, snd_pair]) (k1.trans (by unfold RCA0.pair; exact le_add_self)) (pair_mono k2 k3))) (.var 0) (.pair (.var 1) (.var 2))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- F p x is computed from values F q y with y < x and q ≤ b p x. -/
def AfF.recp {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => b 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, y < x → q ≤ b 𝔐 p x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    AfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .rec2 T h (fun _ _ _ x => x) (fun 𝔐 _ p x => b 𝔐 p x + x) (fun _ _ => .var 1) (fun 𝔐 _ => (hb 𝔐).add (.var 1)) fn cl fun 𝔐 _ G G' p x l => loc 𝔐 G G' p x fun q y a c => l q y a (c.trans le_self_add) (a.le.trans le_add_self)
/-- The same with the parameter fixed. -/
def AfF.recq {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ y, y < x → G p y = G' p y) → T 𝔐 G p x = T 𝔐 G' p x) :
    AfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .recp T h (fun _ _ p _ => p) (fun _ _ => .var 0) fn cl fun 𝔐 _ G G' p x l => loc 𝔐 G G' p x fun y a => l p y a le_rfl
/-- One argument, with calls at smaller arguments. -/
def AfF.reco {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N)
    (h : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv (v 1)) (v 0))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => F 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, F 𝔐 x = T 𝔐 (F 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' x, (∀ y, y < x → G y = G' y) → T 𝔐 G x = T 𝔐 G' x) :
    AfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) :=
  .rec1 T h (fun _ _ x => x) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => .var 0) fn cl fun 𝔐 _ G G' x l => loc 𝔐 G G' x fun y a => l y a a

open Classical in
/-- **A relation with two arguments given by its clauses.** -/
def Af.rec2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → Prop)
    (h : Af (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun p x => Fnf.tv2 (v 2) p x = 1) (v 0) (v 1))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1)) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => b 𝔐 (v 0) (v 1))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, P 𝔐 p x ↔ T 𝔐 (P 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → q ≤ b 𝔐 p x → y ≤ b 𝔐 p x → (R q y ↔ R' q y)) → (T 𝔐 R p x ↔ T 𝔐 R' p x)) :
    Af (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) :=
  (Af.eqF (AfF.rec2 (F := fun 𝔐 _ p x => if P 𝔐 p x then 1 else 0) (fun 𝔐 _ G p x => if T 𝔐 (fun q y => G q y = 1) p x then 1 else 0) (.ite h .one .zero) μ b hμ hb (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ p x => by
      have e (k x : 𝔐.N) : ((if P 𝔐 k x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 k x := by by_cases c : P 𝔐 k x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' p x l => by simp only [loc 𝔐 (fun k x => G k x = 1) (fun k x => G' k x = 1) p x fun q y a c d => by rw [l q y a c d]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) (v 1) <;> simp [c, one_ne.symm]

end
end LogicUnity.CrossRepo.WeakBase.Fnf
