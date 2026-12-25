import LogicUnity.CrossRepo.RoadWeakBaseUnpTcEach

/-!
# WEAK BASE: below each fixed canonical code no sequence of codes descends in TCx; that no sequence of canonical codes descends TCx does not derive

* `pcx`, `cx_std`: the sum `cx c` of a code c of ℕ is the same number in every model of RCA₀.
* `dscSent c`: "no sequence of canonical codes that are all before c descends" (`tru_dscSent`), c a fixed number, written as a numeral. **`tcx_code`**: `TCx` derives `dscSent c` for each c, by transfinite induction up to the sum `cx c`, for the formula "x is not a member of the sequence of the sums of the codes".
* **`tcx_code_all`**: so `TCx` derives this for each fixed canonical code and does not derive `ndSent`, that no sequence of canonical codes descends. **`tcx_code_ti`**: transfinite induction along the codes before c, for each formula of the language, is derivable too. `dv_code_ti`: in each model of RCA₀ the coded system S + TI derives it, for each fixed c and φ.
* `TDx`: ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code; the axioms speak of the codes only. **`tdx_all`**: it derives `dscSent c` for each fixed canonical code c, and it derives neither `ndSent` nor `gfSent`.

The order here is that of the codes, as strings. The axioms of `TCx` speak of the sums; the passage is made in the models of RCA₀, with the map `cx`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ras.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Ras.Pit (pVn)
open LogicUnity.CrossRepo.WeakBase.Uni (Df DfF dCod dcLt)

set_option autoImplicit false

noncomputable section

/-- **What holds of standard numbers in ℕ holds of them in every model**, for the relations of the class `Pf`. -/
theorem pf_std {n : ℕ} {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin 0 → 𝔐.sets) → Prop} (p : Fnf.Pf P) {𝔐 : Model.{0}} [RCA0 𝔐] (v : Fin n → ℕ) (h : P standard v nil) : P 𝔐 (fun i => L (v i)) nil := by
  obtain ⟨x, hx⟩ := (p.pos.sat standard v nil).mp h
  refine (p.pos.sat 𝔐 _ nil).mpr ⟨L (show ℕ from x), ?_⟩
  have := (bdd_std (𝔐 := 𝔐) p.pos.b rfl (cns (show ℕ from x) v) nil nil).mpr hx
  convert this using 1
  funext i; exact Fin.cases rfl (fun _ => rfl) i
/-- The sum of a code. -/
def pcx : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (cx (v 0) : 𝔐.N) := by unfold cx Ras.sg; simp only [tm]; pfr [Feq.Dec.dcp.app2, Fnf.Pit.dfSrcT.app1]
/-- The sum of the code c on ℕ, as a natural number. -/
def cxn (c : ℕ) : ℕ := (cx (𝔐 := standard) c : standard.N)
theorem cx_std {𝔐 : Model.{0}} [RCA0 𝔐] (c : ℕ) : (cx (L c) : 𝔐.N) = L (cxn c) := (pf_std pcx.d (𝔐 := 𝔐) (cns (cxn c) (cns c nil)) rfl).symm
theorem vn_cxn (c : ℕ) : Vn (𝔐 := standard) (cxn c) := vn_cx (𝔐 := standard) c

/-! ### The sentence for one code -/

def dfL {n k : ℕ} : ∀ c : ℕ, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (L c : 𝔐.N)
  | 0 => ⟨(DfF.zero (n := n) (k := k)).d.cast fun 𝔐 _ _ _ => by rw [L_zero]⟩
  | c+1 => ⟨((dfL c).add .one).d.cast fun 𝔐 _ _ _ => by rw [L_succ]⟩
def dDsc (c : ℕ) : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n) ∧ cLt (f.val n) (L c)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => Cod x ∧ cLt x (L c)) (E := fun _ _ x y => cLt x y) (.and dCod (.ap2 (P := fun _ _ x y => cLt x y) dcLt (.var 0) (dfL c))) dcLt
/-- **No sequence of canonical codes before c descends.** -/
def dscSent (c : ℕ) : Sentence := (dDsc c).φ
theorem tru_dscSent {𝔐 : Model.{0}} [RCA0 𝔐] (c : ℕ) : Syn.Tru 𝔐 (dscSent c) ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n) ∧ cLt (f.val n) (L c)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) := (dDsc c).tru_iff 𝔐
/-- x is no value of the function with the graph X. -/
def nov : Fml Syn.Tm 1 1 := .all (∼(.mem (pr (.var 0) (.var 1)) 0))
/-- **`TCx` derives this for each fixed c.** -/
theorem tcx_code (c : ℕ) : Prv TCx (dscSent c) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI : RCA0 𝔐 := rca_iff.mp fun φ h => M φ (.inl (.inl (.inl h)))
  refine (tru_dscSent c).mpr fun ⟨F, f, b, d⟩ => ?_
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_cx
  have s (x : 𝔐.N) (p : Fin 0 → 𝔐.N) : Syn.Sat nov (cns x p) (fun _ => ⟨G, g.mem⟩) ↔ ∀ n, g.val n ≠ x := forall_congr' fun n => not_congr g.val_eq.symm
  have t := (tru_tiAx (cxn c) (m := 0) (k := 1) nov).mp (M _ (.inr ⟨cxn c, vn_cxn c, 0, 1, _, rfl⟩)) (fun _ => ⟨G, g.mem⟩) nil (fun x h => (s x _).mpr fun n hn => by
    have l : chi (g.val (n + 1)) x = 1 := by rw [← hn, e, e]; exact chi_one.mpr ⟨vn_cx _, vn_cx _, cx_lt.mpr (d n)⟩
    exact (s _ _).mp (h _ l) (n + 1) rfl) (g.val 0) (by rw [e, ← cx_std]; exact chi_one.mpr ⟨vn_cx _, vn_cx _, cx_lt.mpr (b 0).2⟩)
  exact (s _ _).mp t 0 rfl
/-- **Below each fixed canonical code, but not for all of them together.** -/
theorem tcx_code_all : (∀ c : ℕ, Prv TCx (dscSent c)) ∧ ¬ Prv TCx Uni.ndSent := ⟨tcx_code, tcx_nd.1⟩

/-! ### Transfinite induction along the codes -/

/-- s is before t, for codes. -/
def ca {n k : ℕ} (s t : Syn.Tm n) : Fml Syn.Tm n k := (dcLt.φ : Fml Syn.Tm 2 0).sub (cns s (cns t nil)) nil
theorem sat_ca (𝔐 : Model.{0}) [RCA0 𝔐] {n k : ℕ} (s t : Syn.Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Syn.Sat (ca s t : Fml Syn.Tm n k) v V ↔ cLt (s.val v) (t.val v) :=
  (sat_sub _ _ _ _ _).trans (dcLt.sat 𝔐 _ _)
/-- The closure of ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x(x before c → φ(x)), for the order of the codes. -/
def tcAx {m k : ℕ} (c : ℕ) (φ : Fml Syn.Tm (m+1) k) : Sentence := (.all (.all (ca (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ) ⟹ .all (ca (.var 0) (nu c) ⟹ φ) : Fml Syn.Tm m k).cl
theorem tru_tcAx {𝔐 : Model.{0}} [RCA0 𝔐] {m k : ℕ} (c : ℕ) (φ : Fml Syn.Tm (m+1) k) : Syn.Tru 𝔐 (tcAx c φ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N),
    (∀ x, (∀ y, cLt y x → Syn.Sat φ (cns y p) V) → Syn.Sat φ (cns x p) V) → ∀ x, cLt x (L c) → Syn.Sat φ (cns x p) V := by
  refine (Syn.sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  simp only [sat_imp, sat_all, sat_ca, sat_wk1, val_nu]; rfl
/-- ψ(z) for all z whose sum is x. -/
def viaC {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : Fml Syn.Tm (m+1) k := .all ((pcx.d.pos.θ.ex.sub (cns (.var 1) (cns (.var 0) nil)) nil : Fml Syn.Tm (m+2) k) ⟹ φ.sub (cns (.var 0) fun i => .var i.succ.succ) id)
theorem sat_viaC {𝔐 : Model.{0}} [RCA0 𝔐] {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) (x : 𝔐.N) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Syn.Sat (viaC φ) (cns x p) V ↔ ∀ z, x = cx z → Syn.Sat φ (cns z p) V := by
  refine forall_congr' fun z => sat_imp.trans (imp_congr ?_ (sat_wk1 φ x z p V))
  exact (sat_sub _ _ _ _ _).trans (sat_ex.trans (pcx.d.pos.sat 𝔐 _ _).symm)
/-- **`TCx` derives transfinite induction for all formulas along the codes before c**, for each fixed c. -/
theorem tcx_code_ti (c : ℕ) {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : Prv TCx (tcAx c φ) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI : RCA0 𝔐 := rca_iff.mp fun φ h => M φ (.inl (.inl (.inl h)))
  refine (tru_tcAx c φ).mpr fun V p h x l => ?_
  refine (sat_viaC φ _ p V).mp ((tru_tiAx (cxn c) (viaC φ)).mp (M _ (.inr ⟨cxn c, vn_cxn c, m, k, _, rfl⟩)) V p (fun u hu => (sat_viaC φ u p V).mpr fun z e => h z fun y hy => ?_) (cx x) ?_) x rfl
  · exact (sat_viaC φ _ p V).mp (hu (cx y) (by rw [e]; exact chi_one.mpr ⟨vn_cx _, vn_cx _, cx_lt.mpr hy⟩)) y rfl
  · rw [← cx_std]; exact chi_one.mpr ⟨vn_cx _, vn_cx _, cx_lt.mpr l⟩
/-- For the coded system S + TI, in every model of RCA₀: it derives the same, for each fixed c and φ. -/
theorem dv_code_ti {𝔐 : Model.{0}} [RCA0 𝔐] (c : ℕ) {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : DT (sC (tcAx c φ) : 𝔐.N) := dv_of_tcx (tcx_code_ti c φ)

/-! ### The theory with the codes -/

/-- **ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code.** The order is that of the codes; no sum occurs in the axioms. -/
def TDx : Set Sentence := Unprov.SOx ∪ {χ | ∃ c : ℕ, Cod (𝔐 := standard) c ∧ ∃ m k, ∃ φ : Fml Syn.Tm (m+1) k, χ = tcAx c φ}
/-- What `TDx` derives, `TCx` derives. -/
theorem tdx_tcx {φ : Sentence} (p : Prv TDx φ) : Prv TCx φ := prv_iff.{0}.mpr fun 𝔐 M => p.sound 𝔐 fun χ h => by
  rcases h with h | ⟨c, -, m, k, ψ, rfl⟩
  exacts [M _ (.inl h), (tcx_code_ti c ψ).sound 𝔐 M]
/-- All axioms are true on ℕ. -/
theorem tdx_nat : Mod standard TDx := by
  rintro χ (h | ⟨c, -, m, k, ψ, rfl⟩)
  exacts [tcx_nat _ (.inl h), (tcx_code_ti c ψ).sound _ tcx_nat]
/-- `TDx` derives that no sequence of codes before c descends, for each fixed canonical code c. -/
theorem tdx_code {c : ℕ} (hc : Cod (𝔐 := standard) c) : Prv TDx (dscSent c) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI : RCA0 𝔐 := rca_iff.mp fun φ h => M φ (.inl (.inl (.inl h)))
  refine (tru_dscSent c).mpr fun ⟨F, f, b, d⟩ => ?_
  have s (x : 𝔐.N) (p : Fin 0 → 𝔐.N) : Syn.Sat nov (cns x p) (fun _ => ⟨F, f.mem⟩) ↔ ∀ n, f.val n ≠ x := forall_congr' fun n => not_congr f.val_eq.symm
  have t := (tru_tcAx c (m := 0) (k := 1) nov).mp (M _ (.inr ⟨c, hc, 0, 1, _, rfl⟩)) (fun _ => ⟨F, f.mem⟩) nil (fun x h => (s x _).mpr fun n hn =>
    (s _ _).mp (h _ (hn ▸ d n)) (n + 1) rfl) (f.val 0) (b 0).2
  exact (s _ _).mp t 0 rfl
/-- **Transfinite induction along each fixed canonical code gives the well-order below each fixed code, not that of all codes**; nor does it give Kruskal's theorem for the terms over c, g, f. -/
theorem tdx_all : (∀ c : ℕ, Cod (𝔐 := standard) c → Prv TDx (dscSent c)) ∧ ¬ Prv TDx Uni.ndSent ∧ ¬ Prv TDx Uni.gfSent :=
  ⟨fun _ h => tdx_code h, fun p => tcx_nd.1 (tdx_tcx p), fun p => tcx_nd.2 (tdx_tcx p)⟩
end
end LogicUnity.CrossRepo.WeakBase.Ras.Unp
