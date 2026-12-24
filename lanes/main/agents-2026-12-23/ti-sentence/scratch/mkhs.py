L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsHilSen.lean').read()
def R(a,b,n):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("namespace LogicUnity"); s=s[i:]
R("namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil","namespace LogicUnity.CrossRepo.WeakBase.Ram.Hil",1)
R("LogicUnity.CrossRepo.WeakBase.Gts Logic","LogicUnity.CrossRepo.WeakBase.Ram Logic",1)
R("end LogicUnity.CrossRepo.WeakBase.Gts.Hil","end LogicUnity.CrossRepo.WeakBase.Ram.Hil",1)
R("def dfml : DfF","""/-- The list of the clauses for ≺ as usual formulas is a fixed number. -/
def dhf1 {n k : ℕ} : ∀ c : List Tt.Li, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (hf1 c : 𝔐.N)
  | [] => dfnd 7 (dfnd 0 .zero .zero) (dfnd 0 .zero .zero)
  | [(true, s, t)] => dfnd 6 (dtc s) (dtc t)
  | (true, s, t) :: l :: c => dfnd 9 (dfnd 9 (dfnd 6 (dtc s) (dtc t)) (dfnd 7 (dfnd 0 .zero .zero) (dfnd 0 .zero .zero))) (dhf1 (l :: c))
  | (false, s, t) :: c => dfnd 9 (dfnd 6 (dtc s) (dtc t)) (dhf1 c)
def dhl {n k : ℕ} : ∀ c : List (List Tt.Li), DfF (n := n) (k := k) fun 𝔐 _ _ _ => (c.foldr (fun c x => cons (hf1 c) x) 0 : 𝔐.N)
  | [] => .zero | l :: c => .cons (dhf1 l) (dhl c)
def dhcl {n k : ℕ} : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (hcl : 𝔐.N) := dhl cla
def dfml : DfF""",1)
R("dfr [dfL, dfnd, dfins, dfTm, dfHf,","dfr [dfL, dfnd, dfins, dfMem, dhcl, dfVn, dfTm, dfHf,",1)
i=s.index("def dU2 :"); j=s.index("/-! ### Control -/"); k=s.index("/-- With ∀X 0 ∈ X for A")
c=s[j:k]
s=s[:i]+'''def dUT : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dBad2.not
/-- **The usual system does not derive ⊥**, as a sentence. -/
def utSent : Sentence := dUT.φ
/-- **What `utSent` says in a model of RCA₀.** -/
theorem tru_utSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 utSent ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dUT.tru_iff 𝔐

/-- **RCA₀ derives: if S + TI has no derivation of the empty sequent, the usual system does not derive ⊥.** -/
theorem ti_ut_prv : Prv RCA (tiSent ⟹ utSent) := prv_imp dTI dUT fun _ _ h ⟨d, hd, b⟩ => let ⟨e, he⟩ := hder_bot hd b; h ⟨d, e, he⟩
theorem ut_of_phi {𝔐 : Model.{0}} [RCA0 𝔐] (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n)) : ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa :=
  fun ⟨d, hd, b⟩ => s_of_phi w (val_VK d) (hder_bot hd b)
/-- **RCA₀ derives: if no sequence of notations below φ(1,0,0,0) descends, the usual system does not derive ⊥.** -/
theorem phi_ut_prv : Prv RCA (phiSent ⟹ utSent) := prv_imp dPhi dUT fun _ _ => ut_of_phi
/-- **RCA₀ derives: if no sequence of canonical codes descends, the usual system does not derive ⊥.** -/
theorem nd_ut_prv : Prv RCA (ndSent ⟹ utSent) := prv_imp dNd dUT fun _ _ w => ut_of_phi (phi_nd_cod w)
/-- The same from the gap embedding theorem of `RoadWeakBaseGfSen`. -/
theorem gf_ut_prv : Prv RCA (gfSent ⟹ utSent) := prv_imp dGgf dUT fun _ _ w => ut_of_phi (phi_nd_cod (nd_of_gf w))

/-- **Both sentences are true on ℕ.** -/
theorem utSent_nat : Syn.Tru standard utSent ∧ Syn.Tru standard tiSent :=
  ⟨(tru_utSent _).mpr (ut_of_phi ((tru_phiSent _).mp phiSent_nat.1)), (tru_tiSent _).mpr fun ⟨K, d, h⟩ => s_of_phi ((tru_phiSent _).mp phiSent_nat.1) (val_VK K) ⟨d, h⟩⟩

'''+c+'''/-- "Transfinite induction for ∃Y x ∈ Y (written ¬∀Y¬ x ∈ Y) up to φ(1,0,0) has a derivation", by the same formula for `HDer`. -/
abbrev tiA {𝔐 : Model.{0}} [RCA0 𝔐] : 𝔐.N := Nt (As (Nt (El (bv 0) (bX 0))))
def dTi1 : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = tix (tiA : 𝔐.N) (p3 (p3 0 0 0) 0 0) :=
  .ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = tix (tiA : 𝔐.N) (p3 (p3 0 0 0) 0 0)) (.and dHDer2 (.eqF dfml (by unfold tiA tix prg p3 tv; dfr [dfnd])))
theorem o1 {𝔐 : Model.{0}} [RCA0 𝔐] : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
/-- **RCA₀ derives that transfinite induction up to φ(1,0,0) = Γ₀ for a formula with a quantifier over sets is an axiom.** -/
theorem ti1_prv : Prv RCA dTi1.φ := dTi1.prv fun _ _ => ⟨hAx (L 18) _ _ 0, hder_ti.1.mpr ⟨by simp only [tiA, hf_im, hf_as, hf_el, tm_bv, vb_bX, hf_fa, and_true]; exact ⟨o1, lt_succ_self 0⟩, vn_p3zz (vn_p3zz vn_zero)⟩, hder_ti.2⟩
'''+s[k:]
s=s.replace("def dComp","def dComp")
head='''import RoadWeakBaseRamHilDrv
import RoadWeakBaseRamSnt

/-!
# WEAK BASE: "second-order arithmetic with arithmetical comprehension and transfinite induction below φ(1,0,0,0) does not derive ⊥" as a sentence of second-order arithmetic

The system is that of `RoadWeakBaseRamHilDrv`: the usual second-order arithmetic with a function symbol for ≺ and its clauses, induction for all formulas, comprehension for formulas without quantifiers over sets,
and **transfinite induction for all formulas up to N, for each notation N below φ(1,0,0,0)**.
* **`utSent`**: there is no d with `HDer d` and `fml d` = ⊥. **`tru_utSent`**: this is what it says in every model of RCA₀.
* **`nd_ut_prv`**, `phi_ut_prv`, `gf_ut_prv`, `ti_ut_prv`: RCA₀ derives **`ndSent ⟹ utSent`**, `phiSent ⟹ utSent`, `gfSent ⟹ utSent`, `tiSent ⟹ utSent`. `utSent_nat`: `utSent` and `tiSent` are true on ℕ.
* Control: `comp_prv`, `ti1_prv`: RCA₀ derives that an instance of comprehension and one of transfinite induction (up to φ(1,0,0), for a formula with a quantifier over sets) have derivations; `comp_not`: with ∀X 0 ∈ X in the place of A
  the node of comprehension is no derivation.

Made from `RoadWeakBaseGtsHilSen` by a script. Nothing here says how strong this system or RCA₀ is.
-/

'''
open('RoadWeakBaseRamHilSen.lean','w').write(head+s)
