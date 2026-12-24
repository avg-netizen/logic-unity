L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsSen.lean').read()
def R(a,b,n):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("noncomputable section"); j=s.index("/-! ### Derivations -/")
s=s[i:j]
# terms of S + TI
R("section\nvariable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}\ndef dfBin","""section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
/-- The terms: a constant for each number, and χ(s, t). -/
def dTm : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Tm (v 0) (v 1) :=
  .rec2 (fun _ _ R k t => t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by dfr [dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_tm) (fun _ _ _ _ => tm_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e), h _ _ (p2_lt e)]
def dfTm (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Tm X l) dTm h l
def dfVn (h : DfF F) : Df fun 𝔐 _ v V => Vn (F 𝔐 v V) := .ap1 (P := fun _ _ x => NFV x) dNFV h
def dfBin""",1)
i=s.index("/-- One step of a derivation"); j=s.index("section\nvariable {S S' S₁"); 
s=s[:i]+"""/-- One step of a derivation from V, with N for the end sequents of the premises. -/
def StepT (V : 𝔐.N) (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
STEP
"""+s[j:]
d=open(L+'RoadWeakBaseRamDrv.lean').read()
i=d.index("def DerT (V"); i=d.index("\n",i)+1; j=d.index("theorem derT_zero")
st=d[i:j].rstrip()
assert st.count("need (q")==6-0 or True
st=st.replace("(need (q","(N (q")
s=s.replace("STEP",st+"\ntheorem stepT_need (V : 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT V need D x ↔ DerT V D x := Iff.rfl")
i=s.index("section\nvariable {S S' S₁"); j=s.index("theorem stepT_congr")
s=s[:i]+"""section
variable {V : 𝔐.N} {N N' : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop}
theorem stepT_zero : ¬ StepT V N D 0 := by simp [StepT]
theorem stepT_mono {x : 𝔐.N} (hN : ∀ x, D x → N x = N' x) (h : ∀ y, y < x → D y → D' y) (s : StepT V N D x) : StepT V N' D' x := by
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := h _ (q4_lt x0)
  have b := h _ (q5_lt x0)
  unfold StepT at s ⊢
  rcases s with s | ⟨s, t, u, d⟩ | ⟨s, t, d, e⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, d, e, f⟩ | ⟨s, t, d, e⟩ | s | ⟨s, t, d⟩ | ⟨s, t, d⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, w, d, f⟩ | s
  · exact .inl s
  · exact .inr (.inl ⟨s, t, u, a d⟩)
  · exact .inr (.inr (.inl ⟨s, t, a d, b e⟩))
  · exact .inr (.inr (.inr (.inl ⟨s, t, u, a d⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hN _ d ▸ f⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d, b e, hN _ e ▸ f⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, b e⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hN _ d ▸ f⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, w, a d, hN _ d ▸ f⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))
theorem stepT_congr (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT V N D x ↔ StepT V N' D x :=
  ⟨stepT_mono h fun _ _ => id, stepT_mono (fun x d => (h x d).symm) fun _ _ => id⟩
theorem stepT_loc {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT V N D x ↔ StepT V N D' x :=
  ⟨stepT_mono (fun _ _ => rfl) fun y l => (h y l).mp, stepT_mono (fun _ _ => rfl) fun y l => (h y l).mpr⟩

"""+s[s.index("/-- **On derivations the two end sequents agree**"):]
R(", whatever the conditions on the variables are. -/","; V is any number. -/",1)
R("(h : ∀ x, D x → StepT S S' N D x)","(h : ∀ x, D x → StepT V N D x)",1)
R("s | s | s | s | s | s | s | s | s | s | s | s <;> have","s | s | s | s | s | s | s | s | s | s | s | s | s | s <;> have",1)
R("  · simp [needT, e, a s.2.2.2]\n  · simp [needT, e, a s.2.2.1]\nend","  · simp [needT, e, a s.2.2.2]\n  · simp [needT, e, a s.2.2.1]\n  · simp [needT, e, a s.2.2.2.2.1]\n  · simp [needT, e]\nend",1)
R("theorem der_nee {d : 𝔐.N} (h : Der d) : need d = nee d := need_nee (S := Fresh) (S' := Fresh) (N := need) sig_der (fun _ => der_iff.mp) d h","theorem der_nee {V d : 𝔐.N} (h : Der V d) : need d = nee d := need_nee (V := V) (N := need) (sig_der.ap2 (.const V) (.var 0)) (fun _ => der_iff.mp) d h",1)
R("by unfold needT xsl q1","by unfold needT xsl Pb q1",1)
head='''import RoadWeakBaseRamCla
import LogicUnity.CrossRepo.RoadWeakBaseGfSen

/-!
# WEAK BASE: "S + TI has no derivation of the empty sequent" as a sentence of second-order arithmetic

S + TI is the system of `RoadWeakBaseRamDrv`, with the list `VK K` of `RoadWeakBaseRamCla` as further axioms: the clauses for ≺, and that the constant n + 1 is S of the constant n for n < K.
* **`tiSent`**: for all K, no d is a derivation from `VK K` with the end sequent 0. **`tru_tiSent`**: this is what it says in every model of RCA₀.
* **`nd_ti_prv`**, `phi_ti_prv`, `gf_ti_prv`: RCA₀ derives **`ndSent ⟹ tiSent`**, `phiSent ⟹ tiSent`, `gfSent ⟹ tiSent`.
* `dDer`: one formula for "d is a derivation from V", V a further variable.

The first part is that of `RoadWeakBaseGtsSen` for the terms and rules of S + TI (made from it by a script). Nothing here says how strong S + TI or RCA₀ is.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

'''
tail='''/-! ### Derivations -/

def dFresh : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Fresh (v 0 : 𝔐.N) (v 1) (v 2) := by unfold Fresh; dfr [dfOc, dfMem]
/-- **"d is a derivation of S + TI from V."** -/
def dDer : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun _ _ R V x => StepT V nee (R V) x) (by unfold StepT Ix Pb dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dTi dVx dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfrem, dfins, dfng, dfTm, dfVn, dfFm, dfSt, dfMem, dnee.app1, Df.ap3 dFresh])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_der) (fun 𝔐 _ V x => der_iff.trans (stepT_congr (V := V) (N := need) (N' := nee) (D := Der V) (fun _ h => der_nee h) x)) fun _ _ _ _ _ _ h => stepT_loc fun y l => h _ y l
/-- The code of a term, of a clause, of a list of clauses is a fixed number, given by a formula. -/
def dtc {n k : ℕ} : ∀ t : Tt, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (tc t : 𝔐.N)
  | .v i => dfnd 1 (dfL i) .zero | .z => dfnd 0 .zero .zero | .s x => dfnd 3 (dtc x) .zero | .ad x y => dfnd 4 (dtc x) (dtc y) | .mu x y => dfnd 5 (dtc x) (dtc y) | .xc x y => dfnd 19 (dtc x) (dtc y)
def dlc {n k : ℕ} : ∀ l : Tt.Li, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (lc l : 𝔐.N)
  | (true, s, t) => dfnd 6 (dtc s) (dtc t) | (false, s, t) => dfnd 7 (dtc s) (dtc t)
def dcc {n k : ℕ} : ∀ c : List Tt.Li, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (cc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (dlc l) (dcc c)
def dkc {n k : ℕ} : ∀ c : List (List Tt.Li), DfF (n := n) (k := k) fun 𝔐 _ _ _ => (kc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (dcc l) (dkc c)
open Classical in
def dVK : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => VK (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then kc cla else cons (nsq (pd x)) (R (pd x))) (by unfold nsq; dfr [dkc cla, dfnd]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_VK) (fun _ _ x => VK_def x) fun _ _ G G' x h => by
    by_cases e : x = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]
def dTI : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 :=
  (Df.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ K _ => ∃ d : 𝔐.N, Der (VK K) d ∧ nee d = 0)
    (Df.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => Der (VK (v 0)) d ∧ nee d = 0) (.and (.ap2 (P := fun _ _ V d => Der V d) dDer (dVK.app1 (.var 1)) (.var 0)) (.eqF (dnee.app1 (.var 0)) .zero)))).not.cast fun 𝔐 _ _ _ =>
    not_congr (exists_congr fun K => exists_congr fun d => and_congr_right fun h => by rw [der_nee h])
/-- **For all K, no derivation of S + TI from `VK K` has the empty end sequent**, as a sentence. -/
def tiSent : Sentence := dTI.φ
/-- **What `tiSent` says in a model of RCA₀.** -/
theorem tru_tiSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 tiSent ↔ ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := dTI.tru_iff 𝔐

/-- **RCA₀ derives: if no sequence of notations below φ(1,0,0,0) descends, then S + TI has no derivation of the empty sequent.** -/
theorem phi_ti_prv : Prv RCA (phiSent ⟹ tiSent) := prv_imp dPhi dTI fun _ _ w ⟨K, d, h⟩ => s_of_phi w (val_VK K) ⟨d, h⟩
/-- **RCA₀ derives: if no sequence of canonical codes descends, then S + TI has no derivation of the empty sequent.** -/
theorem nd_ti_prv : Prv RCA (ndSent ⟹ tiSent) := prv_imp dNd dTI fun _ _ w ⟨K, d, h⟩ => s_of_phi (phi_nd_cod w) (val_VK K) ⟨d, h⟩
/-- The same from the gap embedding theorem of `RoadWeakBaseGfSen`. -/
theorem gf_ti_prv : Prv RCA (gfSent ⟹ tiSent) := prv_imp dGgf dTI fun _ _ w ⟨K, d, h⟩ => s_of_phi (phi_nd_cod (nd_of_gf w)) (val_VK K) ⟨d, h⟩
end
end LogicUnity.CrossRepo.WeakBase.Ram
'''
open('RoadWeakBaseRamSnt.lean','w').write(head+s+tail)
