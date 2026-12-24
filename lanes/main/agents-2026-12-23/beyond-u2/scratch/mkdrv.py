import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsDrv.lean').read()
body=s[s.index("/-! ### The nodes -/"):s.index("end LogicUnity.CrossRepo.WeakBase.Gts")]
def R(a,b,n=1):
    global body
    assert body.count(a)==n,(a,body.count(a)); body=body.replace(a,b)
R("\n/-! ### The end sequent -/\n","""/-- **Transfinite induction up to the notation N**: from ¬∀y(y ≺ a → A(y)), A(a) to ¬ t ≺ N, A(t). -/
abbrev dTi (A a t N d : 𝔐.N) : 𝔐.N := dn 12 A a t d N
/-- An axiom from the list V. -/
abbrev dVx (G : 𝔐.N) : 𝔐.N := dn 13 G 0 0 0 0
/-- **The formula ∀y(y ≺ s → A(y))**, for a formula A with the loose variable 0 and a term s without loose variables. -/
abbrev Pb (A s : 𝔐.N) : 𝔐.N := Al (Or' (Nt' (bv 0) s) A)

/-! ### The end sequent -/
""")
R("  else 0\ntheorem need_ex","""  else if hd x = L 12 then cons (Nt' (q3 x) (cst (q5 x))) (cons (ins false (q3 x) 0 (q1 x)) (Gtz.rem (ng (Pb (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))))
  else if hd x = L 13 then q1 x
  else 0
theorem need_ex""")
R("≠ ins true (fX a) 0 F := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp\nend","""≠ ins true (fX a) 0 F := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_ti {N : 𝔐.N} : Mem X (need (dTi A a t N d)) ↔ X = Nt' t (cst N) ∨ X = ins false t 0 A ∨ Mem X (need d) ∧ X ≠ ng (Pb A (fv a)) ∧ X ≠ ins false (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (fv a) 0 A), -ne_eq]
theorem need_vx {G : 𝔐.N} : need (dVx G) = G := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
end""")
# Der with the list V
R("def DerT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=","def DerT (V : 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=")
R("(Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (need (q4 x))))\ntheorem derT_zero {D : 𝔐.N → Prop} : ¬ DerT D 0 := by simp [DerT]","""(Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q5 x) (q4 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ Vn (q5 x) ∧ D (q4 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (Pb (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (need (q4 x))))) ∨
  (x = dVx (q1 x) ∧ Mem (q1 x) V)
theorem derT_zero {V : 𝔐.N} {D : 𝔐.N → Prop} : ¬ DerT V D 0 := by simp [DerT]""")
R("theorem der_ex' : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ DerT R x := by","theorem der_ex' : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ V x, R V x ↔ DerT V (R V) x := by")
R("(T := fun _ _ x s => DerT (fun y => ent s (pair 0 (pair 0 y)) = 1) x)","(T := fun V _ x s => DerT V (fun y => ent s (pair V (pair 0 y)) = 1) x)")
R("sig_fresh.ap3, Gtz.fn_rem","sig_fresh.ap3, sig_vn.ap1, sig_mem.ap2, Gtz.fn_rem")
R("refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩\n  obtain ⟨s, h, val⟩ := e 0 0 x","refine ⟨fun V x => R V 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun V x => ?_⟩\n  obtain ⟨s, h, val⟩ := e V 0 x")
a=body.index("/-- **d is a derivation of S.** -/"); b=body.index("section\nvariable {i j s t u v a A B C F T X d e : 𝔐.N}\n/-- **What")
body=body[:a]+"""/-- **d is a derivation of S + TI with the sequents of the list V as further axioms.** -/
def Der (V d : 𝔐.N) : Prop := der_ex'.choose V d
theorem sig_der : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Der (v 0) (v 1) := der_ex'.choose_spec.1
theorem der_iff {V d : 𝔐.N} : Der V d ↔ DerT V (Der V) d := der_ex'.choose_spec.2 V d
/-- **V is a list of valid sequents**: under each assignment some formula of the sequent is a true equation or inequation. -/
def Val (V : 𝔐.N) : Prop := ∀ G, Mem G V → ∀ ρ, ∃ X, Mem X G ∧ Tru (ev ρ X)

"""+body[b:].replace("variable {i j s t u v a A B C F T X d e : 𝔐.N}","variable {V i j s t u v a A B C F T X d e : 𝔐.N}",1)
b=body.index("/-- **What `Der` says")
h=body[:b]; t=body[b:]
t=re.sub(r"\bDer (?=\(|d\b|e\b)","Der V ",t)
body=h+t
R("theorem der_cases (h : Der V d) : ","""theorem der_ti {N : 𝔐.N} : Der V (dTi A a t N d) ↔ Fm 1 0 A ∧ Tm 0 t ∧ Vn N ∧ Der V d ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need d) → X ≠ ng (Pb A (fv a)) → X ≠ ins false (fv a) 0 A → ¬ Oc (fv a) X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_vx {G : 𝔐.N} : Der V (dVx G) ↔ Mem G V := by rw [der_iff]; simp [DerT]
/-- **There are no other derivations.** -/
theorem der_cases (h : Der V d) : """)
R("/-- **There are no other derivations.** -/\n/-- **Trans","/-- **Trans",0)
R("""/-- **There are no other derivations.** -/
theorem der_ti""","""/-- **Transfinite induction, for every formula A with one loose number variable, and for each notation N below φ(1,0,0,0)**: the variable a occurs neither in A nor in the rest of the end sequent. -/
theorem der_ti""")
R("∨ ∃ F a e, d = dAs F a e := by","∨ (∃ F a e, d = dAs F a e) ∨ (∃ A a t N e, d = dTi A a t N e) ∨ ∃ G, d = dVx G := by")
R("rcases der_iff.mp h with h | h | h | h | h | h | h | h | h | h | h | h\n","rcases der_iff.mp h with h | h | h | h | h | h | h | h | h | h | h | h | h | h\n")
a=body.index("  exacts [.inl ⟨_, _, _, _, _, h.1⟩, .inr (.inl"); b=body.index("\nend",a)
def inj(k,n,last=False):
    x="⟨"+"_, "*n+"h.1⟩"
    x=x if last else ".inl "+x
    for _ in range(k): x=".inr ("+x+")" if not x.startswith("⟨") else ".inr "+x
    return x
ar=[5,4,4,3,3,5,3,3,3,3,3,3,5,1]
body=body[:a]+"  exacts ["+",\n    ".join(inj(k,n,k==13) for k,n in enumerate(ar))+"]"+body[b:]
pre='''import LogicUnity.CrossRepo.RoadWeakBaseRamFml
import LogicUnity.CrossRepo.RoadWeakBaseGtsDrv

/-!
# WEAK BASE: the system S + TI and its derivations as codes, in every model of RCA₀

The system S of `RoadWeakBaseGtsDrv` (number and set variables, comprehension for formulas without quantifiers over sets, induction for all formulas) in the language with s ≺ t, and two more rules. The names are the same, in the
namespace `Ram`.
* **`dTi A a t N d`: transfinite induction up to N.** From ¬∀y(y ≺ a → A(y)), A(a) to ¬ t ≺ N, A(t). **A is any formula, also with quantifiers over sets; N is any notation below φ(1,0,0,0)** (`Vn N`), fixed in the rule.
* `dVx G`: the sequent G of the list V is an axiom. `Der V d`: d is a derivation with the axioms V. `Val V`: under each assignment, each sequent of V has a true equation or inequation. This is the place for the axioms on χ
  (the recursion clauses of the comparison) and on the constants; none are fixed here.
* `need_ti`, `need_vx`, `der_ti`, `der_vx`, `der_cases`: the clauses.
* **Not here**: that no contradiction can be derived. The notations that this reduction needs are in `RoadWeakBaseRamSum` (`tiJ`, `tiW`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
open('RoadWeakBaseRamDrv.lean','w').write(pre+body+"end LogicUnity.CrossRepo.WeakBase.Ram\n")
