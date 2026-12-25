import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def load(m):
    s=open(L+'RoadWeakBaseRam%s.lean'%m).read()
    s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseRam','import RoadWeakBaseRac').replace('WeakBase.Ram','WeakBase.Rac').replace('RoadWeakBaseRam','RoadWeakBaseRac')
    s=re.sub(r'below φ\(1,0,0,0\)','(a canonical code)',s)
    return s
class F:
    def __init__(s,m): s.m=m; s.t=load(m)
    def r(s,a,b,n=1):
        assert s.t.count(a)==n,(s.m,a,s.t.count(a)); s.t=s.t.replace(a,b); return s
    def w(s): open('RoadWeakBaseRac%s.lean'%s.m,'w').write(s.t)
KK="Kn u ∧ Kn v ∧ kLt u v"
f=F('Trm'); f.t=f.t.replace("Vn a ∧ Vn b ∧ vLt a b","Kn a ∧ Kn b ∧ kLt a b").replace("sig_vn.ap1, sig_vLt.ap2","sig_kn.ap1, sig_kLt.ap2"); f.w()
f=F('Fml'); f.t=f.t.replace("Vn u ∧ Vn v ∧ vLt u v",KK); f.w()
f=F('Drv'); f.t=f.t.replace("Vn (q5 x)","Kn (q5 x)").replace("Vn N","Kn N").replace("sig_vn.ap1","sig_kn.ap1"); f.w()
f=F('Tre'); f.t=f.t.replace("Vn (q1 x)","Kn (q1 x)").replace("∧ Vn n","∧ Kn n").replace("→ Vn n","→ Kn n").replace("vn_tiJ (i4 he).1 hN","vn_tiJ (i4 he).1")
f.r("theorem dO_ex :","attribute [local irreducible] vw vs vS tiJ one' vom in\ntheorem dO_ex :").r("unfold dOT one' vom one'; ddd","unfold dOT; ddd").r("unfold BU; ddd [sig_vn.ap1","unfold BU; ddd [sig_kn.ap1")
f.r("vn_tiJ o hn","vn_tiJ o").r("vn_tiW o hn","vn_tiW o").r("vn_tiJ o (chi_one.mp c).1","vn_tiJ o",2)
f.w()
f=F('Red'); f.r("(hn : Vn n)","(hn : Kn n)").r("ti_cut o hn","ti_cut o").r("tiJ_lt o c1 hn c3","tiJ_lt o c3").r("vn_vw hn","vn_vw (vn_ix n)").r("vn_tiJ o c1","vn_tiJ o").r("tiJ_mono (vn_dO e he).1 c1 hN c3","tiJ_mono (vn_dO e he).1 c3")
f.r("theorem s_of_phi (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt","theorem s_of_ht (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Vn (f.val n)) ∧ ∀ n, vLt")
f.w()

def between(t,a,b,new=''):
    i=t.index(a); j=t.index(b,i); return t[:i]+new+t[j:]
f=F('Cla')
t=f.t
t="""import RoadWeakBaseRacRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen
"""+t[t.index("\n/-!"):]
t=between(t,"/-- The codes of pairs, of φ(a,b,c) + r","/-- An equation (true)")
t=between(t,'/-- "If a is a notation, then c": two','end Tt\n')
t=between(t,"open Tt in\n/-- **The clauses for ≺.**","/-! ### Values -/","""open Tt in
/-- **The clauses for ≺**: congruence of χ; its values are 0 and 1; ≺ is irreflexive and transitive; any two numbers that have a larger one are comparable or equal. (Each canonical code has a larger one.) -/
def cla : List (List Li) :=
  let a := v 0; let b := v 1; let c := v 2; let d := v 3
  [[ne a b, ne c d, eq (xc a c) (xc b d)], [eq (xc a b) z, lt a b], [nl a a], [nl a b, nl b c, lt a c], [nl a c, nl b d, lt a b, eq a b, lt b a]]

""")
t=between(t,"@[simp] theorem val_co","end\n/-- Eight values")
t=between(t,"/-- Eight values. -/","/-! ### Codes -/","""/-- **χ satisfies the clauses.** -/
theorem sat_chi : Sat (chi : 𝔐.N → 𝔐.N → 𝔐.N) := by
  unfold Sat cla
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ch_cons, ch_nil, or_false, lh_eq, lh_ne, lh_lt, lh_nl, val_v, val_z, val_ch, ne_eq, chi_one]
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ h => kLt_irr h.2.2, fun σ => ?_, fun σ => ?_⟩
  · by_cases a : σ 0 = σ 1
    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  · unfold chi; split_ifs with h; exacts [.inr h, .inl rfl]
  · by_cases h : Kn (σ 0) ∧ Kn (σ 1) ∧ kLt (σ 0) (σ 1)
    · by_cases k : Kn (σ 1) ∧ Kn (σ 2) ∧ kLt (σ 1) (σ 2)
      · exact .inr (.inr ⟨h.1, k.2.1, kLt_tr h.2.2 k.2.2⟩)
      · exact .inr (.inl k)
    · exact .inl h
  · by_cases h : Kn (σ 0)
    · by_cases k : Kn (σ 1)
      · rcases cod_total h k with l | l | l
        exacts [.inr (.inr (.inl ⟨h, k, l⟩)), .inr (.inr (.inr (.inl l))), .inr (.inr (.inr (.inr ⟨k, h, l⟩)))]
      · exact .inr (.inl fun c => k c.1)
    · exact .inl fun c => h c.1

""")
t=t.replace("open Classical in\ntheorem vk_ex","""open Classical in
/-- **The sequent "m ≺ n" if this is true, else "not m ≺ n"**, for the constants m, n; p is the pair. -/
noncomputable def dsq (p : 𝔐.N) : 𝔐.N := cons (if chi (fst p) (snd p) = 1 then Lt' (cst (fst p)) (cst (snd p)) else Nt' (cst (fst p)) (cst (snd p))) 0
theorem fn_dsq : Fn fun v : Fin 1 → 𝔐.N => dsq (v 0) := by unfold dsq cst; gdd [fn_chi.app2]
attribute [local irreducible] nsq dsq kc in
open Classical in
theorem vk_ex""")
t=t.replace("cons (nsq (pd x)) (F (pd x))","cons (nsq (pd x)) (cons (dsq (pd x)) (F (pd x)))").replace("cons (nsq (pd x)) (ent s (pd x))","cons (nsq (pd x)) (cons (dsq (pd x)) (ent s (pd x)))").replace("cons (nsq (pd x)) (VK (pd x))","cons (nsq (pd x)) (cons (dsq (pd x)) (VK (pd x)))").replace("cons (nsq K) (VK K)","cons (nsq K) (cons (dsq K) (VK K))").replace("[fn_nsq.app1])\n  refine ⟨F, hF","[fn_nsq.app1, fn_dsq.app1])\n  refine ⟨F, hF")
t=t.replace("∃ n, n < K ∧ G = nsq n","∃ n, n < K ∧ (G = nsq n ∨ G = dsq n)").replace("∃ n, n < v 0 ∧ G = nsq n) (by gdd [sig_mem.ap2, fn_VK.app1, fn_nsq.app1]","∃ n, n < v 0 ∧ (G = nsq n ∨ G = dsq n)) (by gdd [sig_mem.ap2, fn_VK.app1, fn_nsq.app1, fn_dsq.app1]")
t=between(t,"  · rw [VK_succ, mem_cons, h G]","/-- **V is a list of valid sequents.** -/","""  · rw [VK_succ, mem_cons, mem_cons, h G]
    constructor
    · rintro (rfl | rfl | h | ⟨n, l, h⟩)
      exacts [.inr ⟨K, lt_succ_self K, .inl rfl⟩, .inr ⟨K, lt_succ_self K, .inr rfl⟩, .inl h, .inr ⟨n, l.trans (lt_succ_self K), h⟩]
    · rintro (g | ⟨n, l, g⟩)
      · exact .inr (.inr (.inl g))
      · rcases (lt_succ _ _).mp l with l | rfl
        exacts [.inr (.inr (.inr ⟨n, l, g⟩)), g.imp id .inl]
""")
t=t.replace("⟨n, -, rfl⟩","⟨n, -, rfl | rfl⟩").replace("ev_Sc (ev_cst ρ n), tru_Eq]⟩\nend","""ev_Sc (ev_cst ρ n), tru_Eq]⟩
  · refine ⟨_, mem_cons.mpr (.inl rfl), ?_⟩
    split_ifs with h
    · exact (tru_Lt (ev_cst ρ _) (ev_cst ρ _)).mpr (chi_one.mp h)
    · exact (tru_Nt (ev_cst ρ _) (ev_cst ρ _)).mpr fun c => h (chi_one.mpr c)
end""")
t=between(t,"/-!\n# WEAK","-/\n","""/-!
# WEAK BASE: the list V for the order of the canonical codes, as sequents of S + TI along codes, in every model of RCA₀

* `Tt`: terms in 0, S, +, ·, χ and variables, as a data type of Lean; `tc` is the code of such a term, `val E σ` its value. A clause is a list of equations and inequations.
* `cla`: five clauses with variables: congruence of χ, its values are 0 and 1, and ≺ is a linear order. `sat_chi`: they hold.
* **`VK K`**: these clauses, and for all p < K: "the constant p + 1 is S of the constant p" and, for p the pair of m and n, **the sequent `dsq p`: "m ≺ n" if the code m is before the code n, else "not m ≺ n"**. So V holds the true
  closed instances of ≺, not the rules by which codes are compared; that is a computable list. **`val_VK`**: it is a list of valid sequents.
""")
f.t=re.sub(r"\bvk_ex\b","vK_ex",t); f.w()

f=F('Snt')
f.t=f.t.replace("import LogicUnity.CrossRepo.RoadWeakBaseGfSen","import LogicUnity.CrossRepo.RoadWeakBaseGfSen")
f.r("def dfVn (h : DfF F) : Df fun 𝔐 _ v V => Vn (F 𝔐 v V) := .ap1 (P := fun _ _ x => NFV x) dNFV h","def dfKn (h : DfF F) : Df fun 𝔐 _ v V => Kn (F 𝔐 v V) := .ap1 (P := fun _ _ x => Cod x) dCod h")
f.r("dfTm, dfVn, dfFm","dfTm, dfKn, dfFm").r("∧ Vn (q5 x) ∧","∧ Kn (q5 x) ∧")
f.r("  | [] => .zero | l :: c => .cons (dcc l) (dkc c)\n","""  | [] => .zero | l :: c => .cons (dcc l) (dkc c)
def dfkLt {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => kLt (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ x y => cLt x y) dcLt h l
open Classical in
def dfchi {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => chi (F 𝔐 v V) (G 𝔐 v V) := by
  unfold chi; dfr [dfKn, dfkLt]
open Classical in
def dfdsq {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => dsq (F 𝔐 v V) := by
  unfold dsq; dfr [dfnd, dfchi]
""")
f.r("cons (nsq (pd x)) (R (pd x))","cons (nsq (pd x)) (cons (dsq (pd x)) (R (pd x)))").r("dfr [dkc cla, dfnd]","dfr [dkc cla, dfnd, dfdsq]")
t=f.t
t=between(t,"/-- **RCA₀ derives: if no sequence of notations","end\nend Logic","""/-- **RCA₀ derives: if no sequence of canonical codes descends, then S + TI along codes has no derivation of the empty sequent.** -/
theorem nd_tc_prv : Prv RCA (ndSent ⟹ tcSent) := prv_imp dNd dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc w) (val_VK K) ⟨d, h⟩
/-- The same from the gap embedding theorem of `RoadWeakBaseGfSen`. -/
theorem gf_tc_prv : Prv RCA (gfSent ⟹ tcSent) := prv_imp dGgf dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc (nd_of_gf w)) (val_VK K) ⟨d, h⟩
""")
t=t.replace("tiSent","tcSent")
t=between(t,"/-!\n# WEAK","-/\n","""/-!
# WEAK BASE: "S + TI along canonical codes has no derivation of the empty sequent" as a sentence of second-order arithmetic

S + TI along codes is the system of `RoadWeakBaseRacDrv`, with the list `VK K` of `RoadWeakBaseRacCla` as further axioms: ≺ is a linear order, the true closed instances of ≺ and its negation, and that the constant n + 1 is S of the constant n.
* **`tcSent`**: for all K, no d is a derivation from `VK K` with the end sequent 0. **`tru_tcSent`**: this is what it says in every model of RCA₀.
* **`nd_tc_prv`**, `gf_tc_prv`: RCA₀ derives **`ndSent ⟹ tcSent`** and `gfSent ⟹ tcSent`.

Made from `RoadWeakBaseRamSnt` by a script. Nothing here says how strong S + TI or RCA₀ is.
""")
f.t=t; f.w()
