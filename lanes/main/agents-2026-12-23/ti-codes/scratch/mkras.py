import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def load(m):
    s=open(L+'RoadWeakBaseRam%s.lean'%m).read()
    s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseRam','import RoadWeakBaseRas').replace('WeakBase.Ram','WeakBase.Ras').replace('RoadWeakBaseRam','RoadWeakBaseRas')
    s=re.sub(r'\bRam\.(?!np\b)','Ras.',s)
    s=re.sub(r'below φ\(1,0,0,0\)','(a sum of the comparator, `Vn`)',s)
    s=s.replace('in the namespace `Ram`','in the namespace `Ras`').replace('namespace\n`Ram`','namespace\n`Ras`').replace('**`s_of_phi`**','**`s_of_ht`**').replace('the notations of `RoadWeakBaseLopNot` ((a sum of the comparator, `Vn`))','the sums of `RoadWeakBaseRasSum`')
    return s
class F:
    def __init__(s,m): s.m=m; s.t=load(m)
    def r(s,a,b,n=1):
        assert s.t.count(a)==n,(s.m,a,s.t.count(a)); s.t=s.t.replace(a,b); return s
    def w(s): open('RoadWeakBaseRas%s.lean'%s.m,'w').write(s.t)
f=F('Trm')
f.r("import RoadWeakBaseRasSum","import RoadWeakBaseRasTab")
f.r("if Vn a ∧ Vn b ∧ vLt a b then 1 else 0","if Vn a ∧ Vn b ∧ vLt a b then 1 else if b = 0 then tab a + (1 + 1) else 0")
f.r("unfold chi; rdd [sig_vn.ap1, sig_vLt.ap2]","unfold chi; rdd [sig_vn.ap1, sig_vLt.ap2, fn_tab.app1]")
f.r("exacts [iff_of_true rfl h, iff_of_false one_ne.symm h]","exacts [iff_of_true rfl h, iff_of_false tt_ne h, iff_of_false one_ne.symm h]",1)
f.w()
for m in ['Fml','Drv']: F(m).w()
f=F('Tre'); f.r("theorem dO_ex :","attribute [local irreducible] vw vs vS tiJ one' vom in\ntheorem dO_ex :").r("unfold dOT one' vom one'; ddd","unfold dOT; ddd"); f.w()
f=F('Red'); f.r("NFV","Vn").r("theorem s_of_phi","theorem s_of_ht"); f.w()
def between(t,a,b,new=''):
    i=t.index(a); j=t.index(b,i); return t[:i]+new+t[j:]
f=F('Cla')
t=f.t
t="""import RoadWeakBaseRasRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen
"""+t[t.index("\n/-!"):]
t=between(t,"def tT (a b c r : Tt)","def nT (k j")
t=between(t,'/-- "If a is a notation, then c": two','end Tt\n',"""/-- The numeral, and the code of an expression as a closed term. -/
def numT : ℕ → Tt | 0 => .z | k + 1 => .s (numT k)
def ct : Pg → Tt
  | .a => cT (numT 0) .z | .n k => cT (numT 1) (numT k) | .s e => cT (numT 2) (ct e) | .p e => cT (numT 3) (ct e) | .c e q => cT (numT 4) (cT (ct e) (ct q)) | .h e => cT (numT 5) (ct e) | .t e => cT (numT 6) (ct e)
  | .l x1 x2 x3 x4 => cT (numT 7) (cT (ct x1) (cT (ct x2) (cT (ct x3) (ct x4)))) | .f j e => cT (numT 8) (cT (numT j) (ct e))
/-- t + 2, and the entry "the value of e at t" of the table: χ(the pair of the code of e and t, 0). It is this value + 2. -/
def up2 (t : Tt) : Tt := .s (.s t)
def en (e : Pg) (t : Tt) : Tt := .xc (cT (ct e) t) .z
/-- "The value of e at x is t", "… is not t"; x is the variable v 0. -/
def is (e : Pg) (t : Tt) : Li := eq (en e (v 0)) (up2 t)
def no (e : Pg) (t : Tt) : Li := ne (en e (v 0)) (up2 t)
/-- **The clauses for the values of the expression e**, for all x: what the value is, from the values of the parts. A call of the function number j is the value of the body `bd j` at the argument. -/
def cl : Pg → List (List Li)
  | .a => [[is .a (v 0)]]
  | .n k => [[is (.n k) (numT k)]]
  | .s e => [[no e (v 1), is (.s e) (.s (v 1))]]
  | .p e => [[no e z, is (.p e) z], [no e (.s (v 1)), is (.p e) (v 1)]]
  | .c e q => [[no e (v 1), no q (v 2), is (.c e q) (cT (v 1) (v 2))]]
  | .h e => [[no e z, is (.h e) z], [no e (cT (v 1) (v 2)), is (.h e) (v 1)], [no e (.s (nT (v 1) (v 2))), is (.h e) z]]
  | .t e => [[no e z, is (.t e) z], [no e (cT (v 1) (v 2)), is (.t e) (v 2)], [no e (.s (nT (v 1) (v 2))), is (.t e) z]]
  | .l x1 x2 x3 x4 => [[no x1 (v 1), no x2 (.s (.ad (v 1) (v 2))), no x3 (v 3), is (.l x1 x2 x3 x4) (v 3)], [no x1 (.ad (v 1) (v 2)), no x2 (v 1), no x4 (v 3), is (.l x1 x2 x3 x4) (v 3)]]
  | .f j e => [[no e (v 1), ne (en (bd j) (v 1)) (up2 (v 2)), is (.f j e) (v 2)]]
""")
t=between(t,"open Tt in\n/-- **The clauses for ≺.**","/-! ### Values -/","""open Tt in
/-- **The clauses for ≺**: the clauses for all expressions that occur in the bodies; "a ≺ b" is the value 1 of the function number 11 at the pair of a and b; congruence of χ; ≺ is irreflexive and transitive. -/
def cla : List (List Li) :=
  let T (s t : Tt) := en (bd 11) (cT s t)
  pgs.flatMap cl ++ [[ne (T (v 0) (v 1)) (up2 (.s z)), lt (v 0) (v 1)], [ne (T (v 0) (v 1)) (up2 z), nl (v 0) (v 1)], [eq (T (v 0) (.s (v 1))) (up2 (.s z)), eq (xc (v 0) (.s (v 1))) z],
    [ne (v 0) (v 1), ne (v 2) (v 3), eq (xc (v 0) (v 2)) (xc (v 1) (v 3))], [nl (v 0) (v 0)], [nl (v 0) (v 1), nl (v 1) (v 2), lt (v 0) (v 2)]]

""")
t=between(t,"@[simp] theorem val_tv","@[simp] theorem val_np")
t=between(t,"theorem all_wN","end\n/-- Eight values","""@[simp] theorem val_ad (s t : Tt) : (Tt.ad s t).val E σ = s.val E σ + t.val E σ := rfl
theorem val_numT (k : ℕ) : (numT k).val E σ = L k := by
  induction k with
  | zero => simp [numT, L]
  | succ k h => rw [numT, val_s, h]; simp [L]
theorem val_ct (e : Pg) : (ct e).val E σ = cd e := by induction e <;> simp_all [ct, cd, val_numT]
@[simp] theorem val_up (t : Tt) : (up2 t).val E σ = t.val E σ + (1 + 1) := add_assoc _ _ _
@[simp] theorem val_en (e : Pg) (t : Tt) : (en e t).val E σ = E (cons (cd e) (t.val E σ)) 0 := by simp [en, val_ct]
""")
t=between(t,"/-- Eight values. -/","/-! ### Codes -/","""/-! ### The clauses hold -/

/-- The entries of the table. -/
theorem chi_tab (p : 𝔐.N) : chi p 0 = tab p + (1 + 1) := by
  have h : ¬ (Vn p ∧ Vn (0 : 𝔐.N) ∧ vLt p 0) := fun h => by
    have := cC_zero_le p
    rw [cC_swap, show cC p 0 = .lt from h.2.2] at this; exact this rfl
  rw [chi, if_neg h, if_pos rfl]
theorem chi_en {e : Pg} (h : e ∈ pgs) (x : 𝔐.N) : chi (cons (cd e) x) 0 = evl Fs x e + (1 + 1) := by rw [chi_tab, tab_cd h]
theorem sub_sub {e q : Pg} (h : e ∈ Pg.sub q) : ∀ {r}, r ∈ Pg.sub e → r ∈ Pg.sub q := by
  intro r hr
  induction q <;> rcases List.mem_cons.mp (show e ∈ _ :: _ from h) with rfl | k <;> first | exact hr | (simp only [Pg.sub, List.mem_cons, List.mem_append, List.not_mem_nil] at k ⊢) <;> tauto
theorem pgs_sub {e r : Pg} (h : e ∈ pgs) (hr : r ∈ Pg.sub e) : r ∈ pgs := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h; exact List.mem_flatMap.mpr ⟨j, hj, sub_sub h hr⟩
/-- Only the functions with numbers below 12 are called. -/
def Pg.jok : Pg → Bool | .f j _ => decide (j < 12) | _ => true
set_option maxRecDepth 100000 in
theorem jok_pgs : ∀ e ∈ pgs, Pg.jok e = true := List.all_eq_true.mp (by decide)
theorem two_inj {a b : 𝔐.N} : a + (1 + 1) = b + (1 + 1) ↔ a = b := add_left_inj _
theorem lt_succ_add (a b : 𝔐.N) : a < a + b + 1 := (le_self_add : a ≤ a + b).trans_lt (lt_succ_self _)
theorem np_fst (k j : 𝔐.N) : hd (Ram.np k j + 1) = 0 ∧ tl (Ram.np k j + 1) = 0 := by
  have h : ¬ ∃ x y, Ram.np k j = pair x y := fun ⟨x, y, h⟩ => Ram.np_not x y k j h.symm
  rw [hd, tl, pd_succ, fst_none h, snd_none h]; exact ⟨rfl, rfl⟩
/-- **The clauses for the table hold.** -/
theorem sat_cl {e : Pg} (h : e ∈ pgs) (σ : ℕ → 𝔐.N) : ∀ c ∈ Tt.cl e, Ch' chi σ c := by
  have m {r : Pg} (hr : r ∈ Pg.sub e) := chi_en (pgs_sub h hr) (σ 0)
  have me := chi_en h (σ 0)
  cases e with
  | a => simp [Tt.cl, Tt.is, me, evl]
  | n k => simp [Tt.cl, Tt.is, me, evl, val_numT]
  | s e => simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, add_left_inj]; tauto
  | p e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, pd_zero], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, pd_succ]⟩
  | c e q =>
    simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_co, me, m (r := e) (by simp [Pg.sub, mem_sub]), m (r := q) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    by_cases a : evl Fs (σ 0) e = σ 1
    · by_cases b : evl Fs (σ 0) q = σ 2; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  | h e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, val_co, val_np, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h]; exact le_antisymm (hd_le 0) _root_.zero_le, or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, hd_cons], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, (np_fst _ _).1]⟩
  | t e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, val_co, val_np, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h]; exact le_antisymm (tl_le 0) _root_.zero_le, or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, tl_cons], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, (np_fst _ _).2]⟩
  | l x1 x2 x3 x4 =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_ad, me, m (r := x1) (by simp [Pg.sub, mem_sub]), m (r := x2) (by simp [Pg.sub, mem_sub]), m (r := x3) (by simp [Pg.sub, mem_sub]), m (r := x4) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    refine ⟨or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => or_iff_not_imp_left.mpr fun i => ?_, or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => or_iff_not_imp_left.mpr fun i => ?_⟩
    · rw [not_not.mp h, not_not.mp k, if_pos (lt_succ_add _ _), not_not.mp i]
    · rw [not_not.mp h, not_not.mp k, if_neg (not_lt.mpr le_self_add), not_not.mp i]
  | f j e =>
    have hj : j < 12 := of_decide_eq_true (jok_pgs _ h)
    simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, me, m (r := e) (by simp [Pg.sub, mem_sub]), chi_en (bd_mem hj), ← fs_bd, evl, ne_eq, two_inj, or_false]
    by_cases a : evl Fs (σ 0) e = σ 1
    · rw [a]; by_cases b : Fs j (σ 1) = σ 2; exacts [.inr (.inr b), .inr (.inl b)]
    · exact .inl a
theorem chi_lt (x y : 𝔐.N) : chi (cons (cd (bd 11)) (cons x y)) 0 = ind (Vn x ∧ Vn y ∧ vLt x y) + (1 + 1) := by rw [chi_tab, tab_lt]
/-- **χ satisfies the clauses.** -/
theorem sat_chi : Sat (chi : 𝔐.N → 𝔐.N → 𝔐.N) := by
  unfold Sat cla
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨fun c hc σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc; exact sat_cl he σ c hc
  · simp only [ch_cons, ch_nil, or_false, lh_ne, lh_lt, val_en, val_up, val_co, val_v, val_s, val_z, chi_lt, ne_eq, two_inj, _root_.zero_add, ind_one, chi_one]; tauto
  · simp only [ch_cons, ch_nil, or_false, lh_ne, lh_nl, val_en, val_up, val_co, val_v, val_z, chi_lt, ne_eq, two_inj, chi_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1) ∧ vLt (σ 0) (σ 1)
    · exact .inl (by rw [ind, if_pos h]; exact one_ne)
    · exact .inr h
  · simp only [ch_cons, ch_nil, or_false, lh_eq, val_en, val_up, val_co, val_v, val_s, val_z, val_ch, chi_lt, two_inj, _root_.zero_add, ind_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1 + 1) ∧ vLt (σ 0) (σ 1 + 1)
    · exact .inl h
    · exact .inr (by rw [chi, if_neg h, if_neg (succ_ne_zero _)])
  · simp only [ch_cons, ch_nil, or_false, lh_eq, lh_ne, val_v, val_ch]
    by_cases a : σ 0 = σ 1
    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  · simp only [ch_cons, ch_nil, or_false, lh_nl, val_v, ne_eq, chi_one]; exact fun h => vLt_irr h.2.2
  · simp only [ch_cons, ch_nil, or_false, lh_nl, lh_lt, val_v, ne_eq, chi_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1) ∧ vLt (σ 0) (σ 1)
    · by_cases k : Vn (σ 1) ∧ Vn (σ 2) ∧ vLt (σ 1) (σ 2)
      · exact .inr (.inr ⟨h.1, k.2.1, vLt_tr h.2.2 k.2.2⟩)
      · exact .inr (.inl k)
    · exact .inl h

""")
t=re.sub(r"\bvk_ex\b","vK_ex",t)
t=between(t,"/-!\n# WEAK","-/\n","""/-!
# WEAK BASE: the list V of the clauses for the order of the sums, as sequents of S + TI, in every model of RCA₀

* `Tt`: terms in 0, S, +, ·, χ and variables, as a data type of Lean; `tc` is the code of such a term, `val E σ` its value. A clause is a list of equations and inequations.
* **`cla`**: the finite list of the clauses. `cl e` says, for all x, what the value of the expression e of `RoadWeakBaseRasTab` at x is, from the values of its parts; the value + 2 is χ(⟨e, x⟩, 0). Then: x ≺ y is the value 1 of the function number 11.
  So the clauses are the recursion equations of the comparator, with variables; they are not a list of single instances. **`sat_chi`**: they hold.
* **`VK K`**: the code of the list of these clauses, and of "the constant n + 1 is S of the constant n" for n < K. **`val_VK`**: it is a list of valid sequents.
""")
t=t.replace('set_option autoImplicit false','open Pg (evl bd mem_sub)\nset_option autoImplicit false',1)
f.t=t; f.w()

f=F('Snt')
f.t=f.t.replace("import LogicUnity.CrossRepo.RoadWeakBaseGfSen","import LogicUnity.CrossRepo.RoadWeakBaseGfSen")
f.r("/-! ### Labels, nodes, operations on terms and formulas -/",'''/-! ### Sums -/

open Classical in
def dBelow : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Below (v 0 : 𝔐.N) (v 1) := by unfold Below ex; dfr [DfO.app2 dcN]
open Classical in
def dNF : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NF (v 0 : 𝔐.N) :=
  .rec1 (fun _ _ R x => x = 0 ∨ x = om (ex x) (co x) (re x) ∧ R (ex x) ∧ R (re x) ∧ Below (ex x) (re x)) (by dfr [DfF.om, DfF.ex', DfF.co, DfF.re, Df.ap2 dBelow]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nf) (fun _ _ x => nf_iff) fun _ _ R R' x h => by
    by_cases e : x = 0
    · simp [e]
    · rw [h _ (ex_lt e), h _ (re_lt e)]
open Classical in
def dGo : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Go (v 0 : 𝔐.N) :=
  .rec1 (fun _ _ R x => x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ R (tl x)) (by unfold tm op xp; dfr [Df.ap1 dNF, DfO.app2 dST]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_go) (fun _ _ x => go_iff) fun _ _ R R' x h => by
    by_cases e : x = 0
    · simp [e]
    · rw [h _ (tl_lt e)]
/-- `HP` and `HS` as one relation: HP i u for the pair of 0 and i, HS i u for the pair of 1 and i. -/
def HH {𝔐 : Model.{0}} [RCA0 𝔐] (q u : 𝔐.N) : Prop := (fst q = 0 ∧ HP (snd q) u) ∨ (fst q ≠ 0 ∧ HS (snd q) u)
theorem hh0 {𝔐 : Model.{0}} [RCA0 𝔐] {i u : 𝔐.N} : HH (pair 0 i) u ↔ HP i u := by simp [HH]
theorem hh1 {𝔐 : Model.{0}} [RCA0 𝔐] {i u : 𝔐.N} : HH (pair 1 i) u ↔ HS i u := by simp [HH, one_ne]
def dHH : Df (n := 2) (k := 0) fun 𝔐 _ v _ => HH (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun _ _ R q u => (fst q = 0 ∧ (u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ snd q ≤ hd u ∧ R (pair 0 (hd u)) (t1 u) ∧ R (pair 0 (hd u)) (t2 u) ∧ R (pair 1 (hd u)) (t3 u) ∧ Go (t3 u))) ∨
      (fst q ≠ 0 ∧ (u = 0 ∨ op u ≠ 0 ∧ R (pair 0 (snd q)) (ato u) ∧ R (pair 1 (snd q)) (tl u)))) (by unfold mv ato op t1 t2 t3; dfr [Df.ap1 dGo])
    (fun _ _ _ u => u) (fun _ _ => .var 1) (fun _ _ => by unfold HH; rdd [(hp_ex.choose_spec.choose_spec.1).ap2, (hp_ex.choose_spec.choose_spec.2.1).ap2]) (fun _ _ q u => by
      simp only [hh0, hh1]; rw [HH, hp_iff (u := u), hs_iff (s := u)]) fun _ _ R R' q u h => by
    by_cases e : u = 0
    · simp [e]
    · rw [h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
/-- **"x is a sum."** -/
def dVn : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Vn (v 0 : 𝔐.N) :=
  (Df.and (dHH.ap2 (P := fun _ _ q u => HH q u) (.pair .one .zero) (.var 0)) (dGo.ap1 (.var 0))).cast fun _ _ _ _ => by rw [hh1, Vn]

/-! ### Labels, nodes, operations on terms and formulas -/''')
f.r("def dfVn (h : DfF F) : Df fun 𝔐 _ v V => Vn (F 𝔐 v V) := .ap1 (P := fun _ _ x => NFV x) dNFV h","def dfVn (h : DfF F) : Df fun 𝔐 _ v V => Vn (F 𝔐 v V) := .ap1 (P := fun _ _ x => Vn x) dVn h")
t=f.t
t=between(t,"/-- **RCA₀ derives: if no sequence of notations","end\nend Logic","""/-- **RCA₀ derives: if no sequence of canonical codes descends, then S + TI along codes has no derivation of the empty sequent.** -/
theorem nd_tc_prv : Prv RCA (ndSent ⟹ tcSent) := prv_imp dNd dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc w) (val_VK K) ⟨d, h⟩
/-- The same from the theorem of Kruskal for the terms over c, g, f, `gfSent` of `RoadWeakBaseGfSen` (no gap condition). -/
theorem gf_tc_prv : Prv RCA (gfSent ⟹ tcSent) := prv_imp dGgf dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc (nd_of_gf w)) (val_VK K) ⟨d, h⟩
""")
t=t.replace("tiSent","tcSent")
t=between(t,"/-!\n# WEAK","-/\n","""/-!
# WEAK BASE: "S + TI along canonical codes has no derivation of the empty sequent" as a sentence of second-order arithmetic

S + TI along codes is the system of `RoadWeakBaseRasDrv`, with the list `VK K` of `RoadWeakBaseRasCla` as further axioms: the clauses that define ≺, and that the constant n + 1 is S of the constant n.
* **`tcSent`**: for all K, no d is a derivation from `VK K` with the end sequent 0. **`tru_tcSent`**: this is what it says in every model of RCA₀.
* **`nd_tc_prv`**, `gf_tc_prv`: RCA₀ derives **`ndSent ⟹ tcSent`** and `gfSent ⟹ tcSent`.

Made from `RoadWeakBaseRamSnt` by a script. Nothing here says how strong S + TI or RCA₀ is.
""")
f.t=t; f.w()
for m in ['Dv','HilFm']: F(m).w()
GE="theorem of Kruskal for the terms over c, g, f, `gfSent` of `RoadWeakBaseGfSen` (no gap condition)"
f=F('HilDrv'); f.t=f.t.replace("the 48 clauses `cla`","the clauses `cla`").replace("every notation N below φ(1,0,0,0)","every sum N of the comparator").replace("below each notation < φ(1,0,0,0)","up to each sum of the comparator of the canonical codes"); f.w()
f=F('HilSen'); t=f.t
t=t.replace("NFV","Vn").replace("s_of_phi","s_of_ht").replace("utSent","ucSent").replace("tiSent","tcSent").replace("ti_ut_prv","tc_uc_prv").replace("nd_ut_prv","nd_uc_prv").replace("gf_ut_prv","gf_uc_prv").replace("ut_of_phi","uc_of_ht").replace("gap embedding theorem of `RoadWeakBaseGfSen`",GE)
t=between(t,"/-- **RCA₀ derives: if no sequence of notations","/-- **RCA₀ derives: if no sequence of canonical")
t=t.replace("uc_of_ht (phi_nd_cod w)","uc_of_ht (no_desc w)").replace("uc_of_ht (phi_nd_cod (nd_of_gf w))","uc_of_ht (no_desc (nd_of_gf w))")
t=t.replace("`phi_ut_prv`, ","").replace("`phiSent ⟹ ucSent`, ","")
t=t.replace("uc_of_ht ((tru_phiSent _).mp phiSent_nat.1)","uc_of_ht (no_desc ((tru_ndSent _).mp lsrcSent_nat.2))").replace("s_of_ht ((tru_phiSent _).mp phiSent_nat.1)","s_of_ht (no_desc ((tru_ndSent _).mp lsrcSent_nat.2))")
t=t.replace("(p3 (p3 0 0 0) 0 0)","vom").replace("unfold tiA tix prg p3 tv;","unfold tiA tix prg vom sg tm mv;").replace("vn_p3zz (vn_p3zz vn_zero)","vn_vom")
t=t.replace("up to φ(1,0,0) = Γ₀ for","up to the sum `vom` (one atom, above all finite sums) for").replace("up to φ(1,0,0) has","up to the sum `vom` has").replace("(up to φ(1,0,0), for","(up to the sum `vom`, for")
t=t.replace("/-- With ∀X 0 ∈ X for A the node","""/-- **For each canonical code c, transfinite induction up to c, as the sum `cx c`, is an axiom**, for each formula A(x); c is any code of the model, not only a standard one. -/
theorem hder_cx {𝔐 : Model.{0}} [RCA0 𝔐] {A : 𝔐.N} (h : Hf 1 0 A) (c : 𝔐.N) : HDer (hAx (L 18) A (cx c) 0) ∧ fml (hAx (L 18) A (cx c) 0) = tix A (cx c) := ⟨hder_ti.1.mpr ⟨h, vn_cx c⟩, hder_ti.2⟩
/-- With ∀X 0 ∈ X for A the node""",1)
open('RoadWeakBaseRasHilSen.lean','w').write(t)
import os
FIX={
'Trm':[("Its value is 1 if the values of s and t are notations and the first is smaller, else 0 (`chi`, `mk_C`, `chi_one`).","Its value is 1 exactly if the values of s and t are sums of the comparator (`Vn`) and the first is before the second (`chi`, `mk_C`, `chi_one`); else it is 0, or, for t = 0, the entry of the table `tab` of `RoadWeakBaseRasTab` + 2. The table is there so that\nfinitely many clauses can define ≺."),
 ("/-- **1 if a and b are notations and a is smaller than b, else 0.** -/","/-- **1 if a and b are sums and a is before b**; else, for b = 0, the entry of the table at a, + 2; else 0. -/")],
'Drv':[("namespace `Ram`","namespace `Ras`"),("N is any notation (a sum of the comparator, `Vn`)** (`Vn N`)","N is any sum of the comparator** (`Vn N`)"),("for each notation N (a sum of the comparator, `Vn`)**","for each sum N of the comparator (`Vn N`)**"),
 ("  (the recursion clauses of the comparison) and on the constants; none are fixed here.","  (the recursion clauses of the comparison) and on the constants; they are in `RoadWeakBaseRasCla`.")],
'Red':[("If no sequence of the notations (a sum of the comparator, `Vn`) descends","If no sequence of the sums descends")],
'Snt':[('"S + TI along canonical codes has no derivation','"S + TI along the sums of the comparator of the canonical codes has no derivation'),("S + TI along codes is the system of","This S + TI is the system of"),
 ("the clauses that define ≺, and that the constant n + 1 is S of the constant n.","the clauses that define ≺, and that the constant n + 1 is S of the constant n. Transfinite induction goes up to each fixed sum N.\nEach canonical code c is such a sum, `cx c`, and each sum has a canonical code, with the same order (`cx_lt`, `cLt_sh` of `RoadWeakBaseRasSum`); these are facts of each model of RCA₀, not derivations inside S + TI. That the clauses determine ≺: `RoadWeakBaseRasUni`."),
 ("then S + TI along codes has no","then this S + TI has no")],
'HilSen':[("transfinite induction (a sum of the comparator, `Vn`) does not","transfinite induction up to each sum of the comparator of the canonical codes does not"),("for each notation N (a sum of the comparator, `Vn`)**","for each sum N of the comparator (`Vn`)**")],
'HilDrv':[("every notation N (a sum of the comparator, `Vn`)**","every sum N of the comparator (`Vn`)**")],
}
for m,l in FIX.items():
    p='RoadWeakBaseRas%s.lean'%m; t=open(p).read()
    for a,b in l:
        assert t.count(a)==1,(m,a,t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
f=F('Emb'); f.w()
