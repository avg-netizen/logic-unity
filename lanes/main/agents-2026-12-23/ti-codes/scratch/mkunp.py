# RoadWeakBaseUnpTc{Pi,Code,Thy,Ord,Main,Each} from D's RoadWeakBaseUnpTi*
import re,sys
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def load(m):
    s=open(L+'RoadWeakBaseUnpTi%s.lean'%m).read()
    s=re.sub(r'import LogicUnity\.CrossRepo\.RoadWeakBase(Ram|UnpTi)',lambda k:'import RoadWeakBase'+{'Ram':'Ras','UnpTi':'UnpTc'}[k[1]],s)
    s=s.replace('RoadWeakBaseRam','RoadWeakBaseRas').replace('RoadWeakBaseUnpTi','RoadWeakBaseUnpTc').replace('WeakBase.Ram','WeakBase.Ras')
    s=re.sub(r'\bRam\.(?!np\b)','Ras.',s)
    for a,b in [('ti_pi1_prv','tc_pi1_prv'),('tiPi1','tcPi1'),('tiSent','tcSent'),('_ti_prv','_tc_prv'),('TIx','TCx'),('condTI','condTC'),('tix_ti','tcx_tc'),('tix_','tcx_'),('_tix','_tcx'),('pNFV','pVn'),('NFV','Vn')]: s=s.replace(a,b)
    for a,b in [('notations below φ(1,0,0,0) and x ≺ y','sums of the comparator and x ≺ y'),('along each notation below φ(1,0,0,0)','up to each sum of the comparator'),('along each fixed notation below φ(1,0,0,0)','up to each fixed sum of the comparator'),
      ('is a notation in every model','is a sum in every model'),('a notation in normal form below φ(1,0,0,0)','a sum of the comparator (`Vn`)'),('x and y are notations and x ≺ y','x and y are sums of the comparator and x ≺ y'),('a fixed notation is','a fixed sum is'),
      ('for each fixed notation N below φ(1,0,0,0)','for each fixed sum N of the comparator'),('A notation of ℕ','A sum of ℕ'),('contains a notation below N','contains a sum below N'),('each fixed part of the notations','each fixed part of the sums'),('the notations below N','the sums below N')]: s=s.replace(a,b)
    return s
class F:
    def __init__(s,m): s.m=m; s.t=load(m)
    def r(s,a,b,n=1):
        assert s.t.count(a)==n,(s.m,a,s.t.count(a)); s.t=s.t.replace(a,b); return s
    def cut(s,a,b,new):
        i=s.t.index(a); j=s.t.index(b,i); s.t=s.t[:i]+new+s.t[j:]; return s
    def w(s): open('RoadWeakBaseUnpTc%s.lean'%s.m,'w').write(s.t)
f=F('Pi')
f.r("import LogicUnity.CrossRepo.RoadWeakBasePitSen","import LogicUnity.CrossRepo.RoadWeakBasePitSen\nimport LogicUnity.CrossRepo.RoadWeakBaseExactDec")
f.cut("section\nvariable {n k : ℕ} {F G","/-- The terms: a constant",'''/-- "x is a normal form", "x is a sorted sum". -/
def pNF : Fnf.Pf (n := 1) (k := 0) fun 𝔐 _ v _ => NF (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => x = 0 ∨ x = WeakBase.om (WeakBase.ex x) (WeakBase.co x) (WeakBase.re x) ∧ R (WeakBase.ex x) ∧ R (WeakBase.re x) ∧ Below (WeakBase.ex x) (WeakBase.re x))
    (by unfold Below; pfr [Feq.Dec.afOm, Feq.Dec.afEx, Feq.Dec.afCo, Feq.Dec.afRe, PfO.app2 Feq.Dec.dcN]) (fun _ _ => sig_nf) (fun _ _ _ => nf_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (ex_lt e), h _ (re_lt e)]
def pGo : Fnf.Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Go (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ R (tl x))
    (by pfr [pNF.ap1 (P := fun _ _ x => NF x), PfO.app2 Feq.Dec.dST]) (fun _ _ => sig_go) (fun _ _ _ => go_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (tl_lt e)]
/-- `HP` and `HS` as one relation; the first argument is a pair. -/
def HB {𝔐 : Model.{0}} [RCA0 𝔐] (p x : 𝔐.N) : Prop := (hd p = 0 ∧ HP (tl p) x) ∨ (hd p ≠ 0 ∧ HS (tl p) x)
section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i x p : 𝔐.N}
theorem hb0 : HB (cons 0 i) x ↔ HP i x := by simp [HB]
theorem hb1 : HB (cons 1 i) x ↔ HS i x := by simp [HB, one_ne]
theorem hb_iff (p x : 𝔐.N) : HB p x ↔ (hd p = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ tl p ≤ hd x ∧ HB (cons 0 (hd x)) (t1 x) ∧ HB (cons 0 (hd x)) (t2 x) ∧ HB (cons 1 (hd x)) (t3 x) ∧ Go (t3 x))) ∨
    (hd p ≠ 0 ∧ (x = 0 ∨ op x ≠ 0 ∧ HB (cons 0 (tl p)) (ato x) ∧ HB (cons 1 (tl p)) (tl x))) := by
  simp only [hb0, hb1]; rw [← hp_iff, ← hs_iff]; rfl
end
def pHB : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => HB (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R p x => (hd p = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ tl p ≤ hd x ∧ R (cons 0 (hd x)) (t1 x) ∧ R (cons 0 (hd x)) (t2 x) ∧ R (cons 1 (hd x)) (t3 x) ∧ Go (t3 x))) ∨
      (hd p ≠ 0 ∧ (x = 0 ∨ op x ≠ 0 ∧ R (cons 0 (tl p)) (ato x) ∧ R (cons 1 (tl p)) (tl x))))
    (by pfr [pGo.ap1 (P := fun _ _ x => Go x)]) (fun _ _ _ x => x) (fun _ _ p x => cons 1 (tl p + x)) (.var 1) (by pfr) (fun _ _ => by unfold HB; rdd [sig_hp.ap2, sig_hs.ap2, Fn.pd]) (fun _ _ => hb_iff)
    fun 𝔐 _ R R' p x h => by
      by_cases e : x = 0
      · simp [e]
      have m {t i : 𝔐.N} (a : t ≤ 1) (b : i ≤ tl p + x) : cons t i ≤ cons 1 (tl p + x) := cons_mono a b
      have k {y : 𝔐.N} (l : y < x) : y ≤ cons 1 (tl p + x) := (l.le.trans le_add_self).trans (by simpa using tl_le (cons 1 (tl p + x)))
      have a := (hd_le x).trans (le_add_self : x ≤ tl p + x)
      have b := (le_self_add : tl p ≤ tl p + x)
      rw [h _ _ (t1_lt e) (m zero_le a) (k (t1_lt e)), h _ _ (t2_lt e) (m zero_le a) (k (t2_lt e)), h _ _ (t3_lt e) (m le_rfl a) (k (t3_lt e)), h _ _ (ato_lt e) (m zero_le b) (k (ato_lt e)), h _ _ (tl_lt e) (m le_rfl b) (k (tl_lt e))]
/-- **"x is a sum of the comparator."** -/
def pVn : Fnf.Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Vn (v 0 : 𝔐.N) :=
  (Fnf.Pf.and (pHB.ap2 (P := fun _ _ p x => HB p x) (.cons .one .zero) (.var 0)) (pGo.ap1 (P := fun _ _ x => Go x) (.var 0))).cast fun _ _ _ _ => and_congr_left' hb1
def pvLt : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => vLt (v 0 : 𝔐.N) (v 1) := by unfold vLt; pfr [PfO.app2 Feq.Dec.dcC]
/-- **"x and y are sums and x is before y."** -/
def pLt : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => chi (v 0 : 𝔐.N) (v 1) = 1 :=
  (Fnf.Pf.and (pVn.ap1 (P := fun _ _ x => Vn x) (.var 0)) (.and (pVn.ap1 (P := fun _ _ x => Vn x) (.var 1)) pvLt)).cast fun _ _ _ _ => chi_one.symm
''')
f.t=f.t.replace("* `pcV`, `pvLt`, `pVn`, **`pLt`**: the comparison of the notations below φ(1,0,0,0), \"x is a notation\", \"x ≺ y\",","* `pNF`, `pGo`, `pHB`, **`pVn`**, **`pLt`**: \"x is a sum of the comparator\", \"x and y are such sums and x is before y\",")
f.r("fun _ _ x => Vn x) h\nend","fun _ _ x => Vn x) h\nend")
f.w()
f=F('Code'); f.w()
f=F('Thy')
f.r("import LogicUnity.CrossRepo.RoadWeakBaseLopStd\n","import RoadWeakBaseRasUni\n")
f.cut("    have w : WellFounded fun x y","    intro x _\n","    have w := wf_std\n")
f.r("(sat_cl _).trans (forall_congr'","(Syn.sat_cl _).trans (forall_congr'")
f.r("/-- **All axioms are true on ℕ.** -/",'''/-- On ℕ the order of the sums is well-founded, because no sequence of canonical codes descends there (`lsrcSent_nat`). -/
theorem wf_std : WellFounded fun x y : standard.N => chi x y = 1 := by
  have h := no_desc ((Uni.tru_ndSent _).mp Uni.lsrcSent_nat.2)
  haveI : IsStrictOrder standard.N fun x y => chi x y = 1 := { irrefl := fun x h => vLt_irr (chi_one.mp h).2.2, trans := fun x y z h k => chi_one.mpr ⟨(chi_one.mp h).1, (chi_one.mp k).2.1, vLt_tr (chi_one.mp h).2.2 (chi_one.mp k).2.2⟩ }
  refine (RelEmbedding.wellFounded_iff_isEmpty (r := fun x y : standard.N => chi x y = 1)).mpr ⟨fun g => h ?_⟩
  have F : IsFun (𝔐 := standard) {p | ∃ n, p = RCA0.pair n (g n)} := ⟨trivial, fun n => ⟨g n, n, rfl⟩, fun x y z ⟨n, a⟩ ⟨m, b⟩ => by
    obtain ⟨rfl, rfl⟩ := pair_inj a; obtain ⟨rfl, rfl⟩ := pair_inj b; rfl⟩
  have v (n : standard.N) : F.val n = g n := F.val_eq.mpr ⟨n, rfl⟩
  have d (n : ℕ) : chi (𝔐 := standard) (g (n + 1)) (g n) = 1 := g.map_rel_iff.mpr (Nat.lt_succ_self n)
  exact ⟨_, F, fun n => by rw [v]; exact (chi_one.mp (d n)).2.1, fun n => by rw [v, v]; exact (chi_one.mp (d n)).2.2⟩
/-- **All axioms are true on ℕ.** -/''')
f.cut("  | (.xc s t, _) => .mem (pr (tmT s) (tmT t)) 0"," | (.v i, t) =>","  | (.xc s t, r) => .mem (pr (pr (tmT s) (tmT t)) (tmT r)) 0")
f.cut("/-- The literal is an equation or inequation without χ","theorem good_ne",'''/-- The literal is an equation or inequation without χ, or χ(s,t) = r, χ(s,t) ≠ r without χ in s, t, r. -/
def good : Tt.Li → Bool
  | (_, .xc s t, r) => pure s && pure t && pure r | (_, s, t) => pure s && pure t
''')
f.r("a set G of codes of pairs that satisfies the clauses for ≺ contains (x, y) whenever `lam` holds for x, y. This is the uniqueness `sat_unique` of `RoadWeakBaseRasCla`","the graph G of a function of two arguments that satisfies the clauses for ≺ contains ((x, y), 1) whenever `lam` holds for x, y. This is `sat_iff_lt` of `RoadWeakBaseRasUni`")
f.r("**`tcx_nat`**: all axioms are true on ℕ with all sets.","**`tcx_nat`**: all axioms are true on ℕ with all sets; for this the order is well-founded on ℕ (`wf_std`), because no sequence of canonical codes descends there.")
f.cut("/-- The clauses without the first two","/-- **A set of pairs",'''/-- The clauses without the congruence of χ, which follows if χ is a function. -/
def cla2 : List (List Tt.Li) := cla.filter fun c => c.all good
theorem cla2_good : ∀ c ∈ cla2, ∀ l ∈ c, good l = true := fun _ h => List.all_eq_true.mp (List.mem_filter.mp h).2
deriving instance DecidableEq for Tt
/-- The congruence. -/
def cgr : List Tt.Li := [Tt.ne (.v 0) (.v 1), Tt.ne (.v 2) (.v 3), Tt.eq (.xc (.v 0) (.v 2)) (.xc (.v 1) (.v 3))]
theorem cla_or : ∀ c ∈ cla, c.all good = true ∨ c = cgr := by decide +kernel
/-- The value of G at (x, y) exists; it is unique. -/
def tot : Fml Syn.Tm 0 1 := .all (.all (.ex (.mem (pr (pr (.var 2) (.var 1)) (.var 0)) 0)))
def fnc : Fml Syn.Tm 0 1 := .all (.all (.all (.all (.mem (pr (pr (.var 3) (.var 2)) (.var 1)) 0 ⟹ .mem (pr (pr (.var 3) (.var 2)) (.var 0)) 0 ⟹ .var 1 ≐ .var 0))))
/-- ((x, y), 1) ∈ G whenever x ≺ y. -/
def concl : Fml Syn.Tm 0 1 := .all (.all (la (.var 0) (.var 1) ⟹ .mem (pr (pr (.var 0) (.var 1)) .one) 0))
def ccl (k : List (List Tt.Li)) : Fml Syn.Tm 0 1 := k.foldr (fun c ψ => (cls c).clN ⟹ ψ) concl
''')
f.cut("/-- **A set of pairs","section\nvariable",'''/-- **The graph G of a function of two arguments that satisfies the clauses contains ((x, y), 1) for all x ≺ y.** -/
def Uq : Sentence := (tot ⟹ fnc ⟹ ccl cla2).allS
''')
f.cut("/-- The characteristic function of G. -/","def sg (v",'''/-- The function with the graph G. -/
noncomputable def chG (G : Set 𝔐.N) (x y : 𝔐.N) : 𝔐.N := if h : ∃ z, RCA0.pair (RCA0.pair x y) z ∈ G then h.choose else 0
/-- G is the graph of a function of two arguments. -/
def Gr (G : Set 𝔐.N) : Prop := (∀ x y, ∃ z, RCA0.pair (RCA0.pair x y) z ∈ G) ∧ ∀ x y z z', RCA0.pair (RCA0.pair x y) z ∈ G → RCA0.pair (RCA0.pair x y) z' ∈ G → z = z'
theorem chG_eq {G : Set 𝔐.N} (h : Gr G) {x y z : 𝔐.N} : chG G x y = z ↔ RCA0.pair (RCA0.pair x y) z ∈ G := by
  have e := h.1 x y
  rw [chG, dif_pos e]
  exact ⟨fun k => k ▸ e.choose_spec, fun k => h.2 _ _ _ _ e.choose_spec k⟩
''')
f.r("theorem sat_atm (V : Fin 1 → 𝔐.sets)","theorem sat_atm (V : Fin 1 → 𝔐.sets) (H : Gr (V 0).1)")
f.cut("    match t, g with\n    | .s .z, g =>\n      simp only [good, Bool.and_eq_true] at g\n      refine Iff.trans ?_","  | v i => exact E",'''    simp only [good, Bool.and_eq_true] at g
    refine Iff.trans ?_ (chG_eq H (z := t.val (chG (V 0).1) (sg v))).symm
    rw [← val_tmT _ v _ g.1.1, ← val_tmT _ v _ g.1.2, ← val_tmT _ v _ g.2]; exact Iff.rfl
''')
f.r("theorem sat_cls (V : Fin 1 → 𝔐.sets)","theorem sat_cls (V : Fin 1 → 𝔐.sets) (H : Gr (V 0).1)")
f.r("(sat_cls V v c fun l h","(sat_cls V H v c fun l h").r("have := sat_atm V v b","have := sat_atm V H v b")
f.r("theorem sat_ccl (V : Fin 1 → 𝔐.sets)","theorem sat_ccl (V : Fin 1 → 𝔐.sets) (H : Gr (V 0).1)")
f.r("rw [sat_ccl V k fun","rw [sat_ccl V H k fun").r("=> sat_cls V v c (g","=> sat_cls V H v c (g")
f.r('''      match t, g with
      | .s .z, g => simp only [good, Bool.and_eq_true] at g; exact ⟨congrArg₂ E (T _ g.1) (T _ g.2), rfl⟩''','''      simp only [good, Bool.and_eq_true] at g; exact ⟨congrArg₂ E (T _ g.1.1) (T _ g.1.2), T _ g.2⟩''')
f.cut("  refine fun G => (sat_ccl _ cla2","/-- **The code of a pair determines",'''  refine fun G => sat_imp.mpr fun t => sat_imp.mpr fun f => ?_
  have H : Gr G.1 := ⟨fun x y => sat_ex.mp (t x y), fun x y z z' a b => sat_imp.mp (sat_imp.mp (f x y z z') a) b⟩
  refine (sat_ccl _ H cla2 cla2_good).mpr fun h => ?_
  have hE : Fn fun v : Fin 2 → 𝔐.N => chG G.1 (v 0) (v 1) :=
    ⟨(Sig0.mem (𝔐 := 𝔐) G.2 (.pair (.pair (.var 1) (.var 2)) (.var 0))).of_iff fun _ => eq_comm.trans (chG_eq H)⟩
  have S : Sat (𝔐 := 𝔐) (chG G.1) := by
    intro c hc σ
    rcases cla_or c hc with g | rfl
    · have m : c ∈ cla2 := List.mem_filter.mpr ⟨hc, g⟩
      exact ch_sg _ σ c (cla2_good c m) (h c m _)
    · simp only [cgr, ch_cons, ch_nil, lh_ne, lh_eq, val_v, val_ch, or_false]
      by_cases a : σ 0 = σ 1
      · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
      · exact .inl a
  refine fun y x => sat_imp.mpr fun l => ?_
  have l := chi_one.mp ((sat_la 𝔐 _ _ _ _).mp l)
  exact (chG_eq H).mp ((sat_iff_lt hE S x y).mpr l)
''')
f.w()
f=F('Ord')
f.r("def low : Tt → Bool","def low : Tt → Bool")
f.r("(low l.2.1 && low l.2.2) = true := by decide","(low l.2.1 && low l.2.2) = true := by decide +kernel")
f.r("Tt.eq (.xc (.v 0) (.v 2)) (.xc (.v 1) (.v 3))]) (by simp [cla]) z","Tt.eq (.xc (.v 0) (.v 2)) (.xc (.v 1) (.v 3))]) (List.mem_append.mpr (.inr (by simp))) z")
f.r("/-! ### The order as a set term -/",'''/-- Equal arguments, as equations. -/
theorem ch_eq (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') (e : DV (VK K) (insert (Eq' s s') Γ)) (e' : DV (VK K) (insert (Eq' t t') Γ)) : DV (VK K) (insert (Eq' (Ch s t) (Ch s' t')) Γ) := by
  refine DV.cut (C := Eq' s s') (e.mono (by stt)) ?_ (w_Eq.mpr ⟨h1, h2⟩)
  refine DV.cut (C := Eq' t t') (e'.mono (by stt)) ?_ (w_Eq.mpr ⟨h3, h4⟩)
  rw [ng_Eq, ng_Eq]; exact (cg_ch h1 h2 h3 h4).mono (by stt)

/-! ### The graph of χ as a set term -/''')
f.r("def P0 (p s t : 𝔐.N) : 𝔐.N := An (Eq' p (PR s t)) (Lt' s t)","def P0 (p s t : 𝔐.N) : 𝔐.N := Eq' p (PR (PR s t) (Ch s t))")
f.r("/-- p = (s, t) ∧ s ≺ t. -/","/-- p = ((s, t), χ(s, t)). -/")
f.r("/-- **{p : ∃a ∃b (p = (a,b) ∧ a ≺ b)}.** -/","/-- **{p : ∃a ∃b p = ((a,b), χ(a,b))}.** -/")
f.r("  w_An.mpr ⟨w_Eq.mpr ⟨h, tm_PR.mpr ⟨hs, ht⟩⟩, w_Eq.mpr ⟨tm_Ch.mpr ⟨hs, ht⟩, tm_Sc.mpr tm_cst⟩⟩","  w_Eq.mpr ⟨h, tm_PR.mpr ⟨tm_PR.mpr ⟨hs, ht⟩, tm_Ch.mpr ⟨hs, ht⟩⟩⟩")
f.cut("/-- s ≺ t → (s, t) ∈ GX. -/","/-- The code of a pair determines the pair, on codes. -/",'''/-- Equal parts give equal pairs. -/
theorem pr_eq (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') (e : DV V (insert (Eq' s s') Γ)) (e' : DV V (insert (Eq' t t') Γ)) : DV V (insert (Eq' (PR s t) (PR s' t')) Γ) := by
  have a := DV.ad h1 h2 h3 h4 e e'
  have t1 := tm_Ad.mpr ⟨h1, h3⟩; have t2 := tm_Ad.mpr ⟨h2, h4⟩
  exact DV.ad (tm_Mu.mpr ⟨t1, t1⟩) (tm_Mu.mpr ⟨t2, t2⟩) h1 h2 (DV.mu t1 t2 t1 t2 a a) e
/-- χ(s, t) = r → ((s, t), r) ∈ GX. -/
theorem gx_in {r : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) (hr : Tm 0 r) : DV V {Ne' (Ch s t) r, El (PR (PR s t) r) GX} := by
  have hq : Tm 0 (PR s t) := tm_PR.mpr ⟨hs, ht⟩
  have hp : Tm 0 (PR (PR s t) r) := tm_PR.mpr ⟨hq, hr⟩
  have hc : Tm 0 (Ch s t) := tm_Ch.mpr ⟨hs, ht⟩
  obtain ⟨f, f'⟩ := fm_AXs hp hs
  refine (DV.me (Γ := {Ne' (Ch s t) r}) (A := AX) ?_ (w_El.mpr ⟨hp, cdX_GX.st 0 0⟩)).mono (by unfold GX; stt)
  rw [ins_AX]
  refine DV.exi (t := s) ?_ f hs
  rw [ins_AX1 (cd_tm hp)]
  refine DV.exi (t := t) ?_ f' ht
  rw [ins_AX2 (cd_tm hp) (cd_tm hs)]
  exact pr_eq hq hq hr hc (DV.refl hq (.inl rfl)) ((DV.hyp (Γ := {Ne' (Ch s t) r}) hc hr (by simp)).symm hc hr)
''')
f.cut("/-- (s, t) ∈ GX → s ≺ t. -/","/-! ### The clauses for the set term -/",'''/-- ((s, t), r) ∈ GX → χ(s, t) = r. -/
theorem gx_out {r : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) (hr : Tm 0 r) : DV (VK K) {Nl (PR (PR s t) r) GX, Eq' (Ch s t) r} := by
  have hq : Tm 0 (PR s t) := tm_PR.mpr ⟨hs, ht⟩
  have hp : Tm 0 (PR (PR s t) r) := tm_PR.mpr ⟨hq, hr⟩
  have hc : Tm 0 (Ch s t) := tm_Ch.mpr ⟨hs, ht⟩
  obtain ⟨f, -⟩ := fm_AXs hp hs
  have b0 : Bd ({Eq' (Ch s t) r} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins (Eq' (Ch s t) r); simpa using this
  refine (DV.nm (Γ := {Eq' (Ch s t) r}) (A := AX) ?_ (w_Nl.mpr ⟨hp, cdX_GX.st 0 0⟩)).mono (by unfold GX; stt)
  rw [ins_AX, ng_Ex]
  have g := F0.ng f
  rw [ng_Ex] at g
  refine DV.alln b0 g fun a => ?_
  rw [ins_ng (w_Ex.mp f), ins_AX1 (cd_tm hp), ng_Ex]
  have fx := (fm_AXs hp (tm_fv (a := a))).2
  have g := F0.ng fx
  rw [ng_Ex] at g
  refine DV.alln b0 g fun b => ?_
  rw [ins_ng (w_Ex.mp fx), ins_AX2 (cd_tm hp) (cd_fv a)]
  have fa : Tm 0 (fv a : 𝔐.N) := tm_fv
  have fb : Tm 0 (fv b : 𝔐.N) := tm_fv
  have hq' : Tm 0 (PR (fv a) (fv b) : 𝔐.N) := tm_PR.mpr ⟨fa, fb⟩
  have hc' : Tm 0 (Ch (fv a) (fv b) : 𝔐.N) := tm_Ch.mpr ⟨fa, fb⟩
  rw [P0, ng_Eq]
  have d := pinj_dv (V := VK K) hq hr hq' hc'
  have e1 : Fo (Eq' (PR s t) (PR (fv a) (fv b))) := .mk' (w_Eq.mpr ⟨hq, hq'⟩)
  have e2 : Fo (Eq' r (Ch (fv a) (fv b))) := .mk' (w_Eq.mpr ⟨hr, hc'⟩)
  have d1 := DV.andl (Γ := {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) (d.mono (by stt)) e1 e2
  have d2 := DV.andr (Γ := {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) (d.mono (by stt)) e1 e2
  have k := pinj_dv (V := VK K) hs ht fa fb
  have e3 : Fo (Eq' s (fv a)) := .mk' (w_Eq.mpr ⟨hs, fa⟩)
  have e4 : Fo (Eq' t (fv b)) := .mk' (w_Eq.mpr ⟨ht, fb⟩)
  have k1 := DV.andl (Γ := {Ne' (PR s t) (PR (fv a) (fv b))}) (k.mono (by stt)) e3 e4
  have k2 := DV.andr (Γ := {Ne' (PR s t) (PR (fv a) (fv b))}) (k.mono (by stt)) e3 e4
  have c := ch_eq hs fa ht fb k1 k2
  have c : DV (VK K) (insert (Eq' (Ch s t) (Ch (fv a) (fv b))) {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) := by
    refine DV.cut (C := Eq' (PR s t) (PR (fv a) (fv b))) (d1.mono (by stt)) ?_ (w_Eq.mpr ⟨hq, hq'⟩)
    rw [ng_Eq]; exact c.mono (by stt)
  exact (DV.trans hc hc' hr c (d2.symm hr hc')).mono (by stt)
''' + "\n")
f.cut("    match t, g with\n    | .s .z, g =>","  | v i => exact E",'''    simp only [good, Bool.and_eq_true] at g
    have T := tm_tcx h x; have T' := tm_tcx h y; have T'' := tm_tcx h t
    obtain ⟨U, e⟩ := tm_eq (V := VK K) h x g.1.1; obtain ⟨U', e'⟩ := tm_eq (V := VK K) h y g.1.2; obtain ⟨U'', e''⟩ := tm_eq (V := VK K) h t g.2
    have E1 := fun Γ : Set 𝔐.N => ch_eq T U T' U' (e Γ) (e' Γ)
    have c := tm_Ch.mpr ⟨T, T'⟩; have c' := tm_Ch.mpr ⟨U, U'⟩
    change DV (VK K) {Ne' (Ch (tcx z x) (tcx z y)) (tcx z t), El (PR (PR (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) GX} ∧ DV (VK K) {Eq' (Ch (tcx z x) (tcx z y)) (tcx z t), ng (El (PR (PR (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) GX)}
    rw [ng_El]
    constructor
    · refine DV.cut (C := Eq' (Ch (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) ((eq_congr c T'' c' U'' E1 e'').mono (by stt)) ?_ (w_Eq.mpr ⟨c', U''⟩)
      rw [ng_Eq]; exact (gx_in U U' U'').mono (by stt)
    · refine DV.cut (C := Eq' (Ch (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) ((gx_out U U' U'').mono (by stt)) ?_ (w_Eq.mpr ⟨c', U''⟩)
      rw [ng_Eq]; exact (eq_congr c' U'' c T'' (fun Γ => (E1 Γ).symm c c') fun Γ => (e'' Γ).symm T'' U'').mono (by stt)
''')
f.r("(cl_inst (List.mem_of_mem_drop hc) h)","(cl_inst (List.mem_filter.mp hc).1 h)")
f.r("/-- The code of \"x ≺ y\" as a formula without χ. -/",'''theorem gC_ex {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ : Fml Syn.Tm (n+1) k) : gC C c φ.ex = Ex' (gn C c φ) := by
  rw [Fml.ex, gC_not, gC_all, ng_Al]; exact congrArg (fun x => Ex' x) (ng_ng_cG φ)
/-- **GX is the graph of a function, on codes.** -/
theorem tot_dv : DV V {(gC GS nil tot : 𝔐.N)} := by
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  refine (DV.gen (Γ := ∅) c0 cdX_GS bd_empty _ fun x hx => ?_).mono (by unfold tot; stt)
  have c1 := cd_cons c0 hx
  refine DV.gen c1 cdX_GS bd_empty _ fun y hy => ?_
  have c2 := cd_cons c1 hy
  have hc : Tm 0 (Ch x y) := tm_Ch.mpr ⟨hx.tm0, hy.tm0⟩
  have f := fm_gC c2 cdX_GS (.ex (.mem (pr (pr (.var 2) (.var 1)) (.var 0)) 0))
  rw [gC_ex] at f ⊢
  refine DV.exi (t := Ch x y) ?_ f hc
  rw [(ins_gn c2 cdX_GS _ _).1]
  have d := DV.cut (C := Eq' (Ch x y) (Ch x y)) (Γ := {El (PR (PR x y) (Ch x y)) GX}) (DV.refl (V := V) hc (.inl rfl)) (by rw [ng_Eq]; exact (gx_in hx.tm0 hy.tm0 hc).mono (by stt)) (w_Eq.mpr ⟨hc, hc⟩)
  exact d.mono fun X m => .inl m
theorem fnc_dv : DV (VK K) {(gC GS nil fnc : 𝔐.N)} := by
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  refine (DV.gen (Γ := ∅) c0 cdX_GS bd_empty _ fun x hx => ?_).mono (by unfold fnc; stt)
  have c1 := cd_cons c0 hx
  refine DV.gen c1 cdX_GS bd_empty _ fun y hy => ?_
  have c2 := cd_cons c1 hy
  refine DV.gen c2 cdX_GS bd_empty _ fun u hu => ?_
  have c3 := cd_cons c2 hu
  refine DV.gen c3 cdX_GS bd_empty _ fun v hv => ?_
  have c4 := cd_cons c3 hv
  have f := fm_gC c4 cdX_GS (.mem (pr (pr (.var 3) (.var 2)) (.var 1)) 0 ⟹ .mem (pr (pr (.var 3) (.var 2)) (.var 0)) 0 ⟹ .var 1 ≐ .var 0)
  rw [gC_imp] at f ⊢
  refine DV.or ?_ f
  have f := (w_Or.mp f).2
  rw [gC_imp] at f ⊢
  refine (DV.or (Γ := {ng (gC GS _ (.mem (pr (pr (.var 3) (.var 2)) (.var 1)) 0))}) ?_ f).mono (by stt)
  change DV (VK K) (insert (ng (El (PR (PR x y) v) GX)) (insert (Eq' u v) {ng (El (PR (PR x y) u) GX)}))
  rw [ng_El, ng_El]
  have hc : Tm 0 (Ch x y) := tm_Ch.mpr ⟨hx.tm0, hy.tm0⟩
  exact (DV.eucl (Γ := {Nl (PR (PR x y) v) GX, Nl (PR (PR x y) u) GX}) hc hu.tm0 hv.tm0 ((gx_out hx.tm0 hy.tm0 hu.tm0).mono (by stt)) ((gx_out hx.tm0 hy.tm0 hv.tm0).mono (by stt))).mono (by stt)
/-- The code of "x ≺ y" as a formula without χ. -/''')
f.r("  have d := key cla2 (fun _ h => h) (d.mono (by unfold GS; stt))","  have d := dv_mp c0 cdX_GS (dv_mp c0 cdX_GS (φ := tot) (d.mono (by unfold GS; stt)) tot_dv) fnc_dv\n  have d := key cla2 (fun _ h => h) d")
f.cut("  have f : Fm 0 0 (El (PR s t) GX)","end LogicUnity",'''  have O : Tm 0 (Sc (cst 0) : 𝔐.N) := tm_Sc.mpr tm_cst
  have f : Fm 0 0 (El (PR (PR s t) (Sc (cst 0))) GX) := w_El.mpr ⟨tm_PR.mpr ⟨tm_PR.mpr ⟨hs, ht⟩, O⟩, cdX_GX.st 0 0⟩
  refine DV.cut (C := El (PR (PR s t) (Sc (cst 0))) GX) (d3.mono ?_) ?_ f
  · intro X m
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at m ⊢
    rcases m with rfl | rfl
    exacts [.inr (.inl rfl), .inl rfl]
  · rw [ng_El]; exact (gx_out hs ht O).mono (by stt)
''')
f.t=f.t.replace('''* `GX`: the set term {p : ∃a ∃b (p = (a,b) ∧ a ≺ b)}, with ≺ given by χ. `gx_in`, `gx_out`: (s,t) ∈ GX and s ≺ t imply each other. `cls_dv`: so GX satisfies the clauses, on codes.''','''* `GX`: the set term {p : ∃a ∃b p = ((a,b), χ(a,b))}, the graph of χ. `gx_in`, `gx_out`: ((s,t),r) ∈ GX and χ(s,t) = r imply each other. `tot_dv`, `fnc_dv`, `cls_dv`: so GX is the graph of a function and satisfies the clauses, on codes.''')
f.w()

f=F('Main')
f.r("(hN : Vn (𝔐 := standard) N)","(hN : Vn (𝔐 := standard) N)",2)
f.r("# WEAK BASE: transfinite induction up to each fixed sum of the comparator does not give the well-order of all of them\n","# WEAK BASE: transfinite induction up to each fixed sum of the comparator does not give the well-order of the canonical codes\n\nS + TI is here the system of the modules `RoadWeakBaseRas*`.\n")
f.r("`ndSent`, `phiSent`, `gfSent`: that no sequence of canonical codes descends, that no sequence of notations below φ(1,0,0,0) descends, Kruskal","`ndSent`, `gfSent`: that no sequence of canonical codes descends, Kruskal")
f.r("`utSent` (the usual system on codes: RCA₀ derives `tcSent ⟹ utSent`, the converse is not proved)","`ucSent` (the usual system on codes: RCA₀ derives `tcSent ⟹ ucSent`, the converse is not proved)")
f.r("nor that no sequence of notations below φ(1,0,0,0) descends, nor Kruskal","nor Kruskal")
f.cut("theorem tcx_nd :","/-- The same for four",'''theorem tcx_nd : ¬ Prv TCx Uni.ndSent ∧ ¬ Prv TCx Uni.gfSent := ⟨tcx_not nd_tc_prv, tcx_not gf_tc_prv⟩
''')
f.w()
f=F('Each')
f.r("it does not derive `phiSent`, that no sequence of these notations descends","it does not derive `ndSent`, that no sequence of canonical codes descends")
f.r("⟨fun _ h => tcx_each h, tcx_nd.2.1⟩","⟨fun _ h => tcx_each h, tcx_nd.1⟩").r("¬ Prv TCx Uni.phiSent :=","¬ Prv TCx Uni.ndSent :=")
f.w()
