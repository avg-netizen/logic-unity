import re
L=open('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBaseGtzRed.lean').read()
def cut(a,b): i=L.index(a); return L[i:L.index(b,i)]
def rep(s,*ps):
    for p in ps:
        a,b=p[:2]; c=p[2] if len(p)>2 else None
        n=s.count(a); assert n>0 and (c is None or n==c),(n,a); s=s.replace(a,b)
    return s
# tree_ind with two parameters in Tre
p='RoadWeakBaseGtsTre.lean'; t=open(p).read()
if 'tree_ind3' not in t:
    i=t.index("/-- **Induction on trees**"); j=t.index("theorem pos_K")
    t=t[:i]+'''/-- **Induction on trees**, for both sorts, with two parameters. -/
theorem tree_ind3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (l : e = false → ∀ d ρ, Der d → ∀ x y, R (sL d ρ) x y) (i : e = false → ∀ C, Cl 0 0 C → sh C = 0 → ∀ x y, R (sI C) x y)
    (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → ∀ x y, R (sJ C m) x y) (E : e = true → ∀ U, Gd false U → tb false U = 0 → ∀ x y, R (sE U) x y) (r : ∀ U, Gd e U → (∀ x y, R U x y) → ∀ x y, R (sR U) x y)
    (k : ∀ C U V, (sh C = 0 ∨ e = false) → Gd e U → Gd e V → (∀ x y, R U x y) → (∀ x y, R V x y) → ∀ x y, R (sK C U V) x y) : ∀ T, Gd e T → ∀ x y, R T x y := by
  have q := strong3 (R := fun T x y => Gd e T → R T x y) (by gdd [(sig_gd _).ap1, h.ap3]) fun T ih x y h => ?_
  · exact fun T h x y => q T x y h
  have r' {U : 𝔐.N} (e' : T = sR U) : R T x y := by subst e'; exact r U (gd_R.mp h) (fun x y => ih U (lt_R U) x y (gd_R.mp h)) x y
  have k' {C U V : 𝔐.N} (e' : T = sK C U V) : R T x y := by
    subst e'; obtain ⟨c, a, b⟩ := gd_K.mp h; exact k C U V c a b (fun x y => ih U (lt_K C U V).1 x y a) (fun x y => ih V (lt_K C U V).2 x y b) x y
  cases e
  · rcases gu_cases h with ⟨d, ρ, rfl⟩ | ⟨C, rfl⟩ | ⟨C, m, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, V, e'⟩
    · exact l rfl d ρ (gd_L.mp h) x y
    · obtain ⟨a, b⟩ := gd_I.mp h; exact i rfl C a b x y
    · obtain ⟨a, b, c⟩ := gd_J.mp h; exact j rfl C m a b c x y
    · exact r' e'
    · exact k' e'
  · rcases gl_cases h with ⟨U, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, V, e'⟩
    · obtain ⟨a, b⟩ := gd_E.mp h; exact E rfl U a b x y
    · exact r' e'
    · exact k' e'
/-- Induction on trees. -/
theorem tree_ind {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (l : e = false → ∀ d ρ, Der d → R (sL d ρ)) (i : e = false → ∀ C, Cl 0 0 C → sh C = 0 → R (sI C)) (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → R (sJ C m))
    (E : e = true → ∀ U, Gd false U → tb false U = 0 → R (sE U)) (r : ∀ U, Gd e U → R U → R (sR U)) (k : ∀ C U V, (sh C = 0 ∨ e = false) → Gd e U → Gd e V → R U → R V → R (sK C U V)) (T : 𝔐.N) (hT : Gd e T) : R T :=
  tree_ind3 (R := fun T _ _ => R T) (h.ap1 (.var 0)) (fun a b c d _ _ => l a b c d) (fun a b c d _ _ => i a b c d) (fun a b c d f g _ _ => j a b c d f g) (fun a b c d _ _ => E a b c d) (fun a b c _ _ => r a b (c 0 0)) (fun a b c d f g h h' _ _ => k a b c d f g (h 0 0) (h' 0 0)) T hT 0 0
'''+t[j:]
    open(p,'w').write(t)

H='''import RoadWeakBaseGtsTre

/-!
# WEAK BASE, the system S with set variables: the reduction, in every model of RCA₀

A closed tree T is read as an infinitary derivation, whose last rule is computed from T, as for PAT (`RoadWeakBaseGtzRed`).
* `kd T`: its kind: 0 an axiom, 1 a conjunctive rule (∧, ∀x, ∀X, ∈), 2 a disjunctive rule (∨, ∃x, ∃X, ∉), 3 repetition, 4 cut. `pr T`: its formula. `wt T`: the witness; for ∃X it is the value of the set term.
* `ch m T`: the premise number m. For ∀X only the leaf that is this premise gets the value m for its variable. At a set axiom the premise is `sI`. Below a cut on D, `sE` becomes `Rn`, the node `sR` taken fr D times, over the cut of two `sE`.
* **`step`**: each premise is a tree of the same sort, with a smaller notation and no larger bound; its end sequent is that of T with at most the formula that the rule adds; a cut on set quantifiers has a smaller height, `Cc`.
* **`step_empty`**: if the end sequent of a lower tree T is empty and its bound is 0, then the same holds for `ch 0 T`, which has a smaller notation.
* **`s_of_gam`**: if no sequence of the notations φ_a(b) + … (those of `RoadWeakBaseLopNot` with first arguments 0) descends, then there is no d with `Der d` and `need d = 0`: **S does not derive the empty sequent**.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The cuts allowed below a bound -/

/-- **The cut on P is allowed below the bound b**: in lower trees P has no quantifier over sets and rank below b; in upper trees the height of P is below b, or 0. -/
def Cc (s : Bool) (b P : 𝔐.N) : Prop := if s then sh P = 0 ∧ fr P < b else sh P ≤ pd b
theorem sig_cc (s : Bool) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cc s (v 0) (v 1) := by cases s <;> simp only [Cc, if_true, Bool.false_eq_true, if_false] <;> gdd [fn_sh.app1, fn_fr.app1]
theorem pd_mono {x y : 𝔐.N} (l : x ≤ y) : pd x ≤ pd y := by
  rcases zero_or_succ x with e | ⟨z, e⟩
  · rw [e, pd_zero]; exact zero_le
  · rcases zero_or_succ y with e' | ⟨w, e'⟩
    · rw [e, e'] at l; exact absurd (l.antisymm zero_le) (succ_ne_zero _)
    · rw [e, e'] at l ⊢; rw [pd_succ, pd_succ]; exact le_of_add_le_add_right l
theorem le_pd {x y : 𝔐.N} (l : x < y) : x ≤ pd y := by
  rcases zero_or_succ y with e | ⟨w, e⟩
  · rw [e] at l; exact absurd l (not_lt_zero _)
  · rw [e] at l ⊢; rw [pd_succ]; exact (lt_succ_le _ _).mp l
section
variable {s : Bool} {b b' C P : 𝔐.N}
theorem Cc.mono (h : Cc s b P) (l : b ≤ b') : Cc s b' P := by cases s; exacts [le_trans (show sh P ≤ pd b from h) (pd_mono l), ⟨h.1, h.2.trans_le l⟩]
theorem Cc.rk (h : Cc s b P) : rk' s P ≤ pd b := by cases s; exacts [h, le_pd h.2]
theorem Cc.gd (h : Cc s b P) : sh P = 0 ∨ s = false := by cases s; exacts [.inr rfl, .inl h.1]
theorem cc_sub (h : Cj C ∨ Dj C) (k : sh C = 0 ∨ s = false) (n : 𝔐.N) : Cc s (rk' s C) (Sub C n) := by
  cases s
  · exact sh_sub h n
  · have k := k.resolve_right (by simp)
    exact ⟨le_antisymm (by have := sh_sub h n; rwa [k, pd_zero] at this) zero_le, fr_sub h k n⟩
end

/-! ### A true literal of an axiom -/

'''
A=cut("section\nvariable {j s t u v ρ : 𝔐.N}\n/-- **Each closed axiom","theorem ax_short")
A=A+"end\n"
A+=cut("open Classical in\n/-- The first true literal","/-! ### The last rule -/")
B='''/-! ### The last rule -/

open Classical in
/-- The last rule at a leaf. -/
noncomputable def hdL (d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 0 then tri (L 0) (ftl ρ (need d)) 0 else if hd d = L 1 then tri (L 2) (ev ρ (Or' (q2 d) (q3 d))) (q1 d) else if hd d = L 2 then tri (L 1) (ev ρ (An (q1 d) (q2 d))) 0
  else if hd d = L 3 then tri (L 2) (ev ρ (Ex' (q1 d))) (p1 (ev ρ (q2 d))) else if hd d = L 4 then tri (L 1) (ev ρ (Al (q1 d))) 0
  else if hd d = L 7 then (if Tru (ev ρ (Ne' (q1 d) (q2 d))) then tri (L 0) (ev ρ (Ne' (q1 d) (q2 d))) 0 else tri (L 3) 0 0)
  else if hd d = L 8 then tri (L 1) (ev ρ (El (q2 d) (Cm (q1 d)))) 0 else if hd d = L 9 then tri (L 2) (ev ρ (Nl (q2 d) (Cm (q1 d)))) 0
  else if hd d = L 10 then tri (L 2) (ev ρ (Es (q1 d))) (ev ρ (q2 d)) else if hd d = L 11 then tri (L 1) (ev ρ (As (q1 d))) 0 else tri (L 3) 0 0
open Classical in
theorem fn_hdL : Fn fun v : Fin 2 → 𝔐.N => hdL (v 0) (v 1) := by unfold hdL tri; ddd [fn_ftl.app2, fn_need.app1, fn_ev.app2, sig_tru]
open Classical in
/-- The last rule at C, ¬C. -/
noncomputable def hdI (C : 𝔐.N) : 𝔐.N := if Tru C then tri (L 0) C 0 else if Tru (ng C) then tri (L 0) (ng C) 0 else if Cj C then tri (L 1) C 0 else tri (L 1) (ng C) 0
open Classical in
theorem fn_hdI : Fn fun v : Fin 1 → 𝔐.N => hdI (v 0) := by unfold hdI tri; ddd [fn_ng.app1, sig_tru, sig_cj]
open Classical in
noncomputable def hdrT (H : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then hdL (q4 x) (q5 x) else if hd x = L 1 ∨ hd x = L 3 then (if fst (H (q4 x)) = L 4 then tri (L 3) 0 0 else H (q4 x))
  else if hd x = L 4 then hdI (q1 x) else if hd x = L 5 then tri (L 2) (ng (q1 x)) (q2 x)
  else if Hit (H (q4 x)) (q1 x) then (if fst (H (q4 x)) = L 0 then tri (L 3) 0 0 else if Hit (H (q5 x)) (ng (q1 x)) then
    tri (L 4) (Sub (q1 x) (if fst (H (q4 x)) = L 2 then snd (snd (H (q4 x))) else snd (snd (H (q5 x))))) 0 else H (q5 x)) else H (q4 x)
open Classical in
theorem hdr_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = hdrT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => hdrT (fun y => ent s y) x) (by unfold hdrT tri; ddd [sig_hit, fn_Sub.app2, fn_hdL.app2, fn_hdI.app1, fn_ng.app1])
'''
B+=cut("  refine ⟨F, hF, fun x x0 => ?_⟩\n  obtain ⟨s, h, val⟩ := e x\n  rw [h]; unfold hdrT","theorem hdr_K :")
B=rep(B,("end\n","XX",0)) if False else B
B+='''theorem hdr_E : hdr (sE T) = if kd T = L 4 then tri (L 3) 0 0 else hdr T := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [kd, hdr]
theorem hdr_I : hdr (sI C) = hdI C := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_J (m : 𝔐.N) : hdr (sJ C m) = tri (L 2) (ng C) m := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
'''
B+=cut("theorem hdr_K :","/-- Recursion on T with a second")
c=cut("open Classical in\ntheorem chn_ex","open Classical in\n/-- The premise number m at a leaf.")
c=rep(c,("num (pd n) 0 (ev","rep false (cst (pd n)) 0 (ev"),("fn_num.app3","(fn_rep _).app3"),("sK (num n 0 (ev ρ (q1 d)))","sK (rep false (cst n) 0 (ev ρ (q1 d)))"),
  ("upd (snd p) (q2 (fst p))","upd (snd p) (fv (q2 (fst p)))"),("upd ρ (q2 d)","upd ρ (fv (q2 d))"))
B+=c
B+='''theorem rn_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ (∀ T, F T 0 = T) ∧ ∀ T n, F T (n + 1) = sR (F T n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun T n s => if n = 0 then T else sR (ent s (pair T (pd n)))) (by ddd)
  refine ⟨F, hF, fun T => ?_, fun T n => ?_⟩
  · obtain ⟨s, h, -⟩ := e T 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e T (n + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, val _ _ (add_lt_add_right (lt_succ_self n) T)]
/-- **The node `sR` taken n times.** -/
noncomputable def Rn (T n : 𝔐.N) : 𝔐.N := rn_ex.choose T n
theorem fn_Rn : Fn fun v : Fin 2 → 𝔐.N => Rn (v 0) (v 1) := rn_ex.choose_spec.1
theorem rn_zero (T : 𝔐.N) : Rn T 0 = T := rn_ex.choose_spec.2.1 T
theorem rn_succ (T n : 𝔐.N) : Rn T (n + 1) = sR (Rn T n) := rn_ex.choose_spec.2.2 T n

open Classical in
/-- The premise number m at a leaf. -/
noncomputable def chL (m d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 2 then (if m = 0 then sL (q4 d) ρ else sL (q5 d) ρ) else if hd d = L 4 then sL (q4 d) (upd ρ (fv (q2 d)) m) else if hd d = L 5 then chn d ρ (p1 (ev ρ (q3 d)))
  else if hd d = L 6 then sK (ev ρ (q1 d)) (sL (q4 d) ρ) (sL (q5 d) ρ) else if hd d = L 7 then sI (ev ρ (El (q2 d) (q3 d))) else if hd d = L 11 then sL (q4 d) (upd ρ (fX (q2 d)) m) else sL (q4 d) ρ
theorem fn_chL : Fn fun v : Fin 3 → 𝔐.N => chL (v 0) (v 1) (v 2) := by unfold chL upd; ddd [fn_ev.app2, fn_chn.app3]
open Classical in
noncomputable def chT (H : 𝔐.N → 𝔐.N → 𝔐.N) (m x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then chL m (q4 x) (q5 x) else if hd x = L 1 then (if kd (q4 x) = L 4 then sK (pr (q4 x)) (sR (H 0 (q4 x))) (sR (H 1 (q4 x))) else sR (H m (q4 x)))
  else if hd x = L 3 then (if kd (q4 x) = L 4 then Rn (sK (pr (q4 x)) (sE (H 0 (q4 x))) (sE (H 1 (q4 x)))) (fr (pr (q4 x))) else sE (H m (q4 x)))
  else if hd x = L 4 then sJ (if Cj (q1 x) then q1 x else ng (q1 x)) m else if hd x = L 5 then sI (Sub (q1 x) (q2 x))
'''
c=cut("  else if Hit (hdr (q4 x)) (q1 x) then (if kd (q4 x) = L 0 then q5 x","open Classical in\ntheorem ch_K :")
c=rep(c,("(by unfold chT; ddd [sig_hit,","(by unfold chT; ddd [sig_hit, sig_cj, fn_Rn.app2, fn_fr.app1, fn_Sub.app2,"))
B+=c
B+='''open Classical in
theorem ch_E : ch m (sE T) = if kd T = L 4 then Rn (sK (pr T) (sE (ch 0 T)) (sE (ch 1 T))) (fr (pr T)) else sE (ch m T) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [ch]
open Classical in
theorem ch_I : ch m (sI C) = sJ (if Cj C then C else ng C) m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_J (n : 𝔐.N) : ch m (sJ C n) = sI (Sub C n) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
'''
c=cut("open Classical in\ntheorem ch_K :","/-- **The cuts for an induction.** -/")
c=rep(c,("def StH (T : 𝔐.N)","def StH (s : Bool) (T : 𝔐.N)"),("rk (pr T) < tg T","Cc s (tb s T) (pr T)"),("def StC (T m X e : 𝔐.N) : Prop := Gd e ∧ nLt (tO e) (tO T) ∧ tg e ≤ tg T","def StC (s : Bool) (T m X e : 𝔐.N) : Prop := Gd s e ∧ vLt (tO e) (tO T) ∧ tb s e ≤ tb s T"),
 ("theorem sig_StH : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => StH (v 0)","theorem sig_StH (s : Bool) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => StH s (v 0)"),("fn_rk.app1, fn_tg.app1]","(sig_cc _).ap2, (fn_tb _).app1]"),
 ("theorem sig_StC {a","theorem sig_StC (s : Bool) {a"),("fun v => StC (a v)","fun v => StC s (a v)"),("sig_gd.ap1, sig_nLt.ap2, fn_tO.app1, fn_tg.app1","(sig_gd _).ap1, sig_vLt.ap2, fn_tO.app1, (fn_tb _).app1"))
B+=c
# induction
c=cut("/-- **The cuts for an induction.** -/","/-- **The step at a leaf.** -/")
c=rep(c,("Gd (chn","Gd false (chn"),("nLt","vLt"),("tg (chn","tb false (chn"),("dg (dInd","dh (dInd"),("num n 0 (ev ρ A)","rep false (cst n) 0 (ev ρ A)"),("nf_dO","vn_dO"),("have w := lt_w o1.1 o2.1","have w := lt_vw_vs o1.1 o2.1"),
 ("sig_gd.ap1, sig_vLt.ap2, fn_tO.app1, fn_tg.app1, sig_in.ap2, fn_chn.app3, fn_num.app3","(sig_gd _).ap1, sig_vLt.ap2, fn_tO.app1, (fn_tb _).app1, sig_in.ap2, fn_chn.app3, (fn_rep _).app3"),
 ("tg_L","tb_L"),("dg_ind","dh_ind"),("tg_K","tb_K"),("ins (","ins false ("),("rk_num, rk_ev]","show rk' false (rep false (cst n) 0 (ev ρ A)) = sh A from (sh_rep (sh_cst _) _ _).trans (sh_ev _ _)]"),
 ("⟨⟨i1, he⟩, ns_w (nf_tO _ i1).1 o2.1 (nf_ns o1.1 o2.1) i2 w.2","⟨⟨.inr rfl, i1, he⟩, below_vw (vn_tO _ i1).1 o2.1 i2 w.2"),("upd ρ a n","upd ρ (fv a) n"))
B+=c
import re as _r
X=H+A+B
X=_r.sub(r'(?<![\w.])tri (?=[(k])','Gtz.tri ',X)
X=_r.sub(r'(?<![\w.])tri\]','Gtz.tri]',X); X=_r.sub(r'unfold (\w+) tri;',r'unfold \1 Gtz.tri;',X)
X=X.replace(':= rec_call (𝔐',':= Gtz.rec_call (𝔐').replace('ev_ins false (','ev_ins (')
open('red_a.txt','w').write(X)
# steps
R=cut("theorem one_ne' {i j","/-- **The step**: the last rule of T")
k=cut("  · obtain ⟨hT, hU⟩ := gd_K.mp h\n","/-- **The step for the empty end sequent**")
k=k.split("    rw [ch_K]\n")
k0,k1=k
k0=k0[k0.index("    -- the premises"):]
def conv(x):
    x=rep(x,("tg ","tb s "),("StC ","StC s ")) if 'StC ' in x else x.replace("tg ","tb s ")
    x=x.replace("tg_K","tb_K").replace("ns_l (nf_tO","vs_l (vn_tO").replace("ns_r (nf_tO","vs_r (vn_tO").replace("gd_K.mpr ⟨","gd_K.mpr ⟨hc, ").replace("h.2.trans_le g","h.2.mono g").replace("(rk_sub cd _).trans_le (le_max_right _ _)","(cc_sub cd hc _).mono (le_max_right _ _)")
    return x
k0=conv(k0); k1=conv(k1)
ded=lambda x:''.join(l[2:] if l.startswith('  ') else l for l in x.splitlines(True))
K='''/-- **The step at a cut**, for both sorts of trees. -/
theorem step_K {s : Bool} {C T U : 𝔐.N} (hc : sh C = 0 ∨ s = false) (hT : Gd s T) (hU : Gd s U) (i : ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T))) (j : ∀ m X, StH s U ∧ (¬ kd U = L 0 → StC s U m X (ch m U))) (m X : 𝔐.N) :
    StH s (sK C T U) ∧ (¬ kd (sK C T U) = L 0 → StC s (sK C T U) m X (ch m (sK C T U))) := by
  have oT := vn_tO T hT
  have oU := vn_tO U hU
  have H := hdr_K (C := C) (T := T) (U := U)
'''+ded(k0)+"  rw [ch_K]\n"+ded(k1)
TN='''theorem tru_ng {C : 𝔐.N} (h : Tru C) : Fls (ng C) := by rcases tru_cases h with ⟨a, rfl⟩ | ⟨a, b, n, rfl⟩ <;> simp [Fls, *]
'''
K=K.replace('(e ▸ t.ng)','(e ▸ tru_ng t)')
open('red_k.txt','w').write(R+TN+K)
