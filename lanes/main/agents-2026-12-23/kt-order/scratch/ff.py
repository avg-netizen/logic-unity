import re
A='lanes/main/agents-2026-12-23/kt-order/scratch/'
exec(open(A+'kk.py').read())
def r2(t):
    for a,b in [('Kks','Fts'),('kks_','fts_'),('Kk','Ft'),('kk_','ft_'),('_kks','_fts'),('_kk','_ft'),('kkSent','ftSent'),('Shk','Shf'),('shk','shf'),('Hx','Hf'),('hx','hf'),('HStep','HfStep'),('Kto','Fto'),('is in K','is in F'),('atoms in K','atoms in F'),('in K descends','in F descends'),('system K','system F'),('a part of K','a part of F'),('K as one class','F as one class')]: t=t.replace(a,b)
    return t
H2='''import LogicUnity.CrossRepo.RoadWeakBaseKtOrdK

/-!
# WEAK BASE, the lower side for all terms over c, g, h, k, f: the system F, the map to the terms, and fuSent ⟹ ftSent over RCA₀

* **`Ft u`**: u is in F: the seed, or ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,q;s⟩, ⟨3;0,0;s⟩ with p, q in F and s a sorted sum of atoms in F (`Fts`). **`mg_ft`**: M_Γ is a part of F. **`ft_kk`**: F is a part of K.
* `Qf u`, `Lf s`: the term of an expression and of a sum. With z = g(c): the seed ↦ z, ⟨0;p,q;s⟩ ↦ f(p, q, s), ⟨1;0,q;s⟩ ↦ h(q, f(z, q, s)), **⟨2;0,q;s⟩ ↦ k(q, f(z, q, s))**, ⟨3;0,0;s⟩ ↦ g(f(z, z, s)); the empty sum ↦ c, (a) :: r ↦ f(a, c, r).
* **`Qf_refl`**: if Qf u is embedded in Qf v, then u ≤ v, for u, v in F.
* **`ft_of_fu`, `Uni.fu_ft_prv`: RCA₀ derives fuSent ⟹ ftSent**: Kruskal's theorem for these terms implies that no sequence in F descends. `ft_mg_prv`, `kk_ft_prv`: RCA₀ derives ftSent ⟹ mgSent and kkSent ⟹ ftSent.

Not here: the converse ftSent ⟹ fuSent; anything on the order type.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fto
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c d : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le zz)
open Cml (seed_lt)
open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs nk_cc)
open Kto (Kk Kks kk_iff kks_iff sig_kk sig_kks kk_seed kks_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system F -/

/-- The four stages; from 1 on the first part is the seed, at 3 also the second. -/
def Shf (u : 𝔐.N) : Prop := hd u = 0 ∨ ((hd u = 1 ∨ hd u = 1 + 1) ∧ t1 u = 0) ∨ (hd u = 1 + 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0)
theorem sig_shf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shf (v 0) := by unfold Shf; odd []

'''
S1=r2(fx(sysd)); S1=S1.replace('Fto.','Fto.')
seed2=r2(fx(seed)); i=seed2.index('theorem ft_mv'); 
seed2=seed2[:i]+'''theorem ft_mv : Ft (mv n p q s) ↔ (n = 0 ∨ ((n = 1 ∨ n = 1 + 1) ∧ p = 0) ∨ (n = 1 + 1 + 1 ∧ p = 0 ∧ q = 0)) ∧ Ft p ∧ Ft q ∧ Fts s := by
  rw [ft_iff, Shf, hd_mv, t1_mv, t2_mv, t3_mv]; simp
'''
sub0=sub.replace('sig_mg.ap1, sig_mgs.ap1]','sig_kk.ap1, sig_kks.ap1]')
sub1=r2(sub0)
i=sub1.index('    show hd u < sig4'); j=sub1.index('  · by_cases u0',i)
sub1=sub1[:i]+'''    rcases sh with m | ⟨m, k⟩ | ⟨m, k, -⟩
    exacts [.inl m, .inr (.inl ⟨.inl m, k⟩), .inr (.inl ⟨.inr m, k⟩)]
'''+sub1[j:]
# F in K
T=sub0
for a,b in [('Kks','%2'),('Kk','%1'),('kks_','%4'),('kk_iff','%3iff'),('sig_kks','sig_%6'),('sig_kk','sig_%5'),('mg_kk','%7'),('kk_seed','%3seed'),('kks_nil','%4nil')]: T=T.replace(a,b)
for a,b in [('Mgs','Fts'),('Mg','Ft'),('mgs_','fts_'),('mg_iff','ft_iff'),('sig_mgs','sig_fts'),('sig_mg','sig_ft')]: T=T.replace(a,b)
for a,b in [('%2','Kks'),('%1','Kk'),('%4','kks_'),('%3','kk_'),('%6','kks'),('%5','kk'),('%7','ft_kk'),('M_Γ is a part','F is a part')]: T=T.replace(a,b)
T=T.replace('obtain ⟨l0, l1, l2, -⟩','obtain ⟨l0, l1, l2, l3⟩').replace('rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩','rcases sh with m | ⟨m | m, -⟩ | ⟨m, -⟩')
MAPF='''/-! ### The map to the terms -/

open Classical in
theorem qf_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then zz else if hd u = 0 then ff (C (t1 u)) (C (t2 u)) (L (t3 u)) else
      if hd u = 1 + 1 + 1 then gg (ff zz zz (L (t3 u))) else node (pd (hd u)) (C (t2 u)) (ff zz (C (t2 u)) (L (t3 u))) cc) ∧
    ∀ s, L s = if s = 0 then cc else ff (C (ato s)) cc (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then zz else if hd u = 0 then ff (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))) else
        if hd u = 1 + 1 + 1 then gg (ff zz zz (snd (ent s (t3 u)))) else node (pd (hd u)) (fst (ent s (t2 u))) (ff zz (fst (ent s (t2 u))) (snd (ent s (t3 u)))) cc)
      (if u = 0 then cc else ff (fst (ent s (ato u))) cc (snd (ent s (tl u))))) (by unfold zz gg ff cc; odd [OFn.sig, Fn.ato, Fn.pd])
  refine ⟨fun u => fst (F u), fun u => snd (F u), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (ato_lt u0), val _ (tl_lt u0)]
/-- **The term of an expression.** -/
noncomputable def Qf (u : 𝔐.N) : 𝔐.N := qf_ex.choose u
/-- The term of a sum. -/
noncomputable def Lf (s : 𝔐.N) : 𝔐.N := qf_ex.choose_spec.choose s
theorem fn_Qf : Fn fun v : Fin 1 → 𝔐.N => Qf (v 0) := qf_ex.choose_spec.choose_spec.1
theorem fn_Lf : Fn fun v : Fin 1 → 𝔐.N => Lf (v 0) := qf_ex.choose_spec.choose_spec.2.1
theorem Qf_eq (u : 𝔐.N) : Qf u = open Classical in if u = 0 then zz else if hd u = 0 then ff (Qf (t1 u)) (Qf (t2 u)) (Lf (t3 u)) else
      if hd u = 1 + 1 + 1 then gg (ff zz zz (Lf (t3 u))) else node (pd (hd u)) (Qf (t2 u)) (ff zz (Qf (t2 u)) (Lf (t3 u))) cc := qf_ex.choose_spec.choose_spec.2.2.1 u
theorem Qf_seed : Qf (0 : 𝔐.N) = zz := by rw [Qf_eq, if_pos rfl]
theorem Qf_0 (h : u ≠ 0) (k : hd u = 0) : Qf u = ff (Qf (t1 u)) (Qf (t2 u)) (Lf (t3 u)) := by rw [Qf_eq, if_neg h, if_pos k]
/-- Stages 1 and 2: the symbol h or k, that is the node with label 0 or 1. -/
theorem Qf_m (h : u ≠ 0) (k : hd u = 1 ∨ hd u = 1 + 1) : ∃ j, (j = 0 ∨ j = 1) ∧ hd u = j + 1 ∧ Qf u = node j (Qf (t2 u)) (ff zz (Qf (t2 u)) (Lf (t3 u))) cc := by
  rcases k with k | k
  · exact ⟨0, .inl rfl, by rw [k, _root_.zero_add], by rw [Qf_eq, if_neg h, k, if_neg one_ne, if_neg three_ne.2.1.symm, show pd (1 : 𝔐.N) = 0 by rw [show (1 : 𝔐.N) = 0 + 1 by rw [_root_.zero_add], pd_succ]]⟩
  · exact ⟨1, .inr rfl, k, by rw [Qf_eq, if_neg h, k, if_neg two_ne.1, if_neg three_ne.2.2.symm, pd_succ]⟩
theorem Qf_3 (h : u ≠ 0) (k : hd u = 1 + 1 + 1) : Qf u = gg (ff zz zz (Lf (t3 u))) := by rw [Qf_eq, if_neg h, if_neg (by rw [k]; exact three_ne.1), if_pos k]
theorem Lf_nil : Lf (0 : 𝔐.N) = cc := by rw [Lf, qf_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Lf_ne (h : s ≠ 0) : Lf s = ff (Qf (ato s)) cc (Lf (tl s)) := by rw [Lf, qf_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem Qf_mv0 : Qf (mv 0 p q s) = ff (Qf p) (Qf q) (Lf s) := by rw [Qf_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv]

/-! ### Small facts on the embedding -/

theorem mid (h : j = 0 ∨ j = 1) : j ≠ 1 + 1 ∧ j ≠ 1 + 1 + 1 := by
  rcases h with rfl | rfl
  exacts [⟨two_ne.1.symm, three_ne.1.symm⟩, ⟨two_ne.2.symm, three_ne.2.1.symm⟩]
theorem kff {x' y' z' : 𝔐.N} (h : Emb (ff x y z) (ff x' y' z')) : (Emb (ff x y z) x' ∨ Emb (ff x y z) y' ∨ Emb (ff x y z) z') ∨ Emb x x' ∧ Emb y y' ∧ Emb z z' :=
  (emb_nn.mp h).imp_right fun h => h.2
/-- Into f(x′,y′,z′), with another symbol at the root. -/
theorem kxf {x' y' z' : 𝔐.N} (n : j ≠ 1 + 1) (h : Emb (node j x y z) (ff x' y' z')) : Emb (node j x y z) x' ∨ Emb (node j x y z) y' ∨ Emb (node j x y z) z' :=
  (emb_nn.mp h).resolve_right fun h => n h.1
/-- Into h(x′,y′) or k(x′,y′). -/
theorem kxm {x' y' : 𝔐.N} (h : Emb (node j x y z) (node i x' y' cc)) : (Emb (node j x y z) x' ∨ Emb (node j x y z) y') ∨ (j = i ∧ Emb x x' ∧ Emb y y') := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [.inl (.inl h), .inl (.inr h), absurd h nk_cc, .inr ⟨h.1, h.2.1, h.2.2.1⟩]
theorem kgf {x' y' z' : 𝔐.N} (h : Emb (gg x) (ff x' y' z')) : Emb (gg x) x' ∨ Emb (gg x) y' ∨ Emb (gg x) z' := kxf three_ne.2.2 h
theorem kfm {x' y' : 𝔐.N} (l : i = 0 ∨ i = 1) (h : Emb (ff x y z) (node i x' y' cc)) : Emb (ff x y z) x' ∨ Emb (ff x y z) y' := (kxm h).resolve_right fun h => (mid l).1 h.1.symm
theorem kgm {x' y' : 𝔐.N} (l : i = 0 ∨ i = 1) (h : Emb (gg x) (node i x' y' cc)) : Emb (gg x) x' ∨ Emb (gg x) y' := (kxm h).resolve_right fun h => (mid l).2 h.1.symm
/-- Into g(s), with another symbol at the root. -/
theorem kxg (n : j ≠ 1 + 1 + 1) (h : Emb (node j x y z) (gg s)) : Emb (node j x y z) s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1 n]
theorem kfg (h : Emb (ff x y z) (gg s)) : Emb (ff x y z) s := kxg three_ne.2.2.symm h
theorem kgg (h : Emb (gg x) (gg s)) : Emb (gg x) s ∨ Emb x s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, .inl h, .inr h.2.2.2]
theorem Qf_cc : ¬ Emb (Qf u) (cc : 𝔐.N) := by rw [Qf_eq]; split_ifs <;> exact nk_cc
theorem Lf_cc (h : s ≠ 0) : ¬ Emb (Lf s) (cc : 𝔐.N) := by rw [Lf_ne h]; exact nk_cc
theorem Lf_zz (h : s ≠ 0) : ¬ Emb (Lf s) (zz : 𝔐.N) := fun k => by rw [Lf_ne h] at k; exact nk_cc (kfg k)
theorem Qf_zz (h : u ≠ 0) (m : Shf u) : ¬ Emb (Qf u) (zz : 𝔐.N) := fun k => by
  rcases m with m | ⟨m, -⟩ | ⟨m, -⟩
  · rw [Qf_0 h m] at k; exact nk_cc (kfg k)
  · obtain ⟨j, l, -, e⟩ := Qf_m h m
    rw [e] at k; exact nk_cc (kxg (mid l).2 k)
  · rw [Qf_3 h m] at k; rcases kgg k with k | k <;> exact nk_cc k
/-- If ⟨0;0,q;s⟩ ≤ q′, then ⟨n;0,q;s⟩ ≤ ⟨n;0,q′;s′⟩. -/
'''
SO=open(C+'RoadWeakBaseSwapOrdNot.lean').read()
rz=cut(SO,'theorem raise_le','theorem rm_step').replace('(hu : hd u = 1) (hv : hd v = 1)','(hu : hd u = n) (hv : hd v = n)')
def rr(t):
    for a,b in [('Mgs','Fts'),('Mg','Ft'),('mgs_','fts_'),('mg_','ft_'),('sig_mgs','sig_fts'),('sig_mg','sig_ft'),('Qg','Qf'),('Lg','Lf'),('Rq','Rf'),('rq_','rf_'),('_rq','_rf'),('M_Γ','F')]: t=t.replace(a,b)
    return t
st=rr(cut(m,'/-- The four statements for a second','/-! ### The values are terms of the class'))
def rep(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
def span(t,a,b,new):
    assert t.count(a)>=1,a; i=t.index(a); j=t.index(b,i); return t[:i]+new+t[j:]
# step0
st=span(st,'  · have e := Qf_1 u0 m\n    rw [e] at h; have := khf h','/-- Sum in an expression of stage 0','''  · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
    rw [e] at h; have := kxf (mid l).1 h; rw [← e] at this; exact comp this
  · have e := Qf_3 u0 m
    rw [e] at h; have := kgf h; rw [← e] at this; exact comp this
''')
# expression in expression
st=span(st,"    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩\n    · rw [Qf_0 v0 m'] at h; exact cE_le","  · -- expression in sum",'''    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [Qf_0 v0 m'] at h; exact cE_le (S0 v0 hv hu h) (low v0)
    · -- v is at stage 1 or 2
      have S := S0 v0 hv (w := u) hu
      obtain ⟨i, l', mi, ev⟩ := Qf_m v0 m'
      rw [ev] at h; rw [e1, Qf_seed] at S
      have comp (h : Emb (Qf u) (Qf (t2 v)) ∨ Emb (Qf u) (ff zz (Qf (t2 v)) (Lf (t3 v)))) : cE u v ≠ .gt := by
        rcases h with h | h
        · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
        · refine cE_le (S h) ?_
          have := low v0; rwa [e1] at this
      rcases sh with m | ⟨m, d1⟩ | ⟨m, -⟩
      · have e := Qf_0 u0 m; rw [e] at h; have := kfm l' h; rw [← e] at this; exact comp this
      · obtain ⟨j, l, mj, e⟩ := Qf_m u0 m
        rw [e] at h
        have mu : Ft (mv 0 0 (t2 u) (t3 u)) := ft_mv.mpr ⟨.inl rfl, ft_seed, a2, a3⟩
        have eu : Qf (mv 0 0 (t2 u) (t3 u)) = ff zz (Qf (t2 u)) (Lf (t3 u)) := by rw [Qf_mv0, Qf_seed]
        rcases kxm h with h | ⟨ji, h1, h2⟩
        · rw [← e] at h; exact comp h
        · have q1 := (ih _ (t2_lt v0) _).1 a2 b2 h1
          rw [← ji] at mi
          have fin (k : cC (t3 u) (t3 v) ≠ .gt) : cE u v ≠ .gt := mv_mono u0 v0 (by rw [mj, mi]) (by rw [d1]; exact seed_le _) q1 k
          rcases kff h2 with (h | h | h) | ⟨-, -, h⟩
          · exact absurd (kfg h) nk_cc
          · rw [← eu] at h; exact raise_le u0 v0 mj mi d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h)
          · rw [← eu] at h
            obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) _).2.1 mu b3 h
            have a4 := (parts (mv_ne 0 0 (t2 u) (t3 u))).2.2.2
            rw [t3_mv] at a4
            exact fin (cC_trans a4 (cC_trans (one_mono k) (one_le_sum s0 ((fts_iff.mp b3).resolve_left s0).1)))
          · exact fin ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h)
      · have e := Qf_3 u0 m
        rw [e] at h; have := kgm l' h; rw [← e] at this; exact comp this
    · -- v is at stage 3
      have S {w : 𝔐.N} (hw : Ft w) (h : Emb (Qf w) (ff zz zz (Lf (t3 v)))) : cE w (mv 0 0 0 (t3 v)) ≠ .gt :=
        step0 ft_seed ft_seed b3 (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (t3_lt v0)) hw (by rw [Qf_seed]; exact h)
      have l : cE (mv 0 0 0 (t3 v)) v ≠ .gt := mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, cC_refl]; simp)
      have into (h : Emb (Qf u) (ff zz zz (Lf (t3 v)))) : cE u v ≠ .gt := cE_le (S hu h) l
      rw [Qf_3 v0 m'] at h
      rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
      · have e := Qf_0 u0 m
        rw [e] at h; have := kfg h; rw [← e] at this; exact into this
      · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
        rw [e] at h; have := kxg (mid l).2 h; rw [← e] at this; exact into this
      · have e := Qf_3 u0 m
        rw [e] at h
        rcases kgg h with h | h
        · rw [← e] at h; exact into h
        · have k := S (w := mv 0 0 0 (t3 u)) (ft_mv.mpr ⟨.inl rfl, ft_seed, ft_seed, a3⟩) (by rw [Qf_mv0, Qf_seed]; exact h)
          have g : cE (mv 0 0 0 (t3 u)) (mv 0 0 0 (t3 v)) = cC (t3 u) (t3 v) := cE_gE _ _
          rw [g] at k
          exact mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) (by rw [d2]; exact seed_le _) k
''')
# expression in sum
st=span(st,"      · rw [Qf_1 u0 m] at h drop ⊢; exact drop (khf h)","    rcases K with",'''      · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
        rw [e] at h drop ⊢; exact drop (kxf (mid l).1 h)
      · rw [Qf_3 u0 m] at h drop ⊢; exact drop (kgf h)
''')
# sum in expression
st=span(st,"    · rw [Qf_1 v0 m', e] at h; rw [e1, Qf_seed] at S","    · have l : cE",'''    · obtain ⟨i, l', -, ev⟩ := Qf_m v0 m'
      rw [ev, e] at h; rw [e1, Qf_seed] at S
      have := kfm l' h; rw [← e] at this
      rcases this with h | h
      · exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono (parts v0).2.1)
      · exact S h
''')
st=span(st,"      rcases Qf_2 v0 m' with","  · -- sum in sum",'''      rw [e, Qf_3 v0 m'] at h
      have := kfg h; rw [← e] at this; exact into this
''')
VAL='''/-! ### The values are terms -/

theorem fu_cc : Fu (cc : 𝔐.N) := Uni.fu_iff.mpr (.inl rfl)
theorem fu_ff (a : Fu x) (b : Fu y) (c : Fu z) : Fu (ff x y z) := Uni.fu_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, a, b, c⟩))))
theorem fu_gg (a : Fu x) : Fu (gg x) := Uni.fu_iff.mpr (.inr (.inr (.inr (.inr ⟨_, rfl, a⟩))))
theorem fu_Qf' (u : 𝔐.N) : (Ft u → Fu (Qf u)) ∧ (Fts u → Fu (Lf u)) := by
  refine strong1 (R := fun u => (Ft u → Fu (Qf u)) ∧ (Fts u → Fu (Lf u))) (by rdd [sig_ft.ap1, sig_fts.ap1, sig_fu.ap1, fn_Qf.app1, fn_Lf.app1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, Qf_seed]; exact fu_gg fu_cc
    obtain ⟨-, sh, a, b, c⟩ := (ft_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩
    · rw [Qf_0 u0 m]; exact fu_ff a b c
    · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
      have w := fu_ff (fu_gg fu_cc) b c
      rw [e]
      rcases l with rfl | rfl
      · exact Uni.fu_iff.mpr (.inr (.inl ⟨_, _, rfl, b, w⟩))
      · exact Uni.fu_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, b, w⟩)))
    · rw [Qf_3 u0 m]; exact fu_gg (fu_ff (fu_gg fu_cc) (fu_gg fu_cc) c)
  · by_cases u0 : u = 0
    · rw [u0, Lf_nil]; exact fu_cc
    obtain ⟨-, -, -, a, b⟩ := (fts_iff.mp h).resolve_left u0
    rw [Lf_ne u0]; exact fu_ff ((ih _ (ato_lt u0)).1 a) fu_cc ((ih _ (tl_lt u0)).2 b)

'''
of2=rr(cut(m,'/-- **If each sequence of these terms','end LogicUnity.CrossRepo.WeakBase.Ntg')).replace('ft_of_nt','ft_of_fu').replace('Nt t','Fu t').replace("(nt_Qf' _).1","(fu_Qf' _).1 (m _)")
mark2=r2(fx(mark)); i=mark2.index('/-- **RCA₀ derives')
mark2=mark2[:i].replace('hd x < sig4','(hd x = 0 ∨ ((hd x = 1 ∨ hd x = 1 + 1) ∧ t1 x = 0) ∨ (hd x = 1 + 1 + 1 ∧ t1 x = 0 ∧ t2 x = 0))').replace('unfold HfStep sig4','unfold HfStep')+'''/-- **RCA₀ derives: if no sequence in F descends, then none in M_Γ.** -/
theorem ft_mg_prv : Prv RCA (ftSent ⟹ mgSent) := prv_imp dFtN dMgN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => mg_ft (a n), b⟩
/-- **RCA₀ derives: if no sequence in K descends, then none in F.** -/
theorem kk_ft_prv : Prv RCA (kkSent ⟹ ftSent) := prv_imp dKkN dFtN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => ft_kk (a n), b⟩
/-- **RCA₀ derives: Kruskal's theorem for all terms over c, g, h, k, f implies that no sequence in F descends.** -/
theorem fu_ft_prv : Prv RCA (fuSent ⟹ ftSent) := prv_imp dGfu dFtN fun 𝔐 _ w => ft_of_fu w
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Fto.Qf_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ft_mg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kk_ft_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fu_ft_prv
'''
open(A+'RoadWeakBaseKtOrdF.lean','w').write(H2+S1+seed2+r2(fx(go))+r2(fx(cons))+sub1+T+MAPF+rz+'\n/-! ### The map reflects the embedding -/\n\n'+st+VAL+of2+mark2)
