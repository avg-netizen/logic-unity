import re,sys
C='lean/LogicUnity/CrossRepo/';A='lanes/main/agents-2026-12-23/kt-order/scratch/'
s=open(C+'RoadWeakBaseNtOrdSys.lean').read(); m=open(C+'RoadWeakBaseNtOrdMap.lean').read()
def cut(t,a,b):
    i=t.index(a); return t[i:t.index(b,i)]
def ren(t):
    for a,b in [('Mgs','Kks'),('mgs_','kks_'),('Mg','Kk'),('mg_','kk_'),('mgSent','kkSent'),('Shg','Shk'),('shg','shk'),('Gx','Hx'),('gx','hx'),('GStep','HStep'),('Ntg','Kto'),('M_Γ','K')]: t=re.sub(r'(?<![A-Za-z])'+a if a not in('Mg','Mgs','mg_','mgs_','Shg','shg','Gx','gx') else a,b,t)
    return t
fx=lambda t:t.replace('sig_mg','sig_kk')
H='''import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap
import LogicUnity.CrossRepo.RoadWeakBaseLinKt

/-!
# WEAK BASE, the lower side for Kruskal's theorem over Σ: the system K, the map to the trees, and ktSent ⟹ kkSent over RCA₀

Expressions ⟨n;p,q;s⟩ with the comparator `cE`, all exponents 0, as for M, M_ℓ and M_Γ, with four stages and no condition on the parts.
* **`Kk u`**: u is in K: the seed, or ⟨n;p,q;s⟩ with n < 4, with p, q in K and s a sorted sum of atoms in K (`Kks`). **`mg_kk`**: M_Γ is a part of K.
* `Ik u`, `Jk s`: the tree of an expression and of a sum, with atoms a₀, …, a₃ and labels b₀, …, b₃: the seed ↦ a₁, **⟨n;p,q;s⟩ ↦ b_n(p, q, s)**, the empty sum ↦ a₀, (a) :: r ↦ b₀(a, a₀, r).
* **`Ik_refl`**: if Ik u is embedded in Ik v, then u ≤ v, for u, v in K.
* **`kk_of_kt`, `Uni.kt_kk_prv`: RCA₀ derives ktSent ⟹ kkSent**: Kruskal's theorem for the trees over Σ implies that no sequence in K descends. **`kk_mg_prv`**: RCA₀ derives kkSent ⟹ mgSent.

The paper (`fu-order/PROOF.md`) has three more members w₀, w₁, w₂ of K, for the atoms a₁, a₂, a₃; they are not here, so this is K without them. Not here: the converse kkSent ⟹ ktSent; anything on the order type.
-/

namespace LogicUnity.CrossRepo.WeakBase.Kto
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le)
open NxE.Clo (cC_lt0)
open Cml (seed_lt)
open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system K -/

/-- The four stages. -/
def Shk (u : 𝔐.N) : Prop := hd u < sig4
theorem sig_shk : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shk (v 0) := by unfold Shk sig4; odd []

'''
sysd=ren(cut(s,'open Classical in\ntheorem mg_ex','@[simp] theorem mg_seed'))
seed=ren(cut(s,'@[simp] theorem mg_seed','theorem mg_mv'))
seed+='''theorem kk_mv : Kk (mv n p q s) ↔ n < sig4 ∧ Kk p ∧ Kk q ∧ Kks s := by
  rw [kk_iff, Shk, hd_mv, t1_mv, t2_mv, t3_mv]; simp
'''
go=ren(cut(s,'theorem mgs_go','/-! ### M_ℓ in'))
cons=ren(cut(s,'theorem mgs_one','/-- **Γ is in'))
sub=cut(s,"theorem ml_mg' (u",'theorem top_all')
sub=re.sub(r'\bMl\b','XX',sub); sub=re.sub(r'\bMls\b','YY',sub); sub=re.sub(r'\b(sig_)?ml(s?)(_iff|\b)',lambda k:(k[1]or'')+'xx'+k[2]+k[3],sub)
sub=ren(sub.replace("ml_mg","ZZ").replace('M_ℓ','WW'))
sub=sub.replace('XX','Mg').replace('YY','Mgs').replace('xx','mg').replace('ZZ','mg_kk').replace('WW','M_Γ')
i=sub.index('    rcases sh with'); j=sub.index('  · by_cases u0',i)
sub=sub[:i]+'''    show hd u < sig4
    obtain ⟨l0, l1, l2, -⟩ := lt_sig4 (𝔐 := 𝔐)
    rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m] <;> assumption
'''+sub[j:]
MAP='''/-! ### The map to the trees -/

open Classical in
theorem ik_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then atom 1 else node (hd u) (C (t1 u)) (C (t2 u)) (L (t3 u))) ∧
    ∀ s, L s = if s = 0 then atom 0 else node 0 (C (ato s)) (atom 0) (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then atom 1 else node (hd u) (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))))
      (if u = 0 then atom 0 else node 0 (fst (ent s (ato u))) (atom 0) (snd (ent s (tl u))))) (by odd [OFn.sig, Fn.ato])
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
/-- **The tree of an expression.** -/
noncomputable def Ik (u : 𝔐.N) : 𝔐.N := ik_ex.choose u
/-- The tree of a sum. -/
noncomputable def Jk (s : 𝔐.N) : 𝔐.N := ik_ex.choose_spec.choose s
theorem fn_Ik : Fn fun v : Fin 1 → 𝔐.N => Ik (v 0) := ik_ex.choose_spec.choose_spec.1
theorem fn_Jk : Fn fun v : Fin 1 → 𝔐.N => Jk (v 0) := ik_ex.choose_spec.choose_spec.2.1
theorem Ik_seed : Ik (0 : 𝔐.N) = atom 1 := by rw [Ik, ik_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem Ik_ne (h : u ≠ 0) : Ik u = node (hd u) (Ik (t1 u)) (Ik (t2 u)) (Jk (t3 u)) := by rw [Ik, ik_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem Jk_nil : Jk (0 : 𝔐.N) = atom 0 := by rw [Jk, ik_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Jk_ne (h : s ≠ 0) : Jk s = node 0 (Ik (ato s)) (atom 0) (Jk (tl s)) := by rw [Jk, ik_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem Ik_a0 : ¬ Emb (Ik u) (atom 0 : 𝔐.N) := by
  rw [emb_atom]
  by_cases u0 : u = 0
  · rw [u0, Ik_seed, atom_inj]; exact one_ne
  · rw [Ik_ne u0]; exact node_ne_atom _ _ _ _ _
theorem Jk_atom (h : s ≠ 0) : ¬ Emb (Jk s) (atom i) := by rw [emb_atom, Jk_ne h]; exact node_ne_atom _ _ _ _ _
theorem root {a' b' c' : 𝔐.N} (h : Emb (node i a b c) (node j a' b' c')) : (Emb (node i a b c) a' ∨ Emb (node i a b c) b' ∨ Emb (node i a b c) c') ∨ (i = j ∧ Emb a a' ∧ Emb b b' ∧ Emb c c') := by
  rcases emb_node.mp h with h | h | h | ⟨x, y, z, e, h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := node_inj.mp e; exact .inr ⟨rfl, h⟩

/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rk (v u : 𝔐.N) : Prop := (Kk u → Kk v → Emb (Ik u) (Ik v) → cE u v ≠ .gt) ∧ (Kk u → Kks v → Emb (Ik u) (Jk v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (Kks u → Kk v → Emb (Jk u) (Ik v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧ (Kks u → Kks v → Emb (Jk u) (Jk v) → cC u v ≠ .gt)
theorem sig_rk : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rk (v 0) (v 1) := by
  unfold Rk tm; odd [ofn_cE.app2, ofn_cC.app2, sig_kk.ap1, sig_kks.ap1, sig_emb.ap2, fn_Ik.app1, fn_Jk.app1, Fn.ato]

theorem rk_step (ih : ∀ v', v' < v → ∀ u : 𝔐.N, Rk v' u) (u : 𝔐.N) : Rk v u := by
  refine ⟨fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    obtain ⟨-, -, a1, a2, a3⟩ := (kk_iff.mp hu).resolve_left u0
    have e := Ik_ne u0
    by_cases v0 : v = 0
    · rw [v0, Ik_seed, emb_atom, e] at h; exact absurd h (node_ne_atom _ _ _ _ _)
    obtain ⟨-, -, b1, b2, b3⟩ := (kk_iff.mp hv).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rw [e, Ik_ne v0] at h
    rcases root h with (h | h | h) | ⟨m, h1, h2, h3⟩
    · rw [← e] at h; exact cE_le ((ih _ (t1_lt v0) u).1 hu b1 h) (lt_le p1)
    · rw [← e] at h; exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
    · rw [← e] at h
      obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) u).2.1 hu b3 h
      exact cE_le k (ato_le_of s0 ((kks_iff.mp b3).resolve_left s0).1 p4)
    · exact mv_mono u0 v0 m.le ((ih _ (t1_lt v0) _).1 a1 b1 h1) ((ih _ (t2_lt v0) _).1 a2 b2 h2) ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h3)
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, Jk_nil] at h; exact absurd h Ik_a0
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (kks_iff.mp hv).resolve_left v0
    rw [Jk_ne v0] at h
    have K : Emb (Ik u) (Ik (ato v)) ∨ Emb (Ik u) (Jk (tl v)) := by
      by_cases u0 : u = 0
      · rw [u0, Ik_seed] at h ⊢
        rcases emb_node.mp h with h | h | h | ⟨x, y, z, h, -⟩
        · exact .inl h
        · exact absurd (atom_inj.mp (emb_atom.mp h)) one_ne
        · exact .inr h
        · exact absurd h (atom_ne_node _ _ _ _ _)
      have e := Ik_ne u0
      rw [e] at h
      rcases root h with (h | h | h) | ⟨-, -, h, -⟩
      · rw [← e] at h; exact .inl h
      · rw [← e] at h; exact absurd h Ik_a0
      · rw [← e] at h; exact .inr h
      · exact absurd h Ik_a0
    rcases K with k | k
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((kks_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Ik_seed] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, -, -, a1, a2⟩ := (kks_iff.mp hu).resolve_left u0
    obtain ⟨-, -, b1, b2, b3⟩ := (kk_iff.mp hv).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    have e := Jk_ne u0
    rw [e, Ik_ne v0] at h
    rcases root h with (h | h | h) | ⟨-, h, -, -⟩
    · rw [← e] at h; exact cC_trans ((ih _ (t1_lt v0) u).2.2.1 hu b1 h) (one_mono (lt_le p1))
    · rw [← e] at h; exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono p2)
    · rw [← e] at h; exact cC_trans ((ih _ (t3_lt v0) u).2.2.2 hu b3 h) p4
    · have l := (cE_T3 _ (t1 v) _).2.2.1 ((ih _ (t1_lt v0) _).1 a1 b1 h) p1
      rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, l]; simp
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Jk_nil] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, d, -, a1, a2⟩ := (kks_iff.mp hu).resolve_left u0
    obtain ⟨o', d', -, b1, b2⟩ := (kks_iff.mp hv).resolve_left v0
    have x : xp u = 0 := by rw [d, xp_tm]
    have x' : xp v = 0 := by rw [d', xp_tm]
    have e := Jk_ne u0
    rw [e, Jk_ne v0] at h
    rcases root h with (h | h | h) | ⟨-, h1, -, h3⟩
    · rw [← e] at h; exact cC_trans ((ih _ (ato_lt v0) u).2.2.1 hu b1 h) (one_le_sum v0 o')
    · rw [← e] at h; exact absurd h (Jk_atom u0)
    · rw [← e] at h; exact cC_trans ((ih _ (tl_lt v0) u).2.2.2 hu b2 h) (by rw [tl_lt_self (kks_go hv) v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o', x, x', cN_refl]
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _).1 a1 b1 h1) fun _ => by simp) fun _ => (ih _ (tl_lt v0) _).2.2.2 a2 b2 h3
theorem rk_all (v u : 𝔐.N) : Rk v u := strong2 (R := fun v u => Rk v u) sig_rk (fun _ ih u => rk_step ih u) v u
/-- **If the tree of u is embedded in the tree of v, then u ≤ v.** -/
theorem Ik_refl (hu : Kk u) (hv : Kk v) (h : Emb (Ik u) (Ik v)) : cE u v ≠ .gt := (rk_all v u).1 hu hv h

/-! ### The values are trees over Σ -/

theorem tr_Ik' (u : 𝔐.N) : (Kk u → Tr sig4 sig4 (Ik u)) ∧ (Kks u → Tr sig4 sig4 (Jk u)) := by
  obtain ⟨l0, l1, -, -⟩ := lt_sig4 (𝔐 := 𝔐)
  refine strong1 (R := fun u => (Kk u → Tr sig4 sig4 (Ik u)) ∧ (Kks u → Tr sig4 sig4 (Jk u))) (by rdd [sig_kk.ap1, sig_kks.ap1, (sig_tr (P := sig4) (Q := sig4)).ap1, fn_Ik.app1, fn_Jk.app1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, Ik_seed]; exact tr_atom.mpr l1
    obtain ⟨-, m, a, b, c⟩ := (kk_iff.mp h).resolve_left u0
    rw [Ik_ne u0]; exact tr_node.mpr ⟨m, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩
  · by_cases u0 : u = 0
    · rw [u0, Jk_nil]; exact tr_atom.mpr l0
    obtain ⟨-, -, -, a, b⟩ := (kks_iff.mp h).resolve_left u0
    rw [Jk_ne u0]; exact tr_node.mpr ⟨l0, (ih _ (ato_lt u0)).1 a, tr_atom.mpr l0, (ih _ (tl_lt u0)).2 b⟩

'''
ofnt=cut(m,'/-- **If each sequence of these terms','end LogicUnity.CrossRepo.WeakBase.Ntg')
ofnt=ren(ofnt).replace('kk_of_nt','kk_of_kt').replace('(w : GoodPairs {t : 𝔐.N | Nt t} Emb)','(w : KT 𝔐 sig4 sig4)').replace('fn_Qg','fn_Ik').replace("(nt_Qg' _).1","(tr_Ik' _).1 (m _)").replace('Qg_refl','Ik_refl').replace('sequence of these terms','sequence of trees over Σ')
mark=ren(cut(s,'/-! ### M_Γ as one class','/-! ### On ℕ -/'))
mark=mark.replace('show (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) gam = .gt)) =','show (hd x < sig4) =').replace('(hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) gam = .gt))','hd x < sig4').replace('unfold HStep gam','unfold HStep sig4')
i=mark.index('/-- **RCA₀ derives'); 
mark=mark[:i]+'''/-- **RCA₀ derives: if no sequence in K descends, then none in M_Γ.** -/
theorem kk_mg_prv : Prv RCA (kkSent ⟹ mgSent) := prv_imp dKkN dMgN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => mg_kk (a n), b⟩
/-- **RCA₀ derives: Kruskal's theorem for the trees over Σ implies that no sequence in K descends.** -/
theorem kt_kk_prv : Prv RCA (ktSent ⟹ kkSent) := prv_imp dKt dKkN fun 𝔐 _ w => kk_of_kt w
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Kto.Ik_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kk_mg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kt_kk_prv
'''
open(A+'RoadWeakBaseKtOrdK.lean','w').write(H+fx(sysd+seed+go+cons)+sub.replace('sig_mg.ap1, sig_mgs.ap1]','sig_kk.ap1, sig_kks.ap1]')+MAP+fx(ofnt+mark.replace('dHx','dHxK')))
