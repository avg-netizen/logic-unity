import re
X='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBase'
def r(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a[:90]); return s.replace(a,b)
def cut(s,a,b,new):
    assert s.count(a)==1,(s.count(a),a); i=s.index(a); j=s.index(b,i); return s[:i]+new+s[j:]
if __name__=='__main__':
    s=open(X+'KtOrdK.lean').read(); s=s[s.index('namespace LogicUnity.CrossRepo.WeakBase.Kto'):]
    s=r(s,'WeakBase.Kto\n','WeakBase.Ktp\n',2); s=r(s,'Kcn Ksw Swo Kto\n','Kcn Ksw Swo Ktp\n')
    s=r(s,'open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs)','open Kto (Kk Kks kk_iff kks_iff sig_kk sig_kks root Shk sig_shk)')
    s=cut(s,'/-- The four stages. -/','open Classical in\ntheorem kk_ex','''/-- The three members w₀, w₁, w₂: stage 4, both parts the seed, and a sum of no, one, two seeds. -/
def w0 : 𝔐.N := mv sig4 0 0 0
def w1 : 𝔐.N := mv sig4 0 0 (tm (0 + 1) 0 0)
def w2 : 𝔐.N := mv sig4 0 0 (tm (0 + 1) 0 (tm (0 + 1) 0 0))
def Wm (u : 𝔐.N) : Prop := u = w0 ∨ u = w1 ∨ u = w2
theorem sig_wm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wm (v 0) := .or (Fn.eqF (.var 0) (.const _)) (.or (Fn.eqF (.var 0) (.const _)) (Fn.eqF (.var 0) (.const _)))
theorem wm_ne (h : Wm u) : u ≠ 0 := by rcases h with rfl | rfl | rfl <;> exact mv_ne _ _ _ _
theorem w_ne : (w1 : 𝔐.N) ≠ w0 ∧ (w2 : 𝔐.N) ≠ w0 ∧ (w2 : 𝔐.N) ≠ w1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have h := congrArg t3 h <;> simp only [w0, w1, w2, t3_mv] at h
  · exact tm_ne _ _ _ h
  · exact tm_ne _ _ _ h
  · have := congrArg tl h; rw [tl_tm, tl_tm] at this; exact tm_ne _ _ _ this

''')
    a=s.index('open Classical in\ntheorem kk_ex'); b=s.index('/-! ### The map to the trees -/'); t=s[a:b]
    t=r(t,'P u ↔ u = 0 ∨ u = mv','P u ↔ u = 0 ∨ Wm u ∨ u = mv')
    t=r(t,'let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv','let A (u s : 𝔐.N) : Prop := u = 0 ∨ Wm u ∨ u = mv')
    t=r(t,'[Fn.mv, sig_shk.ap1]','[Fn.mv, sig_shk.ap1, sig_wm.ap1]')
    t=t.replace('kk_ex','kp_ex')
    t=cut(t,'/-- **u is in K.** -/','theorem kks_go','''/-- **u is in K⁺.** -/
def Kp (u : 𝔐.N) : Prop := kp_ex.choose u
/-- s is a sorted sum of atoms in K⁺, with all exponents 0. -/
def Kps (s : 𝔐.N) : Prop := kp_ex.choose_spec.choose s
theorem sig_kp : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kp (v 0) := kp_ex.choose_spec.choose_spec.1
theorem sig_kps : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kps (v 0) := kp_ex.choose_spec.choose_spec.2.1
theorem kp_iff : Kp u ↔ u = 0 ∨ Wm u ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shk u ∧ Kp (t1 u) ∧ Kp (t2 u) ∧ Kps (t3 u) := kp_ex.choose_spec.choose_spec.2.2.1 u
theorem kps_iff : Kps s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Kp (ato s) ∧ Kps (tl s) := kp_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem kp_seed : Kp (0 : 𝔐.N) := kp_iff.mpr (.inl rfl)
@[simp] theorem kps_nil : Kps (0 : 𝔐.N) := kps_iff.mpr (.inl rfl)
theorem kp_wm (h : Wm u) : Kp u := kp_iff.mpr (.inr (.inl h))
theorem kp_mv (h : n < sig4) (a : Kp p) (b : Kp q) (c : Kps s) : Kp (mv n p q s) := by
  rw [kp_iff, Shk, hd_mv, t1_mv, t2_mv, t3_mv]; exact .inr (.inr ⟨rfl, h, a, b, c⟩)
''')
    i=t.index('theorem kks_go'); t=t[:i]+t[i:].replace('sig_kks','sig_kps').replace('kks_','kps_').replace('Kks','Kps').replace('Kk ','Kp ')
    t=cut(t,"theorem mg_kk' (u","theorem mg_kk (h","")
    t=t[:t.index('/-- **M_Γ is a part of K.** -/')] if '/-- **M_Γ is a part of K.** -/' in t else t[:t.index('theorem mg_kk (h')]
    t+='''theorem kk_kp' (u : 𝔐.N) : (Kk u → Kp u) ∧ (Kks u → Kps u) := by
  refine strong1 (R := fun u => (Kk u → Kp u) ∧ (Kks u → Kps u)) (by rdd [sig_kp.ap1, sig_kps.ap1, sig_kk.ap1, sig_kks.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact kp_seed
    obtain ⟨e, sh, a, b, c⟩ := (kk_iff.mp h).resolve_left u0
    exact kp_iff.mpr (.inr (.inr ⟨e, sh, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩))
  · by_cases u0 : u = 0
    · rw [u0]; exact kps_nil
    obtain ⟨o, e, g, a, b⟩ := (kks_iff.mp h).resolve_left u0
    exact kps_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **K is a part of K⁺.** -/
theorem kk_kp (h : Kk u) : Kp u := (kk_kp' u).1 h

'''
    s=s[:a]+t+s[b:]
    # map
    old='if u = 0 then atom 1 else node'; new='if u = 0 then node 1 (atom 0) (atom 0) (atom 0) else if u = w0 then atom 1 else if u = w1 then atom (1 + 1) else if u = w2 then atom (1 + 1 + 1) else node'
    s=r(s,old,new,2)
    s=cut(s,'theorem Ik_seed','theorem Jk_nil','''theorem Ik_eq (u : 𝔐.N) : Ik u = open Classical in if u = 0 then node 1 (atom 0) (atom 0) (atom 0) else if u = w0 then atom 1 else if u = w1 then atom (1 + 1) else if u = w2 then atom (1 + 1 + 1) else
    node (hd u) (Ik (t1 u)) (Ik (t2 u)) (Jk (t3 u)) := by rw [Ik, ik_ex.choose_spec.choose_spec.2.2.1]; rfl
theorem Ik_seed : Ik (0 : 𝔐.N) = node 1 (atom 0) (atom 0) (atom 0) := by rw [Ik_eq, if_pos rfl]
theorem Ik_ne (h : u ≠ 0) (k : ¬ Wm u) : Ik u = node (hd u) (Ik (t1 u)) (Ik (t2 u)) (Jk (t3 u)) := by
  rw [Ik_eq, if_neg h, if_neg fun e => k (.inl e), if_neg fun e => k (.inr (.inl e)), if_neg fun e => k (.inr (.inr e))]
theorem Ik_w0 : Ik (w0 : 𝔐.N) = atom 1 := by rw [Ik_eq, if_neg (wm_ne (.inl rfl)), if_pos rfl]
theorem Ik_w1 : Ik (w1 : 𝔐.N) = atom (1 + 1) := by rw [Ik_eq, if_neg (wm_ne (.inr (.inl rfl))), if_neg w_ne.1, if_pos rfl]
theorem Ik_w2 : Ik (w2 : 𝔐.N) = atom (1 + 1 + 1) := by rw [Ik_eq, if_neg (wm_ne (.inr (.inr rfl))), if_neg w_ne.2.1, if_neg w_ne.2.2, if_pos rfl]
/-- The tree of w₀, w₁, w₂ is an atom, not `atom 0`. -/
theorem Ik_wm (h : Wm u) : ∃ i, i ≠ 0 ∧ i < sig4 ∧ Ik u = atom i := by
  obtain ⟨-, l1, l2, l3⟩ := lt_sig4 (𝔐 := 𝔐)
  rcases h with rfl | rfl | rfl
  · exact ⟨_, one_ne, l1, Ik_w0⟩
  · exact ⟨_, two_ne.1, l2, Ik_w1⟩
  · exact ⟨_, three_ne.1, l3, Ik_w2⟩
/-- Only w₀, w₁, w₂ have an atom as tree, and different ones. -/
theorem Ik_atom (h : Ik u = atom i) : Wm u ∧ ∀ v, Ik v = atom i → v = u := by
  have only {u i : 𝔐.N} (h : Ik u = atom i) : Wm u := by
    by_contra k
    by_cases u0 : u = 0
    · rw [u0, Ik_seed] at h; exact node_ne_atom _ _ _ _ _ h
    · rw [Ik_ne u0 k] at h; exact node_ne_atom _ _ _ _ _ h
  refine ⟨only h, fun v hv => ?_⟩
  obtain ⟨c1, c2, c3⟩ := three_ne (𝔐 := 𝔐)
  rcases only h with rfl | rfl | rfl <;> rcases only hv with rfl | rfl | rfl <;> first | rfl | skip
  all_goals simp only [Ik_w0, Ik_w1, Ik_w2, atom_inj] at h hv; rw [← hv] at h
  · exact absurd h.symm two_ne.2
  · exact absurd h.symm c2
  · exact absurd h two_ne.2
  · exact absurd h.symm c3
  · exact absurd h c2
  · exact absurd h c3
''')
    s=cut(s,'theorem Ik_a0','theorem Jk_atom','''theorem Ik_a0 : ¬ Emb (Ik u) (atom 0 : 𝔐.N) := by
  rw [emb_atom]; intro h
  obtain ⟨i, i0, -, e⟩ := Ik_wm (Ik_atom h).1
  rw [e] at h; exact i0 (atom_inj.mp h)
''')
    i=s.index('theorem root {'); j=s.index('/-! ### The map reflects'); s=s[:i]+'''/-- Only the seed goes into the tree of the seed. -/
theorem Ik_sd (h : Emb (Ik u) (node 1 (atom 0) (atom 0) (atom 0))) : u = 0 := by
  by_contra u0
  rcases emb_node.mp h with h | h | h | ⟨x, y, z, e, h, -⟩
  · exact Ik_a0 h
  · exact Ik_a0 h
  · exact Ik_a0 h
  · by_cases w : Wm u
    · obtain ⟨i, -, -, k⟩ := Ik_wm w
      rw [k] at e; exact atom_ne_node _ _ _ _ _ e
    · rw [Ik_ne u0 w] at e
      obtain ⟨-, rfl, -⟩ := node_inj.mp e; exact Ik_a0 h

'''+s[j:]
    # induction
    i=s.index('/-- The four statements'); j=s.index('/-! ### The values are trees'); t=s[i:j]
    t=t.replace('sig_kks','sig_kps').replace('sig_kk.','sig_kp.').replace('Kks','Kps').replace('Kk ','Kp ').replace('kks_','kps_').replace('kk_iff','kp_iff').replace('Rk ','Rp ').replace('sig_rk','sig_rp').replace('rk_','rp_')
    k=t.index('  · -- expression in expression'); l=t.index('  · -- sum in expression'); m=t.index('  · -- sum in sum')
    t=t[:k]+'''  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    by_cases v0 : v = 0
    · rw [v0, Ik_seed] at h; exact absurd (Ik_sd h) u0
    by_cases wv : Wm v
    · obtain ⟨i, -, -, e⟩ := Ik_wm wv
      rw [e, emb_atom] at h
      rw [(Ik_atom e).2 u h, cE_refl]; simp
    obtain ⟨-, -, b1, b2, b3⟩ := ((kp_iff.mp hv).resolve_left v0).resolve_left wv
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rw [Ik_ne v0 wv] at h
    rcases emb_node.mp h with h | h | h | ⟨x, y, z, e, h1, h2, h3⟩
    · exact cE_le ((ih _ (t1_lt v0) u).1 hu b1 h) (lt_le p1)
    · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
    · obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) u).2.1 hu b3 h
      exact cE_le k (ato_le_of s0 ((kps_iff.mp b3).resolve_left s0).1 p4)
    · by_cases wu : Wm u
      · obtain ⟨i, -, -, k⟩ := Ik_wm wu
        rw [k] at e; exact absurd e (atom_ne_node _ _ _ _ _)
      obtain ⟨-, -, a1, a2, a3⟩ := ((kp_iff.mp hu).resolve_left u0).resolve_left wu
      rw [Ik_ne u0 wu] at e
      obtain ⟨m, rfl, rfl, rfl⟩ := node_inj.mp e
      exact mv_mono u0 v0 m.le ((ih _ (t1_lt v0) _).1 a1 b1 h1) ((ih _ (t2_lt v0) _).1 a2 b2 h2) ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h3)
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, Jk_nil] at h; exact absurd h Ik_a0
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (kps_iff.mp hv).resolve_left v0
    rw [Jk_ne v0] at h
    rcases emb_node.mp h with k | k | k | ⟨x, y, z, e, -, k, -⟩
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · exact absurd k Ik_a0
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((kps_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
    · by_cases u0 : u = 0
      · rw [u0]; exact seed_le _
      by_cases wu : Wm u
      · obtain ⟨i, -, -, k⟩ := Ik_wm wu
        rw [k] at e; exact absurd e (atom_ne_node _ _ _ _ _)
      rw [Ik_ne u0 wu] at e
      obtain ⟨-, -, rfl, -⟩ := node_inj.mp e
      exact absurd k Ik_a0
'''+t[l:]
    t=r(t,'''    · rw [v0, Ik_seed] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, -, -, a1, a2⟩ := (kps_iff.mp hu).resolve_left u0
    obtain ⟨-, -, b1, b2, b3⟩ := (kp_iff.mp hv).resolve_left v0
''','''    · rw [v0, Ik_seed, Jk_ne u0] at h
      rcases root h with (h | h | h) | ⟨h, -⟩
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h one_ne.symm
    by_cases wv : Wm v
    · obtain ⟨i, -, -, e⟩ := Ik_wm wv
      rw [e] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, -, -, a1, a2⟩ := (kps_iff.mp hu).resolve_left u0
    obtain ⟨-, -, b1, b2, b3⟩ := ((kp_iff.mp hv).resolve_left v0).resolve_left wv
''')
    t=r(t,'rw [e, Ik_ne v0] at h','rw [e, Ik_ne v0 wv] at h')
    s=s[:i]+t+s[j:]
    i=s.index('/-! ### The values are trees'); t=s[i:]
    for x,y in (('sig_kks','sig_kps'),('sig_kk.','sig_kp.'),('Kks','Kps'),('Kk ','Kp '),('kks_','kps_'),('kk_iff','kp_iff'),('kk_of_kt','kp_of_kt'),('sequence in K descends','sequence in K⁺ descends'),('### K as one','### K⁺ as one'),('system K descends','system K⁺ descends'),
      ('hx_iff','hz_iff'),('sig_hx','sig_hz'),('Hx','Hz'),('HStep','HzStep'),('dKkLt','dKpLt'),('dKkN','dKpN'),('dKk','dKp'),('kkSent','kpSent'),('kt_kk_prv','kt_kp_prv')): t=t.replace(x,y)
    t=r(t,'rw [u0, Ik_seed]; exact tr_atom.mpr l1','rw [u0, Ik_seed]; exact tr_node.mpr ⟨l1, tr_atom.mpr l0, tr_atom.mpr l0, tr_atom.mpr l0⟩\n    by_cases wu : Wm u\n    · obtain ⟨i, -, l, e⟩ := Ik_wm wu\n      rw [e]; exact tr_atom.mpr l')
    t=r(t,'(kp_iff.mp h).resolve_left u0\n    rw [Ik_ne u0]','((kp_iff.mp h).resolve_left u0).resolve_left wu\n    rw [Ik_ne u0 wu]')
    t=r(t,'(k = 0 ∧ (x = 0 ∨ x = mv','(k = 0 ∧ (x = 0 ∨ (x = w0 ∨ x = w1 ∨ x = w2) ∨ x = mv')
    t=r(t,'unfold HzStep sig4;','unfold HzStep w0 w1 w2 sig4;')
    t=r(t,'show (hd x < sig4) = Shk x from rfl]','show (hd x < sig4) = Shk x from rfl, show (x = w0 ∨ x = w1 ∨ x = w2) = Wm x from rfl]')
    i=t.index('/-- **RCA₀ derives: if no sequence in K⁺ descends') if '/-- **RCA₀ derives: if no sequence in K⁺ descends' in t else t.index('/-- **RCA₀ derives: if no')
    j=t.index('/-- **RCA₀ derives: Kruskal')
    t=t[:i]+'''/-- **RCA₀ derives: if no sequence in K⁺ descends, then none in K.** -/
theorem kp_kk_prv : Prv RCA (kpSent ⟹ kkSent) := prv_imp dKpN dKkN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => kk_kp (a n), b⟩
'''+t[j:]
    t=t.replace('Kto.Ik_refl','Ktp.Ik_refl').replace('Uni.kk_mg_prv','Uni.kp_kk_prv')
    s=s[:s.index('/-! ### The values are trees')]+t
    s=s.replace('for u, v in K.','for u, v in K⁺.').replace('### The system K -/','### The system K⁺ -/')
    s='''import LogicUnity.CrossRepo.RoadWeakBaseKtOrdK

/-!
# WEAK BASE, the lower side for Kruskal's theorem over Σ with all four atoms: the system K⁺, the map to the trees, and ktSent ⟹ kpSent over RCA₀

The proofs follow `RoadWeakBaseKtOrdK`; new are three members and the values that belong to them.
* **`Kp u`**: u is in K⁺: the seed, or ⟨n;p,q;s⟩ with n < 4, with p, q in K⁺ and s a sorted sum of atoms in K⁺ (`Kps`), **or one of w₀, w₁, w₂ = ⟨4;0,0;s⟩ with s a sum of no, one, two seeds** (`Wm`). `kk_kp`: K is a part of K⁺.
* `Ik u`, `Jk s`: the tree of an expression and of a sum: **the seed ↦ b₁(a₀,a₀,a₀), w_i ↦ a_{i+1}**, ⟨n;p,q;s⟩ ↦ b_n(p, q, s), the empty sum ↦ a₀, (a) :: r ↦ b₀(a, a₀, r).
* **`Ik_refl`**: if Ik u is embedded in Ik v, then u ≤ v, for u, v in K⁺.
* **`kp_of_kt`, `Uni.kt_kp_prv`: RCA₀ derives ktSent ⟹ kpSent**: Kruskal's theorem for the trees over Σ implies that no sequence in K⁺ descends. `Uni.kp_kk_prv`: RCA₀ derives kpSent ⟹ kkSent.

Not here: the converse kpSent ⟹ ktSent; whether kkSent implies kpSent; anything on the order type.
-/

'''+s
    open('RoadWeakBaseKtUpLow.lean','w').write(s)
