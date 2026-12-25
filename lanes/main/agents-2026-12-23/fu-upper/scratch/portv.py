from port import r,X
s=open(X+'SwapOrdVal.lean').read()
j=s.index('namespace')
s='''import LogicUnity.CrossRepo.RoadWeakBaseFuUpName
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdF

/-!
# WEAK BASE, the upper side for all terms over c, g, h, k, f, part 2: the values of the names, in the system F

In every model of RCA₀. The proofs follow `RoadWeakBaseSwapOrdVal`, step by step; new are the four kinds of names, the condition `Iv`, and what depends on them (`A2_ge`, `bd_A`, `V_down`, `nm_top5`, `ft_V`).
* `mE b`: the value of a box; `A i W`: the sum of the values of the boxes of W with i free places, for i = 0 with the atom 0 added. `aa`: the value of h[free, free] and of k[free, free].
* **`V W`**: ⟨0; G(A₂), G(A₁); A₀⟩ if A₃ is empty. Otherwise ⟨1; 0, G(A₁); A₀⟩ if A₂ is empty, ⟨2; 0, G(A₁); A₀⟩ if A₂ ≡ [aa], and ⟨3; 0, 0; A₀⟩ in all other cases.
* `Nm W`: for W and each name in it: with a box with three free places there is only this one, and A₂ is empty, or ≡ [aa], or ≡ [aa, aa] with A₁ empty.
* **`V_quo5`**: for such names W and t ≠ c in S(W): V(W/t) < V(W), and W/t is such a name. `nm_top5`: the quotients of `top5` are such names.
* `ft_V`: the values are in F.
-/

'''+s[j:]
s=r(s,'WeakBase.Wob.Fo\n','WeakBase.Wob.Ff\n',2)
s=r(s,'open RCA0 Ktc Kcn Ksw Swo\nopen Uni (Fou fo_iff sig_noK)','open RCA0 Ktc Kcn Ksw\nopen Swo (bh)\nopen Uni (fu_iff)\nopen Fto (Ft Fts ft_iff fts_iff sig_ft sig_fts ft_mv ft_seed fts_nil)')
# values
a=s.index('open Classical in\n/-- The value from the table'); b=s.index('open Classical in\ntheorem tb_ex')
s=s[:a]+'''/-- The value of the empty name, and the value of h[free, free] and k[free, free], as closed terms. -/
noncomputable def ee : 𝔐.N := mv 0 (gE 0) (gE 0) (cons (at' 0) 0)
noncomputable def aa : 𝔐.N := gE (cons (at' ee) 0)
open Classical in
/-- The value from the table. -/
noncomputable def Vt (c : 𝔐.N) : 𝔐.N := if pr 3 c = 0 then mv 0 (gE (pr 2 c)) (gE (pr 1 c)) (pr 0 c) else if pr 2 c = 0 then mv 1 0 (gE (pr 1 c)) (pr 0 c) else
  if cC (pr 2 c) (cons (at' aa) 0) = .eq then mv (1 + 1) 0 (gE (pr 1 c)) (pr 0 c) else mv (1 + 1 + 1) 0 0 (pr 0 c)
theorem fn_Vt : Fn fun v : Fin 1 → 𝔐.N => Vt (v 0) := by unfold Vt gE; odd [Fn.mv, (fn_pr _).app1, OFn.sig, ofn_cC.app2]
'''+s[b:]
a=s.index('theorem V_def (W'); b=s.index('theorem A_nil')
s=s[:a]+'''theorem V_def (W : 𝔐.N) : V W = if A 3 W = 0 then mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) else if A 2 W = 0 then mv 1 0 (gE (A 1 W)) (A 0 W) else
  if cC (A 2 W) (cons (at' aa) 0) = .eq then mv (1 + 1) 0 (gE (A 1 W)) (A 0 W) else mv (1 + 1 + 1) 0 0 (A 0 W) := rfl
theorem VF0 (h : A 3 W = 0) : V W = mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := by rw [V_def, if_pos h]
theorem VF1 (h : A 3 W ≠ 0) (k : A 2 W = 0) : V W = mv 1 0 (gE (A 1 W)) (A 0 W) := by rw [V_def, if_neg h, if_pos k]
theorem ne_of_eq (k : cC s (cons a 0) = .eq) : s ≠ 0 := by rintro rfl; rw [cC_zero (cons_ne _ _)] at k; cases k
theorem VF2 (h : A 3 W ≠ 0) (k : cC (A 2 W) (cons (at' aa) 0) = .eq) : V W = mv (1 + 1) 0 (gE (A 1 W)) (A 0 W) := by rw [V_def, if_neg h, if_neg (ne_of_eq k), if_pos k]
theorem VF3 (h : A 3 W ≠ 0) (k : A 2 W ≠ 0) (l : cC (A 2 W) (cons (at' aa) 0) ≠ .eq) : V W = mv (1 + 1 + 1) 0 0 (A 0 W) := by rw [V_def, if_neg h, if_neg k, if_neg l]
'''+s[b:]
a=s.index('theorem V_pos'); b=s.index('theorem V_shape')
s=s[:a]+'''theorem V_pos (h : A 3 W ≠ 0) : 0 < hd (V W) := by
  by_cases k : A 2 W = 0
  · rw [VF1 h k, hd_mv]; exact Ktc.zero_lt_one'
  by_cases l : cC (A 2 W) (cons (at' aa) 0) = .eq
  · rw [VF2 h l, hd_mv]; exact _root_.zero_le.trans_lt (lt_succ_self _)
  · rw [VF3 h k l, hd_mv]; exact _root_.zero_le.trans_lt (lt_succ_self _)
'''+s[b:]
# V0, bh, Iv, bd_A
a=s.index('/-- The value of h[free, free]. -/'); b=s.index('/-! ### Names -/')
s=s[:a]+'''theorem V_ee : V (0 : 𝔐.N) = ee := by obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐); rw [VF0 a3, a0, a1, a2]; rfl
/-- The values of h[free, free] and k[free, free]. -/
theorem mu_bh : mu V (bh : 𝔐.N) = cons (at' ee) 0 := by
  have : pd (1 : 𝔐.N) = 0 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]
  simp only [mu, bh, t1_node, t2_node, t3_node, ad, if_true, if_neg one_ne, this, ins_nil, V_ee]
theorem mu_bk : mu V (bk : 𝔐.N) = cons (at' ee) 0 := by
  have : pd (1 : 𝔐.N) = 0 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]
  simp only [mu, bk, t1_node, t2_node, t3_node, ad, if_true, if_neg one_ne, this, ins_nil, V_ee]
theorem mE_bh : mE (bh : 𝔐.N) = aa := by rw [mE, mu_bh]; rfl
theorem mE_bk : mE (bk : 𝔐.N) = aa := by rw [mE, mu_bk]; rfl
/-- The sum of two atoms `aa`. -/
noncomputable def dd : 𝔐.N := ins (at' aa) (cons (at' aa) 0)

/-- With a box with three free places there is only this one; besides, A₂ is empty, or ≡ [aa], or ≡ [aa, aa], and then there is no box with one free place. -/
def Iv (W : 𝔐.N) : Prop := A 3 W ≠ 0 → A 3 W = cons (at' (gE 0)) 0 ∧ (A 2 W = 0 ∨ cC (A 2 W) (cons (at' aa) 0) = .eq ∨ (cC (A 2 W) dd = .eq ∧ A 1 W = 0))
theorem sig_iv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Iv (v 0) := by unfold Iv; simp only [ne_eq]; odd [(fn_A _).app1, OFn.sig, ofn_cC.app2]
theorem bd_eq (h : cC s r = .eq) (k : Bd r u) : Bd s u := (cC_T3 s r _).2.2.1 (by rw [h]; simp) k
theorem dd_ne : cC (dd : 𝔐.N) (cons (at' aa) 0) ≠ .eq := ins_ne_one (cons_ne _ _) _ _
/-- `aa` is below each value of a stage above 0. -/
theorem bd_aa (a3 : A 3 W ≠ 0) : Bd (cons (at' aa) 0) (V W) := by
  rw [← ins_nil, bd_ins, cT_lt, aa, ← bd_V, ← ins_nil, bd_ins, cT_lt, ← V_ee]
  exact ⟨⟨V0_lt (V_ne W) (V_pos a3), bd_nil _⟩, bd_nil _⟩
/-- **The atoms of the sums of W are below V(W).** -/
theorem bd_A (h : Iv W) {k : ℕ} (l : k < 3) : Bd (A k W) (V W) := by
  obtain ⟨p1, p2, p3, p4⟩ := parts (V_ne W)
  rw [V_t3] at p3 p4
  have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  -- the second part, when it is G(A₁)
  have two (e : t2 (V W) = gE (A 1 W)) : Bd (A 1 W) (V W) := by
    rw [e] at p2 p3
    refine (bd_V _ _).mpr ?_
    have := fun e => A0_ne W (p3 e)
    revert p2 this; cases cE (gE (A 1 W)) (V W) <;> simp
  rcases h0 with rfl | rfl | rfl
  · have b := A0_one (V_ne W) W
    change cC (A 0 W) (cons (at' (V W)) 0) ≠ .gt at p4
    revert p4 b; unfold Bd; cases cC (A 0 W) (cons (at' (V W)) 0) <;> simp
  · by_cases a3 : A 3 W = 0
    · exact two (by rw [VF0 a3, t2_mv])
    rcases (h a3).2 with a2 | a2 | ⟨-, a1⟩
    · exact two (by rw [VF1 a3 a2, t2_mv])
    · exact two (by rw [VF2 a3 a2, t2_mv])
    · rw [a1]; exact bd_nil _
  · by_cases a3 : A 3 W = 0
    · refine (bd_V _ _).mpr ?_
      rwa [show t1 (V W) = gE (A 2 W) by rw [VF0 a3, t1_mv]] at p1
    rcases (h a3).2 with a2 | a2 | ⟨a2, -⟩
    · rw [a2]; exact bd_nil _
    · exact bd_eq a2 (bd_aa a3)
    · refine bd_eq a2 (bd_ins.mpr ⟨?_, bd_aa a3⟩)
      have := bd_aa a3
      rw [← ins_nil] at this; exact (bd_ins.mp this).1

'''+s[b:]
# A2
a=s.index('theorem fr2 (h'); b=s.index('/-- **From the sums to the values.** -/')
s=s[:a]+'''theorem fr2 (h : fr b = 2) : cE aa (mE b) ≠ .gt := by
  have k (p : 𝔐.N) : cC (cons (at' ee) 0) (ins (at' (V p)) 0) ≠ .gt := by
    rw [ins_nil, cC_cons, cT_at, cC_refl]
    have := V0_le p
    rw [V_ee] at this
    revert this; cases cE ee (V p) <;> simp
  rw [aa, mE, cE_gE, mu]
  unfold fr at h
  split_ifs at h with a b c c b c c <;> first | omega | skip
  · rw [a, b, ad_zero, ad_zero, ad_ne c]; exact k _
  · rw [a, c, ad_zero, ad_zero, ad_ne b]; exact k _
  · rw [b, c, ad_zero, ad_zero, ad_ne a]; exact k _
/-- Equal terms put into the same sum give ≡. -/
theorem ins_eq {d e : 𝔐.N} (h : cT d e = .eq) (s : 𝔐.N) : cC (ins d s) (ins e s) = .eq := by
  refine strong1 (R := fun s => cC (ins d s) (ins e s) = .eq) ((ofn_cC.app2 (fn_ins.app2 (.const _) (.var 0)) (fn_ins.app2 (.const _) (.var 0))).sig .eq) (fun s ih => ?_) s
  by_cases hs : s = 0
  · rw [hs, ins_nil, ins_nil, cC_cons, h, sel_eq, cC_refl]
  have T := cT_T3 d e (hd s)
  have T' := cT_T3 e d (hd s)
  have h' : cT e d = .eq := by rw [cT_swap, h]; rfl
  by_cases k : cT d (hd s) = .gt
  · have k' : cT e (hd s) = .gt := by
      by_contra c
      exact T.1 (by rw [h]; simp) c k
    rw [ins_gt hs k, ins_gt hs k', cC_cons, h, sel_eq, cC_refl]
  · have k' : cT e (hd s) ≠ .gt := T'.1 (by rw [h']; simp) k
    rw [ins_le hs k, ins_le hs k', cC_cons, cT_refl, sel_eq]; exact ih _ (tl_lt hs)
/-- **A₂ is empty, or ≡ [aa], or at least [aa, aa].** -/
theorem A2_ge (W : 𝔐.N) : A 2 W = 0 ∨ cC (A 2 W) (cons (at' aa) 0) = .eq ∨ cC dd (A 2 W) ≠ .gt := by
  refine strong1 (R := fun W => A 2 W = 0 ∨ cC (A 2 W) (cons (at' aa) 0) = .eq ∨ cC dd (A 2 W) ≠ .gt)
    (.or (Fn.eqF (fn_A 2) (.const _)) (.or ((ofn_cC.app2 (fn_A 2) (.const _)).sig .eq) ((ofn_cC.app2 (.const _) (fn_A 2)).sig .gt).not)) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h]; exact .inl A_nil.2.2.1
  rw [A_ne h (by omega)]; split_ifs with f
  · right
    have g : cT (at' aa) (at' (mE (hd W))) ≠ .gt := by rw [cT_at]; exact fr2 f
    -- [aa] ≤ s gives [aa, aa] ≤ s with the new atom
    have up {s : 𝔐.N} (k : cC (cons (at' aa) 0) s ≠ .gt) : cC dd (ins (at' (mE (hd W))) s) ≠ .gt := by
      refine cC_trans (y := ins (at' aa) s) (by rw [dd, ins_cmp]; exact k) ?_
      cases c : cT (at' aa) (at' (mE (hd W)))
      · rw [ins_lt c]; simp
      · rw [ins_eq c]; simp
      · exact absurd c g
    rcases ih _ (tl_lt h) with e | e | e
    · rw [e, ins_nil]
      cases c : cT (at' aa) (at' (mE (hd W)))
      · right
        rw [dd, ins_le (cons_ne _ _) (by rw [hd_cons, cT_refl]; simp), hd_cons, cC_cons, c]; simp
      · left; rw [cC_cons, cT_swap, c]; simp [cC_refl]
      · exact absurd c g
    · exact .inr (up (by rw [cC_swap, e]; simp))
    · refine .inr (up (cC_trans ?_ e))
      exact one_le_ins _ _
  · exact ih _ (tl_lt h)

'''+s[b:]
# V_down: kinds with A3
a=s.index('    · obtain ⟨e1, e2⟩ := i2 a2\n'); b=s.index('/-- **V(W/t) < V(W)**, and W/t')
s=s[:a]+'''    -- from here on A₂ is ≡ [aa] or ≡ [aa, aa]
    have a2' : A 2 W' = 0 ∨ A 2 W' ≠ 0 := em _
    have iv1 (h : A 2 W' = 0) : Iv W' := fun _ => ⟨by rw [u3, e3], .inl h⟩
    have iv2 (h : cC (A 2 W') (cons (at' aa) 0) = .eq) : Iv W' := fun _ => ⟨by rw [u3, e3], .inr (.inl h)⟩
    have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases i2.resolve_left a2 with e2 | ⟨e2, e1⟩
    · -- kind 2
      have e := VF2 a3 e2
      rcases h0 with rfl | rfl | rfl
      · have u2 := up 2 (by omega) (by omega)
        have q : cC (A 2 W') (cons (at' aa) 0) = .eq := by rw [u2]; exact e2
        refine ⟨same e (VF2 a3' q) ?_, he, iv2 q⟩
        rw [cE_refl, sel_eq, up 1 (by omega) (by omega), cE_refl, sel_eq]; exact lt
      · have u2 := up 2 (by omega) (by omega)
        have q : cC (A 2 W') (cons (at' aa) 0) = .eq := by rw [u2]; exact e2
        refine ⟨same e (VF2 a3' q) ?_, he, iv2 q⟩
        rw [cE_refl, sel_eq, cE_gE, lt, sel_lt]; exact dn 0 (by omega) (by omega)
      · have lt' : cC (A 2 W') (cons (at' aa) 0) = .lt := (cC_T3 _ _ _).2.1 lt (by rw [e2]; simp)
        have z : A 2 W' = 0 := by
          rcases A2_ge W' with k | k | k
          · exact k
          · rw [k] at lt'; cases lt'
          · refine absurd (cC_trans (cC_trans ?_ k) (by rw [lt']; simp)) (show cC (ins (at' aa) (cons (at' aa) 0)) (cons (at' aa) 0) ≠ .gt → False from fun h => h ?_) |>.elim
            · exact cC_trans (by rw [dd, cC_refl]; simp) (by rw [cC_refl]; simp)
            · rw [cC_swap, lt_ins]; rfl
        have e' := VF1 a3' z
        exact ⟨less (by rw [e', hd_mv, e, hd_mv]; exact lt_succ_self _) (by rw [e', t1_mv]) (by rw [e', t2_mv]) (cE_seed (V_ne _)) ((bd_V _ _).mp (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega)), he, iv1 z⟩
    · -- kind 3
      have n1 : cC (A 2 W) (cons (at' aa) 0) ≠ .eq := fun k => dd_ne ((cC_T3 _ _ _).2.2.2 (by rw [cC_swap, e2]; rfl) k)
      have e := VF3 a3 a2 n1
      have two : (1 : 𝔐.N) + 1 < 1 + 1 + 1 := lt_succ_self _
      rcases h0 with rfl | rfl | rfl
      · have u2 := up 2 (by omega) (by omega)
        refine ⟨same e (VF3 a3' (by rw [u2]; exact a2) (by rw [u2]; exact n1)) ?_, he, fun _ => ⟨by rw [u3, e3], .inr (.inr ⟨by rw [u2, e2], by rw [up 1 (by omega) (by omega), e1]⟩)⟩⟩
        rw [cE_refl, sel_eq, sel_eq]; exact lt
      · rw [e1] at lt; exact (pos lt).elim
      · have lt' : cC (A 2 W') dd = .lt := (cC_T3 _ _ _).2.1 lt (by rw [e2]; simp)
        rcases A2_ge W' with z | q | k
        · have e' := VF1 a3' z
          exact ⟨less (by rw [e', hd_mv, e, hd_mv]; exact (lt_succ_self _).trans two) (by rw [e', t1_mv]) (by rw [e', t2_mv]) (cE_seed (V_ne _)) ((bd_V _ _).mp (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega)), he, iv1 z⟩
        · have e' := VF2 a3' q
          exact ⟨less (by rw [e', hd_mv, e, hd_mv]; exact two) (by rw [e', t1_mv]) (by rw [e', t2_mv]) (cE_seed (V_ne _)) ((bd_V _ _).mp (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega)), he, iv2 q⟩
        · exact absurd (by rw [cC_swap, lt']; rfl) k

'''+s[b:]
s=r(s,"    have a2' : A 2 W' = 0 ∨ A 2 W' ≠ 0 := em _\n",'')
s=r(s,'''          · refine absurd (cC_trans (cC_trans ?_ k) (by rw [lt']; simp)) (show cC (ins (at' aa) (cons (at' aa) 0)) (cons (at' aa) 0) ≠ .gt → False from fun h => h ?_) |>.elim
            · exact cC_trans (by rw [dd, cC_refl]; simp) (by rw [cC_refl]; simp)
            · rw [cC_swap, lt_ins]; rfl
''','''          · exact absurd (by rw [cC_swap, dd, lt_ins]; rfl) (cC_trans k (by rw [lt']; simp))
''')
s=r(s,"he, fun _ => ⟨by rw [u3, e3], fun h => absurd a2' h⟩⟩\n      rw [cE_refl, sel_eq, cE_gE]","he, fun _ => ⟨by rw [u3, e3], .inl a2'⟩⟩\n      rw [cE_refl, sel_eq, cE_gE]")
s=r(s,"    exact mv_mono' le_rfl","    exact mv_mono' le_rfl")
# quo
s=s.replace('V_quo4','V_quo5').replace('Fou ','Fu ').replace('sig_fou','sig_fu').replace('fou_','fu_').replace('top4','top5')
# first step
a=s.index('/-- **The quotients of the name of all terms'); b=s.index('/-! ### The values are in M -/')
F=open('first.txt').read()
s=s[:a]+F+s[b:]
s=r(s,'and W/t is a name of the same kind.','and W/t is again such a name (its kind can be lower).')
s=r(s,"theorem hb_bf :","theorem hb_bk : Hb (bk : 𝔐.N) := by simp only [Hb, bk, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, pn_one⟩\ntheorem hb_bf :")
s=r(s,"theorem pn_one :","theorem fr_bk : fr (bk : 𝔐.N) = 2 := by simp [fr, bk, one_ne]\ntheorem pn_one :")
# in F
a=s.index('/-! ### The values are in M -/'); t=s[a:]
for x,y in (('values are in M','values are in F'),('ms_iff','fts_iff'),('ms_cons','fts_cons'),('ms_ins','fts_ins'),('mo_gE','ft_gE'),('mo_mv','ft_mv'),('mo_seed','ft_seed'),('ms_nil','fts_nil'),('mo_V','ft_V'),('sig_ms','sig_fts'),('sig_mo','sig_ft'),('Ms ','Fts '),('Mo ','Ft ')): t=t.replace(x,y)
c=t.index('  rw [V_def]; split_ifs')
t=t[:c]+'''  rw [V_def]; split_ifs
  · exact ft_mv.mpr ⟨.inl rfl, a2, a1, a0⟩
  · exact ft_mv.mpr ⟨.inr (.inl ⟨.inl rfl, rfl⟩), ft_seed, a1, a0⟩
  · exact ft_mv.mpr ⟨.inr (.inl ⟨.inr rfl, rfl⟩), ft_seed, a1, a0⟩
  · exact ft_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), ft_seed, ft_seed, a0⟩

end LogicUnity.CrossRepo.WeakBase.Wob.Ff
'''
s=s[:a]+t
open('RoadWeakBaseFuUpVal.lean','w').write(s)
