# RoadWeakBaseTibS{Code,Tree,Desc,Path,Sen}.lean: S + TI along each sum of the comparator, with clauses for the order (RoadWeakBaseRas*)
# from RoadWeakBaseTib{Code,Tree,Sen} and RoadWeakBaseTibC{Desc,Path}
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
rd=lambda m: open(L+'RoadWeakBase%s.lean'%m).read()
def wr(m,s): open(L+'RoadWeakBase%s.lean'%m,'w').write(s)
def hdr(s,t):
    i=s.index('/-!\n'); j=s.index('-/',i); return s[:i]+'/-!\n'+t+'\n'+s[j:]
SY='the system S + TI along canonical codes, with clauses for the order'
TAB='''/-! ### The table of the clauses is bounded by a power of its argument -/

open LogicUnity.CrossRepo.WeakBase.Ras.Pg (evl)
/-- The degree of an expression. -/
def dg : Pg → ℕ
  | .a => 1 | .n k => k + 1 | .s e => dg e + 1 | .p e => dg e | .c e q => 2 * max (dg e) (dg q) + 2 | .h e => dg e | .t e => dg e | .l _ _ c d => max (dg c) (dg d) | .f _ _ => 1
theorem pgs_dg : ∀ e ∈ pgs, dg e ≤ 31 := by decide +kernel
section
variable {P A B : 𝔐.N}
theorem P1 (h : 1 + 1 + 1 ≤ P) : 1 ≤ P := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h
theorem np_one (h : 1 ≤ P) (d : ℕ) : 1 ≤ P ^ d := by
  induction d with
  | zero => rw [pow_zero]
  | succ d i => rw [pow_succ]; exact (mul_one (1 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ i h)
theorem np_le (h : 1 ≤ P) {a b : ℕ} (l : a ≤ b) : P ^ a ≤ P ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add]; exact (mul_one _).symm.le.trans (mul_le _ _ _ _ le_rfl (np_one h d))
theorem np_three (h : 1 + 1 + 1 ≤ P) {m : ℕ} (a : A ≤ P ^ m) (b : B ≤ P ^ m) : A + B + 1 ≤ P ^ (m + 1) := by
  refine (add_le_add (add_le_add a b) (np_one (P1 h) m)).trans ?_
  rw [pow_succ]; exact (by ring : P ^ m + P ^ m + P ^ m = P ^ m * (1 + 1 + 1)).le.trans (mul_le _ _ _ _ le_rfl h)
theorem np_succ (h : 1 + 1 + 1 ≤ P) {m : ℕ} (a : A ≤ P ^ m) : A + 1 ≤ P ^ (m + 1) := (add_le_add_left (le_self_add : A ≤ A + A) 1).trans (np_three h a a)
theorem onum_le (r : Ordering) : (onum r : 𝔐.N) ≤ 1 + 1 := by cases r <;> simp only [onum] <;> first | exact zero_le | exact le_self_add | exact le_rfl
theorem ind_le (Q : Prop) : (ind Q : 𝔐.N) ≤ 1 + 1 := by unfold ind; split_ifs; exacts [le_self_add, zero_le]
theorem Fs_le (j : ℕ) (x : 𝔐.N) : Fs j x ≤ 1 + 1 := by unfold Fs; split <;> first | exact onum_le _ | exact ind_le _ | exact zero_le
/-- **An expression has at x at most the value P^d**, d its degree, for x ≤ P and 3 ≤ P. -/
theorem evl_dg (h : 1 + 1 + 1 ≤ P) {x : 𝔐.N} (hx : x ≤ P) (e : Pg) : evl Fs x e ≤ P ^ dg e := by
  have o := P1 h
  induction e with
  | a => simpa only [evl, dg, pow_one] using hx
  | n k =>
    simp only [evl, dg]
    induction k with
    | zero => rw [L0]; exact zero_le
    | succ k i => rw [show (L (k + 1) : 𝔐.N) = L k + 1 by simp only [L]; push_cast; rfl]; exact np_succ h i
  | s e i => simp only [evl, dg]; exact np_succ h i
  | p e i => simp only [evl, dg]; exact (pd_le _).trans i
  | h e i => simp only [evl, dg]; exact (hd_le _).trans i
  | t e i => simp only [evl, dg]; exact (tl_le _).trans i
  | c e q i j =>
    simp only [evl, dg]
    have t := np_three h (i.trans (np_le o (le_max_left _ (dg q)))) (j.trans (np_le o (le_max_right (dg e) _)))
    refine (cons_sq _ _).trans ((mul_le _ _ _ _ t t).trans (le_of_eq ?_))
    rw [← pow_add]; congr 1; omega
  | l x1 x2 x3 x4 _ _ i j => simp only [evl, dg]; split_ifs; exacts [i.trans (np_le o (le_max_left _ _)), j.trans (np_le o (le_max_right _ _))]
  | f j e _ => simp only [evl, dg, pow_one]; exact (Fs_le j _).trans (le_self_add.trans h)
theorem tbl_le (h : 1 + 1 + 1 ≤ P) {y : 𝔐.N} (hy : y ≤ P) : ∀ l : List Pg, (∀ e ∈ l, dg e ≤ 31) → tbl l y ≤ P ^ 31 := by
  intro l
  induction l with
  | nil => intro _; exact zero_le
  | cons e l i =>
    intro w; rw [tbl]; split_ifs
    · exact (evl_dg h ((tl_le _).trans hy) e).trans (np_le (P1 h) (w e (List.mem_cons_self ..)))
    · exact i fun q m => w q (List.mem_cons_of_mem _ m)
theorem tab_le (h : 1 + 1 + 1 ≤ P) {y : 𝔐.N} (hy : y ≤ P) : tab y ≤ P ^ 31 := tbl_le h hy pgs pgs_dg
theorem np_bB (P : 𝔐.N) : P ^ 32 = pw P bB := by rw [bB, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_mul, pw_two, pw_two, pw_two, pw_two, pw_two]; ring
/-- **The function of the order is bounded by a power of its first argument.** -/
theorem chi_le (h : 1 + 1 + 1 ≤ P) {a : 𝔐.N} (ha : a ≤ P) (b : 𝔐.N) : chi a b + 1 ≤ P ^ 32 := by
  have o := P1 h
  have T : (1 : 𝔐.N) + 1 + 1 ≤ P ^ 31 := h.trans ((pow_one P).symm.le.trans (np_le o (by norm_num)))
  have k : chi a b ≤ tab a + (1 + 1) := by unfold chi; split_ifs; exacts [(le_self_add : (1 : 𝔐.N) ≤ 1 + 1).trans le_add_self, le_rfl, zero_le]
  refine (add_le_add_left k 1).trans ((by ring : tab a + (1 + 1) + 1 = tab a + (1 + 1 + 1)).le.trans ((add_le_add (tab_le h ha) T).trans ?_))
  rw [pow_succ]
  exact (by ring : P ^ 31 + P ^ 31 = P ^ 31 * (1 + 1)).le.trans (mul_le _ _ _ _ le_rfl (le_self_add.trans h))
end

'''
UP='''  have T2 : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1 := le_self_add
  have U {c : 𝔐.N} (hc : c ≤ pw P bB) : c ≤ pw (pw P bB) bB := by
    have w : 1 ≤ pw P bB := one_le_pw o _
    refine hc.trans ((pw_one _).symm.le.trans (pw_le w ?_))
    exact (le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1) + 1)) + (1 + 1 + 1), by unfold bB; ring⟩
  unfold mk; split_ifs with h1 h2 h3 h4
'''
CHI='''  · have c := (le_self_add.trans (chi_le h (px h4.2.1 hx) (p1 y)))
    rw [np_bB] at c
    have o' : (1 : 𝔐.N) + 1 + 1 ≤ pw P bB := h.trans (by rw [← np_bB]; exact (pow_one P).symm.le.trans (np_le o (by norm_num)))
    exact (show (cst _ : 𝔐.N) = ndN 0 _ 0 by change ndN (L 0) _ 0 = _; simp [L]).le.trans (ndN_P o' zero_le c zero_le).1'''
BIN='''refine up x0 le_rfl ?_
    have hp : hd x ≤ pd x := fst_le _
    have p0 : pd x ≠ 0 := fun e => by
      rw [e] at hp
      obtain ⟨j, e', h⟩ := h2.lab
      rw [e', ← L0] at hp
      exact absurd hp (not_le.mpr (by obtain ⟨d, rfl⟩ : ∃ d, j = 0 + d + 1 := ⟨j - 1, by omega⟩; exact L_lt 0 d))
    have tp : tl x ≤ pd x := snd_le _
    have b1 : p1 x ≤ pd (pd x) := by
      by_cases t0 : tl x = 0
      · unfold p1; rw [t0]; exact (hd_le _).trans zero_le
      · exact le_pd ((hd_lt t0).trans_le tp)
    have b2 : Gtz.p2 x ≤ pd (pd x) := by
      by_cases t0 : tl x = 0
      · unfold Gtz.p2; rw [t0]; exact (tl_le _).trans zero_le
      · exact le_pd ((tl_lt t0).trans_le tp)
    have Q' := MP (E1 (pd (pd x)))
    have k := mk_P (M3.trans Q') (((lab_le (.inr (.inl h2))).trans ML).trans Q') ((ih _ (p1_lt x0)).trans (pw_le M1 (pw_le B1 b1))) ((ih _ (p2_lt x0)).trans (pw_le M1 (pw_le B1 b2)))
    have w : pw bB (pd (pd x)) * bB = pw bB (pd x) := by rw [← pw_succ, pd_add p0]
    exact k.trans (le_of_eq (congrArg (fun z => pw z bB) ((pw_mul _ _ _).trans (congrArg (pw M) w))))'''
for m,t in (('Code','sizes of codes'),('Tree','the weights of the trees')):
    s=rd('Tib'+m).replace('RoadWeakBaseTib','RoadWeakBaseTibS').replace('RoadWeakBaseRam','RoadWeakBaseRas').replace('WeakBase.Ram','WeakBase.Ras').replace('Ram.','Ras.')
    s=s.replace('below φ(1,0,0,0)','(sums of the comparator)')
    if m=='Code':
        k='/-! ### Codes of nodes -/'; assert s.count(k)==1
        s=s.replace(k,TAB+k)
        def Q(o,n):
            global s
            assert s.count(o)==1,o
            s=s.replace(o,n)
        Q('mk l x y ≤ pw P bB := by','mk l x y ≤ pw (pw P bB) bB := by')
        Q('  unfold mk; split_ifs with h1 h2 h3 h4\n',UP)
        Q('  · exact q (by unfold chi; split_ifs; exacts [o.trans s, zero_le])',CHI)
        for i in ('  · exact q ((add_le','  · exact q (le_self','  · exact q (mul_le'): Q(i,i.replace('exact q (','exact U (q ('))
        Q('(px h1.2 hx) zero_le))','(px h1.2 hx) zero_le)))'); Q('(px h2.2.1 hx) (px h2.2.2 hy)))','(px h2.2.1 hx) (px h2.2.2 hy))))'); Q('(px h3.2.1 hx) (px h3.2.2 hy))','(px h3.2.1 hx) (px h3.2.2 hy)))')
        Q('  · exact (ndN_P h hl hx hy).1\n','  · exact U (ndN_P h hl hx hy).1\n')
        Q('exact up x0 le_rfl (mk_P (M3.trans Q) (((lab_le (.inr (.inl h2))).trans ML).trans Q) i1 i2)',BIN)
    s=hdr(s,'# WEAK BASE, '+SY+': '+t+', in every model of RCA₀\n\n`RoadWeakBaseTib'+m+'` for the system of `RoadWeakBaseRasDrv`. Made by a script, with the same names, in the namespace `Ras.Tib`.')
    wr('TibS'+m,s)
s=rd('TibCDesc').replace('RoadWeakBaseTibCTree','RoadWeakBaseTibSTree').replace('WeakBase.Rac','WeakBase.Ras').replace('ix n','n').replace('ix m','m').replace('Kn n','Vn n')
s=s.replace('lz (n)','lz n').replace('vw (n)','vw n').replace('lz (m)','lz m')
a=s.index('/-! ### The size of a canonical code -/'); b=s.index('/-! ### The heights -/')
new='''/-! ### The size of a sum is linear in its code -/

theorem ht_ne (h : x ≠ 0) : hd x + tl x + 1 ≤ x := (Ram.Tib.cons1 _ _).trans (cons_hd_tl_le h)
theorem ht (x : 𝔐.N) : hd x + tl x ≤ x := by
  by_cases h : x = 0
  · subst h; rw [Urd.hd_zero, le_antisymm (tl_le (0 : 𝔐.N)) _root_.zero_le, _root_.zero_add]
  · exact le_self_add.trans (ht_ne h)
theorem sy_EE4 (x : 𝔐.N) : sy (WoK.EE x) ≤ 3 * x + 1 := by
  refine strong1 (R := fun x => sy (WoK.EE x) ≤ 3 * x + 1) (by gdd [Ftm.fn_sy.app1, WoK.fn_EE.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, WoK.EE_zero, Ftm.sy_cc]; exact le_add_self
  rw [WoK.EE_ne x0, Ftm.sy_ff, Ftm.sy_NU]
  have h := ht_ne x0
  have h1 := ht (tl x)
  have c : co x ≤ hd (tl x) := pd_le _
  have e1 := ih (ex x) (hd_lt x0)
  have e2 := ih (re x) ((tl_le _).trans_lt (tl_lt x0))
  have t : ex x + co x + re x + 1 ≤ x := by
    refine le_trans ?_ h
    refine add_le_add_left ?_ 1
    rw [_root_.add_assoc]
    exact add_le_add_right ((add_le_add_left c _).trans h1) _
  obtain ⟨r, hr⟩ := (le_iff _ _).mp t
  refine (add_le_add (add_le_add le_rfl e1) e2).trans ?_
  conv_rhs => rw [hr]
  exact le_wit (3 * r) (by ring)
/-- **The number of symbols of a term is linear in the code** of the expression and of the sum. -/
theorem sy_lin (B : 𝔐.N) : ∀ x : 𝔐.N, x < B → ∀ i, i < B → sy (QQ i x) ≤ 6 * x + 2 ∧ sy (QS i x) ≤ 6 * x + 1 := by
  intro x
  refine strong1 (R := fun x => x < B → ∀ i, i < B → sy (QQ i x) ≤ 6 * x + 2 ∧ sy (QS i x) ≤ 6 * x + 1) (by gdd [Ftm.fn_sy.app1, WoK.fn_QQ.app2, WoK.fn_QS.app2]) (fun x ih xB i iB => ?_) x
  by_cases x0 : x = 0
  · rw [x0, Feq.sy_QQ0, Feq.sy_QSn]; exact ⟨le_add_self, le_add_self⟩
  have h := ht_ne x0
  have hB := (hd_lt x0).trans xB
  have g {y : 𝔐.N} (l : y < x) := ih y l (l.trans xB)
  constructor
  · rw [Feq.sy_QQ x0]
    have tl0 := tl_lt x0
    have a1 : sy (QQ (hd x) (t1 x)) ≤ 6 * t1 x + 2 := (g ((hd_le (tl x)).trans_lt tl0) _ hB).1
    have a2 : sy (QQ (hd x) (t2 x)) ≤ 6 * t2 x + 2 := (g (((hd_le (tl (tl x))).trans (tl_le _)).trans_lt tl0) _ hB).1
    have a3 : sy (QS (hd x) (t3 x)) ≤ 6 * t3 x + 1 := (g (((tl_le (tl (tl x))).trans (tl_le _)).trans_lt tl0) _ hB).2
    have t : hd x + (t1 x + (t2 x + t3 x)) + 1 ≤ x := by
      refine le_trans ?_ h
      exact add_le_add_left (add_le_add_right ((add_le_add_right (ht _) _).trans (ht _)) _) 1
    obtain ⟨r, hr⟩ := (le_iff _ _).mp t
    refine (add_le_add (mns_le _ _) (add_le_add (add_le_add (add_le_add_right a1 _) a2) a3)).trans ?_
    conv_rhs => rw [hr]
    exact le_wit (5 * hd x + 6 * r + 2) (by ring)
  · rw [Feq.sy_QSc x0]
    have o : ato x ≤ hd (hd x) := pd_le _
    have a1 := (g ((o.trans (hd_le _)).trans_lt (hd_lt x0)) _ iB).1
    have a2 := sy_EE4 (xp x)
    have a3 := (g (tl_lt x0) _ iB).2
    have t : ato x + xp x + tl x + 1 ≤ x := by
      refine le_trans ?_ h
      exact add_le_add_left (add_le_add_left ((add_le_add_left o _).trans (ht _)) _) 1
    obtain ⟨r, hr⟩ := (le_iff _ _).mp t
    refine (add_le_add (add_le_add (add_le_add_right a1 _) a2) a3).trans ?_
    conv_rhs => rw [hr]
    exact le_wit (3 * xp x + 6 * r + 2) (by ring)
theorem lz_le (x : 𝔐.N) : lz x ≤ 6 * x + 1 := (sy_lin (x + 1) x (lt_succ_self x) 0 (_root_.zero_le.trans_lt (lt_succ_self x))).2

'''
s=s[:a]+new+s[b:]
a=s.index('/-- **The size, for weights and numbers up to 2^(k^(i+1)).** -/'); b=s.index('  rw [si_lz]\\n'.replace('\\\\n','\\n').replace('\\n','\n'),a)
old=s[a:b]
old=old.replace('(Z := G (pw k (i + 1) + 1) + 3)','(Z := 6 * Fnl.hh k i + 1)').replace('(lz_ix hn).trans (add_le_add_left (G_mono (leng_le l)) _)','(lz_le n).trans (add_le_add_left (mul_le _ _ _ _ le_rfl l) _)')
old=old.replace('6 + 4 * ((pw k (i + 1) + 1) * (pw k (i + 1) + 1)) + pw k (i + 1) ≤','6 + pw k (i + 1) + pw k (i + 1) ≤').replace('20 * (q * q) + 31 * q + 1','24 * (q * q) + 46 * q + 16')
end=s.index('/-! ### Descents of heights -/')
s=s[:a]+old+'''  rw [si_lz]
  refine le_trans ?_ (pw_le T1 e)
  rw [pw_add, pw_add]
  have six : pw (1 + 1) (6 : 𝔐.N) = 64 := by
    rw [show (6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [pw_succ, pw_zero]; ring
  rw [six]
  change _ ≤ 64 * Fnl.hh k i * Fnl.hh k i
  refine (add_le_add_right (a.trans (mul_le _ _ _ _ le_rfl w)) 5).trans ?_
  obtain ⟨m, em⟩ := (le_iff _ _).mp (show 1 ≤ Fnl.hh k i from one_le_pw T1 _)
  rw [em]; exact le_wit (58 * (m * m) + 85 * m + 22) (by ring)
end

'''+s[end:]
s=hdr(s,'''# WEAK BASE, '''+SY+''': the sizes of the heights, in every model of RCA₀

`RoadWeakBaseTibCDesc` for the system of `RoadWeakBaseRasDrv`; the notation N of the rule TI is here a sum of the comparator, given by its code.
* `lz x`: the number of symbols of the term over c, g, f of the sum x. **`lz_le`**: at most 6x + 1.
* **`lz_tO`**, **`si_tO`**: if weight and numbers of a tree T are at most 2^(k^(i+1)), then the expression of its height has at most 2^(k'^(i+1)) symbols, k' = 24k².
* **`dsc_of_ftm`**: the finite form of Kruskal's theorem for the terms over c, g, f excludes descents of heights with such sizes.''')
wr('TibSDesc',s)
s=rd('TibCPath').replace('RoadWeakBaseTibCDesc','RoadWeakBaseTibSDesc').replace('WeakBase.Rac','WeakBase.Ras')
s=s.replace('RoadWeakBaseRacDrv','RoadWeakBaseRasDrv').replace('`Rac.Tib`','`Ras.Tib`').replace('RoadWeakBaseTibPath','RoadWeakBaseTibCPath').replace('S + TI along canonical codes: the','S + TI along canonical codes, with clauses for the order: the')
wr('TibSPath',s)
