# RoadWeakBaseFinTapDesc.lean from RoadWeakBaseFinSepDesc, with a number of symbols for all expressions
exec(open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-tapes-h/scratch/mk.py').read().split('# --- Sum')[0])
s=com(rd('FinSepDesc'))
def qm(s):   # sy (QM x) -> qs x
    out='';i=0
    while True:
        j=s.find('sy (QM ',i)
        if j<0: return out+s[i:]
        out+=s[i:j]; k=j+4; d=1
        while d: 
            d+= (s[k]=='(')-(s[k]==')'); k+=1
        out+='qs '+s[j+7:k-1]; i=k
i=s.index('/-! ### The number of symbols -/')
a=s.index('theorem lz_pos'); b=s.index('theorem si_lz'); mid=qm(s[a:b])
c=s.index('/-! ### The heights -/'); e=s.index('/-! ### Descents of heights -/'); rest=qm(s[c:e])
a=mid.index('theorem sy_mv'); b=mid.index('\n',a)
mid=mid[:a]+'theorem sy_mv (p q s : 𝔐.N) : qs (mv 0 p q s) = 1 + qs p + qs q + lz s := by rw [qs_mv]; ring'+mid[b:]
rest=rest.replace('sy (QM ','qs (')
rest=sub1(rest,'(lz_ix n).trans (add_le_add_left (mul_le _ _ _ _ le_rfl (G_mono (Rac.Tib.leng_le ((pd_le n).trans l)))) _)','ix_G n l')
rest=rest.replace('mo_gE','ml_gE').replace('mo_fup','ml_fup').replace('mo_X','ml_X').replace('mo_seed','ml_seed').replace('mo_mv','ml_mv').replace('Mo ','Ml ').replace('In M:','In M_ℓ:').replace('descent in M ','descent in M_ℓ ')
rest=rest.replace('Ftm.fn_sy.app1, Swo.fn_QM.app1','fn_qs.app1').replace('SepF.up','Feq.up')
rest=rest.replace(', show ∀ x : 𝔐.N, Feq.up x = Feq.up x from fun _ => rfl, show Feq.up (0 : 𝔐.N) = Feq.up 0 from rfl','')
new='''import LogicUnity.CrossRepo.RoadWeakBaseFinTapTree
import LogicUnity.CrossRepo.RoadWeakBaseFinSepDesc

/-!
# WEAK BASE, transfinite induction along the system M with heights in M_ℓ: the sizes of the heights, in every model of RCA₀

* `qs u`, `lz s`: **the number of symbols of an expression and of a sum**, by recursion: qs(⟨h;p,q;s⟩) = h + 1 + qs p + qs q + lz s, both parts counted at every stage. `qs_le`: at most 4u + 2.
* `lz_vs`: additive for the natural sum. `lz_ix`, `ix_G`, `lz_tO`, `si_tO`, `slow`: as in `RoadWeakBaseFinSepDesc`.
* **`Sml`: the finite form for descents in M_ℓ**: for each k there is n such that no sequence of n members of M_ℓ descends in which the member number i has at most k + i symbols.
* **`dsc_of_ftm`**: `Sml` excludes descents of heights with at most 2^(k^(i+1)) symbols.
Made by a script (`finite-tapes-h/scratch/desc.py`) from `RoadWeakBaseFinSepDesc`.
-/

'''+s[s.index('namespace '):i].replace('open LogicUnity.CrossRepo.WeakBase.Swo (QM LM Mo mo_mv mo_seed)','open LogicUnity.CrossRepo.WeakBase.Swo (Mo)\nopen LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls ml_mv ml_seed sig_ml)').replace('open LogicUnity.CrossRepo.WeakBase.Uni (Fou)\n','').replace('(Fin3 sy)','(Fin3)')+'''/-! ### The number of symbols -/

open Classical in
theorem qs_ex : ∃ E S : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => E (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧
    (∀ u, E u = if u = 0 then 2 else hd u + 1 + E (t1 u) + E (t2 u) + S (t3 u)) ∧ ∀ s, S s = if s = 0 then 1 else 1 + E (ato s) + 1 + S (tl s) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if u = 0 then 2 else hd u + 1 + fst (ent s (t1 u)) + fst (ent s (t2 u)) + snd (ent s (t3 u)))
      (if u = 0 then 1 else 1 + fst (ent s (ato u)) + 1 + snd (ent s (tl u))))
    (by tdd [Fn.ato])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  all_goals
    obtain ⟨s, h, val⟩ := e u
    beta_reduce
    rw [h]
    simp only [fst_pair, snd_pair]
    split_ifs with u0
  · rfl
  · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · rfl
  · rw [val _ (tl_lt u0), val _ (ato_lt u0)]
/-- **The number of symbols of an expression.** -/
noncomputable def qs (u : 𝔐.N) : 𝔐.N := qs_ex.choose u
/-- **The number of symbols of a sum.** -/
noncomputable def lz (s : 𝔐.N) : 𝔐.N := qs_ex.choose_spec.choose s
theorem fn_qs : Fn fun v : Fin 1 → 𝔐.N => qs (v 0) := qs_ex.choose_spec.choose_spec.1
theorem fn_lz : Fn fun v : Fin 1 → 𝔐.N => lz (v 0) := qs_ex.choose_spec.choose_spec.2.1
/-- The number of symbols of an expression, as in the module for M. -/
noncomputable abbrev si (u : 𝔐.N) : 𝔐.N := qs u
theorem fn_si : Fn fun v : Fin 1 → 𝔐.N => si (v 0) := fn_qs
section
variable {Λ a b c d r x N u p q s k i Z T P Q C e : 𝔐.N}
theorem sy_s0 : qs (0 : 𝔐.N) = 2 := by rw [qs, qs_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem qs_ne (h : u ≠ 0) : qs u = hd u + 1 + qs (t1 u) + qs (t2 u) + lz (t3 u) := by rw [qs, qs_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem qs_mv (h p q s : 𝔐.N) : qs (mv h p q s) = h + 1 + qs p + qs q + lz s := by rw [qs_ne (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]
theorem lz_zero : lz (0 : 𝔐.N) = 1 := by rw [lz, qs_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem lz_ne (h : x ≠ 0) : lz x = 1 + qs (ato x) + 1 + lz (tl x) := by rw [lz, qs_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
'''+mid+'''theorem si_lz (x : 𝔐.N) : si (gE x) = 5 + lz x := by rw [si, gE, sy_mv, sy_s0]; ring
theorem sy_up (x : 𝔐.N) : qs (Feq.up x) = 8 + qs x := by
  have h := si_lz (sg x)
  rw [lz_sg] at h
  exact h.trans (by ring)

/-! ### The size of a number -/

theorem sum_pair (p : 𝔐.N) : fst p + snd p ≤ p := by
  by_cases h : ∃ x y, p = pair x y
  · obtain ⟨a, b, rfl⟩ := h
    rw [fst_pair, snd_pair]
    refine le_trans ?_ (le_self_add : (a + b) * (a + b) ≤ (a + b) * (a + b) + a)
    rcases zero_or_succ (a + b) with e | ⟨m, e⟩
    · rw [e]; exact _root_.zero_le
    · rw [e]; exact le_wit (m * m + m) (by ring)
  · rw [fst_none h, snd_none h, _root_.zero_add]; exact _root_.zero_le
theorem sum_le (x : 𝔐.N) : hd x + tl x ≤ x ∧ (x ≠ 0 → hd x + tl x + 1 ≤ x) := by
  refine ⟨(sum_pair (pd x)).trans (pd_le x), fun h => ?_⟩
  obtain ⟨m, rfl⟩ := (zero_or_succ x).resolve_left h
  have := sum_pair (pd (m + 1))
  exact (add_le_add_left this 1).trans (le_of_eq (by rw [pd_succ]))
/-- **An expression has at most 4u + 2 symbols.** -/
theorem qs_le (u : 𝔐.N) : qs u ≤ 4 * u + 2 ∧ lz u ≤ 4 * u + 1 := by
  refine strong1 (R := fun u => qs u ≤ 4 * u + 2 ∧ lz u ≤ 4 * u + 1) (by gdd [fn_qs.app1, fn_lz.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, sy_s0, lz_zero]; exact ⟨le_add_self, le_add_self⟩
  have l0 := (sum_le u).2 u0
  constructor
  · rw [qs_ne u0]
    have i1 := (ih _ (t1_lt u0)).1
    have i2 := (ih _ (t2_lt u0)).1
    have i3 := (ih _ (t3_lt u0)).2
    have l1 : t1 u + tl (tl u) ≤ tl u := (sum_le (tl u)).1
    have l2 : t2 u + t3 u ≤ tl (tl u) := (sum_le (tl (tl u))).1
    have l : hd u + (t1 u + (t2 u + t3 u)) + 1 ≤ u := (add_le_add_left (add_le_add_right ((add_le_add_right l2 _).trans l1) _) 1).trans l0
    refine (add_le_add (add_le_add (add_le_add_right i1 _) i2) i3).trans ?_
    exact le_trans (le_wit (3 * hd u) (by ring)) (add_le_add_left (mul_le _ _ _ _ (le_refl (4 : 𝔐.N)) l) 2)
  · rw [lz_ne u0]
    have i1 := (ih _ (ato_lt u0)).1
    have i2 := (ih _ (tl_lt u0)).2
    have a : ato u ≤ hd u := (pd_le _).trans ((le_self_add).trans (sum_le (hd u)).1)
    have l : ato u + tl u + 1 ≤ u := (add_le_add_left (add_le_add_left a _) 1).trans l0
    refine (add_le_add (add_le_add_left (add_le_add_right i1 1) 1) i2).trans ?_
    exact le_trans (le_of_eq (by ring)) (add_le_add_left (mul_le _ _ _ _ (le_refl (4 : 𝔐.N)) l) 1)
/-- **The height of a number.** -/
theorem lz_ix (n : 𝔐.N) : lz (ix n) ≤ 4 * n + 20 := by
  unfold ix; split_ifs with h c
  · rw [lz_sg, KM, qs_mv, sy_mv, sy_s0, lz_zero]; exact le_wit (4 * n + 5) (by ring)
  · rw [lz_sg]
    exact (add_le_add_left ((qs_le _).1.trans (add_le_add_left (mul_le _ _ _ _ le_rfl (pd_le n)) 2)) 3).trans (le_wit 15 (by ring))
  · rw [lz_one]; exact le_wit (4 * n + 15) (by ring)
theorem ix_G (n : 𝔐.N) (l : n ≤ Fnl.hh k i) : lz (ix n) ≤ 14 * G (pw k (i + 1) + 1) + 10 := by
  have a : 16 * Fnl.hh k i ≤ G (pw k (i + 1) + 1) := by
    refine le_trans ?_ (Feq.G_step (pw k (i + 1)))
    refine mul_le _ _ _ _ (le_wit (16 * (pw k (i + 1) * pw k (i + 1)) + 32 * pw k (i + 1)) (by ring)) (Feq.pw_two_G _)
  obtain ⟨m, em⟩ := (le_iff _ _).mp (show 1 ≤ Fnl.hh k i from one_le_pw le_self_add _)
  refine (lz_ix n).trans ((add_le_add_left (mul_le _ _ _ _ le_rfl l) _).trans (le_trans ?_ (add_le_add_left (mul_le _ _ _ _ (le_refl (14 : 𝔐.N)) a) _)))
  rw [em]; exact le_wit (220 * m + 210) (by ring)

'''+rest+'''/-! ### Descents of heights -/

/-- **The finite form for descents in M_ℓ**, with at most k + i symbols for the member number i. -/
def Sml (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ml (ent s i) ∧ qs (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt
/-- **`Sml` excludes a descent of heights in M_ℓ with sizes up to 2^(k^(i+1)).** -/
theorem dsc_of_ftm (w : Sml 𝔐) {k : 𝔐.N} {H : 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (nf : ∀ i, Vn (H i) ∧ vLt (H (i + 1)) (H i)) (sm : ∀ i, si (gE (H i)) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, sl⟩ := slow si_adds k
  obtain ⟨n, hn⟩ := w K
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (H i)) (by unfold gE; rdd [Fn.mv, hH.app1]) (fun i _ => ⟨ml_gE.mpr (nf i).1, sm i⟩) fun i _ => by rw [cE_gE]; exact (nf i).2
  obtain ⟨-, -, val⟩ := mkS_spec (g := B) hB n
  obtain ⟨i, l, e⟩ := hn (mkS n B) fun i hi => by rw [val i hi]; exact sz i hi
  rw [val i ((lt_succ_self i).trans l), val _ l] at e
  exact e (dB i l)
end LogicUnity.CrossRepo.WeakBase.Ftp.Tib
'''
wr('Desc',new)
