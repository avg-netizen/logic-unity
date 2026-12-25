from lib import *
s=T('RoadWeakBaseCovUpEndHit')
s.head('''import LogicUnity.CrossRepo.RoadWeakBaseGamUpDn
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxTop

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the quotient by c, and the replaced box

For Lemma 5 of `nt-order/PROOF.md`, section 4, for the names of `RoadWeakBaseGamUpBoxDef`. In every model of RCA₀. The second part is made from `RoadWeakBaseCovUpEndHit`.
* **`down_c`**: V(W/c) < V(W), and W/c, the empty name, is good.
* **`hit_ex`**: for t in S(W) there is a tail R₁ of W whose first box b contains t, so that W/t is W with R₁ replaced by N₁ (the new boxes, then the rest of R₁): sums, numbers of boxes, the free box k, and members are compared from R₁ and N₁ to W and W/t.
-/

''')
s.t=s.t.replace(' (S : LS 𝔐)\nopen',' [LS 𝔐]\nopen')
s.cut('/-! ### The name N -/','end LogicUnity')
s.common(); s.t=s.t.replace('open NxE.Clo (lP L0)\n','')
s.t=s.t.replace('(sig_ht T)','sig_ht').replace('sig_rp (.const _)','sig_rp (.const _)')
s.r('/-! ### The replaced box -/\n','''/-! ### The quotient by c -/

/-- A₀ is at least the seed, and larger if the box c is in W. -/
theorem A0_low (W : 𝔐.N) : cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W → cC (cons (at' 0) 0) (A 0 W) = .lt) := by
  have o (r : Ordering) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => cC (cons (at' 0) 0) (A 0 (v 0)) = r := (ofn_cC.app2 (.const _) (fn_A 0)).sig r
  refine strong1 (R := fun W => cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W → cC (cons (at' 0) 0) (A 0 W) = .lt)) (.and (o _).not (.imp (sig_mb.ap2 (.const _) (.var 0)) (o _))) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · rw [W0, A_nil.1, cC_refl]; exact ⟨by simp, fun h => (mb_nil h).elim⟩
  obtain ⟨i1, i2⟩ := ih _ (tl_lt W0)
  by_cases f : fb (hd W) = 0
  · have : cC (cons (at' 0) 0) (A 0 W) = .lt := by
      rw [A_ne W0 (by omega), if_pos f]; exact (cC_T3 _ (A 0 (tl W)) _).2.2.1 i1 (lt_ins _ _)
    exact ⟨by rw [this]; simp, fun _ => this⟩
  · rw [A_ne W0 (by omega), if_neg f]
    exact ⟨i1, fun m => i2 (((mb_ne W0).mp m).resolve_left fun e => f (e ▸ fb_nc))⟩
/-- **Lemma 5 for the term c.** -/
theorem down_c (m : Mb nc W) : cE (V 0) (V W) = .lt ∧ Nm (0 : 𝔐.N) := by
  obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  refine ⟨?_, nm_nil⟩
  have z {s : 𝔐.N} (h : s ≠ 0) : cC 0 s = .lt := cC_zero h
  by_cases b3 : A 3 W = 0
  · have e : V W = Cue.V0 (A 2 W) (A 1 W) (A 0 W) := VF0 b3
    have s0 : Bd (cons (at' 0) 0) (V W) := by rw [← ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr (cE_seed (V_ne W)), bd_nil _⟩
    rw [show V (0 : 𝔐.N) = Cue.V0 (A 2 0) (A 1 0) (A 0 0) from VF0 a3, a0, a1, a2]
    rw [e] at s0 ⊢
    by_cases b2 : A 2 W = 0
    · by_cases b1 : A 1 W = 0
      · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inr ⟨by rw [b1, cC_refl], (A0_low W).2 m⟩⟩)
      · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inl ⟨z b1, s0⟩⟩)
    · exact Cue.V0_lt (.inl ⟨z b2, bd_nil _, s0⟩)
  · exact V0_low (V_pos b3) (V_ne W)

/-! ### The replaced box -/
''')
s.r('\nend LogicUnity','''/-- The parts of k[p; L]. -/
theorem bd_kb (h : p ≠ 0 → cE (V (pd p)) u = .lt) (k : cE (LS.v L) u = .lt) : Bd (mS V (kb p L)) u := by
  rw [mS_k (lb_kb p L), ad_bd, kb, t1_node, t2_node]
  exact ⟨h, bd_ins.mpr ⟨cT_lt.mpr k, bd_nil _⟩⟩
/-- One more box with a member below V(W). -/
theorem bd_put {k : ℕ} (k4 : k < 4) (h : fb b = k → Bd (mS V b) (V W)) (g : Bd (A k r) (V W)) : Bd (A k (cons b r)) (V W) := by
  rw [A_cons k4]; split_ifs with f
  · exact bd_ins.mpr ⟨cT_lt.mpr (bd_V.mpr (h f)), g⟩
  · exact g

end LogicUnity''')
s.save('RoadWeakBaseGamUpHit')
