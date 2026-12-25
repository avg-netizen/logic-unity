import LogicUnity.CrossRepo.RoadWeakBaseFinGamDesc
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize

/-!
# WEAK BASE: the finite form for descents in M_Γ with a much larger bound for the sizes, in every model of RCA₀

* `sqc`: counting in blocks of 1, 3, 5, … : at the time j the block I with I² ≤ j and the number R of steps still to come in it.
* `ww k i` = 2^(k^((i+1)²)). `ww_hh`: ww k I + 16·(1 + R) ≤ 2^(k'^(j+1)) with k' = (k+2)^68.
* **`wide`**: `Smg`, the finite form with the bound k + i, implies the finite form with the bound ww k i: a descent is made longer first by blocks of the lengths 1, 3, 5, …, then by `slow`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftg.Tib
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit X fn_X X_a X_p X_q)
open LogicUnity.CrossRepo.WeakBase.FinTap (E2 e2_le e2_pos e2_fac)
open LogicUnity.CrossRepo.WeakBase.Ntg (Mg)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Blocks of the lengths 1, 3, 5, …** -/
theorem sqc : ∃ I R : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => I (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧
    ∀ j, j + R j = I j * I j + 2 * I j ∧ R j ≤ 2 * I j ∧ (I (j + 1) = I j + 1 ∨ I (j + 1) = I j ∧ R (j + 1) < R j) := by
  classical
  let g (x : 𝔐.N) : 𝔐.N := if snd x = 0 then RCA0.pair (fst x + 1) (2 * (fst x + 1)) else RCA0.pair (fst x) (pd (snd x))
  obtain ⟨S, hS, S0, Ss⟩ := Gtz.iter_ex (𝔐 := 𝔐) (G := g) (by simp only [g]; rdd [fn_pd.app1]) (RCA0.pair 0 0)
  have inv : ∀ t, t + snd (S t) = fst (S t) * fst (S t) + 2 * fst (S t) ∧ snd (S t) ≤ 2 * fst (S t) := by
    refine strong1 (R := fun t => t + snd (S t) = fst (S t) * fst (S t) + 2 * fst (S t) ∧ snd (S t) ≤ 2 * fst (S t)) (by rdd [hS.app1]) fun t ih => ?_
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · rw [S0, fst_pair, snd_pair]; exact ⟨by ring, _root_.zero_le⟩
    · obtain ⟨a, b⟩ := ih t (lt_succ_self t)
      rw [Ss]; simp only [g]
      rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
      · rw [if_pos c, fst_pair, snd_pair]; rw [c, _root_.add_zero] at a
        refine ⟨?_, le_rfl⟩
        calc t + 1 + 2 * (fst (S t) + 1) = (fst (S t) * fst (S t) + 2 * fst (S t)) + 1 + 2 * (fst (S t) + 1) := by rw [← a]
          _ = _ := by ring
      · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]; rw [hc] at a b
        exact ⟨by rw [← a]; ring, le_self_add.trans b⟩
  refine ⟨fun t => fst (S t), fun t => snd (S t), by rdd [hS.app1], by rdd [hS.app1], fun t => ⟨(inv t).1, (inv t).2, ?_⟩⟩
  beta_reduce; rw [Ss]; simp only [g]
  rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
  · rw [if_pos c, fst_pair]; exact .inl rfl
  · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]; exact .inr ⟨rfl, lt_succ_self c⟩

/-- 2^(k^((i+1)²)). -/
noncomputable def ww (k i : 𝔐.N) : 𝔐.N := pw (1 + 1) (pw k ((i + 1) * (i + 1)))
theorem fn_ww : Fn fun v : Fin 2 → 𝔐.N => ww (v 0) (v 1) := by unfold ww; rdd [fn_pw.app2]
theorem ww_mono {k k' i i' : 𝔐.N} (h1 : 1 ≤ k) (h : k ≤ k') (l : i ≤ i') : ww k i ≤ ww k' i' :=
  pw_le le_self_add ((pw_le h1 (mul_le _ _ _ _ (add_le_add_left l 1) (add_le_add_left l 1))).trans (pw_base h _))
theorem ww_hh {k s j r : 𝔐.N} (h : s * s ≤ j) (hr : r ≤ 2 * s) : ww k s + 16 * (1 + 0 + r) ≤ Fnl.hh (pw (k + 2) 68) j := by
  have sj : s ≤ j := by
    rcases zero_or_succ s with rfl | ⟨m, rfl⟩
    · exact _root_.zero_le
    · exact (le_wit (m * m + m) (by ring) : m + 1 ≤ (m + 1) * (m + 1)).trans h
  have two : (1 + 1 : 𝔐.N) ≤ k + 2 := (le_of_eq (by ring)).trans (le_add_self : (2 : 𝔐.N) ≤ k + 2)
  have one : (1 : 𝔐.N) ≤ k + 2 := le_self_add.trans two
  have a : pw k ((s + 1) * (s + 1)) ≤ pw (k + 2) (4 * (j + 1)) := (pw_base le_self_add _).trans (pw_le one (by
    calc (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
      _ ≤ j + 2 * j + 1 := add_le_add_left (add_le_add h (mul_le _ _ _ _ le_rfl sj)) _
      _ ≤ _ := le_wit (j + 3) (by ring)))
  have r' : 16 * (1 + 0 + r) ≤ 32 * (j + 1) := by
    calc 16 * (1 + 0 + r) ≤ 16 * (1 + 0 + 2 * j) := mul_le _ _ _ _ le_rfl (add_le_add_right (hr.trans (mul_le _ _ _ _ le_rfl sj)) _)
      _ ≤ _ := le_wit 16 (by ring)
  have o : 1 ≤ pw (k + 2) (4 * (j + 1)) := one_le_pw one _
  have e : 1 + 32 * (j + 1) ≤ E2 (64 * (j + 1)) := by
    refine le_trans ?_ (e2_fac (a := j + 1) 63 (le_wit (63 * j) (by ring)) (le_of_eq (by ring) : (64 : 𝔐.N) ≤ 63 + 1))
    exact le_trans (le_wit (32 * j + 95) (by ring)) (mul_le _ _ _ _ (le_refl (64 : 𝔐.N)) (lt_pw le_rfl (j + 1)))
  have p : pw (k + 2) (4 * (j + 1)) + 64 * (j + 1) ≤ pw (pw (k + 2) 68) (j + 1) := by
    rw [pw_mul, show (68 : 𝔐.N) * (j + 1) = 4 * (j + 1) + 64 * (j + 1) by ring, pw_add]
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl (lt_pw two (64 * (j + 1))))
    calc pw (k + 2) (4 * (j + 1)) + 64 * (j + 1) = pw (k + 2) (4 * (j + 1)) + 1 * (64 * (j + 1)) := by rw [one_mul]
      _ ≤ pw (k + 2) (4 * (j + 1)) + pw (k + 2) (4 * (j + 1)) * (64 * (j + 1)) := add_le_add_right (mul_le _ _ _ _ o le_rfl) _
      _ = _ := by ring
  unfold ww Fnl.hh
  calc _ ≤ E2 (pw (k + 2) (4 * (j + 1))) + 32 * (j + 1) := add_le_add (e2_le a) r'
    _ = E2 (pw (k + 2) (4 * (j + 1))) + 1 * (32 * (j + 1)) := by rw [one_mul]
    _ ≤ E2 (pw (k + 2) (4 * (j + 1))) + E2 (pw (k + 2) (4 * (j + 1))) * (32 * (j + 1)) := add_le_add_right (mul_le _ _ _ _ (e2_pos _) le_rfl) _
    _ = E2 (pw (k + 2) (4 * (j + 1))) * (1 + 32 * (j + 1)) := by ring
    _ ≤ E2 (pw (k + 2) (4 * (j + 1))) * E2 (64 * (j + 1)) := mul_le _ _ _ _ le_rfl e
    _ = E2 (pw (k + 2) (4 * (j + 1)) + 64 * (j + 1)) := (pw_add _ _ _).symm
    _ ≤ _ := e2_le p

/-- **The finite form for descents in M_Γ with the bound 2^(k^((i+1)²))** for the size of the member number i, from that with the bound k + i. -/
theorem wide (w : Smg 𝔐) (k : 𝔐.N) : ∃ n0 : 𝔐.N, ∀ U : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => U (v 0)) → (∀ i, i < n0 → Mg (U i) ∧ qs (U i) ≤ ww k i) →
    ¬ ∀ i, i + 1 < n0 → cE (U (i + 1)) (U i) = .lt := by
  obtain ⟨I, R, hI, hR, h⟩ := sqc (𝔐 := 𝔐)
  obtain ⟨K, sl⟩ := slow (𝔐 := 𝔐) si_adds (pw (k + 2) 68)
  obtain ⟨n, hn⟩ := w K
  refine ⟨K + n, fun U hU sz de => ?_⟩
  have sq (j : 𝔐.N) : I j * I j ≤ j := by
    refine le_of_add_le_add_right (a := R j) ?_
    rw [(h j).1]; exact add_le_add_right (h j).2.1 _
  have Ij (j : 𝔐.N) : I j ≤ j := by
    refine le_trans ?_ (sq j)
    rcases zero_or_succ (I j) with e | ⟨m, e⟩
    · rw [e]; exact _root_.zero_le
    · rw [e]; exact le_wit (m * m + m) (by ring)
  obtain ⟨B, hB, sB, dB⟩ := sl n (fun j => X (U (I j)) 0 (R j)) (by rdd [fn_X.app3, hU.app1, hI.app1, hR.app1])
    (fun j l => ⟨mg_X (sz _ ((Ij j).trans_lt l)).1 _ _, (si_adds.le _ _ _ (sz _ ((Ij j).trans_lt l)).1).trans ((add_le_add_left (sz _ ((Ij j).trans_lt l)).2 _).trans (ww_hh (sq j) (h j).2.1))⟩)
    fun j l => by
      rcases (h j).2.2 with e | ⟨e, l'⟩
      · have := (Ij (j + 1)).trans_lt l
        rw [e] at this ⊢; exact X_a (de _ this) _ _ _ _
      · rw [e]; exact X_q l' _ _
  obtain ⟨-, -, val⟩ := mkS_spec (g := B) hB n
  obtain ⟨i, l, e⟩ := hn (mkS n B) fun i hi => by rw [val i hi]; exact sB i hi
  rw [val i ((lt_succ_self i).trans l), val _ l] at e
  exact e (dB i l)
end LogicUnity.CrossRepo.WeakBase.Ftg.Tib
#print axioms LogicUnity.CrossRepo.WeakBase.Ftg.Tib.wide
