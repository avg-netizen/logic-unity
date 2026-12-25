import LogicUnity.CrossRepo.FiniteArityVeblenSurj
import LogicUnity.CrossRepo.RoadWeakBaseLopStd

/-!
# WEAK BASE: the ordinals of the expressions of the system M, the part on ordinals

φ(d,a,b,x) is `A d a b x` = `FiniteArityVeblen.V (ω ^ ·) [d,a,b] x`.
* `R d a b x`: the ordinal of an expression with the coordinates d, a, b and the sum x: 1 + x if d = a = b = 0; else φ(d,a,b,x), with 1 + x in place of x if d = b = 0 and φ(0,a,0,0) = a. So R 0 a b x is always larger than a.
* `cmp_low`, `cmp_mid`, `cmp_same`: two such values are compared as the comparator of the canonical codes compares expressions.
* `mu`: φ(1,1,1,0). `R_lt_mu`, `R_ex`: closure below it, and each ε number below it is a value of one of the three allowed forms, with smaller arguments.
* `mu_fix`: it is the least ξ with φ(1,1,0,ξ) = ξ. **`xi_eq`**: the type of the canonical codes, the least ξ with φ(1,0,0,ξ) = ξ, is φ(1,0,1,0).
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Mt
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal
open LogicUnity.CrossRepo.FiniteArityVeblen
open scoped Ordinal

set_option autoImplicit false

abbrev K := Ordinal.{0}
/-- The base x ↦ ω^x. -/
noncomputable def F : K → K := fun x => ω ^ x
theorem Fn' : Order.IsNormal F := isNormal_opow one_lt_omega0
theorem Fp : 0 < F 0 := opow_pos _ omega0_pos
/-- **φ(d,a,b,x).** -/
noncomputable def A (d a b x : K) : K := V F [d, a, b] x
variable {d a b x d' a' b' x' z : K}
theorem A_mono (d a b : K) : StrictMono (A d a b) := (V_normal Fn' Fp _).strictMono
theorem A_pos (d a b x : K) : 0 < A d a b x := V_pos Fn' Fp _ _
theorem le_a (d a b x : K) : a ≤ A d a b x := coord_le Fn' Fp x (by simp)
theorem le_b (d a b x : K) : b ≤ A d a b x := coord_le Fn' Fp x (by simp)
theorem le_x (d a b x : K) : x ≤ A d a b x := arg_le Fn' Fp _ x
theorem A_eps (h : ¬ (d = 0 ∧ a = 0 ∧ b = 0)) (x : K) : ω ^ A d a b x = A d a b x := by
  by_cases d0 : d = 0
  · subst d0
    by_cases a0 : a = 0
    · subst a0
      have b0 : b ≠ 0 := fun e => h ⟨rfl, rfl, e⟩
      have e : A 0 0 b x = V F [b] x := congrFun (V_pad Fn' Fp 2 [b]) x
      rw [e]; exact base_fixes Fn' Fp (pos_iff_ne_zero.mpr b0) [] x
    · have e : A 0 a b x = V F [a, b] x := congrFun (V_pad Fn' Fp 1 [a, b]) x
      rw [e]; exact base_fixes Fn' Fp (pos_iff_ne_zero.mpr a0) [b] x
  · exact base_fixes Fn' Fp (pos_iff_ne_zero.mpr d0) [a, b] x
/-- Values with larger coordinates are fixed. -/
theorem fix (h : Dom z [d, a, b] [d', a', b']) (hz : z = A d' a' b' x') : A d a b z = z := fixed_point [d, a, b] Fn' Fp [d', a', b'] (by simp) z h ⟨x', hz.symm⟩
/-- φ(d,a,z,0) = z for values z with larger d, a. -/
theorem fix_b (h : a < a') (hz : z = A d a' b' x') : A d a z 0 = z := by
  have s := sec_props 2 Fn' Fp d
  have r : z ∈ Set.range (Sec 1 (Sec 2 F d) a') := by
    have t := sec_props 1 s.1 s.2.1 a'
    exact (V_props t.1 t.2.1 [b']).2.2.1 z ⟨x', hz.symm⟩
  exact lead_fix_succ s.1 s.2.1 0 h r
theorem fix_a (h : d < d') (hz : z = A d' a' b' x') : A d z 0 0 = z := by
  have r : z ∈ Set.range (Sec 2 F d') := by
    have t := sec_props 2 Fn' Fp d'
    exact (V_props t.1 t.2.1 [a', b']).2.2.1 z ⟨x', hz.symm⟩
  exact lead_fix_succ Fn' Fp 1 h r
theorem fix_b' (h : d < d' ∨ d = d' ∧ a < a') (l : a < z) (hz : z = A d' a' b' x') : A d a z 0 = z := by
  rcases h with h | ⟨rfl, h⟩
  · exact fix_b l (fix_a h hz).symm
  · exact fix_b h hz

/-! ### The value of an expression -/

open Classical in
/-- 1 where φ(0,a,0,0) = a, else 0. -/
noncomputable def jj (d a b : K) : K := if d = 0 ∧ b = 0 ∧ A 0 a 0 0 = a then 1 else 0
open Classical in
noncomputable def R (d a b x : K) : K := if d = 0 ∧ a = 0 ∧ b = 0 then 1 + x else A d a b (jj d a b + x)
theorem R_zero (x : K) : R 0 0 0 x = 1 + x := by rw [R, if_pos ⟨rfl, rfl, rfl⟩]
theorem R_ne (h : ¬ (d = 0 ∧ a = 0 ∧ b = 0)) : R d a b x = A d a b (jj d a b + x) := if_neg h
theorem jj_le : jj d a b ≤ 1 := by unfold jj; split_ifs; exacts [le_rfl, zero_le]
theorem jj_b (h : b ≠ 0) : jj d a b = 0 := if_neg fun k => h k.2.1
theorem R_pos : 0 < R d a b x := by
  by_cases h : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h; rw [R_zero]; exact zero_lt_one.trans_le le_self_add
  · rw [R_ne h]; exact A_pos _ _ _ _
theorem R_mono (d a b : K) : StrictMono (R d a b) := fun x y l => by
  by_cases h : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h; rw [R_zero, R_zero]; exact (add_lt_add_iff_left _).mpr l
  · rw [R_ne h, R_ne h]; exact A_mono _ _ _ ((add_lt_add_iff_left _).mpr l)
theorem R_b (h : 0 < b) : b ≤ R d a b x := by rw [R_ne fun k => h.ne' k.2.2]; exact le_b _ _ _ _
theorem R_a : a ≤ R d a b x := by
  by_cases h : d = 0 ∧ a = 0 ∧ b = 0
  · rw [h.2.1]; exact zero_le
  · rw [R_ne h]; exact le_a _ _ _ _
/-- **R 0 a b x is larger than a.** -/
theorem R_gt_a : a < R 0 a b x := by
  by_cases a0 : a = 0
  · rw [a0]; exact R_pos
  rw [R_ne fun k => a0 k.2.1]
  by_cases b0 : b = 0
  · subst b0
    by_cases c : A 0 a 0 0 = a
    · rw [jj, if_pos ⟨rfl, rfl, c⟩]
      exact c.symm.trans_lt (A_mono 0 a 0 (zero_lt_one.trans_le le_self_add))
    · exact ((le_a 0 a 0 0).lt_of_ne (Ne.symm c)).trans_le ((A_mono 0 a 0).monotone zero_le)
  · refine (le_a 0 a b _).lt_of_ne fun e => ?_
    have f : A 0 a 0 a = a := fix (z := a) (d' := 0) (a' := a) (b' := b) (.inr ⟨rfl, .inr ⟨rfl, .inl ⟨pos_iff_ne_zero.mpr b0, by simp⟩⟩⟩) e
    exact absurd f ((le_a 0 a 0 0).trans_lt (A_mono 0 a 0 (pos_iff_ne_zero.mpr a0))).ne'

/-! ### The comparison -/

theorem one_add_cmp {j : K} (hj : j ≤ 1) (hz : ω ^ z = z) (x : K) : cmp (j + x) z = cmp x z := by
  have z0 : z ≠ 0 := fun e => by rw [e, opow_zero] at hz; exact one_ne_zero hz
  have z1 : 1 < z := by rw [← hz]; exact one_lt_opow.mpr ⟨one_lt_omega0, z0⟩
  have p : IsPrincipal (· + ·) z := by rw [← hz]; exact isPrincipal_add_omega0_opow _
  have e : j + z = z := p.add_eq_right (hj.trans_lt z1)
  rcases lt_trichotomy x z with l | l | l
  · rw [(cmp_eq_lt_iff _ _).mpr l, (cmp_eq_lt_iff _ _).mpr (p (hj.trans_lt z1) l)]
  · rw [l, e]
  · rw [(cmp_eq_gt_iff _ _).mpr l, (cmp_eq_gt_iff _ _).mpr (l.trans_le le_add_self)]
/-- The other coordinates decide nothing: only the sum is compared. -/
theorem cmp_dom (h : Dom z [d, a, b] [d', a', b']) (hz : z = A d' a' b' x') (e : ω ^ z = z) (x : K) : cmp (R d a b x) z = cmp x z := by
  by_cases h0 : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0; rw [R_zero]; exact one_add_cmp le_rfl e x
  · rw [R_ne h0]
    conv_lhs => rw [← fix h hz]
    rw [(A_mono d a b).cmp_map_eq]; exact one_add_cmp jj_le e x
theorem ne0 (h : d < d' ∨ d = d' ∧ (a < a' ∨ a = a' ∧ b < b')) : ¬ (d' = 0 ∧ a' = 0 ∧ b' = 0) := by
  rintro ⟨rfl, rfl, rfl⟩
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩ <;> exact absurd h (not_lt.mpr zero_le)
theorem R_eps (h : ¬ (d = 0 ∧ a = 0 ∧ b = 0)) : ω ^ R d a b x = R d a b x := by rw [R_ne h]; exact A_eps h _
open Classical in
/-- **Smaller coordinates d, a**, with a below the value on the right. -/
theorem cmp_low (h : d < d' ∨ d = d' ∧ a < a') (l : a < R d' a' b' x') :
    cmp (R d a b x) (R d' a' b' x') = sel (cmp b (R d' a' b' x')) (cmp x (R d' a' b' x')) (if x = 0 then .eq else .gt) .gt := by
  have n : ¬ (d' = 0 ∧ a' = 0 ∧ b' = 0) := ne0 (d := d) (a := a) (b := 0) (h.imp id fun h => ⟨h.1, .inl h.2⟩)
  have e := R_eps (x := x') n
  have hz := R_ne (x := x') n
  generalize R d' a' b' x' = z at l e hz ⊢
  rcases lt_trichotomy b z with k | k | k
  · rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt]
    refine cmp_dom ?_ hz e x
    rcases h with h | ⟨rfl, h⟩
    · exact .inl ⟨h, by simp [l, k]⟩
    · exact .inr ⟨rfl, .inl ⟨h, by simp [k]⟩⟩
  · subst k
    have b0 : b ≠ 0 := fun c => by rw [c, opow_zero] at e; exact one_ne_zero e
    rw [(cmp_eq_eq_iff _ _).mpr rfl, sel_eq, R_ne fun k => b0 k.2.2, jj_b b0, zero_add]
    have f := fix_b' h l hz
    split_ifs with x0
    · rw [x0, f]; exact (cmp_eq_eq_iff _ _).mpr rfl
    · exact (cmp_eq_gt_iff _ _).mpr (f.symm.trans_lt (A_mono _ _ _ (pos_iff_ne_zero.mpr x0)))
  · rw [(cmp_eq_gt_iff _ _).mpr k]; exact (cmp_eq_gt_iff _ _).mpr (k.trans_le (R_b (zero_le.trans_lt k)))
/-- **The same d and a, smaller b.** -/
theorem cmp_mid (h : b < b') : cmp (R d a b x) (R d a b' x') = cmp x (R d a b' x') := by
  have n : ¬ (d = 0 ∧ a = 0 ∧ b' = 0) := ne0 (d := d) (a := a) (b := b) (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
  exact cmp_dom (.inr ⟨rfl, .inr ⟨rfl, .inl ⟨h, by simp⟩⟩⟩) (R_ne n) (R_eps n) x
theorem cmp_same : cmp (R d a b x) (R d a b x') = cmp x x' := (R_mono d a b).cmp_map_eq _ _

/-! ### φ(1,1,1,0) -/

/-- **φ(1,1,1,0).** -/
noncomputable def mu : K := V F [1, 1, 1] 0
theorem mu_eps : ω ^ mu = mu := A_eps (d := 1) (a := 1) (b := 1) (by simp) 0
theorem mu_one : 1 < mu := by
  have z0 : mu ≠ 0 := (A_pos 1 1 1 0).ne'
  rw [← mu_eps]; exact one_lt_opow.mpr ⟨one_lt_omega0, z0⟩
theorem mu_add : IsPrincipal (· + ·) mu := by rw [← mu_eps]; exact isPrincipal_add_omega0_opow _
/-- The three forms: ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,0;s⟩. -/
def Fo3 (d a b : K) : Prop := d = 0 ∨ d = 1 ∧ (a = 0 ∨ a = 1 ∧ b = 0)
theorem R_lt_mu (h : Fo3 d a b) (la : a < mu) (lb : b < mu) (lx : x < mu) : R d a b x < mu := by
  have l1 : 1 + x < mu := mu_add mu_one lx
  by_cases h0 : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0; rw [R_zero]; exact l1
  rw [R_ne h0]
  have ld : d < mu := by rcases h with h | ⟨h, -⟩ <;> rw [h]; exacts [zero_lt_one.trans mu_one, mu_one]
  refine lt_of_lex Fn' Fp (cs := [d, a, b]) (ds := [1, 1, 1]) (by simp) ?_ (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exacts [ld, la, lb]) ((add_le_add_left jj_le x).trans_lt l1)
  rcases h with rfl | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
  · exact .inl zero_lt_one
  · exact .inr ⟨rfl, .inl zero_lt_one⟩
  · exact .inr ⟨rfl, .inr ⟨rfl, .inl zero_lt_one⟩⟩
/-- **Each ordinal γ = ω^γ below φ(1,1,1,0) is a value of one of the three forms with smaller arguments.** -/
theorem R_ex {γ : K} (l : γ < mu) (e : ω ^ γ = γ) : ∃ d a b x, Fo3 d a b ∧ a < γ ∧ b < γ ∧ x < γ ∧ R d a b x = γ := by
  have g0 : γ ≠ 0 := fun c => by rw [c, opow_zero] at e; exact one_ne_zero e
  have g1 : 1 < γ := by rw [← e]; exact one_lt_opow.mpr ⟨one_lt_omega0, g0⟩
  have s1 : (1 : K) < svoStep 3 := one_lt_svoStep 3
  have top : mu < svoStep 3 := V_lt_svoStep [1, 1, 1] 0 3 le_rfl (by simpa using s1) (zero_lt_one.trans s1)
  obtain ⟨t, x, len, v, nf⟩ := FiniteArityVeblenSurj.exists_nf 4 Fn' Fp γ ⟨γ, e⟩ (FiniteArityVeblenSurj.not_fixedAt_of_lt_svoStep g1 (l.trans top))
  obtain ⟨c, d, a, b, rfl⟩ : ∃ c d a b, t = [c, d, a, b] := by
    match t, len with
    | [c, d, a, b], _ => exact ⟨c, d, a, b, rfl⟩
  have big {t t' : List K} (n : t.length = t'.length) (h : LexLt t' t) (s : ∀ c ∈ t', c < V F t x) : V F t' 0 < V F t x := lt_of_lex Fn' Fp n.symm h s (V_pos Fn' Fp _ _)
  have c0 : c = 0 := by
    by_contra c0
    have := (V_normal Fn' Fp [c, d, a, b]).strictMono.monotone (zero_le (a := x))
    have w : svoStep 3 ≤ V F [c, d, a, b] x := by
      rcases (Order.one_le_iff_ne_zero.mpr c0).eq_or_lt with h | h
      · subst h
        by_cases z : d = 0 ∧ a = 0 ∧ b = 0
        · obtain ⟨rfl, rfl, rfl⟩ := z; exact this
        · refine (big rfl (t := [1, d, a, b]) (t' := [1, 0, 0, 0]) (.inr ⟨rfl, ?_⟩) (by rw [v]; simp [g1, pos_iff_ne_zero.mpr g0])).le
          by_cases d0 : d = 0
          · subst d0
            by_cases a0 : a = 0
            · subst a0; exact .inr ⟨rfl, .inr ⟨rfl, .inl (pos_iff_ne_zero.mpr fun h => z ⟨rfl, rfl, h⟩)⟩⟩
            · exact .inr ⟨rfl, .inl (pos_iff_ne_zero.mpr a0)⟩
          · exact .inl (pos_iff_ne_zero.mpr d0)
      · exact (big rfl (t := [c, d, a, b]) (t' := [1, 0, 0, 0]) (.inl h) (by rw [v]; simp [g1, pos_iff_ne_zero.mpr g0])).le
    rw [v] at w; exact absurd (l.trans top) (not_lt.mpr w)
  subst c0
  have v' : A d a b x = γ := by rw [← v]; exact (congrFun (V_pad Fn' Fp 1 [d, a, b]) x).symm
  have na : a < γ := by have := nf.1 a (by simp); rwa [v] at this
  have nb : b < γ := by have := nf.1 b (by simp); rwa [v] at this
  have nx : x < γ := by have := nf.2; rwa [v] at this
  have no (h : LexLt [1, 1, 1] [d, a, b]) : False := by
    have := lt_of_lex Fn' Fp (cs := [1, 1, 1]) (ds := [d, a, b]) (y := 0) (x := x) rfl h (by change ∀ c ∈ _, c < A d a b x; rw [v']; simp [g1]) (V_pos Fn' Fp _ _)
    exact absurd (l.trans this) (by change ¬ γ < A d a b x; rw [v']; exact lt_irrefl _)
  have ne : ¬ (d = 1 ∧ a = 1 ∧ b = 1) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd l (not_lt.mpr (by rw [← v']; exact (A_mono 1 1 1).monotone zero_le))
  have one {y : K} (h : ¬ 1 < y) : y = 0 ∨ y = 1 := by
    rcases (not_lt.mp h).eq_or_lt with h | h
    exacts [.inr h, .inl (Order.lt_one_iff.mp h)]
  have fo : Fo3 d a b := by
    rcases one fun h => no (.inl h) with rfl | rfl
    · exact .inl rfl
    rcases one fun h => no (.inr ⟨rfl, .inl h⟩) with rfl | rfl
    · exact .inr ⟨rfl, .inl rfl⟩
    rcases one fun h => no (.inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩) with rfl | rfl
    · exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ ne
  have n0 : ¬ (d = 0 ∧ a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have : A 0 0 0 x = ω ^ x := congrFun (V_zeros Fn' Fp 3) x
    rw [this, ← e] at v'
    exact absurd ((isNormal_opow one_lt_omega0).strictMono.injective v') nx.ne
  by_cases j : d = 0 ∧ b = 0 ∧ A 0 a 0 0 = a
  · obtain ⟨rfl, rfl, j'⟩ := j
    have x0 : x ≠ 0 := fun h => by rw [h, j'] at v'; exact na.ne v'
    refine ⟨0, a, 0, x - 1, fo, na, nb, (Ordinal.sub_le_self _ _).trans_lt nx, ?_⟩
    rw [R_ne n0, jj, if_pos ⟨rfl, rfl, j'⟩, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr x0), v']
  · exact ⟨d, a, b, x, fo, na, nb, nx, by rw [R_ne n0, jj, if_neg j, zero_add, v']⟩

/-! ### The names -/

/-- φ(…,1,0) is the least fixed point of the last place. -/
theorem last_one (d a : K) : V F [d, a, 1] 0 = Ordinal.deriv (V F [d, a, 0]) 0 := by
  have s := sec_props 2 Fn' Fp d
  have t := sec_props 1 s.1 s.2.1 a
  change veblenWith (Sec 1 (Sec 2 F d) a) 1 0 = deriv (veblenWith (Sec 1 (Sec 2 F d) a) 0) 0
  rw [veblenWith_zero]
  have := congrFun (veblenWith_add_one t.1 0) 0
  rwa [zero_add, veblenWith_zero] at this
/-- **φ(1,1,1,0) is the least ξ with φ(1,1,0,ξ) = ξ.** -/
theorem mu_fix : mu = Ordinal.deriv (V F [1, 1, 0]) 0 := last_one 1 1
/-- **The least ξ with φ(1,0,0,ξ) = ξ is φ(1,0,1,0).** -/
theorem xi_eq : Ordinal.deriv (V F [1, 0, 0]) 0 = V F [1, 0, 1] 0 := (last_one 1 0).symm
end LogicUnity.CrossRepo.WeakBase.Std.Mt
