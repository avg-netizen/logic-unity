import LogicUnity.CrossRepo.RoadWeakBaseLopSen
import LogicUnity.CrossRepo.RoadWeakBaseLopStd

/-! Reading of `lower-phi`: what `cV`, `NFV`, `Z1` say in an arbitrary model of RCA₀; φ(1,0,0,0) without the library's V; controls. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.AudLop
open LogicUnity.CrossRepo.WeakBase RCA0
set_option autoImplicit false
variable {𝔐 : Model.{u}} [RCA0 𝔐]

open Classical in
/-- **`cV` is determined by its clauses.** -/
theorem cV_unique {E : 𝔐.N → 𝔐.N → Ordering} (hE : OFn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (e : ∀ x y, E x y = CV E x y) (x y : 𝔐.N) : E x y = cV x y := by
  refine ind_sum2 (R := fun x y => E x y = cV x y) (by odd [hE.app2, ofn_cV.app2]) (fun x y ih => ?_) x y
  rw [e, cV_def]; exact CV_congr fun a b l => ih a b l
/-- **`NFV` is determined by its clause**, and so is `Z1`. -/
theorem nfv_unique {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0))
    (e : ∀ x, P x ↔ x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (P (a1 x) ∧ P (a2 x) ∧ P (a3 x) ∧ P (tl x)) ∧
      (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ cV (pt (tl x)) (pt x) ≠ .gt)) (x : 𝔐.N) : P x ↔ NFV x := by
  refine strong1 (R := fun x => P x ↔ NFV x) (by odd [sig_nfv.ap1, hP.ap1]) (fun x ih => ?_) x
  rw [e x, nfv_iff]
  by_cases x0 : x = 0
  · simp [x0]
  · rw [ih _ (a1_lt x0), ih _ (a2_lt x0), ih _ (a3_lt x0), ih _ (tl_lt x0)]
theorem zo_unique {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (e : ∀ x, P x ↔ x = 0 ∨ a1 x = 0 ∧ P (a2 x) ∧ P (a3 x) ∧ P (tl x)) (x : 𝔐.N) : P x ↔ Z1 x := by
  refine strong1 (R := fun x => P x ↔ Z1 x) (by odd [sig_zo.ap1, hP.ap1]) (fun x ih => ?_) x
  rw [e x, zo_iff]
  by_cases x0 : x = 0
  · simp [x0]
  · rw [ih _ (a2_lt x0), ih _ (a3_lt x0), ih _ (tl_lt x0)]

/-! ### The clauses, written out for first terms -/
section
variable {a b c a' b' c' : 𝔐.N}
theorem tv_tv (a b c a' b' c' : 𝔐.N) : cV (tv a b c 0) (tv a' b' c' 0) = sel (cV a a') (sel (cV b (tv a' b' c' 0)) (cV c (tv a' b' c' 0)) (if c = 0 then .eq else .gt) .gt)
    (sel (cV b b') (cV c (tv a' b' c' 0)) (cV c c') (cV c' (tv a b c 0)).swap) (sel (cV b' (tv a b c 0)) (cV c' (tv a b c 0)) (if c' = 0 then .eq else .gt) .gt).swap := by
  classical
  have := cV_pt (tv a b c 0) (tv a' b' c' 0)
  rw [pt_tv, pt_tv] at this; rw [this]; simp only [TV, U2, a1_tv, a2_tv, a3_tv, pt_tv]
end
theorem z_lt {x : 𝔐.N} (h : x ≠ 0) : cV 0 x = .lt := by classical rw [cV_def, CV, if_pos rfl, if_neg h]
/-- The first term of x is not above x. -/
theorem pt_low {x : 𝔐.N} (h : x ≠ 0) : cV (pt x) x ≠ .gt := by
  classical
  rw [cV_ne (pt_ne _) h, ← cV_pt, pt_pt, cV_refl, sel_eq, tl_pt]
  by_cases k : tl x = 0
  · rw [k, cV_refl]; simp
  · rw [z_lt k]; simp
theorem lt_le {x y z : 𝔐.N} (h : cV x y = .lt) (k : cV y z ≠ .gt) : cV x z = .lt := (cV_T3 x y z).2.1 h k
theorem le_lt {x y z : 𝔐.N} (h : cV x y ≠ .gt) (k : cV y z = .lt) : cV x z = .lt := (cV_T3 x y z).2.2.1 h k
theorem lt_ne {x y : 𝔐.N} (h : cV x y = .lt) : cV x y ≠ .gt := by rw [h]; simp
/-- A term below another first term: then the whole sum is below. -/
theorem sum_lt {z X : 𝔐.N} (h : z ≠ 0) (k : cV (pt z) X = .lt) (X0 : X ≠ 0) (p : pt X = X) : cV z X = .lt := by
  classical
  rw [cV_ne h X0, ← cV_pt, p, k]; rfl

/-- **a < φ(a,b,c) for every normal a**, in every model. So the condition on the first argument in `NFV` excludes nothing. -/
theorem a_below {a : 𝔐.N} (h : NFV a) (b c : 𝔐.N) : cV a (tv a b c 0) = .lt := by
  have key : ∀ z : 𝔐.N, NFV z → cV z a ≠ .gt → cV z (tv a b c 0) = .lt := fun z => by
    refine strong1 (R := fun z => NFV z → cV z a ≠ .gt → cV z (tv a b c 0) = .lt) (by simp only [ne_eq]; odd [sig_nfv.ap1, OFn.sig, ofn_cV.app2, Fn.tv]) (fun z ih n l => ?_) z
    by_cases z0 : z = 0
    · rw [z0]; exact z_lt (tv_ne _ _ _ _)
    obtain ⟨e, ⟨n1, n2, n3, -⟩, ⟨l1, l2, l3⟩, -⟩ := (nfv_iff.mp n).resolve_left z0
    have q {w : 𝔐.N} (k : cV w (pt z) = .lt) : cV w a = .lt := lt_le (lt_le k (pt_low z0)) l
    refine sum_lt z0 ?_ (tv_ne _ _ _ _) (pt_tv _ _ _ _)
    rw [show pt z = tv (a1 z) (a2 z) (a3 z) 0 by rw [e]; simp, tv_tv, q l1, sel_lt, ih _ (a2_lt z0) n2 (lt_ne (q l2)), sel_lt, ih _ (a3_lt z0) n3 (lt_ne (q l3))]
  exact key a h (by rw [cV_refl]; simp)
/-- The same for b < φ(0,b,c), when only the binary function occurs. (Not true for b with other first arguments: φ(0,b,0) = b for b = φ(1,0,0).) -/
theorem b_below {b : 𝔐.N} (h : NFV b) (o : Z1 b) (c : 𝔐.N) : cV b (tv 0 b c 0) = .lt := by
  have key : ∀ z : 𝔐.N, NFV z → Z1 z → cV z b ≠ .gt → cV z (tv 0 b c 0) = .lt := fun z => by
    refine strong1 (R := fun z => NFV z → Z1 z → cV z b ≠ .gt → cV z (tv 0 b c 0) = .lt) (by simp only [ne_eq]; odd [sig_nfv.ap1, sig_zo.ap1, OFn.sig, ofn_cV.app2, Fn.tv]) (fun z ih n o l => ?_) z
    by_cases z0 : z = 0
    · rw [z0]; exact z_lt (tv_ne _ _ _ _)
    obtain ⟨e, ⟨n1, n2, n3, -⟩, ⟨l1, l2, l3⟩, -⟩ := (nfv_iff.mp n).resolve_left z0
    obtain ⟨o1, o2, o3, -⟩ := (zo_iff.mp o).resolve_left z0
    have q {w : 𝔐.N} (k : cV w (pt z) = .lt) : cV w b = .lt := lt_le (lt_le k (pt_low z0)) l
    refine sum_lt z0 ?_ (tv_ne _ _ _ _) (pt_tv _ _ _ _)
    rw [show pt z = tv (a1 z) (a2 z) (a3 z) 0 by rw [e]; simp, tv_tv, o1, cV_refl, sel_eq, q l2, sel_lt, ih _ (a3_lt z0) n3 o3 (lt_ne (q l3))]
  exact key b h o (by rw [cV_refl]; simp)

/-! ### In each model the notations are those below φ(1,0,0,0), and below Γ₀ -/

/-- 0, φ(0,0,0), φ(φ(0,0,0),0,0), … and the same at the second place. -/
theorem towers : (∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ T 0 = 0 ∧ ∀ n, T (n + 1) = tv (T n) 0 0 0) ∧
    ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ T 0 = 0 ∧ ∀ n, T (n + 1) = tv 0 (T n) 0 0 := by
  constructor
  · obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun x s => if x = 0 then 0 else tv (ent s (pd x)) 0 0 0) (by odd [Fn.tv])
    exact ⟨F, hF, by rw [e]; simp, fun n => by rw [e, if_neg (succ_ne_zero _), pd_succ, (mkS_spec hF _).2.2 _ (lt_succ_self n)]⟩
  · obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun x s => if x = 0 then 0 else tv 0 (ent s (pd x)) 0 0) (by odd [Fn.tv])
    exact ⟨F, hF, by rw [e]; simp, fun n => by rw [e, if_neg (succ_ne_zero _), pd_succ, (mkS_spec hF _).2.2 _ (lt_succ_self n)]⟩

section
variable {T : 𝔐.N → 𝔐.N}
/-- An increasing sequence of the model is increasing at a distance. -/
theorem mono (hT : Fn fun v : Fin 1 → 𝔐.N => T (v 0)) (up : ∀ n, cV (T n) (T (n + 1)) = .lt) (a d : 𝔐.N) : a ≤ d → cV (T a) (T d) ≠ .gt := by
  refine strong1 (R := fun d => a ≤ d → cV (T a) (T d) ≠ .gt) (by simp only [ne_eq]; odd [OFn.sig, ofn_cV.app2, hT.app1]) (fun d ih l => ?_) d
  rcases l.eq_or_lt with l | l
  · rw [l, cV_refl]; simp
  · obtain ⟨m, rfl⟩ := (zero_or_succ d).resolve_left fun h => by rw [h] at l; exact not_lt_zero _ l
    exact lt_ne (le_lt (ih m (lt_succ_self m) ((lt_succ_le _ _).mp l)) (up m))

/-- **Each notation is below some φ(φ(…φ(0,0,0)…,0,0),0,0)**, with a height of the model; these are notations and increase. -/
theorem below_gate (hT : Fn fun v : Fin 1 → 𝔐.N => T (v 0)) (z : T 0 = 0) (s : ∀ n, T (n + 1) = tv (T n) 0 0 0) :
    (∀ n, NFV (T n) ∧ vLt (T n) (T (n + 1))) ∧ ∀ x : 𝔐.N, NFV x → vLt x (T (x + 1)) := by
  have nf : ∀ n, NFV (T n) := fun n => by
    refine strong1 (R := fun n => NFV (T n)) (by odd [sig_nfv.ap1, hT.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · rw [z]; exact nfv_zero
    · have i := ih m (lt_succ_self m)
      rw [s]; exact nfv_tv.mpr ⟨⟨i, nfv_zero, nfv_zero, nfv_zero⟩, ⟨a_below i _ _, z_lt (tv_ne _ _ _ _), z_lt (tv_ne _ _ _ _)⟩, .inl rfl⟩
  have up : ∀ n, cV (T n) (T (n + 1)) = .lt := fun n => by rw [s]; exact a_below (nf n) _ _
  refine ⟨fun n => ⟨nf n, up n⟩, fun x => ?_⟩
  refine strong1 (R := fun x => NFV x → vLt x (T (x + 1))) (by odd [sig_nfv.ap1, OFn.sig, ofn_cV.app2, hT.app1]) (fun x ih h => ?_) x
  by_cases x0 : x = 0
  · rw [x0, s]; exact z_lt (tv_ne _ _ _ _)
  obtain ⟨e, ⟨h1, h2, h3, -⟩, -, -⟩ := (nfv_iff.mp h).resolve_left x0
  have q {w : 𝔐.N} (l : w < x) (n : NFV w) : cV w (T x) = .lt := lt_le (ih w l n) (mono hT up _ _ ((lt_succ_le _ _).mp (add_lt_add_left l 1)))
  rw [s]
  refine sum_lt x0 ?_ (tv_ne _ _ _ _) (pt_tv _ _ _ _)
  have g {w : 𝔐.N} (k : cV w (T x) = .lt) : cV w (tv (T x) 0 0 0) = .lt := by rw [← s]; exact lt_le k (lt_ne (up x))
  rw [show pt x = tv (a1 x) (a2 x) (a3 x) 0 by rw [e]; simp, tv_tv, q (a1_lt x0) h1, sel_lt, g (q (a2_lt x0) h2), sel_lt, g (q (a3_lt x0) h3)]
/-- **The same for `Z1` and φ(0,φ(0,…,0),0)**: below Γ₀ in the sense of the model. -/
theorem below_gam (hT : Fn fun v : Fin 1 → 𝔐.N => T (v 0)) (z : T 0 = 0) (s : ∀ n, T (n + 1) = tv 0 (T n) 0 0) :
    (∀ n, (NFV (T n) ∧ Z1 (T n)) ∧ vLt (T n) (T (n + 1))) ∧ ∀ x : 𝔐.N, NFV x → Z1 x → vLt x (T (x + 1)) := by
  have nf : ∀ n, NFV (T n) ∧ Z1 (T n) ∧ cV (T n) (T (n + 1)) = .lt := fun n => by
    refine strong1 (R := fun n => NFV (T n) ∧ Z1 (T n) ∧ cV (T n) (T (n + 1)) = .lt) (by odd [sig_nfv.ap1, sig_zo.ap1, OFn.sig, ofn_cV.app2, hT.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · rw [s, z]; exact ⟨nfv_zero, zo_iff.mpr (.inl rfl), z_lt (tv_ne _ _ _ _)⟩
    · obtain ⟨i, j, k⟩ := ih m (lt_succ_self m)
      have o : Z1 (T (m + 1)) := by rw [s]; exact zo_iff.mpr (.inr (by rw [a1_tv, a2_tv, a3_tv, tl_tv]; exact ⟨rfl, j, zo_iff.mpr (.inl rfl), zo_iff.mpr (.inl rfl)⟩))
      have n : NFV (T (m + 1)) := by
        rw [s]; exact nfv_tv.mpr ⟨⟨nfv_zero, i, nfv_zero, nfv_zero⟩, ⟨z_lt (tv_ne _ _ _ _), by rw [← s]; exact k, z_lt (tv_ne _ _ _ _)⟩, .inl rfl⟩
      refine ⟨n, o, ?_⟩
      rw [s (m + 1)]
      conv_lhs => rw [s m]
      rw [s m] at k
      rw [tv_tv, cV_refl, sel_eq, k, sel_lt]; exact z_lt (tv_ne _ _ _ _)
  refine ⟨fun n => ⟨⟨(nf n).1, (nf n).2.1⟩, (nf n).2.2⟩, fun x => ?_⟩
  have up := fun n => (nf n).2.2
  refine strong1 (R := fun x => NFV x → Z1 x → vLt x (T (x + 1))) (by odd [sig_nfv.ap1, sig_zo.ap1, OFn.sig, ofn_cV.app2, hT.app1]) (fun x ih h o => ?_) x
  by_cases x0 : x = 0
  · rw [x0, s]; exact z_lt (tv_ne _ _ _ _)
  obtain ⟨e, ⟨h1, h2, h3, -⟩, -, -⟩ := (nfv_iff.mp h).resolve_left x0
  obtain ⟨o1, o2, o3, -⟩ := (zo_iff.mp o).resolve_left x0
  have q {w : 𝔐.N} (l : w < x) (n : NFV w) (o : Z1 w) : cV w (T x) = .lt := lt_le (ih w l n o) (mono hT up _ _ ((lt_succ_le _ _).mp (add_lt_add_left l 1)))
  rw [s]
  refine sum_lt x0 ?_ (tv_ne _ _ _ _) (pt_tv _ _ _ _)
  have g {w : 𝔐.N} (k : cV w (T x) = .lt) : cV w (tv 0 (T x) 0 0) = .lt := by rw [← s]; exact lt_le k (lt_ne (up x))
  rw [show pt x = tv (a1 x) (a2 x) (a3 x) 0 by rw [e]; simp, tv_tv, o1, cV_refl, sel_eq, q (a2_lt x0) h2 o2, sel_lt, g (q (a3_lt x0) h3 o3)]
end
end LogicUnity.CrossRepo.WeakBase.AudLop

/-! ### φ(1,0,0,0) without the library's V -/
namespace LogicUnity.CrossRepo.WeakBase.AudLop.Std
open LogicUnity.CrossRepo.WeakBase.Std.Lop Ordinal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
/-- The value named in `phi_type` is the least fixed point of x ↦ φ(x,0,0); φ(1,0,0) is Γ₀ (`tier_gam`). -/
theorem least_fixed : IsLeast {x : Ordinal.{0} | FiniteArityVeblen.V (fun x : Ordinal.{0} => ω ^ x) [x, 0] 0 = x} (FiniteArityVeblen.V (fun x : Ordinal.{0} => ω ^ x) [1, 0, 0] 0) := by
  have t (x y z : Ordinal.{0}) : FiniteArityVeblen.V (fun x : Ordinal.{0} => ω ^ x) [x, y] z = tri x y z := by rw [ternary]; rfl
  have g : FiniteArityVeblen.V (fun x : Ordinal.{0} => ω ^ x) [1, 0, 0] 0 = top := top_eq.symm
  rw [g]
  constructor
  · change FiniteArityVeblen.V _ [top, 0] 0 = top
    rw [t, tri_zero]; exact (gate_data top_range).2 1 (by norm_num)
  · intro x hx
    change FiniteArityVeblen.V _ [x, 0] 0 = x at hx
    rw [t] at hx
    by_contra k
    obtain ⟨a, la, b, lb, c, lc, e⟩ := tri_ex (not_le.mp k) (by obtain ⟨y, h⟩ := tri_root x 0 0; exact ⟨y, by rw [← hx, h]; rfl⟩)
    have := cmp_a (b := b) (c := c) (b' := 0) (c' := 0) la
    rw [hx, (cmp_eq_lt_iff _ _).mpr lb, sel_lt, (cmp_eq_lt_iff _ _).mpr lc] at this
    exact absurd e (ne_of_lt this)
end LogicUnity.CrossRepo.WeakBase.AudLop.Std
open LogicUnity.CrossRepo.WeakBase
#print axioms AudLop.cV_unique
#print axioms AudLop.nfv_unique
#print axioms AudLop.zo_unique
#print axioms AudLop.tv_tv
#print axioms AudLop.a_below
#print axioms AudLop.towers
#print axioms AudLop.below_gate
#print axioms AudLop.below_gam
#print axioms AudLop.Std.least_fixed
#print axioms Std.Lop.phi_type
#print axioms Std.Lop.gam_type
#print axioms cC_sV
#print axioms Uni.nd_phi_prv
#print axioms Uni.nd_gam_prv
#print axioms Uni.cod_phi_prv
#print axioms Uni.cod_gam_prv
#print axioms Uni.phi_map_prv
#print axioms Uni.phiSent_nat
#print axioms Uni.prevSent_not
