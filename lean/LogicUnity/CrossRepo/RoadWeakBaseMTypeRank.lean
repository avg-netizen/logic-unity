import LogicUnity.CrossRepo.RoadWeakBaseMTypeOrd
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdNot

/-!
# WEAK BASE: the system M has on ℕ the order type φ(1,1,1,0)

M is the class of expressions of `RoadWeakBaseSwapOrdNot`: the seed, ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,0;s⟩ with p, q in M and s a sorted sum of atoms in M. `moSent` says that no sequence in it descends.
* `r u`, `sg s`: the ordinal of an expression and of a sum: 0 for the seed; φ(0,p,q,s), φ(1,0,q,s), φ(1,1,0,s) for the three forms, with the shifts of `R`; a sum of atoms a is the sum of the ω^(r a).
* **`cE_r`**: on M the comparator compares these ordinals. `r_lt`, `r_ex`: they are exactly the ordinals below φ(1,1,1,0).
* **`mo_rank`**, **`mo_type`**: so the order type of M, with ≡ as equality, is φ(1,1,1,0) = `FiniteArityVeblen.V (ω ^ ·) [1,1,1] 0`, the least ξ with φ(1,1,0,ξ) = ξ (`mu_fix`).
The model is ℕ with all sets. Nothing is said about provability.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Mt
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_iff ms_iff mo_seed ms_nil mo_mv Shp)
open scoped Ordinal

set_option autoImplicit false

abbrev Q := standard.N
variable {u v s t x y : Q}

/-! ### The values -/

open Classical in
/-- The value as an atom and as a sum. -/
noncomputable def rs (x : Q) : K × K := if h : x = 0 then (0, 0) else
  have := t1_lt h; have := t2_lt h; have := t3_lt h; have := ato_lt h; have := tl_lt h
  (if hd x = 0 then R 0 (rs (t1 x)).1 (rs (t2 x)).1 (rs (t3 x)).2 else if hd x = 1 then R 1 (rs (t1 x)).1 (rs (t2 x)).1 (rs (t3 x)).2 else R 1 1 0 (rs (t3 x)).2,
    ω ^ (rs (ato x)).1 + (rs (tl x)).2)
termination_by (show ℕ from x)
/-- **The ordinal of an expression**, and that of a sum. -/
noncomputable def r (x : Q) : K := (rs x).1
noncomputable def sg (x : Q) : K := (rs x).2
theorem r_zero : r 0 = 0 := by rw [r, rs, dif_pos rfl]
theorem sg_zero : sg 0 = 0 := by rw [sg, rs, dif_pos rfl]
theorem r_0 (h : u ≠ 0) (k : hd u = 0) : r u = R 0 (r (t1 u)) (r (t2 u)) (sg (t3 u)) := by rw [r, rs, dif_neg h]; exact if_pos k
theorem r_1 (h : u ≠ 0) (k : hd u = 1) : r u = R 1 (r (t1 u)) (r (t2 u)) (sg (t3 u)) := by
  rw [r, rs, dif_neg h]; exact (if_neg (by rw [k]; exact one_ne)).trans (if_pos k)
theorem r_2 (h : u ≠ 0) (k : hd u = 1 + 1) : r u = R 1 1 0 (sg (t3 u)) := by
  have a : (1 + 1 : Q) ≠ 0 := (Nat.zero_lt_two).ne'
  have b : (1 + 1 : Q) ≠ 1 := (Nat.one_lt_two).ne'
  rw [r, rs, dif_neg h]; exact (if_neg (by rw [k]; exact a)).trans (if_neg (by rw [k]; exact b))
theorem sg_ne (h : s ≠ 0) : sg s = ω ^ r (ato s) + sg (tl s) := by rw [sg, rs, dif_neg h]; rfl
theorem sg_eq0 : sg s = 0 ↔ s = 0 := ⟨fun h => by
  by_contra k; rw [sg_ne k] at h; exact absurd h ((opow_pos _ omega0_pos).trans_le le_self_add).ne', fun h => by rw [h, sg_zero]⟩
/-- The three forms, with the coordinates of the value. -/
theorem forms (h : Mo u) (u0 : u ≠ 0) : (hd u = 0 ∧ r u = R 0 (r (t1 u)) (r (t2 u)) (sg (t3 u))) ∨ (hd u = 1 ∧ r (t1 u) = 0 ∧ r u = R 1 (r (t1 u)) (r (t2 u)) (sg (t3 u))) ∨
    (hd u = 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0 ∧ r u = R 1 1 0 (sg (t3 u))) := by
  obtain ⟨-, f, -⟩ := (mo_iff.mp h).resolve_left u0
  rcases f with f | ⟨f, g⟩ | ⟨f, g, k⟩
  · exact .inl ⟨f, r_0 u0 f⟩
  · exact .inr (.inl ⟨f, by rw [g, r_zero], r_1 u0 f⟩)
  · exact .inr (.inr ⟨f, g, k, r_2 u0 f⟩)
theorem r_pos (h : Mo u) (u0 : u ≠ 0) : 0 < r u := by
  rcases forms h u0 with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] <;> exact R_pos

/-! ### The comparison -/

theorem cons_ge (x y : Q) : x + y ≤ cons x y := by
  refine le_trans ?_ (show pair x y ≤ cons x y from le_self_add)
  unfold pair
  rcases zero_or_succ (x + y) with h | ⟨z, h⟩
  · rw [h]; exact zero_le
  · rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1) + x, by ring⟩
/-- The atoms of a sum: the sizes. -/
theorem two_ato (h : Ms s) (s0 : s ≠ 0) : ato (tl s) + ato s ≤ s := by
  obtain ⟨-, e, -⟩ := (ms_iff.mp h).resolve_left s0
  have a : ato s ≤ hd s := (pd_le _).trans (hd_le _)
  have b : ato (tl s) ≤ tl s := (pd_le _).trans ((hd_le _).trans (hd_le _))
  have c : hd s + tl s ≤ s := by conv_rhs => rw [e, tm]
                                 have := cons_ge (hd s) (tl s)
                                 have f : hd s = cons (op s) 0 := by conv_lhs => rw [e, tm, hd_cons]
                                 rw [← f]; exact this
  exact (add_le_add b a).trans ((add_comm _ _).trans_le c)
/-- A sum is below ω^e if its first atom is below e. -/
theorem lead {M : Q} (H : ∀ a b : Q, a + b < M → Mo a → Mo b → cE a b = cmp (r a) (r b)) (s : Q) : s < M → Ms s → s ≠ 0 → ∀ e, r (ato s) < e → sg s < ω ^ e := by
  refine Nat.strong_induction_on (p := fun s : ℕ => (show Q from s) < M → Ms (show Q from s) → (show Q from s) ≠ 0 → ∀ e, r (ato (show Q from s)) < e → sg (show Q from s) < ω ^ e) s fun s ih l h s0 e he => ?_
  have p := isPrincipal_add_omega0_opow e
  obtain ⟨o, -, srt, m, t⟩ := (ms_iff.mp h).resolve_left s0
  rw [sg_ne s0]
  refine p ((opow_lt_opow_iff_right one_lt_omega0).mpr he) ?_
  by_cases t0 : tl (show Q from s) = 0
  · rw [t0, sg_zero]; exact opow_pos _ omega0_pos
  obtain ⟨o', -, -, m', -⟩ := (ms_iff.mp t).resolve_left t0
  refine ih _ (tl_lt s0) ((tl_lt s0).trans l) t t0 e ((not_lt.mp fun g => srt.resolve_left t0 ?_).trans_lt he)
  rw [ST, if_neg o', if_neg o, H _ _ ((two_ato h s0).trans_lt l) m' m, (cmp_eq_gt_iff _ _).mpr g]; rfl
open Classical in
/-- **The scan of the sum**: it compares the sum with the value of x. -/
theorem s3_val (h : Ms s) {z : K} (e : ω ^ z = z) (L : s ≠ 0 → ∀ e, r (ato s) < e → sg s < ω ^ e) {c : Ordering} (hc : s ≠ 0 → c = cmp (r (ato s)) z) :
    (if s = 0 ∨ op s = 0 then .lt else sel c .lt (if xp s = 0 ∧ tl s = 0 then .eq else .gt) .gt) = cmp (sg s) z := by
  have z0 : 0 < z := by rw [← e]; exact opow_pos _ omega0_pos
  by_cases s0 : s = 0
  · rw [if_pos (.inl s0), s0, sg_zero]; exact ((cmp_eq_lt_iff _ _).mpr z0).symm
  obtain ⟨o, f, -, -, -⟩ := (ms_iff.mp h).resolve_left s0
  have xz : xp s = 0 := by rw [f, xp_tm]
  rw [if_neg (by rintro (h | h); exacts [s0 h, o h]), hc s0]
  rcases lt_trichotomy (r (ato s)) z with l | l | l
  · rw [(cmp_eq_lt_iff _ _).mpr l, sel_lt]; exact ((cmp_eq_lt_iff _ _).mpr ((L s0 z l).trans_eq e)).symm
  · rw [(cmp_eq_eq_iff _ _).mpr l, sel_eq, sg_ne s0, l, e]
    by_cases t0 : tl s = 0
    · rw [if_pos ⟨xz, t0⟩, t0, sg_zero, _root_.add_zero]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
    · rw [if_neg fun h => t0 h.2]
      refine ((cmp_eq_gt_iff _ _).mpr ?_).symm
      exact lt_add_of_pos_right z (pos_iff_ne_zero.mpr (sg_eq0.not.mpr t0))
  · rw [(cmp_eq_gt_iff _ _).mpr l, sel_gt]
    refine ((cmp_eq_gt_iff _ _).mpr ?_).symm
    rw [sg_ne s0]; conv_lhs => rw [← e]
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_le le_self_add
theorem csw (a b : K) : (cmp a b).swap = cmp b a := _root_.cmp_swap a b
open Classical in
/-- **On M the comparator compares the ordinals.** -/
theorem cE_N : ∀ N : ℕ, (∀ a b : Q, (show ℕ from a + b) < N → Mo a → Mo b → cE a b = cmp (r a) (r b)) ∧ ∀ a b : Q, (show ℕ from a + b) < N → Ms a → Ms b → cC a b = cmp (sg a) (sg b)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨IE, IC⟩ := cE_N N
    constructor
    · intro u v l hu hv
      have H (a b : Q) (k : a + b < u + v) : Mo a → Mo b → cE a b = cmp (r a) (r b) := IE a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from u + v) from k) (Nat.le_of_lt_succ l))
      have HC (a b : Q) (k : a + b < u + v) : Ms a → Ms b → cC a b = cmp (sg a) (sg b) := IC a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from u + v) from k) (Nat.le_of_lt_succ l))
      rw [cE_def, SE]
      by_cases u0 : u = 0
      · rw [if_pos u0, u0, r_zero]
        by_cases v0 : v = 0
        · rw [if_pos v0, v0, r_zero]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
        · rw [if_neg v0]; exact ((cmp_eq_lt_iff _ _).mpr (r_pos hv v0)).symm
      by_cases v0 : v = 0
      · rw [if_neg u0, if_pos v0, v0, r_zero]; exact ((cmp_eq_gt_iff _ _).mpr (r_pos hu u0)).symm
      rw [if_neg u0, if_neg v0]
      obtain ⟨-, -, u1, u2, u3⟩ := (mo_iff.mp hu).resolve_left u0
      obtain ⟨-, -, v1, v2, v3⟩ := (mo_iff.mp hv).resolve_left v0
      have A3 (e : ω ^ r v = r v) : S3 cE u v = cmp (sg (t3 u)) (r v) := s3_val u3 e (lead H _ ((t3_lt u0).trans_le le_self_add) u3) fun s0 =>
        H _ _ (add_lt_add_left (ato3_lt u0) v) ((ms_iff.mp u3).resolve_left s0).2.2.2.1 hv
      have B3 (e : ω ^ r u = r u) : S3 cE v u = cmp (sg (t3 v)) (r u) := s3_val v3 e (lead H _ ((t3_lt v0).trans_le le_add_self) v3) fun s0 =>
        H _ _ (by rw [add_comm u v]; exact add_lt_add_left (ato3_lt v0) u) ((ms_iff.mp v3).resolve_left s0).2.2.2.1 hu
      have A2 (e : ω ^ r v = r v) : S2 cE u v = sel (cmp (r (t2 u)) (r v)) (cmp (sg (t3 u)) (r v)) (if sg (t3 u) = 0 then .eq else .gt) .gt := by
        rw [S2, A3 e, H _ _ (add_lt_add_left (t2_lt u0) v) u2 hv]; simp only [sg_eq0]
      have B2 (e : ω ^ r u = r u) : S2 cE v u = sel (cmp (r (t2 v)) (r u)) (cmp (sg (t3 v)) (r u)) (if sg (t3 v) = 0 then .eq else .gt) .gt := by
        rw [S2, B3 e, H _ _ (by rw [add_comm u v]; exact add_lt_add_left (t2_lt v0) u) v2 hu]; simp only [sg_eq0]
      have A1 : S1 cE u v = sel (cmp (r (t1 u)) (r v)) (S2 cE u v) .gt .gt := by rw [S1, H _ _ (add_lt_add_left (t1_lt u0) v) u1 hv]
      have B1 : S1 cE v u = sel (cmp (r (t1 v)) (r u)) (S2 cE v u) .gt .gt := by rw [S1, H _ _ (by rw [add_comm u v]; exact add_lt_add_left (t1_lt v0) u) v1 hu]
      have E1 := H _ _ (add_lt_add (t1_lt u0) (t1_lt v0)) u1 v1
      have E2 := H _ _ (add_lt_add (t2_lt u0) (t2_lt v0)) u2 v2
      have E3 := HC _ _ (add_lt_add (t3_lt u0) (t3_lt v0)) u3 v3
      -- stage 0 below stage 1 or 2; the same with the sides exchanged
      have low {a b x a' b' x' : K} {S : Ordering} (h : ω ^ R 1 a' b' x' = R 1 a' b' x' → S = sel (cmp b (R 1 a' b' x')) (cmp x (R 1 a' b' x')) (if x = 0 then .eq else .gt) .gt) :
          sel (cmp a (R 1 a' b' x')) S .gt .gt = cmp (R 0 a b x) (R 1 a' b' x') := by
        have e := R_eps (d := 1) (a := a') (b := b') (x := x') (by simp)
        rcases lt_trichotomy a (R 1 a' b' x') with k | k | k
        · rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt, h e]; exact (cmp_low (.inl zero_lt_one) k).symm
        · rw [(cmp_eq_eq_iff _ _).mpr k, sel_eq]; exact ((cmp_eq_gt_iff _ _).mpr (k.symm.trans_lt R_gt_a)).symm
        · rw [(cmp_eq_gt_iff _ _).mpr k, sel_gt]; exact ((cmp_eq_gt_iff _ _).mpr (k.trans_le R_a)).symm
      have mid {b x x' : K} {S : Ordering} (h : ω ^ R 1 1 0 x' = R 1 1 0 x' → S = sel (cmp b (R 1 1 0 x')) (cmp x (R 1 1 0 x')) (if x = 0 then .eq else .gt) .gt) :
          sel (cmp 0 (R 1 1 0 x')) S .gt .gt = cmp (R 1 0 b x) (R 1 1 0 x') := by
        have e := R_eps (d := 1) (a := 1) (b := 0) (x := x') (by simp)
        rw [(cmp_eq_lt_iff _ _).mpr R_pos, sel_lt, h e]; exact (cmp_low (.inr ⟨rfl, zero_lt_one⟩) R_pos).symm
      -- the same stage 0 or 1
      have same {d : K} (p : r u = R d (r (t1 u)) (r (t2 u)) (sg (t3 u))) (q : r v = R d (r (t1 v)) (r (t2 v)) (sg (t3 v))) :
          sel (cE (t1 u) (t1 v)) (S2 cE u v) (sel (cE (t2 u) (t2 v)) (S3 cE u v) (cC (t3 u) (t3 v)) (S3 cE v u).swap) (S2 cE v u).swap = cmp (r u) (r v) := by
        rw [E1, E2, E3]
        rcases lt_trichotomy (r (t1 u)) (r (t1 v)) with k | k | k
        · have e : ω ^ r v = r v := by rw [q]; exact R_eps (ne0 (d := d) (b := 0) (.inr ⟨rfl, .inl k⟩))
          rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt, A2 e, p, q]
          exact (cmp_low (.inr ⟨rfl, k⟩) (k.trans_le R_a)).symm
        · rw [(cmp_eq_eq_iff _ _).mpr k, sel_eq]
          rw [k] at p
          rcases lt_trichotomy (r (t2 u)) (r (t2 v)) with m | m | m
          · have e : ω ^ r v = r v := by rw [q]; exact R_eps (ne0 (d := d) (a := r (t1 v)) (.inr ⟨rfl, .inr ⟨rfl, m⟩⟩))
            rw [(cmp_eq_lt_iff _ _).mpr m, sel_lt, A3 e, p, q]; exact (cmp_mid m).symm
          · rw [(cmp_eq_eq_iff _ _).mpr m, sel_eq, p, q, m]; exact cmp_same.symm
          · have e : ω ^ r u = r u := by rw [p]; exact R_eps (ne0 (d := d) (a := r (t1 v)) (.inr ⟨rfl, .inr ⟨rfl, m⟩⟩))
            rw [(cmp_eq_gt_iff _ _).mpr m, sel_gt, B3 e, p, q, ← cmp_mid m, csw]
        · have e : ω ^ r u = r u := by rw [p]; exact R_eps (ne0 (d := d) (b := 0) (.inr ⟨rfl, .inl k⟩))
          rw [(cmp_eq_gt_iff _ _).mpr k, sel_gt, B2 e, p, q, ← cmp_low (.inr ⟨rfl, k⟩) (k.trans_le R_a), csw]
      have o1 : (0 : Q) < 1 := Nat.zero_lt_one
      have o2 : (0 : Q) < 1 + 1 := Nat.zero_lt_two
      have o3 : (1 : Q) < 1 + 1 := Nat.one_lt_two
      rcases forms hu u0 with ⟨a, p⟩ | ⟨a, z, p⟩ | ⟨a, z, z', p⟩ <;> rcases forms hv v0 with ⟨b, q⟩ | ⟨b, w, q⟩ | ⟨b, w, w', q⟩
      · rw [if_neg (by rw [a, b]; exact lt_irrefl _), if_neg (by rw [a, b]; exact lt_irrefl _)]; exact same p q
      · rw [if_pos (by rw [a, b]; exact o1), A1, p, q]; exact low fun e => by rw [A2 (by rw [q]; exact e), q]
      · rw [if_pos (by rw [a, b]; exact o2), A1, p, q]; exact low fun e => by rw [A2 (by rw [q]; exact e), q]
      · rw [if_neg (by rw [a, b]; exact not_lt.mpr o1.le), if_pos (by rw [a, b]; exact o1), B1, p, q, low fun e => by rw [B2 (by rw [p]; exact e), p], csw]
      · rw [if_neg (by rw [a, b]; exact lt_irrefl _), if_neg (by rw [a, b]; exact lt_irrefl _)]; exact same p q
      · rw [if_pos (by rw [a, b]; exact o3), A1, p, q, z]; exact mid fun e => by rw [A2 (by rw [q]; exact e), q]
      · rw [if_neg (by rw [a, b]; exact not_lt.mpr o2.le), if_pos (by rw [a, b]; exact o2), B1, p, q, low fun e => by rw [B2 (by rw [p]; exact e), p], csw]
      · rw [if_neg (by rw [a, b]; exact not_lt.mpr o3.le), if_pos (by rw [a, b]; exact o3), B1, p, q, w, mid fun e => by rw [B2 (by rw [p]; exact e), p], csw]
      · rw [if_neg (by rw [a, b]; exact lt_irrefl _), if_neg (by rw [a, b]; exact lt_irrefl _), E1, E2, E3, z, z', w, w', p, q]
        rw [(cmp_eq_eq_iff _ _).mpr rfl, sel_eq, sel_eq]; exact cmp_same.symm
    · intro s t l hs ht
      have H (a b : Q) (k : a + b < s + t) : Mo a → Mo b → cE a b = cmp (r a) (r b) := IE a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from s + t) from k) (Nat.le_of_lt_succ l))
      have HC (a b : Q) (k : a + b < s + t) : Ms a → Ms b → cC a b = cmp (sg a) (sg b) := IC a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from s + t) from k) (Nat.le_of_lt_succ l))
      rw [cC_def, SC]
      by_cases s0 : s = 0
      · rw [if_pos s0, s0, sg_zero]
        by_cases t0 : t = 0
        · rw [if_pos t0, t0, sg_zero]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
        · rw [if_neg t0]; exact ((cmp_eq_lt_iff _ _).mpr (pos_iff_ne_zero.mpr (sg_eq0.not.mpr t0))).symm
      by_cases t0 : t = 0
      · rw [if_neg s0, if_pos t0, t0, sg_zero]; exact ((cmp_eq_gt_iff _ _).mpr (pos_iff_ne_zero.mpr (sg_eq0.not.mpr s0))).symm
      obtain ⟨o, e, -, m, k⟩ := (ms_iff.mp hs).resolve_left s0
      obtain ⟨o', e', -, m', k'⟩ := (ms_iff.mp ht).resolve_left t0
      have xz : xp s = 0 := by rw [e, xp_tm]
      have xz' : xp t = 0 := by rw [e', xp_tm]
      have ps : 0 < s := pos_iff_ne_zero.mpr s0
      have pt : 0 < t := pos_iff_ne_zero.mpr t0
      rw [if_neg s0, if_neg t0, ST, if_neg o, if_neg o', H _ _ (add_lt_add (ato_lt s0) (ato_lt t0)) m m', xz, xz', cN_refl, HC _ _ (add_lt_add (tl_lt s0) (tl_lt t0)) k k']
      rcases lt_trichotomy (r (ato s)) (r (ato t)) with g | g | g
      · rw [(cmp_eq_lt_iff _ _).mpr g]
        exact ((cmp_eq_lt_iff _ _).mpr ((lead H s (lt_add_of_pos_right s pt) hs s0 _ g).trans_le (by rw [sg_ne t0]; exact le_self_add))).symm
      · rw [(cmp_eq_eq_iff _ _).mpr g, sel_eq, sel_eq, sg_ne s0, sg_ne t0, g]
        exact (StrictMono.cmp_map_eq (f := fun x : K => ω ^ r (ato t) + x) (fun x y l => (add_lt_add_iff_left _).mpr l) _ _).symm
      · rw [(cmp_eq_gt_iff _ _).mpr g]
        exact ((cmp_eq_gt_iff _ _).mpr ((lead H t (lt_add_of_pos_left t ps) ht t0 _ g).trans_le (by rw [sg_ne s0]; exact le_self_add))).symm
/-- **On M the comparator compares the ordinals.** -/
theorem cE_r (h : Mo u) (k : Mo v) : cE u v = cmp (r u) (r v) := (cE_N _).1 u v (Nat.lt_succ_self _) h k

/-! ### The values are the ordinals below φ(1,1,1,0) -/

theorem r_lt_both (x : Q) : (Mo x → r x < mu) ∧ (Ms x → sg x < mu) := by
  refine Nat.strong_induction_on (p := fun x : ℕ => (Mo (show Q from x) → r (show Q from x) < mu) ∧ (Ms (show Q from x) → sg (show Q from x) < mu)) x fun x ih => ?_
  have m0 : (0 : K) < mu := zero_lt_one.trans mu_one
  by_cases x0 : (show Q from x) = 0
  · rw [x0, r_zero, sg_zero]; exact ⟨fun _ => m0, fun _ => m0⟩
  constructor
  · intro h
    obtain ⟨-, -, h1, h2, h3⟩ := (mo_iff.mp h).resolve_left x0
    have i1 := (ih _ (t1_lt x0)).1 h1; have i2 := (ih _ (t2_lt x0)).1 h2; have i3 := (ih _ (t3_lt x0)).2 h3
    rcases forms h x0 with ⟨-, e⟩ | ⟨-, z, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
    · exact R_lt_mu (.inl rfl) i1 i2 i3
    · exact R_lt_mu (.inr ⟨rfl, .inl z⟩) i1 i2 i3
    · exact R_lt_mu (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩) mu_one m0 i3
  · intro h
    obtain ⟨-, -, -, m, t⟩ := (ms_iff.mp h).resolve_left x0
    rw [sg_ne x0]
    exact mu_add (((opow_lt_opow_iff_right one_lt_omega0).mpr ((ih _ (ato_lt x0)).1 m)).trans_eq mu_eps) ((ih _ (tl_lt x0)).2 t)
theorem r_lt (h : Mo u) : r u < mu := (r_lt_both u).1 h
/-- If each ordinal below γ is the value of an atom, each below ω^γ is that of a sum. -/
theorem sum_ex {γ : K} (H : ∀ e < γ, ∃ u : Q, Mo u ∧ r u = e) (o : K) : o < ω ^ γ → ∃ s : Q, Ms s ∧ sg s = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    by_cases o0 : o = 0
    · exact ⟨0, ms_nil, by rw [o0, sg_zero]⟩
    obtain ⟨k, hk⟩ := lt_omega0.mp (div_opow_log_lt o one_lt_omega0)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := div_opow_log_pos ω o0; rw [hk, z] at this; simp at this
    have l2 : o % ω ^ log ω o < ω ^ log ω o := mod_lt _ (opow_pos _ omega0_pos).ne'
    have eo : o = ω ^ log ω o + (ω ^ log ω o * (m : K) + o % ω ^ log ω o) := by
      conv_lhs => rw [← div_add_mod o (ω ^ log ω o), hk]
      rw [← add_assoc]; congr 1
      rw [show ((m + 1 : ℕ) : K) = 1 + (m : K) by rw [Nat.add_comm]; push_cast; rfl, mul_add, mul_one]
    have lr : ω ^ log ω o * (m : K) + o % ω ^ log ω o < o := by
      conv_rhs => rw [← div_add_mod o (ω ^ log ω o), hk]
      refine ((add_lt_add_iff_left _).mpr l2).trans_le ?_
      rw [show ((m + 1 : ℕ) : K) = (m : K) + 1 by push_cast; rfl, mul_add, mul_one]; exact le_self_add
    obtain ⟨u, hu, eu⟩ := H (log ω o) ((opow_lt_opow_iff_right one_lt_omega0).mp ((opow_log_le_self ω o0).trans_lt h))
    obtain ⟨S, hS, eS⟩ := ih _ lr (lr.trans h)
    have n0 : tm (u + 1) 0 S ≠ 0 := tm_ne _ _ _
    refine ⟨tm (u + 1) 0 S, ms_iff.mpr (.inr ⟨by rw [op_tm]; exact RCA0.succ_ne_zero u, by rw [op_tm, tl_tm], ?_, by rw [ato_tm, pd_succ]; exact hu, by rw [tl_tm]; exact hS⟩), ?_⟩
    · rw [tl_tm]
      by_cases S0 : S = 0
      · exact .inl S0
      obtain ⟨o', e', -, m', -⟩ := (ms_iff.mp hS).resolve_left S0
      have xz : xp S = 0 := by rw [e', xp_tm]
      have le : r (ato S) ≤ r u := by
        rw [eu]
        refine le_log_of_opow_le one_lt_omega0 (le_trans ?_ lr.le)
        rw [← eS, sg_ne S0]; exact le_self_add
      refine .inr ?_
      rw [ST, if_neg o', op_tm, if_neg (RCA0.succ_ne_zero u), ato_tm, pd_succ, xp_tm, xz, cN_refl, cE_r m' hu]
      rcases le.lt_or_eq with l | l
      · rw [(cmp_eq_lt_iff _ _).mpr l]; simp
      · rw [(cmp_eq_eq_iff _ _).mpr l]; simp
    · rw [sg_ne n0, ato_tm, pd_succ, tl_tm, eu, eS]; exact eo.symm
/-- **Each ordinal below φ(1,1,1,0) is the value of an expression in M.** -/
theorem r_ex (o : K) : o < mu → ∃ u : Q, Mo u ∧ r u = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    have H : ∀ e < o, ∃ u : Q, Mo u ∧ r u = e := fun e l => ih e l (l.trans h)
    by_cases o0 : o = 0
    · exact ⟨0, mo_seed, by rw [o0, r_zero]⟩
    by_cases e : ω ^ o = o
    · obtain ⟨d, a, b, x, f, la, lb, lx, v⟩ := R_ex h e
      obtain ⟨P, hP, eP⟩ := H a la
      obtain ⟨B, hB, eB⟩ := H b lb
      obtain ⟨S, hS, eS⟩ := sum_ex H x (lx.trans_eq e.symm)
      rcases f with rfl | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · exact ⟨mv 0 P B S, mo_mv.mpr ⟨.inl rfl, hP, hB, hS⟩, by rw [r_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv, eP, eB, eS, v]⟩
      · exact ⟨mv 1 0 B S, mo_mv.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), mo_seed, hB, hS⟩, by rw [r_1 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv, r_zero, eB, eS, v]⟩
      · exact ⟨mv (1 + 1) 0 0 S, mo_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), mo_seed, mo_seed, hS⟩, by rw [r_2 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t3_mv, eS, v]⟩
    · have le : o ≤ ω ^ o := (isNormal_opow one_lt_omega0).strictMono.le_apply
      obtain ⟨S, hS, eS⟩ := sum_ex H (o - 1) ((Ordinal.sub_le_self _ _).trans_lt (le.lt_of_ne (Ne.symm e)))
      refine ⟨mv 0 0 0 S, mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, hS⟩, ?_⟩
      rw [r_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv, r_zero, eS, R_zero, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr o0)]

/-! ### The order type -/

/-- **M is the ordinals below φ(1,1,1,0)**: a map of M onto them that keeps and reflects the order, and with it ≡. -/
theorem mo_rank : ∃ f : Q → K, (∀ u v, Mo u → Mo v → (cE u v = .lt ↔ f u < f v)) ∧ (∀ u v, Mo u → Mo v → (cE u v = .eq ↔ f u = f v)) ∧
    ∀ a, a < FiniteArityVeblen.V (fun x : K => ω ^ x) [1, 1, 1] 0 ↔ ∃ u, Mo u ∧ f u = a :=
  ⟨r, fun _ _ h k => by rw [cE_r h k]; exact cmp_eq_lt_iff _ _, fun _ _ h k => by rw [cE_r h k]; exact cmp_eq_eq_iff _ _, fun a => ⟨r_ex a, fun ⟨_, h, e⟩ => e ▸ r_lt h⟩⟩
/-- ≡ on M. -/
def eqM : Setoid {u : Q // Mo u} where
  r u v := cE u.1 v.1 = .eq
  iseqv := by
    have e (u v : {u : Q // Mo u}) : cE u.1 v.1 = .eq ↔ r u.1 = r v.1 := by rw [cE_r u.2 v.2]; exact cmp_eq_eq_iff _ _
    exact ⟨fun u => (e u u).mpr rfl, fun {u v} h => (e v u).mpr ((e u v).mp h).symm, fun {u v w} h k => (e u w).mpr (((e u v).mp h).trans ((e v w).mp k))⟩
/-- The value of a class. -/
noncomputable def rq : Quotient eqM → K := Quotient.lift (fun u => r u.1) fun u v h => (cmp_eq_eq_iff _ _).mp ((cE_r u.2 v.2).symm.trans h)
/-- The order of the classes: that of the expressions in them. -/
def ltM : Quotient eqM → Quotient eqM → Prop := Quotient.lift₂ (fun u v => cE u.1 v.1 = .lt) fun u v u' v' a b => propext (by
  have e {u v : {u : Q // Mo u}} (h : eqM.r u v) : r u.1 = r v.1 := (cmp_eq_eq_iff _ _).mp ((cE_r u.2 v.2).symm.trans h)
  rw [cE_r u.2 v.2, cE_r u'.2 v'.2, e a, e b])
theorem ltM_mk (u v : {u : Q // Mo u}) : ltM (Quotient.mk eqM u) (Quotient.mk eqM v) ↔ cE u.1 v.1 = .lt := Iff.rfl
theorem ltM_r (a b : Quotient eqM) : ltM a b ↔ rq a < rq b := by
  induction a using Quotient.inductionOn with | _ u => induction b using Quotient.inductionOn with | _ v => exact (by rw [cE_r u.2 v.2]; exact cmp_eq_lt_iff _ _ : cE u.1 v.1 = .lt ↔ r u.1 < r v.1)
theorem rq_inj : Function.Injective rq := fun a b => by
  induction a using Quotient.inductionOn with | _ u => induction b using Quotient.inductionOn with | _ v => exact fun h => Quotient.sound (s := eqM) ((cE_r u.2 v.2).trans ((cmp_eq_eq_iff _ _).mpr h))
instance wo_M : IsWellOrder (Quotient eqM) ltM := Lop.wo_of rq rq_inj ltM_r
/-- **The order type of M, with ≡ as equality, is φ(1,1,1,0).** -/
theorem mo_type : type ltM = FiniteArityVeblen.V (fun x : K => ω ^ x) [1, 1, 1] 0 :=
  Lop.type_of rq ltM_r (fun a => by induction a using Quotient.inductionOn with | _ u => exact r_lt u.2) fun z hz => by
    obtain ⟨u, h, e⟩ := r_ex z hz; exact ⟨Quotient.mk eqM ⟨u, h⟩, e⟩
end LogicUnity.CrossRepo.WeakBase.Std.Mt
