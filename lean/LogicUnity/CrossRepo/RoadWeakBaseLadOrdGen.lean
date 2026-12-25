import LogicUnity.CrossRepo.RoadWeakBaseLadOrdOrd
import LogicUnity.CrossRepo.RoadWeakBaseMTypeRank

/-!
# WEAK BASE, the order types of the ladder, part 2: one theorem for all systems

* `Sys w`: a class P of expressions, closed under parts, with the sorted sums Qs of its members, given by a condition F on the root. For w = `false` (narrow) the first part is the seed at each stage above 0; for w = `true` (wide) all first parts are allowed.
* `r w u`, `sg w s`: the ordinals. The places of ⟨n;p,q;s⟩ are (n, r p) in the wide case, and (0, r p) for n = 0, (1, n−1) for n ≥ 1 in the narrow case (`pc`).
* **`cE_r`**: on such a class the comparator compares the ordinals.
* `Top S n m B X`: what is needed for the bound φ(n,m,B,X): each member has places below it, and each such tuple of places belongs to a member.
* **`Top.rank`**, **`Top.type_eq`**: then the order type, with ≡ as equality, is φ(n,m,B,X).
The model is ℕ with all sets. After `RoadWeakBaseMTypeRank`, which is the case of M.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0
open LogicUnity.CrossRepo.WeakBase.Std.Mt (K Q A A_eps A_pos ne0 cons_ge csw)
open scoped Ordinal

set_option autoImplicit false

/-- A class of expressions, given by a condition on the root. -/
structure Sys (w : Bool) where
  P : Q → Prop
  Qs : Q → Prop
  F : Q → Prop
  p_iff : ∀ u, P u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ F u ∧ P (t1 u) ∧ P (t2 u) ∧ Qs (t3 u)
  q_iff : ∀ s, Qs s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Qs (tl s)
  ok : ∀ u, F u → w = true ∨ hd u = 0 ∨ t1 u = 0

variable {u v s t x y : Q} (w : Bool)

/-! ### The values -/

/-- The first two places, from the stage n and the value p of the first part. -/
noncomputable def pc (n : ℕ) (p : K) : K × K := if w = true then ((n : K), p) else if n = 0 then (0, p) else (1, ((n - 1 : ℕ) : K))
/-- The value as an atom and as a sum. -/
noncomputable def rs (x : Q) : K × K := open Classical in if h : x = 0 then (0, 0) else
  have := t1_lt h; have := t2_lt h; have := t3_lt h; have := ato_lt h; have := tl_lt h
  (R (pc w (hd x) (rs (t1 x)).1).1 (pc w (hd x) (rs (t1 x)).1).2 (rs (t2 x)).1 (rs (t3 x)).2, ω ^ (rs (ato x)).1 + (rs (tl x)).2)
termination_by (show ℕ from x)
/-- **The ordinal of an expression**, and that of a sum. -/
noncomputable def r (x : Q) : K := (rs w x).1
noncomputable def sg (x : Q) : K := (rs w x).2
/-- The first two places of an expression. -/
noncomputable def pr (u : Q) : K × K := pc w (hd u) (r w (t1 u))
theorem r_zero : r w 0 = 0 := by rw [r, rs, dif_pos rfl]
theorem sg_zero : sg w 0 = 0 := by rw [sg, rs, dif_pos rfl]
theorem r_ne (h : u ≠ 0) : r w u = R (pr w u).1 (pr w u).2 (r w (t2 u)) (sg w (t3 u)) := by rw [r, rs, dif_neg h]; rfl
theorem sg_ne (h : s ≠ 0) : sg w s = ω ^ r w (ato s) + sg w (tl s) := by rw [sg, rs, dif_neg h]; rfl
theorem sg_eq0 : sg w s = 0 ↔ s = 0 := ⟨fun h => by
  by_contra k; rw [sg_ne w k] at h; exact absurd h ((opow_pos _ omega0_pos).trans_le le_self_add).ne', fun h => by rw [h, sg_zero]⟩
theorem r_pos (u0 : u ≠ 0) : 0 < r w u := by rw [r_ne w u0]; exact R_pos
theorem pc_f0 {n : ℕ} (p : K) (a : ¬ w = true) (b : n = 0) : pc w n p = (0, p) := by rw [pc, if_neg a, if_pos b]
theorem pc_f1 {n : ℕ} (p : K) (a : ¬ w = true) (b : n ≠ 0) : pc w n p = (1, ((n - 1 : ℕ) : K)) := by rw [pc, if_neg a, if_neg b]
/-- A smaller stage has smaller places. -/
theorem pc_lt {n n' : ℕ} (h : n < n') (p p' : K) : (pc w n p).1 < (pc w n' p').1 ∨ (pc w n p).1 = (pc w n' p').1 ∧ (pc w n p).2 < (pc w n' p').2 := by
  cases w
  · by_cases n0 : n = 0
    · left; simp [pc, n0, show n' ≠ 0 by omega]
    · right; simp only [pc, n0, show n' ≠ 0 by omega, Bool.false_eq_true, if_false, true_and]; exact_mod_cast (by omega : n - 1 < n' - 1)
  · left; simp only [pc, if_true]; exact_mod_cast h

variable {w} (S : Sys w)

theorem Sys.seed : S.P 0 := (S.p_iff 0).mpr (.inl rfl)
theorem Sys.nil : S.Qs 0 := (S.q_iff 0).mpr (.inl rfl)
theorem Sys.mk_mem {n p q : Q} (f : S.F (mv n p q s)) (hp : S.P p) (hq : S.P q) (hs : S.Qs s) : S.P (mv n p q s) :=
  (S.p_iff _).mpr (.inr (by rw [hd_mv, t1_mv, t2_mv, t3_mv]; exact ⟨rfl, f, hp, hq, hs⟩))
theorem Sys.root (h : S.P u) (u0 : u ≠ 0) : S.F u := (((S.p_iff _).mp h).resolve_left u0).2.1
/-- The second place is the value of the first part, or a number, and then the first part is the seed. -/
theorem Sys.fst (h : S.P u) (u0 : u ≠ 0) : (pr w u).2 = r w (t1 u) ∨ r w (t1 u) = 0 ∧ ∃ k : ℕ, (pr w u).2 = k := by
  rcases S.ok u (S.root h u0) with c | c | c
  · left; rw [pr, pc, if_pos c]
  · left; rw [pr, c]; cases w <;> rfl
  · by_cases a : w = true
    · left; rw [pr, pc, if_pos a]
    · by_cases b : hd u = 0
      · left; exact congrArg Prod.snd (pc_f0 w _ a b)
      · right; rw [c, r_zero]; exact ⟨rfl, _, congrArg Prod.snd (pc_f1 w _ a b)⟩
/-- At the same stage the second places are ordered as the first parts. -/
theorem Sys.same (hv : S.P v) (v0 : v ≠ 0) (e : hd u = hd v) (h : r w (t1 u) < r w (t1 v)) : (pr w u).1 = (pr w v).1 ∧ (pr w u).2 < (pr w v).2 := by
  have k : w = true ∨ hd v = 0 := by
    rcases S.ok v (S.root hv v0) with c | c | c
    · exact .inl c
    · exact .inr c
    · rw [c, r_zero] at h; exact absurd h (not_lt.mpr zero_le)
  rw [pr, pr, e]
  rcases k with k | k
  · simp only [pc, if_pos k]; exact ⟨trivial, h⟩
  · rw [k]; cases w <;> exact ⟨rfl, h⟩

/-! ### The comparison -/

include S in
/-- The atoms of a sum: the sizes. -/
theorem two_ato (h : S.Qs s) (s0 : s ≠ 0) : ato (tl s) + ato s ≤ s := by
  obtain ⟨-, e, -⟩ := ((S.q_iff _).mp h).resolve_left s0
  have a : ato s ≤ hd s := (pd_le _).trans (hd_le _)
  have b : ato (tl s) ≤ tl s := (pd_le _).trans ((hd_le _).trans (hd_le _))
  have c : hd s + tl s ≤ s := by conv_rhs => rw [e, tm]
                                 have := cons_ge (hd s) (tl s)
                                 have f : hd s = cons (op s) 0 := by conv_lhs => rw [e, tm, hd_cons]
                                 rw [← f]; exact this
  exact (add_le_add b a).trans ((add_comm _ _).trans_le c)
include S in
/-- A sum is below ω^e if its first atom is below e. -/
theorem lead {M : Q} (H : ∀ a b : Q, a + b < M → S.P a → S.P b → cE a b = cmp (r w a) (r w b)) (s : Q) : s < M → S.Qs s → s ≠ 0 → ∀ e, r w (ato s) < e → sg w s < ω ^ e := by
  refine Nat.strong_induction_on (p := fun s : ℕ => (show Q from s) < M → S.Qs (show Q from s) → (show Q from s) ≠ 0 → ∀ e, r w (ato (show Q from s)) < e → sg w (show Q from s) < ω ^ e) s fun s ih l h s0 e he => ?_
  have p := isPrincipal_add_omega0_opow e
  obtain ⟨o, -, srt, m, t⟩ := ((S.q_iff _).mp h).resolve_left s0
  rw [sg_ne w s0]
  refine p ((opow_lt_opow_iff_right one_lt_omega0).mpr he) ?_
  by_cases t0 : tl (show Q from s) = 0
  · rw [t0, sg_zero w]; exact opow_pos _ omega0_pos
  obtain ⟨o', -, -, m', -⟩ := ((S.q_iff _).mp t).resolve_left t0
  refine ih _ (tl_lt s0) ((tl_lt s0).trans l) t t0 e ((not_lt.mp fun g => srt.resolve_left t0 ?_).trans_lt he)
  rw [ST, if_neg o', if_neg o, H _ _ ((two_ato S h s0).trans_lt l) m' m, (cmp_eq_gt_iff _ _).mpr g]; rfl
open Classical in
include S in
/-- **The scan of the sum**: it compares the sum with the value of x. -/
theorem s3_val (h : S.Qs s) {z : K} (e : ω ^ z = z) (L : s ≠ 0 → ∀ e, r w (ato s) < e → sg w s < ω ^ e) {c : Ordering} (hc : s ≠ 0 → c = cmp (r w (ato s)) z) :
    (if s = 0 ∨ op s = 0 then .lt else sel c .lt (if xp s = 0 ∧ tl s = 0 then .eq else .gt) .gt) = cmp (sg w s) z := by
  have z0 : 0 < z := by rw [← e]; exact opow_pos _ omega0_pos
  by_cases s0 : s = 0
  · rw [if_pos (.inl s0), s0, sg_zero w]; exact ((cmp_eq_lt_iff _ _).mpr z0).symm
  obtain ⟨o, f, -, -, -⟩ := ((S.q_iff _).mp h).resolve_left s0
  have xz : xp s = 0 := by rw [f, xp_tm]
  rw [if_neg (by rintro (h | h); exacts [s0 h, o h]), hc s0]
  rcases lt_trichotomy (r w (ato s)) z with l | l | l
  · rw [(cmp_eq_lt_iff _ _).mpr l, sel_lt]; exact ((cmp_eq_lt_iff _ _).mpr ((L s0 z l).trans_eq e)).symm
  · rw [(cmp_eq_eq_iff _ _).mpr l, sel_eq, sg_ne w s0, l, e]
    by_cases t0 : tl s = 0
    · rw [if_pos ⟨xz, t0⟩, t0, sg_zero w, _root_.add_zero]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
    · rw [if_neg fun h => t0 h.2]
      refine ((cmp_eq_gt_iff _ _).mpr ?_).symm
      exact lt_add_of_pos_right z (pos_iff_ne_zero.mpr ((sg_eq0 w).not.mpr t0))
  · rw [(cmp_eq_gt_iff _ _).mpr l, sel_gt]
    refine ((cmp_eq_gt_iff _ _).mpr ?_).symm
    rw [sg_ne w s0]; conv_lhs => rw [← e]
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_le le_self_add
open Classical in
include S in
theorem cE_N : ∀ N : ℕ, (∀ a b : Q, (show ℕ from a + b) < N → S.P a → S.P b → cE a b = cmp (r w a) (r w b)) ∧ ∀ a b : Q, (show ℕ from a + b) < N → S.Qs a → S.Qs b → cC a b = cmp (sg w a) (sg w b)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨IE, IC⟩ := cE_N N
    constructor
    · intro u v l hu hv
      have H (a b : Q) (k : a + b < u + v) : S.P a → S.P b → cE a b = cmp (r w a) (r w b) := IE a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from u + v) from k) (Nat.le_of_lt_succ l))
      have HC (a b : Q) (k : a + b < u + v) : S.Qs a → S.Qs b → cC a b = cmp (sg w a) (sg w b) := IC a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from u + v) from k) (Nat.le_of_lt_succ l))
      rw [cE_def, SE]
      by_cases u0 : u = 0
      · rw [if_pos u0, u0, r_zero]
        by_cases v0 : v = 0
        · rw [if_pos v0, v0, r_zero]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
        · rw [if_neg v0]; exact ((cmp_eq_lt_iff _ _).mpr (r_pos w v0)).symm
      by_cases v0 : v = 0
      · rw [if_neg u0, if_pos v0, v0, r_zero]; exact ((cmp_eq_gt_iff _ _).mpr (r_pos w u0)).symm
      rw [if_neg u0, if_neg v0]
      obtain ⟨-, -, u1, u2, u3⟩ := ((S.p_iff _).mp hu).resolve_left u0
      obtain ⟨-, -, v1, v2, v3⟩ := ((S.p_iff _).mp hv).resolve_left v0
      have A3 (e : ω ^ r w v = r w v) : S3 cE u v = cmp (sg w (t3 u)) (r w v) := s3_val S u3 e (lead S H _ ((t3_lt u0).trans_le le_self_add) u3) fun s0 =>
        H _ _ (add_lt_add_left (ato3_lt u0) v) (((S.q_iff _).mp u3).resolve_left s0).2.2.2.1 hv
      have B3 (e : ω ^ r w u = r w u) : S3 cE v u = cmp (sg w (t3 v)) (r w u) := s3_val S v3 e (lead S H _ ((t3_lt v0).trans_le le_add_self) v3) fun s0 =>
        H _ _ (by rw [add_comm u v]; exact add_lt_add_left (ato3_lt v0) u) (((S.q_iff _).mp v3).resolve_left s0).2.2.2.1 hu
      have A2 (e : ω ^ r w v = r w v) : S2 cE u v = sel (cmp (r w (t2 u)) (r w v)) (cmp (sg w (t3 u)) (r w v)) (if sg w (t3 u) = 0 then .eq else .gt) .gt := by
        rw [S2, A3 e, H _ _ (add_lt_add_left (t2_lt u0) v) u2 hv]; simp only [sg_eq0]
      have B2 (e : ω ^ r w u = r w u) : S2 cE v u = sel (cmp (r w (t2 v)) (r w u)) (cmp (sg w (t3 v)) (r w u)) (if sg w (t3 v) = 0 then .eq else .gt) .gt := by
        rw [S2, B3 e, H _ _ (by rw [add_comm u v]; exact add_lt_add_left (t2_lt v0) u) v2 hu]; simp only [sg_eq0]
      have A1 : S1 cE u v = sel (cmp (r w (t1 u)) (r w v)) (S2 cE u v) .gt .gt := by rw [S1, H _ _ (add_lt_add_left (t1_lt u0) v) u1 hv]
      have B1 : S1 cE v u = sel (cmp (r w (t1 v)) (r w u)) (S2 cE v u) .gt .gt := by rw [S1, H _ _ (by rw [add_comm u v]; exact add_lt_add_left (t1_lt v0) u) v1 hu]
      have E1 := H _ _ (add_lt_add (t1_lt u0) (t1_lt v0)) u1 v1
      have E2 := H _ _ (add_lt_add (t2_lt u0) (t2_lt v0)) u2 v2
      have E3 := HC _ _ (add_lt_add (t3_lt u0) (t3_lt v0)) u3 v3
      have p := r_ne w u0
      have q := r_ne w v0
      rcases lt_trichotomy (hd u) (hd v) with h | h | h
      · rw [if_pos h, A1, p, q]; exact low (pc_lt w h _ _) (S.fst hu u0) fun e => by rw [A2 (by rw [q]; exact e), q]
      · rw [if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _), E1, E2, E3]
        rcases lt_trichotomy (r w (t1 u)) (r w (t1 v)) with k | k | k
        · have g := S.same hv v0 h k
          have e : ω ^ r w v = r w v := by rw [q]; exact R_eps (ne0 (b := 0) (.inr ⟨g.1, .inl g.2⟩))
          have := low (b := r w (t2 u)) (x := sg w (t3 u)) (b' := r w (t2 v)) (x' := sg w (t3 v)) (.inr g) (S.fst hu u0) (fun _ => rfl)
          rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt, A2 e, p, q, ← this]
          rw [(cmp_eq_lt_iff _ _).mpr (?_ : r w (t1 u) < _), sel_lt]
          rcases S.fst hv v0 with f | ⟨f, -⟩
          · exact k.trans (by rw [← f]; exact R_gt_a)
          · rw [f] at k; exact absurd k (not_lt.mpr zero_le)
        · rw [(cmp_eq_eq_iff _ _).mpr k, sel_eq]
          have g : pr w u = pr w v := by rw [pr, pr, h, k]
          rw [g] at p
          rcases lt_trichotomy (r w (t2 u)) (r w (t2 v)) with m | m | m
          · have e : ω ^ r w v = r w v := by rw [q]; exact R_eps (ne0 (a := (pr w v).2) (.inr ⟨rfl, .inr ⟨rfl, m⟩⟩))
            rw [(cmp_eq_lt_iff _ _).mpr m, sel_lt, A3 e, p, q]; exact (cmp_mid m).symm
          · rw [(cmp_eq_eq_iff _ _).mpr m, sel_eq, p, q, m]; exact cmp_same.symm
          · have e : ω ^ r w u = r w u := by rw [p]; exact R_eps (ne0 (a := (pr w v).2) (.inr ⟨rfl, .inr ⟨rfl, m⟩⟩))
            rw [(cmp_eq_gt_iff _ _).mpr m, sel_gt, B3 e, p, q, ← cmp_mid m, csw]
        · have g := S.same hu u0 h.symm k
          have e : ω ^ r w u = r w u := by rw [p]; exact R_eps (ne0 (b := 0) (.inr ⟨g.1, .inl g.2⟩))
          have := low (b := r w (t2 v)) (x := sg w (t3 v)) (b' := r w (t2 u)) (x' := sg w (t3 u)) (.inr g) (S.fst hv v0) (fun _ => rfl)
          rw [(cmp_eq_gt_iff _ _).mpr k, sel_gt, B2 e, p, q, ← csw (R (pr w v).1 _ _ _), ← this]
          rw [(cmp_eq_lt_iff _ _).mpr (?_ : r w (t1 v) < _), sel_lt]
          rcases S.fst hu u0 with f | ⟨f, -⟩
          · exact k.trans (by rw [← f]; exact R_gt_a)
          · rw [f] at k; exact absurd k (not_lt.mpr zero_le)
      · have g : (pr w v).1 < (pr w u).1 ∨ (pr w v).1 = (pr w u).1 ∧ (pr w v).2 < (pr w u).2 := pc_lt w h _ _
        rw [if_neg (not_lt.mpr h.le), if_pos h, B1, p, q, low g (S.fst hv v0) (fun e => by rw [B2 (by rw [p]; exact e), p]), csw]
    · intro s t l hs ht
      have H (a b : Q) (k : a + b < s + t) : S.P a → S.P b → cE a b = cmp (r w a) (r w b) := IE a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from s + t) from k) (Nat.le_of_lt_succ l))
      have HC (a b : Q) (k : a + b < s + t) : S.Qs a → S.Qs b → cC a b = cmp (sg w a) (sg w b) := IC a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from s + t) from k) (Nat.le_of_lt_succ l))
      rw [cC_def, SC]
      by_cases s0 : s = 0
      · rw [if_pos s0, s0, sg_zero w]
        by_cases t0 : t = 0
        · rw [if_pos t0, t0, sg_zero w]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
        · rw [if_neg t0]; exact ((cmp_eq_lt_iff _ _).mpr (pos_iff_ne_zero.mpr ((sg_eq0 w).not.mpr t0))).symm
      by_cases t0 : t = 0
      · rw [if_neg s0, if_pos t0, t0, sg_zero w]; exact ((cmp_eq_gt_iff _ _).mpr (pos_iff_ne_zero.mpr ((sg_eq0 w).not.mpr s0))).symm
      obtain ⟨o, e, -, m, k⟩ := ((S.q_iff _).mp hs).resolve_left s0
      obtain ⟨o', e', -, m', k'⟩ := ((S.q_iff _).mp ht).resolve_left t0
      have xz : xp s = 0 := by rw [e, xp_tm]
      have xz' : xp t = 0 := by rw [e', xp_tm]
      have ps : 0 < s := pos_iff_ne_zero.mpr s0
      have pt : 0 < t := pos_iff_ne_zero.mpr t0
      rw [if_neg s0, if_neg t0, ST, if_neg o, if_neg o', H _ _ (add_lt_add (ato_lt s0) (ato_lt t0)) m m', xz, xz', cN_refl, HC _ _ (add_lt_add (tl_lt s0) (tl_lt t0)) k k']
      rcases lt_trichotomy (r w (ato s)) (r w (ato t)) with g | g | g
      · rw [(cmp_eq_lt_iff _ _).mpr g]
        exact ((cmp_eq_lt_iff _ _).mpr ((lead S H s (lt_add_of_pos_right s pt) hs s0 _ g).trans_le (by rw [sg_ne w t0]; exact le_self_add))).symm
      · rw [(cmp_eq_eq_iff _ _).mpr g, sel_eq, sel_eq, sg_ne w s0, sg_ne w t0, g]
        exact (StrictMono.cmp_map_eq (f := fun x : K => ω ^ r w (ato t) + x) (fun x y l => (add_lt_add_iff_left _).mpr l) _ _).symm
      · rw [(cmp_eq_gt_iff _ _).mpr g]
        exact ((cmp_eq_gt_iff _ _).mpr ((lead S H t (lt_add_of_pos_left t ps) ht t0 _ g).trans_le (by rw [sg_ne w s0]; exact le_self_add))).symm
include S in
/-- **On the class the comparator compares the ordinals.** -/
theorem cE_r (h : S.P u) (k : S.P v) : cE u v = cmp (r w u) (r w v) := (cE_N S _).1 u v (Nat.lt_succ_self _) h k

/-! ### The bound -/

include S in
/-- If each ordinal below γ is the value of an atom, each below ω^γ is that of a sum. -/
theorem sum_ex {γ : K} (H : ∀ e < γ, ∃ u : Q, S.P u ∧ r w u = e) (o : K) : o < ω ^ γ → ∃ s : Q, S.Qs s ∧ sg w s = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    by_cases o0 : o = 0
    · exact ⟨0, S.nil, by rw [o0, sg_zero w]⟩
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
    obtain ⟨c, hS, eS⟩ := ih _ lr (lr.trans h)
    have n0 : tm (u + 1) 0 c ≠ 0 := tm_ne _ _ _
    refine ⟨tm (u + 1) 0 c, (S.q_iff _).mpr (.inr ⟨by rw [op_tm]; exact RCA0.succ_ne_zero u, by rw [op_tm, tl_tm], ?_, by rw [ato_tm, pd_succ]; exact hu, by rw [tl_tm]; exact hS⟩), ?_⟩
    · rw [tl_tm]
      by_cases S0 : c = 0
      · exact .inl S0
      obtain ⟨o', e', -, m', -⟩ := ((S.q_iff _).mp hS).resolve_left S0
      have xz : xp c = 0 := by rw [e', xp_tm]
      have le : r w (ato c) ≤ r w u := by
        rw [eu]
        refine le_log_of_opow_le one_lt_omega0 (le_trans ?_ lr.le)
        rw [← eS, sg_ne w S0]; exact le_self_add
      refine .inr ?_
      rw [ST, if_neg o', op_tm, if_neg (RCA0.succ_ne_zero u), ato_tm, pd_succ, xp_tm, xz, cN_refl, cE_r S m' hu]
      rcases le.lt_or_eq with l | l
      · rw [(cmp_eq_lt_iff _ _).mpr l]; simp
      · rw [(cmp_eq_eq_iff _ _).mpr l]; simp
    · rw [sg_ne w n0, ato_tm, pd_succ, tl_tm, eu, eS]; exact eo.symm

/-- **What makes φ(n,m,B,X) the order type of S.** -/
structure Top (n m : ℕ) (B X : K) : Prop where
  ne : ¬ ((n : K) = 0 ∧ (m : K) = 0 ∧ B = 0)
  hB : B < A n m 0 0
  hX : X < A n m 0 0
  /-- The first place is a number, and the places are below the bound. -/
  below : ∀ u, S.P u → u ≠ 0 → (∃ k : ℕ, (pr w u).1 = k) ∧ (Lx (pr w u).1 (pr w u).2 (r w (t2 u)) n m B ∨ (pr w u).1 = n ∧ (pr w u).2 = m ∧ r w (t2 u) = B ∧ jj (pr w u).1 (pr w u).2 (r w (t2 u)) + sg w (t3 u) < X)
  /-- Each such tuple of places belongs to a member. -/
  form : ∀ d a b x, (Lx d a b n m B ∨ d = n ∧ a = m ∧ b = B ∧ x < X) → ∀ p q s : Q, S.P p → r w p = a → S.P q → r w q = b → S.Qs s → sg w s = x → ∃ u, S.P u ∧ r w u = R d a b x
  /-- The sums at stage 0. -/
  zero : ∀ s, S.Qs s → S.F (mv 0 0 0 s)

variable {S} {n m : ℕ} {B X : K} (T : Top S n m B X)
include T
theorem Top.eps : ω ^ A n m B X = A n m B X := A_eps T.ne X
theorem Top.r_lt_both (x : Q) : (S.P x → r w x < A n m B X) ∧ (S.Qs x → sg w x < A n m B X) := by
  refine Nat.strong_induction_on (p := fun x : ℕ => (S.P (show Q from x) → r w (show Q from x) < A n m B X) ∧ (S.Qs (show Q from x) → sg w (show Q from x) < A n m B X)) x fun x ih => ?_
  have m0 : (0 : K) < A n m B X := A_pos _ _ _ _
  by_cases x0 : (show Q from x) = 0
  · rw [x0, r_zero, sg_zero]; exact ⟨fun _ => m0, fun _ => m0⟩
  constructor
  · intro h
    obtain ⟨-, -, h1, h2, h3⟩ := ((S.p_iff _).mp h).resolve_left x0
    have i1 := (ih _ (t1_lt x0)).1 h1
    obtain ⟨⟨k, hk⟩, b⟩ := T.below _ h x0
    rw [r_ne w x0]
    refine R_lt T.eps b (by rw [hk]; exact nat_lt T.eps k) ?_ ((ih _ (t2_lt x0)).1 h2) ((ih _ (t3_lt x0)).2 h3)
    rcases S.fst h x0 with f | ⟨-, j, f⟩ <;> rw [f]
    · exact i1
    · exact nat_lt T.eps j
  · intro h
    obtain ⟨-, -, -, m, t⟩ := ((S.q_iff _).mp h).resolve_left x0
    rw [sg_ne w x0]
    exact eps_add T.eps (((opow_lt_opow_iff_right one_lt_omega0).mpr ((ih _ (ato_lt x0)).1 m)).trans_eq T.eps) ((ih _ (tl_lt x0)).2 t)
theorem Top.r_lt (h : S.P u) : r w u < A n m B X := (T.r_lt_both u).1 h
/-- **Each ordinal below the bound is the value of a member.** -/
theorem Top.r_ex (o : K) : o < A n m B X → ∃ u : Q, S.P u ∧ r w u = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    have H : ∀ e < o, ∃ u : Q, S.P u ∧ r w u = e := fun e l => ih e l (l.trans h)
    by_cases o0 : o = 0
    · exact ⟨0, S.seed, by rw [o0, r_zero]⟩
    by_cases e : ω ^ o = o
    · obtain ⟨d, a, b, x, f, la, lb, lx, v⟩ := R_ex T.hB T.hX h e
      obtain ⟨P, hP, eP⟩ := H a la
      obtain ⟨B, hB, eB⟩ := H b lb
      obtain ⟨s, hS, eS⟩ := sum_ex S H x (lx.trans_eq e.symm)
      rw [← v]; exact T.form d a b x f P B s hP eP hB eB hS eS
    · have le : o ≤ ω ^ o := (isNormal_opow one_lt_omega0).strictMono.le_apply
      obtain ⟨s, hS, eS⟩ := sum_ex S H (o - 1) ((Ordinal.sub_le_self _ _).trans_lt (le.lt_of_ne (Ne.symm e)))
      refine ⟨mv 0 0 0 s, S.mk_mem (T.zero s hS) S.seed S.seed hS, ?_⟩
      have z : pc w 0 0 = (0, 0) := by cases w <;> simp [pc]
      have c : pr w (mv 0 0 0 s) = (0, 0) := by rw [pr, hd_mv, t1_mv, r_zero]; exact z
      rw [r_ne w (mv_ne _ _ _ _), c, t2_mv, t3_mv, r_zero, eS, R_zero, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr o0)]
/-- **The members are the ordinals below φ(n,m,B,X)**: a map onto them that keeps and reflects the order, and with it ≡. -/
theorem Top.rank : ∃ f : Q → K, (∀ u v, S.P u → S.P v → (cE u v = .lt ↔ f u < f v)) ∧ (∀ u v, S.P u → S.P v → (cE u v = .eq ↔ f u = f v)) ∧
    ∀ a, a < FiniteArityVeblen.V (fun x : K => ω ^ x) [n, m, B] X ↔ ∃ u, S.P u ∧ f u = a :=
  ⟨r w, fun _ _ h k => by rw [cE_r S h k]; exact cmp_eq_lt_iff _ _, fun _ _ h k => by rw [cE_r S h k]; exact cmp_eq_eq_iff _ _, fun a => ⟨T.r_ex a, fun ⟨_, h, e⟩ => e ▸ T.r_lt h⟩⟩
omit T

/-! ### The order type -/

variable (S)
/-- ≡ on the class. -/
def eqv : Setoid {u : Q // S.P u} where
  r u v := cE u.1 v.1 = .eq
  iseqv := by
    have e (u v : {u : Q // S.P u}) : cE u.1 v.1 = .eq ↔ r w u.1 = r w v.1 := by rw [cE_r S u.2 v.2]; exact cmp_eq_eq_iff _ _
    exact ⟨fun u => (e u u).mpr rfl, fun {u v} h => (e v u).mpr ((e u v).mp h).symm, fun {u v w} h k => (e u w).mpr (((e u v).mp h).trans ((e v w).mp k))⟩
/-- The value of a class. -/
noncomputable def rq : Quotient (eqv S) → K := Quotient.lift (fun u => r w u.1) fun u v h => (cmp_eq_eq_iff _ _).mp ((cE_r S u.2 v.2).symm.trans h)
/-- The order of the classes: that of the expressions in them. -/
def lt : Quotient (eqv S) → Quotient (eqv S) → Prop := Quotient.lift₂ (fun u v => cE u.1 v.1 = .lt) fun u v u' v' a b => propext (by
  have e {u v : {u : Q // S.P u}} (h : (eqv S).r u v) : r w u.1 = r w v.1 := (cmp_eq_eq_iff _ _).mp ((cE_r S u.2 v.2).symm.trans h)
  rw [cE_r S u.2 v.2, cE_r S u'.2 v'.2, e a, e b])
theorem lt_mk (u v : {u : Q // S.P u}) : lt S (Quotient.mk (eqv S) u) (Quotient.mk (eqv S) v) ↔ cE u.1 v.1 = .lt := Iff.rfl
theorem lt_r (a b : Quotient (eqv S)) : lt S a b ↔ rq S a < rq S b := by
  induction a using Quotient.inductionOn with | _ u => induction b using Quotient.inductionOn with | _ v => exact (by rw [cE_r S u.2 v.2]; exact cmp_eq_lt_iff _ _ : cE u.1 v.1 = .lt ↔ r w u.1 < r w v.1)
theorem rq_inj : Function.Injective (rq S) := fun a b => by
  induction a using Quotient.inductionOn with | _ u => induction b using Quotient.inductionOn with | _ v => exact fun h => Quotient.sound (s := eqv S) ((cE_r S u.2 v.2).trans ((cmp_eq_eq_iff _ _).mpr h))
instance wo : IsWellOrder (Quotient (eqv S)) (lt S) := Lop.wo_of (rq S) (rq_inj S) (lt_r S)
variable {S}
include T
/-- **The order type of the class, with ≡ as equality, is φ(n,m,B,X).** -/
theorem Top.type_eq : type (lt S) = FiniteArityVeblen.V (fun x : K => ω ^ x) [n, m, B] X :=
  Lop.type_of (rq S) (lt_r S) (fun a => by induction a using Quotient.inductionOn with | _ u => exact T.r_lt u.2) fun z hz => by
    obtain ⟨u, h, e⟩ := T.r_ex z hz; exact ⟨Quotient.mk (eqv S) ⟨u, h⟩, e⟩
end LogicUnity.CrossRepo.WeakBase.Std.Lad
