import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 1: expressions of stage 0

After `cover-order/PROOF.md`, section 3: the labels are ranked by expressions below ℓ, and these are built from the seed by F q s = ⟨0; 0, q; s⟩, with q one of the N_j. In every model of RCA₀, with the comparator `cE`:
* `F_cmp`: the comparison of F q s and F q′ s′; `F_same`, `F_less`: its two uses.
* `Kx x`, `Ks s`: x is built from the seed by F only (nothing is asked of q); s is a sum of such atoms with exponents 0; for the sum of an F q s it is also asked that it is not a single atom other than the seed (`Nq`), since F q [x] can be ≡ x.
* **`sub_lt`**: if x is such an expression and an atom of s is ≥ x, then x < F q s. `bd_self`: each atom of s is below F q s.
* `Nj j` = N_{j+1} = ⟨0; 0, 0; [0, …, 0]⟩ (j atoms); `nj_lt`: it grows with j; `nj_om`: it is below Ω.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c d q' s' : 𝔐.N}
open RCA0 Ktc Kcn Ksw Wob WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The expressions F q s -/

/-- F q s = ⟨0; 0, q; s⟩. -/
def F (q s : 𝔐.N) : 𝔐.N := mv 0 0 q s
theorem F_ne (q s : 𝔐.N) : F q s ≠ 0 := mv_ne _ _ _ _
theorem gE_F (s : 𝔐.N) : gE s = F 0 s := rfl
theorem fn_F : Fn fun v : Fin 2 → 𝔐.N => F (v 0) (v 1) := by unfold F; rdd [Fn.mv]
theorem F_cmp (q s q' s' : 𝔐.N) : cE (F q s) (F q' s') = sel (cE q q') (cC s (cons (at' (F q' s')) 0)) (cC s s') (cC s' (cons (at' (F q s)) 0)).swap := by
  have e (v u : 𝔐.N) : S3 cE v u = cC (t3 v) (cons (at' u) 0) := s3_bd v u
  rw [cE_ne (F_ne _ _) (F_ne _ _)]
  simp only [s3, e]
  simp only [F, hd_mv, t1_mv, t2_mv, t3_mv, lt_irrefl, if_false, cE_refl, sel_eq]
theorem F_same (q s s' : 𝔐.N) : cE (F q s) (F q s') = cC s s' := by rw [F_cmp, cE_refl, sel_eq]
theorem F_less (h : cE q q' = .lt) (k : Bd s (F q' s')) : cE (F q s) (F q' s') = .lt := by rw [F_cmp, h, sel_lt]; exact k
theorem F_pos (q s : 𝔐.N) : cE 0 (F q s) = .lt := cE_seed (F_ne _ _)
theorem bd_mono (h : Bd s u) (k : cE u v = .lt) : Bd s v := by
  unfold Bd at *
  exact (cC_T3 s (cons (at' u) 0) (cons (at' v) 0)).2.1 h (by rw [cC_cons, cT_at, k]; simp)

/-! ### Expressions of stage 0 -/

/-- s is not a single atom other than the seed. For such an atom x, F q s can be ≡ x: the order has fixed points. -/
def Nq (s : 𝔐.N) : Prop := tl s = 0 → s = 0 ∨ s = cons (at' 0) 0
theorem sig_nq : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nq (v 0) := by unfold Nq at'; tdd
@[simp] theorem nq_nil : Nq (0 : 𝔐.N) := fun _ => .inl rfl
theorem nq_ins (s : 𝔐.N) : Nq (Wob.ins (at' 0) s) := fun h => by
  by_cases s0 : s = 0
  · rw [s0, Wob.ins_nil]; exact .inr rfl
  · by_cases c : cT (at' 0) (hd s) = .gt
    · rw [Wob.ins_gt s0 c, tl_cons] at h; exact absurd h s0
    · rw [Wob.ins_le s0 c, tl_cons] at h; exact absurd h (Wob.ins_ne _ _)
theorem nq_ne (h : Nq s) (x0 : x ≠ 0) : cC s (cons (at' x) 0) ≠ .eq := by
  by_cases s0 : s = 0
  · rw [s0, cC_zero (cons_ne _ _)]; simp
  by_cases t0 : tl s = 0
  · rw [(h t0).resolve_left s0, cC_cons, cT_at, cE_seed x0]; simp [sel]
  · rw [cC_nn s0 (cons_ne _ _), tl_cons, cC_nil _ t0]
    cases cT (hd s) (hd (cons (at' x) 0)) <;> simp [sel]

open Classical in
theorem kx_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ u = mv 0 0 (t2 u) (t3 u) ∧ Nq (t3 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv 0 0 (t2 u) (t3 u) ∧ Nq (t3 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, q]; tdd [Fn.mv, sig_nq.ap1]
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q, tm]; odd [Fn.op, Fn.ato, Fn.xp]
  obtain ⟨G, hG, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (G u) = 1, fun u => snd (G u) = 1, by rdd [hG.app1], by rdd [hG.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [q, val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0), ne_eq]
/-- **x is built from the seed by F.** -/
def Kx (u : 𝔐.N) : Prop := kx_ex.choose u
/-- s is a sum of such atoms, with all exponents 0. -/
def Ks (s : 𝔐.N) : Prop := kx_ex.choose_spec.choose s
theorem sig_kx : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kx (v 0) := kx_ex.choose_spec.choose_spec.1
theorem sig_ks : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ks (v 0) := kx_ex.choose_spec.choose_spec.2.1
theorem kx_iff : Kx u ↔ u = 0 ∨ u = mv 0 0 (t2 u) (t3 u) ∧ Nq (t3 u) ∧ Ks (t3 u) := kx_ex.choose_spec.choose_spec.2.2.1 u
theorem ks_iff : Ks s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ Kx (ato s) ∧ Ks (tl s) := kx_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem kx_seed : Kx (0 : 𝔐.N) := kx_iff.mpr (.inl rfl)
@[simp] theorem ks_nil : Ks (0 : 𝔐.N) := ks_iff.mpr (.inl rfl)
theorem kx_F : Kx (F q s) ↔ Nq s ∧ Ks s := by rw [kx_iff, or_iff_right (F_ne _ _)]; simp [F, t2_mv, t3_mv]
theorem kx_cases (h : Kx x) : x = 0 ∨ ∃ q s, x = F q s ∧ Nq s ∧ Ks s := (kx_iff.mp h).imp id fun h => ⟨_, _, h.1, h.2⟩
theorem ks_cons : Ks (cons (at' d) s) ↔ Kx d ∧ Ks s := by
  have e : cons (at' d) s = tm (d + 1) 0 s := rfl
  rw [e, ks_iff, op_tm, ato_tm, tl_tm, pd_succ]
  exact ⟨fun h => (h.resolve_left (tm_ne _ _ _)).2.2, fun h => .inr ⟨succ_ne_zero _, rfl, h⟩⟩
theorem ks_cases (h : Ks s) : s = 0 ∨ ∃ d r, s = cons (at' d) r ∧ Kx d ∧ Ks r := by
  rcases ks_iff.mp h with h | ⟨a, b, c, e⟩
  · exact .inl h
  · refine .inr ⟨ato s, tl s, ?_, c, e⟩
    obtain ⟨m, hm⟩ := (zero_or_succ (op s)).resolve_left a
    have : ato s = m := by rw [ato, hm, pd_succ]
    rw [this]; rw [hm] at b; exact b
theorem ks_ins {d s : 𝔐.N} (h : Kx d) (k : Ks s) : Ks (Wob.ins (at' d) s) := by
  revert k
  refine strong1 (R := fun s => Ks s → Ks (Wob.ins (at' d) s)) (by rdd [sig_ks.ap1, Wob.fn_ins.app2]) (fun s ih k => ?_) s
  rcases ks_cases k with rfl | ⟨e, r, rfl, a, b⟩
  · rw [Wob.ins_nil]; exact ks_cons.mpr ⟨h, k⟩
  by_cases c : cT (at' d) (hd (cons (at' e) r)) = .gt
  · rw [Wob.ins_gt (cons_ne _ _) c]; exact ks_cons.mpr ⟨h, k⟩
  · rw [Wob.ins_le (cons_ne _ _) c, hd_cons, tl_cons]
    refine ks_cons.mpr ⟨a, ih _ ?_ b⟩
    have := tl_lt (cons_ne (at' e) r); rwa [tl_cons] at this

/-! ### An atom is below the whole -/

/-- The atoms of s are below u, if this holds for each expression of stage 0 that is at most one of them. -/
theorem bd_of (hs : Ks s) (h : ∀ y, y < s → Kx y → ¬ Bd s y → cE y u = .lt) : Bd s u := by
  rcases ks_cases hs with rfl | ⟨d, r, rfl, a, -⟩
  · exact bd_nil _
  · rw [bd_ne (cons_ne _ _), hd_cons, cT_at]
    refine h d ?_ a ?_
    · have h1 : d + 1 ≤ at' d := by have := hd_le (at' d); rwa [at', hd_cons] at this
      have h2 : at' d ≤ cons (at' d) r := by have := hd_le (cons (at' d) r); rwa [hd_cons] at this
      exact (lt_succ_self d).trans_le (h1.trans h2)
    · rw [bd_ne (cons_ne _ _), hd_cons, cT_at, cE_refl]; simp
/-- **x < F q s, if an atom of s is at least x.** -/
theorem sub_lt (hs : Nq s) (hx : Kx x) (h : ¬ Bd s x) : cE x (F q s) = .lt := by
  have key := strong2 (𝔐 := 𝔐) (R := fun x z => Nq (snd z) → Kx x → ¬ Bd (snd z) x → cE x (F (fst z) (snd z)) = .lt)
    ((sig_nq.ap1 (.snd (.var 1))).imp ((sig_kx.ap1 (.var 0)).imp ((sig_bd.ap2 (.snd (.var 1)) (.var 0)).not.imp ((ofn_cE.app2 (.var 0) (fn_F.app2 (.fst (.var 1)) (.snd (.var 1)))).sig .lt))))
    (fun x ih z hs hx h => ?_) x (pair q s) (by rwa [snd_pair]) hx (by rwa [snd_pair])
  · rwa [fst_pair, snd_pair] at key
  generalize fst z = q at *
  generalize snd z = s at *
  rcases kx_cases hx with rfl | ⟨q', s', rfl, nq, k⟩
  · exact F_pos _ _
  have lt3 : s' < F q' s' := by have := t3_lt (F_ne q' s'); rwa [F, t3_mv] at this
  have self : Bd s' (F q' s') := bd_of k fun y l hy n => by
    have := ih y (l.trans lt3) (pair q' s') (by rwa [snd_pair]) hy (by rwa [snd_pair]); rwa [fst_pair, snd_pair] at this
  rw [F_cmp]
  have T := cC_T3 s' (cons (at' (F q' s')) 0) s
  have h' : cC (cons (at' (F q' s')) 0) s ≠ .gt := fun e => h (by rw [Bd, cC_swap, e]; rfl)
  cases e : cE q' q
  · rw [sel_lt]
    refine bd_of k fun y l hy n => ?_
    have yl : cE y (F q' s') = .lt := by
      have := ih y (l.trans lt3) (pair q' s') (by rwa [snd_pair]) hy (by rwa [snd_pair]); rwa [fst_pair, snd_pair] at this
    have := ih y (l.trans lt3) (pair q s) (by rwa [snd_pair]) hy (by rw [snd_pair]; exact fun b => h (bd_mono b yl)); rwa [fst_pair, snd_pair] at this
  · rw [sel_eq]; exact T.2.1 self h'
  · have : cC s (cons (at' (F q' s')) 0) = .gt := by
      cases c : cC s (cons (at' (F q' s')) 0)
      · exact absurd c h
      · exact absurd c (nq_ne hs (F_ne _ _))
      · rfl
    rw [show sel Ordering.gt (cC s' (cons (at' (F q s)) 0)) (cC s' s) (cC s (cons (at' (F q' s')) 0)).swap = (cC s (cons (at' (F q' s')) 0)).swap from rfl, this]; rfl
theorem bd_self (k : Nq s) (h : Ks s) : Bd s (F q s) := bd_of h fun _ _ hy n => sub_lt k hy n

/-! ### Finitely many seeds, and the parts N_j -/

theorem rp_ex : ∃ R : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ R 0 = 0 ∧ ∀ n, R (n + 1) = cons (at' 0) (R n) := by
  classical
  obtain ⟨R, hR, e⟩ := rec_one (𝔐 := 𝔐) (H := fun n s => if n = 0 then 0 else cons (at' 0) (ent s (pd n))) (by unfold at'; tdd)
  refine ⟨R, hR, ?_, fun n => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, v⟩ := e (n + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, v _ (lt_succ_self n)]
/-- n seeds. -/
noncomputable def rs (n : 𝔐.N) : 𝔐.N := rp_ex.choose n
theorem fn_rs : Fn fun v : Fin 1 → 𝔐.N => rs (v 0) := rp_ex.choose_spec.1
@[simp] theorem rs_zero : rs (0 : 𝔐.N) = 0 := rp_ex.choose_spec.2.1
theorem rs_succ (n : 𝔐.N) : rs (n + 1) = cons (at' 0) (rs n) := rp_ex.choose_spec.2.2 n
theorem rs_lt (h : i < j) : cC (rs i) (rs j) = .lt := by
  refine strong2 (𝔐 := 𝔐) (R := fun i j => i < j → cC (rs i) (rs j) = .lt) (by odd [OFn.sig, ofn_cC.app2, fn_rs.app1]) (fun i ih j h => ?_) i j h
  obtain ⟨m, rfl⟩ := (zero_or_succ j).resolve_left (fun e => not_lt_zero _ (e ▸ h))
  rcases zero_or_succ i with rfl | ⟨l, rfl⟩
  · rw [rs_zero, rs_succ]; exact cC_zero (cons_ne _ _)
  · rw [rs_succ, rs_succ, cC_cons, cT_at, cE_refl, sel_eq]; exact ih l (lt_succ_self l) m (lt_of_add_lt_add_right h)
theorem ks_rs (n : 𝔐.N) : Ks (rs n) := by
  refine strong1 (R := fun n => Ks (rs n)) (sig_ks.ap1 (fn_rs.app1 (.var 0))) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [rs_zero]; exact ks_nil
  · rw [rs_succ]; exact ks_cons.mpr ⟨kx_seed, ih m (lt_succ_self m)⟩
theorem nq_rs (n : 𝔐.N) : Nq (rs n) := fun h => by
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · exact .inl rs_zero
  · rw [rs_succ, tl_cons] at h; rw [rs_succ, h]; exact .inr rfl
theorem bd_rs (hu : u ≠ 0) (n : 𝔐.N) : Bd (rs n) u := by
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [rs_zero]; exact bd_nil _
  · rw [rs_succ, bd_ne (cons_ne _ _), hd_cons, cT_at]; exact cE_seed hu
/-- N_{j+1} = ⟨0; 0, 0; [0, …, 0]⟩, with j seeds. -/
noncomputable def Nj (j : 𝔐.N) : 𝔐.N := F 0 (rs j)
theorem fn_Nj : Fn fun v : Fin 1 → 𝔐.N => Nj (v 0) := fn_F.app2 (.const _) fn_rs
theorem nj_lt (h : i < j) : cE (Nj i) (Nj j) = .lt := by rw [Nj, Nj, F_same]; exact rs_lt h
theorem kx_nj (j : 𝔐.N) : Kx (Nj j) := kx_F.mpr ⟨nq_rs j, ks_rs j⟩
theorem nj_ne (j : 𝔐.N) : Nj j ≠ 0 := F_ne _ _
/-- N_j < Ω. -/
theorem nj_om (j : 𝔐.N) : cE (Nj j) Cml.Om = .lt := by
  rw [show (Cml.Om : 𝔐.N) = F 0 (cons (at' (F 0 0)) 0) from rfl, Nj, F_same]; exact bd_rs (F_ne _ _) j
theorem ell_F : (Cml.ell : 𝔐.N) = F Cml.Om 0 := rfl
/-- ⟨0; 0, N_j; s⟩ < ℓ iff the atoms of s are below ℓ. -/
theorem F_ell (j s : 𝔐.N) (h : Bd s Cml.ell) : cE (F (Nj j) s) Cml.ell = .lt := F_less (nj_om j) h

end LogicUnity.CrossRepo.WeakBase.Cup
