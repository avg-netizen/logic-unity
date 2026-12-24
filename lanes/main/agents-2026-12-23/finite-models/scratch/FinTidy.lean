import LogicUnity.CrossRepo.RoadWeakBaseFinCover
import LogicUnity.CrossRepo.RoadWeakBaseFinCanon

/-!
# WEAK BASE, finite objects: tidy keeps the value, and equivalent tidy expressions are equal, in every model of RCA₀ (sections 8a and 9 of the paper proof)

* **(8a)** `tid_eq`, `tidl_eq`: tidy(u) ≡ u for expressions and for sums, for all numbers.
* `HP i u`: u is printable at i and hereditarily sorted: seed, or a move ⟨j;a,b;s⟩ with i ≤ j, a, b and all atoms of s of this kind at j, no term of s without an atom, and s sorted. `hp_mono`, **`hp_tid`**: tidy keeps this.
* `Rd u`: u is reduced; **`rd_tidy`**: tidy(u) is reduced. **(U)** `rd_unique`: reduced expressions that are ≡ are equal. **`tid_unique`**: u ≡ v ⇒ tidy(u) = tidy(v), for u and v with `HP`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### ≡ -/

theorem eq_of_le {u v : 𝔐.N} (h : cE u v ≠ .gt) (k : cE v u ≠ .gt) : cE u v = .eq := by rw [cE_swap] at k; revert h k; cases cE u v <;> simp
theorem cC_eq_of_le {u v : 𝔐.N} (h : cC u v ≠ .gt) (k : cC v u ≠ .gt) : cC u v = .eq := by rw [cC_swap] at k; revert h k; cases cC u v <;> simp
theorem eq_symm' {u v : 𝔐.N} (h : cE u v = .eq) : cE v u = .eq := by rw [cE_swap, h]; rfl
theorem cC_eq_symm {u v : 𝔐.N} (h : cC u v = .eq) : cC v u = .eq := by rw [cC_swap, h]; rfl
theorem eq_trans' {u v w : 𝔐.N} (h : cE u v = .eq) (k : cE v w = .eq) : cE u w = .eq := (cE_T3 u v w).2.2.2 h k
theorem le_of_eq' {u v : 𝔐.N} (h : cE u v = .eq) : cE u v ≠ .gt ∧ cE v u ≠ .gt := ⟨by rw [h]; simp, by rw [eq_symm' h]; simp⟩
theorem cC_le_of_eq {u v : 𝔐.N} (h : cC u v = .eq) : cC u v ≠ .gt ∧ cC v u ≠ .gt := ⟨by rw [h]; simp, by rw [cC_eq_symm h]; simp⟩
/-- Moves with ≡ parts are ≡. -/
theorem mv_congr {u v : 𝔐.N} (u0 : u ≠ 0) (v0 : v ≠ 0) (n : hd u = hd v) (p : cE (t1 u) (t1 v) = .eq) (q : cE (t2 u) (t2 v) = .eq) (c : cC (t3 u) (t3 v) = .eq) : cE u v = .eq :=
  eq_of_le (mv_mono u0 v0 n.le (le_of_eq' p).1 (le_of_eq' q).1 (cC_le_of_eq c).1) (mv_mono v0 u0 n.ge (le_of_eq' p).2 (le_of_eq' q).2 (cC_le_of_eq c).2)

/-- The three cases of the last step of tidy. -/
theorem clp_cases (n p q c : 𝔐.N) : cE (mv n p q c) q = .eq ∧ clp n p q c = q ∨ cE (mv n p q c) q ≠ .eq ∧ (cE (mv n p q c) (ldg c) = .eq ∧ clp n p q c = ldg c ∨ cE (mv n p q c) (ldg c) ≠ .eq ∧ clp n p q c = mv n p q c) := by
  unfold clp; cases cE (mv n p q c) q <;> cases cE (mv n p q c) (ldg c) <;> simp
theorem clp_eq (n p q c : 𝔐.N) : cE (clp n p q c) (mv n p q c) = .eq := by
  rcases clp_cases n p q c with ⟨a, e⟩ | ⟨-, ⟨a, e⟩ | ⟨-, e⟩⟩ <;> rw [e]
  · exact eq_symm' a
  · exact eq_symm' a
  · exact cE_refl _

theorem tid_ne {u : 𝔐.N} (h : u ≠ 0) : tid u = clp (hd u) (tid (t1 u)) (tid (t2 u)) (tidl (t3 u)) := (tid_ex.choose_spec.choose_spec.2.2.1 u).trans (if_neg h)
open Classical in
theorem tidl_ne {s : 𝔐.N} (h : s ≠ 0) : tidl s = tm (if op s = 0 then 0 else tid (ato s) + 1) (xp s) (tidl (tl s)) := (tid_ex.choose_spec.choose_spec.2.2.2 s).trans (if_neg h)

/-- The first term of tidy s, compared with that of s. -/
theorem tidl_head {s : 𝔐.N} (h : s ≠ 0) (k : op s ≠ 0 → cE (tid (ato s)) (ato s) = .eq) : ST cE (tidl s) s = .eq := by
  rw [tidl_ne h, ST_eq, xp_tm, cN_refl, cA, op_tm]
  by_cases o : op s = 0
  · simp [o]
  · rw [if_neg o, if_neg (succ_ne_zero _), if_neg o, ato_tm, pd_succ, k o]; rfl
theorem tidl_eq_nil {s : 𝔐.N} : tidl s = 0 ↔ s = 0 := by
  by_cases h : s = 0
  · simp [h]
  · rw [tidl_ne h]; simp [h]

/-- **(8a)** -/
theorem tidy_eq (u : 𝔐.N) : cE (tid u) u = .eq ∧ cC (tidl u) u = .eq := by
  refine strong1 (R := fun u => cE (tid u) u = .eq ∧ cC (tidl u) u = .eq) (by odd [ofn_cE.app2, ofn_cC.app2, fn_tid.app1, fn_tidl.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · subst u0; rw [tid_seed, tidl_nil, cE_refl, cC_refl]; exact ⟨rfl, rfl⟩
  constructor
  · rw [tid_ne u0]
    refine eq_trans' (clp_eq _ _ _ _) (mv_congr (mv_ne _ _ _ _) u0 (hd_mv _ _ _ _) ?_ ?_ ?_)
    · rw [t1_mv]; exact (ih _ (t1_lt u0)).1
    · rw [t2_mv]; exact (ih _ (t2_lt u0)).1
    · rw [t3_mv]; exact (ih _ (t3_lt u0)).2
  · rw [cC_ne (fun h => u0 (tidl_eq_nil.mp h)) u0, tidl_head u0 fun _ => (ih _ (ato_lt u0)).1, sel_eq, tidl_ne u0, tl_tm]
    exact (ih _ (tl_lt u0)).2
theorem tid_eq (u : 𝔐.N) : cE (tid u) u = .eq := (tidy_eq u).1
theorem tidl_eq (s : 𝔐.N) : cC (tidl s) s = .eq := (tidy_eq s).2

/-! ### Printable and hereditarily sorted -/

theorem or_congr_ne {u : 𝔐.N} {A B : Prop} (h : u ≠ 0 → (A ↔ B)) : (u = 0 ∨ A) ↔ (u = 0 ∨ B) := by
  by_cases k : u = 0
  · simp [k]
  · simp [k, h k]

open Classical in
theorem hp_ex : ∃ P Q : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) ∧ Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧
    (∀ i u, P i u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ i ≤ hd u ∧ P (hd u) (t1 u) ∧ P (hd u) (t2 u) ∧ Q (hd u) (t3 u) ∧ Go (t3 u)) ∧
    ∀ j s, Q j s ↔ s = 0 ∨ op s ≠ 0 ∧ P j (ato s) ∧ Q j (tl s) := by
  let p (s i u : 𝔐.N) : Prop := fst (ent s (pair 0 (pair i u))) = 1
  let q (s i u : 𝔐.N) : Prop := snd (ent s (pair 0 (pair i u))) = 1
  let A (i u s : 𝔐.N) : Prop := u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ i ≤ hd u ∧ p s (hd u) (t1 u) ∧ p s (hd u) (t2 u) ∧ q s (hd u) (t3 u) ∧ Go (t3 u)
  let B (i u s : 𝔐.N) : Prop := u = 0 ∨ op u ≠ 0 ∧ p s i (ato u) ∧ q s i (tl u)
  have sA : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => A (v 1) (v 2) (v 3) := by simp only [A, p, q]; tdd [Fn.mv, sig_go.ap1]
  have sB : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => B (v 1) (v 2) (v 3) := by simp only [B, p, q]; tdd [Fn.op, Fn.ato]
  obtain ⟨F, hF, eq⟩ := rec_stage (𝔐 := 𝔐) (H := fun _ i u s => pair (if A i u s then 1 else 0) (if B i u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun i u => fst (F 0 i u) = 1, fun i u => snd (F 0 i u) = 1, by rdd [hF.app3], by rdd [hF.app3], fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq 0 i u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => and_congr_right fun _ => ?_
    have l : hd u ≤ i + u := (hd_le u).trans le_add_self
    simp only [p, q, val _ _ l (t1_lt u0), val _ _ l (t2_lt u0), val _ _ l (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq 0 i u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ _ le_self_add (ato_lt u0), val _ _ le_self_add (tl_lt u0)]
/-- u is printable at i and hereditarily sorted. -/
def HP (i u : 𝔐.N) : Prop := hp_ex.choose i u
/-- Each term of the sum s has an atom, and the atoms satisfy `HP j`. -/
def HS (j s : 𝔐.N) : Prop := hp_ex.choose_spec.choose j s
theorem sig_hp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => HP (v 0) (v 1) := hp_ex.choose_spec.choose_spec.1
theorem sig_hs : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => HS (v 0) (v 1) := hp_ex.choose_spec.choose_spec.2.1
theorem hp_iff {i u : 𝔐.N} : HP i u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ i ≤ hd u ∧ HP (hd u) (t1 u) ∧ HP (hd u) (t2 u) ∧ HS (hd u) (t3 u) ∧ Go (t3 u) := hp_ex.choose_spec.choose_spec.2.2.1 i u
theorem hs_iff {j s : 𝔐.N} : HS j s ↔ s = 0 ∨ op s ≠ 0 ∧ HP j (ato s) ∧ HS j (tl s) := hp_ex.choose_spec.choose_spec.2.2.2 j s
@[simp] theorem hp_seed (i : 𝔐.N) : HP i 0 := hp_iff.mpr (.inl rfl)
@[simp] theorem hs_nil (i : 𝔐.N) : HS i 0 := hs_iff.mpr (.inl rfl)
theorem hp_mv {i j a b s : 𝔐.N} : HP i (mv j a b s) ↔ i ≤ j ∧ HP j a ∧ HP j b ∧ HS j s ∧ Go s := by rw [hp_iff, hd_mv, t1_mv, t2_mv, t3_mv]; simp
theorem hs_tm {j o e s : 𝔐.N} : HS j (tm o e s) ↔ o ≠ 0 ∧ HP j (pd o) ∧ HS j s := by rw [hs_iff, op_tm, ato_tm, tl_tm]; simp
theorem hp_mono {i j u : 𝔐.N} (h : i ≤ j) (k : HP j u) : HP i u := by
  rcases hp_iff.mp k with rfl | ⟨a, b, c⟩
  · exact hp_seed _
  · exact hp_iff.mpr (.inr ⟨a, h.trans b, c⟩)

theorem hp_ldg {j c : 𝔐.N} (h : HS j c) : HP j (ldg c) := by
  unfold ldg; split_ifs with k
  · exact hp_seed _
  · exact ((hs_iff.mp h).resolve_left (not_or.mp k).1).2.1
/-- **tidy keeps "printable and hereditarily sorted".** -/
theorem hp_tidy (u : 𝔐.N) : ∀ i : 𝔐.N, (HP i u → HP i (tid u)) ∧ (HS i u → HS i (tidl u)) ∧ (Go u → Go (tidl u)) := by
  refine strong2 (R := fun u i => (HP i u → HP i (tid u)) ∧ (HS i u → HS i (tidl u)) ∧ (Go u → Go (tidl u))) (by rdd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, fn_tid.app1, fn_tidl.app1]) (fun u ih i => ?_) u
  by_cases u0 : u = 0
  · subst u0; rw [tid_seed, tidl_nil]; exact ⟨id, id, id⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, l, a, b, c, d⟩ := (hp_iff.mp h).resolve_left u0
    have a' := (ih _ (t1_lt u0) (hd u)).1 a
    have b' := (ih _ (t2_lt u0) (hd u)).1 b
    have c' := (ih _ (t3_lt u0) (hd u)).2.1 c
    have d' := (ih _ (t3_lt u0) (hd u)).2.2 d
    rw [tid_ne u0]
    rcases clp_cases (hd u) (tid (t1 u)) (tid (t2 u)) (tidl (t3 u)) with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e]
    · exact hp_mono l b'
    · exact hp_mono l (hp_ldg c')
    · exact hp_mv.mpr ⟨l, a', b', c', d'⟩
  · obtain ⟨a, b, c⟩ := (hs_iff.mp h).resolve_left u0
    rw [tidl_ne u0, if_neg a]
    exact hs_tm.mpr ⟨succ_ne_zero _, by rw [pd_succ]; exact (ih _ (ato_lt u0) i).1 b, (ih _ (tl_lt u0) i).2.1 c⟩
  · obtain ⟨a, b, c⟩ := h.ne u0
    have t := (ih _ (tl_lt u0) i).2.2 c
    have e : tl (tidl u) = tidl (tl u) := by rw [tidl_ne u0, tl_tm]
    refine go_iff.mpr (.inr ⟨by rw [tidl_ne u0, op_tm, xp_tm, tl_tm], by rw [tidl_ne u0, xp_tm]; exact a, ?_, by rw [e]; exact t⟩)
    rw [e]
    by_cases t0 : tl u = 0
    · exact .inl (tidl_eq_nil.mpr t0)
    · refine .inr ?_
      have h1 := tidl_head t0 fun _ => tid_eq (ato (tl u))
      have h2 : ST cE u (tidl u) = .eq := by rw [ST_swap, tidl_head u0 fun _ => tid_eq (ato u)]; rfl
      exact (ST_T3 _ u _).1 ((ST_T3 _ (tl u) _).1 (by rw [h1]; simp) (b.resolve_left t0)) (by rw [h2]; simp)
theorem hp_tid {i u : 𝔐.N} (h : HP i u) : HP i (tid u) := (hp_tidy u i).1 h

/-! ### Reduced expressions -/

open Classical in
theorem rd_ex' : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ cE u (t2 u) ≠ .eq ∧ cE u (ldg (t3 u)) ≠ .eq ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧ ∀ s, Q s ↔ s = 0 ∨ (op s ≠ 0 → P (ato s)) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ cE u (t2 u) ≠ .eq ∧ cE u (ldg (t3 u)) ≠ .eq ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ (op u ≠ 0 → p s (ato u)) ∧ q s (tl u)
  have e1 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => cE (v 0) (t2 (v 0)) ≠ .eq := (OFn.sig (ofn_cE.app2 (.var 0) (Fn.t2 (.var 0))) .eq).not
  have e2 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => cE (v 0) (ldg (t3 (v 0))) ≠ .eq := (OFn.sig (ofn_cE.app2 (.var 0) (fn_ldg.app1 (Fn.t3 (.var 0)))) .eq).not
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := .or (by rdd) (.and e1 (.and e2 (by simp only [p, q]; tdd)))
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q]; tdd [Fn.op, Fn.ato]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (F u) = 1, fun u => snd (F u) = 1, by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0)]
/-- u is reduced: no part ⟨i;a,b;s⟩ of u is ≡ to its b or to the first atom of its s. -/
def Rd (u : 𝔐.N) : Prop := rd_ex'.choose u
def Rs (s : 𝔐.N) : Prop := rd_ex'.choose_spec.choose s
theorem sig_rd : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Rd (v 0) := rd_ex'.choose_spec.choose_spec.1
theorem sig_rs : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Rs (v 0) := rd_ex'.choose_spec.choose_spec.2.1
theorem rd_iff {u : 𝔐.N} : Rd u ↔ u = 0 ∨ cE u (t2 u) ≠ .eq ∧ cE u (ldg (t3 u)) ≠ .eq ∧ Rd (t1 u) ∧ Rd (t2 u) ∧ Rs (t3 u) := rd_ex'.choose_spec.choose_spec.2.2.1 u
theorem rs_iff {s : 𝔐.N} : Rs s ↔ s = 0 ∨ (op s ≠ 0 → Rd (ato s)) ∧ Rs (tl s) := rd_ex'.choose_spec.choose_spec.2.2.2 s

/-- **tidy gives reduced expressions.** -/
theorem rd_tidy (u : 𝔐.N) : Rd (tid u) ∧ Rs (tidl u) := by
  refine strong1 (R := fun u => Rd (tid u) ∧ Rs (tidl u)) (by rdd [sig_rd.ap1, sig_rs.ap1, fn_tid.app1, fn_tidl.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · subst u0; rw [tid_seed, tidl_nil]; exact ⟨rd_iff.mpr (.inl rfl), rs_iff.mpr (.inl rfl)⟩
  constructor
  · rw [tid_ne u0]
    have c := (ih _ (t3_lt u0)).2
    rcases clp_cases (hd u) (tid (t1 u)) (tid (t2 u)) (tidl (t3 u)) with ⟨-, e⟩ | ⟨a, ⟨-, e⟩ | ⟨b, e⟩⟩ <;> rw [e]
    · exact (ih _ (t2_lt u0)).1
    · unfold ldg; split_ifs with k
      · exact rd_iff.mpr (.inl rfl)
      · exact ((rs_iff.mp c).resolve_left (not_or.mp k).1).1 (not_or.mp k).2
    · refine rd_iff.mpr (.inr ?_)
      rw [t1_mv, t2_mv, t3_mv]; exact ⟨a, b, (ih _ (t1_lt u0)).1, (ih _ (t2_lt u0)).1, c⟩
  · rw [tidl_ne u0]
    refine rs_iff.mpr (.inr ⟨?_, by rw [tl_tm]; exact (ih _ (tl_lt u0)).2⟩)
    rw [op_tm, ato_tm]
    by_cases o : op u = 0
    · simp [o]
    · rw [if_neg o, pd_succ]; exact fun _ => (ih _ (ato_lt u0)).1

/-- A scan with the result ≡ means ≡ to q, or to the first atom of c. -/
theorem scan_eq {u x : 𝔐.N} (h : s1 u x = .eq) : cE (t2 u) x = .eq ∨ cE (ldg (t3 u)) x = .eq := by
  simp only [s1, S1] at h
  have h : s2 u x = .eq := by revert h; cases cE (t1 u) x <;> simp
  simp only [s2, S2] at h
  cases k : cE (t2 u) x
  · rw [k, sel_lt] at h
    right
    unfold S3 at h; unfold ldg
    by_cases c : t3 u = 0 ∨ op (t3 u) = 0
    · rw [if_pos c] at h; cases h
    · rw [if_neg c] at h ⊢
      revert h; cases cE (ato (t3 u)) x <;> simp
  · exact .inl rfl
  · rw [k, sel_gt] at h; cases h

/-- For ≡ moves that are not ≡ to their own q or first atom the last clause decided. -/
theorem key_eq {u v : 𝔐.N} (u0 : u ≠ 0) (v0 : v ≠ 0) (e : cE u v = .eq) (nu : s1 u v ≠ .eq) (nv : s1 v u ≠ .eq) : hd u = hd v ∧ cE (t1 u) (t1 v) = .eq ∧ cE (t2 u) (t2 v) = .eq ∧ cC (t3 u) (t3 v) = .eq := by
  have e' := eq_symm' e
  have K := cK_spec u0 v0
  have K' := cK_spec v0 u0
  have sw : cK v u = (cK u v).swap := by
    unfold cK; rw [cO_swap (hd v), cE_swap (t1 v), cE_swap (t2 v)]; cases cO (hd u) (hd v) <;> cases cE (t1 u) (t1 v) <;> cases cE (t2 u) (t2 v) <;> rfl
  have b : s1 u v ≠ .gt := fun s => by have := (scan u v u0).1 s; rw [e] at this; cases this
  have b' : s1 v u ≠ .gt := fun s => by have := (scan v u v0).1 s; rw [e'] at this; cases this
  have ck : cK u v = .eq := by
    cases c : cK u v
    · have a := K'.2.2 (by rw [sw, c]; rfl) (by rw [e']; simp)
      exfalso; revert a b nu; cases s1 u v <;> simp
    · rfl
    · have a := K.2.2 c (by rw [e]; simp)
      exfalso; revert a b' nv; cases s1 v u <;> simp
  have cc := K.2.1 ck
  rw [e] at cc
  have : hd u = hd v ∧ cE (t1 u) (t1 v) = .eq ∧ cE (t2 u) (t2 v) = .eq := by
    rw [← cO_eq]; unfold cK at ck; revert ck; cases cO (hd u) (hd v) <;> cases cE (t1 u) (t1 v) <;> cases cE (t2 u) (t2 v) <;> simp
  exact ⟨this.1, this.2.1, this.2.2, cc.symm⟩

/-- (U), with the two stages coded in one number p. -/
theorem rd_unique' : ∀ u p v : 𝔐.N, (HP (fst p) u → HP (snd p) v → Rd u → Rd v → cE u v = .eq → u = v) ∧ (HS (fst p) u → HS (snd p) v → Go u → Go v → Rs u → Rs v → cC u v = .eq → u = v) := by
  refine strong3 (R := fun u p v => (HP (fst p) u → HP (snd p) v → Rd u → Rd v → cE u v = .eq → u = v) ∧ (HS (fst p) u → HS (snd p) v → Go u → Go v → Rs u → Rs v → cC u v = .eq → u = v))
    (by odd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, sig_rd.ap1, sig_rs.ap1, OFn.sig, ofn_cE.app2, ofn_cC.app2]) fun u ih p v => ⟨fun h k r t e => ?_, fun h k g l r t e => ?_⟩
  all_goals
    have I (y : 𝔐.N) (l : y < u) (i j w : 𝔐.N) := (ih y l (pair i j) w)
    simp only [fst_pair, snd_pair] at I
  · by_cases u0 : u = 0
    · subst u0; by_contra v0; rw [cE_def] at e; simp [SE, Ne.symm v0] at e
    by_cases v0 : v = 0
    · subst v0; rw [cE_def] at e; simp [SE, u0] at e
    obtain ⟨eu, -, a1, a2, a3, a4⟩ := (hp_iff.mp h).resolve_left u0
    obtain ⟨ev, -, b1, b2, b3, b4⟩ := (hp_iff.mp k).resolve_left v0
    obtain ⟨r1, r2, r3, r4, r5⟩ := (rd_iff.mp r).resolve_left u0
    obtain ⟨q1, q2, q3, q4, q5⟩ := (rd_iff.mp t).resolve_left v0
    obtain ⟨c1, c2, c3, c4⟩ := key_eq u0 v0 e (fun s => (scan_eq s).elim (fun s => r1 (eq_trans' e (eq_symm' s))) fun s => r2 (eq_trans' e (eq_symm' s)))
      (fun s => (scan_eq s).elim (fun s => q1 (eq_trans' (eq_symm' e) (eq_symm' s))) fun s => q2 (eq_trans' (eq_symm' e) (eq_symm' s)))
    rw [eu, ev, c1, (I _ (t1_lt u0) _ _ _).1 a1 b1 r3 q3 c2, (I _ (t2_lt u0) _ _ _).1 a2 b2 r4 q4 c3, (I _ (t3_lt u0) _ _ _).2 a3 b3 a4 b4 r5 q5 c4]
  · by_cases u0 : u = 0
    · subst u0; by_contra v0; rw [cC_zero (Ne.symm v0)] at e; cases e
    by_cases v0 : v = 0
    · subst v0; rw [cC_nil _ u0] at e; cases e
    obtain ⟨o1, a1, a2⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨o2, b1, b2⟩ := (hs_iff.mp k).resolve_left v0
    rw [cC_ne u0 v0, ST_eq, cA, if_neg o1, if_neg o2] at e
    have e' : cE (ato u) (ato v) = .eq ∧ cN (xp u) (xp v) = .eq ∧ cC (tl u) (tl v) = .eq := by
      revert e; cases cE (ato u) (ato v) <;> cases cN (xp u) (xp v) <;> cases cC (tl u) (tl v) <;> simp
    obtain ⟨e1, e2, e3⟩ := e'
    have f1 := (I _ (ato_lt u0) _ _ _).1 a1 b1 (((rs_iff.mp r).resolve_left u0).1 o1) (((rs_iff.mp t).resolve_left v0).1 o2) e1
    have f2 := eq_of_cN (g.ne u0).1 (l.ne v0).1 e2
    have f3 := (I _ (tl_lt u0) _ _ _).2 a2 b2 (g.ne u0).2.2 (l.ne v0).2.2 ((rs_iff.mp r).resolve_left u0).2 ((rs_iff.mp t).resolve_left v0).2 e3
    have f0 : op u = op v := by rw [← pd_add o1, ← pd_add o2]; exact congrArg (· + 1) f1
    rw [g.eq u0, l.eq v0, f0, f2, f3]
/-- **(U)** Reduced expressions, printable and hereditarily sorted, that are ≡ are equal. -/
theorem rd_unique {i j u v : 𝔐.N} (h : HP i u) (k : HP j v) (r : Rd u) (t : Rd v) (e : cE u v = .eq) : u = v :=
  (rd_unique' u (pair i j) v).1 (by rwa [fst_pair]) (by rwa [snd_pair]) r t e

/-- **≡ expressions have the same tidy form**, if they are printable and hereditarily sorted. -/
theorem tid_unique {i j u v : 𝔐.N} (h : HP i u) (k : HP j v) (e : cE u v = .eq) : tid u = tid v :=
  rd_unique (hp_tid h) (hp_tid k) (rd_tidy u).1 (rd_tidy v).1 (eq_trans' (tid_eq u) (eq_trans' e (eq_symm' (tid_eq v))))

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.tid_unique
