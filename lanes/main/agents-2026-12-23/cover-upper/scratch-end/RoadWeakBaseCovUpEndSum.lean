import LogicUnity.CrossRepo.RoadWeakBaseCovUpName

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: sums with many equal members

For Lemma 6 of `cover-order/PROOF.md`, section 4, as far as it speaks of sums only: no names, boxes or terms occur here. In every model of RCA₀.
* `insN n d s`: the atom d inserted n times, n a number of the model; `insB L s`: finitely many such blocks.
* **`insB_lt`**: one member replaced by finitely many blocks of smaller ones: the sum goes down.
* **`insN_drop`**: n copies replaced by fewer copies and by blocks of smaller ones: it goes down.
* `bd_insN`, `bd_insB`: the atoms stay below u. `mls_insN`: the sums stay in M_ℓ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cue
variable {𝔐 : Model.{0}} [RCA0 𝔐] {d k m n r s t u x : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob (cT at' Bd cT_T3 cT_refl cC_nn cC_cons ins_nil ins_gt ins_le ins_cmp hd_ins lt_ins bd_ins sig_bd)
open Cup (mls_I)
open Cml (Ml Mls)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### An atom inserted n times -/

open Classical in
theorem insN_ex : ∃ J : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => J (v 0) (v 1) (v 2)) ∧ ∀ n d s, J n d s = if n = 0 then s else Wob.ins d (J (pd n) d s) := by
  obtain ⟨J, hJ, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p n w => if n = 0 then snd p else Wob.ins (fst p) (ent w (pair p (pd n)))) (by tdd [Wob.fn_ins.app2])
  refine ⟨fun n d s => J (pair d s) n, by rdd [hJ.app2], fun n d s => ?_⟩
  obtain ⟨w, h, val⟩ := e (pair d s) n
  beta_reduce
  rw [h, fst_pair, snd_pair]; split_ifs with n0
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt n0) _)]
/-- **The atom d, inserted n times into s.** -/
noncomputable def insN (n d s : 𝔐.N) : 𝔐.N := insN_ex.choose n d s
theorem fn_insN : Fn fun v : Fin 3 → 𝔐.N => insN (v 0) (v 1) (v 2) := insN_ex.choose_spec.1
@[simp] theorem insN_zero (d s : 𝔐.N) : insN 0 d s = s := by rw [insN, insN_ex.choose_spec.2, if_pos rfl]
theorem insN_succ (n d s : 𝔐.N) : insN (n + 1) d s = Wob.ins d (insN n d s) := by rw [insN, insN_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem insN_ins (n d s : 𝔐.N) : insN n d (Wob.ins d s) = insN (n + 1) d s := by
  refine strong1 (R := fun n => insN n d (Wob.ins d s) = insN (n + 1) d s) (by rdd [fn_insN.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [insN_zero, insN_succ, insN_zero]
  · rw [insN_succ, ih m (lt_succ_self m), ← insN_succ]
theorem insN_cmp (n d s t : 𝔐.N) : cC (insN n d s) (insN n d t) = cC s t := by
  refine strong1 (R := fun n => cC (insN n d s) (insN n d t) = cC s t) ((ofn_cC.app2 (fn_insN.app3 (.var 0) (.const _) (.const _)) (fn_insN.app3 (.var 0) (.const _) (.const _))).sig _) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [insN_zero, insN_zero]
  · rw [insN_succ, insN_succ, ins_cmp]; exact ih m (lt_succ_self m)
theorem insN_le (h : m ≤ n) (d s : 𝔐.N) : cC (insN m d s) (insN n d s) ≠ .gt := by
  refine strong1 (R := fun n => m ≤ n → cC (insN m d s) (insN n d s) ≠ .gt) (.imp (Fn.leF (.const _) (.var 0)) ((ofn_cC.app2 (.const _) (fn_insN.app3 (.var 0) (.const _) (.const _))).sig .gt).not) (fun n ih h => ?_) n h
  rcases h.eq_or_lt with rfl | l
  · rw [cC_refl]; simp
  obtain ⟨k, rfl⟩ := (zero_or_succ n).resolve_left (fun e => not_lt_zero _ (e ▸ l))
  rw [insN_succ]
  exact cC_trans (ih k (lt_succ_self k) ((lt_succ_le _ _).mp l)) (by rw [lt_ins]; simp)
theorem bd_insN (h : cT d (at' u) = .lt) (k : Bd s u) (n : 𝔐.N) : Bd (insN n d s) u := by
  refine strong1 (R := fun n => Bd (insN n d s) u) (sig_bd.ap2 (fn_insN.app3 (.var 0) (.const _) (.const _)) (.const _)) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rwa [insN_zero]
  · rw [insN_succ]; exact bd_ins.mpr ⟨h, ih m (lt_succ_self m)⟩
theorem mls_insN (h : Ml x) (k : Mls s) (n : 𝔐.N) : Mls (insN n (at' x) s) := by
  refine strong1 (R := fun n => Mls (insN n (at' x) s)) (Cml.sig_mls.ap1 (fn_insN.app3 (.var 0) (.const _) (.const _))) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rwa [insN_zero]
  · rw [insN_succ]; exact mls_I h (ih m (lt_succ_self m))
/-- The head of the sum is d or the old head. -/
theorem hd_insN (n d s : 𝔐.N) (h : insN n d s ≠ 0) : hd (insN n d s) = d ∨ s ≠ 0 ∧ hd (insN n d s) = hd s := by
  refine strong1 (R := fun n => insN n d s ≠ 0 → hd (insN n d s) = d ∨ s ≠ 0 ∧ hd (insN n d s) = hd s) (by simp only [ne_eq]; exact .imp (Fn.eqF (fn_insN.app3 (.var 0) (.const _) (.const _)) (.const _)).not (.or (Fn.eqF (Fn.hd (fn_insN.app3 (.var 0) (.const _) (.const _))) (.const _)) (.and (Fn.eqF (.const _) (.const _)).not (Fn.eqF (Fn.hd (fn_insN.app3 (.var 0) (.const _) (.const _))) (.const _))))) (fun n ih h => ?_) n h
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [insN_zero] at h ⊢; exact .inr ⟨h, rfl⟩
  · rw [insN_succ]
    rcases hd_ins d (insN m d s) with g | ⟨g, g'⟩
    · exact .inl g
    · rw [g']; exact ih m (lt_succ_self m) g
/-- An atom below the head goes behind it. -/
theorem insN_cons (hs : s ≠ 0) (h : cT d (hd s) = .lt) (n : 𝔐.N) : insN n d s ≠ 0 ∧ hd (insN n d s) = hd s ∧ tl (insN n d s) = insN n d (tl s) := by
  refine strong1 (R := fun n => insN n d s ≠ 0 ∧ hd (insN n d s) = hd s ∧ tl (insN n d s) = insN n d (tl s)) (by
    have a (t : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => insN (v 0) d t := fn_insN.app3 (.var 0) (.const _) (.const _)
    simp only [ne_eq]
    exact .and (Fn.eqF (a s) (.const _)).not (.and (Fn.eqF (Fn.hd (a s)) (.const _)) (Fn.eqF (Fn.tl (a s)) (a (tl s))))) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [insN_zero, insN_zero]; exact ⟨hs, rfl, rfl⟩
  · obtain ⟨a, b, c⟩ := ih m (lt_succ_self m)
    rw [insN_succ, insN_succ, ins_le a (by rw [b, h]; simp), hd_cons, tl_cons, c]; exact ⟨cons_ne _ _, b, rfl⟩

/-! ### Finitely many blocks -/

/-- Blocks (n, d) inserted into s. -/
noncomputable def insB (L : List (𝔐.N × 𝔐.N)) (s : 𝔐.N) : 𝔐.N := L.foldr (fun p s => insN p.1 p.2 s) s
theorem fn_insB (L : List (𝔐.N × 𝔐.N)) : Fn fun v : Fin 1 → 𝔐.N => insB L (v 0) := by
  induction L with
  | nil => exact .var 0
  | cons p L ih => exact fn_insN.app3 (.const _) (.const _) ih
theorem hd_insB (L : List (𝔐.N × 𝔐.N)) (s : 𝔐.N) (h : insB L s ≠ 0) : (∃ p ∈ L, hd (insB L s) = p.2) ∨ s ≠ 0 ∧ hd (insB L s) = hd s := by
  induction L with
  | nil => exact .inr ⟨h, rfl⟩
  | cons p L ih =>
    rcases hd_insN p.1 p.2 (insB L s) h with g | ⟨g, g'⟩
    · exact .inl ⟨p, by simp, g⟩
    · change hd (insB (p :: L) s) = _ at g'
      rw [g']
      exact (ih g).imp (fun ⟨x, hx, e⟩ => ⟨x, by simp [hx], e⟩) id
theorem insB_cons (L : List (𝔐.N × 𝔐.N)) (hs : s ≠ 0) (h : ∀ p ∈ L, cT p.2 (hd s) = .lt) : insB L s ≠ 0 ∧ hd (insB L s) = hd s ∧ tl (insB L s) = insB L (tl s) := by
  induction L with
  | nil => exact ⟨hs, rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨a, b, c⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨a', b', c'⟩ := insN_cons a (by rw [b]; exact h p (by simp)) p.1
    exact ⟨a', b'.trans b, c'.trans (by rw [c]; rfl)⟩
/-- **One member replaced by blocks of smaller ones.** -/
theorem insB_lt (L : List (𝔐.N × 𝔐.N)) (d s : 𝔐.N) (h : ∀ p ∈ L, cT p.2 d = .lt) : cC (insB L s) (Wob.ins d s) = .lt := by
  refine strong1 (R := fun s => cC (insB L s) (Wob.ins d s) = .lt) ((ofn_cC.app2 (fn_insB L) (Wob.fn_ins.app2 (.const _) (.var 0))).sig .lt) (fun s ih => ?_) s
  -- the head of the new sum is below d
  have low (k : s ≠ 0 → cT (hd s) d = .lt) (t : 𝔐.N) : cC (insB L s) (cons d t) = .lt := by
    by_cases c : insB L s = 0
    · rw [c]; exact cC_zero (cons_ne _ _)
    · rw [cC_nn c (cons_ne _ _), hd_cons]
      have : cT (hd (insB L s)) d = .lt := by
        rcases hd_insB L s c with ⟨p, hp, e⟩ | ⟨s0, e⟩
        · rw [e]; exact h p hp
        · rw [e]; exact k s0
      rw [this]; rfl
  by_cases s0 : s = 0
  · rw [s0, ins_nil, ← s0]; exact low (fun h => absurd s0 h) s
  by_cases c : cT d (hd s) = .gt
  · rw [ins_gt s0 c]; exact low (fun _ => by rw [Wob.cT_swap, c]; rfl) s
  · obtain ⟨a, b, e⟩ := insB_cons L s0 fun p hp => (cT_T3 p.2 d (hd s)).2.1 (h p hp) c
    rw [ins_le s0 c, cC_nn a (cons_ne _ _), hd_cons, tl_cons, b, e, cT_refl]
    exact ih _ (tl_lt s0)
/-- **n copies replaced by fewer copies and by blocks of smaller ones.** -/
theorem insN_drop (L : List (𝔐.N × 𝔐.N)) (d s : 𝔐.N) (h : ∀ p ∈ L, cT p.2 d = .lt) (l : r < n) : cC (insN r d (insB L s)) (insN n d s) = .lt := by
  refine (cC_T3 _ (insN r d (Wob.ins d s)) _).2.1 (by rw [insN_cmp]; exact insB_lt L d s h) ?_
  rw [insN_ins]; exact insN_le ((succ_le _ _).mpr l) d s
theorem bd_insB {L : List (𝔐.N × 𝔐.N)} (h : ∀ p ∈ L, cT p.2 (at' u) = .lt) (k : Bd s u) : Bd (insB L s) u := by
  induction L with
  | nil => exact k
  | cons p L ih => exact bd_insN (h p (by simp)) (ih fun x hx => h x (by simp [hx])) _

end LogicUnity.CrossRepo.WeakBase.Cue
#print axioms LogicUnity.CrossRepo.WeakBase.Cue.insN_drop
