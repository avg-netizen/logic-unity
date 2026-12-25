import LogicUnity.CrossRepo.RoadWeakBaseCovUpStep

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 4: label trees, their order, words

After `cover-order/PROOF.md`, section 2. In every model of RCA₀.
* A label is a binary tree: 0, or `Kp P b` with the parts `kl` and `kr`. `rd 0` = 0, `rd (Kp P b)` = rd b + 1. The code of `Kp P b` is chosen so that each reading of a tree as a word has a code that is at most that of the tree.
* `Lt x y`: the order x ≤ y of the labels. `In x Q`, for x = K(P,b): some node K(Q₁,q) in Q has P ≤ Q₁ and rd b ≤ rd q. **`lt_iff`, `in_iff`**: K(P,b) ≤ K(P′,b′) iff K(P,b) ≤ P′, or K(P,b) ≤ b′, or b ≤ b′ and (rd b ≤ rd b′ and P ≤ P′, or `In (K(P,b)) P′`).
* A word is a list of letters `pair 0 b` ("the tree is K(x,b), go on with x") and `pair 1 Q` ("K(Q,x)"), from the root. `dc w`: the tree of w. `dc_l`, `dc_r`; `rdg_l`, `rdg_r`: each reading of a part of a tree gives one of the tree, not longer than the tree.
* `ap u w`: one word after the other.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d P P' b' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Trees -/

def Kp (P b : 𝔐.N) : 𝔐.N := cons (pair 1 (pair P b)) (pair P b)
noncomputable def kl (t : 𝔐.N) : 𝔐.N := fst (tl t)
noncomputable def kr (t : 𝔐.N) : 𝔐.N := snd (tl t)
theorem fn_Kp : Fn fun v : Fin 2 → 𝔐.N => Kp (v 0) (v 1) := by unfold Kp; tdd
theorem fn_kl : Fn fun v : Fin 1 → 𝔐.N => kl (v 0) := by unfold kl; tdd
theorem fn_kr : Fn fun v : Fin 1 → 𝔐.N => kr (v 0) := by unfold kr; tdd
@[simp] theorem kl_K (P b : 𝔐.N) : kl (Kp P b) = P := by rw [kl, Kp, tl_cons, fst_pair]
@[simp] theorem kr_K (P b : 𝔐.N) : kr (Kp P b) = b := by rw [kr, Kp, tl_cons, snd_pair]
theorem Kp_ne (P b : 𝔐.N) : Kp P b ≠ 0 := cons_ne _ _
theorem kl_lt (h : t ≠ 0) : kl t < t := (fst_le _).trans_lt (tl_lt h)
theorem kr_lt (h : t ≠ 0) : kr t < t := (snd_le _).trans_lt (tl_lt h)

theorem rd_ex : ∃ R : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ R 0 = 0 ∧ ∀ t, t ≠ 0 → R t = R (kr t) + 1 := by
  classical
  obtain ⟨R, hR, e⟩ := rec_one (𝔐 := 𝔐) (H := fun n s => if n = 0 then 0 else ent s (kr n) + 1) (by tdd [fn_kr.app1])
  refine ⟨R, hR, ?_, fun t h => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, k, v⟩ := e t; rw [k, if_neg h, v _ (kr_lt h)]
/-- The length of the last branch. -/
noncomputable def rd (t : 𝔐.N) : 𝔐.N := rd_ex.choose t
theorem fn_rd : Fn fun v : Fin 1 → 𝔐.N => rd (v 0) := rd_ex.choose_spec.1
@[simp] theorem rd_zero : rd (0 : 𝔐.N) = 0 := rd_ex.choose_spec.2.1
theorem rd_ne (h : t ≠ 0) : rd t = rd (kr t) + 1 := rd_ex.choose_spec.2.2 t h
@[simp] theorem rd_K (P b : 𝔐.N) : rd (Kp P b) = rd b + 1 := by rw [rd_ne (Kp_ne _ _), kr_K]

/-! ### The order -/

theorem ord_ex : ∃ L I : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧ Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => I (v 0) (v 1)) ∧
    (∀ x y, L x y ↔ x = 0 ∨ y ≠ 0 ∧ (L x (kl y) ∨ L x (kr y) ∨ L (kr x) (kr y) ∧ (rd (kr x) ≤ rd (kr y) ∧ L (kl x) (kl y) ∨ I x (kl y)))) ∧
    ∀ x y, I x y ↔ y ≠ 0 ∧ (rd (kr x) ≤ rd (kr y) ∧ L (kl x) (kl y) ∨ I x (kl y) ∨ I x (kr y)) := by
  classical
  let l (s x y : 𝔐.N) : Prop := fst (ent s (pair x y)) = 1
  let j (s x y : 𝔐.N) : Prop := snd (ent s (pair x y)) = 1
  let A (x y s : 𝔐.N) : Prop := x = 0 ∨ ¬ y = 0 ∧ (l s x (kl y) ∨ l s x (kr y) ∨ l s (kr x) (kr y) ∧ (rd (kr x) ≤ rd (kr y) ∧ l s (kl x) (kl y) ∨ j s x (kl y)))
  let B (x y s : 𝔐.N) : Prop := ¬ y = 0 ∧ (rd (kr x) ≤ rd (kr y) ∧ l s (kl x) (kl y) ∨ j s x (kl y) ∨ j s x (kr y))
  have sA : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2) := by simp only [A, l, j]; tdd [fn_rd.app1, fn_kl.app1, fn_kr.app1]
  have sB : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => B (v 0) (v 1) (v 2) := by simp only [B, l, j]; tdd [fn_rd.app1, fn_kl.app1, fn_kr.app1]
  obtain ⟨G, hG, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y s => pair (if A x y s then 1 else 0) (if B x y s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun x y => fst (G x y) = 1, fun x y => snd (G x y) = 1, by rdd [hG.app2], by rdd [hG.app2], fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨s, h, val⟩ := eq x y
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun x0 => and_congr_right fun y0 => ?_
    simp only [l, j, val _ _ (add_lt_add_right (kl_lt y0) x), val _ _ (add_lt_add_right (kr_lt y0) x), val _ _ (add_lt_add (kr_lt x0) (kr_lt y0)), val _ _ (add_lt_add (kl_lt x0) (kl_lt y0))]
  · obtain ⟨s, h, val⟩ := eq x y
    beta_reduce
    rw [h, snd_pair, key]
    refine and_congr_right fun y0 => ?_
    have o : kl x + kl y < x + y := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) (kl_lt y0)
    simp only [l, j, val _ _ (add_lt_add_right (kl_lt y0) x), val _ _ (add_lt_add_right (kr_lt y0) x), val _ _ o]
/-- **x ≤ y, for labels.** -/
def Lt (x y : 𝔐.N) : Prop := ord_ex.choose x y
/-- For x = K(P,b): some node K(Q₁,q) in y has P ≤ Q₁ and rd b ≤ rd q. -/
def In (x y : 𝔐.N) : Prop := ord_ex.choose_spec.choose x y
theorem sig_lt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lt (v 0) (v 1) := ord_ex.choose_spec.choose_spec.1
theorem sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1) := ord_ex.choose_spec.choose_spec.2.1
theorem lt_def : Lt x y ↔ x = 0 ∨ y ≠ 0 ∧ (Lt x (kl y) ∨ Lt x (kr y) ∨ Lt (kr x) (kr y) ∧ (rd (kr x) ≤ rd (kr y) ∧ Lt (kl x) (kl y) ∨ In x (kl y))) := ord_ex.choose_spec.choose_spec.2.2.1 x y
theorem in_def : In x y ↔ y ≠ 0 ∧ (rd (kr x) ≤ rd (kr y) ∧ Lt (kl x) (kl y) ∨ In x (kl y) ∨ In x (kr y)) := ord_ex.choose_spec.choose_spec.2.2.2 x y
@[simp] theorem lt_zero (y : 𝔐.N) : Lt 0 y := lt_def.mpr (.inl rfl)
theorem not_lt_nil (P b : 𝔐.N) : ¬ Lt (Kp P b) 0 := fun h => ((lt_def.mp h).resolve_left (Kp_ne _ _)).1 rfl
theorem not_in_nil (x : 𝔐.N) : ¬ In x 0 := fun h => (in_def.mp h).1 rfl
/-- **The clause of the order.** -/
theorem lt_iff : Lt (Kp P b) (Kp P' b') ↔ Lt (Kp P b) P' ∨ Lt (Kp P b) b' ∨ Lt b b' ∧ (rd b ≤ rd b' ∧ Lt P P' ∨ In (Kp P b) P') := by
  rw [lt_def, or_iff_right (Kp_ne _ _), and_iff_right (Kp_ne _ _)]; simp only [kl_K, kr_K]
theorem in_iff : In (Kp P b) (Kp P' b') ↔ rd b ≤ rd b' ∧ Lt P P' ∨ In (Kp P b) P' ∨ In (Kp P b) b' := by
  rw [in_def, and_iff_right (Kp_ne _ _)]; simp only [kl_K, kr_K]

/-! ### Words -/

theorem ap_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ u w, A u w = if u = 0 then w else cons (hd u) (A (tl u) w) := by
  classical
  obtain ⟨A, hA, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun u w s => if u = 0 then w else cons (hd u) (ent s (pair (tl u) w))) (by tdd)
  refine ⟨A, hA, fun u w => ?_⟩
  obtain ⟨s, h, val⟩ := e u w
  rw [h]; split_ifs with u0
  · rfl
  · rw [val _ _ (add_lt_add_left (tl_lt u0) w)]
/-- The word u, then w. -/
noncomputable def ap (u w : 𝔐.N) : 𝔐.N := ap_ex.choose u w
theorem fn_ap : Fn fun v : Fin 2 → 𝔐.N => ap (v 0) (v 1) := ap_ex.choose_spec.1
@[simp] theorem ap_nil (w : 𝔐.N) : ap 0 w = w := by rw [ap, ap_ex.choose_spec.2, if_pos rfl]
@[simp] theorem ap_cons (a u w : 𝔐.N) : ap (cons a u) w = cons a (ap u w) := by rw [ap, ap_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
theorem dc_ex : ∃ D : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => D (v 0)) ∧ ∀ w, D w = if w = 0 then 0 else if fst (hd w) = 0 then Kp (D (tl w)) (snd (hd w)) else Kp (snd (hd w)) (D (tl w)) := by
  classical
  obtain ⟨D, hD, e⟩ := rec_one (𝔐 := 𝔐) (H := fun w s => if w = 0 then 0 else if fst (hd w) = 0 then Kp (ent s (tl w)) (snd (hd w)) else Kp (snd (hd w)) (ent s (tl w))) (by tdd [fn_Kp.app2])
  refine ⟨D, hD, fun w => ?_⟩
  obtain ⟨s, h, val⟩ := e w
  rw [h]; by_cases w0 : w = 0
  · rw [if_pos w0, if_pos w0]
  · rw [val _ (tl_lt w0)]
/-- The tree of a word. -/
noncomputable def dc (w : 𝔐.N) : 𝔐.N := dc_ex.choose w
theorem fn_dc : Fn fun v : Fin 1 → 𝔐.N => dc (v 0) := dc_ex.choose_spec.1
@[simp] theorem dc_nil : dc (0 : 𝔐.N) = 0 := by rw [dc, dc_ex.choose_spec.2, if_pos rfl]
@[simp] theorem dc_l (b w : 𝔐.N) : dc (cons (pair 0 b) w) = Kp (dc w) b := by rw [dc, dc_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons, fst_pair, if_pos rfl, snd_pair]; rfl
@[simp] theorem dc_r (Q w : 𝔐.N) : dc (cons (pair 1 Q) w) = Kp Q (dc w) := by rw [dc, dc_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons, fst_pair, if_neg one_ne, snd_pair]; rfl

/-! ### A search -/

/-- For a condition R there is a program that finds p ≤ n with R c p, if there is one: the value is p + 1, and 0 if not. -/
theorem srch_ex {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) : ∃ S : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) ∧
    ∀ c n, (S c n = 0 → ∀ p, p < n + 1 → ¬ R c p) ∧ (S c n ≠ 0 → R c (pd (S c n))) := by
  classical
  obtain ⟨S, hS, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c n s => if R c n then n + 1 else if n = 0 then 0 else ent s (pair c (pd n))) (by tdd [hR.ap2])
  have f (c n : 𝔐.N) : S c n = if R c n then n + 1 else if n = 0 then 0 else S c (pd n) := by
    obtain ⟨s, h, val⟩ := e c n
    rw [h]; by_cases n0 : n = 0
    · rw [if_pos n0, if_pos n0]
    · rw [val _ _ (add_lt_add_right (pd_lt n0) c)]
  refine ⟨S, hS, fun c n => ?_⟩
  refine strong1 (R := fun n => (S c n = 0 → ∀ p, p < n + 1 → ¬ R c p) ∧ (S c n ≠ 0 → R c (pd (S c n)))) ?_ (fun n ih => ?_) n
  · have h1 : Fn fun v : Fin 1 → 𝔐.N => S c (v 0) := hS.app2 (.const _) (.var 0)
    have h2 : Fn fun v : Fin 2 → 𝔐.N => S c (v 1) := hS.app2 (.const _) (.var 1)
    tdd [h1, h2, hR.ap2, hS.app2]
  · rw [f]; split_ifs with a b
    · exact ⟨fun h => absurd h (succ_ne_zero _), fun _ => by rwa [pd_succ]⟩
    · refine ⟨fun _ p hp => ?_, fun h => absurd rfl h⟩
      rw [b] at hp a; rwa [le_antisymm ((lt_succ_le _ _).mp hp) _root_.zero_le]
    · obtain ⟨i1, i2⟩ := ih _ (pd_lt b)
      refine ⟨fun h p hp => ?_, i2⟩
      rcases ((lt_succ_le _ _).mp hp).lt_or_eq with l | rfl
      · refine i1 h p ?_
        obtain ⟨m, rfl⟩ := (zero_or_succ n).resolve_left b
        rwa [pd_succ]
      · exact a

/-! ### Readings are not longer than the tree -/

theorem rdg_l (h : w ≤ P) (b : 𝔐.N) : cons (pair 0 b) w ≤ Kp P b :=
  cons_mono (pair_mono _root_.zero_le (snd_le_pair _ _)) (h.trans (fst_le_pair _ _))
theorem rdg_r (h : w ≤ b) (P : 𝔐.N) : cons (pair 1 P) w ≤ Kp P b :=
  cons_mono (pair_mono le_rfl (fst_le_pair _ _)) (h.trans (snd_le_pair _ _))
/-- The second part of a word is not longer than the word, and shorter if the first part is not empty. -/
theorem ap_le (u w : 𝔐.N) : w ≤ ap u w ∧ (u ≠ 0 → w < ap u w) := by
  have a (u : 𝔐.N) (u0 : u ≠ 0) (i : w ≤ ap (tl u) w) : w < ap u w := by
    have k : ap u w = cons (hd u) (ap (tl u) w) := by rw [ap, ap_ex.choose_spec.2, if_neg u0]; rfl
    have := tl_lt (cons_ne (hd u) (ap (tl u) w))
    rw [tl_cons, ← k] at this; exact i.trans_lt this
  have b : w ≤ ap u w := by
    refine strong1 (R := fun u => w ≤ ap u w) (by have h1 : Fn fun v : Fin 1 → 𝔐.N => ap (v 0) w := fn_ap.app2 (.var 0) (.const _)
                                                  tdd [h1]) (fun u ih => ?_) u
    by_cases u0 : u = 0
    · rw [u0, ap_nil]
    · exact (a u u0 (ih _ (tl_lt u0))).le
  refine ⟨b, fun u0 => ?_⟩
  exact a u u0 (strong1 (R := fun u => w ≤ ap u w) (by have h1 : Fn fun v : Fin 1 → 𝔐.N => ap (v 0) w := fn_ap.app2 (.var 0) (.const _)
                                                       tdd [h1]) (fun u ih => by
    by_cases u0 : u = 0
    · rw [u0, ap_nil]
    · exact (a u u0 (ih _ (tl_lt u0))).le) (tl u))

end LogicUnity.CrossRepo.WeakBase.Cup
