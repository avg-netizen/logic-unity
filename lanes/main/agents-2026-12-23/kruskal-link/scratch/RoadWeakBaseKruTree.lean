import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
import LogicUnity.CrossRepo.RoadWeakBaseClosRec

/-!
# WEAK BASE: ordered trees with labels in a quasi-order, their embedding, and the principle of Kruskal for a bounded branching degree

The definitions are those of G. Buriola and A. Weiermann, arXiv 2511.11196v2, Definitions 1.1 to 1.6 and Theorem 1.1, inside a model of RCA₀.

* `QO 𝔐`: a quasi-order of the model, a set `D` with a relation `L`, both sets of the model. `Wqo Q`: each sequence of the model in `D` has i < j with q_i ≤ q_j.
* A tree q[t₁,…,t_m] has the code `cons q ts`, `ts` the list of the subtrees. `Kt D n t`: t is a tree with labels in D and at most n subtrees at each node (`kt_cons`, `fo_iff`).
* `Kem Q e s t`: the embedding. For e = 0 it is the relation of Definition 1.5 (**`kem_printed`**: the three clauses, the third with increasing indices). For e ≠ 0 a tree p[] is also embedded in q[s₁,…,s_m], m ≥ 1, if p ≤ q
  (`kem_remark`); the printed relation has this only through a subtree. `kem_mono`: the printed relation is contained in the other one; `kem_one`: they agree if all labels are comparable.
  `kem_refl`, `kem_trans`: both are quasi-orders on the trees.
* `KTl 𝔐 e n`: if Q is wqo, so are the trees with labels in Q and branching degree at most n. `KTl 𝔐 0 n` is KT_ℓ(n) of the paper.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Kru

/-! ### Tools -/

/-- Induction on the sum of two numbers. -/
theorem sum2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (s : ∀ x y, (∀ x' y', x' + y' < x + y → R x' y') → R x y) (x y : 𝔐.N) : R x y := by
  refine strong3 (R := fun k x y => x + y = k → R x y) (by rdd [h.ap2]) ?_ (x + y) x y rfl
  rintro k ih x y rfl
  exact s x y fun x' y' l => ih _ l x' y' rfl

theorem one_le {x : 𝔐.N} (h : x ≠ 0) : cons (hd x) 0 ≤ x := (cons_mono le_rfl _root_.zero_le).trans (cons_hd_tl_le h)

theorem drp_facts (l i : 𝔐.N) : (drp l i = 0 ↔ leng l ≤ i) ∧ (i < leng l → hd (drp l i) = nth l i ∧ tl (drp l i) = drp l (i + 1)) := by
  refine strong2 (R := fun l i => (drp l i = 0 ↔ leng l ≤ i) ∧ (i < leng l → hd (drp l i) = nth l i ∧ tl (drp l i) = drp l (i + 1)))
    (by rdd [fn_drp.app2, fn_leng.app1, fn_nth.app2, Fn.hd, Fn.tl]) (fun l ih i => ?_) l i
  by_cases h : l = 0
  · subst h; simp
  · rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [drp_zero, leng_ne h]; exact iff_of_false h fun k => absurd ((lt_succ_le _ _).mpr k) (not_lt.mpr (add_le_add_left _root_.zero_le 1))
      · rw [drp_zero, nth_def, if_neg h, if_pos rfl]
      · rw [drp_zero, drp_ne h, drp_zero]
    · rw [drp_ne h, nth_ne h, leng_ne h, drp_ne h, add_le_add_iff_right, add_lt_add_iff_right]
      exact ih _ (tl_lt h) i

/-! ### Quasi-orders and trees -/

/-- A quasi-order of the model (Definition 1.1). -/
structure QO (𝔐 : Model.{u}) [RCA0 𝔐] where
  D : Set 𝔐.N
  L : Set 𝔐.N
  memD : D ∈ 𝔐.sets
  memL : L ∈ 𝔐.sets
  refl : ∀ x, x ∈ D → Less L x x
  trans : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → Less L x y → Less L y z → Less L x z

/-- Definition 1.2: each infinite sequence is good. -/
def Wqo (Q : QO 𝔐) : Prop := GoodPairs Q.D (Less Q.L)

open Classical in
theorem fo_ex (D : Set 𝔐.N) (n : 𝔐.N) : ∃ T : 𝔐.N → Prop, (D ∈ 𝔐.sets → Sig0 𝔐 fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ (D ∈ 𝔐.sets →
    ∀ x, T x ↔ x = 0 ∨ (x = cons (cons (hd (hd x)) (tl (hd x))) (tl x) ∧ hd (hd x) ∈ D ∧ leng (tl (hd x)) ≤ n ∧ T (tl (hd x)) ∧ T (tl x))) := by
  by_cases hD : D ∈ 𝔐.sets
  swap; · exact ⟨fun _ => True, fun h => absurd h hD, fun h => absurd h hD⟩
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun x s => if x = 0 ∨ (x = cons (cons (hd (hd x)) (tl (hd x))) (tl x) ∧ hd (hd x) ∈ D ∧ leng (tl (hd x)) ≤ n ∧ ent s (tl (hd x)) = 1 ∧ ent s (tl x) = 1) then 1 else 0)
    (by tdd [fn_leng.app1])
  refine ⟨fun x => F x = 1, fun _ => by rdd [hF.app1], fun _ x => ?_⟩
  have key : F x = 1 ↔ x = 0 ∨ (x = cons (cons (hd (hd x)) (tl (hd x))) (tl x) ∧ hd (hd x) ∈ D ∧ leng (tl (hd x)) ≤ n ∧ ent (mkS x F) (tl (hd x)) = 1 ∧ ent (mkS x F) (tl x) = 1) := by
    conv_lhs => rw [e]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h.symm)) h
  beta_reduce; rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : x ≠ 0 := by rw [h]; exact cons_ne _ _
  rw [(mkS_spec hF x).2.2 _ ((tl_le _).trans_lt (hd_lt h0)), (mkS_spec hF x).2.2 _ (tl_lt h0)]

/-- Lists of trees with labels in D and at most n subtrees at each node. -/
def Fo (D : Set 𝔐.N) (n x : 𝔐.N) : Prop := (fo_ex D n).choose x
/-- **Trees with labels in D and branching degree at most n** (Definitions 1.3 and 1.6). -/
def Kt (D : Set 𝔐.N) (n t : 𝔐.N) : Prop := t = cons (hd t) (tl t) ∧ hd t ∈ D ∧ leng (tl t) ≤ n ∧ Fo D n (tl t)

section
variable {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets) {n : 𝔐.N}
include hD
theorem sig_fo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fo D n (v 0) := (fo_ex D n).choose_spec.1 hD
theorem fo_iff' {x : 𝔐.N} : Fo D n x ↔ x = 0 ∨ (x = cons (cons (hd (hd x)) (tl (hd x))) (tl x) ∧ hd (hd x) ∈ D ∧ leng (tl (hd x)) ≤ n ∧ Fo D n (tl (hd x)) ∧ Fo D n (tl x)) := (fo_ex D n).choose_spec.2 hD x
theorem sig_kt : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kt D n (v 0) := by unfold Kt; tdd [(sig_fo hD).ap1, fn_leng.app1]
theorem fo_nil : Fo D n 0 := (fo_iff' hD).mpr (.inl rfl)
theorem fo_cons {t ts : 𝔐.N} : Fo D n (cons t ts) ↔ Kt D n t ∧ Fo D n ts := by
  rw [fo_iff' hD, Kt]
  simp only [cons_ne, false_or, hd_cons, tl_cons, cons_inj, and_true]
  tauto
omit hD in
theorem kt_cons {q ts : 𝔐.N} : Kt D n (cons q ts) ↔ q ∈ D ∧ leng ts ≤ n ∧ Fo D n ts := by rw [Kt]; simp
/-- A list of trees: a list whose entries are trees. -/
theorem fo_iff (x : 𝔐.N) : Fo D n x ↔ Ls x ∧ ∀ i, i < leng x → Kt D n (nth x i) := by
  refine strong1 (R := fun x => Fo D n x ↔ Ls x ∧ ∀ i, i < leng x → Kt D n (nth x i)) (by rdd [(sig_fo hD).ap1, sig_ls.ap1, (sig_kt hD).ap1, fn_leng.app1, fn_nth.app2]) (fun x ih => ?_) x
  by_cases c : x = cons (hd x) (tl x)
  · have h0 : x ≠ 0 := by rw [c]; exact cons_ne _ _
    have ih1 := ih _ (tl_lt h0)
    clear ih
    generalize hd x = t, tl x = ts at c ih1
    subst c
    rw [fo_cons hD, ls_cons, ih1, leng_cons]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨b, fun i hi => ?_⟩
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · rwa [nth_zero]
      · rw [nth_succ]; exact c i (add_lt_add_iff_right 1 |>.mp hi)
    · rintro ⟨b, c⟩
      refine ⟨by simpa using c 0 ((lt_succ_le _ _).mpr _root_.zero_le), b, fun i hi => ?_⟩
      have := c (i + 1) (add_lt_add_left hi 1); rwa [nth_succ] at this
  · by_cases h0 : x = 0
    · subst h0; exact iff_of_true (fo_nil hD) ⟨ls_nil, fun i hi => absurd (leng_nil (𝔐 := 𝔐) ▸ hi) (not_lt_zero _)⟩
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · rcases (fo_iff' hD).mp h with h | ⟨h, -⟩
        · exact h0 h
        · exact c (by conv_lhs => rw [h]
                      rw [cons_inj]; exact ⟨by conv_rhs => rw [h, hd_cons], rfl⟩)
      · rcases ls_iff.mp h.1 with h | ⟨h, -⟩
        · exact h0 h
        · exact c h
end

/-! ### The embedding -/

open Classical in
theorem fe_ex (Q : QO 𝔐) (e : 𝔐.N) : ∃ E : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧
    ∀ x y, E x y ↔ x = 0 ∨ (x ≠ 0 ∧ y ≠ 0 ∧ (E x (tl y) ∨ ((E (cons (hd x) 0) (tl (hd y)) ∨ (Less Q.L (hd (hd x)) (hd (hd y)) ∧ (tl (hd x) = 0 → tl (hd y) = 0 ∨ e ≠ 0) ∧ E (tl (hd x)) (tl (hd y)))) ∧ E (tl x) (tl y)))) := by
  obtain ⟨F, hF, r⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y s => if x = 0 ∨ (x ≠ 0 ∧ y ≠ 0 ∧ (ent s (pair x (tl y)) = 1 ∨ ((ent s (pair (cons (hd x) 0) (tl (hd y))) = 1 ∨
      (pair (hd (hd x)) (hd (hd y)) ∈ Q.L ∧ (tl (hd x) = 0 → tl (hd y) = 0 ∨ e ≠ 0) ∧ ent s (pair (tl (hd x)) (tl (hd y))) = 1)) ∧ ent s (pair (tl x) (tl y)) = 1))) then 1 else 0)
    (by have := Q.memL; simp only [ne_eq]; tdd)
  refine ⟨fun x y => F x y = 1, by rdd [hF.app2], fun x y => ?_⟩
  obtain ⟨s, hs, val⟩ := r x y
  beta_reduce
  have key : F x y = 1 ↔ x = 0 ∨ (x ≠ 0 ∧ y ≠ 0 ∧ (ent s (pair x (tl y)) = 1 ∨ ((ent s (pair (cons (hd x) 0) (tl (hd y))) = 1 ∨
      (pair (hd (hd x)) (hd (hd y)) ∈ Q.L ∧ (tl (hd x) = 0 → tl (hd y) = 0 ∨ e ≠ 0) ∧ ent s (pair (tl (hd x)) (tl (hd y))) = 1)) ∧ ent s (pair (tl x) (tl y)) = 1))) := by
    conv_lhs => rw [hs]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h.symm)) h
  rw [key]
  refine or_congr_right (and_congr_right fun x0 => and_congr_right fun y0 => ?_)
  have hy : tl (hd y) < y := (tl_le _).trans_lt (hd_lt y0)
  rw [val _ _ (add_lt_add_right (tl_lt y0) x), val _ _ (add_lt_add_of_le_of_lt (one_le x0) hy), val _ _ (add_lt_add ((tl_le _).trans_lt (hd_lt x0)) hy), val _ _ (add_lt_add (tl_lt x0) (tl_lt y0))]
  rfl

/-- The embedding of lists of trees: the entries of the first one go, in order, into different entries of the second one (`fe_index`). -/
def Fe (Q : QO 𝔐) (e x y : 𝔐.N) : Prop := (fe_ex Q e).choose x y
/-- **The embedding of trees.** -/
def Kem (Q : QO 𝔐) (e s t : 𝔐.N) : Prop := Fe Q e (cons s 0) (tl t) ∨ (Less Q.L (hd s) (hd t) ∧ (tl s = 0 → tl t = 0 ∨ e ≠ 0) ∧ Fe Q e (tl s) (tl t))

section
variable {Q : QO 𝔐} {e : 𝔐.N}
theorem sig_fe : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Fe Q e (v 0) (v 1) := (fe_ex Q e).choose_spec.1
theorem sig_kem : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Kem Q e (v 0) (v 1) := by have := Q.memL; unfold Kem Less; simp only [ne_eq]; tdd [sig_fe.ap2]
theorem fe_iff {x y : 𝔐.N} : Fe Q e x y ↔ x = 0 ∨ (x ≠ 0 ∧ y ≠ 0 ∧ (Fe Q e x (tl y) ∨ (Kem Q e (hd x) (hd y) ∧ Fe Q e (tl x) (tl y)))) := (fe_ex Q e).choose_spec.2 x y
@[simp] theorem fe_nil {y : 𝔐.N} : Fe Q e 0 y := fe_iff.mpr (.inl rfl)
@[simp] theorem fe_zero {x : 𝔐.N} : Fe Q e x 0 ↔ x = 0 := by rw [fe_iff]; simp
theorem fe_ne {x y : 𝔐.N} (h : x ≠ 0) (k : y ≠ 0) : Fe Q e x y ↔ Fe Q e x (tl y) ∨ (Kem Q e (hd x) (hd y) ∧ Fe Q e (tl x) (tl y)) := by
  conv_lhs => rw [fe_iff]
  simp [h, k]
@[simp] theorem fe_cons {s ss t ts : 𝔐.N} : Fe Q e (cons s ss) (cons t ts) ↔ Fe Q e (cons s ss) ts ∨ (Kem Q e s t ∧ Fe Q e ss ts) := by
  rw [fe_ne (cons_ne _ _) (cons_ne _ _)]; simp
theorem kem_cons {p ss q ts : 𝔐.N} : Kem Q e (cons p ss) (cons q ts) ↔ Fe Q e (cons (cons p ss) 0) ts ∨ (Less Q.L p q ∧ (ss = 0 → ts = 0 ∨ e ≠ 0) ∧ Fe Q e ss ts) := by rw [Kem]; simp

/-- One tree goes into a list iff it goes into an entry. -/
theorem fe_one (s y : 𝔐.N) : Fe Q e (cons s 0) y ↔ ∃ i, i < leng y ∧ Kem Q e s (nth y i) := by
  refine strong1 (R := fun y => Fe Q e (cons s 0) y ↔ ∃ i, i < leng y ∧ Kem Q e s (nth y i)) (by tdd [sig_fe.ap2, sig_kem.ap2, fn_leng.app1, fn_nth.app2]) (fun y ih => ?_) y
  by_cases h : y = 0
  · subst h; simp
  · rw [fe_ne (cons_ne _ _) h, ih _ (tl_lt h), leng_ne h, hd_cons, tl_cons]
    constructor
    · rintro (⟨i, hi, k⟩ | ⟨k, -⟩)
      · exact ⟨i + 1, add_lt_add_left hi 1, by rwa [nth_ne h]⟩
      · exact ⟨0, (lt_succ_le _ _).mpr _root_.zero_le, by rwa [nth_def, if_neg h, if_pos rfl]⟩
    · rintro ⟨i, hi, k⟩
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · rw [nth_def, if_neg h, if_pos rfl] at k; exact .inr ⟨k, fe_nil⟩
      · rw [nth_ne h] at k; exact .inl ⟨i, (add_lt_add_iff_right 1).mp hi, k⟩

/-- **The embedding of lists, with increasing indices**: f codes i₀ < i₁ < … below the length of y with x_k embedded in y_(i_k). -/
theorem fe_index (x y : 𝔐.N) : Fe Q e x y ↔ ∃ f, (∀ k, k < leng x → ent f k < leng y ∧ Kem Q e (nth x k) (nth y (ent f k))) ∧ ∀ k, k < leng x → ∀ i, i < k → ent f i < ent f k := by
  constructor
  · intro h
    have step : ∀ m, ∃ p, m ≤ leng y → fst p ≤ leng x ∧ Fe Q e (drp x (fst p)) (drp y m) ∧ (∀ k, k < fst p → ent (snd p) k < m ∧ Kem Q e (nth x k) (nth y (ent (snd p) k))) ∧
        ∀ k, k < fst p → ∀ i, i < k → ent (snd p) i < ent (snd p) k := by
      refine induction _ (Sig1.mk (R := fun v p => v 0 ≤ leng y → fst p ≤ leng x ∧ Fe Q e (drp x (fst p)) (drp y (v 0)) ∧ (∀ k, k < fst p → ent (snd p) k < v 0 ∧ Kem Q e (nth x k) (nth y (ent (snd p) k))) ∧
        ∀ k, k < fst p → ∀ i, i < k → ent (snd p) i < ent (snd p) k) (by rdd [sig_fe.ap2, sig_kem.ap2, fn_drp.app2, fn_nth.app2, fn_leng.app1])) ?_ ?_
      · refine ⟨pair 0 0, fun _ => ?_⟩
        rw [fst_pair, drp_zero, drp_zero]
        exact ⟨_root_.zero_le, h, fun k hk => absurd hk (not_lt_zero _), fun k hk => absurd hk (not_lt_zero _)⟩
      · rintro m ⟨p, hp⟩
        by_cases l : m + 1 ≤ leng y
        swap; · exact ⟨0, fun h => absurd h l⟩
        have ml : m < leng y := (succ_le _ _).mp l
        obtain ⟨a, b, c, d⟩ := hp ml.le
        have up {k : 𝔐.N} (hk : k < m) : k < m + 1 := hk.trans (lt_succ_self _)
        have y0 : drp y m ≠ 0 := fun h => absurd ((drp_facts y m).1.mp h) (not_le.mpr ml)
        obtain ⟨y1, y2⟩ := (drp_facts y m).2 ml
        by_cases x0 : drp x (fst p) = 0
        · exact ⟨p, fun _ => ⟨a, by rw [x0]; exact fe_nil, fun k hk => ⟨up (c k hk).1, (c k hk).2⟩, d⟩⟩
        have xl : fst p < leng x := not_le.mp fun h => x0 ((drp_facts x _).1.mpr h)
        obtain ⟨x1, x2⟩ := (drp_facts x _).2 xl
        rw [fe_ne x0 y0, x1, x2, y1, y2] at b
        rcases b with b | ⟨b, b'⟩
        · exact ⟨p, fun _ => ⟨a, b, fun k hk => ⟨up (c k hk).1, (c k hk).2⟩, d⟩⟩
        · obtain ⟨g, -, g1, g2⟩ := snoc (snd p) (fst p) m
          refine ⟨pair (fst p + 1) g, fun _ => ?_⟩
          rw [fst_pair, snd_pair]
          refine ⟨(succ_le _ _).mpr xl, b', fun k hk => ?_, fun k hk i hi => ?_⟩
          · rcases (lt_succ _ _).mp hk with hk | rfl
            · rw [g2 k hk]; exact ⟨up (c k hk).1, (c k hk).2⟩
            · rw [g1]; exact ⟨lt_succ_self _, b⟩
          · rcases (lt_succ _ _).mp hk with hk | rfl
            · rw [g2 k hk, g2 i (hi.trans hk)]; exact d k hk i hi
            · rw [g1, g2 i hi]; exact (c i hi).1
    obtain ⟨p, hp⟩ := step (leng y)
    obtain ⟨a, b, c, d⟩ := hp le_rfl
    rw [(drp_facts y _).1.mpr le_rfl, fe_zero, (drp_facts x _).1] at b
    have e : fst p = leng x := le_antisymm a b
    exact ⟨snd p, e ▸ c, e ▸ d⟩
  · rintro ⟨f, h, inc⟩
    have key : ∀ d j m, m + d = leng y → (∀ i, i < leng x → j ≤ i → m ≤ ent f i) → Fe Q e (drp x j) (drp y m) := by
      refine strong3 (R := fun d j m => m + d = leng y → (∀ i, i < leng x → j ≤ i → m ≤ ent f i) → Fe Q e (drp x j) (drp y m)) (by rdd [sig_fe.ap2, fn_drp.app2, fn_leng.app1]) ?_
      intro d ih j m hd' low
      by_cases x0 : drp x j = 0
      · rw [x0]; exact fe_nil
      have xl : j < leng x := not_le.mp fun h => x0 ((drp_facts x _).1.mpr h)
      obtain ⟨h1, h2⟩ := h j xl
      have ml : m < leng y := (low j xl le_rfl).trans_lt h1
      have y0 : drp y m ≠ 0 := fun h => absurd ((drp_facts y m).1.mp h) (not_le.mpr ml)
      obtain ⟨y1, y2⟩ := (drp_facts y m).2 ml
      obtain ⟨x1, x2⟩ := (drp_facts x _).2 xl
      rcases zero_or_succ d with rfl | ⟨d, rfl⟩
      · rw [RCA0.add_zero] at hd'; exact absurd hd' ml.ne
      have hd2 : m + 1 + d = leng y := by rw [← hd']; ring
      rw [fe_ne x0 y0, x1, x2, y1, y2]
      rcases (low j xl le_rfl).lt_or_eq with c | c
      · refine .inl (ih d (lt_succ_self d) j (m + 1) hd2 fun i hi ji => (succ_le _ _).mpr (c.trans_le ?_))
        rcases ji.lt_or_eq with k | rfl
        · exact (inc i hi j k).le
        · exact le_rfl
      · refine .inr ⟨by rw [c]; exact h2, ih d (lt_succ_self d) (j + 1) (m + 1) hd2 fun i hi ji => (succ_le _ _).mpr ?_⟩
        rw [c]; exact inc i hi j ((succ_le _ _).mp ji)
    have := key (leng y) 0 0 (zero_add _) fun i _ _ => _root_.zero_le
    rwa [drp_zero, drp_zero] at this

/-- **Definition 1.5 as printed**, for t = p[ss], s = q[ts]: (1) both have no subtrees and p ≤ q; (2) t embeds in a subtree of s; (3) p ≤ q, t has n ≥ 1 subtrees, and there are i₁ < … < i_n with the subtree k of t embedded in the
subtree i_k of s. -/
theorem kem_printed {p ss q ts : 𝔐.N} : Kem Q 0 (cons p ss) (cons q ts) ↔ (ss = 0 ∧ ts = 0 ∧ Less Q.L p q) ∨ (∃ i, i < leng ts ∧ Kem Q 0 (cons p ss) (nth ts i)) ∨
    (ss ≠ 0 ∧ ts ≠ 0 ∧ Less Q.L p q ∧ ∃ f, (∀ k, k < leng ss → ent f k < leng ts ∧ Kem Q 0 (nth ss k) (nth ts (ent f k))) ∧ ∀ k, k < leng ss → ∀ i, i < k → ent f i < ent f k) := by
  rw [kem_cons, fe_one, ← fe_index]
  by_cases h : ss = 0
  · subst h; simp; exact ⟨fun h => h.symm.imp And.symm id, fun h => h.symm.imp id And.symm⟩
  · by_cases k : ts = 0
    · subst k; simp [h]
    · simp [h, k]
/-- The relation of the remark in the paper proof of 23 December: a tree without subtrees compares by its label with every tree. -/
theorem kem_remark (he : e ≠ 0) {p ss q ts : 𝔐.N} : Kem Q e (cons p ss) (cons q ts) ↔ (∃ i, i < leng ts ∧ Kem Q e (cons p ss) (nth ts i)) ∨ (Less Q.L p q ∧ Fe Q e ss ts) := by
  rw [kem_cons, fe_one]; simp [he]

/-- The printed relation is contained in the relation of the remark. -/
theorem fe_mono (x y : 𝔐.N) : Fe Q 0 x y → Fe Q e x y := by
  refine sum2 (R := fun x y => Fe Q 0 x y → Fe Q e x y) (by rdd [sig_fe.ap2]) (fun x y ih h => ?_) x y
  by_cases x0 : x = 0
  · rw [x0]; exact fe_nil
  by_cases y0 : y = 0
  · subst y0; exact absurd (fe_zero.mp h) x0
  have hy : tl (hd y) < y := (tl_le _).trans_lt (hd_lt y0)
  rw [fe_ne x0 y0] at h ⊢
  refine h.imp (ih _ _ (add_lt_add_right (tl_lt y0) x)) fun ⟨h, k⟩ => ⟨?_, ih _ _ (add_lt_add (tl_lt x0) (tl_lt y0)) k⟩
  refine Or.imp (ih _ _ (add_lt_add_of_le_of_lt (one_le x0) hy)) (fun ⟨a, b, c⟩ => ⟨a, fun z => .inl ((b z).resolve_right fun h => h rfl), ih _ _ (add_lt_add ((tl_le _).trans_lt (hd_lt x0)) hy) c⟩) h
theorem kem_mono {s t : 𝔐.N} (h : Kem Q 0 s t) : Kem Q e s t :=
  Or.imp (fe_mono _ _) (fun ⟨a, b, c⟩ => ⟨a, fun z => .inl ((b z).resolve_right fun h => h rfl), fe_mono _ _ c⟩) h

/-- With comparable labels a tree without subtrees goes into each tree, also in the printed relation. -/
theorem leaf_in (T : ∀ p q, p ∈ Q.D → q ∈ Q.D → Less Q.L p q) {n p : 𝔐.N} (hp : p ∈ Q.D) (y : 𝔐.N) : Fo Q.D n y → y ≠ 0 → Fe Q 0 (cons (cons p 0) 0) y := by
  refine strong1 (R := fun y => Fo Q.D n y → y ≠ 0 → Fe Q 0 (cons (cons p 0) 0) y) (by simp only [ne_eq]; rdd [sig_fe.ap2, (sig_fo Q.memD).ap1]) (fun y ih h y0 => ?_) y
  obtain ⟨-, a, -, b, -⟩ := ((fo_iff' Q.memD).mp h).resolve_left y0
  rw [fe_ne (cons_ne _ _) y0, hd_cons, tl_cons]
  refine .inr ⟨?_, fe_nil⟩
  by_cases c : tl (hd y) = 0
  · exact .inr ⟨by rw [hd_cons]; exact T _ _ hp a, fun _ => .inl c, by rw [tl_cons]; exact fe_nil⟩
  · exact .inl (ih _ ((tl_le _).trans_lt (hd_lt y0)) b c)
theorem fe_one_label (T : ∀ p q, p ∈ Q.D → q ∈ Q.D → Less Q.L p q) {n : 𝔐.N} (x y : 𝔐.N) : Fo Q.D n x → Fo Q.D n y → Fe Q e x y → Fe Q 0 x y := by
  refine sum2 (R := fun x y => Fo Q.D n x → Fo Q.D n y → Fe Q e x y → Fe Q 0 x y) (by rdd [sig_fe.ap2, (sig_fo Q.memD).ap1]) (fun x y ih fx fy h => ?_) x y
  by_cases x0 : x = 0
  · rw [x0]; exact fe_nil
  by_cases y0 : y = 0
  · subst y0; exact absurd (fe_zero.mp h) x0
  have hy : tl (hd y) < y := (tl_le _).trans_lt (hd_lt y0)
  obtain ⟨a1, a2, a3, a4, a5⟩ := ((fo_iff' Q.memD).mp fx).resolve_left x0
  obtain ⟨-, b2, -, b4, b5⟩ := ((fo_iff' Q.memD).mp fy).resolve_left y0
  have ex : hd x = cons (hd (hd x)) (tl (hd x)) := by conv_lhs => rw [a1, hd_cons]
  have f1 : Fo Q.D n (cons (hd x) 0) := by rw [ex, fo_cons Q.memD, kt_cons]; exact ⟨⟨a2, a3, a4⟩, fo_nil Q.memD⟩
  rw [fe_ne x0 y0] at h ⊢
  refine h.imp (ih _ _ (add_lt_add_right (tl_lt y0) x) fx b5) fun ⟨h, k⟩ => ⟨?_, ih _ _ (add_lt_add (tl_lt x0) (tl_lt y0)) a5 b5 k⟩
  rcases h with h | ⟨h, -, k⟩
  · exact .inl (ih _ _ (add_lt_add_of_le_of_lt (one_le x0) hy) f1 b4 h)
  · by_cases c : tl (hd x) = 0 ∧ tl (hd y) ≠ 0
    · refine .inl ?_
      rw [ex, c.1]; exact leaf_in T a2 _ b4 c.2
    · exact .inr ⟨h, fun z => .inl (by by_contra w; exact c ⟨z, w⟩), ih _ _ (add_lt_add ((tl_le _).trans_lt (hd_lt x0)) hy) a4 b4 k⟩
/-- **If all labels are comparable, for example if there is only one, the two relations agree on trees.** -/
theorem kem_one (T : ∀ p q, p ∈ Q.D → q ∈ Q.D → Less Q.L p q) {n s t : 𝔐.N} (hs : Kt Q.D n s) (ht : Kt Q.D n t) : Kem Q e s t ↔ Kem Q 0 s t := by
  refine ⟨fun h => ?_, kem_mono⟩
  have := fe_one_label (e := e) T (cons s 0) (cons t 0) ((fo_cons Q.memD).mpr ⟨hs, fo_nil Q.memD⟩) ((fo_cons Q.memD).mpr ⟨ht, fo_nil Q.memD⟩) (fe_cons.mpr (.inr ⟨h, fe_nil⟩))
  rcases fe_cons.mp this with h | h
  · exact absurd (fe_zero.mp h) (cons_ne _ _)
  · exact h.1

/-! ### The embedding is a quasi-order on trees -/

theorem fe_skip {x t ts : 𝔐.N} (h : Fe Q e x ts) : Fe Q e x (cons t ts) := by
  by_cases x0 : x = 0
  · rw [x0]; exact fe_nil
  · rw [fe_ne x0 (cons_ne _ _), tl_cons]; exact .inl h
theorem fe_refl {n : 𝔐.N} (x : 𝔐.N) : Fo Q.D n x → Fe Q e x x := by
  refine strong1 (R := fun x => Fo Q.D n x → Fe Q e x x) (by rdd [sig_fe.ap2, (sig_fo Q.memD).ap1]) (fun x ih h => ?_) x
  by_cases x0 : x = 0
  · rw [x0]; exact fe_nil
  obtain ⟨-, a, -, b, c⟩ := ((fo_iff' Q.memD).mp h).resolve_left x0
  rw [fe_ne x0 x0]
  exact .inr ⟨.inr ⟨Q.refl _ a, fun h => .inl h, ih _ ((tl_le _).trans_lt (hd_lt x0)) b⟩, ih _ (tl_lt x0) c⟩
theorem kem_refl {n t : 𝔐.N} (h : Kt Q.D n t) : Kem Q e t t := .inr ⟨Q.refl _ h.2.1, fun h => .inl h, fe_refl _ h.2.2.2⟩

theorem fe_trans {n : 𝔐.N} (x y z : 𝔐.N) : Fo Q.D n x → Fo Q.D n y → Fo Q.D n z → Fe Q e x y → Fe Q e y z → Fe Q e x z := by
  have key : ∀ k p z, fst p + snd p + z = k → Fo Q.D n (fst p) → Fo Q.D n (snd p) → Fo Q.D n z → Fe Q e (fst p) (snd p) → Fe Q e (snd p) z → Fe Q e (fst p) z := by
    refine strong3 (R := fun k p z => fst p + snd p + z = k → Fo Q.D n (fst p) → Fo Q.D n (snd p) → Fo Q.D n z → Fe Q e (fst p) (snd p) → Fe Q e (snd p) z → Fe Q e (fst p) z)
      (by rdd [sig_fe.ap2, (sig_fo Q.memD).ap1]) ?_
    rintro k IH p z rfl
    generalize fst p = x, snd p = y at IH ⊢
    have ih (x' y' z') (a : x' ≤ x) (b : y' ≤ y) (c : z' < z) : Fo Q.D n x' → Fo Q.D n y' → Fo Q.D n z' → Fe Q e x' y' → Fe Q e y' z' → Fe Q e x' z' := by
      have := IH _ (add_lt_add_of_le_of_lt (add_le_add a b) c) (pair x' y') z' (by rw [fst_pair, snd_pair])
      rwa [fst_pair, snd_pair] at this
    intro fx fy fz h k
    by_cases x0 : x = 0
    · rw [x0]; exact fe_nil
    by_cases y0 : y = 0
    · subst y0; exact absurd (fe_zero.mp h) x0
    by_cases z0 : z = 0
    · subst z0; exact absurd (fe_zero.mp k) y0
    obtain ⟨a1, a2, a3, a4, a5⟩ := ((fo_iff' Q.memD).mp fx).resolve_left x0
    obtain ⟨b1, b2, b3, b4, b5⟩ := ((fo_iff' Q.memD).mp fy).resolve_left y0
    obtain ⟨-, c2, -, c4, c5⟩ := ((fo_iff' Q.memD).mp fz).resolve_left z0
    have f1 : Fo Q.D n (cons (hd x) 0) := by
      rw [show hd x = cons (hd (hd x)) (tl (hd x)) by conv_lhs => rw [a1, hd_cons]]
      rw [fo_cons Q.memD, kt_cons]; exact ⟨⟨a2, a3, a4⟩, fo_nil Q.memD⟩
    have f2 : Fo Q.D n (cons (hd y) 0) := by
      rw [show hd y = cons (hd (hd y)) (tl (hd y)) by conv_lhs => rw [b1, hd_cons]]
      rw [fo_cons Q.memD, kt_cons]; exact ⟨⟨b2, b3, b4⟩, fo_nil Q.memD⟩
    have hz : tl (hd z) < z := (tl_le _).trans_lt (hd_lt z0)
    have hx : tl (hd x) ≤ x := (tl_le _).trans (hd_le x)
    have hy : tl (hd y) ≤ y := (tl_le _).trans (hd_le y)
    rw [fe_ne y0 z0] at k
    rw [fe_ne x0 z0]
    rcases k with k | ⟨k, k'⟩
    · exact .inl (ih x y _ le_rfl le_rfl (tl_lt z0) fx fy c5 h k)
    have h0 := h
    rw [fe_ne x0 y0] at h
    rcases h with h | ⟨h, h'⟩
    · exact .inl (ih x _ _ le_rfl (tl_le y) (tl_lt z0) fx b5 c5 h k')
    refine .inr ⟨?_, ih _ _ _ (tl_le x) (tl_le y) (tl_lt z0) a5 b5 c5 h' k'⟩
    rcases k with k | ⟨k1, k2, k3⟩
    · exact .inl (ih _ _ _ (one_le x0) (one_le y0) hz f1 f2 c4 (fe_cons.mpr (.inr ⟨h, fe_nil⟩)) k)
    · rcases h with h | ⟨h1, h2, h3⟩
      · exact .inl (ih _ _ _ (one_le x0) hy hz f1 b4 c4 h k3)
      · exact .inr ⟨Q.trans _ _ _ a2 b2 c2 h1 k1, fun w => (h2 w).elim k2 .inr, ih _ _ _ hx hy hz a4 b4 c4 h3 k3⟩
  intro a b c d f
  have := key _ (pair x y) z rfl
  rw [fst_pair, snd_pair] at this
  exact this a b c d f
/-- **(T(Q), ≼) is a quasi-order**, as the paper observes after Definition 1.5. -/
theorem kem_trans {n s t u : 𝔐.N} (hs : Kt Q.D n s) (ht : Kt Q.D n t) (hu : Kt Q.D n u) (h : Kem Q e s t) (k : Kem Q e t u) : Kem Q e s u := by
  have f {t : 𝔐.N} (ht : Kt Q.D n t) : Fo Q.D n (cons t 0) := (fo_cons Q.memD).mpr ⟨ht, fo_nil Q.memD⟩
  have := fe_trans _ _ _ (f hs) (f ht) (f hu) (fe_cons.mpr (.inr ⟨h, fe_nil (e := e)⟩)) (fe_cons.mpr (.inr ⟨k, fe_nil⟩))
  rcases fe_cons.mp this with h | h
  · exact absurd (fe_zero.mp h) (cons_ne _ _)
  · exact h.1
end

/-! ### The principle -/

/-- **Kruskal's theorem for branching degree at most n, with labels**: for each quasi-order Q of the model, if Q is wqo, so are the trees with labels in Q. For e = 0 this is KT_ℓ(n) of Theorem 1.1 of the paper. -/
def KTl (𝔐 : Model.{u}) [RCA0 𝔐] (e n : 𝔐.N) : Prop := ∀ Q : QO 𝔐, Wqo Q → GoodPairs {t : 𝔐.N | Kt Q.D n t} (Kem Q e)

/-- The principle for the printed relation gives the principle for the relation of the remark. -/
theorem KTl.remark {n : 𝔐.N} (h : KTl 𝔐 0 n) (e : 𝔐.N) : KTl 𝔐 e n := fun Q w F f d => by
  obtain ⟨i, j, l, k⟩ := h Q w F f d
  exact ⟨i, j, l, kem_mono k⟩

end Kru
end LogicUnity.CrossRepo.WeakBase
