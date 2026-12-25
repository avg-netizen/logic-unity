import LogicUnity.CrossRepo.RoadWeakBaseLinCod
import LogicUnity.CrossRepo.RoadWeakBaseKruStd

/-!
# WEAK BASE: KT_ℓ(3) as one sentence, and RCA₀ derives: KT_ℓ(3) implies KT(Σ) and the well-order

KT_ℓ(3) is Theorem 1.1 of G. Buriola and A. Weiermann, arXiv 2511.11196v2, for branching degree at most 3: if Q is a wqo, so are the trees with labels in Q and at most three subtrees at each node. The formula is written by hand, in the language
with pairing, so that a person can read it. A list is a number: 0 is the empty list, `xcons a l` = ⟨a, l⟩ + 1 the list with the first entry a and the rest l. The tree q[t₁, …, t_m] is `xcons q l`, l the list of the t_i.

* `qoX D L`: L is reflexive and transitive on D. `seqX G P`: G is a function with values in P. `pairX G φ`: there are i < j with φ(G(i), G(j)). `wqoX D L`: each sequence in D has i < j with G(i) ≤ G(j).
* `treesX T D`: the set T satisfies the clauses of "t is a tree with labels in D and at most three subtrees at each node". `embsX E L`: the set E satisfies the clauses of "the trees of the list x go, in order, into different trees of the list y".
* `concX D L`: for all T, E, G: if T and E satisfy these clauses and G is a sequence in T, there are i < j such that the list [G(i)] goes into the list [G(j)], that is, G(i) is embedded in G(j).
* **`ktlX`**: for all D, L: `qoX`, `wqoX` ⟹ `concX`. `ktlSent`: its translation to the pure language 0, 1, +, ·, <, ∈. **`tru_ktlSent`**: in each model of RCA₀ it says `Kru.KTl 𝔐 0 three`, with the printed embedding (e = 0).
  In a model exactly one T satisfies its clauses (`treesX_iff`); each E that satisfies its clauses is the embedding on the lists of trees (`embs_fe`), and one such E exists (`fe_embs`). On other numbers E is not determined.
* `oneSent`: the case of the single label 0, KT(3) of the paper; it says `Kru.Kfin 𝔐 0 three 1` (`tru_oneSent`).
* **`ktl_kt_prv`, `ktl_cod_prv`, `kt_one_prv`**: RCA₀ derives ktlSent → ktSent, ktlSent → codSent, ktSent → oneSent.
* Checks. `ktlSent_nat`, `oneSent_nat`: both are true in ℕ. `allSent` is `ktlSent` without the hypothesis that Q is wqo; RCA₀ refutes it (`allSent_not`): labels are all numbers, only equal ones comparable, and the trees are n[].
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Kru

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {n k : ℕ}

/-- The list with the first entry a and the rest l; also the tree with the label a and the list l of subtrees. -/
def xcons (a l : XTm n) : XTm n := xpair a l + 1

/-- L is reflexive and transitive on D. -/
def qoX (D L : Fin k) : Fml XTm n k :=
  .all (v0 ε D ⟹ xpair v0 v0 ε L) ⋏ .all (.all (.all (v2 ε D ⟹ v1 ε D ⟹ v0 ε D ⟹ xpair v2 v1 ε L ⟹ xpair v1 v0 ε L ⟹ xpair v2 v0 ε L)))
/-- G is a function with values in P. -/
def seqX (G P : Fin k) : Fml XTm n k := funX G ⋏ .all (.all (xpair v1 v0 ε G ⟹ v0 ε P))
/-- There are i < j, x = G(i), y = G(j) with φ(x, y); in φ the variables x, y are `v1`, `v0`. -/
def pairX (G : Fin k) (φ : Fml XTm (n+4) k) : Fml XTm n k := .ex (.ex (.ex (.ex (v3 ≺ v2 ⋏ xpair v3 v1 ε G ⋏ xpair v2 v0 ε G ⋏ φ))))
/-- Each sequence in D has i < j with G(i) ≤ G(j). -/
def wqoX (D L : Fin k) : Fml XTm n k := .allS (seqX X0 D.succ ⟹ pairX X0 (xpair v1 v0 ε L.succ))

/-- t ∈ T ↔ ∃ q ∈ D, t = q[] or t = q[a] or t = q[a, b] or t = q[a, b, c], with a, b, c ∈ T. -/
def treesX (T D : Fin k) : Fml XTm n k :=
  .all (v0 ε T ⟺ .ex (v0 ε D ⋏ (v1 ≐ xcons v0 0 ⋎ .ex (v2 ≐ xcons v1 (xcons v0 0) ⋏ v0 ε T) ⋎ .ex (.ex (v3 ≐ xcons v2 (xcons v1 (xcons v0 0)) ⋏ v1 ε T ⋏ v0 ε T)) ⋎
    .ex (.ex (.ex (v4 ≐ xcons v3 (xcons v2 (xcons v1 (xcons v0 0))) ⋏ v2 ε T ⋏ v1 ε T ⋏ v0 ε T))))))

/-- The empty list goes into each list; a nonempty list does not go into the empty one; and with s = p[k], t = q[l]: the list s, x goes into the list t, y iff s, x goes into y, or x goes into y and s is embedded in t,
that is: [s] goes into l, or p ≤ q, k goes into l, and l is empty if k is. -/
def embsX (E L : Fin k) : Fml XTm n k :=
  .all (xpair 0 v0 ε E) ⋏ .all (.all ∼(xpair (xcons v1 v0) 0 ε E)) ⋏
  .all (.all (.all (.all (.all (.all (xpair (xcons (xcons v5 v4) v3) (xcons (xcons v2 v1) v0) ε E ⟺
    xpair (xcons (xcons v5 v4) v3) v0 ε E ⋎ ((xpair (xcons (xcons v5 v4) 0) v1 ε E ⋎ (xpair v5 v2 ε L ⋏ (v4 ≐ 0 ⟹ v1 ≐ 0) ⋏ xpair v4 v1 ε E)) ⋏ xpair v3 v0 ε E)))))))

/-- Each sequence of trees with labels in D and at most three subtrees at each node has i < j with G(i) embedded in G(j). The sets are T (2), E (1), G (0). -/
def concX (D L : Fin k) : Fml XTm n k :=
  .allS (.allS (.allS (treesX X2 D.succ.succ.succ ⟹ embsX X1 L.succ.succ.succ ⟹ seqX X0 X2 ⟹ pairX X0 (xpair (xcons v1 0) (xcons v0 0) ε X1))))

/-- **KT_ℓ(3).** The sets are D (1), L (0). -/
def ktlX : Fml XTm 0 0 := .allS (.allS (qoX X1 X0 ⟹ wqoX X1 X0 ⟹ concX X1 X0))
/-- The case of one label: D = {0}, and L is equality. -/
def oneX : Fml XTm 0 0 := .allS (.allS (.all (v0 ε X1 ⟺ v0 ≐ 0) ⟹ .all (.all (xpair v1 v0 ε X0 ⟺ v1 ≐ v0)) ⟹ concX X1 X0))
/-- `ktlX` without the hypothesis that Q is wqo. -/
def allX : Fml XTm 0 0 := .allS (.allS (qoX X1 X0 ⟹ concX X1 X0))
end

/-- **KT_ℓ(3) as a sentence of the pure language.** -/
def ktlSent : Sentence := tr ktlX
/-- KT(3), the case of one label, as a sentence of the pure language. -/
def oneSent : Sentence := tr oneX
/-- `ktlSent` without the hypothesis that Q is wqo. -/
def allSent : Sentence := tr allX

/-! ### What the formulas say -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

theorem ev_xcons (a l : XTm n) : ev (xcons a l) v = cons (ev a v) (ev l v) := by simp only [xcons, ev_add, ev_pair, ev_one]; rfl

theorem sat_qoX (D L : Fin k) : Sat (qoX D L) v V ↔ (∀ x, x ∈ (V D).1 → Less (V L).1 x x) ∧ ∀ x y z, x ∈ (V D).1 → y ∈ (V D).1 → z ∈ (V D).1 → Less (V L).1 x y → Less (V L).1 y z → Less (V L).1 x z := by
  simp only [qoX, sat_and, sat_all, sat_imp, sat_mem, ev_pair, v2_eq, v1_eq, ev_up, ev_v0]; rfl

omit [RCA0 𝔐] in
/-- A sequence with a good pair, in the words of the formula and in the words of `GoodPairs`. -/
theorem good_iff {P : Set 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} : GoodPairs P E ↔ ∀ G : 𝔐.sets, (IsFun G.1 ∧ ∀ n x, RCA0.pair n x ∈ G.1 → x ∈ P) → ∃ i j x y, i < j ∧ RCA0.pair i x ∈ G.1 ∧ RCA0.pair j y ∈ G.1 ∧ E x y := by
  constructor
  · rintro h G ⟨g, k⟩
    obtain ⟨i, j, l, e⟩ := h G.1 g fun n => k n _ (g.pair_val n)
    exact ⟨i, j, _, _, l, g.pair_val i, g.pair_val j, e⟩
  · intro h G g k
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h ⟨G, g.mem⟩ ⟨g, fun n x m => by have := k n; rwa [g.val_eq.mpr m] at this⟩
    exact ⟨i, j, l, by rwa [g.val_eq.mpr a, g.val_eq.mpr b]⟩

theorem sat_seqX (G P : Fin k) : Sat (seqX G P) v V ↔ IsFun (V G).1 ∧ ∀ n x, RCA0.pair n x ∈ (V G).1 → x ∈ (V P).1 := by
  simp only [seqX, sat_and, sat_funX, sat_all, sat_imp, sat_mem, ev_pair, v1_eq, ev_up, ev_v0]

theorem sat_wqoX (D L : Fin k) : Sat (wqoX D L) v V ↔ GoodPairs (V D).1 (Less (V L).1) := by
  rw [good_iff]
  simp only [wqoX, pairX, sat_allS, sat_imp, sat_seqX, sat_ex, sat_and, sat_lt, sat_mem, ev_pair, v3_eq, v2_eq, v1_eq, ev_up, ev_v0, X0, Fin.cons_zero, Fin.cons_succ]; rfl

/-! ### The trees -/

theorem lt_hd (a l : 𝔐.N) : a < cons a l := by simpa using hd_lt (cons_ne a l)
theorem lt_tl (a l : 𝔐.N) : l < cons a l := by simpa using tl_lt (cons_ne a l)

/-- The clause of `treesX`. -/
def TreeCl (D : Set 𝔐.N) (R : 𝔐.N → Prop) (t : 𝔐.N) : Prop :=
  ∃ q, q ∈ D ∧ (t = cons q 0 ∨ (∃ a, t = cons q (cons a 0) ∧ R a) ∨ (∃ a b, t = cons q (cons a (cons b 0)) ∧ R a ∧ R b) ∨ ∃ a b c, t = cons q (cons a (cons b (cons c 0))) ∧ R a ∧ R b ∧ R c)
theorem tree_cl {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets) (t : 𝔐.N) : Kt D three t ↔ TreeCl D (Kt D three) t := by
  constructor
  · exact kt_cases hD
  · have l1 : (1 : 𝔐.N) ≤ three := (lt_succ_self _).le.trans (lt_succ_self _).le
    have l2 : (1 + 1 : 𝔐.N) ≤ three := (lt_succ_self _).le
    rintro ⟨q, hq, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩
    · exact kt_cons.mpr ⟨hq, by rw [leng_nil]; exact _root_.zero_le, fo_nil hD⟩
    · exact kt_cons.mpr ⟨hq, by simpa using l1, (fo_cons hD).mpr ⟨ha, fo_nil hD⟩⟩
    · exact kt_cons.mpr ⟨hq, by simpa using l2, (fo_cons hD).mpr ⟨ha, (fo_cons hD).mpr ⟨hb, fo_nil hD⟩⟩⟩
    · exact kt_cons.mpr ⟨hq, (leng_three a b c).le, (fo_cons hD).mpr ⟨ha, (fo_cons hD).mpr ⟨hb, (fo_cons hD).mpr ⟨hc, fo_nil hD⟩⟩⟩⟩
theorem treeCl_congr {D : Set 𝔐.N} {R R' : 𝔐.N → Prop} {t : 𝔐.N} (h : ∀ x, x < t → (R x ↔ R' x)) : TreeCl D R t ↔ TreeCl D R' t := by
  refine exists_congr fun q => and_congr_right fun _ => or_congr_right (or_congr (exists_congr fun a => and_congr_right ?_) (or_congr (exists_congr fun a => exists_congr fun b => and_congr_right ?_)
    (exists_congr fun a => exists_congr fun b => exists_congr fun c => and_congr_right ?_))) <;> rintro rfl
  · rw [h a ((lt_hd _ _).trans (lt_tl _ _))]
  · rw [h a ((lt_hd _ _).trans (lt_tl _ _)), h b (((lt_hd _ _).trans (lt_tl _ _)).trans (lt_tl _ _))]
  · rw [h a ((lt_hd _ _).trans (lt_tl _ _)), h b (((lt_hd _ _).trans (lt_tl _ _)).trans (lt_tl _ _)), h c ((((lt_hd _ _).trans (lt_tl _ _)).trans (lt_tl _ _)).trans (lt_tl _ _))]

/-- **The clauses for trees have exactly one solution.** -/
theorem treesX_iff (T D : Fin k) : Sat (treesX T D) v V ↔ ∀ t, t ∈ (V T).1 ↔ Kt (V D).1 three t := by
  have c : Sat (treesX T D) v V ↔ ∀ t, t ∈ (V T).1 ↔ TreeCl (V D).1 (fun t => t ∈ (V T).1) t := by
    simp only [treesX, sat_all, sat_iff, sat_or, sat_and, sat_ex, sat_eq, sat_mem, ev_xcons, ev_zero, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl
  rw [c]
  have hD := (V D).2
  constructor
  · intro h
    have hT := (V T).2
    refine strong1 (R := fun t => t ∈ (V T).1 ↔ Kt (V D).1 three t) (by rdd [(sig_kt hD).ap1]) fun t ih => ?_
    rw [h, tree_cl hD]; exact treeCl_congr ih
  · intro h t
    rw [h, tree_cl hD]; exact treeCl_congr fun x _ => (h x).symm

/-! ### The embedding -/

/-- The clauses of `embsX`. -/
def EmbsCl (L : Set 𝔐.N) (R : 𝔐.N → 𝔐.N → Prop) : Prop :=
  (∀ y, R 0 y) ∧ (∀ s x, ¬ R (cons s x) 0) ∧ ∀ p k x q l y, R (cons (cons p k) x) (cons (cons q l) y) ↔
    R (cons (cons p k) x) y ∨ ((R (cons (cons p k) 0) l ∨ (Less L p q ∧ (k = 0 → l = 0) ∧ R k l)) ∧ R x y)
theorem sat_embsX (E L : Fin k) : Sat (embsX E L) v V ↔ EmbsCl (V L).1 fun x y => RCA0.pair x y ∈ (V E).1 := by
  simp only [embsX, sat_all, sat_iff, sat_or, sat_and, sat_not, sat_imp, sat_eq, sat_mem, ev_xcons, ev_pair, ev_zero, v5, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl

variable {Q : QO 𝔐} {L : Set 𝔐.N} (hL : ∀ x y, Less L x y ↔ Less Q.L x y)
include hL
/-- The embedding satisfies the clauses. -/
theorem fe_embs : EmbsCl L (Fe Q 0) :=
  ⟨fun _ => fe_nil, fun s x h => cons_ne _ _ (fe_zero.mp h), fun p k x q l y => by rw [fe_cons, kem_cons, hL]; simp⟩
/-- **On lists of trees each solution of the clauses is the embedding.** -/
theorem embs_fe {R : 𝔐.N → 𝔐.N → Prop} (sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (h : EmbsCl L R) {n : 𝔐.N} (x y : 𝔐.N) : Fo Q.D n x → Fo Q.D n y → (R x y ↔ Fe Q 0 x y) := by
  have hD := Q.memD
  refine sum2 (R := fun x y => Fo Q.D n x → Fo Q.D n y → (R x y ↔ Fe Q 0 x y)) (by rdd [sig_fe.ap2, (sig_fo Q.memD).ap1, sR.ap2]) (fun x y ih fx fy => ?_) x y
  rcases (fo_iff' hD).mp fx with rfl | ⟨a, -⟩
  · exact iff_of_true (h.1 y) fe_nil
  rcases (fo_iff' hD).mp fy with rfl | ⟨b, -⟩
  · rw [a]; exact iff_of_false (h.2.1 _ _) fun h => cons_ne _ _ (fe_zero.mp h)
  generalize hd (hd x) = p, tl (hd x) = k, tl x = x' at a
  generalize hd (hd y) = q, tl (hd y) = l, tl y = y' at b
  subst a b
  obtain ⟨s, sx⟩ := (fo_cons hD).mp fx
  obtain ⟨t, ty⟩ := (fo_cons hD).mp fy
  have sk := (kt_cons.mp s).2.2
  have tl' := (kt_cons.mp t).2.2
  have ll : l < cons (cons q l) y' := (lt_tl _ _).trans (lt_hd _ _)
  have kk : k < cons (cons p k) x' := (lt_tl _ _).trans (lt_hd _ _)
  rw [h.2.2, fe_cons, kem_cons, hL, ih _ _ (add_lt_add_right (lt_tl _ _) _) fx ty, ih _ _ (add_lt_add_of_le_of_lt (cons_mono le_rfl _root_.zero_le) ll) ((fo_cons hD).mpr ⟨s, fo_nil hD⟩) tl',
    ih _ _ (add_lt_add kk ll) sk tl', ih _ _ (add_lt_add (lt_tl _ _) (lt_tl _ _)) sx ty]
  simp
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

/-- [s] goes into [t] iff s is embedded in t. -/
theorem fe_single {Q : QO 𝔐} {s t : 𝔐.N} : Fe Q 0 (cons s 0) (cons t 0) ↔ Kem Q 0 s t := by simp

/-- **What `concX` says** about a quasi-order Q that is given by the sets number D and L. -/
theorem sat_concX (D L : Fin k) (Q : QO 𝔐) (hD : (V D).1 = Q.D) (hL : ∀ x y, Less (V L).1 x y ↔ Less Q.L x y) : Sat (concX D L) v V ↔ GoodPairs {t : 𝔐.N | Kt Q.D three t} (Kem Q 0) := by
  have c : Sat (concX D L) v V ↔ ∀ T E G : 𝔐.sets, (∀ t, t ∈ T.1 ↔ Kt Q.D three t) → EmbsCl (V L).1 (fun x y => RCA0.pair x y ∈ E.1) → (IsFun G.1 ∧ ∀ n x, RCA0.pair n x ∈ G.1 → x ∈ T.1) →
      ∃ i j x y, i < j ∧ RCA0.pair i x ∈ G.1 ∧ RCA0.pair j y ∈ G.1 ∧ RCA0.pair (cons x 0) (cons y 0) ∈ E.1 := by
    simp only [concX, pairX, sat_allS, sat_imp, treesX_iff, sat_embsX, sat_seqX, sat_ex, sat_and, sat_lt, sat_mem, ev_xcons, ev_pair, ev_zero, v3_eq, v2_eq, v1_eq, ev_up, ev_v0, X2, X1, X0, Fin.cons_zero, Fin.cons_succ, ← hD]
  rw [c, good_iff]
  constructor
  · intro h G g
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h ⟨_, set0 (sig_kt Q.memD)⟩ ⟨relSet (Fe Q 0), relSet_mem sig_fe⟩ G (fun _ => Iff.rfl) (by simp only [mem_relSet]; exact fe_embs hL) g
    exact ⟨i, j, x, y, l, a, b, fe_single.mp (mem_relSet.mp e)⟩
  · intro h T E G hT hE g
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h G ⟨g.1, fun n x m => (hT x).mp (g.2 n x m)⟩
    have f {n x : 𝔐.N} (m : RCA0.pair n x ∈ G.1) : Fo Q.D three (cons x 0) := (fo_cons Q.memD).mpr ⟨(hT x).mp (g.2 n x m), fo_nil Q.memD⟩
    have sE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => RCA0.pair (v 0) (v 1) ∈ E.1 := by have := E.2; rdd
    exact ⟨i, j, x, y, l, a, b, (embs_fe hL sE hE _ _ (f a) (f b)).mpr (fe_single.mpr e)⟩

/-- **`ktlX` says KT_ℓ(3)**, for the printed embedding. -/
theorem sat_ktlX : Sat ktlX (nil (α := 𝔐.N)) nil ↔ KTl 𝔐 0 three := by
  simp only [ktlX, sat_allS, sat_imp, sat_qoX, sat_wqoX, X1, X0, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro h Q w
    exact (sat_concX _ _ Q rfl fun _ _ => Iff.rfl).mp (h ⟨Q.D, Q.memD⟩ ⟨Q.L, Q.memL⟩ ⟨Q.refl, Q.trans⟩ w)
  · intro h D L q w
    exact (sat_concX _ _ ⟨D.1, L.1, D.2, L.2, q.1, q.2⟩ rfl fun _ _ => Iff.rfl).mpr (h _ w)

theorem sat_allX : Sat allX (nil (α := 𝔐.N)) nil ↔ ∀ Q : QO 𝔐, GoodPairs {t : 𝔐.N | Kt Q.D three t} (Kem Q 0) := by
  simp only [allX, sat_allS, sat_imp, sat_qoX, X1, X0, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro h Q
    exact (sat_concX _ _ Q rfl fun _ _ => Iff.rfl).mp (h ⟨Q.D, Q.memD⟩ ⟨Q.L, Q.memL⟩ ⟨Q.refl, Q.trans⟩)
  · intro h D L q
    exact (sat_concX _ _ ⟨D.1, L.1, D.2, L.2, q.1, q.2⟩ rfl fun _ _ => Iff.rfl).mpr (h _)

theorem lt_one_iff' {x : 𝔐.N} : x < 1 ↔ x = 0 := by
  have := RCA0.lt_succ (𝔐 := 𝔐) x 0
  rw [_root_.zero_add] at this
  rw [this]; exact ⟨fun h => h.resolve_left (RCA0.not_lt_zero x), .inr⟩
theorem sat_oneX : Sat oneX (nil (α := 𝔐.N)) nil ↔ Kfin 𝔐 0 three 1 := by
  simp only [oneX, sat_allS, sat_imp, sat_all, sat_iff, sat_mem, sat_eq, ev_pair, ev_zero, v1_eq, ev_up, ev_v0, X1, X0, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro h
    exact (sat_concX _ _ (anti 1) rfl fun _ _ => Iff.rfl).mp (h ⟨_, (anti 1).memD⟩ ⟨_, (anti 1).memL⟩ (fun _ => mem_anti.trans lt_one_iff') fun _ _ => less_anti (c := 1))
  · intro h D L hD hL
    refine (sat_concX _ _ (anti 1) ?_ ?_).mpr h
    · exact Set.ext fun x => (hD x).trans (mem_anti.trans lt_one_iff').symm
    · exact fun x y => (hL x y).trans less_anti.symm
end

/-- **KT_ℓ(3)**, by the formula `ktlX`. -/
def dKtl : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => KTl 𝔐 0 three := .ofX ktlX fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_ktlX
/-- The case of one label, by the formula `oneX`. -/
def dOne : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Kfin 𝔐 0 three 1 := .ofX oneX fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_oneX
def dAll : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ Q : QO 𝔐, GoodPairs {t : 𝔐.N | Kt Q.D three t} (Kem Q 0) := .ofX allX fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_allX

/-- **What `ktlSent` says in a model of RCA₀**: KT_ℓ(3), for all quasi-orders that are sets of the model. -/
theorem tru_ktlSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktlSent ↔ KTl 𝔐 0 three := dKtl.tru_iff 𝔐
/-- What `oneSent` says in a model of RCA₀. -/
theorem tru_oneSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 oneSent ↔ Kfin 𝔐 0 three 1 := dOne.tru_iff 𝔐
/-- What `allSent` says in a model of RCA₀. -/
theorem tru_allSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 allSent ↔ ∀ Q : QO 𝔐, GoodPairs {t : 𝔐.N | Kt Q.D three t} (Kem Q 0) := dAll.tru_iff 𝔐

/-! ### Derivations in RCA₀ -/

/-- **RCA₀ derives: KT_ℓ(3) implies KT(Σ).** -/
theorem ktl_kt_prv : Prv RCA (ktlSent ⟹ ktSent) := prv_imp dKtl dKt fun 𝔐 _ => kt_of_ktl
/-- **RCA₀ derives: KT_ℓ(3) implies that the canonical codes are a well-order.** -/
theorem ktl_cod_prv : Prv RCA (ktlSent ⟹ codSent) := prv_imp dKtl dWO fun 𝔐 _ => wo_of_ktl
/-- **RCA₀ derives: KT(Σ) implies the case of one label.** -/
theorem kt_one_prv : Prv RCA (ktSent ⟹ oneSent) := prv_imp dKt dOne fun 𝔐 _ h => one_of_kt h 0

/-! ### Checks -/

/-- `ktlSent` is true in ℕ. -/
theorem ktlSent_nat : Tru standard ktlSent := (tru_ktlSent standard).mpr (ktl_nat 0 three)
/-- `oneSent` is true in ℕ. -/
theorem oneSent_nat : Tru standard oneSent := (tru_oneSent standard).mpr ((ktl_nat 0 three).fin 1)

/-- All numbers, only equal ones comparable. -/
def eqQ (𝔐 : Model.{0}) [RCA0 𝔐] : QO 𝔐 where
  D := {x | x = x}
  L := relSet fun x y => x = y
  memD := set0 (P := fun x => x = x) (by rdd)
  memL := relSet_mem (by rdd)
  refl _ _ := mem_relSet.mpr rfl
  trans _ _ _ _ _ _ h k := mem_relSet.mpr ((mem_relSet.mp h).trans (mem_relSet.mp k))
/-- **Without the hypothesis that Q is wqo the sentence is refuted in RCA₀.** -/
theorem allSent_not : Prv RCA (∼allSent) := dAll.not.prv fun 𝔐 _ h => by
  obtain ⟨H, f, e⟩ := fn_isFun (𝔐 := 𝔐) (g := fun x => cons x 0) (by rdd)
  obtain ⟨i, j, l, k⟩ := h (eqQ 𝔐) H f fun n => by rw [e]; exact kt_cons.mpr ⟨rfl, by rw [leng_nil]; exact _root_.zero_le, fo_nil (eqQ 𝔐).memD⟩
  rw [e, e, kem_cons] at k
  rcases k with k | ⟨k, -⟩
  · exact cons_ne _ _ (fe_zero.mp k)
  · exact l.ne (mem_relSet.mp k)

end LogicUnity.CrossRepo.WeakBase.Uni
