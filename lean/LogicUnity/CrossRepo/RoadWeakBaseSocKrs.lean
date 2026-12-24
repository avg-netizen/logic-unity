import LogicUnity.CrossRepo.RoadWeakBaseKrsSent
import LogicUnity.CrossRepo.RoadWeakBaseSocKru

/-!
# WEAK BASE: the two forms of KT_ℓ(3) as sentences, and RCA₀ derives that they are equivalent

`ktlSent` (`RoadWeakBaseKrsSent`) is KT_ℓ(3) with the printed embedding: a tree without subtrees goes by its root only to a tree without subtrees. `ktlYSent` is the same sentence without this clause.
* `tru_ktlYSent`: it says `KTl 𝔐 1 three`. **`ktl_remark_prv : Prv RCA (ktlYSent ⟺ ktlSent)`** (`ktl_iff`).
The formulas and the proofs of what they say are those of `RoadWeakBaseKrsSent` with this one clause left out.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Kru

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {n k : ℕ}

/-- As `embsY`, without the clause "l is empty if k is": a tree without subtrees may go by its root to a tree with subtrees. -/
def embsY (E L : Fin k) : Fml XTm n k :=
  .all (xpair 0 v0 ε E) ⋏ .all (.all ∼(xpair (xcons v1 v0) 0 ε E)) ⋏
  .all (.all (.all (.all (.all (.all (xpair (xcons (xcons v5 v4) v3) (xcons (xcons v2 v1) v0) ε E ⟺
    xpair (xcons (xcons v5 v4) v3) v0 ε E ⋎ ((xpair (xcons (xcons v5 v4) 0) v1 ε E ⋎ (xpair v5 v2 ε L ⋏ xpair v4 v1 ε E)) ⋏ xpair v3 v0 ε E)))))))

/-- As `concY`, with `embsY`. -/
def concY (D L : Fin k) : Fml XTm n k :=
  .allS (.allS (.allS (treesX X2 D.succ.succ.succ ⟹ embsY X1 L.succ.succ.succ ⟹ seqX X0 X2 ⟹ pairX X0 (xpair (xcons v1 0) (xcons v0 0) ε X1))))

/-- KT_ℓ(3) for the weaker embedding. -/
def ktlY : Fml XTm 0 0 := .allS (.allS (qoX X1 X0 ⟹ wqoX X1 X0 ⟹ concY X1 X0))
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

theorem n1 : (1 : 𝔐.N) ≠ 0 := by simpa using RCA0.succ_ne_zero (0 : 𝔐.N)

/-- The clauses of `embsY`. -/
def EmbsClY (L : Set 𝔐.N) (R : 𝔐.N → 𝔐.N → Prop) : Prop :=
  (∀ y, R 0 y) ∧ (∀ s x, ¬ R (cons s x) 0) ∧ ∀ p k x q l y, R (cons (cons p k) x) (cons (cons q l) y) ↔
    R (cons (cons p k) x) y ∨ ((R (cons (cons p k) 0) l ∨ (Less L p q ∧ R k l)) ∧ R x y)
theorem sat_embsY (E L : Fin k) : Sat (embsY E L) v V ↔ EmbsClY (V L).1 fun x y => RCA0.pair x y ∈ (V E).1 := by
  simp only [embsY, sat_all, sat_iff, sat_or, sat_and, sat_not, sat_mem, ev_xcons, ev_pair, ev_zero, v5, v4_eq, v3_eq, v2_eq, v1_eq, ev_up, ev_v0]; rfl

variable {Q : QO 𝔐} {L : Set 𝔐.N} (hL : ∀ x y, Less L x y ↔ Less Q.L x y)
include hL
/-- The embedding satisfies the clauses. -/
theorem fe_embsY : EmbsClY L (Fe Q 1) :=
  ⟨fun _ => fe_nil, fun s x h => cons_ne _ _ (fe_zero.mp h), fun p k x q l y => by rw [fe_cons, kem_cons, hL]; simp [n1]⟩
/-- **On lists of trees each solution of the clauses is the embedding.** -/
theorem embs_feY {R : 𝔐.N → 𝔐.N → Prop} (sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (h : EmbsClY L R) {n : 𝔐.N} (x y : 𝔐.N) : Fo Q.D n x → Fo Q.D n y → (R x y ↔ Fe Q 1 x y) := by
  have hD := Q.memD
  refine sum2 (R := fun x y => Fo Q.D n x → Fo Q.D n y → (R x y ↔ Fe Q 1 x y)) (by rdd [sig_fe.ap2, (sig_fo Q.memD).ap1, sR.ap2]) (fun x y ih fx fy => ?_) x y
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
  simp [n1]
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

/-- [s] goes into [t] iff s is embedded in t. -/
theorem fe_singleY {Q : QO 𝔐} {s t : 𝔐.N} : Fe Q 1 (cons s 0) (cons t 0) ↔ Kem Q 1 s t := by simp

/-- **What `concY` says** about a quasi-order Q that is given by the sets number D and L. -/
theorem sat_concY (D L : Fin k) (Q : QO 𝔐) (hD : (V D).1 = Q.D) (hL : ∀ x y, Less (V L).1 x y ↔ Less Q.L x y) : Sat (concY D L) v V ↔ GoodPairs {t : 𝔐.N | Kt Q.D three t} (Kem Q 1) := by
  have c : Sat (concY D L) v V ↔ ∀ T E G : 𝔐.sets, (∀ t, t ∈ T.1 ↔ Kt Q.D three t) → EmbsClY (V L).1 (fun x y => RCA0.pair x y ∈ E.1) → (IsFun G.1 ∧ ∀ n x, RCA0.pair n x ∈ G.1 → x ∈ T.1) →
      ∃ i j x y, i < j ∧ RCA0.pair i x ∈ G.1 ∧ RCA0.pair j y ∈ G.1 ∧ RCA0.pair (cons x 0) (cons y 0) ∈ E.1 := by
    simp only [concY, pairX, sat_allS, sat_imp, treesX_iff, sat_embsY, sat_seqX, sat_ex, sat_and, sat_lt, sat_mem, ev_xcons, ev_pair, ev_zero, v3_eq, v2_eq, v1_eq, ev_up, ev_v0, X2, X1, X0, Fin.cons_zero, Fin.cons_succ, ← hD]
  rw [c, good_iff]
  constructor
  · intro h G g
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h ⟨_, set0 (sig_kt Q.memD)⟩ ⟨relSet (Fe Q 1), relSet_mem sig_fe⟩ G (fun _ => Iff.rfl) (by simp only [mem_relSet]; exact fe_embsY hL) g
    exact ⟨i, j, x, y, l, a, b, fe_singleY.mp (mem_relSet.mp e)⟩
  · intro h T E G hT hE g
    obtain ⟨i, j, x, y, l, a, b, e⟩ := h G ⟨g.1, fun n x m => (hT x).mp (g.2 n x m)⟩
    have f {n x : 𝔐.N} (m : RCA0.pair n x ∈ G.1) : Fo Q.D three (cons x 0) := (fo_cons Q.memD).mpr ⟨(hT x).mp (g.2 n x m), fo_nil Q.memD⟩
    have sE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => RCA0.pair (v 0) (v 1) ∈ E.1 := by have := E.2; rdd
    exact ⟨i, j, x, y, l, a, b, (embs_feY hL sE hE _ _ (f a) (f b)).mpr (fe_singleY.mpr e)⟩

/-- **`ktlY` says KT_ℓ(3)**, for the embedding without the clause on trees without subtrees (`KTl 𝔐 1 three`). -/
theorem sat_ktlY : Sat ktlY (nil (α := 𝔐.N)) nil ↔ KTl 𝔐 1 three := by
  simp only [ktlY, sat_allS, sat_imp, sat_qoX, sat_wqoX, X1, X0, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro h Q w
    exact (sat_concY _ _ Q rfl fun _ _ => Iff.rfl).mp (h ⟨Q.D, Q.memD⟩ ⟨Q.L, Q.memL⟩ ⟨Q.refl, Q.trans⟩ w)
  · intro h D L q w
    exact (sat_concY _ _ ⟨D.1, L.1, D.2, L.2, q.1, q.2⟩ rfl fun _ _ => Iff.rfl).mpr (h _ w)
end

/-- **KT_ℓ(3) for the embedding without the clause on trees without subtrees**, as a sentence. -/
def ktlYSent : Sentence := tr ktlY
def dKtlY : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => KTl 𝔐 1 three := .ofX ktlY fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_ktlY
/-- **What `ktlYSent` says in a model of RCA₀.** -/
theorem tru_ktlYSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktlYSent ↔ KTl 𝔐 1 three := dKtlY.tru_iff 𝔐
/-- **RCA₀ derives: KT_ℓ(3) with the printed embedding and KT_ℓ(3) with the weaker one are equivalent.** -/
theorem ktl_remark_prv : Prv RCA (ktlYSent ⟺ ktlSent) := (dKtlY.iff dKtl).prv fun _ _ => ktl_iff 1 three

end LogicUnity.CrossRepo.WeakBase.Uni
