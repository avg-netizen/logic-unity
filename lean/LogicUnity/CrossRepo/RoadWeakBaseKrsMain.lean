import LogicUnity.CrossRepo.RoadWeakBaseKrsSent
import LogicUnity.CrossRepo.RoadWeakBaseMain

/-!
# WEAK BASE: the chain KT_ℓ(3) ⇒ KT(Σ) ⇒ well-order in RCA₀, with all meanings written out

**`ktl_main`.** RCA₀ derives ktlSent → ktSent, ktSent → codSent, ktSent → oneSent, and in each model 𝔐 of RCA₀, nonstandard ones included,
* `ktlSent` says KT_ℓ(3): for each quasi-order Q of the model such that each sequence in Q has i < j with q_i ≤ q_j, each sequence of trees with labels in Q and at most three subtrees at each node has i < j such that the tree number i embeds in
  the tree number j. This is Theorem 1.1 (3) of G. Buriola and A. Weiermann, arXiv 2511.11196v2, for branching degree at most 3;
* `ktSent` says KT(Σ), and `codSent` says that the canonical codes are linearly ordered and no sequence of them descends, as in `rca_main`;
* `oneSent` says the same as the conclusion of `ktlSent` for the single label 0, with equality as the order.
"Sequence" means a set of the model that is a function. So to read the theorem one does not need the definitions of the four sentences, nor `KTl`, `Kfin`, `KT`, `WO`, `GoodPairs`, `IsFun`. One needs, besides the list in `RoadWeakBaseMain`: quasi-orders `QO`, the
trees `Kt` and the embedding `Kem` with e = 0.

**`ktl_notions`**: the clauses of these two notions, for all numbers of the model. By induction in the model they determine the trees, and the embedding on trees.

Nothing is said here on the strength of KT_ℓ(3) or KT(Σ), and no converse is claimed.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Kru

set_option autoImplicit false

theorem good_open {𝔐 : Model.{0}} {P : Set 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} : GoodPairs P E ↔ ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → t ∈ P) →
    ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ E s t := by
  rw [good_iff]
  exact ⟨fun h G m u t => h ⟨G, m⟩ ⟨⟨m, fun n => (u n).exists, fun n _ _ a b => (u n).unique a b⟩, t⟩, fun h G g => h G.1 G.2 (fun n => ⟨_, g.1.pair_val n, fun _ h => (g.1.val_eq.mpr h).symm⟩) g.2⟩

/-- **RCA₀ derives: KT_ℓ(3) implies KT(Σ), and KT(Σ) implies that the canonical codes are a well-order, and it implies the case of one label.** With the meaning of the four sentences in every model of RCA₀. -/
theorem ktl_main :
    Prv RCA (ktlSent ⟹ ktSent) ∧ Prv RCA (ktSent ⟹ codSent) ∧ Prv RCA (ktSent ⟹ oneSent) ∧ ∀ (𝔐 : Model.{0}) [RCA0 𝔐],
      (Tru 𝔐 ktlSent ↔ ∀ Q : QO 𝔐,
        (∀ H ∈ 𝔐.sets, (∀ n, ∃! q, RCA0.pair n q ∈ H) → (∀ n q, RCA0.pair n q ∈ H → q ∈ Q.D) → ∃ i j p q, i < j ∧ RCA0.pair i p ∈ H ∧ RCA0.pair j q ∈ H ∧ RCA0.pair p q ∈ Q.L) →
        ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → Kt Q.D (1 + 1 + 1) t) → ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ Kem Q 0 s t) ∧
      (Tru 𝔐 ktSent ↔ ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → Tr sig4 sig4 t) →
        ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ Emb s t) ∧
      (Tru 𝔐 codSent ↔ ((∀ U : 𝔐.N, Cod U → ¬ cLt U U) ∧ (∀ U V W : 𝔐.N, Cod U → Cod V → Cod W → cLt U V → cLt V W → cLt U W) ∧
          ∀ U V : 𝔐.N, Cod U → Cod V → cLt U V ∨ U = V ∨ cLt V U) ∧
        ¬ ∃ F ∈ 𝔐.sets, (∀ n, ∃! U, RCA0.pair n U ∈ F) ∧ (∀ n U, RCA0.pair n U ∈ F → Cod U) ∧ ∀ n U V, RCA0.pair n U ∈ F → RCA0.pair (n + 1) V ∈ F → cLt V U) ∧
      (Tru 𝔐 oneSent ↔ ∀ Q : QO 𝔐, (∀ q, q ∈ Q.D ↔ q = 0) → (∀ p q, RCA0.pair p q ∈ Q.L ↔ p = q) →
        ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → Kt Q.D (1 + 1 + 1) t) → ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ Kem Q 0 s t) := by
  refine ⟨ktl_kt_prv, kt_cod_prv, kt_one_prv, fun 𝔐 _ => ⟨?_, (rca_main.2.2 𝔐).1, ?_, ?_⟩⟩
  · exact (tru_ktlSent 𝔐).trans (forall_congr' fun Q => imp_congr good_open good_open)
  · exact (rca_main.2.2 𝔐).2.2.trans (and_congr_left fun _ => (rca_main.2.2 𝔐).2.1)
  · refine (tru_oneSent 𝔐).trans ⟨fun h Q d hL => good_open.mp ?_, fun h => good_open.mpr (h (anti 1) (fun _ => mem_anti.trans lt_one_iff') fun _ _ => less_anti (c := 1))⟩
    have e : Q.D = (anti (1 : 𝔐.N)).D := Set.ext fun x => (d x).trans (mem_anti.trans lt_one_iff').symm
    intro G g k
    obtain ⟨i, j, l, m⟩ := h G g fun n => by rw [← e]; exact k n
    have f {t : 𝔐.N} (h : Kt Q.D three t) : Fo (anti (1 : 𝔐.N)).D three (cons t 0) := by rw [← e]; exact (fo_cons Q.memD).mpr ⟨h, fo_nil Q.memD⟩
    have c := fe_embs (Q := Q) (L := (anti (1 : 𝔐.N)).L) fun x y => less_anti.trans (hL x y).symm
    exact ⟨i, j, l, fe_single.mp ((embs_fe (Q := anti 1) (fun _ _ => Iff.rfl) sig_fe c _ _ (f (k i)) (f (k j))).mpr (fe_single.mpr m))⟩

/-- **The clauses of the notions in `ktl_main`**, in every model of RCA₀. Trees: q[], q[a], q[a, b], q[a, b, c] with q ∈ Q; the code of q[t₁, …, t_m] is `cons q ts`, ts the list of the subtrees. Embedding: Definition 1.5 of the paper, for p[ss] and q[ts]. -/
theorem ktl_notions (𝔐 : Model.{0}) [RCA0 𝔐] (Q : QO 𝔐) :
    (∀ t, Kt Q.D (1 + 1 + 1) t ↔ ∃ q ∈ Q.D, t = cons q 0 ∨ (∃ a, t = cons q (cons a 0) ∧ Kt Q.D (1 + 1 + 1) a) ∨ (∃ a b, t = cons q (cons a (cons b 0)) ∧ Kt Q.D (1 + 1 + 1) a ∧ Kt Q.D (1 + 1 + 1) b) ∨
      ∃ a b c, t = cons q (cons a (cons b (cons c 0))) ∧ Kt Q.D (1 + 1 + 1) a ∧ Kt Q.D (1 + 1 + 1) b ∧ Kt Q.D (1 + 1 + 1) c) ∧
    ∀ p ss q ts, Kem Q 0 (cons p ss) (cons q ts) ↔ (ss = 0 ∧ ts = 0 ∧ RCA0.pair p q ∈ Q.L) ∨ (∃ i, i < leng ts ∧ Kem Q 0 (cons p ss) (nth ts i)) ∨
      (ss ≠ 0 ∧ ts ≠ 0 ∧ RCA0.pair p q ∈ Q.L ∧ ∃ f, (∀ k, k < leng ss → ent f k < leng ts ∧ Kem Q 0 (nth ss k) (nth ts (ent f k))) ∧ ∀ k, k < leng ss → ∀ i, i < k → ent f i < ent f k) :=
  ⟨tree_cl Q.memD, fun _ _ _ _ => kem_printed⟩

end LogicUnity.CrossRepo.WeakBase.Uni
