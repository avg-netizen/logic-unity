import LogicUnity.CrossRepo.RoadWeakBaseSocTree
import LogicUnity.CrossRepo.RoadWeakBaseSocKrs
/-! Checks: the sentences on ℕ, a neighbour of the last sentence, axioms. -/
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
/-- The derivable sentences are true in ℕ, since RCA₀ holds there. -/
theorem nat_true {φ : Sentence} (h : Prv RCA φ) : Tru standard φ := prv_iff.{0}.mp h standard (rca_iff.mpr inferInstance)
theorem all_nat : Tru standard urdSent ∧ Tru standard prtSent ∧ Tru standard ordSent ∧ Tru standard treeSent ∧ Tru standard ctrSent ∧ Tru standard pcvSent :=
  ⟨nat_true urd_prv, nat_true prt_prv, nat_true ord_prv, nat_true tree_prv, nat_true ctr_prv, nat_true pcv_prv⟩
/-- The two embeddings of `ktl_iff` differ: the tree with one node goes into the tree with a root and one subtree b by the root in the weaker sense; in the printed sense only if it goes into b. -/
theorem emb_differ {𝔐 : Model.{0}} [RCA0 𝔐] {Q : Kru.QO 𝔐} {a b c : 𝔐.N} (h : Less Q.L a b) (n : ¬ Less Q.L a c) :
    Kru.Kem Q 1 (cons a 0) (cons b (cons (cons c 0) 0)) ∧ ¬ Kru.Kem Q 0 (cons a 0) (cons b (cons (cons c 0) 0)) := by
  refine ⟨Kru.kem_cons.mpr (.inr ⟨h, fun _ => .inr n1, Kru.fe_nil⟩), fun k => ?_⟩
  rcases Kru.kem_cons.mp k with k | ⟨-, k, -⟩
  · rcases Kru.fe_cons.mp k with k | ⟨k, -⟩
    · exact cons_ne _ _ (Kru.fe_zero.mp k)
    · rcases Kru.kem_cons.mp k with k | ⟨k, -⟩
      · exact cons_ne _ _ (Kru.fe_zero.mp k)
      · exact n k
  · exact (k rfl).elim (cons_ne _ _) fun h => h rfl
#print axioms all_nat
#print axioms emb_differ
#print axioms tru_lsrcSent
#print axioms tru_ndSent
#print axioms src_code_prv
#print axioms nd_cod_prv
#print axioms lsrc_cod_prv
#print axioms lsrcSent_nat
#print axioms lrevSent_not
#print axioms tru_urdSent
#print axioms urd_prv
#print axioms idSent_not
#print axioms tru_prtSent
#print axioms prt_prv
#print axioms tru_ordSent
#print axioms ord_prv
#print axioms allcSent_not
#print axioms tru_treeSent
#print axioms tree_prv
#print axioms shSent_not
#print axioms tru_ctrSent
#print axioms ctr_prv
#print axioms tru_pcvSent
#print axioms pcv_prv
#print axioms tru_covcSent
#print axioms cov_nd_prv
#print axioms kt_covc_prv
#print axioms covcSent_nat
#print axioms Kru.ktl_iff
#print axioms tru_ktlYSent
#print axioms ktl_remark_prv
end LogicUnity.CrossRepo.WeakBase.Uni
