import LogicUnity.CrossRepo.RoadWeakBaseSocTree
import LogicUnity.CrossRepo.RoadWeakBaseSocKrs
/-! Second reading of `RoadWeakBaseSoc*`: the statements again, with the names of the module replaced by their clauses. -/
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Rco
set_option autoImplicit false
variable {𝔐 : Model.{0}} [RCA0 𝔐]

-- the formula for legal sources says `Leg`, and nothing more is assumed
example (v : Fin 1 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat dLeg.φ v V ↔ Leg (v 0) := dLeg.sat 𝔐 v V
-- two predicates in the sets of the model with the clauses of `Leg` agree: the clauses fix it
example (P : 𝔐.N → Prop) (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0))
    (c : ∀ x, P x ↔ x = 0 ∨ (x = rai (tl x) ∧ P (tl x)) ∨ (x = mov (mp1 x) (mp2 x) (mpk x) (mpw x) ∧ P (mp1 x) ∧ P (mp2 x) ∧ (Ls (mpk x) ∧ ∀ i, i < leng (mpk x) → P (nth (mpk x) i)) ∧
      Ls (mpw x) ∧ ∀ i, i < leng (mpw x) → nth (mpw x) i < leng (mpk x) + i)) (x : 𝔐.N) : P x ↔ Leg x := by
  refine strong1 (R := fun x => P x ↔ Leg x) (by rdd [hP.ap1, sig_leg.ap1]) (fun x ih => ?_) x
  rw [c, leg_iff]
  by_cases e : x = 0
  · simp [e]
  obtain ⟨a, b, d, -⟩ := mp_lt e
  have k (i : 𝔐.N) : P (nth (mpk x) i) ↔ Leg (nth (mpk x) i) := ih _ ((nth_le _ i).trans_lt d)
  simp only [ih _ (tl_lt e), ih _ a, ih _ b, k]

-- what each sentence says, written out
example : Tru 𝔐 lsrcSent ↔ ∀ F : Set 𝔐.N, ∀ f : IsFun F, (∀ n, Leg (f.val n)) → ∃ n, ¬ sLt (f.val (n + 1)) (f.val n) := by rw [tru_lsrcSent]; push Not; rfl
example : Tru 𝔐 ndSent ↔ NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by rw [tru_ndSent]; unfold NoDescent; simp only [less_cod, Set.mem_setOf_eq]
example : Tru 𝔐 urdSent ↔ ∀ p q k l : 𝔐.N, Leg p → Leg q → RR k p = RR l q → cp k p = cp l q := tru_urdSent 𝔐
example : Tru 𝔐 prtSent ↔ {U : 𝔐.N | Cod U} = prt '' {p | Leg p} := by rw [tru_prtSent, Set.ext_iff]; rfl
example : Tru 𝔐 shSent ↔ ∀ p q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → sh p = sh q := dSh.tru_iff 𝔐
example : Tru 𝔐 idSent ↔ ∀ p q : 𝔐.N, Leg p → Leg q → RR 0 p = RR 0 q → p = q := dId.tru_iff 𝔐
example : Tru 𝔐 allcSent ↔ ∀ U : 𝔐.N, Cod U := dAllc.tru_iff 𝔐
example : Tru 𝔐 lrevSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val n) (f.val (n + 1)) := dLrev.tru_iff 𝔐

/-- With different levels on the two sides the statement on trees is false (as it is stated, with one level, it holds). -/
theorem tree_levels : ¬ ∀ p q k l : 𝔐.N, Leg p → Leg q → RR k p = RR l q → ts p = ts q := by
  intro H
  have lp : Leg (mov 0 0 0 0 : 𝔐.N) := by rw [leg_mov]; simp
  have f : RR (0 + 1) (mov 0 0 0 0 : 𝔐.N) ≠ fac := fun h => by
    have := (tre_fun ⟨_, lp, h, rfl⟩ (tre_fac (0 + 1)))
    rw [ts_mov] at this; exact atom_ne_node _ _ _ _ _ this.symm
  obtain ⟨q, a, b, c⟩ := tre_rai ⟨_, lp, rfl, rfl⟩ f
  have := H _ _ _ _ lp a b.symm
  rw [c, ts_mov] at this
  exact absurd (node_inj.mp this).1 (by simp [n1])
end LogicUnity.CrossRepo.WeakBase.Uni

namespace LogicUnity.CrossRepo.WeakBase.Kru
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- The two embeddings differ: one node, and the same label with one node above it. -/
theorem differ (Q : QO 𝔐) {a b : 𝔐.N} (ha : Less Q.L a a) (hb : ¬ Less Q.L a b) : Kem Q 1 (cons a 0) (cons a (cons (cons b 0) 0)) ∧ ¬ Kem Q 0 (cons a 0) (cons a (cons (cons b 0) 0)) := by
  have n1 : (1 : 𝔐.N) ≠ 0 := Uni.n1
  constructor
  · unfold Kem; right; simp [ha, n1]
  · unfold Kem; simp [fe_cons, kem_cons, hb]
end LogicUnity.CrossRepo.WeakBase.Kru
open LogicUnity.CrossRepo.WeakBase
#print axioms Uni.src_code_prv
#print axioms Uni.nd_cod_prv
#print axioms Uni.lsrc_cod_prv
#print axioms Uni.lsrcSent_nat
#print axioms Uni.lrevSent_not
#print axioms Uni.urd_prv
#print axioms Uni.idSent_not
#print axioms Uni.prt_prv
#print axioms Uni.ord_prv
#print axioms Uni.allcSent_not
#print axioms Uni.tree_prv
#print axioms Uni.shSent_not
#print axioms Uni.ctr_prv
#print axioms Uni.pcv_prv
#print axioms Uni.cov_nd_prv
#print axioms Uni.kt_covc_prv
#print axioms Uni.covcSent_nat
#print axioms Kru.ktl_iff
#print axioms Uni.ktl_remark_prv
#print axioms Uni.tree_levels
#print axioms Kru.differ
