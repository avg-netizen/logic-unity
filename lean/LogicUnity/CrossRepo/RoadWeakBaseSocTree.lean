import LogicUnity.CrossRepo.RoadWeakBaseSocSrc
import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
import LogicUnity.CrossRepo.RoadWeakBaseRstMore

/-!
# WEAK BASE: the rows determine the tree, covering, and descent from covering, as sentences

`ts p` is the tree of the source p with the raises in front of a seed left out (`Rco.ts`).
* `dfTs`: a formula for `ts`.
* **`treeSent`, `tree_prv`**: two legal sources with the same rows at a level have the same tree. So the tree belongs to the rows, and it does not matter which source the parser returns.
* **`ctrSent`, `ctr_prv`**: a recognized tape U is covered by a recognized tape V iff some legal sources with the rows of U and of V have trees s, t with s embedded in t. No parser occurs on the right side. (Tapes are coded lists here.)
* `pcvSent`, `pcv_prv`: for legal sources p, q: print(p) is covered by print(q) iff the tree of can(p) is embedded in that of can(q).
* **`covcSent`**: each sequence of canonical codes has U_i covered by U_j for some i < j. **`cov_nd_prv`**: RCA₀ derives that this implies that no sequence of canonical codes descends; KT(Σ) is not used. `kt_covc_prv`: KT(Σ) implies it.

Neighbour that RCA₀ refutes: `shSent_not`, the first statement for the tree `sh` in which the raises in front of a seed are kept.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Rco

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
/-- `ts` and `tsl` together. -/
def dTsp : DfF (n := 1) (k := 0) fun _ _ v _ => RCA0.pair (ts (v 0)) (tsl (v 0)) :=
  .rec1 (F := fun 𝔐 _ x => RCA0.pair (ts x) (tsl x))
    (fun _ _ G x => RCA0.pair (src x (atom (1 + 1)) (if fst (G (tl x)) = atom (1 + 1) then atom (1 + 1) else node (1 + 1 + 1) (atom 0) (atom 0) (fst (G (tl x)))) (node (1 + 1) (fst (G (mp1 x))) (fst (G (mp2 x))) (sA (snd (G (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (G (hd x))) (snd (G (tl x)))))
    (by dfr [dsrc.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1, dsA.app2, drd.app2, dleng.app1]) (fun _ _ x => x) (fun _ _ => .var 0) (fun 𝔐 _ => .pair fn_ts fn_tsl)
    (fun 𝔐 _ x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ RCA0.pair (ts_ex.choose_spec.choose_spec.2.2.1 x) (ts_ex.choose_spec.choose_spec.2.2.2 x))
    fun _ _ G G' x h => by
      refine congrArg₂ RCA0.pair (src_congr (fun e => by rw [h _ (tl_lt e)]) fun e => ?_) ?_
      · obtain ⟨a, b, c, -⟩ := mp_lt e
        rw [h _ a, h _ b, h _ c]
      · split_ifs with e
        · rfl
        · rw [h _ (hd_lt e), h _ (tl_lt e)]
/-- **The tree of a source, the raises in front of a seed left out.** -/
def dfTs : DfF (n := 1) (k := 0) fun _ _ v _ => ts (v 0) := dTsp.fst.cast fun _ _ _ _ => fst_pair _ _

/-! ### The rows determine the tree -/

/-- Two legal sources with the same rows have the same T. -/
def dSame {T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (h : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => T 𝔐 (v 0)) :
    Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → T 𝔐 p = T 𝔐 q :=
  .all (R := fun 𝔐 _ _ p _ => ∀ q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → T 𝔐 p = T 𝔐 q)
    (.all (R := fun 𝔐 _ v q _ => ∀ k : 𝔐.N, Leg (v 0) → Leg q → RR k (v 0) = RR k q → T 𝔐 (v 0) = T 𝔐 q)
      (.all (R := fun 𝔐 _ v k _ => Leg (v 1) → Leg (v 0) → RR k (v 1) = RR k (v 0) → T 𝔐 (v 1) = T 𝔐 (v 0))
        (.imp (.ap1 dLeg (.var 2)) (.imp (.ap1 dLeg (.var 1)) (.imp (.eqF (dfRR.app2 (.var 0) (.var 2)) (dfRR.app2 (.var 0) (.var 1))) (.eqF (h.app1 (.var 2)) (h.app1 (.var 1))))))))
def dTree : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → ts p = ts q := dSame (T := fun _ _ p => ts p) dfTs
/-- **The rows determine the tree**, as a sentence. -/
def treeSent : Sentence := dTree.φ
/-- **What `treeSent` says in a model of RCA₀.** -/
theorem tru_treeSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 treeSent ↔ ∀ p q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → ts p = ts q := dTree.tru_iff 𝔐
/-- **RCA₀ derives: two legal sources with the same rows have the same tree.** -/
theorem tree_prv : Prv RCA treeSent := dTree.prv fun _ _ _ _ _ => tree_rows

def dSh : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q k : 𝔐.N, Leg p → Leg q → RR k p = RR k q → sh p = sh q := dSame (T := fun _ _ p => sh p) dsh
def shSent : Sentence := dSh.φ
/-- **With the raises in front of a seed kept, the statement is refuted in RCA₀.** -/
theorem shSent_not : Prv RCA (∼shSent) := dSh.not.prv fun 𝔐 _ h => by
  have := h (rai 0) 0 0 (leg_rai.mpr leg_seed) leg_seed (by rw [RR_rai, RR_seed, RR_seed])
  rw [sh_rai, sh_seed] at this
  exact atom_ne_node _ _ _ _ _ this.symm

/-! ### Covering without the parser -/

/-- "Some legal source has the rows U and the tree t." -/
def dTre : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Tre 0 (v 0 : 𝔐.N) (v 1) :=
  .ex (R := fun 𝔐 _ v p _ => Leg p ∧ RR 0 p = v 0 ∧ ts p = v 1) (.and (.ap1 dLeg (.var 0)) (.and (.eqF (dfRR.app2 .zero (.var 0)) (.var 1)) (.eqF (dfTs.app1 (.var 0)) (.var 2))))
/-- Covering of recognized tapes is the embedding of the trees of their rows. -/
def dCtr : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ U V : 𝔐.N, Ls U → Ls V → Rcg U → Rcg V → (Cov U V ↔ ∃ s t, Tre 0 (drp U (nu 3)) s ∧ Tre 0 (drp V (nu 3)) t ∧ Emb s t) :=
  .all (R := fun 𝔐 _ _ U _ => ∀ V : 𝔐.N, Ls U → Ls V → Rcg U → Rcg V → (Cov U V ↔ ∃ s t, Tre 0 (drp U (nu 3)) s ∧ Tre 0 (drp V (nu 3)) t ∧ Emb s t))
    (.all (R := fun 𝔐 _ v V _ => Ls (v 0) → Ls V → Rcg (v 0) → Rcg V → (Cov (v 0) V ↔ ∃ s t, Tre 0 (drp (v 0) (nu 3)) s ∧ Tre 0 (drp V (nu 3)) t ∧ Emb s t))
      (.imp (.ap1 dLs (.var 1)) (.imp (.ap1 dLs (.var 0)) (.imp (.ap1 (P := fun _ _ U => Rcg U) dRcg (.var 1)) (.imp (.ap1 (P := fun _ _ U => Rcg U) dRcg (.var 0))
        (.iff (.ap2 (P := fun _ _ U V => Cov U V) dCov (.var 1) (.var 0))
          (.ex (R := fun 𝔐 _ v s _ => ∃ t, Tre 0 (drp (v 1) (nu 3)) s ∧ Tre 0 (drp (v 0) (nu 3)) t ∧ Emb s t)
            (.ex (R := fun 𝔐 _ v t _ => Tre 0 (drp (v 2) (nu 3)) (v 0) ∧ Tre 0 (drp (v 1) (nu 3)) t ∧ Emb (v 0) t)
              (.and (.ap2 (P := fun _ _ U t => Tre 0 U t) dTre (dfDrp.app2 (.var 3) (dfNu 3)) (.var 1))
                (.and (.ap2 (P := fun _ _ U t => Tre 0 U t) dTre (dfDrp.app2 (.var 2) (dfNu 3)) (.var 0)) (.ap2 dEmb (.var 1) (.var 0))))))))))))
/-- **Covering is the embedding of the trees of the rows**, as a sentence. -/
def ctrSent : Sentence := dCtr.φ
/-- **What `ctrSent` says in a model of RCA₀.** The rows of a tape are its part after the three rows of the stem. -/
theorem tru_ctrSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ctrSent ↔ ∀ U V : 𝔐.N, Ls U → Ls V → Rcg U → Rcg V →
    (Cov U V ↔ ∃ s t, (∃ p, Leg p ∧ RR 0 p = drp U (nu 3) ∧ ts p = s) ∧ (∃ q, Leg q ∧ RR 0 q = drp V (nu 3) ∧ ts q = t) ∧ Emb s t) := dCtr.tru_iff 𝔐
/-- **RCA₀ derives that covering of recognized tapes is the embedding of the trees of their rows.** -/
theorem ctr_prv : Prv RCA ctrSent := dCtr.prv fun _ _ _ _ => cov_tre

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {p q : 𝔐.N}
theorem ls_prt (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
/-- **Covering of printed tapes, without a parser**, in every model of RCA₀. -/
theorem cov_print (hp : Leg p) (hq : Leg q) : Cov (prt p) (prt q) ↔ Emb (ts (can p)) (ts (can q)) := by
  exact cov_rows (Urd.leg_can hp) (Urd.leg_can hq) (Urd.prs_rows (Urd.leg_can hp)).2.symm (Urd.prs_rows (Urd.leg_can hq)).2.symm (ls_prt hp) (ls_prt hq)
    (rcg_of_cod (Urd.cod_print hp)) (rcg_of_cod (Urd.cod_print hq))
end
/-- print(p) is covered by print(q) iff the tree of can(p) is embedded in the tree of can(q). -/
def dPcv : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q : 𝔐.N, Leg p → Leg q → (Cov (prt p) (prt q) ↔ Emb (ts (can p)) (ts (can q))) :=
  .all (R := fun 𝔐 _ _ p _ => ∀ q : 𝔐.N, Leg p → Leg q → (Cov (prt p) (prt q) ↔ Emb (ts (can p)) (ts (can q))))
    (.all (R := fun 𝔐 _ v q _ => Leg (v 0) → Leg q → (Cov (prt (v 0)) (prt q) ↔ Emb (ts (can (v 0))) (ts (can q))))
      (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.iff (.ap2 (P := fun _ _ U V => Cov U V) dCov (dfPrt.app1 (.var 1)) (dfPrt.app1 (.var 0)))
        (.ap2 dEmb (dfTs.app1 (dcan.app1 (.var 1))) (dfTs.app1 (dcan.app1 (.var 0))))))))
def pcvSent : Sentence := dPcv.φ
/-- What `pcvSent` says in a model of RCA₀. -/
theorem tru_pcvSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 pcvSent ↔ ∀ p q : 𝔐.N, Leg p → Leg q → (Cov (prt p) (prt q) ↔ Emb (ts (can p)) (ts (can q))) := dPcv.tru_iff 𝔐
/-- **RCA₀ derives: print(p) is covered by print(q) iff the tree of can(p) is embedded in that of can(q).** -/
theorem pcv_prv : Prv RCA pcvSent := dPcv.prv fun _ _ _ _ => cov_print

/-! ### From covering to descent, without KT(Σ) -/

/-- Each sequence of canonical codes has a good pair under covering. -/
def dCovc : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {U : 𝔐.N | Cod U} Cov := .good (P := fun _ _ U => Cod U) (E := fun _ _ U V => Cov U V) dCod dCov
/-- **The covering principle for canonical codes**, as a sentence. -/
def covcSent : Sentence := dCovc.φ
/-- **What `covcSent` says in a model of RCA₀.** -/
theorem tru_covcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 covcSent ↔ ∀ F : Set 𝔐.N, ∀ f : IsFun F, (∀ n, Cod (f.val n)) → ∃ i j, i < j ∧ Cov (f.val i) (f.val j) := dCovc.tru_iff 𝔐
/-- **RCA₀ derives: if each sequence of canonical codes has U_i covered by U_j for some i < j, then no sequence of canonical codes descends.** -/
theorem cov_nd_prv : Prv RCA (covcSent ⟹ ndSent) := prv_imp dCovc dNd fun 𝔐 _ g => by
  have := no_descent_of_good g
  unfold NoDescent at this
  simpa only [less_cod, Set.mem_setOf_eq] using this
/-- RCA₀ derives: KT(Σ) implies the covering principle for canonical codes. -/
theorem kt_covc_prv : Prv RCA (ktSent ⟹ covcSent) := prv_imp dKt dCovc fun 𝔐 _ => good_cod
/-- `covcSent` is true in ℕ. -/
theorem covcSent_nat : Tru standard covcSent := (tru_covcSent _).mpr (good_cod kt_nat)

end
end LogicUnity.CrossRepo.WeakBase.Uni
