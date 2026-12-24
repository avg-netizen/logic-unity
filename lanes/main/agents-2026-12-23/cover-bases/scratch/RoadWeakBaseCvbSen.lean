import LogicUnity.CrossRepo.RoadWeakBaseCvbCov
import LogicUnity.CrossRepo.RoadWeakBaseBatSen
import LogicUnity.CrossRepo.RoadWeakBaseSocTree

/-!
# WEAK BASE, covering over any base step, part 3: one sentence for every base step

X, Y stand for sets of the model that are base steps (`IsStp`, `RoadWeakBaseBatSen`); `st X` is the step with the rows X(j). Each step of the model is one of them (`st_onto`).

* **`stpTreeSent`**: for every step X, legal sources with the same rows over X at a level have the same tree. **`stpRowsSent`**: for all steps X, Y, legal sources have the same rows over X at a level iff they do over Y.
* **`stpCvrSent`**: for all steps X, Y and legal sources p, q: the tape of p is covered by that of q over X iff this holds over Y.
* **`stpClashSent`**: for every step X: if U is covered by V over X, then V is not before U; for all tapes of legal sources in the order of the values, and for the canonical tapes in the order `tLt`.
* **`stpGoodSent`**: for every step X each sequence of tapes of legal sources over X has U_i covered by U_j for some i < j.
* For each a theorem `tru_…`: what the sentence says in a model of RCA₀, with S for every base step.
* **`stpTree_prv`, `stpRows_prv`, `stpCvr_prv`, `stpClash_prv`**: derivable in RCA₀. **`kt_stpGood_prv : Prv RCA (ktSent ⟹ stpGoodSent)`**. `stpGoodSent_nat`: true in ℕ.

The derivations exist by the completeness theorem; they are not written down.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Bat LogicUnity.CrossRepo.WeakBase.Cvb Rco

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### Formulas -/

/-- "y is the tape of the source p itself over X." -/
def dTapX : DfF (n := 1) (k := 1) fun 𝔐 _ v V => tap (st (V 0)) (v 0) :=
  (dapp.app2 dfStm (dRRX.appS2 (F := fun 𝔐 _ X k p => Bat.RR (st X) k p) 0 .zero (.var 0))).cast fun 𝔐 _ v V => by rw [tap]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def DfF.tapX (h : DfF F) (i : Fin k) : DfF fun 𝔐 _ v V => tap (st (V i)) (F 𝔐 v V) := dTapX.appS1 (F := fun 𝔐 _ X p => tap (st X) p) i h
def DfF.rrX (h : DfF F) (h' : DfF G) (i : Fin k) : DfF fun 𝔐 _ v V => Bat.RR (st (V i)) (F 𝔐 v V) (G 𝔐 v V) := dRRX.appS2 (F := fun 𝔐 _ X k p => Bat.RR (st X) k p) i h h'
end
/-- "U is the tape of a legal source over X." -/
def dRcX : Df (n := 1) (k := 1) fun 𝔐 _ v V => Rc (st (V 0)) (v 0) :=
  .ex (R := fun 𝔐 _ v p V => Leg p ∧ tap (st (V 0)) p = v 0) (.and (.ap1 dLeg (.var 0)) (.eqF (.tapX (.var 0) 0) (.var 1)))
/-- "Some legal sources p, q have the tapes U, V over X, and E p q." -/
def dTwoX {E : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (e : Df (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1)) :
    Df (n := 2) (k := 1) fun 𝔐 _ v V => ∃ p q, Leg p ∧ Leg q ∧ tap (st (V 0)) p = v 0 ∧ tap (st (V 0)) q = v 1 ∧ E 𝔐 p q :=
  .ex (R := fun 𝔐 _ v p V => ∃ q, Leg p ∧ Leg q ∧ tap (st (V 0)) p = v 0 ∧ tap (st (V 0)) q = v 1 ∧ E 𝔐 p q)
    (.ex (R := fun 𝔐 _ v q V => Leg (v 0) ∧ Leg q ∧ tap (st (V 0)) (v 0) = v 1 ∧ tap (st (V 0)) q = v 2 ∧ E 𝔐 (v 0) q)
      (.and (.ap1 dLeg (.var 1)) (.and (.ap1 dLeg (.var 0)) (.and (.eqF (.tapX (.var 1) 0) (.var 2)) (.and (.eqF (.tapX (.var 0) 0) (.var 3)) (.ap2 e (.var 1) (.var 0)))))))
/-- **"U is covered by V over X."** -/
def dCvrX : Df (n := 2) (k := 1) fun 𝔐 _ v V => Cvr (st (V 0)) (v 0) (v 1) := dTwoX (E := fun _ _ p q => Emb (ts p) (ts q)) (.ap2 dEmb (dfTs.app1 (.var 0)) (dfTs.app1 (.var 1)))
/-- "U is before V over X", for the tapes of legal sources. -/
def drLtX : Df (n := 2) (k := 1) fun 𝔐 _ v V => rLt (st (V 0)) (v 0) (v 1) := dTwoX (E := fun _ _ p q => sLt p q) dsLt

/-- Each sequence in {x | P X x} has a good pair for E X. -/
def Df.goodX {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → Prop} {E : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N → Prop}
    (p : Df (n := 1) (k := 1) fun 𝔐 _ v V => P 𝔐 (V 0) (v 0)) (e : Df (n := 2) (k := 1) fun 𝔐 _ v V => E 𝔐 (V 0) (v 0) (v 1)) : Df (n := 0) (k := 1) fun 𝔐 _ _ V => GoodPairs {x : 𝔐.N | P 𝔐 (V 0) x} (E 𝔐 (V 0)) :=
  (Df.allS (n := 0) (k := 1) (R := fun 𝔐 _ _ G V => IsFun G.1 → (∀ n, P 𝔐 (V 0) (Uni.vl G.1 n)) → ∃ i j, i < j ∧ E 𝔐 (V 0) (Uni.vl G.1 i) (Uni.vl G.1 j))
    (.imp (.isFun 0) (.imp (.all (R := fun 𝔐 _ _ n V => P 𝔐 (V 1) (Uni.vl (V 0).1 n)) (.apS1 p 1 (.vl (.var 0) 0)))
      (.ex (R := fun 𝔐 _ _ i V => ∃ j, i < j ∧ E 𝔐 (V 1) (Uni.vl (V 0).1 i) (Uni.vl (V 0).1 j)) (.ex (R := fun 𝔐 _ v j V => v 0 < j ∧ E 𝔐 (V 1) (Uni.vl (V 0).1 (v 0)) (Uni.vl (V 0).1 j))
        (.and (.ltF (.var 1) (.var 0)) (.apS2 e 1 (.vl (.var 1) 0) (.vl (.var 0) 0)))))))).cast fun 𝔐 _ _ _ =>
    ⟨fun h G g k => by have := h ⟨G, g.mem⟩ g; simp only [vl_val g] at this; exact this k, fun h G g k => by simp only [vl_val g] at k ⊢; exact h G.1 g k⟩

/-! ### The sentences -/

def dStpTree : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → ∀ p q k : 𝔐.N, Leg p → Leg q → Bat.RR (st X) k p = Bat.RR (st X) k q → ts p = ts q :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → ∀ p q k : 𝔐.N, Leg p → Leg q → Bat.RR (st X) k p = Bat.RR (st X) k q → ts p = ts q)
    (.imp dIsStp (.all (R := fun 𝔐 _ _ p V => ∀ q k : 𝔐.N, Leg p → Leg q → Bat.RR (st (V 0)) k p = Bat.RR (st (V 0)) k q → ts p = ts q)
      (.all (R := fun 𝔐 _ v q V => ∀ k : 𝔐.N, Leg (v 0) → Leg q → Bat.RR (st (V 0)) k (v 0) = Bat.RR (st (V 0)) k q → ts (v 0) = ts q)
        (.all (R := fun 𝔐 _ v k V => Leg (v 1) → Leg (v 0) → Bat.RR (st (V 0)) k (v 1) = Bat.RR (st (V 0)) k (v 0) → ts (v 1) = ts (v 0))
          (.imp (.ap1 dLeg (.var 2)) (.imp (.ap1 dLeg (.var 1)) (.imp (.eqF (.rrX (.var 0) (.var 2) 0) (.rrX (.var 0) (.var 1) 0)) (.eqF (dfTs.app1 (.var 2)) (dfTs.app1 (.var 1))))))))))
def dStpRows : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q k : 𝔐.N, Leg p → Leg q → (Bat.RR (st X) k p = Bat.RR (st X) k q ↔ Bat.RR (st Y) k p = Bat.RR (st Y) k q) :=
  .allS (R := fun 𝔐 _ _ X _ => ∀ Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q k : 𝔐.N, Leg p → Leg q → (Bat.RR (st X) k p = Bat.RR (st X) k q ↔ Bat.RR (st Y) k p = Bat.RR (st Y) k q))
    (.allS (R := fun 𝔐 _ _ Y V => IsStp (V 0).1 → IsStp Y.1 → ∀ p q k : 𝔐.N, Leg p → Leg q → (Bat.RR (st (V 0)) k p = Bat.RR (st (V 0)) k q ↔ Bat.RR (st Y) k p = Bat.RR (st Y) k q))
      (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 1) (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 0)
        (.all (R := fun 𝔐 _ _ p V => ∀ q k : 𝔐.N, Leg p → Leg q → (Bat.RR (st (V 1)) k p = Bat.RR (st (V 1)) k q ↔ Bat.RR (st (V 0)) k p = Bat.RR (st (V 0)) k q))
          (.all (R := fun 𝔐 _ v q V => ∀ k : 𝔐.N, Leg (v 0) → Leg q → (Bat.RR (st (V 1)) k (v 0) = Bat.RR (st (V 1)) k q ↔ Bat.RR (st (V 0)) k (v 0) = Bat.RR (st (V 0)) k q))
            (.all (R := fun 𝔐 _ v k V => Leg (v 1) → Leg (v 0) → (Bat.RR (st (V 1)) k (v 1) = Bat.RR (st (V 1)) k (v 0) ↔ Bat.RR (st (V 0)) k (v 1) = Bat.RR (st (V 0)) k (v 0)))
              (.imp (.ap1 dLeg (.var 2)) (.imp (.ap1 dLeg (.var 1)) (.iff (.eqF (.rrX (.var 0) (.var 2) 1) (.rrX (.var 0) (.var 1) 1)) (.eqF (.rrX (.var 0) (.var 2) 0) (.rrX (.var 0) (.var 1) 0)))))))))))
def dStpCvr : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q → (Cvr (st X) (tap (st X) p) (tap (st X) q) ↔ Cvr (st Y) (tap (st Y) p) (tap (st Y) q)) :=
  .allS (R := fun 𝔐 _ _ X _ => ∀ Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q → (Cvr (st X) (tap (st X) p) (tap (st X) q) ↔ Cvr (st Y) (tap (st Y) p) (tap (st Y) q)))
    (.allS (R := fun 𝔐 _ _ Y V => IsStp (V 0).1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q → (Cvr (st (V 0)) (tap (st (V 0)) p) (tap (st (V 0)) q) ↔ Cvr (st Y) (tap (st Y) p) (tap (st Y) q)))
      (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 1) (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 0)
        (.all (R := fun 𝔐 _ _ p V => ∀ q : 𝔐.N, Leg p → Leg q → (Cvr (st (V 1)) (tap (st (V 1)) p) (tap (st (V 1)) q) ↔ Cvr (st (V 0)) (tap (st (V 0)) p) (tap (st (V 0)) q)))
          (.all (R := fun 𝔐 _ v q V => Leg (v 0) → Leg q → (Cvr (st (V 1)) (tap (st (V 1)) (v 0)) (tap (st (V 1)) q) ↔ Cvr (st (V 0)) (tap (st (V 0)) (v 0)) (tap (st (V 0)) q)))
            (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.iff (.apS2 (P := fun _ _ X U V => Cvr (st X) U V) dCvrX 1 (.tapX (.var 1) 1) (.tapX (.var 0) 1))
              (.apS2 (P := fun _ _ X U V => Cvr (st X) U V) dCvrX 0 (.tapX (.var 1) 0) (.tapX (.var 0) 0))))))))))
def dStpClash : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → ∀ U V : 𝔐.N, Cvr (st X) U V → ¬ rLt (st X) V U ∧ (Tp (st X) U → Tp (st X) V → ¬ tLt (st X) V U) :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → ∀ U V : 𝔐.N, Cvr (st X) U V → ¬ rLt (st X) V U ∧ (Tp (st X) U → Tp (st X) V → ¬ tLt (st X) V U))
    (.imp dIsStp (.all (R := fun 𝔐 _ _ U W => ∀ V : 𝔐.N, Cvr (st (W 0)) U V → ¬ rLt (st (W 0)) V U ∧ (Tp (st (W 0)) U → Tp (st (W 0)) V → ¬ tLt (st (W 0)) V U))
      (.all (R := fun 𝔐 _ v V W => Cvr (st (W 0)) (v 0) V → ¬ rLt (st (W 0)) V (v 0) ∧ (Tp (st (W 0)) (v 0) → Tp (st (W 0)) V → ¬ tLt (st (W 0)) V (v 0)))
        (.imp (.apS2 (P := fun _ _ X U V => Cvr (st X) U V) dCvrX 0 (.var 1) (.var 0)) (.and (.not (.apS2 (P := fun _ _ X U V => rLt (st X) U V) drLtX 0 (.var 0) (.var 1)))
          (.imp (.apS1 (P := fun _ _ X U => Tp (st X) U) dTpX 0 (.var 1)) (.imp (.apS1 (P := fun _ _ X U => Tp (st X) U) dTpX 0 (.var 0)) (.not (.apS2 (P := fun _ _ X U V => tLt (st X) U V) dtLtX 0 (.var 0) (.var 1))))))))))
def dStpGood : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → GoodPairs {U : 𝔐.N | Rc (st X) U} (Cvr (st X)) :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → GoodPairs {U : 𝔐.N | Rc (st X) U} (Cvr (st X)))
    (.imp dIsStp (.goodX (P := fun _ _ X U => Rc (st X) U) (E := fun _ _ X U V => Cvr (st X) U V) dRcX dCvrX))

/-- **Over every base step the rows determine the tree**, as a sentence. -/
def stpTreeSent : Sentence := dStpTree.φ
/-- **Whether two legal sources have the same rows does not depend on the step**, as a sentence. -/
def stpRowsSent : Sentence := dStpRows.φ
/-- **Covering does not depend on the step**, as a sentence. -/
def stpCvrSent : Sentence := dStpCvr.φ
/-- **Over every base step covered excludes before**, as a sentence. -/
def stpClashSent : Sentence := dStpClash.φ
/-- **Over every base step each sequence of tapes has a good pair**, as a sentence. -/
def stpGoodSent : Sentence := dStpGood.φ

section
variable (𝔐 : Model.{0}) [RCA0 𝔐]
/-- **What `stpTreeSent` says in a model of RCA₀.** -/
theorem tru_stpTree : Tru 𝔐 stpTreeSent ↔ ∀ S : Base 𝔐, ∀ p q k : 𝔐.N, Leg p → Leg q → Bat.RR S k p = Bat.RR S k q → ts p = ts q :=
  (dStpTree.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
/-- **What `stpRowsSent` says in a model of RCA₀.** -/
theorem tru_stpRows : Tru 𝔐 stpRowsSent ↔ ∀ S S' : Base 𝔐, ∀ p q k : 𝔐.N, Leg p → Leg q → (Bat.RR S k p = Bat.RR S k q ↔ Bat.RR S' k p = Bat.RR S' k q) :=
  (dStpRows.tru_iff 𝔐).trans ⟨fun h S S' => by obtain ⟨X, k, rfl⟩ := st_onto S; obtain ⟨Y, l, rfl⟩ := st_onto S'; exact h X Y k l, fun h X Y _ _ => h _ _⟩
/-- **What `stpCvrSent` says in a model of RCA₀.** -/
theorem tru_stpCvr : Tru 𝔐 stpCvrSent ↔ ∀ S S' : Base 𝔐, ∀ p q : 𝔐.N, Leg p → Leg q → (Cvr S (tap S p) (tap S q) ↔ Cvr S' (tap S' p) (tap S' q)) :=
  (dStpCvr.tru_iff 𝔐).trans ⟨fun h S S' => by obtain ⟨X, k, rfl⟩ := st_onto S; obtain ⟨Y, l, rfl⟩ := st_onto S'; exact h X Y k l, fun h X Y _ _ => h _ _⟩
/-- **What `stpClashSent` says in a model of RCA₀.** -/
theorem tru_stpClash : Tru 𝔐 stpClashSent ↔ ∀ S : Base 𝔐, ∀ U V : 𝔐.N, Cvr S U V → ¬ rLt S V U ∧ (Tp S U → Tp S V → ¬ tLt S V U) :=
  (dStpClash.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
/-- **What `stpGoodSent` says in a model of RCA₀.** -/
theorem tru_stpGood : Tru 𝔐 stpGoodSent ↔ ∀ S : Base 𝔐, GoodPairs {U : 𝔐.N | Rc S U} (Cvr S) :=
  (dStpGood.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
end

/-- **RCA₀ derives: over every base step two legal sources with the same rows have the same tree.** -/
theorem stpTree_prv : Prv RCA stpTreeSent := dStpTree.prv fun _ _ _ _ _ _ _ => Cvb.tree_rows
/-- **RCA₀ derives: whether two legal sources have the same rows does not depend on the step.** -/
theorem stpRows_prv : Prv RCA stpRowsSent := dStpRows.prv fun _ _ _ _ _ _ _ _ _ => rows_change _ _
/-- **RCA₀ derives: covering does not depend on the step.** -/
theorem stpCvr_prv : Prv RCA stpCvrSent := dStpCvr.prv fun _ _ _ _ _ _ _ _ => cvr_change _ _
/-- **RCA₀ derives: over every base step, if U is covered by V, then V is not before U.** -/
theorem stpClash_prv : Prv RCA stpClashSent := dStpClash.prv fun _ _ _ _ _ _ h => ⟨cvr_clash h, fun a b => cvr_clash_tp a b h⟩
/-- **RCA₀ derives: KT(Σ) implies that over every base step each sequence of tapes has U_i covered by U_j for some i < j.** -/
theorem kt_stpGood_prv : Prv RCA (ktSent ⟹ stpGoodSent) := prv_imp dKt dStpGood fun _ _ w _ _ => cvr_good w _
/-- `stpGoodSent` is true in ℕ. -/
theorem stpGoodSent_nat : Tru standard stpGoodSent := (tru_stpGood standard).mpr fun S => cvr_good kt_nat S
end
#print axioms tru_stpTree
#print axioms tru_stpRows
#print axioms tru_stpCvr
#print axioms tru_stpClash
#print axioms tru_stpGood
#print axioms stpTree_prv
#print axioms stpRows_prv
#print axioms stpCvr_prv
#print axioms stpClash_prv
#print axioms kt_stpGood_prv
#print axioms stpGoodSent_nat
end LogicUnity.CrossRepo.WeakBase.Uni
