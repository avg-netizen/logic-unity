import LogicUnity.CrossRepo.RoadWeakBaseRcoRev

/-!
# WEAK BASE: legal sources and canonical codes, as sentences that RCA₀ derives

A *source* p writes a value `cp 0 p`; it is *legal* (`Leg`) if the links in its scripts point to places that exist. Its rows are `RR k p`, its tape is `prt p`. Up to now these facts were theorems on each model of RCA₀ (`RoadWeakBaseUrd*`);
here each is one sentence with a theorem on what it says (`tru_…`), and RCA₀ derives it (`…_prv`).
* `lsrcSent`: no sequence of legal sources descends. `ndSent`: no sequence of canonical codes descends. **`src_code_prv`**: they are equivalent. `lsrc_cod_prv`: the same with "the canonical codes are a well-order" (`codSent`).
* **`urdSent`, `urd_prv`**: two legal sources with the same rows have the same value (unique reading; the levels may differ).
* **`prtSent`, `prt_prv`**: the canonical codes are exactly the printed tapes of legal sources.
* **`ordSent`, `ord_prv`**: for legal sources, print(p) is before print(q) iff the value of p is before that of q; and print(p) = print(q) iff neither value is before the other.

Neighbours that RCA₀ refutes: legal sources do not ascend for ever (`lrevSent_not`); two legal sources with the same rows are equal (`idSent_not`, by the seed and the raised seed); every number is a canonical code (`allcSent_not`).

The sentences say nothing on the strength of `lsrcSent`; the equivalence compares two forms of one statement.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The formula for legal sources -/

/-- "l is a list." -/
def dLs : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Ls (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R l => l = 0 ∨ l = cons (hd l) (tl l) ∧ R (tl l)) (by dff) (fun _ _ l => l) (fun _ _ => .var 0) (fun _ _ => sig_ls) (fun _ _ _ => ls_iff) fun 𝔐 _ R R' l h => by
    by_cases e : l = 0
    · simp [e]
    · rw [h _ (tl_lt e)]

/-- **"p is a legal source."** -/
def dLeg : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Leg (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => x = 0 ∨ (x = rai (tl x) ∧ R (tl x)) ∨
      (x = mov (mp1 x) (mp2 x) (mpk x) (mpw x) ∧ R (mp1 x) ∧ R (mp2 x) ∧ (Ls (mpk x) ∧ ∀ i, i < leng (mpk x) → R (nth (mpk x) i)) ∧ Ls (mpw x) ∧ ∀ i, i < leng (mpw x) → nth (mpw x) i < leng (mpk x) + i))
    (.or (by dff) (.or (by dff [drai.app1]) (.and (by dff [dmov.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1]) (.and (by dff [dmp1.app1]) (.and (by dff [dmp2.app1])
      (.and (.and (.ap1 dLs (dmpk.app1 (.var 0)))
          (.all (R := fun 𝔐 _ v i V => i < leng (mpk (v 0)) → nth (mpk (v 0)) i ∈ (V 0).1) (by dff [dnth.app2, dleng.app1, dmpk.app1])))
        (.and (.ap1 dLs (dmpw.app1 (.var 0)))
          (.all (R := fun 𝔐 _ v i V => i < leng (mpw (v 0)) → nth (mpw (v 0)) i < leng (mpk (v 0)) + i) (by dff [dnth.app2, dleng.app1, dmpk.app1, dmpw.app1])))))))))
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_leg) (fun _ _ _ => leg_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · obtain ⟨a, b, c, -⟩ := mp_lt e
        have k (i : 𝔐.N) : R (nth (mpk x) i) ↔ R' (nth (mpk x) i) := h _ ((nth_le _ i).trans_lt c)
        simp only [h _ (tl_lt e), h _ a, h _ b, k]

/-! ### Descending sequences -/

/-- No sequence of legal sources descends. -/
def dLsrc : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ p => Leg p) (E := fun _ _ p q => sLt p q) dLeg dsLt
/-- No sequence of canonical codes descends. -/
def dNd : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt U V) dCod dcLt
/-- **No sequence of legal sources descends**, as a sentence. -/
def lsrcSent : Sentence := dLsrc.φ
/-- **No sequence of canonical codes descends**, as a sentence. -/
def ndSent : Sentence := dNd.φ

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- Composition with a function of the model. -/
theorem comp_fun {F : Set 𝔐.N} (f : IsFun F) {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) : ∃ G : Set 𝔐.N, ∃ h : IsFun G, ∀ n, h.val n = g (f.val n) := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = g x) := ⟨relSet_mem (by rdd [hg.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  obtain ⟨k, e⟩ := f.comp h
  exact ⟨_, k, fun n => (e n).trans (mem_relSet (R := fun x y => y = g x).mp (h.pair_val _))⟩

/-- **A descending sequence of legal sources is printed as a descending sequence of canonical codes, and is parsed back from it**, in every model of RCA₀. -/
theorem src_code : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n)) ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) := by
  refine not_congr ⟨fun ⟨F, f, l, d⟩ => ?_, fun ⟨F, f, c, d⟩ => ?_⟩
  · obtain ⟨G, h, e⟩ := comp_fun f fn_prt
    exact ⟨G, h, fun n => by rw [e]; exact Urd.cod_print (l n), fun n => by rw [e, e]; exact (Urd.cLt_print (l _) (l _)).mpr (d n)⟩
  · obtain ⟨G, h, e⟩ := comp_fun f fn_srcT
    exact ⟨G, h, fun n => by rw [e]; exact srcT_leg _, fun n => by rw [e, e]; exact cLt_iff.mp (d n)⟩
end

/-- **What `lsrcSent` says in a model of RCA₀.** -/
theorem tru_lsrcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 lsrcSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n) := dLsrc.tru_iff 𝔐
/-- **What `ndSent` says in a model of RCA₀.** -/
theorem tru_ndSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ndSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) := dNd.tru_iff 𝔐
/-- **RCA₀ derives: no sequence of legal sources descends iff no sequence of canonical codes descends.** -/
theorem src_code_prv : Prv RCA (lsrcSent ⟺ ndSent) := (dLsrc.iff dNd).prv fun _ _ => src_code
/-- RCA₀ derives: no sequence of canonical codes descends iff they are a well-order; the linear order is derivable (`lin_prv`). -/
theorem nd_cod_prv : Prv RCA (ndSent ⟺ codSent) := (dNd.iff dWO).prv fun 𝔐 _ => by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
    unfold NoDescent; simp only [less_cod, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { cod_lin with nd := h }, fun h => h.nd⟩
/-- **RCA₀ derives: no sequence of legal sources descends iff the canonical codes are a well-order.** -/
theorem lsrc_cod_prv : Prv RCA (lsrcSent ⟺ codSent) := (dLsrc.iff dWO).prv fun 𝔐 _ => src_code.trans <| by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
    unfold NoDescent; simp only [less_cod, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { cod_lin with nd := h }, fun h => h.nd⟩
/-- Both are true in ℕ. -/
theorem lsrcSent_nat : Tru standard lsrcSent ∧ Tru standard ndSent := by
  have h : ¬ ∃ F : Set standard.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n) := fun ⟨F, f, _, d⟩ => no_descent_src kt_nat ⟨F, f, d⟩
  exact ⟨(tru_lsrcSent _).mpr h, (tru_ndSent _).mpr (src_code.mp h)⟩

/-- No sequence of legal sources ascends. -/
def dLrev : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ p => Leg p) (E := fun _ _ p q => sLt q p) dLeg (.ap2 (P := fun _ _ p q => sLt p q) dsLt (.var 1) (.var 0))
def lrevSent : Sentence := dLrev.φ
/-- **With the order reversed the sentence is refuted in RCA₀.** -/
theorem lrevSent_not : Prv RCA (∼lrevSent) := dLrev.not.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = asc x) := ⟨relSet_mem (by unfold asc; rdd [fn_rais.app2]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = asc x := mem_relSet (R := fun x y => y = asc x).mp (f.pair_val x)
  exact fun h => h ⟨_, f, fun n => by rw [g]; exact leg_asc n, fun n => by rw [g, g]; exact asc_lt n⟩

/-! ### Unique reading -/

/-- Two legal sources with the same rows have the same value. -/
def dUrd : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q k l : 𝔐.N, Leg p → Leg q → RR k p = RR l q → cp k p = cp l q :=
  .all (R := fun 𝔐 _ _ p _ => ∀ q k l : 𝔐.N, Leg p → Leg q → RR k p = RR l q → cp k p = cp l q)
    (.all (R := fun 𝔐 _ v q _ => ∀ k l : 𝔐.N, Leg (v 0) → Leg q → RR k (v 0) = RR l q → cp k (v 0) = cp l q)
      (.all (R := fun 𝔐 _ v k _ => ∀ l : 𝔐.N, Leg (v 1) → Leg (v 0) → RR k (v 1) = RR l (v 0) → cp k (v 1) = cp l (v 0))
        (.all (R := fun 𝔐 _ v l _ => Leg (v 2) → Leg (v 1) → RR (v 0) (v 2) = RR l (v 1) → cp (v 0) (v 2) = cp l (v 1))
          (.imp (.ap1 dLeg (.var 3)) (.imp (.ap1 dLeg (.var 2)) (.imp (.eqF (dfRR.app2 (.var 1) (.var 3)) (dfRR.app2 (.var 0) (.var 2))) (.eqF (dcp.app2 (.var 1) (.var 3)) (dcp.app2 (.var 0) (.var 2)))))))))
/-- **Unique reading**, as a sentence. -/
def urdSent : Sentence := dUrd.φ
/-- **What `urdSent` says in a model of RCA₀.** -/
theorem tru_urdSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 urdSent ↔ ∀ p q k l : 𝔐.N, Leg p → Leg q → RR k p = RR l q → cp k p = cp l q := dUrd.tru_iff 𝔐
/-- **RCA₀ derives: two legal sources with the same rows have the same value.** -/
theorem urd_prv : Prv RCA urdSent := dUrd.prv fun _ _ _ _ _ _ => Urd.unique_reading

/-- Two legal sources with the same rows are equal. -/
def dId : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q : 𝔐.N, Leg p → Leg q → RR 0 p = RR 0 q → p = q :=
  .all (R := fun 𝔐 _ _ p _ => ∀ q : 𝔐.N, Leg p → Leg q → RR 0 p = RR 0 q → p = q)
    (.all (R := fun 𝔐 _ v q _ => Leg (v 0) → Leg q → RR 0 (v 0) = RR 0 q → v 0 = q)
      (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.imp (.eqF (dfRR.app2 .zero (.var 1)) (dfRR.app2 .zero (.var 0))) (.eqF (.var 1) (.var 0))))))
def idSent : Sentence := dId.φ
/-- **The rows determine the value, not the source**: the seed and the raised seed have the same rows. -/
theorem idSent_not : Prv RCA (∼idSent) := dId.not.prv fun 𝔐 _ h =>
  cons_ne _ _ (h (rai 0) 0 (leg_rai.mpr leg_seed) leg_seed (by rw [RR_rai, RR_seed, RR_seed]))

/-! ### Canonical codes and printed tapes -/

/-- The canonical codes are the printed tapes of legal sources. -/
def dPrt : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ U : 𝔐.N, Cod U ↔ ∃ p, Leg p ∧ prt p = U :=
  .all (R := fun 𝔐 _ _ U _ => Cod U ↔ ∃ p, Leg p ∧ prt p = U)
    (.iff (.ap1 dCod (.var 0)) (.ex (R := fun 𝔐 _ v p _ => Leg p ∧ prt p = v 0) (.and (.ap1 dLeg (.var 0)) (.eqF (dfPrt.app1 (.var 0)) (.var 1)))))
/-- **The canonical codes are exactly the printed tapes of legal sources**, as a sentence. -/
def prtSent : Sentence := dPrt.φ
/-- **What `prtSent` says in a model of RCA₀.** -/
theorem tru_prtSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 prtSent ↔ ∀ U : 𝔐.N, Cod U ↔ ∃ p, Leg p ∧ prt p = U := dPrt.tru_iff 𝔐
/-- **RCA₀ derives: the canonical codes are exactly the printed tapes of legal sources.** -/
theorem prt_prv : Prv RCA prtSent := dPrt.prv fun _ _ _ => Urd.cod_iff

/-- Print keeps and reflects the order of the values, and two tapes are equal iff neither value is before the other. -/
def dOrd : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ p q : 𝔐.N, Leg p → Leg q → (cLt (prt p) (prt q) ↔ sLt p q) ∧ (prt p = prt q ↔ ¬ sLt p q ∧ ¬ sLt q p) :=
  .all (R := fun 𝔐 _ _ p _ => ∀ q : 𝔐.N, Leg p → Leg q → (cLt (prt p) (prt q) ↔ sLt p q) ∧ (prt p = prt q ↔ ¬ sLt p q ∧ ¬ sLt q p))
    (.all (R := fun 𝔐 _ v q _ => Leg (v 0) → Leg q → (cLt (prt (v 0)) (prt q) ↔ sLt (v 0) q) ∧ (prt (v 0) = prt q ↔ ¬ sLt (v 0) q ∧ ¬ sLt q (v 0)))
      (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.and
        (.iff (.ap2 (P := fun _ _ U V => cLt U V) dcLt (dfPrt.app1 (.var 1)) (dfPrt.app1 (.var 0))) (.ap2 (P := fun _ _ p q => sLt p q) dsLt (.var 1) (.var 0)))
        (.iff (.eqF (dfPrt.app1 (.var 1)) (dfPrt.app1 (.var 0))) (.and (.not (.ap2 (P := fun _ _ p q => sLt p q) dsLt (.var 1) (.var 0))) (.not (.ap2 (P := fun _ _ p q => sLt p q) dsLt (.var 0) (.var 1)))))))))
/-- **Print respects the order**, as a sentence. -/
def ordSent : Sentence := dOrd.φ
/-- In every model of RCA₀: two legal sources print the same tape iff neither value is before the other. -/
theorem prt_eq {𝔐 : Model.{0}} [RCA0 𝔐] {p q : 𝔐.N} (hp : Leg p) (hq : Leg q) : prt p = prt q ↔ ¬ sLt p q ∧ ¬ sLt q p := by
  rw [← Urd.cLt_print hp hq, ← Urd.cLt_print hq hp]
  constructor
  · intro h; rw [h]; exact ⟨cLt_irrefl _, cLt_irrefl _⟩
  · rintro ⟨a, b⟩
    rcases cod_lin.tot _ _ (Urd.cod_print hp) (Urd.cod_print hq) with h | h | h
    · exact absurd (less_cod.mp h) a
    · exact h
    · exact absurd (less_cod.mp h) b
/-- **What `ordSent` says in a model of RCA₀.** -/
theorem tru_ordSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ordSent ↔ ∀ p q : 𝔐.N, Leg p → Leg q → (cLt (prt p) (prt q) ↔ sLt p q) ∧ (prt p = prt q ↔ ¬ sLt p q ∧ ¬ sLt q p) := dOrd.tru_iff 𝔐
/-- **RCA₀ derives that print respects the order of the values.** -/
theorem ord_prv : Prv RCA ordSent := dOrd.prv fun _ _ _ _ hp hq => ⟨Urd.cLt_print hp hq, prt_eq hp hq⟩

/-- Every number is a canonical code. -/
def dAllc : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ U : 𝔐.N, Cod U := .all (R := fun 𝔐 _ _ U _ => Cod U) (.ap1 dCod (.var 0))
def allcSent : Sentence := dAllc.φ
/-- **Not every number is a canonical code**: 0 is not printed. -/
theorem allcSent_not : Prv RCA (∼allcSent) := dAllc.not.prv fun 𝔐 _ h => by
  obtain ⟨p, -, e⟩ := Urd.cod_iff.mp (h 0)
  have := congrArg leng e
  rw [prt, Skl.leng_app, leng_nil] at this
  have k : (1 : 𝔐.N) ≠ 0 := by simpa using RCA0.succ_ne_zero (0 : 𝔐.N)
  simp [stm, li, row, k] at this

end
end LogicUnity.CrossRepo.WeakBase.Uni
