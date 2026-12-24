import LogicUnity.CrossRepo.RoadWeakBaseCovOrdMap
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsSen

/-!
# WEAK BASE, the well-order that belongs to the covering, part 3: the sentences, derivations in RCA₀, and the separation from one hypothesis

M is the system with `foSent ⟺ moSent` (`RoadWeakBaseSwapOrdSen`); N(M): the nested Cantor normal forms over M and one more point K above it (`RoadWeakBaseCovOrdNot`); N₀(M): its part below K, the same system over M alone (`n0_iff`).
* `mnextSent`, `mnzerSent`: no sequence in N(M), in N₀(M), descends. `mnextWOSent`, `mnzerWOSent`: they are well-orders; RCA₀ derives that this says the same, and that N(M) is a linear order.
* **`covc_mnext_prv`: RCA₀ derives `covcSent ⟹ mnextSent`.** `mnzer_mo_prv`, `mnzer_fo_prv`: `mnzerSent ⟹ moSent`, `mnzerSent ⟹ foSent`.
* **`mnext_of_arrow`**: a theory above RCA₀ that derives `covcSent` or `ntSent` from one of `foSent`, `swSent`, `moSent` derives, with "N₀(M) is a well-order", that N(M) is a well-order.
* **`msep_of`**: so ACA₀ derives none of these six implications, *if* ACA₀ + `mnzerWOSent` does not derive `mnextWOSent`. `mnzer_consistent`: ACA₀ + `mnzerWOSent` does not derive the negation of `mnzerWOSent`.

**Not proved here: the hypothesis of `msep_of`.** It has the form of the hypothesis of `sep_of` in `RoadWeakBaseNextEpsSen`, with M in place of the canonical codes, and is to be had from the same two quoted theorems (Walsh, Theorem 3.1 of arXiv 2107.03521, and Gödel's second theorem), as described there.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase.Ksw (Exm covc_good_exm)
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Swo Wob.Fo NxE.Cvo
open LogicUnity.CrossRepo.WeakBase.NxE (aA ee rr ee_lt rr_lt)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The formulas -/

open Classical in
def dcAtM : DfO (n := 2) (k := 0) fun _ _ v _ => cAt (v 0) (v 1) := by unfold cAt; dfr [DfO.app2 dcE]
/-- **The comparison of notations**, by its clauses. -/
def dcWM : DfO (n := 2) (k := 0) fun _ _ v _ => cW (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cW a b)) (fun _ _ G a b => onum (CW (fun a b => ofnum (G a b)) a b))
    (by simp only [CW]; dfr [DfO.app2 dcAtM, dfEe.app1, dfRr.app1]) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by odd [ofn_cW.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cW_def])
    (fun _ _ G G' a b h => congrArg onum (CW_congr fun x y l => by rw [h _ _ l])))
/-- One expression of M from each class of ≡. -/
def dMn : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Mn (v 0 : 𝔐.N) := by unfold Mn; dfr [dMo.ap1, DfO.app2 dcE]
/-- "a is before b." -/
def dwLtM : Df (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.Cvo.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.Cvo.nLt; dfr [DfO.app2 dcWM]
/-- **"a is a notation in normal form."** -/
def dNFWM : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NFW (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R a => a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Mn (pd (tl a)))) ∨
      (hd a ≠ 0 ∧ a = NxE.sm (ee a) (rr a) ∧ (R (ee a) ∧ R (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)))
    (by simp only [aA, NxE.sm, ne_eq]; dfr [DfO.app2 dcWM, dfEe.app1, dfRr.app1, dMn.ap1])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nfw) (fun _ _ _ => nfw_def) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      by_cases k : hd x = 0
      · simp [k]
      · rw [h _ (ee_lt e k), h _ (rr_lt e)]
/-- "a is a notation below K." -/
def dN0M : Df (n := 1) (k := 0) fun 𝔐 _ v _ => N0 (v 0 : 𝔐.N) := by unfold N0 aA; dfr [dNFWM.ap1, dwLtM.ap2]

/-! ### The sentences -/

/-- No sequence of notations descends. -/
def dMnext : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.Cvo.nLt x y) dNFWM dwLtM
/-- No sequence of notations below K descends. -/
def dMnzer : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => N0 x) (E := fun _ _ x y => NxE.Cvo.nLt x y) dN0M dwLtM
/-- N is a linear order; N and N₀ are well-orders. -/
def dMnextlin : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Lin {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) :=
  .lin (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.Cvo.nLt x y) dNFWM dwLtM (fun _ _ => nfw_lin.dom) fun _ _ => nfw_lin.graph
def dMnextwo : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) :=
  .wo (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.Cvo.nLt x y) dNFWM dwLtM (fun _ _ => nfw_lin.dom) fun _ _ => nfw_lin.graph
def dMnzerwo : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) :=
  .wo (P := fun _ _ x => N0 x) (E := fun _ _ x y => NxE.Cvo.nLt x y) dN0M dwLtM (fun _ _ => n0_lin.dom) fun _ _ => n0_lin.graph
/-- **No sequence in N descends**, as a sentence. -/
def mnextSent : Sentence := dMnext.φ
/-- **No sequence in N₀ descends**, as a sentence. -/
def mnzerSent : Sentence := dMnzer.φ
def mnextLinSent : Sentence := dMnextlin.φ
/-- **N is a well-order**, as a sentence. -/
def mnextWOSent : Sentence := dMnextwo.φ
/-- **N₀ is a well-order**, as a sentence. -/
def mnzerWOSent : Sentence := dMnzerwo.φ
/-- **What the sentences say in a model of RCA₀.** -/
theorem tru_mnextSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mnextSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n) := dMnext.tru_iff 𝔐
theorem tru_mnzerSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mnzerSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n) := dMnzer.tru_iff 𝔐
theorem tru_mnextWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mnextWOSent ↔ WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := dMnextwo.tru_iff 𝔐
theorem tru_mnzerWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mnzerWOSent ↔ WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := dMnzerwo.tru_iff 𝔐

/-! ### The derivations -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem mnext_wo_iff : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) ↔ WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := by
    unfold NoDescent; simp only [NxE.Cvo.less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { nfw_lin with nd := h }, fun h => h.nd⟩
theorem mnzer_wo_iff : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) ↔ WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.Cvo.nLt x y) := by
    unfold NoDescent; simp only [NxE.Cvo.less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { n0_lin with nd := h }, fun h => h.nd⟩
end
/-- RCA₀ derives that N is a linear order, and that "no descent" says the same as "well-order" for N and for N₀. -/
theorem mnext_lin_prv : Prv RCA mnextLinSent := dMnextlin.prv fun _ _ => nfw_lin
theorem mnext_wo_prv : Prv RCA (mnextSent ⟺ mnextWOSent) := (dMnext.iff dMnextwo).prv fun _ _ => mnext_wo_iff
theorem mnzer_wo_prv : Prv RCA (mnzerSent ⟺ mnzerWOSent) := (dMnzer.iff dMnzerwo).prv fun _ _ => mnzer_wo_iff
/-- **RCA₀ derives: the covering of the canonical codes implies that no sequence of notations over M and K descends.** -/
theorem covc_mnext_prv : Prv RCA (covcSent ⟹ mnextSent) := prv_imp dCovc dMnext fun _ _ => next_of_covc
/-- The same from `ntSent`. -/
theorem nt_mnext_prv : Prv RCA (ntSent ⟹ mnextSent) := prv_imp dGnt dMnext fun _ _ w => next_of_covc (covc_of_cov (good_cov w))
/-- **RCA₀ derives: if no sequence of notations below K descends, then no sequence in M descends**, so Kruskal's theorem holds for the terms over c, g, h, f. -/
theorem mnzer_mo_prv : Prv RCA (mnzerSent ⟹ moSent) := prv_imp dMnzer dMoN fun _ _ => mo_of_n0
theorem mnzer_fo_prv : Prv RCA (mnzerSent ⟹ foSent) := prv_imp dMnzer dGfo fun _ _ w => fo_of_mo (mo_of_n0 w)
theorem mnext_nzer_prv : Prv RCA (mnextSent ⟹ mnzerSent) := prv_imp dMnext dMnzer fun _ _ => n0_of_next
/-- **All these well-orders hold in ℕ.** -/
theorem mnextSent_nat : Tru standard mnextSent ∧ Tru standard mnzerSent ∧ Tru standard mnextWOSent ∧ Tru standard mnzerWOSent := by
  have h := next_of_covc ((tru_covcSent _).mp covcSent_nat)
  exact ⟨(tru_mnextSent _).mpr h, (tru_mnzerSent _).mpr (n0_of_next h), (tru_mnextWOSent _).mpr (mnext_wo_iff.mp h), (tru_mnzerWOSent _).mpr (mnzer_wo_iff.mp (n0_of_next h))⟩

/-! ### What a derivation of the covering from Kruskal's theorem for c, g, h, f would give -/

/-- **In each theory T above RCA₀: if T derives `covcSent` or `ntSent` from `foSent`, `swSent` or `moSent`, then T with "N₀(M) is a well-order" derives "N(M) is a well-order".** -/
theorem mnext_of_arrow {T : Set Sentence} (t : RCA ⊆ T) {φ ψ : Sentence} (hφ : φ = foSent ∨ φ = swSent ∨ φ = moSent) (hψ : ψ = covcSent ∨ ψ = ntSent) (h : Prv T (φ ⟹ ψ)) :
    Prv (T ∪ {mnzerWOSent}) mnextWOSent := by
  refine prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mp (prv_iff.{0}.mp (prv_mid t (φ' := mnzerWOSent) (φ := φ) (ψ := ψ) (ψ' := mnextWOSent) ?_ h ?_) 𝔐 fun χ k => m χ (.inl k)) (m _ (.inr rfl))
  · rcases hφ with rfl | rfl | rfl
    · exact prv_imp dMnzerwo dGfo fun _ _ w => fo_of_mo (mo_of_n0 (mnzer_wo_iff.mpr w))
    · exact prv_imp dMnzerwo dGsw fun _ _ w => fo_sw (fo_of_mo (mo_of_n0 (mnzer_wo_iff.mpr w)))
    · exact prv_imp dMnzerwo dMoN fun _ _ w => mo_of_n0 (mnzer_wo_iff.mpr w)
  · rcases hψ with rfl | rfl
    · exact prv_imp dCovc dMnextwo fun _ _ w => mnext_wo_iff.mp (next_of_covc w)
    · exact prv_imp dGnt dMnextwo fun _ _ w => mnext_wo_iff.mp (next_of_covc (covc_of_cov (good_cov w)))
/-- **The separation, from one hypothesis**: if ACA₀ with "N₀(M) is a well-order" does not derive "N(M) is a well-order", then ACA₀ derives neither `covcSent` nor `ntSent` from `foSent`, `swSent` or `moSent`. The hypothesis is not proved here. -/
theorem msep_of (w : ¬ Prv (ACA ∪ {mnzerWOSent}) mnextWOSent) {φ ψ : Sentence} (hφ : φ = foSent ∨ φ = swSent ∨ φ = moSent) (hψ : ψ = covcSent ∨ ψ = ntSent) : ¬ Prv ACA (φ ⟹ ψ) :=
  fun h => w (mnext_of_arrow Set.subset_union_left hφ hψ h)
/-- The same for RCA₀. -/
theorem msep_of_rca (w : ¬ Prv (ACA ∪ {mnzerWOSent}) mnextWOSent) {φ ψ : Sentence} (hφ : φ = foSent ∨ φ = swSent ∨ φ = moSent) (hψ : ψ = covcSent ∨ ψ = ntSent) : ¬ Prv RCA (φ ⟹ ψ) :=
  fun h => msep_of w hφ hψ (h.mono Set.subset_union_left)
/-- **ACA₀ with "N₀(M) is a well-order" is consistent**: it holds in ℕ with all sets. -/
theorem mnzer_consistent : ¬ Prv (ACA ∪ {mnzerWOSent}) (∼mnzerWOSent) := by
  rw [prv_iff.{0}]
  intro h
  have := h standard (fun χ k => k.elim (aca_iff.mpr ⟨inferInstance, fun _ _ => Set.mem_univ _⟩ χ) fun k => by rw [Set.mem_singleton_iff.mp k]; exact mnextSent_nat.2.2.2)
  exact sat_not.mp this mnextSent_nat.2.2.2

end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.covc_mnext_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mnzer_fo_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mnext_of_arrow
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.msep_of
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mnzer_consistent
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mnextSent_nat
