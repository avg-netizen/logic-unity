import LogicUnity.CrossRepo.RoadWeakBaseNextEpsMap
import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff

/-!
# WEAK BASE, from the covering to the next epsilon number, part 3: the sentences, derivations in RCA₀, and the separation from one hypothesis

N: the nested Cantor normal forms over the canonical codes and one more point K above them (`RoadWeakBaseNextEpsNot`). N₀: its part below K, the same system over the codes alone (`n0_iff`).
* `nextSent`, `nzerSent`: no sequence in N, in N₀, descends. `nextWOSent`, `nzerWOSent`: N, N₀ is a well-order; RCA₀ derives that this says the same (`next_wo_prv`, `nzer_wo_prv`) and that N is a linear order (`next_lin_prv`).
* **`sw_next_prv`: RCA₀ derives `swSent ⟹ nextSent`**; `fo_next_prv`, **`covc_next_prv`**, `nt_next_prv`: the same from `foSent`, from the covering principle `covcSent` and from `ntSent`.
* `nzer_nd_prv`, `nzer_gf_prv`: RCA₀ derives `nzerSent ⟹ ndSent` and `nzerSent ⟹ gfSent`.
* **`next_of_arrow`**: a theory above RCA₀ that derives one of `swSent`, `foSent`, `covcSent`, `ntSent` from one of `gfSent`, `ndSent`, `codSent` derives, with "N₀ is a well-order", that N is a well-order.
* **`sep_of`**: so none of these twelve implications is derivable in ACA₀, *if* ACA₀ + `nzerWOSent` does not derive `nextWOSent`. `nzer_consistent`: ACA₀ + `nzerWOSent` does not derive the negation of `nzerWOSent`; it holds in ℕ.

**Not proved here: the hypothesis of `sep_of`.** It follows from two quoted theorems.
1. J. Walsh, *Reflection ranks via infinitary derivations*, arXiv 2107.03521, Theorem 3.1 (proved as Lemma 4.2), in ACA₀: for a notation α and each γ < α, ACA₀ + WO(ε_α) proves that ACA₀ + WO(ε_γ) is Π¹₁-sound, hence consistent. His ε_α consists of the nested Cantor normal forms
   over 0 and elements ε_a, a in the order, compared as a and b. Take the codes with K and a further point K′ on top, α = K′ and γ = K: the terms below ε_K′ are N, those below ε_K are N₀. His notations need formulas with bounded quantifiers and a proof in elementary arithmetic
   that the order is linear; Lean gives a derivation in RCA₀. By hand: an isomorphic copy, in which each point carries the computations that show the order to be linear up to that point, meets this, and RCA₀ proves the isomorphism.
2. Gödel's second theorem for ACA₀ + `nzerWOSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase.Ksw (Exm covc_good_exm)
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn NxE

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The formulas -/

open Classical in
def dfEe : DfF (n := 1) (k := 0) fun _ _ v _ => ee (v 0) := by unfold ee; dfr
open Classical in
def dfRr : DfF (n := 1) (k := 0) fun _ _ v _ => rr (v 0) := by unfold rr; dfr
def dfVA : DfF (n := 1) (k := 0) fun _ _ v _ => vA (v 0) := by unfold vA; exact dcp.app2 .zero (dfSrcT.app1 (.pd (.var 0)))
open Classical in
def dcAt : DfO (n := 2) (k := 0) fun _ _ v _ => cAt (v 0) (v 1) := by unfold cAt; dfr [DfO.app2 dcE, dfVA.app1]
/-- **The comparison of notations**, by its clauses. -/
def dcW : DfO (n := 2) (k := 0) fun _ _ v _ => cW (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cW a b)) (fun _ _ G a b => onum (CW (fun a b => ofnum (G a b)) a b))
    (by simp only [CW]; dfr [DfO.app2 dcAt, dfEe.app1, dfRr.app1]) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by odd [ofn_cW.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cW_def])
    (fun _ _ G G' a b h => congrArg onum (CW_congr fun x y l => by rw [h _ _ l])))
/-- "a is before b." -/
def dwLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.nLt; dfr [DfO.app2 dcW]
/-- **"a is a notation in normal form."** -/
def dNFW : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NFW (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R a => a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
      (hd a ≠ 0 ∧ a = NxE.sm (ee a) (rr a) ∧ (R (ee a) ∧ R (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)))
    (by simp only [aA, NxE.sm, ne_eq]; dfr [DfO.app2 dcW, dfEe.app1, dfRr.app1, dCod.ap1])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nfw) (fun _ _ _ => nfw_def) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      by_cases k : hd x = 0
      · simp [k]
      · rw [h _ (ee_lt e k), h _ (rr_lt e)]
/-- "a is a notation below K." -/
def dN0 : Df (n := 1) (k := 0) fun 𝔐 _ v _ => N0 (v 0 : 𝔐.N) := by unfold N0 aA; dfr [dNFW.ap1, dwLt.ap2]

/-! ### The sentences -/

/-- No sequence of notations descends. -/
def dNext : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.nLt x y) dNFW dwLt
/-- No sequence of notations below K descends. -/
def dNzer : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => N0 x) (E := fun _ _ x y => NxE.nLt x y) dN0 dwLt
/-- N is a linear order; N and N₀ are well-orders. -/
def dNextLin : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Lin {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.nLt x y) :=
  .lin (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.nLt x y) dNFW dwLt (fun _ _ => nfw_lin.dom) fun _ _ => nfw_lin.graph
def dNextWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.nLt x y) :=
  .wo (P := fun _ _ x => NFW x) (E := fun _ _ x y => NxE.nLt x y) dNFW dwLt (fun _ _ => nfw_lin.dom) fun _ _ => nfw_lin.graph
def dNzerWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) :=
  .wo (P := fun _ _ x => N0 x) (E := fun _ _ x y => NxE.nLt x y) dN0 dwLt (fun _ _ => n0_lin.dom) fun _ _ => n0_lin.graph
/-- **No sequence in N descends**, as a sentence. -/
def nextSent : Sentence := dNext.φ
/-- **No sequence in N₀ descends**, as a sentence. -/
def nzerSent : Sentence := dNzer.φ
def nextLinSent : Sentence := dNextLin.φ
/-- **N is a well-order**, as a sentence. -/
def nextWOSent : Sentence := dNextWO.φ
/-- **N₀ is a well-order**, as a sentence. -/
def nzerWOSent : Sentence := dNzerWO.φ
/-- **What the sentences say in a model of RCA₀.** -/
theorem tru_nextSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 nextSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n) := dNext.tru_iff 𝔐
theorem tru_nzerSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 nzerSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n) := dNzer.tru_iff 𝔐
theorem tru_nextWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 nextWOSent ↔ WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := dNextWO.tru_iff 𝔐
theorem tru_nzerWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 nzerWOSent ↔ WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := dNzerWO.tru_iff 𝔐

/-! ### The derivations -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem next_wo_iff : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ WO {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | NFW x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
    unfold NoDescent; simp only [NxE.less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { nfw_lin with nd := h }, fun h => h.nd⟩
theorem nzer_wo_iff : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
    unfold NoDescent; simp only [NxE.less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { n0_lin with nd := h }, fun h => h.nd⟩
end
/-- RCA₀ derives that N is a linear order, and that "no descent" says the same as "well-order" for N and for N₀. -/
theorem next_lin_prv : Prv RCA nextLinSent := dNextLin.prv fun _ _ => nfw_lin
theorem next_wo_prv : Prv RCA (nextSent ⟺ nextWOSent) := (dNext.iff dNextWO).prv fun _ _ => next_wo_iff
theorem nzer_wo_prv : Prv RCA (nzerSent ⟺ nzerWOSent) := (dNzer.iff dNzerWO).prv fun _ _ => nzer_wo_iff
/-- **RCA₀ derives: Kruskal's theorem for the terms over c, g, h, f with exchange of the two places of h implies that no sequence of notations below the next epsilon number descends.** -/
theorem sw_next_prv : Prv RCA (swSent ⟹ nextSent) := prv_imp dGsw dNext fun _ _ => next_of_sw
/-- **The same from the usual embedding, from the covering of canonical codes, and from `ntSent`.** -/
theorem fo_next_prv : Prv RCA (foSent ⟹ nextSent) := prv_imp dGfo dNext fun _ _ w => next_of_sw (fo_sw w)
theorem covc_next_prv : Prv RCA (covcSent ⟹ nextSent) := prv_imp dCovc dNext fun _ _ w => next_of_sw (covc_good_exm w)
theorem nt_next_prv : Prv RCA (ntSent ⟹ nextSent) := prv_imp dGnt dNext fun _ _ w => next_of_sw (covc_good_exm (covc_of_cov (good_cov w)))
/-- **RCA₀ derives: if no sequence of notations below K descends, then no sequence of canonical codes descends.** -/
theorem nzer_nd_prv : Prv RCA (nzerSent ⟹ ndSent) := prv_imp dNzer dNd fun _ _ => cod_of_n0
theorem nzer_gf_prv : Prv RCA (nzerSent ⟹ gfSent) := prv_imp dNzer dGgf fun _ _ w => Wob.nd_good_tgf (cod_of_n0 w)
theorem next_nzer_prv : Prv RCA (nextSent ⟹ nzerSent) := prv_imp dNext dNzer fun _ _ => n0_of_next
/-- **All these well-orders hold in ℕ.** -/
theorem nextSent_nat : Tru standard nextSent ∧ Tru standard nzerSent ∧ Tru standard nextWOSent ∧ Tru standard nzerWOSent := by
  have h := next_of_sw ((tru_swSent _).mp swSent_nat)
  exact ⟨(tru_nextSent _).mpr h, (tru_nzerSent _).mpr (n0_of_next h), (tru_nextWOSent _).mpr (next_wo_iff.mp h), (tru_nzerWOSent _).mpr (nzer_wo_iff.mp (n0_of_next h))⟩

/-! ### What a derivation of the covering from the well-order would give -/

/-- Implications in a theory T above RCA₀: from φ' ⟹ φ and ψ ⟹ ψ' in RCA₀ and φ ⟹ ψ in T to φ' ⟹ ψ' in T. -/
theorem prv_mid {T : Set Sentence} (t : RCA ⊆ T) {φ φ' ψ ψ' : Sentence} (a : Prv RCA (φ' ⟹ φ)) (h : Prv T (φ ⟹ ψ)) (b : Prv RCA (ψ ⟹ ψ')) : Prv T (φ' ⟹ ψ') := by
  rw [prv_iff.{0}] at a h b ⊢
  exact fun 𝔐 m => sat_imp.mpr fun p => sat_imp.mp (b 𝔐 fun χ k => m χ (t k)) (sat_imp.mp (h 𝔐 m) (sat_imp.mp (a 𝔐 fun χ k => m χ (t k)) p))
/-- **In each theory T above RCA₀: if T derives one of `swSent`, `foSent`, `covcSent`, `ntSent` from `gfSent`, `ndSent` or `codSent`, then T with "N₀ is a well-order" derives "N is a well-order".** -/
theorem next_of_arrow {T : Set Sentence} (t : RCA ⊆ T) {φ ψ : Sentence} (hφ : φ = gfSent ∨ φ = ndSent ∨ φ = codSent) (hψ : ψ = swSent ∨ ψ = foSent ∨ ψ = covcSent ∨ ψ = ntSent) (h : Prv T (φ ⟹ ψ)) :
    Prv (T ∪ {nzerWOSent}) nextWOSent := by
  refine prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mp (prv_iff.{0}.mp (prv_mid t (φ' := nzerWOSent) (φ := φ) (ψ := ψ) (ψ' := nextWOSent) ?_ h ?_) 𝔐 fun χ k => m χ (.inl k)) (m _ (.inr rfl))
  · rcases hφ with rfl | rfl | rfl
    · exact prv_imp dNzerWO dGgf fun _ _ w => Wob.nd_good_tgf (cod_of_n0 (nzer_wo_iff.mpr w))
    · exact prv_imp dNzerWO dNd fun _ _ w => cod_of_n0 (nzer_wo_iff.mpr w)
    · exact prv_imp dNzerWO dWO fun 𝔐 _ w => by
        have h := cod_of_n0 (nzer_wo_iff.mpr w)
        exact { cod_lin with nd := by unfold NoDescent; simpa only [less_cod, Set.mem_setOf_eq] using h }
  · rcases hψ with rfl | rfl | rfl | rfl
    · exact prv_imp dGsw dNextWO fun _ _ w => next_wo_iff.mp (next_of_sw w)
    · exact prv_imp dGfo dNextWO fun _ _ w => next_wo_iff.mp (next_of_sw (fo_sw w))
    · exact prv_imp dCovc dNextWO fun _ _ w => next_wo_iff.mp (next_of_sw (covc_good_exm w))
    · exact prv_imp dGnt dNextWO fun _ _ w => next_wo_iff.mp (next_of_sw (covc_good_exm (covc_of_cov (good_cov w))))
/-- **The separation, from one hypothesis**: if ACA₀ with "N₀ is a well-order" does not derive "N is a well-order", then ACA₀ derives none of the twelve implications from `gfSent`, `ndSent`, `codSent` to `swSent`, `foSent`, `covcSent`, `ntSent`.
The hypothesis is not proved here; the header says where it comes from. -/
theorem sep_of (w : ¬ Prv (ACA ∪ {nzerWOSent}) nextWOSent) {φ ψ : Sentence} (hφ : φ = gfSent ∨ φ = ndSent ∨ φ = codSent) (hψ : ψ = swSent ∨ ψ = foSent ∨ ψ = covcSent ∨ ψ = ntSent) : ¬ Prv ACA (φ ⟹ ψ) :=
  fun h => w (next_of_arrow Set.subset_union_left hφ hψ h)
/-- The same for RCA₀. -/
theorem sep_of_rca (w : ¬ Prv (ACA ∪ {nzerWOSent}) nextWOSent) {φ ψ : Sentence} (hφ : φ = gfSent ∨ φ = ndSent ∨ φ = codSent) (hψ : ψ = swSent ∨ ψ = foSent ∨ ψ = covcSent ∨ ψ = ntSent) : ¬ Prv RCA (φ ⟹ ψ) :=
  fun h => sep_of w hφ hψ (h.mono Set.subset_union_left)
/-- **ACA₀ with "N₀ is a well-order" is consistent**: it holds in ℕ with all sets. -/
theorem nzer_consistent : ¬ Prv (ACA ∪ {nzerWOSent}) (∼nzerWOSent) := by
  rw [prv_iff.{0}]
  intro h
  have := h standard (fun χ k => k.elim (aca_iff.mpr ⟨inferInstance, fun _ _ => Set.mem_univ _⟩ χ) fun k => by rw [Set.mem_singleton_iff.mp k]; exact nextSent_nat.2.2.2)
  exact sat_not.mp this nextSent_nat.2.2.2

end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.sw_next_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.covc_next_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_next_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nzer_nd_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.sep_of
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nzer_consistent
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nextSent_nat
