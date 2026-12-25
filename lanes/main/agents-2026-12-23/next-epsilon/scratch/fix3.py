p='RoadWeakBaseNextEpsSen.lean'; s=open(p).read()
def r(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
r("def dnLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => nLt (v 0 : 𝔐.N) (v 1) := by unfold nLt; dfr [DfO.app2 dcW]",
  "/-- \"a is before b.\" -/\ndef dwLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.nLt; dfr [DfO.app2 dcW]")
r("a = sm (ee a) (rr a)","a = NxE.sm (ee a) (rr a)")
r("simp only [aA, sm, ne_eq]","simp only [aA, NxE.sm, ne_eq]")
r("unfold N0 aA; dfr [dNFW.ap1, dnLt.ap2]","unfold N0 aA; dfr [dNFW.ap1, dwLt.ap2]")
i=s.index("/-! ### The sentences -/")
s=s[:i]+"""/-! ### The sentences -/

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
    unfold NoDescent; simp only [less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { nfw_lin with nd := h }, fun h => h.nd⟩
theorem nzer_wo_iff : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ WO {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | N0 x} (relSet fun x y : 𝔐.N => NxE.nLt x y) := by
    unfold NoDescent; simp only [less_nLt, Set.mem_setOf_eq]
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
  refine Syn.prv_imp.mp (prv_mid t (φ := φ) (ψ := ψ) ?_ h ?_)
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
  have := h standard (mod_union.mpr ⟨aca_standard, mod_one.mpr nextSent_nat.2.2.2⟩)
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
"""
r("open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn NxE","open LogicUnity.CrossRepo.WeakBase.Ksw (Exm covc_good_exm)\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn NxE")
open(p,'w').write(s)
