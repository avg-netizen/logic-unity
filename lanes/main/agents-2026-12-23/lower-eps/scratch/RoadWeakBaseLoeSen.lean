import RoadWeakBaseLoeMap

/-!
# WEAK BASE: RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below ε₀ descends

* `epsSent`: no sequence of Cantor normal forms below ε₀ descends; `tru_epsSent` says what it states in a model of RCA₀, `RoadWeakBaseLoeStd` that on ℕ these notations are the ordinals below ε₀. `epsWOSent`: they are a well-order; `eps_wo_prv`: RCA₀ derives that the two are equivalent.
* **`nd_eps_prv`**: RCA₀ derives `ndSent ⟹ epsSent`. `lsrc_eps_prv`, `cod_eps_prv`: the same from "no sequence of legal sources descends" and from "the canonical codes are a well-order".
* **`epsMapSent`, `eps_map_prv`**: RCA₀ derives that some function takes each notation to a canonical code and keeps the order in both directions.
* `epsSent_nat`: true in ℕ. `erevSent_not`: with the order reversed RCA₀ refutes the sentence, so there are notations, and infinitely many.

Only these derivations are proved here; whether RCA₀ derives `epsSent` itself is not a subject of this file.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- "a is before b", for notations. -/
def dnLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => nLt (v 0 : 𝔐.N) (v 1) := by unfold nLt; dfr [DfO.app2 dcN]
/-- **"x is a Cantor normal form."** -/
def dNF : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NF (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => x = 0 ∨ x = om (ex x) (co x) (re x) ∧ R (ex x) ∧ R (re x) ∧ Below (ex x) (re x)) (by unfold Below; dfr [DfF.om, DfF.ex', DfF.co, DfF.re, DfO.app2 dcN])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nf) (fun _ _ _ => nf_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (ex_lt e), h _ (re_lt e)]

/-- No sequence of notations below ε₀ descends. -/
def dEps : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => NF x) (E := fun _ _ x y => nLt x y) dNF dnLt
/-- **No sequence of Cantor normal forms below ε₀ descends**, as a sentence. -/
def epsSent : Sentence := dEps.φ
/-- **What `epsSent` says in a model of RCA₀.** -/
theorem tru_epsSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 epsSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := dEps.tru_iff 𝔐

/-- The notations with their order are a well-order. -/
def dEpsWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | NF x} (relSet fun x y : 𝔐.N => nLt x y) :=
  .wo (P := fun _ _ x => NF x) (E := fun _ _ x y => nLt x y) dNF dnLt (fun _ _ => eps_lin.dom) fun _ _ => eps_lin.graph
/-- **The notations below ε₀ are a well-order**, as a sentence. -/
def epsWOSent : Sentence := dEpsWO.φ
theorem tru_epsWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 epsWOSent ↔ WO {x : 𝔐.N | NF x} (relSet fun x y : 𝔐.N => nLt x y) := dEpsWO.tru_iff 𝔐
/-- RCA₀ derives: no sequence of notations descends iff they are a well-order. -/
theorem eps_wo_prv : Prv RCA (epsSent ⟺ epsWOSent) := (dEps.iff dEpsWO).prv fun 𝔐 _ => by
  have e : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) ↔ NoDescent {x : 𝔐.N | NF x} (relSet fun x y : 𝔐.N => nLt x y) := by
    unfold NoDescent; simp only [less_nLt, Set.mem_setOf_eq]
  exact e.trans ⟨fun h => { eps_lin with nd := h }, fun h => h.nd⟩

/-! ### The derivations -/

/-- **RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below ε₀ descends.** -/
theorem nd_eps_prv : Prv RCA (ndSent ⟹ epsSent) := prv_imp dNd dEps fun _ _ => eps_nd_cod
/-- **RCA₀ derives: if no sequence of legal sources descends, then no sequence of notations below ε₀ descends.** -/
theorem lsrc_eps_prv : Prv RCA (lsrcSent ⟹ epsSent) := prv_imp dLsrc dEps fun _ _ => eps_nd_src
/-- **RCA₀ derives: if the canonical codes are a well-order, then the notations below ε₀ are one.** -/
theorem cod_eps_prv : Prv RCA (codSent ⟹ epsWOSent) := prv_imp dWO dEpsWO fun 𝔐 _ w => by
  have h := w.nd
  unfold NoDescent at h; simp only [less_cod, Set.mem_setOf_eq] at h
  exact { eps_lin with nd := by unfold NoDescent; simpa only [less_nLt, Set.mem_setOf_eq] using eps_nd_cod h }

/-! ### The map, as a sentence -/

/-- Some function takes each notation to a canonical code and keeps the order in both directions. -/
def dEpsMap : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ G : 𝔐.sets, IsFun G.1 ∧ (∀ a, NF a → Cod (vl G.1 a)) ∧ ∀ a b, NF a → NF b → (cLt (vl G.1 a) (vl G.1 b) ↔ nLt a b) :=
  .exS (n := 0) (k := 0) (R := fun 𝔐 _ _ G _ => IsFun G.1 ∧ (∀ a, NF a → Cod (vl G.1 a)) ∧ ∀ a b, NF a → NF b → (cLt (vl G.1 a) (vl G.1 b) ↔ nLt a b))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ a V => NF a → Cod (vl (V 0).1 a)) (.imp (.ap1 dNF (.var 0)) (.ap1 dCod (.vl (.var 0) 0))))
      (.all (R := fun 𝔐 _ _ a V => ∀ b, NF a → NF b → (cLt (vl (V 0).1 a) (vl (V 0).1 b) ↔ nLt a b)) (.all (R := fun 𝔐 _ v b V => NF (v 0) → NF b → (cLt (vl (V 0).1 (v 0)) (vl (V 0).1 b) ↔ nLt (v 0) b))
        (.imp (.ap1 dNF (.var 1)) (.imp (.ap1 dNF (.var 0)) (.iff (.ap2 dcLt (.vl (.var 1) 0) (.vl (.var 0) 0)) (.ap2 dnLt (.var 1) (.var 0)))))))))
def epsMapSent : Sentence := dEpsMap.φ
/-- **What `epsMapSent` says in a model of RCA₀.** -/
theorem tru_epsMapSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 epsMapSent ↔ ∃ G : 𝔐.sets, IsFun G.1 ∧ (∀ a, NF a → Cod (vl G.1 a)) ∧ ∀ a b, NF a → NF b → (cLt (vl G.1 a) (vl G.1 b) ↔ nLt a b) := dEpsMap.tru_iff 𝔐
/-- **RCA₀ derives: the notations below ε₀ go into the canonical codes, with the order kept in both directions.** -/
theorem eps_map_prv : Prv RCA epsMapSent := dEpsMap.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = epsT x) := ⟨relSet_mem (by rdd [fn_epsT.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : vl (relSet fun x y : 𝔐.N => y = epsT x) x = epsT x := (vl_val f x).trans (mem_relSet (R := fun x y => y = epsT x).mp (f.pair_val x))
  refine ⟨⟨_, f.mem⟩, f, fun a h => ?_, fun a b h k => ?_⟩
  · rw [g]; exact cod_eps h
  · rw [g, g]; exact cLt_eps h k

/-! ### Controls -/

/-- **True in ℕ.** -/
theorem epsSent_nat : Tru standard epsSent := (tru_epsSent _).mpr (eps_nd_cod ((tru_ndSent _).mp lsrcSent_nat.2))

/-- No sequence of notations ascends. -/
def dErev : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ x => NF x) (E := fun _ _ x y => nLt y x) dNF (.ap2 (P := fun _ _ x y => nLt x y) dnLt (.var 1) (.var 0))
def erevSent : Sentence := dErev.φ
/-- **With the order reversed the sentence is refuted in RCA₀**, by the notations 1, 2, 3, …. -/
theorem erevSent_not : Prv RCA (∼erevSent) := dErev.not.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = om 0 x 0) := ⟨relSet_mem (by unfold om; rdd), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = om 0 x 0 := mem_relSet (R := fun x y => y = om 0 x 0).mp (f.pair_val x)
  refine fun h => h ⟨_, f, fun n => by rw [g]; exact nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩, fun n => ?_⟩
  rw [g, g, nLt, cN_om, cO_lt.mpr (lt_succ_self n), show cN (0 : 𝔐.N) 0 = .eq by rw [cN_def]; simp]; rfl
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nd_eps_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.eps_map_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.erevSent_not
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.epsSent_nat
