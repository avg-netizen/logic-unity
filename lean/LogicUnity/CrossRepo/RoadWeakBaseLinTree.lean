import LogicUnity.CrossRepo.RoadWeakBaseLinDfn
import LogicUnity.CrossRepo.RoadWeakBaseFinSource

/-!
# WEAK BASE: trees, the embedding and KT(Σ) as formulas; from formulas to a derivation in RCA₀

* `dTr`, `dEmb`: the formulas for "t is a tree of Σ" and "s embeds in t" (four constants, four labels with three branches). They are the example for `Df.rec1`, `Df.rec2`: the term T is copied from `tr_iff`, `emb_iff`; `dff` finds its formula; the last argument says that T uses the relation only at smaller trees.
* `Df.good`, `Df.noDesc`, `Df.wo`: "each sequence has a good pair", "no sequence descends", "D is well-ordered by L", for definable D and L.
* `dKT`: KT(Σ).
* **`prv_imp`**: if κ says K and δ says D in every model of RCA₀, and K implies D in every model, then the sentence κ ⟹ δ is derivable from the axioms of RCA₀. Hypothesis and conclusion have separate formulas, each with its own `.sat`; so the sentence says what the theorem says, and is not just some true sentence.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### Trees and the embedding -/

def dsig4 {n k : ℕ} : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (sig4 : 𝔐.N) := .add (.add (.add .one .one) .one) .one

/-- **t is a tree of Σ.** -/
def dTr : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Tr (sig4 : 𝔐.N) sig4 (v 0) :=
  .rec1 (fun 𝔐 _ R t => (t = atom (tl t) ∧ tl t < sig4) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ lb t < sig4 ∧ R (t1 t) ∧ R (t2 t) ∧ R (t3 t))) (by dff [dsig4])
    (fun _ _ t => t) (fun _ _ => .var 0) (fun _ _ => sig_tr) (fun _ _ _ => tr_iff) fun 𝔐 _ R R' t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · rw [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]

/-- **s embeds in t.** -/
def dEmb : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Emb (v 0) (v 1) :=
  .rec2 (fun 𝔐 _ R s t => (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (R s (t1 t) ∨ R s (t2 t) ∨ R s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ R (t1 s) (t1 t) ∧ R (t2 s) (t2 t) ∧ R (t3 s) (t3 t))))) (by dff)
    (fun _ _ _ t => t) (fun _ _ => .var 1) (fun _ _ => sig_emb) (fun _ _ _ _ => emb_iff) fun 𝔐 _ R R' s t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · rw [h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e)]

/-! ### Sequences -/

section
variable {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} {E : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop}

/-- Each sequence in P has a good pair. -/
def Df.good (p : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (e : Df (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1)) : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {x : 𝔐.N | P 𝔐 x} (E 𝔐) :=
  (Df.allS (n := 0) (k := 0) (R := fun 𝔐 _ _ G _ => IsFun G.1 → (∀ n, P 𝔐 (Uni.vl G.1 n)) → ∃ i j, i < j ∧ E 𝔐 (Uni.vl G.1 i) (Uni.vl G.1 j))
    (.imp (.isFun 0) (.imp (.all (R := fun 𝔐 _ _ n V => P 𝔐 (Uni.vl (V 0).1 n)) (.ap1 p (.vl (.var 0) 0)))
      (.ex (R := fun 𝔐 _ _ i V => ∃ j, i < j ∧ E 𝔐 (Uni.vl (V 0).1 i) (Uni.vl (V 0).1 j)) (.ex (R := fun 𝔐 _ v j V => v 0 < j ∧ E 𝔐 (Uni.vl (V 0).1 (v 0)) (Uni.vl (V 0).1 j))
        (.and (.ltF (.var 1) (.var 0)) (.ap2 e (.vl (.var 1) 0) (.vl (.var 0) 0)))))))).cast fun 𝔐 _ _ _ =>
    ⟨fun h G g k => by have := h ⟨G, g.mem⟩ g; simp only [vl_val g] at this; exact this k, fun h G g k => by simp only [vl_val g] at k ⊢; exact h G.1 g k⟩

/-- No sequence in P descends. -/
def Df.noDesc (p : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (e : Df (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1)) :
    Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, P 𝔐 (f.val n)) ∧ ∀ n, E 𝔐 (f.val (n + 1)) (f.val n) :=
  (Df.exS (n := 0) (k := 0) (R := fun 𝔐 _ _ G _ => IsFun G.1 ∧ (∀ n, P 𝔐 (Uni.vl G.1 n)) ∧ ∀ n, E 𝔐 (Uni.vl G.1 (n + 1)) (Uni.vl G.1 n))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ n V => P 𝔐 (Uni.vl (V 0).1 n)) (.ap1 p (.vl (.var 0) 0)))
      (.all (R := fun 𝔐 _ _ n V => E 𝔐 (Uni.vl (V 0).1 (n + 1)) (Uni.vl (V 0).1 n)) (.ap2 e (.vl (.add (.var 0) .one) 0) (.vl (.var 0) 0)))))).not.cast fun 𝔐 _ _ _ => not_congr
    ⟨fun ⟨G, g, h⟩ => ⟨G.1, g, by simpa only [vl_val g] using h⟩, fun ⟨G, g, h⟩ => ⟨⟨G, g.mem⟩, g, by simpa only [vl_val g] using h⟩⟩

/-- D = {x | P x} with the order E is a linear order; D and E are sets in every model. -/
def Df.lin (p : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (e : Df (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1))
    (hp : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], {x : 𝔐.N | P 𝔐 x} ∈ 𝔐.sets) (he : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], relSet (E 𝔐) ∈ 𝔐.sets) : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Lin {x : 𝔐.N | P 𝔐 x} (relSet (E 𝔐)) :=
  (Df.and (.all (R := fun 𝔐 _ _ x _ => P 𝔐 x → ¬ E 𝔐 x x) (.imp (.ap1 p (.var 0)) (.not (.ap2 e (.var 0) (.var 0)))))
    (.and (.all (R := fun 𝔐 _ _ x _ => ∀ y z, P 𝔐 x → P 𝔐 y → P 𝔐 z → E 𝔐 x y → E 𝔐 y z → E 𝔐 x z) (.all (R := fun 𝔐 _ v y _ => ∀ z, P 𝔐 (v 0) → P 𝔐 y → P 𝔐 z → E 𝔐 (v 0) y → E 𝔐 y z → E 𝔐 (v 0) z)
        (.all (R := fun 𝔐 _ v z _ => P 𝔐 (v 1) → P 𝔐 (v 0) → P 𝔐 z → E 𝔐 (v 1) (v 0) → E 𝔐 (v 0) z → E 𝔐 (v 1) z)
          (.imp (.ap1 p (.var 2)) (.imp (.ap1 p (.var 1)) (.imp (.ap1 p (.var 0)) (.imp (.ap2 e (.var 2) (.var 1)) (.imp (.ap2 e (.var 1) (.var 0)) (.ap2 e (.var 2) (.var 0))))))))))
      (.all (R := fun 𝔐 _ _ x _ => ∀ y, P 𝔐 x → P 𝔐 y → E 𝔐 x y ∨ x = y ∨ E 𝔐 y x) (.all (R := fun 𝔐 _ v y _ => P 𝔐 (v 0) → P 𝔐 y → E 𝔐 (v 0) y ∨ v 0 = y ∨ E 𝔐 y (v 0))
        (.imp (.ap1 p (.var 1)) (.imp (.ap1 p (.var 0)) (.or (.ap2 e (.var 1) (.var 0)) (.or (.eqF (.var 1) (.var 0)) (.ap2 e (.var 0) (.var 1)))))))))).cast fun 𝔐 _ _ _ => by
    have l (x y : 𝔐.N) : Less (relSet (E 𝔐)) x y ↔ E 𝔐 x y := mem_relSet
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨hp 𝔐, he 𝔐, by simpa only [l, Set.mem_setOf_eq] using a, by simpa only [l, Set.mem_setOf_eq] using b, by simpa only [l, Set.mem_setOf_eq] using c⟩
    · intro h
      exact ⟨by simpa only [l, Set.mem_setOf_eq] using h.irr, by simpa only [l, Set.mem_setOf_eq] using h.tr, by simpa only [l, Set.mem_setOf_eq] using h.tot⟩

/-- D = {x | P x} with the order E is a well-order. -/
def Df.wo (p : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (e : Df (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1))
    (hp : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], {x : 𝔐.N | P 𝔐 x} ∈ 𝔐.sets) (he : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], relSet (E 𝔐) ∈ 𝔐.sets) : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | P 𝔐 x} (relSet (E 𝔐)) :=
  ((Df.lin p e hp he).and (.noDesc p e)).cast fun 𝔐 _ _ _ => by
    have l (x y : 𝔐.N) : Less (relSet (E 𝔐)) x y ↔ E 𝔐 x y := mem_relSet
    exact ⟨fun ⟨a, b⟩ => { a with nd := by unfold NoDescent; simpa only [l, Set.mem_setOf_eq] using b }, fun h => ⟨h.toLin, by have := h.nd; unfold NoDescent at this; simpa only [l, Set.mem_setOf_eq] using this⟩⟩
end

/-- **KT(Σ)**: each sequence of trees of Σ has a good pair. -/
def dKT : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => KT 𝔐 sig4 sig4 := .good dTr dEmb

/-! ### From all models to a derivation -/

/-- What a sentence that is given by `Df` says. -/
theorem Df.tru_iff {K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Prop} (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 κ.φ ↔ K 𝔐 := κ.sat 𝔐 _ _
/-- **What holds in all models of RCA₀ is derivable.** -/
theorem Df.prv {K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Prop} (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], K 𝔐) : Prv RCA κ.φ :=
  prv_iff.{0}.mpr fun 𝔐 m => by haveI := rca_iff.mp m; exact (κ.tru_iff 𝔐).mpr (h 𝔐)
/-- **An implication between two statements with formulas is derivable.** -/
theorem prv_imp {K D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Prop} (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (δ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => D 𝔐) (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], K 𝔐 → D 𝔐) :
    Prv RCA (κ.φ ⟹ δ.φ) := (κ.imp δ).prv h

end
end LogicUnity.CrossRepo.WeakBase.Uni
