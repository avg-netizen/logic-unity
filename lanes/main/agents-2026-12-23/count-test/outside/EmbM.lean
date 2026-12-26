import OnNat

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The rest of the count, as one statement on models of ACA₀.** `Emb R`: in each model of ACA₀ with true arithmetic, for each run V for the pattern C_k over the empty structure, there is a map f,
given by a set, that sends the order R k strictly increasing into the sums over the union of the run. No property of f or of the run beyond this is needed, and no least element, well-order or chain
occurs in it. `core_two_of_emb`: if R codes the orders C_k^∞ and `Emb R` holds, then the core of R₂⁺ has order type `pto 2`. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)
open BMSBounds.RealSubmodel (Family model)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {M : Str} [T : Tru M] [Th0 M]

/-- The pattern C_k exists. -/
theorem ck_ex (n : Num M) : ∃ V₀, CkM V₀ ∧ Ops.ln (Ops.cp 1 V₀) = n := by
  have a1 := dt_pr (M := M); have a2 := dt_sg (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨w, w1, w2⟩ := seq_ex (M := M) (F := fun i => i) (Dt.last _) n
  have g : ∀ i, below i (Ops.ln w) → Ops.gt w i = i := fun i hi => w2 i (w1 ▸ hi)
  have inj : Inj w := fun i j hij hj e => by
    have hj : below j (Ops.ln w) := hj
    rw [g i (lt_tr _ _ _ hij hj), g j hj] at e; exact num_irr j (by rw [e] at hij; exact hij)
  obtain ⟨b, hb⟩ := bd_l w
  obtain ⟨c, c1, c2⟩ := mx_ex n b
  obtain ⟨p, hp⟩ := fin2_ex (R := fun x t => ∃ y, (Ops.lt x y ∧ Ops.lt y n) ∧ t = Ops.sg y) (by dn) c (by
    rintro x _ ⟨y, ⟨k1, k2⟩, rfl⟩
    have k3 : below y (Ops.ln w) := by rw [show Ops.ln w = n from w1]; exact k2
    exact ⟨lt_tr _ _ _ (lt_tr _ _ _ k1 k2) c1, lt_tr _ _ _ (by have := hb y k3; rwa [g y k3] at this) c2⟩)
  obtain ⟨q, hq⟩ := fin2_ex (R := fun x y => Ops.lt x y ∧ Ops.lt y n) (by dn) n fun x y k => ⟨lt_tr _ _ _ k.1 k.2, k.2⟩
  obtain ⟨V, h0, h1, h2, h3, h4, h5⟩ := mk6 n w p q o o
  have ql' : ∀ x y, ql V x y ↔ Ops.lt x y ∧ Ops.lt y n := fun x y => by
    unfold ql; rw [h1]
    constructor
    · rintro ⟨i, j, hij, hj, rfl, rfl⟩
      rw [g j hj, g i (lt_tr _ _ _ hij hj)]; exact ⟨hij, w1 ▸ hj⟩
    · rintro ⟨h, h'⟩
      have h' : below y (Ops.ln w) := by rw [show Ops.ln w = n from w1]; exact h'
      exact ⟨x, y, h, h', g x (lt_tr _ _ _ h h'), g y h'⟩
  refine ⟨V, ⟨by rw [h1]; exact inj, ?_, fun x t => ?_, fun x y => ?_, fun x y k => ?_, fun x k => ?_⟩, by rw [h1]; exact w1⟩
  · unfold nw; rw [h0, h1]; intro k
    obtain ⟨i, hi, e⟩ := (mem_pl _ _).1 k
    rw [g i hi] at e
    exact num_irr n (by have : below i n := w1 ▸ hi; rwa [e] at this)
  · unfold p1; rw [h2, hp]; exact exists_congr fun y => and_congr_left fun _ => (ql' x y).symm
  · unfold p2; rw [h3, hq]; exact (ql' x y).symm
  · unfold px at k; rw [h4] at k; exact ho _ k
  · unfold mu at k; rw [h5] at k; exact ho _ k

/-- A run for C_k exists. -/
theorem ck_run {V₀ : Num M} (h : CkM V₀) : ∃ V, Run (emS M) V₀ V := by
  have hN := em_mod (M := M)
  obtain ⟨Rs, dR, room, res⟩ := split hN.dN hN.fre
  obtain ⟨V, dV, v0, ok, nr⟩ := run_ex dR hN.dN hN.gd room h.sta
  exact ⟨V, hN.dN, hN.gd, dV, v0, fun n => (ok n).1, _, dt_en, fun t m => (en_fair t m).imp fun n q => ⟨q.1, by rw [q.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, fun n => (ok n).2⟩
end

/-- **What remains of the count.** -/
def Emb (R : ℕ → ℕ → ℕ → Prop) : Prop := ∀ (k : ℕ) (M : Str) [Tru M] [Th0 M] (V₀ : Num M) (V : Num M → Num M), CkM V₀ → Ops.ln (Ops.cp 1 V₀) = nm M k → Run (emS M) V₀ V →
  ∃ f : Num M → Num M, Dt₁ f ∧ ∀ x y, sr₂ M (fun x y => R k x y ∧ x ≠ y) x y → SL (frS (emS M) V) (f x) (f y)

theorem count_emb {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ k, Ari₂ fun x y => R k x y ∧ x ≠ y) (h : Emb R) : CountT R := fun k => by
  obtain ⟨p, hp⟩ := (hR k).out
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P w => p.holds (M := M) P w) ⟨_, fun _ _ _ => Iff.rfl⟩
  have rd : ∀ (M : Str) [Tru M] (x y : Num M), Rel M φ x y ↔ sr₂ M (fun x y => R k x y ∧ x ≠ y) x y := fun M T x y => (h2 M x y).trans (sr_iff (M := M) hp ![x, y])
  refine ⟨φ, h1, fun x y => (h2 fullModel x y).trans (hp _), fun M hm T P => ?_⟩
  obtain ⟨C, TC, HC, hP, -, wf⟩ := ck_wf hm k P
  refine ⟨C, hP, fun Q ⟨x, hx⟩ => ?_⟩
  obtain ⟨V₀, c, l⟩ := ck_ex (nm (model C) k)
  obtain ⟨V, r⟩ := ck_run c
  obtain ⟨f, df, hf⟩ := h k (model C) V₀ V c l r
  have w := wf _ c l _ r
  have dQ := mem_dn (M := model C) Q
  by_cases ex : ∃ l, PT (frS (emS (model C)) V) l ∧ ∃ x, member x Q ∧ l = f x
  · obtain ⟨_, -, ⟨y, y2, rfl⟩, y3⟩ := list_wf r.dnF w r.invF.lin (Q := fun l => ∃ x, member x Q ∧ l = f x) (by dn) ex
    exact ⟨y, y2, fun z hz hq => y3 _ (hf z y ((rd (model C) z y).1 hz)) ⟨z, hq, rfl⟩⟩
  · exact ⟨x, hx, fun z hz hq => ex ⟨f x, (hf z x ((rd (model C) z x).1 hz)).2.1, x, hx, rfl⟩⟩

theorem codes_ari {R : ℕ → ℕ → ℕ → Prop} (h : Codes R) (k : ℕ) : Ari₂ fun x y => R k x y ∧ x ≠ y := by
  exact ari₂ (comp_and (comp_comp h.1 (f := fun p : ℕ × ℕ => (k, p.1, p.2)) ((Primrec.const k).pair (Primrec.fst.pair Primrec.snd)).to_comp)
    (PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst Primrec.snd)).not)

/-- **From the embeddings: the order type of the core of R₂⁺ is the ordinal of Π¹₂-CA₀.** -/
theorem core_two_of_emb {R : ℕ → ℕ → ℕ → Prop} (h : Codes R) (e : Emb R) : LogicUnity.Strength.HasType (fun x y : LogicUnity.OrderThree.Core 2 true => x < y) (pto 2) :=
  core_two (derivations_true (count_emb (codes_ari h) e)) h

#print axioms ck_ex
#print axioms count_emb
#print axioms core_two_of_emb
end QiOutside
