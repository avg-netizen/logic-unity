import WitnessSide

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**With one more true Σ¹₁ sentence, a witness has a name.** R e is a computable family of relations. Each Σ¹₁ sentence has the form "C is not well-founded" with C computable (Kleene's normal form, not
used here). Let `theory n` (Π¹ₙ comprehension), true arithmetic and one true sentence of this form prove "for some e, R e is well-founded". Then there is a number e such that `theory n`, true
arithmetic and one true sentence of this form prove "R e is well-founded" (`names`). So the Π¹₁ consequences of the theory with all true Σ¹₁ sentences have the numerical existence property, and in
particular the disjunction property (`disj`).

`named`: a computable well-founded relation with ranks below some β < `pto n` is proved to be well-founded from one true Σ¹₁ sentence. `fm_of`: arithmetical formulas of the outside language are
formulas of ours, so true arithmetic decides them. -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### 1. Arithmetical formulas -/
section trans
variable {B G : SortContext sig} {n : ℕ}
mutual
def tsz : {r : sig.SortSymbol} → Term sig B G r → ℕ
  | _, .bvar _ => 0
  | _, .fvar _ => 0
  | _, .app _ s => asz s + 1
def asz : {l : List sig.SortSymbol} → Arguments sig B G l → ℕ
  | _, .nil => 0
  | _, .cons t s => tsz t + asz s + 1
end
def tmOf (a : Variable B N → Fin n) (b : Variable G N → Fin n) : NT B G → Tm n
  | .bvar x => .var (a x)
  | .fvar x => .var (b x)
  | .app Func.zero _ => .zero
  | .app Func.succ (.cons s .nil) => .succ (tmOf a b s)
  | .app Func.add (.cons s (.cons t .nil)) => .add (tmOf a b s) (tmOf a b t)
  | .app Func.mul (.cons s (.cons t .nil)) => .mul (tmOf a b s) (tmOf a b t)
termination_by t => tsz t
decreasing_by
  · show tsz s < tsz s + 0 + 1 + 1; omega
  · show tsz s < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz t < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz s < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz t < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
theorem tmOf_eval {M : Str} (a : Variable B N → Fin n) (b : Variable G N → Fin n) (η : Env M B G) (v : Fin n → Num M) (ha : ∀ x, (Term.bvar x : NT B G).eval η = v (a x))
    (hb : ∀ x, (Term.fvar x : NT B G).eval η = v (b x)) : ∀ t : NT B G, t.eval η = tval v (tmOf a b t)
  | .bvar x => by rw [tmOf]; exact ha x
  | .fvar x => by rw [tmOf]; exact hb x
  | .app Func.zero .nil => by rw [tmOf]; rfl
  | .app Func.succ (.cons s .nil) => by rw [tmOf]; exact congrArg succ (tmOf_eval a b η v ha hb s)
  | .app Func.add (.cons s (.cons t .nil)) => by rw [tmOf]; exact congrArg₂ LaverZ2.Search.add (tmOf_eval a b η v ha hb s) (tmOf_eval a b η v ha hb t)
  | .app Func.mul (.cons s (.cons t .nil)) => by rw [tmOf]; exact congrArg₂ LaverZ2.Search.mul (tmOf_eval a b η v ha hb s) (tmOf_eval a b η v ha hb t)
termination_by t => tsz t
decreasing_by
  · show tsz s < tsz s + 0 + 1 + 1; omega
  · show tsz s < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz t < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz s < tsz s + (tsz t + 0 + 1) + 1 + 1; omega
  · show tsz t < tsz s + (tsz t + 0 + 1) + 1 + 1; omega

/-- **Each arithmetical formula of the outside language is one of ours.** -/
theorem fm_of : ∀ {B G : SortContext sig} (φ : Formula sig B G), Arithmetic φ → ∀ {n : ℕ} (a : Variable B N → Fin n) (b : Variable G N → Fin n), ∃ p : Fm n,
    ∀ (M : Str) (η : Env M B G) (v : Fin n → Num M), (∀ x, (Term.bvar x : NT B G).eval η = v (a x)) → (∀ x, (Term.fvar x : NT B G).eval η = v (b x)) → (φ.satisfies η ↔ p.holds (noSet M) v) := by
  intro B G φ
  induction φ with
  | falsum => intro _ n a b; exact ⟨.neg (.eq .zero .zero), fun M η v _ _ => ⟨fun h => h.elim, fun h => (h rfl).elim⟩⟩
  | truth => intro _ n a b; exact ⟨.eq .zero .zero, fun M η v _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩
  | rel => intro ok; exact ok.elim
  | @equal _ _ sort s t =>
    intro ok n a b
    obtain rfl : sort = N := ok
    exact ⟨.eq (tmOf a b s) (tmOf a b t), fun M η v ha hb => by
      show s.eval η = t.eval η ↔ tval v _ = tval v _
      rw [tmOf_eval a b η v ha hb, tmOf_eval a b η v ha hb]⟩
  | neg f ih =>
    intro ok n a b
    obtain ⟨p, hp⟩ := ih ok a b
    exact ⟨.neg p, fun M η v ha hb => not_congr (hp M η v ha hb)⟩
  | conj f g ih jh =>
    intro ok n a b
    obtain ⟨p, hp⟩ := ih ok.1 a b; obtain ⟨q, hq⟩ := jh ok.2 a b
    exact ⟨.conj p q, fun M η v ha hb => and_congr (hp M η v ha hb) (hq M η v ha hb)⟩
  | disj f g ih jh =>
    intro ok n a b
    obtain ⟨p, hp⟩ := ih ok.1 a b; obtain ⟨q, hq⟩ := jh ok.2 a b
    refine ⟨.neg (.conj (.neg p) (.neg q)), fun M η v ha hb => (or_congr (hp M η v ha hb) (hq M η v ha hb)).trans ?_⟩
    show _ ↔ ¬ (¬ _ ∧ ¬ _); tauto
  | imp f g ih jh =>
    intro ok n a b
    obtain ⟨p, hp⟩ := ih ok.1 a b; obtain ⟨q, hq⟩ := jh ok.2 a b
    refine ⟨.neg (.conj p (.neg q)), fun M η v ha hb => (imp_congr (hp M η v ha hb) (hq M η v ha hb)).trans ?_⟩
    show _ ↔ ¬ (_ ∧ ¬ _); tauto
  | iff f g ih jh =>
    intro ok n a b
    obtain ⟨p, hp⟩ := ih ok.1 a b; obtain ⟨q, hq⟩ := jh ok.2 a b
    refine ⟨.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p))), fun M η v ha hb => (iff_congr (hp M η v ha hb) (hq M η v ha hb)).trans ?_⟩
    show _ ↔ ¬ (_ ∧ ¬ _) ∧ ¬ (_ ∧ ¬ _); tauto
  | @forallE _ _ sort f ih =>
    intro ok n a b
    obtain rfl : sort = N := ok.1
    obtain ⟨p, hp⟩ := ih ok.2 (n := n + 1) (fun x => match x with | .here => 0 | .there x => (a x).succ) fun x => (b x).succ
    exact ⟨.all p, fun M η v ha hb => forall_congr' fun x => hp M _ (Fin.cons x v) (fun y => by cases y with | here => rfl | there y => exact ha y) fun y => hb y⟩
  | @existsE _ _ sort f ih =>
    intro ok n a b
    obtain rfl : sort = N := ok.1
    obtain ⟨p, hp⟩ := ih ok.2 (n := n + 1) (fun x => match x with | .here => 0 | .there x => (a x).succ) fun x => (b x).succ
    refine ⟨.neg (.all (.neg p)), fun M η v ha hb => (exists_congr fun x => hp M _ (Fin.cons x v) (fun y => by cases y with | here => rfl | there y => exact ha y) fun y => hb y).trans ?_⟩
    show _ ↔ ¬ ∀ x, ¬ _
    push Not; rfl
end trans

/-- A relation given by an arithmetical formula is, in each model with true arithmetic, the one that belongs to its true meaning. -/
theorem rel_true {φ : FormulaR} (ar : Arithmetic φ) {W : ℕ → ℕ → Prop} (h : ∀ x y : ℕ, Rel fullModel φ x y ↔ W x y) (M : Str) [Tru M] (x y : Num M) : Rel M φ x y ↔ sr₂ M W x y := by
  obtain ⟨p, hp⟩ := fm_of φ ar (n := 2) (fun x => by cases x) fun x => match x with | .here => 0 | .there .here => 1
  have k : ∀ (M : Str) (x y : Num M), Rel M φ x y ↔ p.holds (noSet M) ![x, y] := fun M x y => hp M _ ![x, y] (fun x => by cases x) fun z => by
    match z with
    | .here => rfl
    | .there .here => rfl
  exact (k M x y).trans (sr_iff (M := M) (R := fun v => W (v 0) (v 1)) (fun v => by
    rw [← h, k]; exact Iff.of_eq (by congr 1; funext i; fin_cases i <;> rfl)) ![x, y])

/-! ### 2. Attempts at a map -/
section attempts
variable (A W : ℕ → ℕ → Prop)
/-- t is a list, one longer than s, and it is the beginning of an increasing map from A to W. -/
def At (t s : ℕ) : Prop := ln t = ln s + 1 ∧ (∀ i, i < ln s → gt t i = gt s i) ∧ ∀ i, i < ln t → ∀ j, j < ln t → A i j → W (gt t i) (gt t j)
variable {A W}
theorem at_comp (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) (hW : ComputablePred fun p : ℕ × ℕ => W p.1 p.2) : ComputablePred fun p : ℕ × ℕ => At A W p.1 p.2 := by
  have a1 : ComputablePred fun p : ℕ × ℕ => ln p.1 = ln p.2 + 1 := eq_comp (ln_comp.comp .fst) (Computable.succ.comp (ln_comp.comp .snd))
  have a2 : ComputablePred fun p : ℕ × ℕ => ∀ i, i < ln p.2 → gt p.1 i = gt p.2 i :=
    comp_all (p := fun (p : ℕ × ℕ) i => gt p.1 i = gt p.2 i) (eq_comp (gt_comp.comp (Computable.fst.comp .fst) .snd) (gt_comp.comp (Computable.snd.comp .fst) .snd)) (ln_comp.comp .snd)
  have b : ComputablePred fun q : ((ℕ × ℕ) × ℕ) × ℕ => ¬ A q.1.2 q.2 ∨ W (gt q.1.1.1 q.1.2) (gt q.1.1.1 q.2) := by
    have t : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 := Computable.fst.comp (Computable.fst.comp .fst)
    have i : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
    exact comp_or (comp_comp hA (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (i.pair .snd)).not
      (comp_comp hW (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ => (gt q.1.1.1 q.1.2, gt q.1.1.1 q.2)) ((gt_comp.comp t i).pair (gt_comp.comp t .snd)))
  have a3 := comp_all (p := fun (p : ℕ × ℕ) i => ∀ j, j < ln p.1 → ¬ A i j ∨ W (gt p.1 i) (gt p.1 j))
    (comp_all (p := fun (q : (ℕ × ℕ) × ℕ) j => ¬ A q.2 j ∨ W (gt q.1.1 q.2) (gt q.1.1 j)) b (ln_comp.comp (Computable.fst.comp .fst))) (ln_comp.comp .fst)
  exact (comp_and a1 (comp_and a2 a3)).of_eq fun p => by unfold At; simp only [imp_iff_not_or]

/-- If there is an increasing map, the attempts are not well-founded. -/
theorem at_not_wf (h : ℕ → ℕ) (hh : ∀ i j, A i j → W (h i) (h j)) : ¬ WellFounded (At A W) := fun wf => by
  obtain ⟨c, hc⟩ := ln_nil
  obtain ⟨t, t0, ts⟩ : ∃ t : ℕ → ℕ, t 0 = c ∧ ∀ k, t (k + 1) = sn (t k) (h k) := ⟨fun k => Nat.rec c (fun k s => sn s (h k)) k, rfl, fun _ => rfl⟩
  have tl : ∀ k, ln (t k) = k := fun k => by
    induction k with
    | zero => rw [t0]; exact hc
    | succ k ih => rw [ts, ln_sn, ih]
  have tg : ∀ k i, i < k → gt (t k) i = h i := fun k => by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [ts]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | l
      · have := gt_sn_last (t i) (h i); rwa [tl] at this
      · rw [gt_sn _ _ _ (by rw [tl]; exact l)]; exact ih i l
  obtain ⟨_, ⟨k, rfl⟩, m⟩ := wf.has_min (Set.range t) ⟨_, 0, rfl⟩
  refine m _ ⟨k + 1, rfl⟩ ⟨by rw [tl, tl], fun i hi => ?_, fun i hi j hj r => ?_⟩
  · rw [tl] at hi; rw [tg _ _ hi, tg _ _ (by omega)]
  · rw [tl] at hi hj; rw [tg _ _ hi, tg _ _ hj]; exact hh i j r

variable {M : Str} [T : Tru M] [Th0 M]
/-- **In a model of ACA₀: attempts without end give a map, and so A is well-founded if W is.** -/
theorem at_model [Ari₂ A] [Ari₂ W] [Ari₂ (At A W)] (h : ¬ MinsR M (sr₂ M (At A W))) (w : MinsR M (sr₂ M W)) : MinsR M (sr₂ M A) := by
  have rd : ∀ t s : Num M, sr₂ M (At A W) t s → Ln t = succ (Ln s) ∧ (∀ i, below i (Ln s) → Gt t i = Gt s i) ∧
      ∀ i, below i (Ln t) → ∀ j, below j (Ln t) → sr₂ M A i j → sr₂ M W (Gt t i) (Gt t j) := by transfer (fun t s h => h : ∀ t s : ℕ, At A W t s → _)
  unfold MinsR at h
  push Not at h
  obtain ⟨Q, ⟨x₀, h0⟩, h⟩ := h
  obtain ⟨f, df, hf⟩ := skol (R := fun _ s t : Num M => sr₂ M (At A W) t s ∧ member t Q) (by dn)
  obtain ⟨c, dc, c0, c1⟩ := rec_ex df x₀
  have cQ : ∀ m, member (c m) Q := Dn₁.ind (by dn) (by rw [c0]; exact h0) fun m ih => by rw [c1]; exact (hf m (c m) (h _ ih)).2
  have cs : ∀ m, sr₂ M (At A W) (c (succ m)) (c m) := fun m => by rw [c1]; exact (hf m (c m) (h _ (cQ m))).1
  let g : Num M → Num M := fun j => Gt (c (succ j)) j
  have s1 : ∀ a b m : Num M, a = succ b → ¬ below b m → below m a ∧ ¬ below a (succ m) := by
    transfer (fun a b m h g => by omega : ∀ a b m : ℕ, a = b + 1 → ¬ b < m → m < a ∧ ¬ a < m + 1)
  have s2 : ∀ a b m j : Num M, ¬ below b m → below j m → below j b := by transfer (fun a b m j h g => by omega : ∀ a b m j : ℕ, ¬ b < m → j < m → j < b)
  have s3 : ∀ i j : Num M, below i (succ (LaverZ2.Search.add i j)) ∧ below j (succ (LaverZ2.Search.add i j)) := by
    transfer (fun i j => by omega : ∀ i j : ℕ, i < i + j + 1 ∧ j < i + j + 1)
  have len : ∀ m, ¬ below (Ln (c m)) m := Dn₁.ind (by dn) (not_below_zero _) fun m ih => (s1 _ _ m (rd _ _ (cs m)).1 ih).2
  have dg : Dt₁ g := by show Dt₁ fun j => Gt (c (succ j)) j; dn
  have co : ∀ m, ∀ j, below j m → Gt (c m) j = g j := Dn₁.ind (R := fun m => ∀ j, below j m → Gt (c m) j = g j) (by dn) (fun j hj => (not_below_zero j hj).elim) fun m ih j hj => by
    rcases below_succ.1 hj with hj | rfl
    · rw [(rd _ _ (cs m)).2.1 j (s2 j _ m j (len m) hj)]; exact ih j hj
    · rfl
  have mo : ∀ i j, sr₂ M A i j → sr₂ M W (g i) (g j) := fun i j r => by
    obtain ⟨hi, hj⟩ := s3 i j
    have l := len (succ (LaverZ2.Search.add i j))
    have := (rd _ _ (cs (LaverZ2.Search.add i j))).2.2 i (s2 i _ _ i l hi) j (s2 i _ _ j l hj) r
    rwa [co _ i hi, co _ j hj] at this
  rintro Q' ⟨x, hx⟩
  obtain ⟨Z, hZ⟩ := Dn₁.set (M := M) (R := fun y => ∃ x, member x Q' ∧ y = g x) (by dn)
  obtain ⟨_, hy, m⟩ := w Z ⟨_, (hZ _).2 ⟨x, hx, rfl⟩⟩
  obtain ⟨z, hz, rfl⟩ := (hZ _).1 hy
  exact ⟨z, hz, fun y r hq => m _ (mo y z r) ((hZ _).2 ⟨y, hq, rfl⟩)⟩
end attempts

/-! ### 3. The theorems -/
/-- **A small well-founded relation is proved well-founded from one true Σ¹₁ sentence.** -/
theorem named {n : ℕ} {A : ℕ → ℕ → Prop} (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) {β : Ord} (hβ : β < pto n) (h : ∀ x, ∃ h : Acc A x, h.rank < β) :
    ∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧ ¬ WellFounded C ∧
      ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M C) → MinsR M (sr₂ M A) := by
  obtain ⟨p, hp⟩ := Ordinal.lt_iSup_iff.1 hβ
  let W : ℕ → ℕ → Prop := p.toPresentation.lt
  have hW : ComputablePred fun q : ℕ × ℕ => W q.1 q.2 := p.recursive
  haveI : Ari₂ A := ari₂ hA
  haveI : Ari₂ W := ari₂ hW
  haveI : Ari₂ (At A W) := ari₂ (at_comp hA hW)
  choose a ha using h
  have ex : ∀ x, ∃ y, typein W y = (a x).rank := fun x => (typein_surj W ((ha x).trans hp))
  choose f hf using ex
  refine ⟨At A W, at_comp hA hW, at_not_wf f fun i j r => (typein_lt_typein W).1 ?_, fun M hM hT hc => ?_⟩
  · rw [hf, hf]; exact Acc.rank_lt_of_rel (a j) r
  · haveI : Th0 M := Th0.of hM
    refine at_model hc fun Q ne => ?_
    obtain ⟨x, hx, m⟩ := (mins_read p.formula M).1 (p.proof.sound hM Env.empty) Q ne
    exact ⟨x, hx, fun y hy => m y ((rel_true p.arithmetic (fun _ _ => Iff.rfl) M y x).2 hy)⟩

theorem pr_ex (C A : ℕ → ℕ → Prop) (x y : ℕ) : (C x.unpair.1 y.unpair.1 ∧ A x.unpair.2 y.unpair.2) ↔ ∃ a b c d, x = Nat.pair a b ∧ y = Nat.pair c d ∧ C a c ∧ A b d :=
  ⟨fun h => ⟨_, _, _, _, (Nat.pair_unpair _).symm, (Nat.pair_unpair _).symm, h⟩, by rintro ⟨a, b, c, d, rfl, rfl, h⟩; simpa using h⟩

/-- **The bound for a witness, with a true Σ¹₁ sentence as an axiom.** -/
theorem witness_true {n : ℕ} {R : ℕ → ℕ → ℕ → Prop} (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) {C : ℕ → ℕ → Prop} (hC : ComputablePred fun p : ℕ × ℕ => C p.1 p.2) (nC : ¬ WellFounded C)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M C) → ∃ e : Num M, MinsR M (sr₃ M R e)) :
    ∃ e : ℕ, ∃ β < pto n, ∀ x, ∃ h : Acc (R e) x, h.rank < β := by
  haveI : Ari₃ R := ari₃ hR
  haveI : Ari₂ C := ari₂ hC
  let R' : ℕ → ℕ → ℕ → Prop := fun e x y => C x.unpair.1 y.unpair.1 ∧ R e x.unpair.2 y.unpair.2
  have hR' : ComputablePred fun p : ℕ × ℕ × ℕ => R' p.1 p.2.1 p.2.2 := by
    have x : Primrec fun p : ℕ × ℕ × ℕ => p.2.1.unpair := Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
    have y : Primrec fun p : ℕ × ℕ × ℕ => p.2.2.unpair := Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
    exact comp_and (comp_comp hC (f := fun p : ℕ × ℕ × ℕ => (p.2.1.unpair.1, p.2.2.unpair.1)) ((Primrec.fst.comp x).pair (Primrec.fst.comp y)).to_comp)
      (comp_comp hR (f := fun p : ℕ × ℕ × ℕ => (p.1, p.2.1.unpair.2, p.2.2.unpair.2)) (Primrec.fst.pair ((Primrec.snd.comp x).pair (Primrec.snd.comp y))).to_comp)
  haveI : Ari₃ R' := ari₃ hR'
  obtain ⟨e, β, hβ, h⟩ := witness hR' fun M hM hT => by
    haveI : Th0 M := Th0.of hM
    have rd : ∀ e x y : Num M, sr₃ M R' e x y → ∃ a b c d, x = Pr a b ∧ y = Pr c d ∧ sr₂ M C a c ∧ sr₃ M R e b d := by
      transfer (fun e x y h => (pr_ex C (R e) x y).1 h : ∀ e x y : ℕ, R' e x y → ∃ a b c d, x = Nat.pair a b ∧ y = Nat.pair c d ∧ C a c ∧ R e b d)
    have inj : ∀ a b c d : Num M, Pr a b = Pr c d → a = c ∧ b = d := by transfer (fun a b c d h => Nat.pair_eq_pair.1 h : ∀ a b c d : ℕ, Nat.pair a b = Nat.pair c d → a = c ∧ b = d)
    have sj : ∀ x : Num M, ∃ a b, x = Pr a b := by transfer (fun x => ⟨_, _, (Nat.pair_unpair x).symm⟩ : ∀ x : ℕ, ∃ a b, x = Nat.pair a b)
    by_cases c : MinsR M (sr₂ M C)
    · refine ⟨zero M, fun Q ⟨x, hx⟩ => ?_⟩
      obtain ⟨Z, hZ⟩ := Dn₁.set (M := M) (R := fun a => ∃ b, member (Pr a b) Q) (by dn)
      obtain ⟨a, b, rfl⟩ := sj x
      obtain ⟨a, ha, m⟩ := c Z ⟨a, (hZ a).2 ⟨b, hx⟩⟩
      obtain ⟨b, hb⟩ := (hZ a).1 ha
      refine ⟨_, hb, fun y r hy => ?_⟩
      obtain ⟨u, v, u', v', rfl, e2, r1, -⟩ := rd _ _ _ r
      obtain ⟨rfl, rfl⟩ := inj _ _ _ _ e2
      exact m u r1 ((hZ u).2 ⟨v, hy⟩)
    · obtain ⟨e, he⟩ := H M hM hT c
      refine ⟨e, fun Q ⟨x, hx⟩ => ?_⟩
      obtain ⟨Z, hZ⟩ := Dn₁.set (M := M) (R := fun b => ∃ a, member (Pr a b) Q) (by dn)
      obtain ⟨a, b, rfl⟩ := sj x
      obtain ⟨b, hb, m⟩ := he Z ⟨b, (hZ b).2 ⟨a, hx⟩⟩
      obtain ⟨a, ha⟩ := (hZ b).1 hb
      refine ⟨_, ha, fun y r hy => ?_⟩
      obtain ⟨u, v, u', v', rfl, e2, -, r1⟩ := rd _ _ _ r
      obtain ⟨rfl, rfl⟩ := inj _ _ _ _ e2
      exact m v r1 ((hZ v).2 ⟨u, hy⟩)
  -- an endless sequence of C
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ k, C (c (k + 1)) (c k) := by
    by_contra no
    exact nC (wellFounded_iff_isEmpty_descending_chain.2 ⟨fun c => no ⟨c.1, c.2⟩⟩)
  have key : ∀ q, ∀ h : Acc (R' e) q, ∀ k x, q = Nat.pair (c k) x → ∃ g : Acc (R e) x, g.rank ≤ h.rank := by
    intro q h
    induction h with
    | intro q hq ih =>
      rintro k x rfl
      have r : ∀ u, R e u x → R' e (Nat.pair (c (k + 1)) u) (Nat.pair (c k) x) := fun u hu => by simpa [R'] using ⟨hc k, hu⟩
      have i : ∀ u, ∀ hu : R e u x, ∃ g : Acc (R e) u, g.rank ≤ (hq _ (r u hu)).rank := fun u hu => ih _ (r u hu) (k + 1) u rfl
      refine ⟨⟨x, fun u hu => (i u hu).1⟩, ?_⟩
      rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun u => Order.succ_le_of_lt ?_
      obtain ⟨g, l⟩ := i u.1 u.2
      exact l.trans_lt (Acc.rank_lt_of_rel (Acc.intro _ hq) (r _ u.2))
  exact ⟨e, β, hβ, fun x => by
    obtain ⟨a, l⟩ := h (Nat.pair (c 0) x)
    obtain ⟨g, l'⟩ := key _ a 0 x rfl
    exact ⟨g, l'.trans_lt l⟩⟩

/-- **The numerical existence property for Π¹₁, with true Σ¹₁ sentences.** -/
theorem names {n : ℕ} {R : ℕ → ℕ → ℕ → Prop} (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) {C : ℕ → ℕ → Prop} (hC : ComputablePred fun p : ℕ × ℕ => C p.1 p.2) (nC : ¬ WellFounded C)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M C) → ∃ e : Num M, MinsR M (sr₃ M R e)) :
    ∃ e : ℕ, ∃ D : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => D p.1 p.2) ∧ ¬ WellFounded D ∧
      ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M D) → MinsR M (sr₂ M (R e)) := by
  obtain ⟨e, β, hβ, h⟩ := witness_true hR hC nC H
  exact ⟨e, named (A := R e) (comp_comp hR (f := fun p : ℕ × ℕ => (e, p.1, p.2)) ((Computable.const e).pair .id)) hβ h⟩

/-- `theory n`, true arithmetic and one true Σ¹₁ sentence prove that A is well-founded. -/
def Provable (n : ℕ) (A : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧ ¬ WellFounded C ∧
  ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M C) → MinsR M (sr₂ M A)

/-- **What is provable in this sense is exactly what has a rank below `pto n`.** -/
theorem provable_iff {n : ℕ} {A : ℕ → ℕ → Prop} (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) : Provable n A ↔ ∃ β < pto n, ∀ x, ∃ h : Acc A x, h.rank < β := by
  refine ⟨fun ⟨C, hC, nC, H⟩ => ?_, fun ⟨β, hβ, h⟩ => named hA hβ h⟩
  have hR : ComputablePred fun p : ℕ × ℕ × ℕ => (fun (_ : ℕ) => A) p.1 p.2.1 p.2.2 := comp_comp hA (f := fun p : ℕ × ℕ × ℕ => p.2) .snd
  haveI : Ari₂ A := ari₂ hA
  haveI : Ari₃ fun _ : ℕ => A := ari₃ hR
  obtain ⟨-, h⟩ := witness_true (R := fun _ => A) hR hC nC fun M hM hT c => by
    haveI : Th0 M := Th0.of hM
    have e : ∀ e x y : Num M, sr₃ M (fun _ => A) e x y → sr₂ M A x y := by transfer (fun e x y h => h : ∀ _ x y : ℕ, A x y → A x y)
    exact ⟨zero M, fun Q ne => (H M hM hT c Q ne).imp fun x hx => ⟨hx.1, fun y hy => hx.2 y (e _ y x hy)⟩⟩
  exact h

/-- **The disjunction property.** -/
theorem disj {n : ℕ} {A B : ℕ → ℕ → Prop} (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) (hB : ComputablePred fun p : ℕ × ℕ => B p.1 p.2) {C : ℕ → ℕ → Prop}
    (hC : ComputablePred fun p : ℕ × ℕ => C p.1 p.2) (nC : ¬ WellFounded C)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M C) → MinsR M (sr₂ M A) ∨ MinsR M (sr₂ M B)) : Provable n A ∨ Provable n B := by
  let R : ℕ → ℕ → ℕ → Prop := fun e x y => (e = 0 ∧ A x y) ∨ (¬ e = 0 ∧ B x y)
  have z : ComputablePred fun p : ℕ × ℕ × ℕ => p.1 = 0 := eq_comp Computable.fst (Computable.const 0)
  have hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2 :=
    comp_or (comp_and z (comp_comp hA (f := fun p : ℕ × ℕ × ℕ => p.2) .snd)) (comp_and z.not (comp_comp hB (f := fun p : ℕ × ℕ × ℕ => p.2) .snd))
  haveI : Ari₂ A := ari₂ hA
  haveI : Ari₂ B := ari₂ hB
  haveI : Ari₃ R := ari₃ hR
  obtain ⟨e, h⟩ := names hR hC nC fun M hM hT c => by
    haveI : Th0 M := Th0.of hM
    have e0 : ∀ x y : Num M, sr₃ M R (zero M) x y → sr₂ M A x y := by transfer (fun x y h => h.elim (fun h => h.2) fun h => absurd rfl h.1 : ∀ x y : ℕ, R 0 x y → A x y)
    have e1 : ∀ x y : Num M, sr₃ M R (succ (zero M)) x y → sr₂ M B x y := by transfer (fun x y h => h.elim (fun h => absurd h.1 (by omega)) fun h => h.2 : ∀ x y : ℕ, R (0 + 1) x y → B x y)
    rcases H M hM hT c with h | h
    · exact ⟨_, fun Q ne => (h Q ne).imp fun x hx => ⟨hx.1, fun y hy => hx.2 y (e0 y x hy)⟩⟩
    · exact ⟨_, fun Q ne => (h Q ne).imp fun x hx => ⟨hx.1, fun y hy => hx.2 y (e1 y x hy)⟩⟩
  rcases Nat.eq_zero_or_pos e with rfl | h0
  · have : R 0 = A := by funext x y; simp [R]
    exact .inl (this ▸ h)
  · have : R e = B := by funext x y; simp [R, h0.ne']
    exact .inr (this ▸ h)

#print axioms provable_iff
#print axioms disj
#print axioms fm_of
#print axioms named
#print axioms names
end QiOutside.Witness
