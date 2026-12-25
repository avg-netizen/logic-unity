import QiEnd
import LogicUnity.CrossRepo.QiForm

/-! Not part of our library (see `OutsideBridge.lean`).

**`total_not_provable`**: let `Q` be a bounded formula such that `Q (e, m, w)` implies, for the numbers, that f(T, m) has a value `≤ w` when `e` is
the code of the tape `T` and `0 < m`; any coding of the tapes by numbers is allowed. Then Z₂ with all true sentences `∀ z p(z)`, `p` bounded, does not prove `∀ e, ∀ m, ∃ w, Q (e, m, w)`.
**`main`**: there is such a `Q` for which this sentence is true if and only if f is total on the tapes. -/
namespace QiOutside

open LogicUnity.CrossRepo LogicUnity.CrossRepo.BoundedForm
open LaverZ2.Search YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N NT)
open Z2BM4.DiagramColumns (Num zero succ pair)

/-! ### Bounded formulas of `BoundedForm` in the outside syntax -/

def expr {n : ℕ} (r : Fin n → ℕ) : Tm n → Expr
  | .var i => .var (r i)
  | .zero => .zero
  | .succ a => .succ (expr r a)
  | .add a b => .add (expr r a) (expr r b)
  | .mul a b => .mul (expr r a) (expr r b)

theorem expr_val {n : ℕ} (r : Fin n → ℕ) (v : ℕ → ℕ) (t : Tm n) : (expr r t).val (M := fullModel) v = t.val (v ∘ r) := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b i j => exact congrArg₂ (· + ·) i j
  | mul a b i j => exact congrArg₂ (· * ·) i j

theorem pred_of_bdd {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Bdd R) : ∀ r : Fin n → ℕ,
    ∃ p : Pred, ∀ v : ℕ → ℕ, p.holds (M := fullModel) v ↔ R (v ∘ r) := by
  induction h with
  | eq a b => exact fun r => ⟨.eq (expr r a) (expr r b), fun v => by simp only [Pred.holds]; rw [expr_val, expr_val]⟩
  | not _ ih => exact fun r => let ⟨p, hp⟩ := ih r; ⟨.neg p, fun v => not_congr (hp v)⟩
  | and _ _ i j => exact fun r => let ⟨p, hp⟩ := i r; let ⟨q, hq⟩ := j r; ⟨.conj p q, fun v => and_congr (hp v) (hq v)⟩
  | @ex n R c _ ih =>
    intro r
    obtain ⟨z, hz⟩ : ∃ z, ∀ i, r i ≠ z := ⟨(Finset.univ.sup r) + 1, fun i => by
      have := Finset.le_sup (f := r) (Finset.mem_univ i); omega⟩
    obtain ⟨p, hp⟩ := ih (Fin.cons z r)
    refine ⟨.ex z (r c) p, fun v => ?_⟩
    have e : ∀ x : ℕ, update v z x ∘ (Fin.cons z r : Fin (n + 1) → ℕ) = Fin.cons x (v ∘ r) := fun x => by
      funext i; refine Fin.cases ?_ (fun i => ?_) i
      · simp [update]
      · simp [update, hz i]
    change (∃ x : ℕ, le (M := fullModel) x (v (r c)) ∧ p.holds (M := fullModel) (update v z x)) ↔ _
    exact exists_congr fun x => and_congr (standard_le _ _) (by rw [hp, e])

/-! ### The sentence -/

def slots3 {α : Type*} (z a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => z

/-- `Q (e, m, w)`; the other free variables of `Q` are 0. -/
def Cert3 {M : Structure.{0,0,0,0} sig} (Q : Pred) (a b c : Num M) : Prop := Q.holds (slots3 (zero M) a b c)

/-- `∀ e, ∀ m, ∃ w, Q (e, m, w)`. -/
def total (Q : Pred) : Sentence sig :=
  .forallE N (.forallE N (.existsE N (Q.write (slots3 zeroT (.bvar (.there (.there .here))) (.bvar (.there .here)) (.bvar .here)))))

theorem total_read (Q : Pred) (M : Structure.{0,0,0,0} sig) :
    (total Q).TrueIn M ↔ ∀ e m : Num M, ∃ w, Cert3 Q e m w := by
  refine forall_congr' fun e => forall_congr' fun m => exists_congr fun w => (Q.read _ _).trans ?_
  have : (fun j => (slots3 (zeroT : NT [N, N, N] []) (.bvar (.there (.there .here))) (.bvar (.there .here)) (.bvar .here) j).eval
      (((Env.empty.pushBound e).pushBound m).pushBound w)) = slots3 (zero M) e m w := by
    funext j; rcases j with _ | _ | _ | j <;> rfl
  rw [this]; rfl

/-! ### The search over pairs -/

variable {M : Structure.{0,0,0,0} sig}

theorem le_self (hM : Theory.Models M Z2) (x : Num M) : le x x := ⟨zero M, hM _ .addZero _⟩

/-- `p` with the value of the variable `j` for the variable `i`. -/
def setTo (i j : ℕ) (p : Pred) : Pred := .ex i j (.conj (.eq (.var i) (.var j)) p)

theorem setTo_holds (hM : Theory.Models M Z2) {i j : ℕ} (ne : j ≠ i) (p : Pred) (v : ℕ → Num M) :
    (setTo i j p).holds v ↔ p.holds (update v i (v j)) := by
  change (∃ x, le x (v j) ∧ update v i x i = update v i x j ∧ p.holds (update v i x)) ↔ _
  simp only [update, if_true, if_neg ne]
  exact ⟨fun ⟨x, _, e, h⟩ => e ▸ h, fun h => ⟨_, le_self hM _, rfl, h⟩⟩

/-- `C (a, b)`: if `a` is the number of a pair `(e, m)`, there is `w ≤ b` with `Q (e, m, w)`. -/
def search (Q : Pred) : Pred :=
  .all 3 0 (.all 4 0 (.imp (.eq (.add (.mul (.add (.var 3) (.var 4)) (.add (.var 3) (.var 4))) (.var 3)) (.var 0))
    (.ex 5 1 (setTo 0 3 (setTo 1 4 (setTo 2 5 (setTo 3 6 (setTo 4 6 (setTo 5 6 Q)))))))))

theorem search_holds (hM : Theory.Models M Z2) (Q : Pred) (a b : Num M) :
    Cert (search Q) a b ↔ ∀ e, le e a → ∀ m, le m a → pair e m = a → ∃ w, le w b ∧ Cert3 Q e m w := by
  change (∀ e, le e a → ∀ m, le m a → pair e m = a → ∃ w, le w b ∧ _) ↔ _
  refine forall_congr' fun e => imp_congr Iff.rfl (forall_congr' fun m => imp_congr Iff.rfl (imp_congr Iff.rfl
    (exists_congr fun w => and_congr Iff.rfl ?_)))
  rw [setTo_holds hM (by decide), setTo_holds hM (by decide), setTo_holds hM (by decide), setTo_holds hM (by decide),
    setTo_holds hM (by decide), setTo_holds hM (by decide), Cert3]
  have : ∀ v v' : ℕ → Num M, v = v' → (Q.holds v ↔ Q.holds v') := fun _ _ h => by rw [h]
  apply this
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [update, slots, slots3]

/-- **Z₂ with all true Π⁰₁ sentences does not prove that f is total.** -/
theorem total_not_provable {code : ℕ → Option LogicUnity.TrackA.Raw.Pat} (onto : ∀ T, RawBLPWellFormed.Valid T → ∃ e, code e = some T) (Q : Pred)
    (hQ : ∀ e m w : ℕ, Cert3 (M := fullModel) Q e m w → ∀ T, code e = some T → RawBLPWellFormed.Valid T → 0 < m →
      ∃ v ≤ w, QiEvaluator.Computes T m v) :
    ¬ Nonempty (HilbertDerivation TrueZ2 [] (total Q)) := by
  rintro ⟨D⟩
  obtain ⟨l, hl, ⟨D⟩⟩ := finite_axioms D
  let C := orFails (search Q) (conjAll l)
  -- Z₂ alone proves the search
  have E : HilbertDerivation Z2 [] (universal C) := Z2BM4.NativeCompleteness.derive fun M hM => by
    rw [universal_read]
    intro a
    by_cases all : ∀ z : Num M, Cert (conjAll l) z (zero M)
    · have models : Theory.Models M (With (· ∈ l)) := by
        rintro s (h | ⟨p, hp, rfl⟩)
        · exact hM s h
        · exact (all_read p M).2 fun z => (conjAll_holds _ l).1 (all z) p hp
      have t := (total_read Q M).1 (D.sound models Env.empty)
      by_cases c : ∃ e m : Num M, pair e m = a
      · obtain ⟨e, m, h⟩ := c
        obtain ⟨w, hw⟩ := t e m
        refine ⟨w, (orFails_holds hM _ _ a w).2 (.inl ((search_holds hM Q a w).2 fun e' _ m' _ h' => ?_))⟩
        obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM (h'.trans h.symm)
        exact ⟨w, le_self hM _, hw⟩
      · exact ⟨zero M, (orFails_holds hM _ _ a _).2 (.inl ((search_holds hM Q a _).2 fun e _ m _ h => absurd ⟨e, m, h⟩ c))⟩
    · obtain ⟨z, hz⟩ := not_forall.1 all
      exact ⟨z, (orFails_holds hM _ _ a z).2 (.inr ⟨z, le_self hM _, hz⟩)⟩
  -- what the search finds, for the numbers
  have key : ∀ e m b : ℕ, Holds C ((e + m) * (e + m) + e) b → ∀ T, code e = some T → RawBLPWellFormed.Valid T → 0 < m →
      ∃ v ≤ b, QiEvaluator.Computes T m v := by
    intro e m b h T he vT hm
    rcases (orFails_holds fullModel_models _ _ _ b).1 h with h | ⟨z, _, hz⟩
    · have big := Nat.le_mul_self (e + m)
      obtain ⟨w, wb, hw⟩ := (search_holds fullModel_models Q _ b).1 h e ((standard_le _ _).2 (by omega)) m ((standard_le _ _).2 (by omega)) rfl
      obtain ⟨v, vw, hv⟩ := hQ e m w hw T he vT hm
      exact ⟨v, vw.trans ((standard_le _ _).1 wb), hv⟩
    · exact absurd ((conjAll_holds _ l).2 fun p hp => hl p hp z) hz
  exact QiForm.no_certificate_pair onto key (certificate C E)

/-- **There is a sentence of arithmetic, `∀ e, ∀ m, ∃ w, Q (e, m, w)` with a bounded formula `Q`, that is true if and only if Qi's f is total on the
tapes, and that Z₂ with all true Π⁰₁ sentences does not prove.** -/
theorem main : ∃ Q : Pred, ((total Q).TrueIn fullModel ↔ ∀ T, RawBLPWellFormed.Valid T → ∀ m, 0 < m → ∃ v, QiEvaluator.Computes T m v) ∧
    ¬ Nonempty (HilbertDerivation TrueZ2 [] (total Q)) := by
  obtain ⟨R, hR, h1, h2⟩ := QiForm.exists_form
  obtain ⟨Q, hQ⟩ := pred_of_bdd hR ![0, 1, 2]
  have e : ∀ e m w : ℕ, Cert3 (M := fullModel) Q e m w ↔ R ![e, m, w] := fun e m w => by
    refine (hQ _).trans ?_
    have : (slots3 0 e m w : ℕ → ℕ) ∘ ![0, 1, 2] = ![e, m, w] := by funext i; fin_cases i <;> rfl
    exact iff_of_eq (congrArg R this)
  refine ⟨Q, ?_, total_not_provable (fun T _ => QiUnprovable.code_onto T) Q fun a m w h => h1 a m w ((e a m w).1 h)⟩
  rw [total_read, ← h2]
  exact forall_congr' fun a => forall_congr' fun m => exists_congr fun w => e a m w

end QiOutside

#print axioms QiOutside.total_not_provable
#print axioms QiOutside.main
