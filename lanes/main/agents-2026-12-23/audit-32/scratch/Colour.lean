import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemSet

/-! Audit 32, B. For coloured words: a set that is trivial below ω can still prevent comparison. So "computable" for the numbers n < ω is necessary
(`words_compare`) and not sufficient. -/
namespace LogicUnity.CrossRepo.MainBench.Audit32
open Set
set_option autoImplicit false

open Classical in
/-- ω + ω, with K on the second copy of ω, none of the first copy. -/
noncomputable def late (K : ℕ → Prop) : CW Bool :=
  { O := ℕ ⊕ₗ ℕ, col := fun x => Sum.elim (fun _ => false) (fun n => decide (K n)) (ofLex x) }

variable {K : ℕ → Prop}
variable (K) in
def R (n : ℕ) : (late K).O := toLex (.inr n)
variable (K) in
def L (n : ℕ) : (late K).O := toLex (.inl n)
theorem col_r (n : ℕ) : (late K).col (R K n) = true ↔ K n := by classical exact @decide_eq_true_iff _ (Classical.propDecidable _)
theorem col_l (n : ℕ) : (late K).col (L K n) = false := rfl
theorem ex (x : (late K).O) : (∃ n, x = L K n) ∨ ∃ n, x = R K n := by
  rcases h : ofLex x with n | n
  · exact .inl ⟨n, h⟩
  · exact .inr ⟨n, h⟩
theorem rr {m n : ℕ} : (R K m : (late K).O) < R K n ↔ m < n := Sum.Lex.inr_lt_inr_iff
theorem rle {m n : ℕ} : (R K m : (late K).O) ≤ R K n ↔ m ≤ n := Sum.Lex.inr_le_inr_iff
theorem lr (m n : ℕ) : (L K m : (late K).O) < R K n := Sum.Lex.inl_lt_inr _ _

/-- The colours of ω, …, ω+n−1. -/
noncomputable def pre (K : ℕ → Prop) (n : ℕ) : List Bool := (List.range n).map fun i => @decide (K i) (Classical.dec _)

theorem len (n : ℕ) (b : Bool) : (pre K n ++ [b]).length = n + 1 := by simp [pre]
theorem gt1 {n i : ℕ} {b : Bool} (h : i < (pre K n ++ [b]).length) (hi : i < n) : (pre K n ++ [b]).get ⟨i, h⟩ = true ↔ K i := by
  simp [pre, hi]
theorem gt2 {n : ℕ} {b : Bool} (h : n < (pre K n ++ [b]).length) : (pre K n ++ [b]).get ⟨n, h⟩ = b := by simp [pre]

/-- The copy that ends at ω+m. -/
theorem cop {n m : ℕ} {b : Bool} (hm : n ≤ m) (cm : K m ↔ b = true) :
    (words Bool).Copy (pre K n ++ [b]) (late K) (fun i => R K (if i.1 < n then i.1 else m)) := by
  refine ⟨fun i j l => rr.mpr ?_, fun ⟨i, hi⟩ => ?_⟩
  · have := i.2.trans_eq (len n b); have := j.2.trans_eq (len n b); have l : i.1 < j.1 := l
    split_ifs <;> omega
  · rw [Bool.eq_iff_iff]
    refine (col_r _).trans ?_
    by_cases l : i < n
    · rw [gt1 hi l]; simp [l]
    · obtain rfl : i = n := by have := hi.trans_eq (len n b); omega
      rw [gt2]; simpa using cm

/-- Every copy has its point i at ω+i or later, if K 0. -/
theorem low (h0 : K 0) {n : ℕ} (hn : 0 < n) {b : Bool} {e} (he : (words Bool).Copy (pre K n ++ [b]) (late K) e) :
    ∀ i (hi : i < (pre K n ++ [b]).length), ∃ k, i ≤ k ∧ e ⟨i, hi⟩ = R K k := by
  intro i
  induction i with
  | zero =>
    intro hi
    have k : (late K).col (e ⟨0, hi⟩) = true := (he.2 ⟨0, hi⟩).trans ((gt1 hi hn).mpr h0)
    rcases ex (e ⟨0, hi⟩) with ⟨x, hx⟩ | ⟨x, hx⟩
    · have := (congrArg (late K).col hx).symm.trans k; rw [col_l] at this; exact absurd this (by decide)
    · exact ⟨x, Nat.zero_le _, hx⟩
  | succ i ih =>
    intro hi
    have hi' := Nat.lt_of_succ_lt hi
    obtain ⟨k, hk, ek⟩ := ih hi'
    have l : (e ⟨i, hi'⟩ : (late K).O) < e ⟨i+1, hi⟩ := he.1 (show (⟨i, hi'⟩ : Fin (pre K n ++ [b]).length) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)
    rcases ex (e ⟨i+1, hi⟩) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact absurd (lt_of_lt_of_eq (lt_of_eq_of_lt ek.symm l) hx) (lr _ _).asymm
    · have := rr.mp (lt_of_lt_of_eq (lt_of_eq_of_lt ek.symm l) hx)
      exact ⟨x, by omega, hx⟩

/-- If K 0, the least copy of (colours of ω, …, ω+n−1) ++ [b] ends at the first element from ω+n on with colour b. -/
theorem last_pt (h0 : K 0) {n : ℕ} (hn : 0 < n) {b : Bool} {m : ℕ} (hm : n ≤ m) (cm : K m ↔ b = true) (lm : ∀ i, n ≤ i → (K i ↔ b = true) → m ≤ i)
    {d} (hd : (words Bool).LeastCopy (pre K n ++ [b]) (late K) d) (h : n < (pre K n ++ [b]).length) : d ⟨n, h⟩ = R K m := by
  refine le_antisymm ((hd.2 _ (cop hm cm) ⟨n, h⟩).trans (le_of_eq (congrArg (R K) (if_neg (lt_irrefl n))))) ?_
  obtain ⟨k, hk, ek⟩ := low h0 hn hd.1 n h
  have ck : (late K).col (d ⟨n, h⟩) = b := (hd.1.2 ⟨n, h⟩).trans (gt2 h)
  have ck := (congrArg (late K).col ek).symm.trans ck
  exact (rle.mpr (lm k hk ((col_r k).symm.trans (by rw [ck])))).trans (le_of_eq ek.symm)

/-- **A set without elements below ω, for which names cannot be compared**, if K is not computable. -/
theorem late_compare (h0 : K 0) (i1 : ∀ n, ∃ m ≥ n, K m) (i2 : ∀ n, ∃ m ≥ n, ¬ K m) (h : (words Bool).Compare (late K)) : ComputablePred K := by
  classical
  obtain ⟨t, ht, k⟩ := h
  have step (n : ℕ) (hn : 0 < n) : t ((pre K n ++ [true], n), (pre K n ++ [false], n)) = true ↔ K n := by
    have a1 := Nat.find_spec (i1 n); have a2 := Nat.find_spec (i2 n)
    have e1 (i) (l : n ≤ i) (q : K i ↔ true = true) : Nat.find (i1 n) ≤ i := Nat.find_min' _ ⟨l, q.mpr rfl⟩
    have e2 (i) (l : n ≤ i) (q : K i ↔ false = true) : Nat.find (i2 n) ≤ i := Nat.find_min' _ ⟨l, fun h => by simpa using q.mp h⟩
    obtain ⟨c, d, hc, hd, e⟩ := k _ _ ⟨_, cop a1.1 (b := true) (by simpa using a1.2)⟩ ⟨_, cop a2.1 (b := false) (by simpa using a2.2)⟩
    have r1 := last_pt h0 hn a1.1 (by simpa using a1.2) e1 hc (by simp [pre])
    have r2 := last_pt h0 hn a2.1 (by simpa using a2.2) e2 hd (by simp [pre])
    refine (e ⟨n, (Nat.lt_succ_self n).trans_eq (len n _).symm⟩ ⟨n, (Nat.lt_succ_self n).trans_eq (len n _).symm⟩).trans ?_
    rw [r1, r2]
    refine rle.trans ⟨fun l => ?_, fun q => (e1 n le_rfl (by simpa using q)).trans a2.1⟩
    by_contra q
    have := e2 n le_rfl (by simpa using q)
    exact a2.2 ((show Nat.find (i2 n) = Nat.find (i1 n) by omega) ▸ a1.2)
  let F : ℕ → List Bool := fun n => n.rec [] fun n l => l ++ [bif n == 0 then true else t ((l ++ [true], n), (l ++ [false], n))]
  have hF (n) : F n = pre K n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : pre K (n+1) = pre K n ++ [@decide (K n) (Classical.dec _)] := by simp [pre, List.range_succ]
      change F n ++ [bif n == 0 then true else t ((F n ++ [true], n), (F n ++ [false], n))] = _
      rw [ih, e]
      refine congrArg (fun b => pre K n ++ [b]) ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [h0]
      · have : (n == 0) = false := by simp; omega
        rw [this, cond_false, Bool.eq_iff_iff]
        exact (step n hn).trans (by simp)
  have ap (b : Bool) : Computable fun x : ℕ × (ℕ × List Bool) => (x.2.2 ++ [b], x.2.1) :=
    (Primrec.pair (Primrec.list_append.comp (Primrec.snd.comp .snd) (.const [b])) (Primrec.fst.comp .snd)).to_comp
  have cF : Computable F := by
    have z : Computable fun x : ℕ × (ℕ × List Bool) => (x.2.1 == 0) := (Primrec.beq.comp (Primrec.fst.comp .snd) (.const 0)).to_comp
    have g : Computable₂ fun (_ : ℕ) (x : ℕ × List Bool) => x.2 ++ [bif x.1 == 0 then true else t ((x.2 ++ [true], x.1), (x.2 ++ [false], x.1))] :=
      Primrec.list_append.to_comp.comp (Computable.snd.comp .snd)
        (Primrec.list_cons.to_comp.comp (Computable.cond z (.const true) (ht.comp ((ap true).pair (ap false)))) (.const []))
    exact Computable.nat_rec .id (.const []) g
  refine computablePred_of (f := fun n => (F (n+1)).getD n false)
    ((Primrec.list_getD false).to_comp.comp (cF.comp Computable.succ) .id) fun n => ?_
  refine (iff_of_eq (congrArg (fun l : List Bool => l.getD n false = true) (hF (n+1)))).trans ?_
  simp [pre]

end LogicUnity.CrossRepo.MainBench.Audit32
#print axioms LogicUnity.CrossRepo.MainBench.Audit32.late_compare
