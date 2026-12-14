import LogicUnity.Lanes.AstraA3.Value

/-! The transformer of a copy head with nodes hung under it (note A-R980).

A copy head over a body with stem `S` and count `v` has the stem
`cp S v g s = it S (ω^(v+ω^s)) g s` (`AstraA3.Term.eval`). When the head carries a
list of nodes of value `a`, the literal limit rules are: a last node without
children repeats the head block (so value `a+1` is the supremum of the finite
iterations of value `a`), and limits inside the list are continuous. `deepStem a`
is the transformer these rules force, by recursion on `a`.

This file proves what the rank theorem needs: the stems raise, they are strictly
monotone in `a`, and the two limit rules converge. -/
namespace LogicUnity.CrossRepo.DeepStem

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Ordinal

/-- A copy head over a body. -/
noncomputable def cp (S : Transformer) (v : O) : Transformer :=
  fun g s => it S (ω^(v+ω^s)) g s

/-- A copy head over a body, with nodes of value `a` under the head. -/
noncomputable def deepStem (a : O) : Transformer → O → Transformer :=
  Ordinal.limitRecOn a (fun S v => cp S v)
    (fun _ Φ S v g s => ⨆ n : ℕ,((fun X => Φ X 0)^[n] (Φ S v)) g s)
    (fun l _ ih S v g s => ⨆ μ : Set.Iio l,ih μ.1 μ.2 S v g s)

/-- The finite iterations of the head block of value `a`. -/
noncomputable def chain (a : O) (S : Transformer) (v : O) (n : ℕ) : Transformer :=
  (fun X => deepStem a X 0)^[n] (deepStem a S v)

theorem deepStem_zero (S : Transformer) (v : O) : deepStem 0 S v = cp S v := by
  unfold deepStem; rw [limitRecOn_zero]

theorem deepStem_succ (a : O) (S : Transformer) (v : O) (g : Op) (s : O) :
    deepStem (a+1) S v g s = ⨆ n : ℕ,chain a S v n g s := by
  unfold chain deepStem; rw [limitRecOn_add_one]

theorem deepStem_limit {l : O} (hl : IsSuccLimit l) (S : Transformer) (v : O) (g : Op) (s : O) :
    deepStem l S v g s = ⨆ μ : Set.Iio l,deepStem μ.1 S v g s := by
  unfold deepStem; rw [limitRecOn_limit _ _ _ _ hl]

theorem chain_zero (a : O) (S : Transformer) (v : O) : chain a S v 0 = deepStem a S v := rfl

theorem chain_succ (a : O) (S : Transformer) (v : O) (n : ℕ) :
    chain a S v (n+1) = deepStem a (chain a S v n) 0 := Function.iterate_succ_apply' ..

theorem cp_raises {S : Transformer} (hS : Raises S) (v : O) : Raises (cp S v) := by
  intro g hg s
  have h := it_strict hS hg s (opow_pos (v+ω^s) omega0_pos)
  simpa only [iter_zero,cp] using h

theorem deepStem_raises : ∀ (a : O) {S : Transformer},Raises S → ∀ v,Raises (deepStem a S v) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro S hS v g hg s
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero]; exact cp_raises hS v g hg s
    · rw [Order.succ_eq_add_one,deepStem_succ]
      exact (ih i (Order.lt_succ i) hS v g hg s).trans_le
        (Ordinal.le_iSup (fun n : ℕ => chain i S v n g s) 0)
    · rw [deepStem_limit la]
      have pos : (0:O)<a := pos_iff_ne_zero.2 la.ne_bot
      exact (ih 0 pos hS v g hg s).trans_le
        (Ordinal.le_iSup (fun μ : Set.Iio a => deepStem μ.1 S v g s) ⟨0,pos⟩)

theorem chain_raises (a : O) {S : Transformer} (hS : Raises S) (v : O) (n : ℕ) :
    Raises (chain a S v n) := by
  induction n with
  | zero => exact deepStem_raises a hS v
  | succ n ih => rw [chain_succ]; exact deepStem_raises a ih 0

/-- One more head block is strictly more. -/
theorem self_lt : ∀ (a : O) {X : Transformer},Raises X → ∀ {g : Op},Exp g → ∀ s,
    X g s<deepStem a X 0 g s := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro X hX g hg s
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero]
      have one : (1:O)<ω^(0+ω^s) :=
        one_lt_opow.mpr ⟨one_lt_omega0,by rw [zero_add]; exact (opow_pos s omega0_pos).ne'⟩
      have h := it_strict hX hg s one
      simpa only [iter_one,cp] using h
    · rw [Order.succ_eq_add_one,deepStem_succ]
      exact (ih i (Order.lt_succ i) hX hg s).trans_le
        (Ordinal.le_iSup (fun n : ℕ => chain i X 0 n g s) 0)
    · rw [deepStem_limit la]
      have pos : (0:O)<a := pos_iff_ne_zero.2 la.ne_bot
      exact (ih 0 pos hX hg s).trans_le
        (Ordinal.le_iSup (fun μ : Set.Iio a => deepStem μ.1 X 0 g s) ⟨0,pos⟩)

theorem chain_strict (a : O) {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g)
    (s : O) : StrictMono (fun n => chain a S v n g s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [chain_succ]
  exact self_lt a (chain_raises a hS v n) hg s

theorem lt_succ_stem (a : O) {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g)
    (s : O) : deepStem a S v g s<deepStem (a+1) S v g s := by
  rw [deepStem_succ]
  exact (chain_strict a hS v hg s (Nat.lt_succ_self 0)).trans_le
    (Ordinal.le_iSup (fun n : ℕ => chain a S v n g s) 1)

theorem stem_mono {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g) (s : O) :
    ∀ (b : O) {a : O},a ≤ b → deepStem a S v g s ≤ deepStem b S v g s := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a ab
    rcases ab.lt_or_eq with lt|rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with rfl|⟨i,rfl⟩|lb
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at lt ⊢
        exact (ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt)).trans
          (lt_succ_stem i hS v hg s).le
      · rw [deepStem_limit lb]
        exact Ordinal.le_iSup (fun μ : Set.Iio b => deepStem μ.1 S v g s) ⟨a,lt⟩
    · exact le_rfl

theorem stem_strict {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g) (s : O)
    {a b : O} (h : a<b) : deepStem a S v g s<deepStem b S v g s :=
  (lt_succ_stem a hS v hg s).trans_le (stem_mono hS v hg s b (Order.add_one_le_of_lt h))

/-- The rule of a last node without children: the head block is repeated. -/
theorem approaches_succ (a : O) {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g)
    (s : O) : Approaches (fun m => chain a S v (2^m-1) g s) (deepStem (a+1) S v g s) := by
  have mono := (chain_strict a hS v hg s).monotone
  rw [deepStem_succ]
  refine ⟨fun m => ?_,?_⟩
  · exact (chain_strict a hS v hg s (Nat.lt_succ_self (2^m-1))).trans_le
      (Ordinal.le_iSup (fun n : ℕ => chain a S v n g s) (2^m-1+1))
  · apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => chain a S v n g s) (2^(m+1)-1)
    · apply Ordinal.iSup_le
      intro n
      have le : n ≤ 2^(n+1)-1 := by have h := Nat.lt_two_pow_self (n:=n+1); omega
      exact (mono le).trans
        (Ordinal.le_iSup (fun m : ℕ => chain a S v (2^(m+1)-1) g s) n)

/-- Limits inside the list of nodes are continuous. -/
theorem approaches_limit {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g) (s : O)
    {lam : ℕ → O} {a : O} (h : Approaches lam a) :
    Approaches (fun m => deepStem (lam m) S v g s) (deepStem a S v g s) := by
  have la : IsSuccLimit a := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · exact (not_lt_zero (h.1 0)).elim
    · have le : (⨆ m,lam (m+1)) ≤ i := Ordinal.iSup_le fun m => Order.lt_succ_iff.mp (h.1 (m+1))
      rw [h.2] at le
      exact ((Order.lt_succ i).not_ge le).elim
    · exact la
  refine ⟨fun m => stem_strict hS v hg s (h.1 m),?_⟩
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (stem_strict hS v hg s (h.1 (m+1))).le
  · rw [deepStem_limit la]
    apply Ordinal.iSup_le
    rintro ⟨μ,hμ⟩
    have hμ' : μ<⨆ m,lam (m+1) := by rw [h.2]; exact hμ
    obtain ⟨m,hm⟩ := (Ordinal.lt_iSup_iff).mp hμ'
    exact (stem_mono hS v hg s _ hm.le).trans
      (Ordinal.le_iSup (fun m : ℕ => deepStem (lam (m+1)) S v g s) m)

#print axioms deepStem_raises
#print axioms approaches_succ
#print axioms approaches_limit
end LogicUnity.CrossRepo.DeepStem
