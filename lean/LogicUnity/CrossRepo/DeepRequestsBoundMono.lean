import LogicUnity.CrossRepo.DeepRequestsValueStem

/-! Monotonicity of the copy-head transformers in their operator and transformer
arguments, with a threshold (note `I1-GAIN2-BOUND-draft.md`).

All transformers here read an operator only at points at or above the point of
evaluation. So comparisons are stated *from a threshold* `σ`: `LeFrom σ g h` says
`g x ≤ h x` for every `x ≥ σ`, and `TLe σ T T'` says that `T` applied to a monotone
expansive `g` stays below `T'` applied to an expansive `h` from `σ` on, whenever `g`
stays below `h` from `σ` on. Only the smaller operator needs to be monotone.

* `Delta_le`, `it_le`, `cp_le`, `deepStem_le`: the transformers are monotone in the
  transformer, the operator, the count and the increment.
* `deepStem_good`: copy-head stems over a monotone base send monotone expansive
  operators to monotone expansive operators (so they are monotone in the point).
* `chain_le_pchain`: if the point-dependent increment and count are at least `a` and
  `v` from `σ` on, the constant chains stay below the point-dependent chains from `σ`
  on.
* `copyLeaf_ge`: hence, if the increment and count do not drop above the point `s`,
  the copy-leaf limit of the A-R994 valuation can only undershoot: the parent's stem at
  `s` is at most the supremum of its children's stems at `s`. -/
namespace LogicUnity.CrossRepo.DeepRequestsBound

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue

/-- A monotone expansive operator. -/
def Good (g : Op) : Prop := Exp g ∧ Monotone g

/-- `g ≤ h` at every point from `σ` on. -/
def LeFrom (σ : O) (g h : Op) : Prop := ∀ x, σ ≤ x → g x ≤ h x

/-- A transformer that preserves monotone expansive operators. -/
def TGood (T : Transformer) : Prop := ∀ g, Good g → Good (T g)

/-- Comparison of transformers from the threshold `σ`. -/
def TLe (σ : O) (T T' : Transformer) : Prop :=
  ∀ g h, Good g → Exp h → LeFrom σ g h → LeFrom σ (T g) (T' h)

theorem action_good : Good (action 0) :=
  ⟨(calibrates 0).expansive,fun x y h => by
    change x + ω^x ≤ y + ω^y
    exact add_le_add h (opow_le_opow_right omega0_pos h)⟩

/-! ### The hierarchy and the marker -/

theorem Hier_le_from {g h : Op} (hg : Good g) (hh : Exp h) {σ : O} (le : LeFrom σ g h) :
    ∀ c, LeFrom σ (Hier g c) (Hier h c) := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => simpa only [Hier_zero] using le
  | add_one c ih =>
    intro x hx
    rw [Hier_add_one,Hier_add_one]
    apply Ordinal.iSup_le
    intro n
    have key : ∀ n : ℕ, (Hier g c)^[n] x ≤ (Hier h c)^[n] x ∧ x ≤ (Hier h c)^[n] x := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl,le_rfl⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact ⟨(Hier_mono hg.2 c ihn.1).trans (ih _ (hx.trans ihn.2)),
          ihn.2.trans (lt_Hier hh c _).le⟩
    exact (key n).1.trans (Ordinal.le_iSup (fun n : ℕ => (Hier h c)^[n] x) n)
  | limit c hl ih =>
    intro x hx
    rw [Hier_limit g hl,Hier_limit h hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 x hx).trans (Ordinal.le_iSup (fun ν : Set.Iio c => Hier h ν.1 x) μ)

theorem Delta_le (σ : O) : TLe σ Delta Delta := fun _ _ hg hh le x hx =>
  Hier_le_from hg hh le (ω^x) x hx

theorem Delta_good : TGood Delta := fun g hg =>
  ⟨fun x => (hg.1 x).trans (raises_B 0 g hg.1 x),fun x y hxy => by
    change Hier g (ω^x) x ≤ Hier g (ω^y) y
    exact (Hier_mono hg.2 _ hxy).trans
      (Hier_idx_mono hg.1 y (opow_le_opow_right omega0_pos hxy))⟩

/-! ### Transfinite iteration -/

theorem it_good {T : Transformer} (hT : TGood T) (hr : Raises T) {g : Op} (hg : Good g) :
    ∀ i, Good (it T i g) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rwa [iter_zero]
  | add_one i ih => rw [iter_succ]; exact hT _ ih
  | limit i hi ih =>
    refine ⟨it_exp hr hg.1 i,fun x y hxy => ?_⟩
    rw [iter_limit _ _ hi,iter_limit _ _ hi]
    exact Ordinal.iSup_le fun j => ((ih j.1 j.2).2 hxy).trans
      (Ordinal.le_iSup (fun k : Set.Iio i => it T k.1 g y) j)

theorem it_le_same {T T' : Transformer} {σ : O} (hT : TGood T) (hr : Raises T)
    (hr' : Raises T') (le : TLe σ T T') {g h : Op} (hg : Good g) (hh : Exp h)
    (gh : LeFrom σ g h) : ∀ i, LeFrom σ (it T i g) (it T' i h) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rw [iter_zero,iter_zero]; exact gh
  | add_one i ih =>
    rw [iter_succ,iter_succ]
    exact le _ _ (it_good hT hr hg i) (it_exp hr' hh i) ih
  | limit i hi ih =>
    intro x hx
    rw [iter_limit _ _ hi,iter_limit _ _ hi]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 x hx).trans
      (Ordinal.le_iSup (fun k : Set.Iio i => it T' k.1 h x) j)

theorem it_le {T T' : Transformer} {σ : O} (hT : TGood T) (hr : Raises T)
    (hr' : Raises T') (le : TLe σ T T') {g h : Op} (hg : Good g) (hh : Exp h)
    (gh : LeFrom σ g h) {i j : O} (ij : i ≤ j) : LeFrom σ (it T i g) (it T' j h) :=
  fun x hx => (it_le_same hT hr hr' le hg hh gh i x hx).trans ((it_strict hr' hh x).monotone ij)

/-! ### Copy heads -/

theorem cp_good {S : Transformer} (hS : TGood S) (hr : Raises S) (v : O) : TGood (cp S v) :=
  fun g hg => ⟨fun x => (hg.1 x).trans (cp_raises hr v g hg.1 x),fun x y hxy => by
    change it S (ω^(v+ω^x)) g x ≤ it S (ω^(v+ω^y)) g y
    exact ((it_good hS hr hg _).2 hxy).trans ((it_strict hr hg.1 y).monotone
      (opow_le_opow_right omega0_pos (add_le_add_right (opow_le_opow_right omega0_pos hxy) v)))⟩

theorem cp_le {S S' : Transformer} {σ : O} (hS : TGood S) (hr : Raises S) (hr' : Raises S')
    (le : TLe σ S S') {v v' : O} (vv : v ≤ v') : TLe σ (cp S v) (cp S' v') :=
  fun _ _ hg hh gh x hx =>
    it_le hS hr hr' le hg hh gh (opow_le_opow_right omega0_pos (add_le_add_left vv _)) x hx

theorem deepStem_good : ∀ (a : O) {S : Transformer},TGood S → Raises S → ∀ v,
    TGood (deepStem a S v) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro S hS hr v g hg
    refine ⟨fun x => (hg.1 x).trans (deepStem_raises a hr v g hg.1 x),?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero]; exact (cp_good hS hr v g hg).2
    · have ch : ∀ n, TGood (chain i S v n) := by
        intro n
        induction n with
        | zero => exact ih i (Order.lt_succ i) hS hr v
        | succ n ihn =>
          rw [chain_succ]; exact ih i (Order.lt_succ i) ihn (chain_raises i hr v n) 0
      intro x y hxy
      rw [Order.succ_eq_add_one,deepStem_succ,deepStem_succ]
      exact Ordinal.iSup_le fun n => ((ch n g hg).2 hxy).trans
        (Ordinal.le_iSup (fun n : ℕ => chain i S v n g y) n)
    · intro x y hxy
      rw [deepStem_limit la,deepStem_limit la]
      exact Ordinal.iSup_le fun μ => ((ih μ.1 μ.2 hS hr v g hg).2 hxy).trans
        (Ordinal.le_iSup (fun μ : Set.Iio a => deepStem μ.1 S v g y) μ)

theorem chain_good (a : O) {S : Transformer} (hS : TGood S) (hr : Raises S) (v : O) :
    ∀ n, TGood (chain a S v n)
  | 0 => deepStem_good a hS hr v
  | n+1 => by
    rw [chain_succ]; exact deepStem_good a (chain_good a hS hr v n) (chain_raises a hr v n) 0

theorem deepStem_le_same : ∀ (a : O) {S S' : Transformer} {σ : O},TGood S → Raises S →
    Raises S' → TLe σ S S' → ∀ {v v' : O},v ≤ v' → TLe σ (deepStem a S v) (deepStem a S' v') := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro S S' σ hS hr hr' le v v' vv
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero,deepStem_zero]; exact cp_le hS hr hr' le vv
    · have ch : ∀ n, TLe σ (chain i S v n) (chain i S' v' n) := by
        intro n
        induction n with
        | zero => exact ih i (Order.lt_succ i) hS hr hr' le vv
        | succ n ihn =>
          rw [chain_succ,chain_succ]
          exact ih i (Order.lt_succ i) (chain_good i hS hr v n) (chain_raises i hr v n)
            (chain_raises i hr' v' n) ihn le_rfl
      intro g h hg hh gh x hx
      rw [Order.succ_eq_add_one,deepStem_succ,deepStem_succ]
      exact Ordinal.iSup_le fun n => (ch n g h hg hh gh x hx).trans
        (Ordinal.le_iSup (fun n : ℕ => chain i S' v' n h x) n)
    · intro g h hg hh gh x hx
      rw [deepStem_limit la,deepStem_limit la]
      exact Ordinal.iSup_le fun μ => (ih μ.1 μ.2 hS hr hr' le vv g h hg hh gh x hx).trans
        (Ordinal.le_iSup (fun μ : Set.Iio a => deepStem μ.1 S' v' h x) μ)

/-- **Monotonicity of copy-head stems** in the increment, the base transformer, the count
and the operator, from a threshold. -/
theorem deepStem_le {a b : O} (ab : a ≤ b) {S S' : Transformer} {σ : O} (hS : TGood S)
    (hr : Raises S) (hr' : Raises S') (le : TLe σ S S') {v v' : O} (vv : v ≤ v') :
    TLe σ (deepStem a S v) (deepStem b S' v') :=
  fun g h hg hh gh x hx => (deepStem_le_same a hS hr hr' le vv g h hg hh gh x hx).trans
    (stem_mono hr' v' hh x b ab)

/-- A transformer compares with itself from any threshold when it is built from `Delta`
by copy heads. -/
theorem deepStem_refl (a : O) {S : Transformer} {σ : O} (hS : TGood S) (hr : Raises S)
    (le : TLe σ S S) (v : O) : TLe σ (deepStem a S v) (deepStem a S v) :=
  deepStem_le le_rfl hS hr hr le le_rfl

/-! ### Constant chains below point-dependent chains -/

theorem pStem_ge {X X' : Transformer} {σ a v : O} {A V : O → O} (hX : TGood X) (hr : Raises X)
    (hr' : Raises X') (le : TLe σ X X') (hA : ∀ x, σ ≤ x → a ≤ A x)
    (hV : ∀ x, σ ≤ x → v ≤ V x) : TLe σ (deepStem a X v) (pStem A X' V) :=
  fun g h hg hh gh x hx => deepStem_le (hA x hx) hX hr hr' le (hV x hx) g h hg hh gh x hx

/-- **`chain ≤ pchain`.** -/
theorem chain_le_pchain {a v σ : O} {A V : O → O} {S S' : Transformer} (hS : TGood S)
    (hr : Raises S) (hr' : Raises S') (le : TLe σ S S') (hA : ∀ x, σ ≤ x → a ≤ A x)
    (hV : ∀ x, σ ≤ x → v ≤ V x) : ∀ n, TLe σ (chain a S v n) (pchain A S' V n)
  | 0 => pStem_ge hS hr hr' le hA hV
  | n+1 => by
    rw [chain_succ,pchain_succ]
    exact pStem_ge (chain_good a hS hr v n) (chain_raises a hr v n) (pchain_raises A hr' V n)
      (chain_le_pchain hS hr hr' le hA hV n) hA (fun _ _ => le_rfl)

theorem pchain_strict (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) {g : Op}
    (hg : Exp g) (s : O) : StrictMono (fun n => pchain A S V n g s) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [pchain_succ]; exact self_lt (A s) (pchain_raises A hS V n) hg s

/-- **The copy-leaf limit only undershoots** when the increment and the count do not
drop above the point: the stem of `copy b (node k nil)` at `s` is at most the supremum of
the stems of its children `rep (copy · k) (2^(m+1)) b`. -/
theorem copyLeaf_ge {A V : O → O} {S : Transformer} (hS : TGood S) (hr : Raises S) {s : O}
    (le : TLe s S S) {g : Op} (hg : Good g) (hA : ∀ x, s ≤ x → A s ≤ A x)
    (hV : ∀ x, s ≤ x → V s ≤ V x) :
    deepStem (A s + 1) S (V s) g s ≤ ⨆ m : ℕ, pchain A S V (2^(m+1)-1) g s := by
  rw [deepStem_succ]
  apply Ordinal.iSup_le
  intro n
  have h1 := chain_le_pchain (σ := s) hS hr hr le hA hV n g g hg hg.1 (fun _ _ => le_rfl) s le_rfl
  have le2 : n ≤ 2^(n+1)-1 := by have h := Nat.lt_two_pow_self (n:=n+1); omega
  exact h1.trans (((pchain_strict A hr V hg.1 s).monotone le2).trans
    (Ordinal.le_iSup (fun m : ℕ => pchain A S V (2^(m+1)-1) g s) n))

end LogicUnity.CrossRepo.DeepRequestsBound

#print axioms LogicUnity.CrossRepo.DeepRequestsBound.deepStem_le
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.deepStem_good
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.chain_le_pchain
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.copyLeaf_ge
