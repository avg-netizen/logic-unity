import LogicUnity.CrossRepo.DeepRequestsBoundLaw

/-! Regular operators for the limit inequality of the A-R994 valuation (note
`I1-GAIN2-LIMIT-draft.md`).

`Reg g`: `g` is monotone and expansive, at least doubles (`y + y ≤ g y`), and its excess
`g y - y` over the argument is monotone. `TReg T`: `T` sends regular operators to regular
operators.

* `hier_add_eq`: from index 1 on, a hierarchy over a regular operator is additively
  principal above its argument (`s + Hier g c s = Hier g c s`), so its excess is itself.
* `Delta_reg`, `cp_reg`, `deepStem_reg`, `pStem_reg`: the marker and all copy-head stems
  preserve regularity (the last with monotone increment and count).
* `reg_action`, `omop_reg`: the start operator and the operator of the pair are
  regular. -/
namespace LogicUnity.CrossRepo.DeepRequestsLimit

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer Approaches iter_zero iter_one iter_succ iter_limit
  iter_normal iter_add)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound

theorem sub_mono {a b : O} (h : a ≤ b) (c : O) : a - c ≤ b - c :=
  Ordinal.sub_le.2 (h.trans (Ordinal.le_add_sub b c))

/-- A regular operator. -/
def Reg (g : Op) : Prop := Good g ∧ (∀ y, y + y ≤ g y) ∧ Monotone (fun y => g y - y)

/-- A transformer preserving regular operators. -/
def TReg (T : Transformer) : Prop := ∀ g, Reg g → Reg (T g)

theorem reg_action : Reg (action 0) := by
  refine ⟨action_good,fun y => ?_,fun x y hxy => ?_⟩
  · change y + y ≤ y + ω^y
    exact add_le_add le_rfl (right_le_opow y one_lt_omega0)
  · change (x + ω^x) - x ≤ (y + ω^y) - y
    rw [Ordinal.add_sub_cancel,Ordinal.add_sub_cancel]
    exact opow_le_opow_right omega0_pos hxy

/-! ### Hierarchies above index 1 are principal -/

theorem hier_closed {g : Op} (hg : Good g) {c : O} (hc : 1 ≤ c) (s : O) :
    ∀ x, x < Hier g c s → g x < Hier g c s := by
  have succ : ∀ d x, x < Hier g (d+1) s → g x < Hier g (d+1) s := by
    intro d x hx
    rw [Hier_add_one] at hx ⊢
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hx
    have h1 : g x ≤ (Hier g d)^[n+1] s := by
      rw [Function.iterate_succ_apply']
      have a : g x ≤ Hier g d x := by
        have := Hier_idx_mono hg.1 x (zero_le (a := d))
        rwa [Hier_zero] at this
      exact a.trans (Hier_mono hg.2 d hn.le)
    have h2 : (Hier g d)^[n+1] s < (Hier g d)^[n+2] s := by
      rw [Function.iterate_succ_apply' _ (n+1)]
      exact lt_Hier hg.1 d _
    exact (h1.trans_lt h2).trans_le (Ordinal.le_iSup (fun n : ℕ => (Hier g d)^[n] s) (n+2))
  rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨d,rfl⟩|lc
  · exact absurd hc (by simp)
  · rw [Order.succ_eq_add_one]; exact succ d
  · intro x hx
    rw [Hier_limit g lc] at hx ⊢
    obtain ⟨μ,hμ⟩ := Ordinal.lt_iSup_iff.1 hx
    have hx' : x < Hier g (μ.1+1) s := hμ.trans_le (Hier_le_add_one hg.1 μ.1 s)
    have lt : μ.1 + 1 < c := lc.add_one_lt μ.2
    exact (succ μ.1 x hx').trans_le
      (Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 s) ⟨μ.1+1,lt⟩)

theorem hier_principal {g : Op} (hg : Reg g) {c : O} (hc : 1 ≤ c) (s : O) :
    IsPrincipal (· + ·) (Hier g c s) :=
  isPrincipal_add_iff_add_self_lt.2 fun b hb =>
    (hg.2.1 b).trans_lt (hier_closed hg.1 hc s b hb)

theorem hier_add_eq {g : Op} (hg : Reg g) {c : O} (hc : 1 ≤ c) (s : O) :
    s + Hier g c s = Hier g c s :=
  (hier_principal hg hc s).add_eq_right (lt_Hier hg.1.1 c s)

theorem hier_sub_eq {g : Op} (hg : Reg g) {c : O} (hc : 1 ≤ c) (s : O) :
    Hier g c s - s = Hier g c s :=
  Ordinal.sub_eq_of_add_eq (hier_add_eq hg hc s)

theorem hier_good {g : Op} (hg : Good g) (c : O) : Good (Hier g c) :=
  ⟨lt_Hier hg.1 c,Hier_mono hg.2 c⟩

/-- A hierarchy with a monotone index of at least 1 is regular. -/
theorem reg_hier {g : Op} (hg : Reg g) {C : O → O} (hC : Monotone C) (h1 : ∀ s, 1 ≤ C s) :
    Reg (fun s => Hier g (C s) s) := by
  refine ⟨⟨fun s => lt_Hier hg.1.1 _ s,fun x y hxy => ?_⟩,fun y => ?_,fun x y hxy => ?_⟩
  · exact (Hier_mono hg.1.2 _ hxy).trans (Hier_idx_mono hg.1.1 y (hC hxy))
  · have := Hier_idx_mono hg.1.1 y (zero_le (a := C y))
    rw [Hier_zero] at this
    exact (hg.2.1 y).trans this
  · dsimp only
    rw [hier_sub_eq hg (h1 x),hier_sub_eq hg (h1 y)]
    exact (Hier_mono hg.1.2 _ hxy).trans (Hier_idx_mono hg.1.1 y (hC hxy))

/-! ### Suprema and iteration -/

theorem reg_iSup {ι : Type _} [Small.{0} ι] [Nonempty ι] (h : ι → Op) (H : ∀ j, Reg (h j)) :
    Reg (fun y => ⨆ j, h j y) := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  refine ⟨⟨fun y => ((H j0).1.1 y).trans_le (Ordinal.le_iSup (fun j => h j y) j0),
    fun x y hxy => Ordinal.iSup_le fun j => ((H j).1.2 hxy).trans
      (Ordinal.le_iSup (fun j => h j y) j)⟩,
    fun y => ((H j0).2.1 y).trans (Ordinal.le_iSup (fun j => h j y) j0),fun x y hxy => ?_⟩
  dsimp only
  rw [Ordinal.sub_le]
  apply Ordinal.iSup_le
  intro j
  have e1 : h j x ≤ x + (h j x - x) := Ordinal.le_add_sub _ _
  have e2 : h j x - x ≤ h j y - y := (H j).2.2 hxy
  have e3 : h j y - y ≤ (⨆ j, h j y) - y :=
    sub_mono (Ordinal.le_iSup (fun j => h j y) j) y
  exact e1.trans (add_le_add le_rfl (e2.trans e3))

theorem it_reg {T : Transformer} (hT : TReg T) {g : Op} (hg : Reg g) : ∀ i, Reg (it T i g) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rwa [iter_zero]
  | add_one i ih => rw [iter_succ]; exact hT _ ih
  | limit i hi ih =>
    have e : it T i g = fun s => ⨆ j : Set.Iio i, it T j.1 g s := funext (iter_limit T g hi)
    rw [e]
    have : Nonempty (Set.Iio i) := ⟨⟨0,pos_iff_ne_zero.2 hi.ne_bot⟩⟩
    exact reg_iSup (fun (j : Set.Iio i) => it T j.1 g) fun j => ih j.1 j.2

/-- Iteration with a monotone point-dependent count is regular. -/
theorem it_var_reg {T : Transformer} (hT : TReg T) (hr : Raises T) {g : Op} (hg : Reg g)
    {I : O → O} (hI : Monotone I) : Reg (fun s => it T (I s) g s) := by
  refine ⟨⟨fun s => (it_reg hT hg (I s)).1.1 s,fun x y hxy => ?_⟩,
    fun y => (it_reg hT hg (I y)).2.1 y,fun x y hxy => ?_⟩
  · exact ((it_reg hT hg (I x)).1.2 hxy).trans ((it_strict hr hg.1.1 y).monotone (hI hxy))
  · dsimp only
    exact ((it_reg hT hg (I x)).2.2 hxy).trans
      (sub_mono ((it_strict hr hg.1.1 y).monotone (hI hxy)) y)

/-! ### Markers and copy heads -/

theorem Delta_reg : TReg Delta := fun _ hg =>
  reg_hier hg (fun _ _ h => opow_le_opow_right omega0_pos h)
    (fun s => Order.one_le_iff_pos.2 (opow_pos s omega0_pos))

theorem cp_reg {S : Transformer} (hS : TReg S) (hr : Raises S) (v : O) : TReg (cp S v) :=
  fun _ hg => it_var_reg hS hr hg (fun _ _ h => opow_le_opow_right omega0_pos
    (add_le_add le_rfl (opow_le_opow_right omega0_pos h)))

theorem deepStem_reg : ∀ (a : O) {S : Transformer}, TReg S → Raises S → ∀ v,
    TReg (deepStem a S v) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro S hS hr v g hg
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero]; exact cp_reg hS hr v g hg
    · have ch : ∀ n, TReg (chain i S v n) := by
        intro n
        induction n with
        | zero => exact ih i (Order.lt_succ i) hS hr v
        | succ n ihn =>
          rw [chain_succ]; exact ih i (Order.lt_succ i) ihn (chain_raises i hr v n) 0
      rw [Order.succ_eq_add_one]
      have e : deepStem (i+1) S v g = fun s => ⨆ n : ℕ, chain i S v n g s :=
        funext (deepStem_succ i S v g)
      rw [e]
      exact reg_iSup (fun n : ℕ => chain i S v n g) fun n => ch n g hg
    · have e : deepStem a S v g = fun s => ⨆ μ : Set.Iio a, deepStem μ.1 S v g s :=
        funext (deepStem_limit la S v g)
      rw [e]
      have : Nonempty (Set.Iio a) := ⟨⟨0,pos_iff_ne_zero.2 la.ne_bot⟩⟩
      exact reg_iSup (fun μ : Set.Iio a => deepStem μ.1 S v g)
        fun μ => ih μ.1 μ.2 hS hr v g hg

theorem pStem_reg {A V : O → O} {X : Transformer} (hX : TReg X) (hG : TGood X) (hr : Raises X)
    (hR : TRefl X) (hA : Monotone A) (hV : Monotone V) : TReg (pStem A X V) := by
  intro g hg
  refine ⟨pStem_good hG hr hR hA hV g hg.1,
    fun y => (hg.2.1 y).trans (pStem_raises A hr V g hg.1.1 y).le,fun x y hxy => ?_⟩
  change deepStem (A x) X (V x) g x - x ≤ deepStem (A y) X (V y) g y - y
  exact ((deepStem_reg (A x) hX hr (V x) g hg).2.2 hxy).trans
    (sub_mono (deepStem_le (hA hxy) hG hr hr (hR y) (hV hxy) g g hg.1 hg.1.1
      (fun _ _ => le_rfl) y le_rfl) y)

/-- The operator of the pair (`om`, `kf`) under `ev`. -/
noncomputable def omop : Op := pStem (fun x => ω^x) Delta (fun _ => 0) (action 0)

theorem omop_reg : Reg omop :=
  pStem_reg Delta_reg Delta_good (raises_B 0) Delta_refl
    (fun _ _ h => opow_le_opow_right omega0_pos h) monotone_const _ reg_action

end LogicUnity.CrossRepo.DeepRequestsLimit

#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.hier_add_eq
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.deepStem_reg
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.pStem_reg
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.omop_reg
