import LogicUnity.CrossRepo.Gain2Level2Upper
import LogicUnity.CrossRepo.DeepRequestsBoundLaw
import LogicUnity.CrossRepo.DeepRequestsLimitInv

/-! **Uniform against point-dependent head counts** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-HEADCOUNT-draft.md`).

The copy-leaf rule replaces a head with list `node k nil` by `2^m` heads with list `k`, `m`
the limit index chosen at the roots. `ptStem A S V` is the *per-point* reading of such a
head: at every point the supremum over the number of heads,
`ptStem A S V g s = ⨆ n, pchain A S V n g s`.

* `ptStem_copyLeaf`: the per-point stem is the exact limit of the copy-leaf children
  (the A-R994 `ev` reads the head as `deepStem (A s + 1)`, which is only `≤`,
  `ev_copyLeaf_le_ptStem`). `ptStem_good`, `ptStem_refl`: it is regular.
* `Xω = ptStem δ Delta 0`: the per-point head chain over `k'`. `Xω kfop 0 = z`
  (`z = sup_n y n`, the supremum of the A-R1023 chain values) and `Wd ≤ z`.
* **`comp_le_z` (uniform cap):** every finite composition `X m₁ (X m₂ (… kfop))` of head
  chains with fixed head counts has value at most `y (M + length) ≤ z` at `0`.
* **`ptStem_passes` (per-point passes):** one more head, or one more per-point chain,
  over `Xω kfop` exceeds `z`, hence exceeds `Wd`.

So a finite number of independently indexed copies of a copy-leaf head never passes `z`;
reading the head count per point passes it with a single extra application. -/
namespace LogicUnity.CrossRepo.Gain2HeadCountOmega

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Body)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X X_succ X_raises X_exp δ y y_le_z z)
open LogicUnity.CrossRepo.Gain2NestedDiag (Gm Gm_le_y)
open LogicUnity.CrossRepo.Gain2Level2Upper (Wd sup_Gm_eq_Wd)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (le_f0)

private abbrev O := Ordinal.{0}

/-! ### The per-point stem -/

/-- A head whose number of copies is read at the point: the supremum of the chains. -/
noncomputable def ptStem (A : O → O) (S : Transformer) (V : O → O) : Transformer :=
  fun g s => ⨆ n : ℕ, pchain A S V n g s

theorem pchain_lt_succ (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) {g : Op}
    (hg : Exp g) (s : O) (n : ℕ) : pchain A S V n g s < pchain A S V (n+1) g s := by
  rw [pchain_succ]
  exact self_lt (A s) (pchain_raises A hS V n) hg s

theorem pchain_mono_n (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) {g : Op}
    (hg : Exp g) (s : O) : Monotone (fun n => pchain A S V n g s) :=
  monotone_nat_of_le_succ fun n => (pchain_lt_succ A hS V hg s n).le

theorem le_ptStem (A : O → O) (S : Transformer) (V : O → O) (g : Op) (s : O) (n : ℕ) :
    pchain A S V n g s ≤ ptStem A S V g s :=
  Ordinal.le_iSup (fun n : ℕ => pchain A S V n g s) n

/-- **The per-point stem is the exact limit of the copy-leaf children** (child `m+1` has
`2^(m+1)` heads, i.e. `pchain (2^(m+1)-1)`). -/
theorem ptStem_copyLeaf (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) {g : Op}
    (hg : Exp g) (s : O) :
    (⨆ m : ℕ, pchain A S V (2^(m+1)-1) g s) = ptStem A S V g s := by
  refine le_antisymm (Ordinal.iSup_le fun m => le_ptStem A S V g s _) ?_
  refine Ordinal.iSup_le fun n => ?_
  have hn : n ≤ 2^(n+1)-1 := by
    have := Nat.lt_two_pow_self (n := n+1); omega
  exact (pchain_mono_n A hS V hg s hn).trans
    (Ordinal.le_iSup (fun m : ℕ => pchain A S V (2^(m+1)-1) g s) n)

/-- The per-point stem dominates the A-R994 reading of a copy-leaf head. -/
theorem ev_copyLeaf_le_ptStem (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Good g) (s : O)
    (hS : TGood (ev b ρ).stem) (hR : TRefl (ev b ρ).stem)
    (hA : ∀ x, s ≤ x → incr k ρ s ≤ incr k ρ x)
    (hV : ∀ x, s ≤ x → (ev b ρ).val s ≤ (ev b ρ).val x) :
    (ev (.copy b (.node k .nil)) ρ).act g s ≤ ptStem (incr k ρ) (ev b ρ).stem (ev b ρ).val g s := by
  refine (ev_copyLeaf_ge b k ρ hg s hS hR hA hV).trans ?_
  refine Ordinal.iSup_le fun m => ?_
  have e : (ev (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s =
      pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val (2^(m+1)-1) g s := by
    have p : 2^(m+1) = (2^(m+1)-1)+1 := by have := Nat.one_le_two_pow (n:=m+1); omega
    conv_lhs => rw [p]
    rw [Val.act_zero _ (rep_copy b k ρ _).1,(rep_copy b k ρ _).2]
  rw [e]; exact le_ptStem _ _ _ g s _

theorem ptStem_raises (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) :
    Raises (ptStem A S V) := fun g hg s =>
  (pchain_raises A hS V 0 g hg s).trans_le (le_ptStem A S V g s 0)

/-- The per-point stem is regular when the chains are. -/
theorem ptStem_good {A V : O → O} {S : Transformer} (hS : TGood S) (hr : Raises S)
    (hR : TRefl S) (hA : Monotone A) (hV : Monotone V) : TGood (ptStem A S V) := by
  intro g hg
  refine ⟨fun x => (hg.1 x).trans (ptStem_raises A hr V g hg.1 x), fun x x' hx => ?_⟩
  refine Ordinal.iSup_le fun n => ?_
  exact (((pchain_regular hS hr hR hA hV n).1 g hg).2 hx).trans (le_ptStem A S V g x' n)

theorem ptStem_refl {A V : O → O} {S : Transformer} (hS : TGood S) (hr : Raises S)
    (hR : TRefl S) (hA : Monotone A) (hV : Monotone V) : TRefl (ptStem A S V) := by
  intro σ g h hg hh le x hx
  refine Ordinal.iSup_le fun n => ?_
  exact ((pchain_regular hS hr hR hA hV n).2 σ g h hg hh le x hx).trans (le_ptStem A S V h x n)

/-! ### The head chains over `k'` -/

/-- The per-point head chain over `k'`. -/
noncomputable def Xω : Transformer := ptStem δ Delta (fun _ => 0)

theorem δ_mono : Monotone δ := incr_monotone _ _

theorem X_regular (n : ℕ) : TGood (X n) ∧ TRefl (X n) :=
  pchain_regular Delta_good (raises_B 0) Delta_refl δ_mono monotone_const n

theorem X_good (n : ℕ) {g : Op} (hg : Good g) : Good (X n g) := (X_regular n).1 g hg

/-- More heads, more value, at every point. -/
theorem X_mono_idx {h : Op} (hh : Exp h) (x : O) : Monotone (fun n => X n h x) :=
  pchain_mono_n δ (raises_B 0) (fun _ => 0) hh x

theorem Xω_kfop : Xω kfop 0 = z := rfl

theorem Wd_le_z : Wd ≤ z := by
  rw [← sup_Gm_eq_Wd]
  exact Ordinal.iSup_le fun n => (le_f0 _).trans ((Gm_le_y n).trans (y_le_z (n+1)))

theorem Xω_raises : Raises Xω := ptStem_raises δ (raises_B 0) _

theorem Xω_good : TGood Xω := ptStem_good Delta_good (raises_B 0) Delta_refl δ_mono monotone_const

/-! ### Uniform head counts cap at `z` -/

/-- Two chains with the same head count compose below one chain with one more head. -/
theorem twice_X (M : ℕ) {g : Op} (hg : Exp g) (x : O) : X M (X M g) x ≤ X (M+1) g x := by
  rw [X_succ]; exact twice_le (δ x) (X_raises M) 0 hg x

/-- The composition of chains with head counts `l` (outermost first) over `kfop`. -/
noncomputable def comp : List ℕ → Op
  | [] => kfop
  | m :: l => X m (comp l)

theorem comp_good : ∀ l, Good (comp l)
  | [] => kfop_good
  | m :: l => X_good m (comp_good l)

/-- **Uniform cap, pointwise.** With all head counts at most `M`, the composition is below
the single chain with `M + length` heads. -/
theorem comp_le (M : ℕ) : ∀ l : List ℕ, (∀ m ∈ l, m ≤ M) →
    ∀ x, comp l x ≤ X (M + l.length) kfop x
  | [], _, x => by
    simp only [comp, List.length_nil, add_zero]
    exact (X_raises M kfop kfop_good.1 x).le
  | m :: l, hl, x => by
    have ih := comp_le M l (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'))
    have hm : m ≤ M + l.length := (hl m List.mem_cons_self).trans (Nat.le_add_right _ _)
    have g := comp_good l
    have hX : Exp (X (M + l.length) kfop) := X_exp _
    calc comp (m :: l) x = X m (comp l) x := rfl
      _ ≤ X (M + l.length) (comp l) x := X_mono_idx g.1 x hm
      _ ≤ X (M + l.length) (X (M + l.length) kfop) x :=
          (X_regular _).2 0 _ _ g hX (fun x' _ => ih x') x zero_le
      _ ≤ X (M + l.length + 1) kfop x := twice_X _ kfop_good.1 x
      _ = X (M + (m :: l).length) kfop x := by rw [List.length_cons, add_assoc]

/-- **Every finite composition of fixed-count head chains stays at most `z`.** -/
theorem comp_le_z (M : ℕ) (l : List ℕ) (hl : ∀ m ∈ l, m ≤ M) : comp l 0 ≤ z :=
  (comp_le M l hl 0).trans (y_le_z _)

/-! ### Per-point head counts pass `z` -/

theorem Xω_exp : Exp (Xω kfop) := fun x => (kfop_good.1 x).trans (Xω_raises kfop kfop_good.1 x)

/-- **Per-point passes.** One more per-point chain over `Xω kfop`, or one head with any
increment over the per-point stem, exceeds `z`, hence `Wd`. -/
theorem ptStem_passes (a : O) :
    z < Xω (Xω kfop) 0 ∧ z < deepStem a Xω 0 kfop 0 ∧ Wd < Xω (Xω kfop) 0 ∧
      Wd < deepStem a Xω 0 kfop 0 := by
  have h1 : z < Xω (Xω kfop) 0 := Xω_raises _ Xω_exp 0
  have h2 : z < deepStem a Xω 0 kfop 0 := self_lt a Xω_raises kfop_good.1 0
  exact ⟨h1, h2, Wd_le_z.trans_lt h1, Wd_le_z.trans_lt h2⟩

/-- **The dichotomy.** All fixed-count compositions are at most `z`; the per-point reading
of the head count exceeds `z` after one more application. -/
theorem headcount_dichotomy :
    Wd ≤ z ∧ (∀ (M : ℕ) (l : List ℕ), (∀ m ∈ l, m ≤ M) → comp l 0 ≤ z) ∧
      z < Xω (Xω kfop) 0 :=
  ⟨Wd_le_z, comp_le_z, (ptStem_passes 0).1⟩

end LogicUnity.CrossRepo.Gain2HeadCountOmega

#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.ptStem_copyLeaf
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.ev_copyLeaf_le_ptStem
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.ptStem_good
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.ptStem_refl
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.Wd_le_z
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.comp_le
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.comp_le_z
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.ptStem_passes
#print axioms LogicUnity.CrossRepo.Gain2HeadCountOmega.headcount_dichotomy
