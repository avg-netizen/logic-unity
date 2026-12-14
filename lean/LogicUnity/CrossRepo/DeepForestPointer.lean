import LogicUnity.CrossRepo.DeepPairsExact

/-! Pointers over forests that contain the pair (note A-R985).

`kf` is the pair as a forest element (`DeepItemsSyntax`); its operator `OM x` is the
least ordinal above `x` fixed by every depth below `ω^ω^x`. For a forest `l`, the
pattern "unit over `l`, then a node under the unit" is the exposed pointer: its value is
the supremum of the iterates of the operator of `l` from 0.

`closed_of_dominates`: if an operator dominates `OM` pointwise, the supremum of its
iterates from 0 is an epsilon number fixed by every depth below itself. So the pointer
over every forest that dominates `OM` has such a rank; a marker over a forest dominates
that forest. The one-leaf child block is the first instance beyond the empty one: its
pointer has a rank of this kind strictly above `longMinimum 1`. -/
namespace LogicUnity.CrossRepo.DeepForestPointer

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo BOGainLimit DepthHierarchy DepthLimits DeepStem DeepCalibration
open DeepPairs DeepPairsExact
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

local notation "L" => longMinimum 1

/-- The operator of the pair: the next common fixed point of the depths below `ω^ω^x`. -/
noncomputable def OM (x : O) : O := supE (ω^ω^x) (action 0) x

private theorem lim (x : O) : IsSuccLimit ((ω:O)^(ω^x)) :=
  isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'

theorem kf_op (x : O) : (DeepItems.Term.kf).eval.op x = OM x := by
  change it (deepStem (0+ω^x) Delta 0) (ω^(0:O)) (action 0) x = _
  rw [opow_zero,LogicUnity.Lanes.AstraA3.iter_one,zero_add,
    deepStem_limit_depth (calibrates 0) (lim x)]
  rfl

theorem OM_least (x : O) :
    IsLeast {z : O | x<z ∧ ∀ i<ω^ω^x,D i (scale 0) z = z} (OM x) :=
  supE_least_common (calibrates 0) (lim x) x

theorem lt_OM (x : O) : x<OM x := (OM_least x).1.1

theorem OM_iterate (n : ℕ) : OM^[n] 0 = v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,v_succ]; rfl

private theorem le_tower (x : O) : x ≤ ω^ω^x :=
  (right_le_opow _ one_lt_omega0).trans
    ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))

/-- An epsilon number fixed by every depth below itself. `longMinimum 1` is the least. -/
def Closed (z : O) : Prop := (ω:O)^z = z ∧ ∀ δ<z,D δ (scale 0) z = z

/-- The supremum of the iterates, from any start, of an operator that dominates `OM` is
closed. -/
theorem closed_from (x : O) {g : O → O} (hg : ∀ y,OM y ≤ g y) :
    Closed (⨆ n : ℕ,g^[n] x) := by
  have c := calibrates 0
  have step (n : ℕ) : g^[n] x<g^[n+1] x := by
    rw [Function.iterate_succ_apply']
    exact (lt_OM _).trans_le (hg _)
  have mono : Monotone (fun n : ℕ => g^[n] x) := (strictMono_nat_of_lt_succ step).monotone
  have le (n : ℕ) : g^[n] x ≤ ⨆ k : ℕ,g^[k] x := Ordinal.le_iSup (fun k : ℕ => g^[k] x) n
  have fixed : ∀ δ<⨆ n : ℕ,g^[n] x,D δ (scale 0) (⨆ n : ℕ,g^[n] x) = ⨆ n : ℕ,g^[n] x := by
    intro δ hδ
    obtain ⟨n,hn⟩ := (Ordinal.lt_iSup_iff).mp hδ
    have nf := ((good_depth δ).cal c).normal
    apply le_antisymm _ nf.strictMono.le_apply
    rw [nf.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro m
    let k := max m n
    have dk : δ<ω^ω^(g^[k] x) := hn.trans_le ((mono (le_max_right m n)).trans (le_tower _))
    have fx := (OM_least (g^[k] x)).1.2 δ dk
    have up : g^[m] x ≤ OM (g^[k] x) := (mono (le_max_left m n)).trans (lt_OM _).le
    have next : OM (g^[k] x) ≤ g^[k+1] x := by
      rw [Function.iterate_succ_apply']
      exact hg _
    exact (nf.monotone up).trans (fx.le.trans (next.trans (le (k+1))))
  have pos : (0:O)<⨆ n : ℕ,g^[n] x := (zero_le.trans_lt (step 0)).trans_le (le 1)
  exact ⟨((good_depth 0).cal c).epsilon _ (fixed 0 pos),fixed⟩

/-- The supremum of the iterates of an operator that dominates `OM` is an epsilon number
fixed by every depth below itself. -/
theorem closed_of_dominates {g : O → O} (hg : ∀ x,OM x ≤ g x) :
    (ω:O)^(⨆ n : ℕ,g^[n] 0) = ⨆ n : ℕ,g^[n] 0 ∧
      ∀ δ<⨆ n : ℕ,g^[n] 0,D δ (scale 0) (⨆ n : ℕ,g^[n] 0) = ⨆ n : ℕ,g^[n] 0 :=
  closed_from 0 hg

/-- The pair's operator stays below every closed ordinal. -/
theorem OM_lt_closed {y z : O} (hz : Closed z) (yz : y<z) : OM y<z := by
  have c := calibrates 0
  have uz : ω^ω^y<z := by
    have s := ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono yz
    have e : ((fun x : O => ω^x) ∘ fun x : O => ω^x) z = z := by
      change ω^ω^z = z
      rw [hz.1,hz.1]
    rw [e] at s
    exact s
  have nf := ((good_depth (ω^ω^y)).cal c).normal
  have fz := hz.2 _ uz
  have zl : IsSuccLimit z := epsilon_is_limit hz.1
  have yD : y<D (ω^ω^y) (scale 0) z := yz.trans_eq fz.symm
  obtain ⟨b,bz,yb⟩ := (nf.lt_iff_exists_lt zl).mp yD
  have fixed := (range_limit (lim y) c (D (ω^ω^y) (scale 0) b)).mp ⟨b,rfl⟩
  exact ((OM_least y).2 ⟨yb,fixed⟩).trans_lt ((nf.strictMono bz).trans_eq fz)

/-- ω iterations of the pair's operator from x reach the least closed ordinal above x.
In the notation of the grammar this is `Hier OM 1 x`. -/
theorem closed_next (x : O) : IsLeast {z : O | x<z ∧ Closed z} (Hier OM 1 x) := by
  rw [Hier_one]
  refine ⟨⟨?_,closed_from x (fun _ => le_rfl)⟩,?_⟩
  · exact (lt_OM x).trans_le (Ordinal.le_iSup (fun n : ℕ => OM^[n] x) 1)
  · rintro z ⟨xz,hz⟩
    apply Ordinal.iSup_le
    intro n
    have lt : OM^[n] x<z := by
      induction n with
      | zero => exact xz
      | succ n ih => rw [Function.iterate_succ_apply']; exact OM_lt_closed hz ih
    exact lt.le

/-- A marker over a forest dominates the forest. -/
theorem mark_dominates (l : DeepItems.Forest) (b : DeepItems.Body) (x : O) :
    l.eval.op x ≤ (DeepItems.Term.mark l b).eval.op x := by
  change l.eval.op x ≤ it b.eval.stem (ω^b.eval.val) l.eval.op x
  have h := (it_strict b.expansive.2 l.expansive.1 x).monotone
    (zero_le : (0:O) ≤ ω^b.eval.val)
  simpa only [LogicUnity.Lanes.AstraA3.iter_zero] using h

/-- The value of the exposed pointer over a forest. -/
theorem pointer_value (l : DeepItems.Forest) :
    (root (.unit .nil (.node l .nil))).eval.val = ω^ω^(⨆ n : ℕ,l.eval.op^[n] 0) := by
  rw [root_value]
  congr 2
  change Hier l.eval.op (ω^(0:O)) 0 = _
  rw [opow_zero,Hier_one]

/-- The pointer over a forest that dominates `OM` has a value fixed by every depth below
itself. -/
theorem pointer_closed (l : DeepItems.Forest) (h : ∀ x,OM x ≤ l.eval.op x) :
    (ω:O)^((root (.unit .nil (.node l .nil))).eval.val) =
        (root (.unit .nil (.node l .nil))).eval.val ∧
      ∀ δ<(root (.unit .nil (.node l .nil))).eval.val,
        D δ (scale 0) (root (.unit .nil (.node l .nil))).eval.val =
          (root (.unit .nil (.node l .nil))).eval.val := by
  obtain ⟨eps,fixed⟩ := closed_of_dominates h
  rw [pointer_value,eps,eps]
  exact ⟨eps,fixed⟩

/-! ### The one-leaf child block -/

/-- The forest of the one-leaf child block: the pair, then one empty marker. -/
def leafForest : DeepItems.Forest := .mark .kf .nil

/-- The one-leaf child block. -/
def leafBlock : LogicUnity.Lanes.AstraA3.Roots := .node .nil .nil

set_option maxRecDepth 4096 in
theorem leaf_pointer_rows :
    BOReactivatedBridge.p5 (ParamChildBlock.body leafBlock) =
      (root (.unit .nil (.node leafForest .nil))).rows := by decide

set_option maxRecDepth 4096 in
theorem leaf_read_rows :
    ParamChildBlock.read leafBlock = (root (.unit .nil leafForest)).rows := by decide

theorem leafForest_dominates (x : O) : OM x ≤ leafForest.eval.op x :=
  (kf_op x).ge.trans (mark_dominates .kf .nil x)

/-- The read of the one-leaf child block has rank exactly `longMinimum 1`. -/
theorem leaf_read_rank : HasRankRaw (ParamChildBlock.read leafBlock) L := by
  have h := (root (.unit .nil leafForest)).rank
  rw [← leaf_read_rows,root_value] at h
  have val : (DeepItems.Term.unit .nil leafForest).eval.val = ⨆ n : ℕ,v n := by
    change (DeepItems.Term.nil : DeepItems.Body).eval.act (DeepItems.Term.kf).eval.op 0 = _
    rw [DeepItems.Term.nil_action]
    change Hier (DeepItems.Term.kf).eval.op (ω^(0:O)) 0 = _
    rw [opow_zero,Hier_one,show (DeepItems.Term.kf).eval.op = OM from funext kf_op]
    simp only [OM_iterate]
  have big : (⨆ n : ℕ,v n) = L := by
    apply le_antisymm (Ordinal.iSup_le fun n => (v_lt_long n).le)
    have cl := closed_of_dominates (g:=OM) (fun _ => le_rfl)
    simp only [OM_iterate] at cl
    exact longMinimum_one_depths.2 cl
  have eps := longMinimum_one_depths.1.1
  rw [val,big,eps,eps] at h
  exact h

/-- The exposed pointer over the one-leaf child block has a rank that is an epsilon
number fixed by every depth below itself, strictly above `longMinimum 1`. -/
theorem leaf_pointer :
    ∃ σ : O,HasRankRaw (BOReactivatedBridge.p5 (ParamChildBlock.body leafBlock)) σ ∧
      (ω:O)^σ = σ ∧ (∀ δ<σ,D δ (scale 0) σ = σ) ∧ L<σ := by
  have rank := (root (.unit .nil (.node leafForest .nil))).rank
  rw [← leaf_pointer_rows] at rank
  obtain ⟨eps,fixed⟩ := pointer_closed leafForest leafForest_dominates
  refine ⟨_,rank,eps,fixed,?_⟩
  have vr : HasRankRaw (ParamChildBlock.read leafBlock) L := leaf_read_rank
  have valid : RawBLPWellFormed.Valid (ParamChildBlock.read leafBlock) :=
    RawBLPWellFormed.valid_iff_syntax.mpr (by decide)
  have grow := ParamChildBlock.leaf_factor leafBlock valid vr rank
  have one : L<L*ParamChildBlock.factor := by
    have pos : 0<L := Proofs.N61.epsilon_pos longMinimum_one_depths.1.1
    simpa only [mul_one] using (isNormal_mul_right pos).strictMono ParamChildBlock.factor_gt
  exact one.trans_le grow

#print axioms closed_of_dominates
#print axioms closed_next
#print axioms pointer_closed
#print axioms leaf_read_rank
#print axioms leaf_pointer
end LogicUnity.CrossRepo.DeepForestPointer
