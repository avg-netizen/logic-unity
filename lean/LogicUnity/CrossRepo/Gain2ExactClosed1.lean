import LogicUnity.CrossRepo.Gain2StrictDesc

/-! Point-functional copy heads below `block` reach the next closed type
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-EXACT-draft.md`).

Under a copy head whose list requests the point's own frame, the head's increment depends
on the point (`incr_req`: at least the point). The literal children of a copy leaf over
such a list are chains of heads in which each inner head is read at its own, larger point
(`pchain`). Along those chains the value diagonalizes: with
`G y = deepStem y Delta 0 OM y` (= `supE (ω^y) (Delta OM) y`, the least point above `y`
fixed by every depth `D i F₀`, `i < ω^y`), the chain values satisfy
`y (n+1) ≥ G (y n)`. Their supremum `z` is closed under every depth below itself, i.e. a
point of the next closed type (`Closed1`).

* `y_step`: `G (y n) ≤ y (n+1)`.
* `closed1_sup`: `Closed1 (⨆ n, y n)`.
* `desc_m`: `d m = wrap (rep (copy · k') (2^m) nil)` is a `Step0`-descendant of `block`
  (the 13-step chain with index `m` at its last copy leaf).
* **`gain_two_ge_closed1`**: `∃ z, Closed1 z ∧ z ≤ gain 2`.
* **`not_gain_two_lt_closed1`**: gain 2 is not below every point of the next closed type:
  `F₁(0) ≤ gain 2`. -/
namespace LogicUnity.CrossRepo.Gain2ExactClosed1

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_one iter_succ)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Top)
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
  Gain2CalibrationStrict Gain2CalibrationChain Gain2StrictDesc
open LogicUnity.CrossRepo.DeepForestPointer (OM lt_OM)

private abbrev O := Ordinal.{0}

/-! ### The point-dependent chain -/

/-- The increment of `k' = req 0 (unit nil nil) nil` over the point. -/
noncomputable def δ : O → O := incr k' []

theorem δ_ge (y : O) : y ≤ δ y := incr_req _ _ y

/-- The `n`-th chain of copy heads over `k'`, each head read at its own point. -/
noncomputable def X (n : ℕ) : Transformer := pchain δ Delta (fun _ => 0) n

theorem X_raises (n : ℕ) : Raises (X n) := pchain_raises δ (raises_B 0) _ n

theorem X_succ (n : ℕ) (h : Op) (s : O) : X (n+1) h s = deepStem (δ s) (X n) 0 h s := by
  simp only [X,pchain_succ]; rfl

theorem X_zero (h : Op) (s : O) : X 0 h s = deepStem (δ s) Delta 0 h s := rfl

/-- Every chain dominates `Delta` and the first head. -/
theorem X_ge (n : ℕ) {h : Op} (hh : Exp h) (s : O) :
    Delta h s ≤ X n h s ∧ X 0 h s ≤ X n h s := by
  induction n with
  | zero =>
    refine ⟨?_,le_rfl⟩
    rw [X_zero]
    exact (self_lt (δ s) (raises_B 0) hh s).le
  | succ n ih =>
    have e : X n h s < X (n+1) h s := by
      rw [X_succ]; exact self_lt (δ s) (X_raises n) hh s
    exact ⟨ih.1.trans e.le,ih.2.trans e.le⟩

/-- The chain values at the root point. -/
noncomputable def y (n : ℕ) : O := X n kfop 0

/-- The diagonal step: a head of depth `y` read at `y`. -/
noncomputable def G (x : O) : O := deepStem x Delta 0 kfop x

theorem X_exp (n : ℕ) : Exp (X n kfop) :=
  fun x => (kfop_good.1 x).trans (X_raises n kfop kfop_good.1 x)

/-- **One more head in the chain applies the diagonal step.** -/
theorem y_step (n : ℕ) : G (y n) ≤ y (n+1) := by
  have hh := X_exp n
  have a : X n (X n kfop) 0 ≤ y (n+1) := by
    change X n (X n kfop) 0 ≤ X (n+1) kfop 0
    rw [X_succ]
    exact twice_le (δ 0) (X_raises n) 0 kfop_good.1 0
  have b : Delta (X n kfop) 0 ≤ X n (X n kfop) 0 := (X_ge n hh 0).1
  have c : X n kfop (y n) ≤ Delta (X n kfop) 0 := Delta_twice hh 0
  have d : X 0 kfop (y n) ≤ X n kfop (y n) := (X_ge n kfop_good.1 _).2
  have e : G (y n) ≤ X 0 kfop (y n) := by
    rw [X_zero]
    exact stem_mono (raises_B 0) 0 kfop_good.1 (y n) (δ (y n)) (δ_ge _)
  exact e.trans (d.trans (c.trans (b.trans a)))

theorem lt_G (x : O) : x < G x :=
  (kfop_good.1 x).trans (deepStem_raises x (raises_B 0) 0 kfop kfop_good.1 x)

theorem y_strict : StrictMono y :=
  strictMono_nat_of_lt_succ fun n => (lt_G (y n)).trans_le (y_step n)

theorem y_pos (n : ℕ) : 0 < y n := by
  have h0 : G 0 ≤ y 0 := stem_mono (raises_B 0) 0 kfop_good.1 0 (δ 0) (δ_ge 0)
  exact ((zero_le.trans_lt (lt_G 0)).trans_le h0).trans_le (y_strict.monotone (Nat.zero_le n))

/-! ### The diagonal step in the depth hierarchy -/

theorem omega_opow_limit {x : O} (hx : 0 < x) : IsSuccLimit ((ω:O)^x) :=
  isSuccLimit_opow_left isSuccLimit_omega0 hx.ne'

/-- `G x` is the least point above `x` fixed by the depths `D i F₀`, `i < ω^x`. -/
theorem G_eq {x : O} (hx : 0 < x) : G x = supE (ω^x) (Delta OM) x := by
  have lim := omega_opow_limit hx
  have one : (1:O) ≤ ω^x := (Ordinal.one_lt_of_isSuccLimit lim).le
  have expOM : Exp OM := lt_OM
  change deepStem x Delta 0 kfop x = _
  have e := deepStem_lit x 0 expOM
  rw [lit_zero,zero_add] at e
  rw [kfop_eq,e,← lit_delta _ one OM expOM,(lit_E (ω^x) calibrates_F0).2 lim]

theorem G_fixed {x : O} (hx : 0 < x) {i : O} (hi : i < ω^x) : D i F0 (G x) = G x := by
  rw [G_eq hx]
  exact supE_fixed calibrates_F0 (omega_opow_limit hx) x hi

/-! ### The supremum of the chain is closed of the next type -/

noncomputable def z : O := ⨆ n, y n

theorem y_le_z (n : ℕ) : y n ≤ z := Ordinal.le_iSup y n

theorem D_y_le {i : O} {n : ℕ} (hi : i < y n) (m : ℕ) : D i F0 (y m) ≤ z := by
  have nf := ((good_depth i).cal calibrates_F0).normal
  set k := max n m
  have ik : i < ω^(y k) :=
    (hi.trans_le (y_strict.monotone (le_max_left n m))).trans_le
      (right_le_opow _ one_lt_omega0)
  calc D i F0 (y m) ≤ D i F0 (G (y k)) :=
        nf.monotone ((y_strict.monotone (le_max_right n m)).trans (lt_G _).le)
    _ = G (y k) := G_fixed (y_pos k) ik
    _ ≤ y (k+1) := y_step k
    _ ≤ z := y_le_z _

theorem D_z {i : O} (hi : i < z) : D i F0 z = z := by
  have nf := ((good_depth i).cal calibrates_F0).normal
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hi
  apply le_antisymm _ nf.strictMono.le_apply
  change D i F0 (⨆ m, y m) ≤ z
  rw [nf.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => D_y_le hn m

theorem z_pos : 0 < z := (y_pos 0).trans_le (y_le_z 0)

/-- **The supremum of the point-dependent chain is a closed point of the next type.** -/
theorem closed1_sup : Closed1 z :=
  ⟨((good_depth 0).cal calibrates_F0).epsilon z (D_z z_pos),fun _ h => D_z h⟩

/-! ### The chains are descendants of `block` -/

/-- The `m`-th literal child of the copy leaf `c12 = wrap (copy nil (node k' nil))`. -/
def d (m : ℕ) : Roots := wrap (Term.rep (fun x => .copy x k') (2^m) .nil)

theorem c12_lim : Term.Lim c12 d :=
  .node (.node (.unit (.mark (.copyLeaf .nil k'))))

open Relation in
theorem path12 : ReflTransGen Step0 DeepRequests.Block.blockRoot c12 := by
  have a : Step0 c0 c1 := l0.2 ▸ Step0.lim 0 l0.1
  have b : Step0 c3 c4 := by
    obtain ⟨f,hf,e⟩ := l3
    exact e ▸ Step0.lim 0 hf
  have c : ReflTransGen Step c4 c12 :=
    (((((((ReflTransGen.single s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11
  exact ((ReflTransGen.single a).trans (rtg_to0 chain1)).trans
    ((ReflTransGen.single b).trans (rtg_to0 c))

theorem desc_m (m : ℕ) : Relation.ReflTransGen Step0 DeepRequests.Block.blockRoot (d m) :=
  path12.tail (Step0.lim m c12_lim)

theorem d_val (m : ℕ) : (ev (d m) []).val 0 = ω^ω^(y (2^m-1)) := by
  obtain ⟨n,hn⟩ : ∃ n, 2^m = n+1 := ⟨2^m-1,by have := Nat.one_le_two_pow (n:=m); omega⟩
  have hn' : 2^m-1 = n := by omega
  rw [d,wrap_val,hn',hn,Val.act_zero _ (rep_copy .nil k' [] n).1,(rep_copy .nil k' [] n).2]
  rfl

theorem y_le_gain (n : ℕ) : y n ≤ BOCutSeries.gain 2 := by
  have le : n ≤ 2^n-1 := by have := Nat.lt_two_pow_self (n := n); omega
  calc y n ≤ y (2^n-1) := y_strict.monotone le
    _ ≤ ω^ω^(y (2^n-1)) :=
      (right_le_opow _ one_lt_omega0).trans
        ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))
    _ = (ev (d n) []).val 0 := (d_val n).symm
    _ ≤ BOCutSeries.gain 2 := ev_desc0_le (desc_m n)

theorem z_le_gain : z ≤ BOCutSeries.gain 2 := Ordinal.iSup_le y_le_gain

/-- **Gain 2 is at least a closed point of the next type.** -/
theorem gain_two_ge_closed1 : ∃ w, Closed1 w ∧ w ≤ BOCutSeries.gain 2 :=
  ⟨z,closed1_sup,z_le_gain⟩

/-- **Gain 2 is not below `F₁(0)`**, the least closed point of the next type. -/
theorem not_gain_two_lt_closed1 : ¬ ∀ w, Closed1 w → BOCutSeries.gain 2 < w :=
  fun h => (h z closed1_sup).not_ge z_le_gain

end LogicUnity.CrossRepo.Gain2ExactClosed1

#print axioms LogicUnity.CrossRepo.Gain2ExactClosed1.y_step
#print axioms LogicUnity.CrossRepo.Gain2ExactClosed1.closed1_sup
#print axioms LogicUnity.CrossRepo.Gain2ExactClosed1.desc_m
#print axioms LogicUnity.CrossRepo.Gain2ExactClosed1.gain_two_ge_closed1
#print axioms LogicUnity.CrossRepo.Gain2ExactClosed1.not_gain_two_lt_closed1
