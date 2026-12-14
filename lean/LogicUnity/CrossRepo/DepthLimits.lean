import LogicUnity.CrossRepo.ForeignItemValue

/-! The supremum of the lower depths at a limit depth (note A-R979).

`ForeignItemValue.supB_least_common` shows that the supremum of the finite-depth
actions at a fixed input is the next common fixed point of the finite depths. The
same holds at every limit depth `l` of the hierarchy of `DepthHierarchy`:

* `supE l g s`, the supremum of `E j g s` over `j < l`, is the least ordinal above
  `s` fixed by every `D j f`, `j < l` (`supE_least_common`);
* it is the function `nextCommon` from which `E l` is built, so
  `E l g = Delta (supE l g)` (`E_limit_supE`);
* it is the next-range function of `D l f` (`supE_nextRange`), and at `l = ω` it is
  `supB` (`supE_omega`).

Auxiliary facts, at every depth: a fixed point of a depth is fixed by every lower
depth (`fixed_down`); `E (i+1) g s` is fixed by `D i f` (`next_fixed`); `E j g s` is
monotone in the depth (`E_mono`); `D i f x < E (i+1) g x` (`depth_lt_next`).

These are statements about ordinal operators. They say nothing yet about ranks of
patterns. -/
namespace LogicUnity.CrossRepo.DepthLimits

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy ForeignItemValue
open scoped Ordinal

variable {f g : Op}

/-- A fixed point of a depth is fixed by every lower depth. -/
theorem fixed_down (c : Calibrates f g) :
    ∀ (b : O) {a z : O},a ≤ b → D b f z=z → D a f z=z := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a z ab fixed
    rcases ab.lt_or_eq with lt|rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with rfl|⟨i,rfl⟩|lb
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at fixed lt
        rw [D_succ] at fixed
        have joint := (Sx_fixed_iff (good_depth i) c z).mp fixed
        have base : D i f z=z := by
          have one : (1:O)<z := by
            have fz : f z=z := by simpa only [Lv_zero] using joint.2 0 joint.1
            exact (one_lt_opow.mpr ⟨one_lt_omega0,joint.1.ne'⟩).trans_eq (c.epsilon z fz)
          have down := joint.2 1 one
          rwa [show (1:O)=0+1 from (zero_add 1).symm,Lv_succ,Lv_zero] at down
        exact ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt) base
      · exact (range_limit lb c z).mp ⟨z,fixed⟩ a lt
    · exact fixed

theorem lt_next (c : Calibrates f g) (i s : O) : s<E (i+1) g s := by
  rw [E_succ]
  exact (Tx_next (good_depth i) c s).1.1

/-- The next depth of the action is a fixed point of the depth. -/
theorem next_fixed (c : Calibrates f g) (i s : O) : D i f (E (i+1) g s)=E (i+1) g s := by
  have one : (1:O)<ω^ω^s := one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos s omega0_pos).ne'⟩
  have h := (Tx_next (good_depth i) c s).1.2 1 one
  rw [show (1:O)=0+1 from (zero_add 1).symm,Lv_succ,Lv_zero] at h
  rwa [E_succ]

/-- A depth applied below the next action depth stays below it. -/
theorem depth_lt_next (c : Calibrates f g) (i x : O) : D i f x<E (i+1) g x :=
  (((good_depth i).cal c).normal.strictMono (lt_next c i x)).trans_eq (next_fixed c i x)

private theorem le_hier (c : Calibrates f g) (j s : O) : E j g s ≤ Hier (E j g) 1 s := by
  have h := Hier_idx_mono ((good_depth j).cal c).expansive s (zero_le : (0:O) ≤ 1)
  rwa [Hier_zero] at h

theorem E_le_succ (c : Calibrates f g) (i s : O) : E i g s ≤ E (i+1) g s :=
  (le_hier c i s).trans
    ((((good_depth i).cal c).nextFixed s).2 ⟨lt_next c i s,next_fixed c i s⟩)

theorem E_le_limit (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) {j : O} (hj : j<l)
    (s : O) : E j g s ≤ E l g s := by
  rw [E_limit lb]
  let N := nextCommon l fun j _=>E j g
  have mem := nextCommon_mem l (fun j _=>E j g) s
  have expN : ∀ t,t<N t := fun t=>(nextCommon_mem l (fun j _=>E j g) t).1
  have up : N s ≤ Hier N (ω^s) s := by
    have h := Hier_idx_mono expN s (zero_le : (0:O) ≤ ω^s)
    rwa [Hier_zero] at h
  exact (le_hier c j s).trans ((mem.2 j hj s mem.1).trans up)

/-- The action is monotone in the depth. -/
theorem E_mono (c : Calibrates f g) (s : O) : ∀ (k : O) {j : O},j ≤ k → E j g s ≤ E k g s := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro j jk
    rcases jk.lt_or_eq with lt|rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit k with rfl|⟨i,rfl⟩|lk
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at lt ⊢
        exact (ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt)).trans (E_le_succ c i s)
      · exact E_le_limit c lk lt s
    · exact le_rfl

/-- The supremum of the actions of the depths below `l`, at a fixed input. -/
noncomputable def supE (l : O) (g : Op) (s : O) : O := ⨆ j : Set.Iio l,E j.1 g s

theorem E_le_supE {l j : O} (hj : j<l) (g : Op) (s : O) : E j g s ≤ supE l g s :=
  Ordinal.le_iSup (fun j : Set.Iio l=>E j.1 g s) ⟨j,hj⟩

theorem lt_supE (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) (s : O) : s<supE l g s :=
  (((good_depth 0).cal c).expansive s).trans_le
    (E_le_supE (pos_iff_ne_zero.2 lb.ne_bot) g s)

theorem supE_fixed (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) (s : O) {i : O}
    (hi : i<l) : D i f (supE l g s)=supE l g s := by
  have nf := ((good_depth i).cal c).normal
  haveI : Nonempty (Set.Iio l) := ⟨⟨0,pos_iff_ne_zero.2 lb.ne_bot⟩⟩
  apply le_antisymm _ nf.strictMono.le_apply
  rw [supE,nf.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  rintro ⟨j,hj⟩
  let k := max i j
  have hk : k+1<l := by
    rw [← Order.succ_eq_add_one]
    exact lb.isSuccPrelimit.succ_lt (max_lt hi hj)
  have bound : E j g s ≤ E (k+1) g s :=
    E_mono c s (k+1) ((le_max_right i j).trans le_self_add)
  have fixed : D i f (E (k+1) g s)=E (k+1) g s :=
    fixed_down c k (le_max_left i j) (next_fixed c k s)
  exact (nf.monotone bound).trans (fixed.le.trans (E_le_supE hk g s))

/-- The supremum of the lower depths is the next common fixed point of those depths. -/
theorem supE_least_common (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) (s : O) :
    IsLeast {z : O | s<z ∧ ∀ i<l,D i f z=z} (supE l g s) := by
  refine ⟨⟨lt_supE c lb s,fun i hi=>supE_fixed c lb s hi⟩,?_⟩
  rintro z ⟨above,fixed⟩
  apply Ordinal.iSup_le
  rintro ⟨j,hj⟩
  exact (le_hier c j s).trans ((((good_depth j).cal c).nextFixed s).2 ⟨above,fixed j hj⟩)

theorem supE_nextRange (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) :
    NextRange (D l f) (supE l g) := by
  intro s
  have h := supE_least_common c lb s
  refine ⟨⟨h.1.1,(range_limit lb c _).mpr h.1.2⟩,?_⟩
  rintro z ⟨above,range⟩
  exact h.2 ⟨above,(range_limit lb c z).mp range⟩

/-- It is the function from which the limit depth of the action is built. -/
theorem supE_eq_nextCommon (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) :
    supE l g=nextCommon l fun j _=>E j g := by
  funext s
  have h := supE_least_common c lb s
  have mem := nextCommon_mem l (fun j _=>E j g) s
  have iff {z : O} (pos : 0<z) := closed_iff (l:=l) (N:=fun j _=>E j g) (F:=fun j _=>D j f)
    (fun j _=>((good_depth j).cal c).normal) (fun j _=>((good_depth j).cal c).nextFixed) pos
  apply le_antisymm
  · exact h.2 ⟨mem.1,(iff (zero_le.trans_lt mem.1)).mp mem.2⟩
  · unfold nextCommon
    exact csInf_le' ⟨h.1.1,(iff (zero_le.trans_lt h.1.1)).mpr h.1.2⟩

theorem E_limit_supE (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) :
    E l g=Delta (supE l g) := by
  rw [E_limit lb,supE_eq_nextCommon c lb]

/-- One step of the supremum moves to the next value of the limit depth. -/
theorem supE_at_range (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) (a : O) :
    supE l g (D l f a)=D l f (a+1) :=
  range_step ((good_depth l).cal c).normal (supE_nextRange c lb) a

theorem supE_mono (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) : Monotone (supE l g) := by
  intro a b ab
  have h := (supE_nextRange c lb) b
  exact ((supE_nextRange c lb) a).2 ⟨ab.trans_lt h.1.1,h.1.2⟩

/-- At depth ω this is the finite-depth supremum of `ForeignItemValue`. -/
theorem supE_omega (c : Calibrates f g) : supE ω g=supB g := by
  funext s
  exact ((supE_nextRange c isSuccLimit_omega0) s).unique ((supB_nextRange c) s)

/-! ### A copy head over a limit depth

`E l g` is `Delta (supE l g)`, while a limit of bodies acts by the supremum itself.
Iterating the two transformers gives the same function at every limit stage, because
a good transformer does not see `Delta` (`Good.delta`). So applying `Tx` to the
supremum gives the next depth of the hierarchy. -/

theorem supE_delta {l : O} {h : Op} (hh : Exp h) : supE l (Delta h)=supE l h := by
  funext s
  unfold supE
  congr 1
  funext j
  rw [(good_depth j.1).delta hh]

theorem delta_le_supE {l : O} (lb : IsSuccLimit l) {h : Op} (hh : Exp h) (s : O) :
    Delta h s ≤ supE l h s := by
  have lt : B 0 h s<B 1 h s := strict_B hh s Nat.zero_lt_one
  rw [← E_zero] at lt
  exact lt.le.trans (E_le_supE (pos_iff_ne_zero.2 lb.ne_bot) h s)

private theorem le_delta {h : Op} (hh : Exp h) (s : O) : h s ≤ Delta h s := by
  have H := Hier_idx_mono hh s (zero_le : (0:O) ≤ ω^s)
  rwa [Hier_zero] at H

/-- The iterates of the supremum and of the limit depth agree at limit stages, and a
successor iterate of the supremum is the supremum of the working iterate. -/
theorem iter_supE (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) :
    ∀ a : O,(IsSuccLimit a → it (supE l) a g=it (E l) a g) ∧
      it (supE l) (a+1) g=supE l (wrkG (E l) g a) := by
  have G2 := good_depth l
  have hg : Exp g := c.expansive
  have cal (b : O) := (calibrationG G2 c b).1
  have S2 (b : O) : it (E l) (b+1) g=Delta (supE l (wrkG (E l) g b)) := by
    rw [stgG_succ_wrk G2 hg b,E_limit_supE (cal b) lb]
  have expT (b : O) : Exp (supE l (wrkG (E l) g b)) := fun s=>lt_supE (cal b) lb s
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have part1 : IsSuccLimit a → it (supE l) a g=it (E l) a g := by
      intro la
      funext s
      rw [iter_limit _ _ la,iter_limit _ _ la]
      have two (b : O) (hb : b+1<a) : b+1+1<a := by
        rw [← Order.succ_eq_add_one (b+1)]
        exact la.isSuccPrelimit.succ_lt hb
      have up : ∀ j (hj : j<a),it (supE l) j g s ≤ ⨆ j : Set.Iio a,it (E l) j.1 g s := by
        intro j hj
        rcases Ordinal.zero_or_succ_or_isSuccLimit j with rfl|⟨b,rfl⟩|lj
        · have h := Ordinal.le_iSup (fun j : Set.Iio a=>it (E l) j.1 g s) ⟨0,hj⟩
          simpa only [iter_zero] using h
        · rw [Order.succ_eq_add_one] at hj ⊢
          have hb : b<a := (lt_add_one b).trans hj
          have e1 : it (supE l) (b+1) g s=supE l (wrkG (E l) g b) s := by rw [(ih b hb).2]
          have e2 : it (E l) (b+1) g s=Delta (supE l (wrkG (E l) g b)) s := by rw [S2 b]
          exact (e1.le.trans ((le_delta (expT b) s).trans e2.ge)).trans
            (Ordinal.le_iSup (fun j : Set.Iio a=>it (E l) j.1 g s) ⟨b+1,hj⟩)
        · have e : it (supE l) j g s=it (E l) j g s := by rw [(ih j hj).1 lj]
          exact e.le.trans (Ordinal.le_iSup (fun j : Set.Iio a=>it (E l) j.1 g s) ⟨j,hj⟩)
      have down : ∀ j (hj : j<a),it (E l) j g s ≤ ⨆ j : Set.Iio a,it (supE l) j.1 g s := by
        intro j hj
        rcases Ordinal.zero_or_succ_or_isSuccLimit j with rfl|⟨b,rfl⟩|lj
        · have h := Ordinal.le_iSup (fun j : Set.Iio a=>it (supE l) j.1 g s) ⟨0,hj⟩
          simpa only [iter_zero] using h
        · rw [Order.succ_eq_add_one] at hj ⊢
          have hb : b<a := (lt_add_one b).trans hj
          have e2 : it (E l) (b+1) g s=Delta (supE l (wrkG (E l) g b)) s := by rw [S2 b]
          have e3 : it (supE l) (b+1+1) g s=supE l (supE l (wrkG (E l) g b)) s := by
            rw [iter_succ,(ih b hb).2]
          exact (e2.le.trans ((delta_le_supE lb (expT b) s).trans e3.ge)).trans
            (Ordinal.le_iSup (fun j : Set.Iio a=>it (supE l) j.1 g s) ⟨b+1+1,two b hj⟩)
        · have e : it (E l) j g s=it (supE l) j g s := by rw [(ih j hj).1 lj]
          exact e.le.trans (Ordinal.le_iSup (fun j : Set.Iio a=>it (supE l) j.1 g s) ⟨j,hj⟩)
      exact le_antisymm (Ordinal.iSup_le fun j=>up j.1 j.2) (Ordinal.iSup_le fun j=>down j.1 j.2)
    refine ⟨part1,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨b,rfl⟩|la
    · rw [iter_succ,iter_zero]
      unfold wrkG
      rw [if_neg (fun h=>h.ne_bot (by simp)),iter_zero]
    · rw [Order.succ_eq_add_one]
      have nl : ¬IsSuccLimit (b+1) := by
        rw [← Order.succ_eq_add_one]
        exact fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ b))
      have w : wrkG (E l) g (b+1)=Delta (supE l (wrkG (E l) g b)) := by
        unfold wrkG
        rw [if_neg nl]
        exact S2 b
      rw [iter_succ,(ih b (by rw [Order.succ_eq_add_one]; exact lt_add_one b)).2,w,
        supE_delta (expT b)]
    · have w : wrkG (E l) g a=Delta (it (E l) a g) := by
        unfold wrkG
        rw [if_pos la]
      rw [iter_succ,part1 la,w,supE_delta (it_exp G2.raises hg a)]

/-- A copy head over the supremum of the depths below a limit gives the next depth. -/
theorem Tx_supE (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) :
    Tx (supE l) g=E (l+1) g := by
  rw [E_succ]
  funext s
  change it (supE l) (ω^ω^s) g s=it (E l) (ω^ω^s) g s
  rw [(iter_supE c lb (ω^ω^s)).1 (opow_limit s)]

#print axioms fixed_down
#print axioms depth_lt_next
#print axioms supE_least_common
#print axioms E_limit_supE
#print axioms supE_at_range
#print axioms supE_omega
#print axioms Tx_supE
end LogicUnity.CrossRepo.DepthLimits
