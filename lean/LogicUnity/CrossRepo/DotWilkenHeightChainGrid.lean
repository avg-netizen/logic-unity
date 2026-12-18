import LogicUnity.CrossRepo.DotWilkenHeightFirstNativeHigh
import LogicUnity.CrossRepo.HeightChainReachUpsilon

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel2 rel2_le_rel1)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCanonicalValueLimit
open RnKappaIndex (laws root Min1)
open RnSerialCalibration (rows2_rows1 rows_le)
open RnChainVeblenCube
open Alexander313.Carlson (coreBound)

def StrictTwoChain (R : Rows) {n : ℕ} (f : Fin n → O) : Prop :=
  StrictMono f ∧ ∀ i j, i ≤ j → R 2 (f i) (f j)

def nativeChainFirst {n : ℕ} : Fin (n+2) := ⟨0,by omega⟩
def nativeChainLast {n : ℕ} : Fin (n+2) := ⟨n+1,by omega⟩

theorem nativeChainFirst_le {n : ℕ} (i : Fin (n+2)) : nativeChainFirst ≤ i := Nat.zero_le _

theorem nativeChain_le_last {n : ℕ} (i : Fin (n+2)) : i ≤ nativeChainLast := by
  change i.val ≤ n+1
  have h := i.isLt
  omega

theorem nativeChainFirst_lt_last (n : ℕ) : nativeChainFirst (n:=n) < nativeChainLast (n:=n) := by
  change 0 < n+1
  omega

theorem chainValue_le_of_nativeChain {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {f : Fin (n+2)→O} (F : StrictTwoChain R f) :
    chainValue (n+2) ≤ f nativeChainLast := by
  have T := chainValue_spec hR (N:=n+2) (by omega)
  let j (i : Fin (size (chainCode (n+2)))) : Fin (n+2) :=
    ⟨i.val,i.isLt.trans_le (chainCode_size (n+2)).le⟩
  let g (i : Fin (size (chainCode (n+2)))) := f (j i)
  have strict : StrictMono g := fun _ _ ij=>F.1 ij
  have cv : covers R 2 (chainCode (n+2)) g := by
    refine ⟨strict,?_⟩
    intro k hk i l edge
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact (hR.1 _ _).2 (strict.monotone (show i.val ≤ l.val from edge))
    · exact rows2_rows1 hR (F.2 (j i) (j l)
        ((chainCode_first (j i).isLt (j l).isLt).1 edge))
    · exact F.2 (j i) (j l) ((chainCode_second (j i).isLt (j l).isLt).1 edge)
  have G : IsGreatest (Set.range g) (f nativeChainLast) := by
    refine ⟨⟨⟨n+1,by rw [chainCode_size]; omega⟩,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact F.1.monotone (nativeChain_le_last (j i))
  exact T.2 ⟨g,cv,G⟩

theorem nativeChain_at_canonical_top {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    ∃ f : Fin (n+2)→O, StrictTwoChain R f ∧ f nativeChainLast=chainValue (n+2) := by
  obtain ⟨⟨g,C,G⟩,_⟩ := chainValue_spec hR (N:=n+2) (by omega)
  let j (i : Fin (n+2)) : Fin (size (chainCode (n+2))) :=
    ⟨i.val,i.isLt.trans_le (chainCode_size (n+2)).symm.le⟩
  let f (i : Fin (n+2)) := g (j i)
  have F : StrictTwoChain R f :=
    ⟨fun _ _ ij=>C.1 ij,fun i k ik=>C.2 2 le_rfl (j i) (j k)
      ((chainCode_second i.isLt k.isLt).2 ik)⟩
  exact ⟨f,F,(G.2 ⟨j nativeChainLast,rfl⟩).antisymm (chainValue_le_of_nativeChain hR F)⟩

private theorem chain_cannot_translate {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {f : Fin (n+2)→O} (F : StrictTwoChain R f)
    (fm : f nativeChainLast=chainValue (n+2))
    {u : O} (lo : u < f nativeChainFirst)
    (prior : f nativeChainLast-u ≤ u)
    (transfer : ∀ a b, 0 < a → a ≤ b → b ≤ f nativeChainLast-u →
      R 2 (u+a) (u+b) → R 2 a b) : False := by
  let g (i : Fin (n+2)) := f i-u
  have E (i : Fin (n+2)) : u+g i=f i :=
    Ordinal.add_sub_cancel_of_le (lo.trans_le (F.1.monotone (nativeChainFirst_le i))).le
  have p (i : Fin (n+2)) : 0 < g i := by
    apply pos_iff_ne_zero.2
    intro z
    exact (lo.trans_le (F.1.monotone (nativeChainFirst_le i))).ne
      (by simpa only [z,add_zero] using E i)
  have sm : StrictMono g := fun i j h=>(add_lt_add_iff_left u).1
    ((E i).trans_lt ((F.1 h).trans_eq (E j).symm))
  have cf : StrictTwoChain R g := ⟨sm,fun i j ij=>transfer (g i) (g j) (p i)
    (sm.monotone ij) (sm.monotone (nativeChain_le_last j)) (by rw [E,E]; exact F.2 i j ij)⟩
  have L := chainValue_le_of_nativeChain hR cf
  exact (lo.trans_le (F.1.monotone (nativeChainFirst_le nativeChainLast))).not_ge
    (fm.trans_le (L.trans prior))


theorem normalized_chain_component {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {f : Fin (n+2)→O} (F : StrictTwoChain R f)
    (fm : f nativeChainLast=chainValue (n+2))
    {α : O} (aa : α < A) (K : kappaVal R α ≤ f nativeChainFirst)
    (L : f nativeChainLast ≤ lhVal α) :
    (ω:O)^α=α ∧ ∀ i, kappaVal R α∣f i := by
  let k := kappaVal R α
  have ab := F.1 (nativeChainFirst_lt_last n)
  have Rtwo := F.2 (nativeChainFirst (n:=n)) nativeChainLast (nativeChainFirst_le _)
  have kf : k < f nativeChainFirst := K.lt_of_ne (fun e=>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (e ▸ (kappaVal_spec hR aa).1) ab Rtwo)
  have ap : 0 < α := by
    by_contra! e
    have z := nonpos_iff_eq_zero.1 e
    rw [z,lhVal_zero] at L
    exact ab.not_ge (L.trans zero_le)
  obtain ⟨γ,β,E,pow⟩ := exists_add_opow_last α ap
  have ep : (ω:O)^α=α := by
    by_contra! he
    have B : β < α := by
      have w := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans pow
      refine w.lt_of_ne (fun e=>he ?_)
      rw [←e]
      exact (pow.trans_eq e.symm).antisymm (Ordinal.right_le_opow β Ordinal.one_lt_omega0)
    have wall : lhVal α=k+lhVal β := by
      change lhVal α=kappaVal R α+lhVal β
      rw [E]; exact lhVal_add_opow hR (E ▸ aa)
    have Z := Ordinal.add_sub_cancel_of_le (kf.trans ab).le
    have ZB : f nativeChainLast-k ≤ lhVal β := (add_le_add_iff_left k).1
      (Z.trans_le (L.trans_eq wall))
    exact chain_cannot_translate hR F fm kf (ZB.trans (lhVal_lt_kappaVal_of_lt hR B aa).le)
      (fun a b a0 ab _ => (min1_shift_iff hR (kappaVal_spec hR aa).1 a0 ab).2.1)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  refine ⟨ep,?_⟩
  suffices d0 : k∣f nativeChainFirst from fun i=>
    dvd_of_rowTwo_dvd hR a1 aa ai d0 (F.2 _ _ (nativeChainFirst_le i))
  by_contra nc
  let q := f nativeChainFirst/k
  let u := k*q
  have u0 : u < f nativeChainFirst := (Ordinal.mul_div_le _ _).lt_of_ne (fun e=>nc ⟨q,e.symm⟩)
  have uk : k ≤ u := by
    have Q : 1 ≤ q := by
      by_contra! h
      have z : q=0 := Order.lt_one_iff.1 h
      have D : f nativeChainFirst < k := by
        calc f nativeChainFirst = k*q+(f nativeChainFirst)%k := (Ordinal.div_add_mod _ _).symm
             _ < k := by rw [z,mul_zero,zero_add]; exact Ordinal.mod_lt _ kp.ne'
      exact D.not_ge K
    simpa only [mul_one] using mul_le_mul_right Q k
  have endlt : f nativeChainLast < u+k := by
    by_contra! h
    have D : f nativeChainFirst ≤ u+k := by
      calc f nativeChainFirst = u+(f nativeChainFirst)%k := (Ordinal.div_add_mod _ _).symm
        _ ≤ u+k := (add_le_add_iff_left _).2 (Ordinal.mod_lt _ kp.ne').le
    have r := (laws hR).between (rows2_rows1 hR Rtwo) D h
    exact nc (dvd_of_rowOne_dvd hR a1 aa ai (dvd_add (dvd_mul_right _ _) (dvd_refl _)) r)
  have Z := Ordinal.add_sub_cancel_of_le (u0.trans ab).le
  have Zu : f nativeChainLast-u < k := (add_lt_add_iff_left u).1 (Z.trans_lt endlt)
  exact chain_cannot_translate hR F fm u0 (Zu.le.trans uk)
    (fun a b a0 ab bt=>(smallInterval_recurrence hR a1 aa ai q a b a0 ab (bt.trans Zu.le)).2.1)

def GridChainBelow (R : Rows) (L : O) (n : ℕ) : Prop :=
  ∃ α < A, (ω:O)^α=α ∧ ∃ ξ ≤ muVal R α, ∃ g : Fin (n+1)→O,
    StrictMono g ∧
    (∀ i, 0 < g i ∧ nuVal R α ξ+kappaVal R α*g i ≤ lh2 R (nuVal R α ξ) ∧
      nuVal R α ξ+kappaVal R α*g i < L) ∧
    ∀ i j, i ≤ j → rel2 α (α*g i) (α*g j)

theorem gridChain_of_chainValue_lt {R : Rows} (hR : presents (·≤2) false R)
    {L : O} {n : ℕ} (lt : chainValue (n+2) < L) :
    GridChainBelow R L n := by
  obtain ⟨f,F,fm⟩ := nativeChain_at_canonical_top hR n
  let α := valueIndex (chainCanon (N:=n+2) (by omega))
  let k := kappaVal R α
  have aa : α < A := valueIndex_lt_answer _
  have last : f nativeChainLast=lhVal α := fm.trans (lhVal_valueIndex (chainCanon (N:=n+2) (by omega))).symm
  have c2 := F.2 (nativeChainFirst (n:=n)) nativeChainLast (nativeChainFirst_le _)
  have K : k ≤ f nativeChainFirst := by
    change kappaVal R α ≤ _
    rw [kappaVal_eq_root_lhVal R aa,←last]
    exact RnKappaIndex.root_le_of (rows2_rows1 hR c2)
  obtain ⟨ep,dvdF⟩ := normalized_chain_component hR F fm aa K last.le
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨ξ,dom,B⟩ := (mem_compI_iff_exists_blockJBar hR a1 aa ai).1
    ⟨K.trans (F.1.monotone (nativeChainFirst_le _)),last.le⟩
  let v := nuVal R α ξ
  have vfirst : v ≤ f nativeChainFirst := le_of_not_gt fun H=>
    native_no_external_second_bar hR aa ep dom H B c2
  have VD := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have range (i : Fin (n+2)) : v ≤ f i := vfirst.trans (F.1.monotone (nativeChainFirst_le _))
  have b (i : Fin (n+2)) : f i∈blockJBar R α ξ :=
    bar_down B (range i) (F.1.monotone (nativeChain_le_last i))
  have H (i : Fin (n+2)) : ∃ j, f i=v+k*j := on_grid kp VD (dvdF i) (range i)
  choose a Ea using H
  let g (i : Fin (n+1)) := a i.succ
  have E (i : Fin (n+1)) : f i.succ=v+k*g i := Ea _
  have g0 (i : Fin (n+1)) : 0 < g i := by
    apply pos_iff_ne_zero.2
    intro h
    have q : nativeChainFirst < i.succ := Nat.succ_pos _
    exact (vfirst.trans_lt (F.1 q)).ne (by simpa only [h,mul_zero,add_zero] using (E i).symm)
  have lip (i : Fin (n+1)) : liftChart R α v (α*g i)=f i.succ := by
    rw [E,←add_zero (α*g i),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have refl (i : Fin (n+2)) : f i ≤ lh2 R v :=
    ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai dom).1
      ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2 ⟨b i,dvdF i⟩)).1.2
  refine ⟨α,aa,ep,ξ,dom,g,?_,?_,?_⟩
  · intro i j ij
    exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
      ((E i).symm.trans_lt ((F.1 (Fin.succ_lt_succ_iff.2 ij)).trans_eq (E j))))
  · intro i
    refine ⟨g0 i,(E i).symm.trans_le (refl _),(E i).symm.trans_lt ?_⟩
    exact (F.1.monotone (nativeChain_le_last i.succ)).trans_lt (fm.trans_lt lt)
  · intro i j le
    have X : liftChart R α (nuVal R α ξ) (α*g j)∈blockJBar R α ξ :=
      (lip j).symm ▸ b _
    have Y := (chart_order_reduction_bar hR aa ep dom (mul_pos ap (g0 i)) X
      (bar_inside_core hR aa ep dom X)).2
    apply Y.2
    change R 2 (liftChart R α v (α*g i)) (liftChart R α v (α*g j))
    rw [lip,lip]
    exact F.2 _ _ (Fin.succ_le_succ_iff.2 le)


theorem chainValue_lt_of_gridChain {R : Rows} (hR : presents (·≤2) false R)
    {L : O} {n : ℕ} (C : GridChainBelow R L n) : chainValue (n+2)<L := by
  obtain ⟨α,aa,ep,ξ,dom,g,S,B,rel⟩ := C
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  let f : Fin (n+2)→O := Fin.cases v (fun i=>v+k*g i)
  have F0 : f (0:Fin (n+2))=v := rfl
  have Fs (i : Fin (n+1)) : f i.succ=v+k*g i := rfl
  have vlt (i : Fin (n+1)) : v<f i.succ := by
    rw [Fs]
    exact lt_add_of_pos_right _ (mul_pos kp (B i).1)
  have LI (i : Fin (n+1)) : liftChart R α v (α*g i)=f i.succ := by
    rw [Fs,←add_zero (α*g i),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have vD := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have FJ (i : Fin (n+1)) : f i.succ∈blockJ R α ξ :=
    ⟨(vlt i).le,(Fs i).trans_le (B i).2.1⟩
  have FB (i : Fin (n+1)) : liftChart R α (nuVal R α ξ) (α*g i)∈blockJBar R α ξ :=
    (LI i).symm ▸ blockJ_subset_blockJBar hR a1 aa ai dom (FJ i)
  have Root (i : Fin (n+1)) : R 2 v (f i.succ) :=
    (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai dom).2
      ⟨FJ i,(Fs i).symm ▸ dvd_add vD (dvd_mul_right _ _)⟩
  have Tail (i j : Fin (n+1)) (ij : i≤j) : R 2 (f i.succ) (f j.succ) := by
    have r := (chart_order_reduction_bar hR aa ep dom (mul_pos ap (B i).1) (FB j)
      (bar_inside_core hR aa ep dom (FB j))).2.1 (rel i j ij)
    change R 2 (liftChart R α v (α*g i)) (liftChart R α v (α*g j)) at r
    rwa [LI,LI] at r
  have S' : StrictMono f := by
    intro i j
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro _; rw [F0]; exact vlt j
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro h; exact (Nat.not_lt_zero _ h).elim
      · intro h; rw [Fs,Fs]
        exact (add_lt_add_iff_left v).2 ((mul_lt_mul_iff_right₀ kp).2 (S (Fin.succ_lt_succ_iff.1 h)))
  have RT (i j : Fin (n+2)) : i≤j → R 2 (f i) (f j) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro _; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
      · intro _; rw [F0]; exact Root j
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro h; exact (Nat.not_succ_le_zero _ h).elim
      · intro h; exact Tail i j (Fin.succ_le_succ_iff.1 h)
  have ls (i : Fin (n+2)) : f i<L := by
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [F0]; exact (vlt (0:Fin (n+1))).trans ((Fs _).trans_lt (B _).2.2)
    · exact (Fs j).trans_lt (B j).2.2
  exact (chainValue_le_of_nativeChain hR ⟨S',RT⟩).trans_lt (ls nativeChainLast)

theorem gridChain_iff_chainValue_lt {R : Rows} (hR : presents (·≤2) false R)
    (L : O) (n : ℕ) : GridChainBelow R L n ↔ chainValue (n+2)<L :=
  ⟨chainValue_lt_of_gridChain hR,gridChain_of_chainValue_lt hR⟩

theorem rich_iff_gridChains {R : Rows} (hR : presents (·≤2) false R)
    (L : O) : RoadmapHeight.Rich R L ↔ ∀ n, GridChainBelow R L n := by
  rw [RoadmapHeight.rich_iff hR]
  refine ⟨fun h n => gridChain_of_chainValue_lt hR
    ((RnKappaIndex.canonical_lt_coreBound (chainCanon (N:=n+2) (by omega))).trans_le h),?_⟩
  intro H
  rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
  exact Ordinal.iSup_le fun n => (chainValue_lt_of_gridChain hR (H n)).le

#print axioms chainValue_le_of_nativeChain
#print axioms gridChain_of_chainValue_lt
#print axioms chainValue_lt_of_gridChain
#print axioms rich_iff_gridChains
end LogicUnity.CrossRepo.DotWilkenHeight
