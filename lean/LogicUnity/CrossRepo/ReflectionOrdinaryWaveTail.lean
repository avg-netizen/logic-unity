import LogicUnity.CrossRepo.ReflectionTranslatedCells
import LogicUnity.CrossRepo.ReflectionTransfiniteWaveInduction

/-! The actual ordinary-wave tails as tagged sums. Only the exactness of
the ordinary classification strictly inside the proposed tail is assumed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveTail
open Ordinal Order TaggedSumGame RightClosedCells TranslatedCells
open TransfiniteWaveInduction (rho D H D_mono D_succ H_lt_next CorrectAt)
abbrev O := Ordinal.{0}

noncomputable def w : O := rho+rho

theorem w_pos : 0<w := WaveGeometry.rho_pos.trans_le le_self_add
theorem rho_lt_w : rho<w := lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem D_mul (j : O) : D j=w*j := by
  change rho*(2*j)=(rho+rho)*j
  rw [←mul_assoc,show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem D_shift (j q : O) : D (j+q)=D j+w*q := by
  rw [D_mul (j+q),mul_add,D_mul j]

theorem roof_offset (j q : O) : D ((j+q)+1)=D j+w*q+w := by
  rw [D_succ,D_shift,add_assoc]
  rfl

theorem head_offset (j q : O) : H (j+q)=D j+w*q+rho := by rw [H,D_shift]

def LocalRows (_ : ℕ) (ys : List (Set.Iic w)) (l : ℕ) : Prop :=
  ys.Pairwise (· < ·) ∧ ys.length=l+1 ∧ 2≤l ∧
    ys.head?.map Subtype.val=some rho ∧ ys.getLast?.map Subtype.val=some w

def Native {j a : O} (ys : List (Set.Ico (D j) (D j+w*a))) (l : ℕ) : Prop :=
  Fact (ys.map Subtype.val) l

noncomputable abbrev coords (j : O) {a : O} (lim : IsSuccLimit a) :=
  translatedEquiv (d := D j) (w := w) w_pos lim

theorem coords_val (j : O) {a : O} (lim : IsSuccLimit a)
    (x : Blocks w a) : (coords j lim x).val=D j+w*x.idx.val+x.pos.val := by
  change D j+(w*x.idx.val+x.pos.val)=_
  exact (add_assoc _ _ _).symm

noncomputable def headCell {a : O} (i : Set.Iio a) : Blocks w a :=
  ⟨i,⟨rho,Set.mem_Iic.mpr rho_lt_w.le⟩,Or.inl WaveGeometry.rho_pos⟩

noncomputable def roofCell {a : O} (i : Set.Iio a) : Blocks w a :=
  ⟨i,⟨w,Set.mem_Iic.mpr le_rfl⟩,Or.inl w_pos⟩

theorem coords_head (j : O) {a : O} (lim : IsSuccLimit a) (i : Set.Iio a) :
    (coords j lim (headCell i)).val=H (j+i.val) := by
  rw [coords_val,head_offset]
  rfl

theorem coords_roof (j : O) {a : O} (lim : IsSuccLimit a) (i : Set.Iio a) :
    (coords j lim (roofCell i)).val=D ((j+i.val)+1) := by
  rw [coords_val,roof_offset]
  rfl

private theorem mem_of_last {X : Type*} {xs : List X} {z : X}
    (last : xs.getLast?=some z) : z∈xs := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
  simp

private theorem at_last_le_of_pairwise {X : Type*} [LinearOrder X]
    {xs : List X} (inc : xs.Pairwise (· < ·)) {z y : X}
    (last : xs.getLast?=some z) (hy : y∈xs) : y≤z := by
  induction xs with
  | nil => simp at hy
  | cons x t ih =>
    by_cases nil : t=[]
    · subst t; simp at last hy; simp [hy,last]
    · have last' : t.getLast?=some z := by
        cases t with
        | nil => exact (nil rfl).elim
        | cons a as => exact (List.getLast?_cons_cons ▸ last)
      rcases List.mem_cons.mp hy with e|ht
      · subst y
        exact ((List.pairwise_cons.mp inc).1 _ (mem_of_last last')).le
      · exact ih (List.pairwise_cons.mp inc).2 last' ht

private theorem pair_of_native {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ b, D j≤b → b<D j+w*a → CorrectAt b)
    {x : Blocks w a} {xs : List (Blocks w a)} {l : ℕ}
    (f : Native ((x::xs).map (coords j lim)) l) :
    ∃ z i, (x::xs).getLast?=some z ∧ x=headCell i ∧ z=roofCell i ∧
      ((x::xs).map (fun y => (coords j lim y).val)).Pairwise (· < ·) ∧
      (x::xs).length=l+1 ∧ 2≤l := by
  obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := by
    cases xs with
    | nil => exact ⟨x,rfl⟩
    | cons hd rest =>
      have h : (x::hd::rest).getLast?.isSome := by simp
      exact Option.isSome_iff_exists.mp h
  change Fact (((x::xs).map (coords j lim)).map Subtype.val) l at f
  rw [List.map_map] at f
  have zl' : ((x::xs).map (Subtype.val ∘ coords j lim)).getLast?=
      some (coords j lim z).val := by rw [List.getLast?_map,zl]; rfl
  have zr := (coords j lim z).prop
  obtain ⟨inc,len,l2,k,ke,he⟩ := (exactness _ zr.1 zr.2 _ _ zl').mp f
  simp only [List.length_map] at len
  have he' : (coords j lim x).val=H k := Option.some.inj he
  have p : (coords j lim x).val<(coords j lim z).val := by
    cases xs with
    | nil => simp at len; omega
    | cons b bs =>
      have iz : (coords j lim z).val∈((b::bs).map (Subtype.val ∘ coords j lim)) := by
        apply mem_of_last
        simpa only [List.map_cons,List.getLast?_cons_cons] using zl'
      exact (List.pairwise_cons.mp inc).1 _ iz
  have jk : j≤k := by
    by_contra! kj
    have endle := D_mono.monotone (add_one_le_iff.mpr kj)
    have xlower := (coords j lim x).prop.1
    rw [←ke] at endle
    exact (not_lt_of_ge (endle.trans xlower)) p
  let q := k-j
  have sum : j+q=k := Ordinal.add_sub_cancel_of_le jk
  have ka : k<j+a := by
    have zupper := zr.2
    rw [ke,←D_shift] at zupper
    exact (lt_add_one k).trans (D_mono.lt_iff_lt.mp zupper)
  have qa : q<a := (isNormal_add_right j).strictMono.lt_iff_lt.mp (by rwa [sum])
  let i : Set.Iio a := ⟨q,qa⟩
  refine ⟨z,i,zl,?_,?_,inc,len,l2⟩
  · apply (coords j lim).injective
    apply Subtype.ext
    rw [he',coords_head,show j+i.val=k from sum]
  · apply (coords j lim).injective
    apply Subtype.ext
    rw [ke,coords_roof,show j+i.val=k from sum]

theorem no_cross {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ b, D j≤b → b<D j+w*a → CorrectAt b)
    {x : Blocks w a} {xs : List (Blocks w a)} {l : ℕ}
    (f : Native ((x::xs).map (coords j lim)) l) :
    ∀ y∈xs, y.idx=x.idx := by
  obtain ⟨z,i,zl,hx,hz,inc,_,_⟩ := pair_of_native lim exactness f
  have ends : x.idx=z.idx := by rw [hx,hz]; rfl
  intro y ym
  have low := (List.pairwise_cons.mp inc).1 ((coords j lim y).val)
    (List.mem_map.mpr ⟨y,ym,rfl⟩)
  have last : ((x::xs).map (fun y => (coords j lim y).val)).getLast?=
      some (coords j lim z).val := by rw [List.getLast?_map,zl]; rfl
  have high := at_last_le_of_pairwise inc last (List.mem_map.mpr ⟨y,List.mem_cons_of_mem _ ym,rfl⟩)
  apply same_index_of_between w_pos ends
  · exact ((isNormal_add_right (D j)).strictMono.lt_iff_lt.mp low).le
  · exact (isNormal_add_right (D j)).strictMono.le_iff_le.mp high

private theorem every_same {a : O} {x : Blocks w a} {xs : List (Blocks w a)}
    (same : ∀ y∈xs, y.idx=x.idx) {y : Blocks w a} (ym : y∈x::xs) : y.idx=x.idx := by
  rcases List.mem_cons.mp ym with eq|rest
  · rw [eq]
  · exact same y rest

private theorem coords_order_iff {j a : O} (lim : IsSuccLimit a)
    {y z : Blocks w a} (same : y.idx=z.idx) :
    (coords j lim y).val<(coords j lim z).val ↔ y.pos<z.pos := by
  rw [coords_val,coords_val,same]
  exact (isNormal_add_right _).strictMono.lt_iff_lt

private theorem same_cell {a : O} {x y : Blocks w a}
    (ix : x.idx=y.idx) (po : x.pos.val=y.pos.val) : x=y := by
  have p : x.pos=y.pos := Subtype.ext po
  cases x; cases y; simp_all

theorem inside {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ b, D j≤b → b<D j+w*a → CorrectAt b)
    (x : Blocks w a) (xs : List (Blocks w a)) (l : ℕ)
    (same : ∀ y∈xs, y.idx=x.idx) :
    Native ((x::xs).map (coords j lim)) l ↔
      LocalRows (limitTag x.idx) (x.pos::xs.map Cell.pos) l := by
  constructor
  · intro f
    obtain ⟨z,i,zl,hx,hz,inc,len,step⟩ := pair_of_native lim exactness f
    change LocalRows _ ((x::xs).map Cell.pos) l
    refine ⟨List.pairwise_map.mpr ?_,by simpa using len,step,?_,?_⟩
    · exact (List.pairwise_map.mp inc).imp_of_mem (fun ym zm h =>
        (coords_order_iff (j := j) lim ((every_same same ym).trans (every_same same zm).symm)).mp h)
    · simp only [List.head?_map,List.head?_cons,Option.map_some]
      rw [hx]
      rfl
    · rw [List.getLast?_map,zl,Option.map_some,Option.map_some,hz]
      rfl
  · intro hlocal
    change LocalRows _ ((x::xs).map Cell.pos) l at hlocal
    obtain ⟨inc,len,step,hx,hz⟩ := hlocal
    obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z :=
      Option.isSome_iff_exists.mp (by simp)
    have iz : z.idx=x.idx := every_same same (mem_of_last zl)
    have hρ : x.pos.val=rho := by
      simp only [List.head?_map,List.head?_cons,Option.map_some,Option.some.injEq] at hx
      exact hx
    have hw : z.pos.val=w := by
      rwa [List.getLast?_map,zl,Option.map_some,Option.map_some,Option.some.injEq] at hz
    have hx' : x=headCell x.idx := same_cell rfl hρ
    have hz' : z=roofCell x.idx := same_cell iz hw
    let b := (coords j lim z).val
    have zb := (coords j lim z).prop
    let ys := (x::xs).map (Subtype.val ∘ coords j lim)
    have last : ys.getLast?=some b := by
      unfold ys
      rw [List.getLast?_map,zl]
      rfl
    unfold Native
    rw [List.map_map]
    change Fact ys l
    apply (exactness b zb.1 zb.2 ys l last).mpr
    refine ⟨List.pairwise_map.mpr ?_,by simpa [ys] using len,step,j+x.idx.val,?_,?_⟩
    · exact (List.pairwise_map.mp inc).imp_of_mem (fun ym zm h =>
        (coords_order_iff (j := j) lim ((every_same same ym).trans (every_same same zm).symm)).mpr h)
    · dsimp [b]
      rw [hz',coords_roof]
    · simp only [ys,List.head?_map,List.head?_cons,Option.map_some,Function.comp_apply]
      exact congrArg some (congrArg (fun v => (coords j lim v).val) hx' |>.trans (coords_head j lim x.idx))

/-- The full positive and negative row language on an actual interval
of ordinary canonical waves, in right-closed cell coordinates. -/
noncomputable def ordinaryTailIso {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ b, D j≤b → b<D j+w*a → CorrectAt b) :
    RowIso (X := Blocks w a) (sumRows LocalRows) (Native (j := j) (a := a)) :=
  translatedRows w_pos lim LocalRows Native
    (by intro l h; simp [Native,Fact] at h)
    (fun _ _ _ f => no_cross lim exactness f)
    (inside lim exactness)

/-- In particular, the chart is unconditional in every limit-length
tail that stays in the already checked θ fragment. -/
noncomputable def ordinaryTailIso_below_cutoff {j a : O} (lim : IsSuccLimit a)
    (bound : D j+w*a≤TransfiniteWaveInduction.cutoff) :
    RowIso (X := Blocks w a) (sumRows LocalRows) (Native (j := j) (a := a)) :=
  ordinaryTailIso lim (fun b _ bc =>
    TransfiniteWaveInduction.exact_transfinite_waves b (bc.le.trans bound))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveTail

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveTail.ordinaryTailIso

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveTail.ordinaryTailIso_below_cutoff
