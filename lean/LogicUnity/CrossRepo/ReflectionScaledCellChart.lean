import LogicUnity.CrossRepo.ReflectionFiniteScaleTranslation
import LogicUnity.CrossRepo.ReflectionTranslatedCells

/-! Exact lower-scale row charts on a moving tail of right-closed
cells. This is uniform in the largest scale carried by each cell. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledCellChart
open Ordinal Order TaggedSumGame RightClosedCells TranslatedCells
open FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
abbrev O := Ordinal.{0}

noncomputable def cellWidth (n : ℕ) : O := width n * 2

theorem cellWidth_pos (n : ℕ) : 0 < cellWidth n :=
  mul_pos (width_pos n) (by exact_mod_cast (show (0:ℕ) < 2 by decide))

theorem grid_mul (n : ℕ) (j : O) : grid n j=cellWidth n*j := by
  rw [grid,cellWidth,mul_assoc]

theorem next_grid (n : ℕ) (j i : O) : grid n (j+i)=grid n j+cellWidth n*i := by
  rw [grid_mul n (j+i),grid_mul n j,mul_add]

def PairUpTo (n : ℕ) (a c : O) : Prop :=
  ∃ k ≤ n, ∃ i, a=low k i ∧ c=high k i

def RowForm (n : ℕ) (z : O) (ys : List O) (l : ℕ) : Prop :=
  ys.Pairwise (· < ·) ∧ ys.length=l+1 ∧ 2 ≤ l ∧
    ∃ x, ys.head?=some x ∧ PairUpTo n x z

def ExactAt (n : ℕ) (z : O) : Prop :=
  ∀ ys l, ys.getLast?=some z → (Fact ys l ↔ RowForm n z ys l)

def LocalRows (n : ℕ) (_ : ℕ) (xs : List (Set.Iic (cellWidth n))) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧
    ∃ a c, xs.head?=some a ∧ xs.getLast?=some c ∧ PairUpTo n a.val c.val

def Native (n : ℕ) {j a : O} (ys : List (Set.Ico (grid n j) (grid n j+cellWidth n*a))) (l : ℕ) : Prop :=
  Fact (ys.map Subtype.val) l

theorem pair_translate {n : ℕ} (j : O) {a c : O} (lo : grid n j ≤ a) :
    PairUpTo n a c ↔ ∃ u v, a=grid n j+u ∧ c=grid n j+v ∧ PairUpTo n u v := by
  constructor
  · rintro ⟨k,kn,i,ha,hc⟩
    obtain ⟨r,l,h⟩ := (translated_pair_iff kn j lo).mp ⟨i,ha,hc⟩
    exact ⟨low k r,high k r,l,h,k,kn,r,rfl,rfl⟩
  · rintro ⟨u,v,ha,hc,k,kn,r,hu,hv⟩
    have e := (translated_pair_iff kn j lo).mpr
      ⟨r,ha.trans (congrArg (grid n j+·) hu),hc.trans (congrArg (grid n j+·) hv)⟩
    exact ⟨k,kn,e⟩

theorem grid_not_head {n : ℕ} (j : O) {c : O} : ¬ PairUpTo n (grid n j) c := by
  intro f
  obtain ⟨x,_,hx,_,k,_,i,qe,_⟩ := (pair_translate j le_rfl).mp f
  have xz : x=0 := (isNormal_add_right (grid n j)).strictMono.injective
    (hx.symm.trans (add_zero _).symm)
  have pos : 0 < low k i := by
    unfold low
    exact mul_pos (width_pos k) (zero_le.trans_lt (lt_add_one _))
  rw [qe] at xz
  exact (ne_of_gt pos) xz

theorem local_roof_bound {k n : ℕ} (kn : k ≤ n) {i : O}
    (inCell : low k i < cellWidth n) : high k i ≤ cellWidth n := by
  have wn : cellWidth n=grid n 1 := by rw [grid_mul,mul_one]
  obtain ⟨j,eq⟩ := aligned kn (1:O)
  rw [wn,eq,low,grid] at inCell
  have wl := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp inCell
  rw [wn,eq,high,grid]
  apply (isNormal_mul_right (width_pos k)).strictMono.monotone
  have s := add_one_le_iff.mpr wl
  rwa [add_assoc,show (1:O)+1=2 by norm_num] at s

noncomputable abbrev coords (n : ℕ) (j : O) {a : O} (lim : IsSuccLimit a) :=
  translatedEquiv (d:=grid n j) (w:=cellWidth n) (cellWidth_pos n) lim

theorem coords_val (n : ℕ) (j : O) {a : O} (lim : IsSuccLimit a)
    (p : Blocks (cellWidth n) a) : (coords n j lim p).val=grid n (j+p.idx.val)+p.pos.val := by
  change grid n j+(cellWidth n*p.idx.val+p.pos.val)=_
  rw [next_grid,add_assoc]

private theorem constructor_eq {w a : O} (x y : Blocks w a)
    (ij : x.idx=y.idx) (r : x.pos.val=y.pos.val) : x=y := by
  have p : x.pos=y.pos := Subtype.ext r
  cases x; cases y; simp_all

/-- If a positive row's head is represented in the cell, its roof
is in that very cell. The right endpoint is owned by that cell. -/
theorem paired_cells {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (x y : Blocks (cellWidth n) a)
    (p : PairUpTo n (coords n j lim x).val (coords n j lim y).val) :
    x.idx=y.idx := by
  have lower : grid n (j+x.idx.val) ≤ (coords n j lim x).val := by rw [coords_val]; exact le_self_add
  obtain ⟨u,v,hu,hv,k,kn,s,ur,vr⟩ := (pair_translate (j+x.idx.val) lower).mp p
  have us : x.pos.val=low k s := by
    rw [coords_val,ur] at hu
    exact (isNormal_add_right _).strictMono.injective hu
  have uSmall : low k s < cellWidth n := by
    apply lt_of_le_of_ne (us ▸ x.pos.prop)
    intro e
    have succBase : grid n (j+x.idx.val)+cellWidth n=grid n (j+(x.idx.val+1)) := by
      rw [next_grid,next_grid,mul_add,mul_one,add_assoc]
    have eq : (coords n j lim x).val=grid n (j+(x.idx.val+1)) := by
      rw [coords_val,us,e,succBase]
    rw [eq] at p
    exact grid_not_head _ p
  have vBound := local_roof_bound kn uSmall
  have vPos : 0 < high k s := zero_le.trans_lt (low_lt_high k s)
  let z : Blocks (cellWidth n) a := ⟨x.idx,⟨high k s,vBound⟩,Or.inl vPos⟩
  have valEq : coords n j lim y=coords n j lim z := by
    apply Subtype.ext
    rw [hv,vr,coords_val]
  have e : y.idx=z.idx := congrArg Cell.idx ((coords n j lim).injective valEq)
  exact e.symm

theorem pair_same_cell {n : ℕ} {b a : O} (lim : IsSuccLimit a) {x z : Blocks (cellWidth n) a}
    (same : x.idx=z.idx) :
    PairUpTo n (coords n b lim x).val (coords n b lim z).val ↔ PairUpTo n x.pos.val z.pos.val := by
  rw [coords_val,coords_val,←same]
  have above : grid n (b+x.idx.val)≤grid n (b+x.idx.val)+x.pos.val := le_self_add
  let base := grid n (b+x.idx.val)
  constructor
  · intro h
    obtain ⟨u,v,eq1,eq2,p⟩ := (pair_translate (b+x.idx.val) above).mp h
    have a : x.pos.val=u := (isNormal_add_right base).strictMono.injective eq1
    have c : z.pos.val=v := (isNormal_add_right base).strictMono.injective eq2
    simpa only [a,c] using p
  · intro h
    exact (pair_translate (b+x.idx.val) above).mpr ⟨_,_,rfl,rfl,h⟩

private theorem mem_of_last {X : Type*} {xs : List X} {z : X}
    (last : xs.getLast?=some z) : z∈xs := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
  simp

private theorem between {x y z : O} {xs : List O} (inc : (x::xs).Pairwise (· < ·))
    (last : (x::xs).getLast?=some z) (ym : y∈xs) : x≤y ∧ y≤z := by
  refine ⟨((List.pairwise_cons.mp inc).1 _ ym).le,?_⟩
  obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp last
  have m := List.mem_cons_of_mem x ym
  rw [eq] at inc m
  rcases List.mem_append.mp m with left|right
  · exact ((List.pairwise_append.mp inc).2.2 _ left _ (by simp)).le
  · have e : y=z := by simpa using right
    exact e.le

theorem noCross {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ z, grid n j≤z → z<grid n j+cellWidth n*a → ExactAt n z)
    (x : Blocks (cellWidth n) a) (xs : List (Blocks (cellWidth n) a)) (l : ℕ)
    (f : Native n ((x::xs).map (coords n j lim)) l) :
    ∀ y∈xs, y.idx=x.idx := by
  let val := fun y : Blocks (cellWidth n) a => (coords n j lim y).val
  let ys := (x::xs).map val
  have fact : Fact ys l := by
    unfold Native at f
    rw [List.map_map] at f
    exact f
  obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
  have last : ys.getLast?=some (val z) := by unfold ys; rw [List.getLast?_map,zl]; rfl
  have bound := (coords n j lim z).prop
  obtain ⟨inc,_,_,b,hb,p⟩ := (exactness _ bound.1 bound.2 _ _ last).mp fact
  have eq : val x=b := Option.some.inj hb
  rw [←eq] at p
  have ends := paired_cells lim x z p
  intro y ym
  have h := between (x:=val x) (xs:=xs.map val) inc last (List.mem_map.mpr ⟨y,ym,rfl⟩)
  exact same_index_of_between (cellWidth_pos n) ends
    ((isNormal_add_right (grid n j)).strictMono.le_iff_le.mp h.1)
    ((isNormal_add_right (grid n j)).strictMono.le_iff_le.mp h.2)

theorem inside {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ z, grid n j≤z → z<grid n j+cellWidth n*a → ExactAt n z)
    (x : Blocks (cellWidth n) a) (xs : List (Blocks (cellWidth n) a)) (l : ℕ)
    (same : ∀ y∈xs, y.idx=x.idx) :
    Native n ((x::xs).map (coords n j lim)) l ↔
      LocalRows n (limitTag x.idx) (x.pos::xs.map Cell.pos) l := by
  let val := fun y : Blocks (cellWidth n) a => (coords n j lim y).val
  let ys := (x::xs).map val
  obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
  have last : ys.getLast?=some (val z) := by unfold ys; rw [List.getLast?_map,zl]; rfl
  have bound := (coords n j lim z).prop
  have all (y : Blocks (cellWidth n) a) (ym : y∈x::xs) : y.idx=x.idx := by
    rcases List.mem_cons.mp ym with rfl|rest
    · rfl
    · exact same y rest
  have iz : x.idx=z.idx := (all z (mem_of_last zl)).symm
  have order (p q : Blocks (cellWidth n) a) (pm : p∈x::xs) (qm : q∈x::xs) :
      val p<val q ↔ p.pos<q.pos := by
    change (coords n j lim p).val < (coords n j lim q).val ↔ _
    rw [coords_val,coords_val,all p pm,all q qm]
    exact (isNormal_add_right _).strictMono.lt_iff_lt
  have sorted : ys.Pairwise (· < ·) ↔ ((x::xs).map Cell.pos).Pairwise (· < ·) := by
    unfold ys
    rw [List.pairwise_map,List.pairwise_map]
    exact ⟨fun h => h.imp_of_mem (fun pm qm e => (order _ _ pm qm).mp e),
      fun h => h.imp_of_mem (fun pm qm e => (order _ _ pm qm).mpr e)⟩
  unfold Native
  rw [List.map_map]
  change Fact ys l ↔ LocalRows n _ ((x::xs).map Cell.pos) l
  rw [exactness _ bound.1 bound.2 _ _ last]
  simp only [RowForm,LocalRows,sorted,ys,List.length_map,List.head?_map,List.head?_cons,
    List.getLast?_map,zl,Option.map_some,Option.some.injEq]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨h,rfl,ep⟩
    exact ⟨x.pos,z.pos,rfl,rfl,(pair_same_cell lim iz).mp ep⟩
  · rintro ⟨h,r,rfl,rfl,ep⟩
    exact ⟨val x,rfl,(pair_same_cell lim iz).mpr ep⟩

/-- The actual signed row relation on the interval is the ordered
sum of identical lower-scale cells (with a boundary tag). -/
noncomputable def scaledTailIso {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ z, grid n j≤z → z<grid n j+cellWidth n*a → ExactAt n z) :
    RowIso (X:=Blocks (cellWidth n) a) (sumRows (LocalRows n))
      (Native n (j:=j) (a:=a)) :=
  translatedRows (cellWidth_pos n) lim (LocalRows n) (Native n)
    (by intro l h; simp [Native,Fact] at h)
    (fun _ _ _ h => noCross lim exactness _ _ _ h)
    (inside lim exactness)

theorem limit_cut_coordinates {k n : ℕ} (kn : k≤n) {j : O} (jl : IsSuccLimit j) :
    ∃ q, IsSuccLimit q ∧ grid n j=width k*q := by
  have two : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  have tj := isSuccLimit_mul_right two jl
  rcases lt_or_eq_of_le kn with lt|rfl
  · obtain ⟨d,eq⟩ := width_factor lt
    exact ⟨width d*(2*j),isSuccLimit_mul_right (width_pos d) tj,by rw [grid,eq,mul_assoc]⟩
  · exact ⟨2*j,tj,rfl⟩

/-- A limit-index cell cut is crossed by no lower-scale interval.
In particular a row coming from the right cannot accidentally
connect to the frozen prefix. -/
theorem no_cross_limit_cut {n : ℕ} {j a c : O} (jl : IsSuccLimit j)
    (ep : PairUpTo n a c) (right : grid n j≤c) : grid n j≤a := by
  by_contra! left
  obtain ⟨k,kn,i,ha,hc⟩ := ep
  obtain ⟨q,ql,eq⟩ := limit_cut_coordinates kn jl
  rw [ha,eq,low] at left
  have lt : 2*i+1<q := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp left
  have step := ql.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num] at step
  have roof : c<grid n j := by
    rw [hc,eq,high]
    exact (isNormal_mul_right (width_pos k)).strictMono step
  exact (not_lt_of_ge right) roof

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledCellChart

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledCellChart.paired_cells

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledCellChart.scaledTailIso

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledCellChart.no_cross_limit_cut
