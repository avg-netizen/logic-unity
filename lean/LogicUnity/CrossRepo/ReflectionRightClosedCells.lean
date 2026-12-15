import LogicUnity.CrossRepo.ReflectionOrdinalSplitGame

/-! Concrete right-closed ordinal cells for a tagged long-wave tail.
A successor block boundary belongs to the preceding cell, while
an initial or limit index contributes its own left boundary. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RightClosedCells

open Ordinal Order TaggedSumGame
abbrev O := Ordinal.{0}

def permitted (w : O) (tag : ℕ) (u : Set.Iic w) : Prop :=
  0<u.val ∨ tag=1

abbrev Blocks (w a : O) := Cell (Set.Iio a) (Set.Iic w) limitTag (permitted w)

theorem firstOrLimit_iff {a : O} (i : Set.Iio a) :
    IsFirstOrLimit i ↔ IsSuccPrelimit i.val := by
  rw [isSuccPrelimit_iff_succ_lt]
  constructor
  · intro h q qi
    obtain ⟨z,qz,zi⟩ := h ⟨q,qi.trans i.prop⟩ qi
    change q < z.val at qz
    change z.val < i.val at zi
    exact (succ_le_of_lt qz).trans_lt zi
  · intro h q qi
    have r : Order.succ q.val < i.val := h q.val qi
    refine ⟨⟨Order.succ q.val,r.trans i.prop⟩,?_⟩
    exact ⟨Subtype.coe_lt_coe.mp (lt_succ q.val),Subtype.coe_lt_coe.mp r⟩

theorem tag_one_iff {a : O} (i : Set.Iio a) :
    limitTag i=1 ↔ IsSuccPrelimit i.val := by
  classical
  simp [limitTag,firstOrLimit_iff]

def evaluate {w a : O} (x : Blocks w a) : O := w*x.idx.val+x.pos.val

theorem evaluate_bound {w a : O} (wp : 0<w) (lim : IsSuccLimit a) (x : Blocks w a) :
    evaluate x < w*a := by
  have b : evaluate x≤w*(x.idx.val+1) := by
    rw [mul_add,mul_one]
    exact (isNormal_add_right _).strictMono.monotone x.pos.prop
  have c : x.idx.val+1<a := by
    rw [←succ_eq_add_one]
    exact lim.isSuccPrelimit.succ_lt x.idx.prop
  exact b.trans_lt ((isNormal_mul_right wp).strictMono c)

theorem evaluate_order {w a : O} (wp : 0<w) {x y : Blocks w a} :
    x<y → evaluate x<evaluate y := by
  rintro (ij|⟨eq,lt⟩)
  · have ij' : x.idx.val<y.idx.val := ij
    have le : x.idx.val+1≤y.idx.val := add_one_le_iff.mpr ij'
    have xw : evaluate x≤w*(x.idx.val+1) := by
      rw [mul_add,mul_one]
      exact (isNormal_add_right _).strictMono.monotone x.pos.prop
    have wy : w*y.idx.val≤evaluate y := le_self_add
    rcases lt_or_eq_of_le le with lt|eq
    · exact (xw.trans_lt ((isNormal_mul_right wp).strictMono lt)).trans_le wy
    · have yp : 0<y.pos.val := by
        rcases y.enabled with pos|tag
        · exact pos
        · have p := (tag_one_iff y.idx).mp tag
          rw [←eq,←succ_eq_add_one] at p
          exact (not_isSuccPrelimit_succ _) p |>.elim
      exact (xw.trans (by rw [eq])).trans_lt (lt_add_of_pos_right _ yp)
  · change x.pos.val<y.pos.val at lt
    change w*x.idx.val+x.pos.val < w*y.idx.val+y.pos.val
    rw [eq]
    exact (isNormal_add_right _).strictMono lt

private theorem evaluate_inj {w a : O} (wp : 0<w) : Function.Injective (@evaluate w a) := by
  intro x y e
  rcases lt_trichotomy x.idx y.idx with lt|eq|lt
  · exact ((ne_of_lt (evaluate_order wp (Or.inl lt))) e).elim
  · have same : x.pos=y.pos := by
      apply Subtype.ext
      change w*x.idx.val+x.pos.val=w*y.idx.val+y.pos.val at e
      rw [eq] at e
      exact (isNormal_add_right _).strictMono.injective e
    cases x; cases y; simp_all
  · exact ((ne_of_lt (evaluate_order wp (Or.inl lt))) e.symm).elim

private theorem covers_segment {w a : O} (wp : 0<w) (z : Set.Iio (w*a)) :
    ∃ x : Blocks w a, evaluate x=z.val := by
  let i := z.val/w
  let r := z.val%w
  have ia : i<a := (lt_mul_iff_div_lt wp.ne').mp z.prop
  have rw' : r<w := mod_lt _ wp.ne'
  have sum : w*i+r=z.val := div_add_mod _ _
  rcases eq_or_ne r 0 with rz|rn
  · rcases mem_range_succ_or_isSuccPrelimit i with ⟨j,eq⟩|nonSucc
    · have ji : j < i := by rw [←eq]; exact lt_succ _
      refine ⟨⟨⟨j,ji.trans ia⟩,⟨w,Set.mem_Iic.mpr le_rfl⟩,Or.inl wp⟩,?_⟩
      change w*j+w=z.val
      rw [rz,add_zero,←eq,succ_eq_add_one,mul_add,mul_one] at sum
      exact sum
    · have tag : limitTag (⟨i,ia⟩ : Set.Iio a)=1 := (tag_one_iff _).mpr nonSucc
      exact ⟨⟨⟨i,ia⟩,⟨r,rw'.le⟩,Or.inr tag⟩,sum⟩
  · exact ⟨⟨⟨i,ia⟩,⟨r,rw'.le⟩,Or.inl rn.bot_lt⟩,sum⟩

theorem evaluate_lt_iff {w a : O} (wp : 0<w) {x y : Blocks w a} :
    x<y ↔ evaluate x<evaluate y := by
  constructor
  · exact evaluate_order wp
  · intro h
    rcases lt_trichotomy x.idx y.idx with lt|eq|gt
    · exact Or.inl lt
    · refine Or.inr ⟨eq,?_⟩
      change x.pos.val<y.pos.val
      apply (isNormal_add_right (w*y.idx.val)).strictMono.lt_iff_lt.mp
      simpa only [evaluate,eq] using h
    · exact ((not_lt_of_ge (evaluate_order wp (Or.inl gt)).le) h).elim

/-- A tuple between two points of one lower-scale cell stays in
that cell. In particular the chart does not split a row whose
head and roof are both internal to one cell. -/
theorem same_index_of_between {w a : O} (wp : 0<w) {x y z : Blocks w a}
    (ends : x.idx=z.idx) (xy : evaluate x≤evaluate y) (yz : evaluate y≤evaluate z) :
    y.idx=x.idx := by
  rcases lt_trichotomy y.idx x.idx with lt|eq|gt
  · exact ((not_lt_of_ge xy) (evaluate_order wp (Or.inl lt))).elim
  · exact eq
  · rw [ends] at gt
    exact ((not_lt_of_ge yz) (evaluate_order wp (Or.inl gt))).elim

/-- Compression of the tail is a bijection, with strict order
preserved and reflected by evaluate_lt_iff. -/
noncomputable def blocksEquiv {w a : O} (wp : 0<w) (lim : IsSuccLimit a) :
    Blocks w a ≃ Set.Iio (w*a) :=
  Equiv.ofBijective (fun x => ⟨evaluate x,evaluate_bound wp lim x⟩)
    ⟨fun _ _ h => evaluate_inj wp (congrArg (fun z : Set.Iio (w*a) => z.val) h),
      fun z => by obtain ⟨x,h⟩ := covers_segment wp z; exact ⟨x,Subtype.ext h⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RightClosedCells

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RightClosedCells.blocksEquiv
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RightClosedCells.evaluate_lt_iff
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RightClosedCells.same_index_of_between
