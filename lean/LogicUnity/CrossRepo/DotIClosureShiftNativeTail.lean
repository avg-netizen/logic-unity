
import LogicUnity.CrossRepo.DotIClosureShiftNativeLeast

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c u v : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

/-- The left half and at least one right pin precede the omitted
interval, while another right pin lies on the moved tail. -/
structure StraddlesRight (a : Ω) (xs : List Ω) (l : ℕ) : Prop where
  size : xs.length=2*l
  wide : 2≤l
  left : ∀ z∈xs.take l,z<a
  oldRight : ∃ z∈xs.drop l,z<a
  newRight : ∃ z∈xs.drop l,a≤z

theorem pair_take (len : xs.length=2*l) :
    (extendPair xs l u v).take (l+1)=xs.take l++[u] := by
  have L : (xs.take l++[u]).length=l+1 := by simp [len];omega
  have eq : extendPair xs l u v=(xs.take l++[u])++(xs.drop l++[v]) := by simp [extendPair,expand,List.append_assoc]
  rw [eq,←L,List.take_left]

theorem pair_drop (len : xs.length=2*l) :
    (extendPair xs l u v).drop (l+1)=xs.drop l++[v] := by
  have L : (xs.take l++[u]).length=l+1 := by simp [len];omega
  have eq : extendPair xs l u v=(xs.take l++[u])++(xs.drop l++[v]) := by simp [extendPair,expand,List.append_assoc]
  rw [eq,←L,List.drop_left]

theorem StraddlesRight.next (S : StraddlesRight a xs l)
    (R : ReqAt (xs++[c]) l [u]) : StraddlesRight a (extendPair xs l u v) (l+1) := by
  obtain ⟨r,hr,ra⟩:=S.oldRight
  have ru := (R.2.2 u (by simp)).2 r (by
    rw [List.drop_append_of_le_length (by have := S.size;omega)]
    exact List.mem_append_left _ hr)
  refine ⟨extendPair_len S.size,by have := S.wide;omega,?_,?_,?_⟩
  · rw [pair_take S.size]
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact S.left _ h
    exact (List.mem_singleton.mp h).trans_lt (ru.trans ra)
  · rw [pair_drop S.size]
    exact ⟨r,List.mem_append_left _ hr,ra⟩
  · obtain ⟨z,hz,az⟩:=S.newRight
    rw [pair_drop S.size]
    exact ⟨z,List.mem_append_left _ hz,az⟩

/-- A first defect of such a row cannot be a missing request.
All subsequent left insertions stay strictly below the fixed
right pin, hence outside the omitted interval. -/
theorem loss_straddle (s : IntervalShift a t b f) (H : LossPath f c xs l)
    (S : StraddlesRight a xs l) :
    ∃ W n,StraddlesRight a W n ∧ Refl (BelowR Fact c) W c n ∧
      ∃ F : Finset Ω,(∀ z∈F,z<f c) ∧
        (¬∃ h,Test (BelowR Fact (f c)) (W.map f) n F h) ∧
        ∃ z∈F,a≤z ∧ z<t := by
  classical
  induction H with
  | input T B =>
    rcases B with B|⟨_,len,_⟩
    · obtain ⟨R,F,L,N,z,hz,miss⟩:=B
      exact ⟨_,_,S,R,F,L,N,z,hz,(shift_missing s).mp miss⟩
    exact (by have := S.size;omega)
  | @request ys n v T missing S' R N =>
    obtain ⟨z,hz,za⟩:=S.oldRight
    have H : f z∈(ys.map f++[f c]).drop n := by
      rw [List.drop_append_of_le_length (by simp only [List.length_map,S.size];omega),←List.map_drop]
      exact List.mem_append_left _ (List.mem_map_of_mem hz)
    have az := (R.2.2 v (by simp)).2 _ H
    rw [s.fixed _ (.inl za)] at az
    exact (missing ((shift_range s).mpr (.inl (az.trans za)))).elim
  | later s' R A B N ih =>
    exact ih (S.next R)

/-- When a moved right pin is present no successful image answer
can land in the omitted interval. Thus a gain leads to a genuine
Basic output hole after finitely many actual completion steps. -/
theorem gain_straddle (s : IntervalShift a t b f) (H : GainPath f c xs l)
    (S : StraddlesRight a xs l) :
    ∃ W n,StraddlesRight a W n ∧ OutputHole f c W n := by
  classical
  induction H with
  | output T B =>
    rcases B with B|⟨_,len,_⟩
    · exact ⟨_,_,S,B⟩
    exact (by have := S.size;omega)
  | @answer ys n v T S' R N =>
    obtain ⟨w,A,F⟩:=image_fact_steps s.strict T S' R
    obtain ⟨z,hz,az⟩:=S.newRight
    have V : f z∈(ys.map f++[f c]).dropLast := by
      rw [List.dropLast_concat]
      exact List.mem_map_of_mem (List.mem_of_mem_drop hz)
    have zw := (A.2.2.1 w (by simp)).1 (f z) V
    have tw : t≤w := (s.first.symm.trans_le (s.strict.monotone az)).trans zw.le
    exact (N _ A F ((shift_range s).mpr (.inr tw))).elim
  | later S' R A B N ih=>exact ih (S.next R)

/-- The actual finite failed test can be enlarged by all right pins.
Every escaped reflection value then comes from a test point ABOVE
ALL proper row labels, in the terminal open tail. -/
theorem output_hole_tail (s : IntervalShift a t b f) (S : StraddlesRight a xs l)
    (O : OutputHole f c xs l) (Z : ∀ z∈xs,z<c) (pw : xs.Pairwise (· < ·)) :
    ∃ F : Finset Ω,(∀ z∈F,z<c) ∧ xs.toFinset⊆F ∧
      (¬∃ h,Test (BelowR Fact c) xs l F h) ∧
      ∀ h,Test (BelowR Fact (f c)) (xs.map f) l (F.image f) h →
        ∃ z∈F,(∀ y∈xs,y<z) ∧ a≤h (f z) ∧ h (f z)<t := by
  classical
  obtain ⟨_,G,LG,N,H⟩:=O
  let F := G∪xs.toFinset
  have I : G⊆F := Finset.subset_union_left
  have J : xs.toFinset⊆F := Finset.subset_union_right
  have low (z) (hz : z∈F) : z<c := (Finset.mem_union.mp hz).elim (LG _) (fun h=>Z _ (List.mem_toFinset.mp h))
  have restr {R : List Ω→ℕ→Prop} {W : List Ω} {h : Ω→Ω}
      {A B : Finset Ω} (AB : A⊆B) (T : Test R W l B h) : Test R W l A h :=
    ⟨fun _ x _ y=>T.1 _ (AB x) _ (AB y),fun _ x=>T.2.1 _ (AB x),
      fun i x y e g hz=>T.2.2.1 _ _ _ e g (AB hz),
      fun ys n e w=>T.2.2.2 _ _ e (fun _ z=>AB (w _ z))⟩
  refine ⟨F,low,J,fun ⟨h,T⟩=>N ⟨h,restr I T⟩,?_⟩
  intro h T
  obtain ⟨z,hz,miss⟩:=H h (restr (Finset.image_subset_image I) T)
  have A := (shift_missing s).mp miss
  have JF (y) (hy : y∈xs) : f y∈F.image f := Finset.mem_image_of_mem _ (J (List.mem_toFinset.mpr hy))
  have hF : f z∈F.image f := Finset.mem_image_of_mem _ (I hz)
  have sz := S.size
  have w := S.wide
  have n : 2*l-1<xs.length := by omega
  have L : l-1<xs.length := by omega
  let v := xs[2*l-1]'n
  let u := xs[l-1]'L
  have ul : u<a := S.left _ (by
    change xs[l-1]'L∈xs.take l
    have Q : l-1<(xs.take l).length := by simp [sz];omega
    have eq : (xs.take l)[l-1]'Q=xs[l-1]'L := List.getElem_take ..
    exact eq ▸ List.getElem_mem _)
  have hv : h (f v)=f u := by
    apply T.2.2.1 (l-1)
    · rw [List.getElem?_map,List.getElem?_eq_getElem L];rfl
    · rw [show l-1+l=2*l-1 by omega,List.getElem?_map,List.getElem?_eq_getElem n];rfl
    exact JF _ (List.getElem_mem _)
  have haz := A.1
  have vz : v<z := by
    by_contra! zv
    have ht : h (f z)≤h (f v) := zv.eq_or_lt.elim (fun e=>(congrArg (h∘f) e).le)
      (fun l=>(T.1 _ hF _ (JF _ (List.getElem_mem n)) (s.strict l)).le)
    exact (haz.trans (ht.trans_eq (hv.trans (s.fixed _ (.inl ul))))).not_gt ul
  refine ⟨z,I hz,?_,A.1,A.2⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hy
  exact (low_of_at pw n (by omega) le_rfl).trans_lt vz

#print axioms StraddlesRight.next
#print axioms loss_straddle
#print axioms gain_straddle
#print axioms output_hole_tail
end LogicUnity.CrossRepo.DotIClosureShiftNative
