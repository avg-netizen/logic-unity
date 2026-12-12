import LogicUnity.Lanes.AstraA8.Fronts

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}


theorem span_cap (v : Valid W) (pos : 3≤cutLo q) (m : t∈spanRows W q) : fromEnd t.1 2<cutHi q := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  obtain ⟨h,e⟩ := span_get j hj
  rw [e,(v.rows _ h).own]
  unfold spanRows at hj;rw [List.length_take] at hj;omega

/-- The next peak shifts at the lower cut itself. A tie would copy
the shifted supplier, whose source is missing in the image. -/
theorem inner (f : Failure W q) (hi : 3≤hd q) (size : q.1.length=6)
    (early : Earlier c) (head : hd q≤c) (low : c<cutLo q) (flex : Flex (cutLo q) W) :
    ∃ j e L D z Y u, OnlyLate q j ∧ cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧ RawLiteralReach.Reaches ((copyOp W q).H++spanRows W q) (a.H++D) ∧
      Link a D z Y u ∧ src u=j+e ∧ Origin (spanRows W q) z ∧
      hd q≤src z ∧ src z<cutLo q ∧ act q (src z)=j ∧
      (∀ x∈u.1, x<hd q ∨ x=cutLo q+e ∨ x=j+e ∨ L.length<x) ∧
      Flex (cutLo q+e) Y ∧ Failure Y u := by
  have vq := rowAt_last f.six.1
  have b := cuts vq
  obtain ⟨j,one⟩ := six_only vq size
  obtain ⟨v,s,no⟩ := f.copy hi
  obtain ⟨e,L,D,z,Y,u,i,a,path,l,g,orig,fl⟩ :=
    peak v s no (show 3≤cutLo q by omega) (by change cutLo q≤W.length;omega) flex
  have len : L.length=W.length+e := i.len
  obtain ⟨pre,se,_⟩ := l.data
  change L<+:Y at pre
  change src u=sh (cutLo q) e (act q (src z)) at se
  have ext := l.2.1
  change src z≤(W.take (cutLo q-1)).length at ext
  rw [List.length_take] at ext
  have dom : Dom q (src z) := a.supported z l.1 _
    (src_mem (row_mem a.valid (List.mem_append_right _ l.1)).choose_spec)
  have cap := (act_ren vq hi).low dom (by omega)
  have lo : c≤src u := by by_contra! h;exact early _ h _ g.bad
  have big : cutLo q≤act q (src z) := by
    by_contra! h
    obtain ⟨_,lt⟩ := external vq h dom le_rfl
    rw [sh,if_pos h] at se;omega
  have h : hd q≤src z := by
    by_contra! lt
    have fix := act_eq vq (x:=src z) (y:=src z) (by
      unfold apEntry;erw [if_neg (show ¬cutHi q<src z by omega),if_pos lt])
    omega
  rw [sh,if_neg (by omega)] at se
  have images (x : ℕ) (m : x∈u.1) :
      x<hd q ∨ x=cutLo q+e ∨ (cutHi q+e≤x ∧ (x=j+e ∨ L.length<x)) := by
    obtain ⟨w,d,rfl⟩ := l.image m
    change Dom q w at d
    generalize eq : (relocate (copyOp W q) (cutLo q) e L).f w=x
    change sh (cutLo q) e (act q w)=x at eq
    by_cases lt : w<cutLo q
    · rcases lt_trichotomy (act q w) (cutLo q) with small|tie|jump
      · obtain ⟨_,lt'⟩ := external vq small d le_rfl
        rw [sh,if_pos small] at eq;omega
      · rw [sh,if_neg (by omega)] at eq;omega
      have := past vq d jump
      have := one _ d lt jump
      rw [sh,if_neg (by omega)] at eq;omega
    rw [(act_ren vq hi).shift _ (by omega),sh,if_neg (by omega)] at eq;omega
  have jump : cutLo q<act q (src z) := by
    by_contra! tie
    have eq : src u=cutLo q+e := by omega
    have kind : ¬(hd u=cutLo q+e ∨ hd u<3) := fun k=>fl.simple (by omega) eq k g
    have hu : 3≤hd u := by omega
    have vu := rowAt_last g.six.1
    have hs := hd_src vu
    have hh := images _ (head_mem vu)
    rw [src,if_neg (by omega)] at eq hs
    have bu := cuts vu
    have up := images (cutHi u) (end_mem (by omega) (by have := vu.step_fits;omega))
    obtain ⟨y,m,sy,_⟩ := orig
    let y' := mapRow (sh (cutLo q) e) y
    have my : y'∈Y.drop (cutLo u-1) := by
      obtain ⟨A,rfl⟩ := pre
      rw [eq,List.drop_append_of_le_length (by omega),i.tailEq]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_mem_take m))
    have capy : fromEnd y'.1 2<cutHi u := by
      have ca := span_cap f.pre (by omega) m
      have own := Five.drop_addr f.pre (List.mem_of_mem_take m)
      change fromEnd (y.1.map _) 2<_
      rw [(shift_ren (show 3≤cutLo q by omega) e).last,sh,if_neg (by omega)];omega
    have hit : src z∈y'.1 := List.mem_map.mpr
      ⟨src y,src_mem (row_mem f.pre (sub_span m)).choose_spec,by rw [sy,sh,if_pos (by omega)]⟩
    exact g.blocked hu my capy hit (by omega) (by omega)
      (fun m=>by have := images _ m;omega)
  have last := past vq dom jump
  have same := one _ dom (by omega) jump
  exact ⟨j,e,L,D,z,Y,u,one,by omega,by omega,i,a,path,l,by omega,orig,h,by omega,same,
    fun x m=>by have := images x m;omega,fl,g⟩

#print axioms inner
end LogicUnity.Lanes.AstraA8.Transform
