import LogicUnity.Lanes.AstraA8.Closure

/-! A tied return cannot be a wide failure. In particular the old
supplier in a pair return forces a jump beyond its whole old history. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ}

theorem past (u : RowAt i r) {x : ℕ} (d : Dom r x) (jump : cutLo r<act r x) :
    cutHi r≤act r x := by
  have b := cuts u
  by_cases lt : x<cutLo r
  · obtain ⟨y,e⟩ := d lt
    rw [act_eq u e] at jump ⊢
    unfold apEntry at e
    erw [if_neg (show ¬cutHi r<x by omega)] at e
    by_cases low : x<hd r
    · erw [if_pos low] at e
      have := Option.some.inj e;omega
    erw [if_neg low,if_pos lt] at e
    split at e
    · have f := u.step_fits
      let j := r.1.idxOf x+r.2
      have eq : r.1.getD j 0=y := Option.some.inj e
      have len : j<r.1.length := by
        by_contra! le
        simp [List.getD,List.getElem?_eq_none le] at eq
        omega
      rw [List.getD_eq_getElem _ _ len] at eq
      have l : r.1.length-(r.2+2)<r.1.length := by omega
      have h : r.1.length-(r.2+1)<r.1.length := by omega
      rw [cutLo,fromEnd,List.getD_eq_getElem _ _ l,←eq] at jump
      rw [cutHi,fromEnd,List.getD_eq_getElem _ _ h,←eq]
      have ge : r.1.length-(r.2+1)≤j := by
        by_contra! sm
        rcases (show j≤r.1.length-(r.2+2) by omega).eq_or_lt with a|a
        · exact jump.ne (by congr 1;omega)
        exact (List.pairwise_iff_getElem.mp u.increasing _ _ len l a).asymm jump
      rcases ge.eq_or_lt with a|a
      · exact le_of_eq (by congr 1)
      exact (List.pairwise_iff_getElem.mp u.increasing _ _ h len a).le
    · contradiction
  rw [act,if_neg lt,u.own];omega

/-- Extension of stopped to arbitrary width. The old interval ends
before any image strictly above the tied source. -/
theorem stopped_any {Qrow : R} (v : Valid (W++[r])) (h : 3≤hd r)
    (vw : Valid W) (m : t∈spanRows W r) (l : src t<cutLo r)
    (same : act r (src t)=cutLo r)
    (s : OnRows (Dom r) (B++[Qrow]))
    (w : Valid (W++B.map (mapRow (act r))++[mapRow (act r) Qrow]))
    (eq : cutLo (mapRow (act r) Qrow)=cutLo r)
    (ok : Fits (mapRow (act r) Qrow)
      (spanRows (W++B.map (mapRow (act r))) (mapRow (act r) Qrow))) :
    hd (mapRow (act r) Qrow)=cutLo r := by
  let q := mapRow (act r) Qrow
  have u := rowAt_last v
  have uq := rowAt_last w
  have b := cuts u
  have F := act_ren u h
  have hc : 3≤cutLo r := h.trans (head_le_cut u.increasing u.step_fits)
  have gap : ∀ x∈q.1,x<cutLo r → x<hd r := by
    intro x mx low
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
    obtain ⟨e,lt⟩ := external u low (s _ (by simp) _ ma) le_rfl
    omega
  have bound : cutHi r≤cutHi q := by
    have gt : cutLo r<cutHi q := eq ▸ (cuts uq).1
    have mq : cutHi q∈q.1 := end_mem (by omega) (by have := uq.step_fits;change q.2+2≤q.1.length at this;omega)
    obtain ⟨x,mx,e⟩ := List.mem_map.mp mq
    rw [←e] at gt ⊢
    exact past u (s _ (by simp) _ mx) gt
  have appears : t∈spanRows (W++B.map (mapRow (act r))) q := by
    have subset : spanRows W r <+: spanRows (W++B.map (mapRow (act r))) q := by
      change cutLo q=cutLo r at eq
      rw [spanRows,spanRows,eq,List.drop_append_of_le_length (by omega)]
      apply List.prefix_of_prefix_length_le
        ((List.take_prefix ..).trans (List.prefix_append ..)) (List.take_prefix ..)
      simp only [List.length_take,List.length_append,List.length_drop];omega
    exact subset.subset m
  obtain ⟨j,ut⟩ := row_mem vw (sub_span m)
  have lo : hd r≤src t := by
    by_contra! k
    have e := act_eq u (x:=src t) (y:=src t) (by
      unfold apEntry;erw [if_neg (show ¬cutHi r<src t by omega),if_pos k])
    omega
  have le : hd q≤cutLo r := (show hd q≤cutLo q from head_le_cut uq.increasing uq.step_fits).trans_eq eq
  by_contra ne
  change hd q≠cutLo r at ne
  have j := gap _ (head_mem uq) (by omega)
  obtain ⟨z,e⟩ := ok t appears _ (src_mem ut)
  change apEntry q.1 q.2 (src t)=some z at e
  have bq : cutLo q<cutHi q := (cuts uq).1
  change cutLo q=cutLo r at eq
  unfold apEntry at e
  erw [if_neg (show ¬cutHi q<src t by omega),if_neg (show ¬src t<hd q by omega),
    if_pos (show src t<cutLo q by omega),if_neg (show src t∉q.1 from fun m=>(gap _ m l).not_ge lo)] at e
  contradiction

def Beyond (Z : Pat) (r : R) :=
  ∃ t W q, Link (copyOp Z r) (spanRows Z r) t W q ∧
    cutHi r≤src q ∧ Failure W q

theorem Failure.beyond (f : Failure Z r) (early : Earlier (src r)) :
    Beyond Z r := by
  obtain ⟨hi,_,_⟩ := f.wide early
  have sr : src r=cutLo r := if_neg (by omega)
  rw [sr] at early
  obtain ⟨test,d,no⟩ := f.copy hi
  obtain ⟨t,W,q,link,bad⟩ := failed_link test d no
  refine ⟨t,W,q,link,?_,bad⟩
  obtain ⟨_,se,_,_⟩ := link.data
  obtain ⟨m,low,B,z,_,_,_,sup,_,_,_,_,rfl,rfl,_⟩ := link
  have u := rowAt_last f.six.1
  have b := cuts u
  change src t≤(Z.take (cutLo r-1)).length at low
  rw [List.length_take] at low
  have h := hi.trans (show hd r≤cutLo r from head_le_cut u.increasing u.step_fits)
  have lt : src t<cutLo r := by omega
  obtain ⟨_,ut⟩ := row_mem f.pre (sub_span m)
  have dom : Dom r (src t) := test.supported t m _ (src_mem ut)
  change src (mapRow (act r) z)=act r (src t) at se
  change cutHi r≤src (mapRow (act r) z)
  rw [se]
  apply past u dom
  by_contra! le
  have eq : src (mapRow (act r) z)=cutLo r := by
    by_contra! ne
    exact early _ (by change src (mapRow (act r) z)<cutLo r;omega) _ bad.bad
  obtain ⟨hi',sm,_⟩ := bad.wide (by change Earlier (src (mapRow (act r) z));rwa [eq])
  change hd (mapRow (act r) z)<src (mapRow (act r) z) at sm
  have cl := eq
  change 3≤hd (mapRow (act r) z) at hi'
  rw [src,if_neg (not_lt.mpr hi')] at cl
  have stuck := stopped_any f.six.1 hi f.pre m lt (se.symm.trans eq) sup
    bad.six.1 cl (bad_fit bad.six.1 bad.pre bad.start bad.fail hi')
  omega

#print axioms past
#print axioms stopped_any
#print axioms Failure.beyond
end LogicUnity.Lanes.AstraA8.Transform
