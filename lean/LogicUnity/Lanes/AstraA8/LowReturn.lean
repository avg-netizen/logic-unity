import LogicUnity.Lanes.AstraA8.ContextCut

/-! An actual pair of M calls with a low second exit.  It is ranked.
The example tests only the structural premises of the inner step. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}


theorem flex_of_suppliers (s : Six W) (a : A W) (lo : 3≤p) (le : p≤W.length)
    (safe : ∀ y∈W.drop (p-1), src y<p → ¬Bad Six (src y) (hd y)) : Flex p W := by
  intro d Y i six ay
  let H := W.take (p-1)
  let K := Y.take (p+d-1)
  let V := W.drop (p-1)
  have len := i.len
  have h : H.length=p-1 := by unfold H;rw [List.length_take];omega
  have k : K.length=p+d-1 := by unfold K;rw [List.length_take];omega
  have b : base<+:H := List.prefix_of_prefix_length_le s.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have b' : base<+:K := List.prefix_of_prefix_length_le six.1.starts (List.take_prefix ..)
    (by change 2≤K.length;omega)
  have F : Ren H.length K.length (fun _=>True) (sh p d) := by
    rw [h,k,show p+d-1=p-1+d by omega]
    exact shift_ren lo _
  have before : H++V=W := List.take_append_drop ..
  have after : K++V.map (mapRow (sh p d))=Y := by
    unfold K V;rw [←i.tailEq,List.take_append_drop]
  rw [←after]
  apply attach (E:=fun x z=>∃ y∈V,src y=x ∧ hd y=z ∧ x<p) six_closed F b b' ay _
    (by rw [before];exact s.1) (by rw [before];exact s.2.1) (by rwa [before])
    ⟨fun _ _ _ _=>trivial,fun y m l=>⟨y,m,rfl,rfl,by omega⟩⟩
    (by rw [after];exact six.1) (by rw [after];exact six.2.1) (by rwa [after])
  rintro _ _ ⟨y,m,rfl,rfl,lt⟩
  have := hd_src (row_mem s.1 (List.mem_of_mem_drop m)).choose_spec
  rw [sh,if_pos lt,sh,if_pos (by omega)]
  exact safe _ m lt

namespace LowReturn

def donor : R := ([3,4,6,7,8,9],3)
def old := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,nodeRow 0 7,donor,nodeRow 0 9]
def prefix10 := old++[nodeRow 3 10]
def first : R := ([4,6,9,10,11,12],3)
def middle := prefix10++[nodeRow 0 11,nodeRow 0 12]
def second : R := ([3,10,11,12,13,14],3)
def lastRow := nodeRow 12 13

set_option maxRecDepth 6000 in
theorem low_exit :
    Six (prefix10++[first]) ∧ Ranked (prefix10++[first]) ∧
    rawStep (prefix10++[first]) 0=some (middle++[second]) ∧
    rawStep (middle++[second]) 0=some (middle++[lastRow]) ∧
    Six (middle++[second]) ∧ Earlier 4 ∧ 3≤hd second ∧ hd second≤4 ∧
    second.1.length=6 ∧ 4<cutLo second ∧ Flex (cutLo second) middle ∧
    cutHi second≤src lastRow ∧ src lastRow≤middle.length ∧ hd lastRow=0 ∧
    Raw.case (middle++[lastRow])=.limit ∧ Flex (src lastRow) middle := by
  have a : Ranked old := colored_ranked (by decide)
  have b : Ranked prefix10 :=
    limit_three (valid_iff_syntax.mpr (by decide)) (valid_iff_syntax.mpr (by decide))
      (by decide) a
  obtain ⟨_,h⟩ := b
  have b' : Ranked (prefix10++[nodeRow 0 11]) := ⟨_,.succ (by decide) h⟩
  obtain ⟨_,h'⟩ := b'
  have rank : Ranked middle := ⟨_,.succ (by decide) h'⟩
  have s : Six middle := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have acc := (ranked_iff_acc s.1).mp rank
  have fl (p : ℕ) (lo : 10≤p) (up : p≤12) : Flex p middle := by
    apply flex_of_suppliers s acc (by omega) (by change p≤12;omega)
    intro y m _
    have sub : middle.drop (p-1) ⊆ middle.drop 9 :=
      (List.drop_suffix_drop_left middle (by omega)).subset
    exact earlier_four _ ((show ∀ y∈middle.drop 9, src y<4 by decide) _ (sub m)) _
  have last : Six (middle++[lastRow]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have endRank : Ranked (middle++[lastRow]) := by
    apply (ranked_iff_acc last.1).mpr
    by_contra no
    exact (fl 12 (by decide) le_rfl).simple (q:=lastRow) (by decide) rfl (.inr (by decide))
      ⟨s.1,last,acc,no⟩
  obtain ⟨_,z⟩ := endRank
  have midRank : Ranked (middle++[second]) := ⟨_,.trans (q:=middle++[lastRow]) (by decide) (by decide) z⟩
  obtain ⟨_,z'⟩ := midRank
  exact ⟨⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩,
    ⟨_,.trans (q:=middle++[second]) (by decide) (by decide) z'⟩,by decide,by decide,
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩,
    earlier_four,by decide,by decide,by decide,by decide,fl 10 le_rfl (by decide),
    by decide,by decide,by decide,by decide,fl 12 (by decide) le_rfl⟩

theorem last_link (v : Test o (B++[t])) (ext : src t≤o.H.length) (a : A (o.out B)) :
    Link o (B++[t]) t (o.out B) (mapRow o.f t) := by
  have x := v.valid
  have g := v.clean
  have rank := v.ranked
  rw [←List.append_assoc] at x g rank
  have after : o.out (B++[t])=o.out B++[mapRow o.f t] := by simp [Op.out]
  have y := v.target
  have z := v.pure
  rw [after] at y z
  exact ⟨by simp,ext,B,t,rfl,rfl,rfl,v.supported,by rw [List.append_assoc];exact .refl _,
    x,g,rank,rfl,rfl,v.ren.src t (v.supported t (by simp) _ (head_mem (rowAt_last x))),
    v.ren.head _,y.prefix (v.right.trans (List.prefix_append ..)) (List.prefix_append ..),
    y,z,by rw [after];exact .self,a⟩

set_option maxRecDepth 6000 in
theorem literal_links :
    let o := copyOp prefix10 first
    let a := copyOp middle second
    Test o (spanRows prefix10 first) ∧ Link o (spanRows prefix10 first) donor middle second ∧
    o.K.length<cutHi second ∧ Test a (spanRows middle second) ∧
    Link a (spanRows middle second) (nodeRow 3 10) middle lastRow ∧
    OnlyLate second (src lastRow) ∧ act second (src (nodeRow 3 10))=src lastRow ∧
    hd lastRow=0 := by
  intro o a
  obtain ⟨s,r,go,_,m,_⟩ := low_exit
  have top := (ranked_iff_acc s.1).mp r
  have mid : A (middle++[second]) := top.inv ⟨0,go⟩
  have ap := acc_pre s.1 s.2.1 top (show base<+:prefix10 from ⟨_,rfl⟩) (List.prefix_append ..)
  have am := acc_pre m.1 m.2.1 mid (show base<+:middle from ⟨_,rfl⟩) (List.prefix_append ..)
  have vt := (copy_test (valid_iff_syntax.mpr (by decide)) s.1 s.2.1 ap (by decide)
    (fits_of_copy s.1 (by decide) (by decide))).1
  have va := (copy_test (valid_iff_syntax.mpr (by decide)) m.1 m.2.1 am (by decide)
    (fits_of_copy m.1 (by decide) (by decide))).1
  refine ⟨vt,?_,by change 10<11;decide,va,?_,only_three (a:=3) (c:=10) (d:=11) (e:=12) (n:=13) (by decide) (by decide) (by decide)
    (by decide),by decide,by decide⟩
  · exact last_link (o:=copyOp prefix10 first) (B:=[nodeRow 0 6,nodeRow 0 7]) (t:=donor)
      vt (by decide) am
  exact last_link (o:=copyOp middle second) (B:=[]) (t:=nodeRow 3 10) va (by decide) am

#print axioms last_link
#print axioms literal_links
#print axioms flex_of_suppliers
#print axioms low_exit
end LowReturn
end LogicUnity.Lanes.AstraA8.Transform
