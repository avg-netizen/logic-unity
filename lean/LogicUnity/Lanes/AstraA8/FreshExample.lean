import LogicUnity.Lanes.AstraA8.FixedDisagreement

/-! A fresh interval can occur inside a single ranked history. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {o : Op} {B C : Pat} {t : R}

theorem prefix_link (v : Test o (B++[t]++C)) (ext : src t≤o.H.length) (a : A (o.out B)) :
    Link o (B++[t]++C) t (o.out B) (mapRow o.f t) := by
  have sub : o.H++B++[t]<+:o.H++(B++[t]++C) := ⟨C,by simp [List.append_assoc]⟩
  have baseH := v.left.trans ((List.prefix_append o.H B).trans (List.prefix_append _ [t]))
  obtain ⟨s,c,r,path⟩ := below_rank v.valid v.clean v.ranked (.pre .self sub baseH)
  have pre : o.out B++[mapRow o.f t]<+:o.out (B++[t]++C) :=
    ⟨C.map (mapRow o.f),by simp [Op.out]⟩
  have baseK := v.right.trans (List.prefix_append o.K (B.map (mapRow o.f)))
  have b := baseK.trans (List.prefix_append _ [mapRow o.f t])
  have k := v.target.prefix b pre
  refine ⟨by simp,ext,B,t,rfl,rfl,rfl,fun _ m=>v.supported _
    (List.mem_append_left _ m),path,s,c,r,rfl,rfl,?_,v.ren.head _,
    k.prefix baseK (List.prefix_append ..),k,clean_pre v.pure pre,.pre .self pre b,a⟩
  exact v.ren.src t (v.supported t (by simp) _ (head_mem (rowAt_last s)))

namespace FreshExample

def start := base++[nodeRow 0 3,nodeRow 0 4]
def stop : R := ([3,5,6],1)
def front := start++[stop,nodeRow 0 6]
def one : R := ([3,6,7,8],1)
def two : R := ([5,7,8,9],1)
def three : R := ([3,5,7,8,9,10],3)
def old := front++[one,two]
def K := old++[three]
def ten : R := ([3,7,10,11],1)
def eleven : R := ([5,10,11,12],1)
def W := K++[ten,eleven]
def q : R := ([6,7,10,11],1)
def r : R := ([3,5,10,11,12,13],3)
def u : R := ([11,12,13],1)

def move (x : ℕ) := if x=3 then 6 else if x=6 then 7 else sh 7 3 x
def initial : Op := ⟨front,K,fun x=>x≤3 ∨ 6≤x,move,fun V=>V=[one]⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem ranked : Ranked K ∧ Ranked W := by
  obtain ⟨_,a⟩ := colored_ranked (P:=old) (by decide)
  have b : Ranked (old++[([5,7,9,10],1)]) := ⟨_,.del (by decide) a⟩
  obtain ⟨_,b'⟩ := b
  have c : Ranked (old++[([8,9,10],1)]) :=
    ⟨_,.trans (q:=old++[([5,7,9,10],1)]) (by decide) (by decide) b'⟩
  obtain ⟨_,c'⟩ := c
  have d : Ranked (old++[([8,9,10],1),nodeRow 0 10]) := ⟨_,.succ (by decide) c'⟩
  obtain ⟨_,d'⟩ := d
  have e : Ranked K :=
    ⟨_,.trans (q:=old++[([8,9,10],1),nodeRow 0 10]) (by decide) (by decide) d'⟩
  obtain ⟨ee,e'⟩ := e
  have f : Ranked (K++[ten]) := ⟨_,.del (by decide) e'⟩
  obtain ⟨_,f'⟩ := f
  exact ⟨⟨ee,e'⟩,⟨_,.del (by decide) f'⟩⟩

theorem first_test : Test initial [one] := by
  have vk : Valid K := valid_iff_syntax.mpr (by decide)
  have ak := (ranked_iff_acc vk).mp ranked.1
  have v : Valid (front++[one]) := valid_iff_syntax.mpr (by decide)
  refine ⟨?_,⟨_,rfl⟩,⟨_,rfl⟩,ak,rfl,?_,v,by decide,
    (ranked_iff_acc v).mp (colored_ranked (by decide)),valid_iff_syntax.mpr (by decide),by decide⟩
  · change Ren 6 9 (fun x=>x≤3 ∨ 6≤x) move
    refine ⟨by decide,by decide,fun _ _=>by omega,?_,fun _ _=>by omega,?_,?_⟩
    · intro x l;unfold move sh;split_ifs <;> omega
    · intro x l;unfold move sh;split_ifs <;> omega
    intro x y hx hy lt
    unfold move sh
    split_ifs <;> omega
  rintro t m
  simp only [List.mem_singleton] at m
  subst t
  change ∀ x∈[3,6,7,8], x≤3 ∨ 6≤x
  decide

theorem fresh_inside :
    Six (W++[u]) ∧ Raw.case (W++[u])=.M ∧ Ranked (W++[u]).dropLast ∧
    ∃ x a b y : Checked, Switch a x ∧ Switch b a ∧ Switch y b ∧ FreshCut y x ∧
      x.op.K=K ∧ a.op.K=K ∧ b.op.K=W ∧ y.op.K=W ∧ K<+:W ∧
      x.arg=[one] ∧ y.arg=[eleven] ∧ x.op.K.length=9 ∧ y.op.H.length=10 ∧
      b.output≠W++[u] ∧ ¬b.output<+:W ∧ ¬y.output<+:W := by
  have v := first_test
  have s : Six (K++[q]) := ⟨v.target,v.pure,by unfold Width;decide⟩
  have k : Valid K := valid_iff_syntax.mpr (by decide)
  have ak := (ranked_iff_acc k).mp ranked.1
  have w : Valid W := valid_iff_syntax.mpr (by decide)
  have aw := (ranked_iff_acc w).mp ranked.2
  obtain ⟨va,ga⟩ := copy_test k s.1 s.2.1 ak (by decide) (fits_of_copy s.1 (by decide) (by decide))
  have sa : Six (W++[r]) := six_step s ga
  obtain ⟨vb,gb⟩ := copy_test w sa.1 sa.2.1 aw (by decide) (fits_of_copy sa.1 (by decide) (by decide))
  have sb := six_step sa gb
  have sy : Six (W++[u]) := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  obtain ⟨vy,gy⟩ := copy_test w sy.1 sy.2.1 aw (by decide) (fits_of_copy sy.1 (by decide) (by decide))
  let x : Checked := ⟨_,_,v,s⟩
  let a : Checked := ⟨_,_,va,sa⟩
  let b : Checked := ⟨_,_,vb,sb⟩
  let y : Checked := ⟨_,_,vy,six_step sy gy⟩
  have lx : Link x.op x.arg one K q := LowReturn.last_link
    (o:=initial) (B:=[]) (t:=one) v (by decide) ak
  have la : Link a.op a.arg three W r := LowReturn.last_link
    (o:=copyOp K q) (B:=[one,two]) (t:=three) va (by decide) aw
  have lb : Link b.op b.arg stop W u := prefix_link
    (o:=copyOp W r) (B:=[]) (t:=stop) (C:=[nodeRow 0 6,one,two,three]) vb (by decide) aw
  have ksub : K<+:W := ⟨_,rfl⟩
  have xa : x.input<+:a.input := ⟨[two,three],rfl⟩
  have sw1 : Switch a x := Checked.crop_switch lx (by decide) va ga (List.prefix_refl _)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ xa
  have sw2 : Switch b a := Checked.crop_switch la (by decide) vb gb ksub
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (List.prefix_refl _)
  have sw3 : Switch y b := Checked.crop_switch lb (by decide) vy gy (List.prefix_refl _)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ksub
  have ex : Exposed x := by
    refine ⟨⟨one,by change one∈[one];simp,lx.2.1,?_⟩,?_⟩
    · change ¬LowSource 7 6 4;unfold LowSource;decide
    intro p _ _ _
    refine ⟨one,lx.1,lx.2.1,?_⟩
    change ¬SmallExit p 7 6 4
    unfold SmallExit LowSource;omega
  have ey : Exposed y := by
    have m : eleven∈y.arg := by change eleven∈[eleven];simp
    have e : src eleven≤y.op.H.length := by change 10≤10;decide
    refine ⟨⟨eleven,m,e,?_⟩,?_⟩
    · change ¬LowSource 10 5 4;unfold LowSource;decide
    intro p _ _ _
    refine ⟨eleven,m,e,?_⟩
    change ¬SmallExit p 10 5 4
    unfold SmallExit LowSource;omega
  have d : TransGen Switch y x := .head sw3 (.head sw2 (.single sw1))
  have gr : Growth y x := ⟨d,xa,List.prefix_refl _,ksub,⟨[one,two,three,ten],rfl⟩,
    xa.trans ksub,le_rfl⟩
  refine ⟨sy,by decide,by rw [List.dropLast_concat];exact ranked.2,
    x,a,b,y,sw1,sw2,sw3,⟨gr,ex,ey,⟨[ten],rfl⟩,by change 9<10;decide⟩,
    rfl,rfl,rfl,rfl,ksub,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · intro h;have t : 16=12 := congrArg List.length h;omega
  · intro h;have t : 16≤11 := h.length_le;omega
  intro h;have t : 12≤11 := h.length_le;omega

end FreshExample
#print axioms prefix_link
#print axioms FreshExample.ranked
#print axioms FreshExample.first_test
#print axioms FreshExample.fresh_inside
end LogicUnity.Lanes.AstraA8.Transform
