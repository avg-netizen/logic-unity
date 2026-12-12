import LogicUnity.CrossRepo.WideRenewalReplay
import LogicUnity.CrossRepo.WideBareBandBuild

/-! The source obligations of the relocated bottom copy
hold on all actual reopened cold branches, in both parities. -/
namespace LogicUnity.CrossRepo.WideRenewedBottom

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmBottom WideWarmSweep WideWarmExit
open LogicUnity.CrossRepo.WideOffsetBottom WideRenewalCarry WideRenewalReplay
open LogicUnity.CrossRepo.WideXDrain WideXEndpoints WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmRibbon WidePackedWord WideArchiveMap WideHeadHistory
open LogicUnity.CrossRepo.WideWarmTall WideWarmEven
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

structure Returned {k : ℕ} (C : HeadSite k) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  older : C.v+2<a
  increasing : a<c
  atC : prefixRows.length+1=c
  stable : Stable prefixRows
  window : BottomWindow prefixRows a c
  retains : C.preRows<+:window.older
  width : window.window.length=C.seam-C.parent
  newU : ℕ
  newV : ℕ
  newDepth : ℕ
  packing : Packed window.older window.window newU newV a k newDepth
  band : Band window.older newU newV a
  aboveParent : C.parent<newU
  swept : Pat
  sweptAt : swept.length+1=newV
  stableSwept : Stable swept
  readOriginal : C.preRows<+:swept
  ribbon : window.older=swept++evens [C.u,C.v,C.v+1] [C.v+2,C.parent] newU newV

def Returned.exitPattern {k : ℕ} {C : HeadSite k} (T : Returned C) : Pat :=
  T.prefixRows++evens [C.u,C.v,C.v+1] [C.v+2] T.a T.c

theorem Opening.full_sweep {k r : ℕ} {C : HeadSite k} (O : Opening C)
    (eq : k=2*r) (lo : 0<C.u) :
    ∃ T : Returned C, T.packing.word=O.packed.word ∧ T.newDepth=O.depth+1 ∧
      Replay (3*r+2) (C.final k) T.exitPattern := by
  subst k
  have vp : C.v+2<C.parent := C.older _ (by rw [O.spine]; simp)
  obtain ⟨e,P,a,c,h,st,len,ac,pref,sweep⟩ := even_sweep_to_bottom r C
    (by rw [O.spine]; simp) (by simp [O.spine])
  have ends : e=false → a=C.seam+1 := fun j=>(h.1 j).trans O.start
  have past : e=true → C.seam+1<a := fun j=>O.start ▸ h.2 j
  obtain ⟨G,a',c',K,ea,ec,_,moved,_,olderEq,retain,stable,run⟩ := offset_bottom_pair
    P C.u C.v C.parent C.seam a c e O.source lo C.head_increases vp C.parent_before
    ends past ac len st (O.read.extend pref)
  have shape : bottom C e P a c=(P++evens [C.u,C.v,C.v+1] [C.v+2,C.parent] a c)++
      [WideWarmTall.tallRequest C.u C.v (headSpine C.v C.parent C.seam e) a c
        (WideWarmEven.parityPad e)] := by
    simp [bottom,bottomSpine,O.spine,O.start,headSpine]
  have pastSeam : C.seam<a := by
    cases e
    · rw [ends rfl]; omega
    · have := past rfl; omega
  let w := headSpine C.v C.parent C.seam e
  let pad := parityPad e
  let f := relocate C.u C.v w a c pad
  have order := WideOffsetBottom.ordered e C.head_increases vp C.parent_before ends past ac
  obtain ⟨rd,_,own⟩ := cuts C.u C.v C.parent C.seam a c e ends
  obtain ⟨fu,fv,fv1,fv2⟩ := images e order
  have lowFixed (x : ℕ) (hx : x<C.u) : f x=x := if_pos hx
  have high (i : ℕ) : f (C.parent+i)=a'+i := by
    change (if C.parent+i<C.u then _ else if C.parent+i<
      fromEnd (tall C.u C.v w a c pad) (step w+2) then _
      else fromEnd (tall C.u C.v w a c pad) 2+(C.parent+i)-
        fromEnd (tall C.u C.v w a c pad) (step w+2))=_
    rw [if_neg (by have := C.head_increases; omega : ¬C.parent+i<C.u),
      rd,if_neg (by omega : ¬C.parent+i<C.parent),own,ea]
    omega
  let hom : HeadMap f C.u C.v C.parent a c a' := ⟨lowFixed,fu,fv,fv1,fv2,high⟩
  have keep := pref.trans retain
  have oldHead : C.v+2<a := by have := C.parent_before; omega
  have nextHead : c+2<a' := by rw [ea]; omega
  have pairRead := olderEq.symm ▸ pair_at P C.u C.v a c C.parent len
  let newPack : Packed K.older K.window a c a' (2*r) (O.depth+1) :=
    (O.packed.rehead keep hom oldHead ac nextHead pairRead).withRows moved
  have beyond : C.parent<a := C.parent_before.trans pastSeam
  let B : Band K.older a c a' :=
    ea.symm ▸ (olderEq.symm ▸ band_seed P C.u C.v C.parent a c len C.head_increases vp beyond ac)
  let T : Returned C := {
    prefixRows := G
    a := a'
    c := c'
    older := by rw [ea]; have := C.parent_before; omega
    increasing := K.nonempty
    atC := by have hp := K.owner_at; have hs := K.start_at; rw [K.shape,List.length_append]; omega
    stable := stable
    window := K
    retains := keep
    width := by have h := K.start_at; have hp := C.parent_before; omega
    newU := a
    newV := c
    newDepth := O.depth+1
    packing := newPack
    band := B
    aboveParent := beyond
    swept := P
    sweptAt := len
    stableSwept := st
    readOriginal := pref
    ribbon := olderEq
  }
  exact ⟨T,rfl,rfl,sweep.append (shape.symm ▸ run)⟩

theorem Carried.reopen_through_bottom {u v : ℕ} {F : XFrame u v 0}
    (R : Carried F) (z : ℕ) :
    ∃ (r : ℕ) (C : HeadSite R.words) (T : Returned C),
      R.words=2*r ∧ C.u=R.lowU ∧ C.v=R.lowV ∧ F.older<+:T.window.older ∧
      T.window.window.length+3*R.words+6=F.window.length ∧
      T.packing.word=R.archiveWord ∧ T.newDepth=2 ∧ E F.pattern (z+1)=some C.pattern ∧ Replay (7*r+3) C.pattern T.exitPattern := by
  obtain ⟨r,par⟩ := R.evenWords
  obtain ⟨C,O,words,depth,eu,ev,pref,margin,es,first⟩ := Carried.reopen_with_source R z
  obtain ⟨T,tw,td,run⟩ := Opening.full_sweep O par (eu.symm ▸ R.positive)
  have steps := first.append run
  have stepCount : 2*R.words+1+(3*r+2)=7*r+3 := by omega
  have shortened : T.window.window.length+3*R.words+6=F.window.length := by
    rw [T.width,margin,R.tail,List.length_append,WideRenewedWarm.warmAt_length]
    omega
  exact ⟨r,C,T,par,eu,ev,pref.trans T.retains,shortened,tw.trans words,by rw [td,depth],es,stepCount ▸ steps⟩

theorem actual_cold_next_through_bottom (m l : ℕ) (x : Choices (2^(l+1)))
    (j : ℕ) (y : Choices (2^(j+1)-1)) (z : ℕ) :
    ∃ (k r : ℕ) (C : HeadSite k) (T : Returned C), k=2*r ∧
      E (coldNext m l x j y) (z+1)=some C.pattern ∧ Replay (7*r+3) C.pattern T.exitPattern := by
  obtain ⟨u,v,F,eq,⟨R⟩⟩ := actual_cold_carries m l x j y
  obtain ⟨r,C,T,par,_,_,_,_,_,_,e,run⟩ := Carried.reopen_through_bottom R z
  exact ⟨R.words,r,C,T,par,eq.symm ▸ e,run⟩

end LogicUnity.CrossRepo.WideRenewedBottom

#print axioms LogicUnity.CrossRepo.WideRenewedBottom.Opening.full_sweep
#print axioms LogicUnity.CrossRepo.WideRenewedBottom.Carried.reopen_through_bottom
#print axioms LogicUnity.CrossRepo.WideRenewedBottom.actual_cold_next_through_bottom
