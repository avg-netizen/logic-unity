import LogicUnity.CrossRepo.WideNativeX
import LogicUnity.CrossRepo.WideRenewalReplay
import LogicUnity.CrossRepo.WideArchiveFrame

/-! After the native X countdown, the ordinary cold
opening makes a batch of unchanged native bodies.
Their terminal request rereads the second root and
all complete words, not the final incomplete pair. -/
namespace LogicUnity.CrossRepo.WideNativeColdCopy

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideReadChart WideNativeRequest WideNativeCopy WideNativeTail WideNativeX
open LogicUnity.CrossRepo.WideArchiveStore WideArchiveFrame WideXDrain WideMixedLimit
open LogicUnity.CrossRepo.WideCompletionWord WideHeadHistory WideNormalizationTrace WideArchive
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def nativeAt (u v a x : ℕ) : ℕ :=
  if x=0 then u else if x=1 then v else if x=2 then v+1 else a+x-3

def bodyAt (u v a n : ℕ) : Pat :=
  ([nodeRow 0 3,nodeRow 0 4]++body n).map (mapRow (nativeAt u v a))

theorem initial_body {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    imageBody C N=bodyAt C.anchor C.site (C.site+2) N.index := rfl

theorem nativeAt_shift {u v a d x : ℕ} (uv : u<v) (va : v+1<a) :
    sh a d (nativeAt u v a x)=nativeAt u v (a+d) x := by
  unfold nativeAt
  split_ifs <;> unfold sh <;> split_ifs <;> omega

theorem bodyAt_shift {u v a : ℕ} (uv : u<v) (va : v+1<a) (d n : ℕ) :
    (bodyAt u v a n).map (mapRow (sh a d))=bodyAt u v (a+d) n := by
  unfold bodyAt
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [mapRow,Function.comp_apply,List.map_map,Prod.mk.injEq,and_true]
  exact List.map_congr_left (fun _ _=>nativeAt_shift uv va)

theorem bodyAt_length (u v a n : ℕ) : (bodyAt u v a n).length=3*n+4 := by
  simp [bodyAt,body,repeatWord_length]

theorem drain_bodyAt {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (k : ℕ), F.window=bodyAt u v F.owner k →
      ∀ x : Choices n,(xDrain n F x).window=bodyAt u v (xDrain n F x).owner k
  | 0,_,_,e,_ => e
  | n+1,F,k,e,x => by
    apply drain_bodyAt n (F.next x.1) k _ x.2
    change F.window.map (mapRow (sh F.owner (F.shiftBy x.1)))=_
    rw [e,bodyAt_shift F.head_order F.owner_lo]
    rfl

def nativeOuter {u v : ℕ} (F : XFrame u v 0) (m : ℕ) : XFrame u v 0 :=
  XFrame.atCopy F (2^(m+1)-1)

theorem outer_shape {u v : ℕ} (F : XFrame u v 0) (m : ℕ) :
    E F.pattern (m+1)=some (nativeOuter F m).prefixRows := by
  let q := 2^(m+1)-1
  have k : q+1=2^(m+1) := by dsimp [q]; have := Nat.two_pow_pos (m+1); omega
  have e := WideRenewalReplay.XFrame.copy_all F (m+1)
  rw [←k,XFrame.at_copy_snoc] at e
  simpa [q,nativeOuter,XFrame.band,xRows,XFrame.prefixRows] using e

theorem outer_bodyAt {u v : ℕ} (F : XFrame u v 0) (k m : ℕ)
    (e : F.window=bodyAt u v F.owner k) :
    (nativeOuter F m).window=bodyAt u v (nativeOuter F m).owner k := by
  change F.window.map (mapRow (sh F.owner (F.layout.width*(2^(m+1)-1))))=_
  rw [e,bodyAt_shift F.head_order F.owner_lo]
  rfl

def transfer (v a n : ℕ) : Row×ℕ := ([v+1,a,a+1,a+2+3*n,a+3+3*n,a+4+3*n],2)

def front (u v a n : ℕ) : Pat := ([nodeRow 0 3,nodeRow 0 4]++repeatWord n).map (mapRow (nativeAt u v a))

theorem bodyAt_split (u v a n : ℕ) :
    bodyAt u v a n=(front u v a n++[mapRow (nativeAt u v a) (nodeRow 4 (5+3*n))])++
      [transfer v a n] := by
  unfold bodyAt front body transfer
  simp only [←List.append_assoc,List.map_append,List.map_cons,List.map_nil]
  have f (x : ℕ) (hx : 3 ≤ x) : nativeAt u v a x=a+x-3 := by
    simp [nativeAt,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]
  simp only [mapRow,List.map_cons,List.map_nil,f 3 (by decide),f 4 (by decide),
    f (5+3*n) (by omega),f (6+3*n) (by omega),f (7+3*n) (by omega)]
  have low : nativeAt u v a 2=v+1 := by simp [nativeAt]
  simp [low,Nat.add_assoc]
  congr 2 <;> omega

theorem transfer_source {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    (⟨F.owner+1,([nodeRow 0 4]++repeatWord n).map (mapRow (nativeAt u v F.owner))⟩ :
      Slice).Present (F.prefixRows.dropLast) := by
  let r := mapRow (nativeAt u v F.owner) (nodeRow 0 3)
  let U := F.older++[r]
  let R := ([nodeRow 0 4]++repeatWord n).map (mapRow (nativeAt u v F.owner))
  let tail := mapRow (nativeAt u v F.owner) (nodeRow 4 (5+3*n))
  have pos : U.length+1=F.owner+1 := by
    simp [U]
    have := F.owner_at
    omega
  refine ⟨U,[tail],pos,?_⟩
  rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
  simp [front,U,R,tail,r,List.append_assoc]

end LogicUnity.CrossRepo.WideNativeColdCopy

#print axioms LogicUnity.CrossRepo.WideNativeColdCopy.outer_shape
#print axioms LogicUnity.CrossRepo.WideNativeColdCopy.transfer_source
