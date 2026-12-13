import LogicUnity.CrossRepo.RawThreePairFirst
import LogicUnity.Lanes.AstraA8.WideTransport

namespace LogicUnity.CrossRepo.RawThreePairFirst
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawMacroLeaves RawCallOrder RawTransientClosure
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
theorem relay_ap {u v w h b d i : ℕ} (hu : u<h) (hv : v<h) (hw : w<h)
    (hb : h<b) (bp : 0<b) :
    ap [u,v,w,h,b,b+1] [h,b,b+1,d,i,i+1] 3 = some [u,v,w,d,i,i+1] := by
  unfold ap
  have ne : ¬ (([h,b,b+1,d,i,i+1] : Row).length < 3+2 ∨
      fromEnd [h,b,b+1,d,i,i+1] (3+2)=0) := by change ¬ (6<5 ∨ b=0); omega
  rw [if_neg ne]
  have stop : ¬b+1<h := by omega
  have noB : ¬b<h := by omega
  have eu : ¬b+1<u := by omega
  have ev : ¬b+1<v := by omega
  have ew : ¬b+1<w := by omega
  have s : i+b-b=i := by omega
  have s' : i+(b+1)-b=i+1 := by omega
  simp [optMap,apEntry,fromEnd,List.getD,hu,hv,hw,hb,stop,noB,eu,ev,ew,s,s']
#print axioms relay_ap
def relay (h b d i : ℕ) : Row×ℕ := ([h,b,b+1,d,i,i+1],3)
def loan (u v w h b : ℕ) : Row×ℕ := ([u,v,w,h,b,b+1],3)
def result (u v w d i : ℕ) : Row×ℕ := ([u,v,w,d,i,i+1],3)
theorem relay_copied {P : Pat} {u v w h b d : ℕ}
    (len : 2≤P.length) (small : b≤P.length) (key : P[b-1]?=some (loan u v w h b))
    (hu : u<h) (hv : v<h) (hw : w<h) (hb : h<b) :
    copied (P++[relay h b d (P.length+1)])=some (P++[result u v w d (P.length+1)]) := by
  let i := P.length+1
  let R := [h,b,b+1,d,i,i+1]
  change copied (P++[(R,3)])=some (P++[result u v w d i])
  have dom : 0<b := by omega
  rw [copied_concat (by omega)]
  unfold copiedWith
  change (if 6<5 ∨ b<1 then none else
    (optMap (fun r : Row×ℕ => (ap r.1 R 3).map (fun y=>(y,r.2)))
      (((P++[(R,3)]).drop (b-1)).take (b+1-b))).map ((P++[(R,3)]).dropLast++·)) = _
  rw [if_neg (by omega),show b+1-b=1 by omega,List.dropLast_concat,List.take_one,List.head?_drop,
    List.getElem?_append_left (by omega),key]
  have p := relay_ap (i:=i) (d:=d) hu hv hw hb dom
  change ap [u,v,w,h,b,b+1] R 3 = some [u,v,w,d,i,i+1] at p
  simp [optMap,loan,result,p]
#print axioms relay_copied


theorem relay_M {P : Pat} {u v w h b d : ℕ}
    (valid : Valid (P++[relay h b d (P.length+1)])) (st : Stable P)
    (small : b≤P.length) (key : P[b-1]?=some (loan u v w h b))
    (hu : u<h) (hv : v<h) (hw : w<h) (hb : h<b) (high : 3≤h) :
    Raw.case (P++[relay h b d (P.length+1)])=.M ∧
    M (P++[relay h b d (P.length+1)])=some (P++[result u v w d (P.length+1)]) := by
  have len : 2≤P.length := by
    omega
  have cp := relay_copied (d:=d) len small key hu hv hw hb
  have run := (Wide.finish_copy valid cp).1
  have fin := Wide.finish_block (copied_valid valid cp) st
  change Wide.finish (P++[result u v w d (P.length+1)]) =
    P++Wide.sweep (P++[result u v w d (P.length+1)]) (P.length+1)
      [result u v w d (P.length+1)] [] at fin
  have eq : Wide.finish (P++[result u v w d (P.length+1)]) =
      P++[result u v w d (P.length+1)] := by
    rw [fin]
    simp [Wide.sweep,Wide.place,result,suitable]
  refine ⟨?_,by rwa [eq] at run⟩
  unfold Raw.case
  rw [if_neg (by simp;omega),cp,if_neg (by simp)]
  unfold relay
  rw [kind_concat (by omega)]
  simp [show h≠0 by omega]

theorem expanded_length (n : ℕ) : (expanded n).length=25+n := by
  simp [expanded,copies_len,show spine25.length=25 from rfl]

theorem expanded_snoc (n : ℕ) :
    expanded (n+1)=expanded n++[relay 21 23 25 ((expanded n).length+1)] := by
  rw [expanded_length]
  simp only [expanded,RawTransientClosure.copies,List.append_assoc,List.map_singleton,List.length_singleton,one_mul]
  simp [stripe,relay,mapRow,sh,show 26+n=25+n+1 by omega,show 27+n=25+n+1+1 by omega]

def relayEnd (n : ℕ) : Pat := expanded n++[nodeRow 25 ((expanded n).length+1)]

/-- This relay uses the fixed donor spine only. The new pointer d may
be anywhere allowed by validity of the caller. -/
theorem relay_over_spine {P : Pat} {d : ℕ} (pre : spine25<+:P) (dpos : 0<d)
    (v : Valid (P++[relay 21 23 d (P.length+1)])) (st : Stable P) :
    mChain 3 (P++[relay 21 23 d (P.length+1)])=some (P++[nodeRow d (P.length+1)]) := by
  let i := P.length+1
  change mChain 3 (P++[relay 21 23 d i])=some (P++[nodeRow d i])
  have l : 25≤P.length := pre.length_le
  have keyA : P[23-1]?=some (loan 15 17 18 21 23) := by
    obtain ⟨T,rfl⟩ := pre
    rw [List.getElem?_append_left (by decide : 23-1<spine25.length)]
    decide
  have keyB : P[17-1]?=some (loan 9 12 13 15 17) := by
    obtain ⟨T,rfl⟩ := pre
    rw [List.getElem?_append_left (by decide : 17-1<spine25.length)]
    decide
  have keyC : P[12-1]?=some (loan 0 1 2 9 12) := by
    obtain ⟨T,rfl⟩ := pre
    rw [List.getElem?_append_left (by decide : 12-1<spine25.length)]
    decide
  obtain ⟨a,atA⟩ := relay_M v st (by omega) keyA (by decide) (by decide) (by decide) (by decide) (by decide)
  change M (P++[relay 21 23 d i])=some (P++[relay 15 17 d i]) at atA
  have vb := M_valid v atA
  obtain ⟨b,atB⟩ := relay_M vb st (by omega) keyB (by decide) (by decide) (by decide) (by decide) (by decide)
  change M (P++[relay 15 17 d i])=some (P++[relay 9 12 d i]) at atB
  have vc := M_valid vb atB
  obtain ⟨c,atC⟩ := relay_M vc st (by omega) keyC (by decide) (by decide) (by decide) (by decide) (by decide)
  change M (P++[relay 9 12 d i])=some (P++[result 0 1 2 d i]) at atC
  have out : result 0 1 2 d i=nodeRow d i := by simp [result,nodeRow,dpos.ne']
  rw [out] at atC
  change Raw.case (P++[relay 21 23 d i])=.M at a
  change Raw.case (P++[relay 15 17 d i])=.M at b
  change Raw.case (P++[relay 9 12 d i])=.M at c
  simp only [mChain,a,b,c,if_true,atA,atB,atC,Option.bind_some]

theorem three_relays {n : ℕ} (v : Valid (expanded (n+1))) (s : Stable (expanded (n+1))) :
    mChain 3 (expanded (n+1))=some (relayEnd n) := by
  rw [expanded_snoc] at v s ⊢
  exact relay_over_spine (List.prefix_append ..) (by decide) v (stable_prefix v s (List.prefix_append ..))

theorem first_limit_stable : Stable firstLimit := stable_of_local (by decide)

theorem three_rank_iff_relay_ends :
    Ranked (Stages.startTape 3) ↔ ∀ m, Ranked (relayEnd (2^(m+1)-1)) := by
  rw [three_rank_iff_all_stripes]
  apply forall_congr'
  intro m
  have e := first_child m
  have v := raw_call_valid first_limit_valid e
  have s := raw_stable first_limit_valid first_limit_stable ⟨m,e⟩
  have pos : 1≤2^(m+1) := Nat.one_le_two_pow
  have x : 2^(m+1)-1+1=2^(m+1) := by omega
  have path : mChain 3 (expanded (2^(m+1)))=some (relayEnd (2^(m+1)-1)) :=
    by simpa only [x] using (three_relays (n:=2^(m+1)-1) (x.symm ▸ v) (x.symm ▸ s))
  exact ⟨fun ⟨r,p⟩=>⟨r,(rank_mChain path).mp p⟩,fun ⟨r,p⟩=>⟨r,(rank_mChain path).mpr p⟩⟩

#print axioms relay_M
#print axioms expanded_snoc
#print axioms relay_over_spine
#print axioms three_relays
#print axioms first_limit_stable
#print axioms three_rank_iff_relay_ends
end LogicUnity.CrossRepo.RawThreePairFirst

