import LogicUnity.CrossRepo.WideWarmLastArchive
import LogicUnity.CrossRepo.WideWarmBottom

/-! A warm head need not keep its parent exactly three places
past its second column. A later copy can move the parent
while leaving the entire old three-column head fixed. -/
namespace LogicUnity.CrossRepo.WideRenewedWarm

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideWarmRibbon
open LogicUnity.CrossRepo.WideWarmRun WideHeadCompletion WideHeadEven WideHeadOdd
open LogicUnity.CrossRepo.WideCleanupMiddle WideWarmBottom WideWarmTall WideWarmEven
open LogicUnity.CrossRepo.WideNormalizationTrace

def hook (u v p a : ℕ) : Row×ℕ := transferRequest u v 2 p a

def warmAt (u v p a k : ℕ) : Pat :=
  [hook u v p a]++ribbonHead [u,v,v+1] [v+2] p (a+1)++
    tape_head u v p a (a+1) (a+4) k++pair_head u v p a (a+1) (a+4+3*k)

theorem warm_special (u v a k : ℕ) : warm u v a k=warmAt u v (v+3) a k := rfl

theorem warmAt_length (u v p a k : ℕ) : (warmAt u v p a k).length=3*k+6 := by
  simp [warmAt,ribbonHead_length,tape_head_length,pair_length]
  omega

theorem warmAt_map {f : ℕ → ℕ} {u v p a u' v' p' a' k : ℕ}
    (fu : f u=u') (fv : f v=v') (fv1 : f (v+1)=v'+1) (fv2 : f (v+2)=v'+2)
    (fp : f p=p') (aff : ∀ i≤3*k+6, f (a+i)=a'+i) :
    (warmAt u v p a k).map (mapRow f)=warmAt u' v' p' a' k := by
  have af (i : ℕ) (h : i≤3*k+5) : f (a+1+i)=a'+1+i := by
    simpa only [Nat.add_assoc] using aff (1+i) (by omega)
  have a0 : f a=a' := by simpa only [Nat.add_zero] using aff 0 (by omega)
  have a1 := aff 1 (by omega)
  have mh : mapRow f (hook u v p a)=hook u' v' p' a' := by
    simp [hook,transferRequest,mapRow,fu,fv,fv2,fp,a0,a1]
  have rib : (ribbonHead [u,v,v+1] [v+2] p (a+1)).map (mapRow f)=
      ribbonHead [u',v',v'+1] [v'+2] p' (a'+1) := by
    rw [ribbonHead_map (c':=a'+1) (fun i hi=> af i (by simp at hi; omega)),fp]
    simp [fu,fv,fv1,fv2]
  have tab : (tape_head u v p a (a+1) (a+4) k).map (mapRow f)=
      tape_head u' v' p' a' (a'+1) (a'+4) k := by
    rw [tape_head_map (j':=a'+4) (fun i hi=>by
      simpa only [Nat.add_assoc] using aff (4+i) (by omega)),fu,fv,fp,a0,a1]
  have pair : (pair_head u v p a (a+1) (a+4+3*k)).map (mapRow f)=
      pair_head u' v' p' a' (a'+1) (a'+4+3*k) := by
    rw [pair_head_map (j':=a'+4+3*k) (fun i hi=>by
      simpa only [Nat.add_assoc] using aff (4+3*k+i) (by omega)),fu,fv,fp,a0,a1]
  simp only [warmAt,List.map_append,List.map_cons,List.map_nil,mh,rib,tab,pair]

theorem warmAt_shift (u v p a k floor d : ℕ) (uv : u<v)
    (headBefore : v+2<floor) (floorBefore : floor≤p) (ownerBefore : p≤a) :
    (warmAt u v p a k).map (mapRow (sh floor d))=
      warmAt u v (p+d) (a+d) k := by
  apply warmAt_map
  · simp [sh,show u<floor by omega]
  · simp [sh,show v<floor by omega]
  · simp [sh,show v+1<floor by omega]
  · simp [sh,headBefore]
  · simp [sh,not_lt.mpr floorBefore]
  · intro i _
    simp [sh,show ¬a+i<floor by omega]
    omega

/-- The special bottom copy actually pulls the newest warm
archive into its new owner window. Older names are reheaded,
but the three-row moving tape is not synthesized anew. -/
theorem warmAt_bottom_map (u v b a c r k : ℕ) (e : Bool)
    (uv : u<v) (vr : v+3<r) (atEnd : e=false → a=b+1)
    (ordered : (tall u v (botSpine v b e) a c (parityPad e)).Pairwise (·<·)) :
    let f := relocate u v (botSpine v b e) a c (parityPad e)
    (warm u v r k).map (mapRow f)=warmAt a c (c+3) (c+3+r-(v+3)) k := by
  let w := botSpine v b e
  let pad := parityPad e
  let f := relocate u v w a c pad
  obtain ⟨rd,_,own⟩ := bottom_cuts u v b a c e atEnd
  obtain ⟨fu,fv,fv1,fv2⟩ := bottom_images e ordered
  have band (x : ℕ) (hx : v+3≤x) : f x=c+3+x-(v+3) := by
    change (if x<u then x else if x<fromEnd (tall u v w a c pad) (step w+2) then _
        else fromEnd (tall u v w a c pad) 2+x-fromEnd (tall u v w a c pad) (step w+2))=_
    rw [if_neg (by omega : ¬x<u),rd,if_neg (by omega : ¬x<v+3),own]
  rw [warm_special]
  apply warmAt_map fu fv fv1 fv2
  · change f (v+3)=c+3
    rw [band _ le_rfl]
    omega
  · intro i _
    change f (r+i)=c+3+r-(v+3)+i
    rw [band _ (by omega)]
    omega

/-- The warm induction works from the renewed parent provided
its one literal earlier predecessor has survived the copy. -/
def initialAt (P : Pat) (u v p a k : ℕ) (atP : P.length+1=a)
    (uv : u<v) (vp : v+2<p) (pa : p<a) (st : Stable P)
    (pred : completionPredecessor P p=v+2) : HeadSite k where
  u := u
  v := v
  head_increases := uv
  preRows := P++[hook u v p a]
  spine := [v+2]
  parent := p
  seam := a
  start := a+1
  start_at := by simp [atP]
  parent_large := by omega
  parent_before := pa
  seam_before := by omega
  older := by simpa using vp
  nonempty := by simp
  small := by simpa using vp
  stable := stable_even_suffix st (by simp [hook,transferRequest,suitable])
  pred := by
    rw [predecessor_append _ _ (by omega)]
    exact pred

theorem initialAt_pattern (P : Pat) (u v p a k : ℕ) (atP : P.length+1=a)
    (uv : u<v) (vp : v+2<p) (pa : p<a) (st : Stable P)
    (pred : completionPredecessor P p=v+2) :
    (initialAt P u v p a k atP uv vp pa st pred).pattern=P++warmAt u v p a k := by
  simp only [initialAt,HeadSite.pattern,HeadSite.cut,WideHeadEven.cutY,WideHeadEven.readY,
    WideHeadEven.endY,List.length_singleton,warmAt,pair_head,List.append_assoc]
  rw [show a+1+1+2=a+4 by omega]
  rfl

theorem renewed_replay (P : Pat) (u v p a k : ℕ) (atP : P.length+1=a)
    (uv : u<v) (vp : v+2<p) (pa : p<a) (st : Stable P)
    (pred : completionPredecessor P p=v+2) :
    ∃ C : HeadSite k,C.spine=[v+2] ∧ C.parent=p ∧
      Replay (2*k+1) (P++warmAt u v p a k) (C.final k) := by
  let C := initialAt P u v p a k atP uv vp pa st pred
  exact ⟨C,rfl,rfl,(initialAt_pattern P u v p a k atP uv vp pa st pred) ▸ C.run k⟩

end LogicUnity.CrossRepo.WideRenewedWarm

#print axioms LogicUnity.CrossRepo.WideRenewedWarm.warmAt_bottom_map
#print axioms LogicUnity.CrossRepo.WideRenewedWarm.renewed_replay
