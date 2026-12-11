import LogicUnity.Lanes.AstraA6.BlockAmplification

/-! A one-row copy commutes with arbitrary insertion at a gap,
provided the old copy interval does not end across that gap. -/
namespace LogicUnity.Lanes.AstraA6.GapCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

private theorem strict_sh (h d : ℕ) : StrictMono (sh h d) := by
  intro x y xy
  unfold sh
  split_ifs <;> omega

private theorem getD_sh {h d : ℕ} (hp : 0<h) (t : Row) (k : ℕ) :
    (t.map (sh h d)).getD k 0 = sh h d (t.getD k 0) := by
  have z : sh h d 0 = 0 := by simp [sh,hp]
  conv_lhs => rw [←z]
  rw [List.getD_map]

theorem fromEnd_sh {h d : ℕ} (hp : 0<h) (t : Row) (k : ℕ) :
    fromEnd (t.map (sh h d)) k = sh h d (fromEnd t k) := by
  simp only [fromEnd,List.length_map,getD_sh hp]

private theorem idxOf_sh (h d x : ℕ) (t : Row) :
    (t.map (sh h d)).idxOf (sh h d x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a=x
    · subst a; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ e,List.idxOf_cons_ne _ ((strict_sh h d).injective.ne e),ih]

/-- At a singleton window with high destination, the affine branch
adds the same displacement whether or not the intervening gap is filled. -/
theorem apEntry_gap {h d : ℕ} (hp : 0<h) {t : Row} {l : ℕ}
    (endHigh : h≤fromEnd t 2)
    (adj : fromEnd t (l+1)=fromEnd t (l+2)+1)
    (noCross : fromEnd t (l+2)+1≠h) (x : ℕ) :
    apEntry (t.map (sh h d)) l (sh h d x) = (apEntry t l x).map (sh h d) := by
  let f := sh h d
  have mono := strict_sh h d
  have head : (t.map f).headD 0=f (t.headD 0) := by
    cases t <;> simp [f,sh,hp]
  have mem : f x∈t.map f ↔ x∈t := List.mem_map_of_injective mono.injective
  unfold apEntry
  change (if fromEnd (t.map f) (l+1)<f x then none else
    if f x<(t.map f).headD 0 then some (f x) else
    if f x<fromEnd (t.map f) (l+2) then
      (if f x∈t.map f then some ((t.map f).getD ((t.map f).idxOf (f x)+l) 0) else none)
    else some (fromEnd (t.map f) 2+f x-fromEnd (t.map f) (l+2)))=_
  have cmp (a b : ℕ) : sh h d a < sh h d b ↔ a<b := mono.lt_iff_lt
  simp only [f,fromEnd_sh hp,head,cmp,mem]
  split_ifs with h₁ h₂ h₃ h₄
  all_goals try rfl
  · rw [idxOf_sh,getD_sh hp]
    rfl
  · simp only [Option.map_some,Option.some.injEq]
    dsimp [f,sh]
    split_ifs <;> omega

theorem ap_gap {h d : ℕ} (hp : 0<h) {t : Row} {l : ℕ}
    (len : l+2≤t.length) (lo : 0<fromEnd t (l+2))
    (endHigh : h≤fromEnd t 2) (adj : fromEnd t (l+1)=fromEnd t (l+2)+1)
    (noCross : fromEnd t (l+2)+1≠h) (s : Row) :
    ap (s.map (sh h d)) (t.map (sh h d)) l=(ap s t l).map (List.map (sh h d)) := by
  have p : 0<sh h d (fromEnd t (l+2)) := by unfold sh; split <;> omega
  simp only [ap,List.length_map,fromEnd_sh hp,if_neg (by omega : ¬(t.length<l+2 ∨ sh h d (fromEnd t (l+2))=0)),
    if_neg (by omega : ¬(t.length<l+2 ∨ fromEnd t (l+2)=0))]
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,optMap,apEntry_gap hp endHigh adj noCross,ih]
    cases apEntry t l x <;> cases optMap (apEntry t l) xs <;> rfl

private theorem copied_one {P : Pat} {t s : Row} {l a : ℕ}
    (len : l+2≤t.length) (ne : P.length≠1)
    (ha : 0<a) (inP : a≤P.length)
    (lo : fromEnd t (l+2)=a) (hi : fromEnd t (l+1)=a+1)
    (hs : ap (P.getD (a-1) ([],0)).1 t l=some s) :
    copied (P++[(t,l)])=some (P++[(s,(P.getD (a-1) ([],0)).2)]) := by
  have ix : a-1<P.length := by omega
  let pre := P.take (a-1)
  let mid := P.drop ((a-1)+1)
  let r := P[a-1]
  have frame : pre++[r]++mid=P := by
    calc
      pre++[r]++mid = pre++P.drop (a-1) := by
        simp only [pre,mid,r,List.append_assoc,List.singleton_append]
        congr 1
        exact (List.drop_eq_getElem_cons ix).symm
      _ = P := List.take_append_drop _ _
  have prelen : pre.length+1=a := by
    simp only [pre,List.length_take,min_eq_left ix.le]; omega
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s,r.2))) [r]
      = some [(s,r.2)] := by
    rw [List.getD_eq_getElem _ _ ix] at hs
    simp [optMap,r,hs]
  have hne : pre.length+([r]:Pat).length+mid.length≠1 := by
    simpa only [←List.length_append,frame] using ne
  have W := copied_block (pre:=pre) (blk:=[r]) (mid:=mid)
    (blk':=[(s,r.2)]) len (prelen.trans lo.symm) (by rw [lo,hi]; simp) hne hmap
  simpa only [frame,r,List.getD_eq_getElem _ _ ix] using W

/-- A fixed prefix, a newly inserted band, then the shifted old suffix. -/
def frame (U D B : Pat) : Pat :=
  (U++D)++B.map (mapRow (sh (U.length+1) D.length))

theorem frame_append (U D B C : Pat) :
    frame U D (B++C)=frame U D B++C.map (mapRow (sh (U.length+1) D.length)) := by
  simp only [frame,List.map_append,List.append_assoc]

theorem frame_length (U D B : Pat) :
    (frame U D B).length=(U++B).length+D.length := by simp [frame]; omega

private theorem frame_get {U D B : Pat} {a : ℕ}
    (ha : 0<a)
    (low : a<U.length+1 → ∀ x∈((U++B).getD (a-1) ([],0)).1, x<U.length+1) :
    (frame U D B).getD (sh (U.length+1) D.length a-1) ([],0) =
      mapRow (sh (U.length+1) D.length) ((U++B).getD (a-1) ([],0)) := by
  by_cases cut : a<U.length+1
  · have row : (((U++B).getD (a-1) ([],0)).1.map (sh (U.length+1) D.length))=
        ((U++B).getD (a-1) ([],0)).1 := by
      conv_rhs => rw [←List.map_id ((U++B).getD (a-1) ([],0)).1]
      exact List.map_congr_left (fun x hx=> by simp [sh,low cut x hx])
    simp only [frame,sh,if_pos cut]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append U D _ _ (by omega),
      mapRow,row,List.getD_append U B _ _ (by omega)]
  · have rel : a+D.length-1-(U++D).length=a-1-U.length := by simp; omega
    simp only [frame,sh,if_neg cut]
    rw [List.getD_append_right _ _ _ _ (by simp; omega),rel,
      List.getD_append_right U B _ _ (by omega)]
    exact List.getD_map B ([],0) (mapRow (sh (U.length+1) D.length))

private theorem first_three_sh (h d : ℕ) (h3 : 3≤h) (t : Row) :
    (t.map (sh h d)).take 3=[0,1,2] ↔ t.take 3=[0,1,2] := by
  have xx (x j : ℕ) (hj : j<h) : sh h d x=j ↔ x=j := by
    have jj : sh h d j=j := if_pos hj
    conv_lhs => rw [←jj]
    exact (strict_sh h d).injective.eq_iff
  cases t with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      cases ys with
      | nil => simp
      | cons z zs =>
        change [sh h d x,sh h d y,sh h d z]=[0,1,2] ↔ [x,y,z]=[0,1,2]
        simp only [List.cons.injEq,and_true,xx _ 0 (by omega),xx _ 1 (by omega),xx _ 2 (by omega)]


/-- One raw transient step over a singleton window away from the split.
The output's local stability is supplied on the unshifted chart. -/
theorem move {U D B : Pat} {t s : Row} {l a : ℕ}
    (Ulen : 2≤U.length)
    (len : l+2≤t.length)
    (ha : 0<a) (inP : a≤(U++B).length)
    (lo : fromEnd t (l+2)=a) (hi : fromEnd t (l+1)=a+1)
    (high : U.length+1 ≤ fromEnd t 2) (off : a+1≠U.length+1)
    (low : a<U.length+1 → ∀ x∈((U++B).getD (a-1) ([],0)).1, x<U.length+1)
    (app : ap ((U++B).getD (a-1) ([],0)).1 t l=some s)
    (old : Raw.kind ((U++B)++[(t,l)])=.M)
    (ins : BlockAmplification.LocallyStable (U++D))
    (stable : BlockAmplification.LocallyStable ((U++B)++[(s,((U++B).getD (a-1) ([],0)).2)])) :
    let A := frame U D
    Raw.case (A (B++[(t,l)]))=.M ∧
      M (A (B++[(t,l)]))=some (A (B++[(s,((U++B).getD (a-1) ([],0)).2)])) := by
  let h := U.length+1
  let d := D.length
  let f := sh h d
  let L := frame U D B
  let r := (U++B).getD (a-1) ([],0)
  dsimp only
  have hp : 0<h := by dsimp [h]; omega
  have row : L.getD (f a-1) ([],0)=mapRow f r := frame_get ha low
  have app' : ap (L.getD (f a-1) ([],0)).1 (t.map f) l=some (s.map f) := by
    rw [row]
    change ap (r.1.map f) (t.map f) l=some (s.map f)
    rw [ap_gap hp len (lo.symm ▸ ha) high (by rw [lo,hi]) (lo.symm ▸ off),app]
    rfl
  have LL : L.length=(U++B).length+d := frame_length U D B
  have fpos : 0<f a := by dsimp [f,sh]; split <;> omega
  have fbound : f a≤L.length := by rw [LL]; dsimp [f,sh]; split <;> omega
  have lo' : fromEnd (t.map f) (l+2)=f a := by rw [fromEnd_sh hp,lo]
  have hi' : fromEnd (t.map f) (l+1)=f a+1 := by
    rw [fromEnd_sh hp,hi]
    dsimp [f,sh,h]; split_ifs <;> omega
  have cp := copied_one (P:=L) (a:=f a) (by simpa using len) (by rw [LL]; simp; omega)
    fpos fbound lo' hi' app'
  rw [row] at cp
  change copied (L++[(t.map f,l)])=some (L++[(s.map f,r.2)]) at cp
  simp only [frame_append,List.map_singleton,mapRow]
  change Raw.case (L++[(t.map f,l)])=.M ∧ M (L++[(t.map f,l)])=some (L++[(s.map f,r.2)])
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by rw [List.length_append,LL]; simp; omega),cp,if_neg (by simp),
      kind_concat (by rw [LL]; simp; omega)]
    rw [kind_concat (by simp; omega)] at old
    have eq : (t.map f).take 3=[0,1,2] ↔ t.take 3=[0,1,2] :=
      first_three_sh h d (by dsimp [h]; omega) t
    simpa only [List.length_map,eq] using old
  · apply M_of_triv cp
    have S : Stable (frame U D (B++[(s,r.2)])) := stable_of_local
      (BlockAmplification.certify_shift_append (U:=U) (D:=D) (B:=B++[(s,r.2)]) rfl ins
        (by simpa only [←List.append_assoc] using stable))
    rw [frame_append,List.map_singleton] at S
    change Stable (L++[(s.map f,r.2)]) at S
    intro z hz hsu
    simpa only [List.append_nil] using S [] z hz hsu

end LogicUnity.Lanes.AstraA6.GapCopy

#print axioms LogicUnity.Lanes.AstraA6.GapCopy.move
