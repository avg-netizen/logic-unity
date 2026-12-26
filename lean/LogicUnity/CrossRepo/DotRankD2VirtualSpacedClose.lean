import LogicUnity.CrossRepo.DotRankD2VirtualTwoColumns

/-! A repeated odd close retains its old pair address. It is not
the canonical adjacent close2, but the same two-aim copy law
works across every retained intervening interval. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open Packets Band
open RawCompletionPrefix

def spacedClose (b c a n : ℕ) : Row×ℕ := ([b,c,a,n,n+1],2)
def spacedMove (b c a n x : ℕ) : ℕ :=
  if x<b then x else if x< c then a else n+x-c

theorem spaced_entry {b c a n x : ℕ} (bc:b< c) (ca:c<a) (bound:x≤a)
    (fit:x≤b∨c≤x) :
    apEntry (spacedClose b c a n).1 2 x=some (spacedMove b c a n x) := by
  change (if a<x then none else if x<b then some x else if x< c then
    (if x∈[b,c,a,n,n+1] then some ([b,c,a,n,n+1].getD ([b,c,a,n,n+1].idxOf x+2) 0)
      else none) else some (n+x-c))=_
  rw [if_neg (by omega)]
  rcases fit with low|high
  · rcases eq_or_lt_of_le low with eq|lt
    · subst x
      simp [spacedMove,bc]
    · simp [spacedMove,lt]
  · simp [spacedMove,show ¬x<b by omega,show ¬x< c by omega]

private theorem spaced_quiet (f : ℕ→(Row×ℕ)→Row) (i:ℕ) (B:Pat)
    (h:∀ m w,B[m]?=some w→suitable w.1=true→f (i+m) w=[]):
    Packets.attach f i B=B := by
  induction B generalizing i with
  | nil=>rfl
  | cons a B ih=>
    have r:=ih (i+1) (fun m w e su=>by rw [show i+1+m=i+(m+1) by omega];exact h (m+1) w e su)
    by_cases su:suitable a.1=true
    · have e:=h 0 a rfl su
      rw [Nat.add_zero] at e
      simp [Packets.attach,su,e,Packets.faces,later_zero,r]
    · simp [Packets.attach,su,Packets.faces,later_zero,r]

/-- The exact repeated-close law holds for ANY retained interval,
not just the neighboring pair and not just a repeated singleton.
The copied body is arbitrary Clear, including mixed step widths. -/
theorem spaced_plain {H B W:Pat} {b c a n:ℕ} (hc:H.length+1=c)
    (bc:b< c) (ca:c<a) (c3:3≤ c) (ha:c+B.length=a)
    (hn:a+W.length=n) (an:a<n)
    (fit:Clear b c B) (v:Valid (H++B++W++[spacedClose b c a n]))
    (st:Stable (H++B++W)):
    let Z:=H++B++W
    Raw.case (Z++[spacedClose b c a n])=.M ∧
      M (Z++[spacedClose b c a n])=some (Z++tr (spacedMove b c a n) B) := by
  intro Z
  have zn:Z.length+1=n:=by simp [Z,List.length_append];omega
  have vp:Valid (Z++[spacedClose b c a n]):=v
  have pre:H++B<+:Z++[spacedClose b c a n]:=
    (List.prefix_append ..).trans (List.prefix_append ..)
  have vz:Valid (H++B):=vp.prefix (List.prefix_of_prefix_length_le vp.starts pre
    (by change 2≤(H++B).length;simp [List.length_append];omega)) pre
  have bd:=RawReplicaSweep.valid_suffix_bounds vz (U:=H) (B:=B) rfl hc
  rw [ha] at bd
  let g:=spacedMove b c a n
  have mapok:optMap (fun r:Row×ℕ=>(ap r.1 (spacedClose b c a n).1 2).map (fun s=>(s,r.2))) B=
      some (B.map (mapRow g)):=by
    apply optMap_eq_map
    intro r hr
    rw [ap_of_entries (g:=g) (by change ¬(5<4∨c=0);omega)
      (fun x hx=>spaced_entry bc ca (bd r hr x hx) ((fit r hr).1 x hx))]
    rfl
  have cp:copied (Z++[spacedClose b c a n])=some (Z++B.map (mapRow g)):=by
    simpa only [Z,spacedClose] using
      copied_block (pre:=H) (blk:=B) (mid:=W) (t:=[b,c,a,n,n+1]) (l:=2)
        (by simp) hc (by change B.length=a-c;omega)
        (by change H.length+B.length+W.length≠1;omega) mapok
  constructor
  · unfold Raw.case
    rw [if_neg (by simp;omega),cp,if_neg (by simp),spacedClose,kind_concat (by omega)]
    simp <;> omega
  have rest:Packets.attach (plan Z (spacedClose b c a n)) Z.length (B.map (mapRow g))=B.map (mapRow g):=by
    apply spaced_quiet
    intro m w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mr:=List.mem_of_getElem? er
    have ml:m<B.length:=(List.getElem?_eq_some_iff.mp er).1
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have at':Z.getD (c-1+m) ([],0)=r:=by
      change (H++B++W).getD (c-1+m) ([],0)=r
      rw [List.getD_append _ _ _ _ (by simp;omega),List.getD_append_right _ _ _ _ (by omega),
        show c-1+m-H.length=m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    have cl:cutLo (spacedClose b c a n)=c:=rfl
    simp only [plan,cl,Nat.add_sub_cancel_left,at']
    exact if_neg (fun h=>by have :=(fit r mr).2 sr;exact (not_lt_of_ge this) h.2)
  rw [M_attach vp st cp,rest]
  rfl

#print axioms spaced_entry
#print axioms spaced_plain
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
