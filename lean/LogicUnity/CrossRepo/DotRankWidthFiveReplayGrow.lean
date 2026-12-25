import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlan

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame
open private skip from LogicUnity.Lanes.AstraA7.Packets
private theorem quiet2 (f : ℕ → R → Row) (i : ℕ) (B : Pat) (h : ∀ m w, B[m]? = some w → suitable w.1 = true → f (i+m) w = []) :
    attach f i B = B := by
  induction B generalizing i with
  | nil => rfl
  | cons a B ih =>
    have r := ih (i+1) (fun m w e s => by rw [show i+1+m = i+(m+1) by omega]; exact h (m+1) w e s)
    by_cases s : suitable a.1 = true
    · have e := h 0 a rfl s
      rw [Nat.add_zero] at e
      simp [attach,s,e,faces,later_zero,r]
    · simp [attach,s,faces,later_zero,r]

/-- The arbitrary-aim second-floor call. Replaces the last
row by a root packet with TWO additional aims, followed by
every old unit reindexed. The tail may contain arbitrary
suitable rows satisfying RowsFit, not just selected units. -/
theorem close2_grow {H W:Pat} {N:Row} {b c j a:ℕ}
    (hc:H.length+1=c) (len:N.length=j+2) (lo:∀ x∈N,x<b) (bc:b<c) (c3:3≤c)
    (fit:RowsFit b c (c+j+1) W) (ha:c+(j+1+W.length)=a)
    (v:Valid (H++block N b c j 0++W++[pair b c a,close2 b c a]))
    (st:Stable (H++block N b c j 0++W++[pair b c a])) :
    let Z:=H++block N b c j 0++W++[pair b c a]
    Raw.case (Z++[close2 b c a])=.M ∧
      M (Z++[close2 b c a])=some
        (Z++(block (N++[b,c]) a (a+1) (j+2) 0++W.map (mapRow (raise2 b c (c+j+1) a)))) := by
  intro Z
  let Z0:=H++block N b c j 0
  let Y:=Z0++W
  have zz:Z=Y++[pair b c a]:=rfl
  have yz:Y.length+1=a:=by simp [Y,Z0,List.length_append];omega
  have zlen:Z.length=a:=by rw [zz];simp;omega
  have z0:Z0.length+1=c+j+1:=by simp [Z0,List.length_append];omega
  have v':Valid (Z++[close2 b c a]):=by simpa [Z,List.append_assoc] using v
  have vz:Valid Z:=by
    have := v'.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at this
  have cp:=close2_copy hc lo bc c3 fit ha v
  change copied (Z++[close2 b c a])=some (Z++(block N a (a+1) j 0++W.map (mapRow (move2 b c a)))) at cp
  have cp':copied (Z++[close2 b c a])=
     some (Z++(evens N a (a+1) j++cap N a (a+1) j::W.map (mapRow (move2 b c a)))):=by
    rw [show block N a (a+1) j 0=evens N a (a+1) j++[cap N a (a+1) j] by simp [block,pairs],List.append_assoc] at cp
    simpa only [Z,List.append_assoc,List.singleton_append] using cp
  constructor
  · unfold Raw.case
    rw [if_neg (by simp;omega),cp',if_neg (by simp)]
    rw [close2,kind_concat (by omega)]
    simp <;> omega
  have el:(evens N a (a+1) j).length=j:=by simp [evens]
  have P:plan Z (close2 b c a) (Z.length+j) (cap N a (a+1) j)=[c,b]:=
    close2_cap_plan hc len bc c3 ha vz st
  have rest:attach (plan Z (close2 b c a)) (Z.length+j+1) (W.map (mapRow (move2 b c a)))=
      W.map (mapRow (move2 b c a)):=by
    apply quiet2
    intro m w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mem:=List.mem_of_getElem? er
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have ml:m<W.length:=(List.getElem?_eq_some_iff.mp er).1
    have cl:cutLo (close2 b c a)=c:=rfl
    have at':Z.getD (c-1+(j+1+m)) ([],0)=r:=by
      rw [zz,List.getD_append _ _ _ _ (by simp [Y];omega),show Y=Z0++W from rfl,
        List.getD_append_right _ _ _ _ (by omega),show c-1+(j+1+m)-Z0.length=m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    have hi: c+j+1≤gapHi r:=(fit r mem).2 sr
    simp only [plan,cl,show Z.length+j+1+m-Z.length=j+1+m by omega,at']
    exact if_neg (fun h=>by have : gapHi r<c:=h.2;omega)
  rw [M_attach v' st cp',skip _ _ (inert_even len a (a+1)),attach,if_pos (awake len a (a+1)),el,P,rest]
  have bump2:(W.map (mapRow (move2 b c a))).map (laterRow (Z.length+j+1) 2)=
    W.map (mapRow (raise2 b c (c+j+1) a)):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,laterRow,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply,bump,move2,raise2]
    rcases (fit r hr).1 x hx with h|h|h <;> split_ifs <;> omega
  simp only [List.length_cons,List.length_nil] at *
  rw [bump2,show Z.length+j+1=a+1+j by omega]
  change some (Z++(evens N a (a+1) j++(faces (cap N a (a+1) j) (a+1+j) [c,b]++W.map (mapRow (raise2 b c (c+j+1) a)))))=_
  rw [←List.append_assoc (evens N a (a+1) j),close2_extend len bc]

#print axioms close2_grow
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
