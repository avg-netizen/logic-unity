import LogicUnity.CrossRepo.DotRankD2VirtualTwoColumns

/-! A native excess ribbon over a dependent singleton source
reads its actual even pair/close alias without any assumption
that the older marked history is independently rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawCompletionPrefix RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

theorem excess_even_read {l o:Site} {B C:List ℕ} {i p:ℕ} {H W:Pat} {r:Row×ℕ}
    (sz:B.length=C.length) (hi:o.h=i+1) (pi:H.length+1=i)
    (pn:(H++[r]++W).length+1=p) (i3:3≤ i)
    (even:suitable r.1=false)
    (supp:∀ u∈r.1,u≤ i+1 ∧ (u<l.h ∨ u∈columnNames l B ∨ i≤u))
    (v:Valid (H++[r]++W++[columns (columnNames l B) (columnNames o C) i [] p]))
    (stable:Stable (H++[r]++W)):
    let Z:=H++[r]++W
    let t:=columns (columnNames l B) (columnNames o C) i [] p
    let g:=CapMap t
    Raw.case (Z++[t])=.M ∧ M (Z++[t])=some (Z++[mapRow g r]) ∧
      (columnNames l B).map g=columnNames o C ∧
      g i=p ∧ Tail i g ∧ ∀ u,u<l.h→g u=u := by
  intro Z t g
  have len:(columnNames l B).length=(columnNames o C).length:=by simp [columnNames,sz]
  have lo:cutLo t=i:=columns_cutLo _ _ _ _ _ len
  have high:cutHi t=i+1:=by
    change cutHi (columns (columnNames l B) (columnNames o C) i [] p)=i+1
    rw [columns_cutHi _ _ _ _ _ len (by simp [columnNames])]
    change o.h=i+1
    exact hi
  have hdEq:LogicUnity.Lanes.AstraA8.hd t=l.h:=by
    rw [show t=columns (columnNames l B) (columnNames o C) i [] p from rfl,
      columns_head _ _ _ _ _ (by simp [columnNames])]
    rfl
  have table:AdmittedBody t [r]:=by
    intro s hs u hu
    obtain rfl:=List.mem_singleton.mp hs
    obtain ⟨b,lo'|named|aff⟩:=supp u hu
    · exact ⟨by rwa [high],.inl (hdEq.symm ▸ lo')⟩
    · refine ⟨by rwa [high],.inr (.inl ?_)⟩
      change u∈(columns (columnNames l B) (columnNames o C) i [] p).1
      simp [columns,named]
    · exact ⟨by rwa [high],.inr (.inr (lo.symm ▸ aff))⟩
  have pre:H++[r]<+:Z:=List.prefix_append ..
  have cp:=actual_table_copy pre (lo.trans pi.symm)
    (by rw [high];simp only [List.length_singleton];omega) (by omega) table v
  have wide:7≤t.1.length:=by
    rw [show t=columns (columnNames l B) (columnNames o C) i [] p from rfl,
      columns_width _ _ _ _ _ len]
    simp [columnNames]
    omega
  have z2:2≤Z.length:=by change 2≤(H++[r]++W).length;simp;omega
  have ca:=cap_M_case z2 wide cp
  have row:=rowAt_last v
  have img:(columnNames l B).map g=columnNames o C:=
    columns_image _ _ _ _ _ len row.increasing
  have gp:g i=p:=by
    change CapMap t i=p
    rw [←lo,(table_tail row).1]
    exact pn
  have tail:Tail i g:=lo ▸ (table_tail row).2
  have fixed:∀ u,u<l.h→g u=u:=by
    intro u hu
    change CapMap t u=u
    rw [CapMap,if_pos (hdEq.symm ▸ hu)]
  rw [show tr g [r]=[mapRow g r] from rfl] at cp
  have su:suitable (mapRow g r).1=false:=by simpa [mapRow,suitable] using even
  have ma:M (Z++[t])=some (Z++[mapRow g r]):=by
    rw [M_attach v stable cp]
    change some (Z++Packets.attach (plan Z t) Z.length [mapRow g r])=_
    simp [Packets.attach,su,Packets.faces,later_zero]
  exact ⟨ca,ma,img,gp,tail,fixed⟩

#print axioms excess_even_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
