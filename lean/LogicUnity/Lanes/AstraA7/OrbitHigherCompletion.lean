import LogicUnity.Lanes.AstraA7.OrbitHigherDonorRibbon

/-! Transport completion across a launch with any
finite collection of live old roles. Internal
predecessor edges move with their rows; the caller
must supply just the old external edges reached by
the copied suitable rows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {D U Z : Pat} {i p : ℕ} {f : ℕ→ℕ}

private theorem tail_pred_at {x : ℕ} (pin : U.length+1=i) (dst : Z.length+1=p)
    (pre : U++D <+:Z) (v : Valid Z) (tail : Tail i f) (dest : f i=p)
    (lo : i≤x) (up : x < i+D.length) :
    predecessor (Z++tr (f) D) (f x) =
      f (predecessor Z x) := by
  have xl : x-1 < (U++D).length := by simp only [List.length_append];omega
  have zd : x-1 < Z.length := xl.trans_le pre.length_le
  have src : U.length≤x-1 := by omega
  have targ : f x=p+(x-i) := by rw [tail.up _ lo,dest];have := tail.le;rw [dest] at this;omega
  have dst' : Z.length≤f x-1 := by omega
  have b1 : x-1-U.length < D.length := by omega
  have b2 : f x-1-Z.length < (tr f D).length := by rw [tr_len];omega
  have oldRow : Z[x-1]'zd=D[x-1-U.length]'b1 :=
    (pre.getElem xl).symm.trans (List.getElem_append_right src)
  have rb : 3≤D[x-1-U.length].1.length :=
    oldRow ▸ (v.rows (x-1) zd).nontrivial
  change predecessor (Z++tr f D) (f x) = f (predecessor Z x)
  unfold predecessor
  have bd : f x-1<(Z++tr f D).length := by rw [List.length_append,tr_len];omega
  rw [List.getD_eq_getElem _ _ bd,List.getD_eq_getElem _ _ zd,oldRow,
    List.getElem_append_right dst']
  change fromEnd ((tr f D)[f x-1-Z.length]).1 3 = f (fromEnd D[x-1-U.length].1 3)
  have e : f x-1-Z.length=x-1-U.length := by omega
  have eq : (tr f D)[f x-1-Z.length]=mapRow f D[x-1-U.length] := by
    change (D.map (mapRow f))[f x-1-Z.length]=_
    rw [List.getElem_map]
    apply congrArg (mapRow f)
    have fit : f x-1-Z.length<D.length := by omega
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem fit,←List.getElem?_eq_getElem b1,e]
  rw [eq]
  exact fromEnd_map f _ (by decide) rb

theorem higher_completion {r : R} {B : ℕ→Prop} (pin : U.length+1=i) (dst : Z.length+1=p)
    (pre : U++D<+:Z) (tail : Tail i f) (dest : f i=p) (oldPos : 3 ≤ i)
    (support : ∀ t∈D,∀ u∈t.1,B u) (mon : ∀ u v,B u → B v → u≤v → f u≤f v)
    (external : ∀ t∈D,suitable t.1=true → gapHi t < i →
      predecessor (Z++tr f D) (f (gapHi t))≤f (gapLo t))
    (v : Valid (Z++[r])) (s : Stable Z)
    (copy : copied (Z++[r])=some (Z++tr f D)) :
    M (Z++[r])=some (Z++tr f D) := by
  have vl : Valid Z := by simpa only [List.dropLast_concat] using
    (v.dropLast (by have q := pre.length_le; simp only [List.length_append] at q; simp only [List.length_append,List.length_singleton];omega))
  have p0 := pre.length_le
  apply M_of_triv copy
  intro rr mem suit
  rcases List.mem_append.mp mem with old|new
  · simpa only [List.append_assoc] using s (tr f D) _ old suit
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp new
  have st : suitable t.1=true := by simpa [mapRow,suitable] using suit
  obtain ⟨u,ud,id⟩ := List.getElem_of_mem mt
  have ul : U.length+u < (U++D).length := by simp;omega
  have uz : U.length+u < Z.length := ul.trans_le p0
  have tag := vl.rows (U.length+u) uz
  have matched : Z[U.length+u]'uz=t := by
    calc
      _ = (U++D)[U.length+u]'ul := (pre.getElem ul).symm
      _ = D[u] := by simp
      _ = t := id
  have srcInfo : RowAt (U.length+u+1) t := matched ▸ tag
  clear tag

  obtain ⟨lt,up,g1,g2⟩ := gap_bounds srcInfo st
  have safe : gapHi t≤Z.length := by omega
  have u0 : t∈Z := pre.sublist.subset (List.mem_append_right _ mt)
  have stop := (triv_iff_predecessor vl lt safe).mp (by simpa only [List.append_nil] using s [] t u0 st)
  have ll : gapLo (mapRow f t)=f (gapLo t) := by
    change (t.1.map f).getD (t.2-1) 0=f (t.1.getD (t.2-1) 0)
    exact map_getD f _ (by have := srcInfo.step_fits;omega)
  have uu : gapHi (mapRow f t)=f (gapHi t) := by
    change (t.1.map f).getD t.2 0=f (t.1.getD t.2 0)
    exact map_getD f _ (by have := srcInfo.step_fits;omega)
  have ownLo : gapLo t∈t.1 := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by have  := srcInfo.step_fits;omega)]
    exact List.getElem_mem ..
  have ownHi : gapHi t∈t.1 := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by have  := srcInfo.step_fits;omega)]
    exact List.getElem_mem ..
  have out := copied_valid v copy
  obtain ⟨w,wm,ro⟩ := List.getElem_of_mem (List.mem_append_right Z
    (show mapRow f t∈tr f D from List.mem_map_of_mem mt))
  have outRow : RowAt (w+1) (mapRow f t) := ro ▸ out.rows w wm
  have strict := (gap_bounds outRow suit).1
  apply triv_of_predecessor strict
  rw [ll,uu]
  by_cases e : gapHi t < i
  · exact external _ mt st e
  · have inD : gapHi t < i+D.length := by omega
    rw [tail_pred_at pin dst pre vl tail dest (by omega) inD]
    apply mon _ _ _ (support _ mt _ ownLo) stop
    have idx : gapHi t-1 < (U++D).length := by simp only [List.length_append];omega
    have pos : U.length≤gapHi t-1 := by omega
    have zidx := idx.trans_le p0
    have didx : gapHi t-1-U.length<D.length := by simp only [List.length_append] at idx;omega
    have matchRow : Z[gapHi t-1]'zidx=D[gapHi t-1-U.length]'didx :=
      (pre.getElem idx).symm.trans (List.getElem_append_right pos)
    have nfo : RowAt (gapHi t-1+1) (D[gapHi t-1-U.length]) :=
      matchRow ▸ vl.rows (gapHi t-1) zidx
    have pr : predecessor Z (gapHi t)=fromEnd (D[gapHi t-1-U.length]).1 3 := by
      unfold predecessor
      rw [List.getD_eq_getElem _ _ zidx,matchRow]
    rw [pr]
    apply support _ (List.getElem_mem _)
    unfold fromEnd
    rw [List.getD_eq_getElem _ _ (by have := nfo.nontrivial;omega)]
    exact List.getElem_mem ..

#print axioms higher_completion
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
