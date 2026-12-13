import LogicUnity.Lanes.AstraA7.OrbitPortableRead

/-! When the newest W8 receives an arbitrary
portable donor, only its predecessor edge needs to
be supplied. All other queried edges are carried by
the donor itself. The proof does not bound width
or the number of copied rows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l : Site} {D U Z : Pat} {i j k c p h : ℕ}

private theorem launch_mono_on (late : l.c < i) (hj : l.h < h) (hk : h < k) (kc : k < c) (kp : c < p)
    {x y : ℕ} (a : x < l.h ∨ x=l.h ∨ x=l.b ∨ x=l.c ∨ i≤x)
    (b : y < l.h ∨ y=l.h ∨ y=l.b ∨ y=l.c ∨ i≤y) (xy : x≤y) :
    launch l i h k c p x≤launch l i h k c p y := by
  obtain ⟨hb,bc,_⟩ := l.ord
  rcases a with ax|rfl|rfl|rfl|ax <;> rcases b with ay|rfl|rfl|rfl|ay
  all_goals (try simp only [launch_h,launch_b,launch_c]) <;>
    first
    | omega
    | rw [show launch l i h k c p x=x from if_pos ax]; omega
    | rw [show launch l i h k c p y=y from if_pos ay]; omega
    | rw [show launch l i h k c p x=x from if_pos ax,show launch l i h k c p y=y from if_pos ay]; omega
    | rw [launch_after late ax];omega
    | rw [launch_after late ay];omega
    | rw [show launch l i h k c p x=x from if_pos ax,launch_after late ay];omega
    | rw [launch_after late ax,launch_after late ay];omega

private theorem launch_pred_at {x : ℕ} (pin : U.length+1=i) (dst : Z.length+1=p)
    (pre : U++D <+:Z) (v : Valid Z) (late : l.c < i)
    (lo : i≤x) (up : x < i+D.length) :
    predecessor (Z++tr (launch l i h k c p) D) (launch l i h k c p x) =
      launch l i h k c p (predecessor Z x) := by
  let f := launch l i h k c p
  have xl : x-1 < (U++D).length := by simp only [List.length_append];omega
  have zd : x-1 < Z.length := xl.trans_le pre.length_le
  have src : U.length≤x-1 := by omega
  have targ : f x=p+(x-i) := launch_after late lo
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

theorem portable_completion {r : R} (pin : U.length+1=i) (dst : Z.length+1=p)
    (pre : U++D <+:Z) (late : l.c < i) (hj : l.h < h) (hk : h < k) (kc : k < c) (kp : c < p)
    (q : Portable l i D) (high : ∀ t∈D,suitable t.1=true → l.c≤gapHi t)
    (oldAnchor : predecessor Z l.c=l.b) (newAnchor : predecessor Z c=k)
    (v : Valid (Z++[r])) (s : Stable Z)
    (copy : copied (Z++[r])=some (Z++tr (launch l i h k c p) D)) :
    M (Z++[r])=some (Z++tr (launch l i h k c p) D) := by
  let f := launch l i h k c p
  have vl : Valid Z := by simpa only [List.dropLast_concat] using
    (v.dropLast (by simp only [List.length_append,List.length_singleton];omega))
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
  have zlen : Z.length≥l.c := by omega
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
  have high0 := high t mt st
  have hiEither : gapHi t=l.c ∨ i≤gapHi t := by
    obtain ⟨a,b,_⟩ := l.ord
    rcases q t mt _ ownHi with e|e|e|e|e <;> omega
  have out := copied_valid v copy
  obtain ⟨w,wm,ro⟩ := List.getElem_of_mem (List.mem_append_right Z
    (show mapRow f t∈tr f D from List.mem_map_of_mem mt))
  have outRow : RowAt (w+1) (mapRow f t) := ro ▸ out.rows w wm
  have strict := (gap_bounds outRow suit).1
  apply triv_of_predecessor strict
  rw [ll,uu]
  unfold f
  rcases hiEither with e|e
  · rw [e,launch_c]
    rw [e,oldAnchor] at stop
    unfold predecessor at newAnchor ⊢
    rw [List.getD_append _ _ _ _ (by omega),newAnchor]
    have a := launch_mono_on late hj hk kc kp (Or.inr (Or.inr (Or.inl rfl))) (q _ mt _ ownLo) stop
    rwa [launch_b] at a
  · have inD : gapHi t < i+D.length := by omega
    rw [launch_pred_at pin dst pre vl late e inD]
    apply launch_mono_on late hj hk kc kp _ (q _ mt _ ownLo) stop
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
    apply q _ (List.getElem_mem _)
    unfold fromEnd
    rw [List.getD_eq_getElem _ _ (by have := nfo.nontrivial;omega)]
    exact List.getElem_mem ..

#print axioms portable_completion
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
