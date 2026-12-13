import LogicUnity.Lanes.AstraA7.TwoRestart
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Outside the base, exclude triples and low four-entry rows. -/
def Long (r : R) := 4≤r.1.length ∧ (r.1.length=4 → 2≤r.1.getD 1 0)
def LongTail (P : Pat) := ∀ r∈P.drop 2,Long r

theorem Long.map (z : Long r) (g : ∀ x∈r.1,2≤x → 2≤f x) : Long (mapRow f r) := by
  have e : 1<r.1.length := by have := z.1;omega
  unfold Long mapRow
  simp only [List.length_map,mapped _ _ e]
  exact ⟨z.1,fun a=>g _ (by rw [List.getD_eq_getElem _ _ e];simp) (z.2 a)⟩

theorem Long.faces (z : Long r) (i : ℕ) (L : Row) (su : L≠[] → suitable r.1=true) :
    ∀ t∈Packets.faces r i L,Long t := by
  by_cases e : L=[]
  · simpa [Packets.faces,e]
  have a := su e
  simp [suitable] at a
  have big : 5≤r.1.length := by omega
  rw [Packets.faces,if_neg e,compBlock]
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    simp [Long,completedCore];omega
  obtain rfl := List.mem_singleton.mp h
  simp [Long,completedCore];omega

theorem long_attach (plan : ℕ → R → Row) (l : ∀ r∈D,Long r) (i : ℕ) :
    ∀ r∈Packets.attach plan i D,Long r := by
  induction D generalizing i with
  | nil => simp [Packets.attach]
  | cons t D ih =>
    rw [Packets.attach]
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact (l t (by simp)).faces _ _ (by split <;> simp_all) _ h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (ih (fun s hs=>l _ (by simp [hs])) _ _ hq).map
      (f:=bump _ _) (by intro x _ a;unfold bump;split <;> omega)

theorem LongTail.snoc (l : LongTail (U++[t])) (vu : Valid U) : LongTail U ∧ Long t := by
  unfold LongTail at *
  rw [List.drop_append_of_le_length vu.base_len] at l
  exact ⟨fun r h=>l _ (List.mem_append_left _ h),l _ (by simp)⟩

theorem LongTail.move (l : LongTail (U++[t])) (v : Valid (U++[t])) (vu : Valid U)
    (s : Stable U) (lo : 2≤cutLo t) (ca : Raw.case (U++[t])=.M) (ma : M (U++[t])=some Q) :
    LongTail Q := by
  have u := rowAt_last v
  obtain ⟨a,b⟩ := l.snoc vu
  have fit := Five.fits_of_copy v vu (by omega) (possible ca)
  have cp := Five.copied_of_fits v vu (by omega) fit
  obtain rfl := Option.some.inj (ma.symm.trans (Packets.M_attach v s cp))
  unfold LongTail
  rw [List.drop_append_of_le_length vu.base_len]
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact a _ h
  refine long_attach _ ?_ _ _ h
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have low : q∈U.drop (cutLo t-1) := List.mem_of_mem_take hq
  by_cases g : q∈U.drop 2
  · apply (a q g).map
    intro x hx z
    by_cases y : x<hd t
    · rw [Loose.fix u y];exact z
    exact lo.trans (act_band u (fun _=>fit _ hq _ hx) (by omega))
  have e : cutLo t=2 := by
    by_contra ne
    apply g
    have sub : U.drop (cutLo t-1)=(U.drop 2).drop (cutLo t-3) := by
      rw [List.drop_drop,show 2+(cutLo t-3)=cutLo t-1 by omega]
    rw [sub] at low
    exact List.mem_of_mem_drop low
  have eq : q=([0,1,2,3],1) := by
    obtain ⟨D,y⟩ := vu.starts
    rw [←y,e] at low
    rw [←y] at g
    change q∈([0,1,2,3],1)::D at low
    exact (List.mem_cons.mp low).resolve_right g
  subst q
  have lt : hd t<cutLo t := by
    have z := u.step_fits
    have d := u.step
    have := b.1
    unfold StepAllowed at d
    rw [hd,head_getD,cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp u.increasing _ _ (by omega) (by omega) (by omega)
  exact ⟨by simp [mapRow],fun _=>lo.trans (act_band u (x:=1)
    (fun _=>fit _ hq 1 (by simp)) (by omega))⟩

theorem route_long (l : LongTail P) (v : Valid P) (s : Stable P) (r : Ranked P)
    (q : Route P Q) : LongTail Q := by
  induction q with
  | here => exact l
  | pop _ w ih => exact (ih.snoc w).1
  | call a lo ca ma ih =>
    obtain ⟨w,t,_⟩ := under_rank v s r a.under
    have b := cuts (rowAt_last w)
    exact ih.move w (by simpa using w.dropLast (by simp;omega))
      (stable_prefix w t (List.prefix_append ..)) lo ca ma

#print axioms Long.map
#print axioms Long.faces
#print axioms long_attach
#print axioms LongTail.snoc
#print axioms LongTail.move
#print axioms route_long
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

