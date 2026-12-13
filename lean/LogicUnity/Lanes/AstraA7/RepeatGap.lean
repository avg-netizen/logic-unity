import LogicUnity.Lanes.AstraA7.RepeatPackets
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem zone_gap (F : Ren U.length V.length (Zone h b) f) (hb : h<b)
    (ad : U.length+1=b) (v : Valid (U++D)) (w : Valid (V++tr f D))
    (z : OnRows (Zone h b) D) (r0 : Inside h b r) (u : RowAt i r)
    (su : suitable r.1=true) (sz : i≤(U++D).length) :
    (inserted (U++D) (gapLo r) (gapHi r)).map f=
      inserted (V++tr f D) (gapLo (mapRow f r)) (gapHi (mapRow f r)) ∧
    ∀ x∈inserted (U++D) (gapLo r) (gapHi r),b≤x := by
  have lo : b≤gapLo r := by
    rcases r0 with l|⟨_,_,_,_,_,_,rfl⟩
    · exact (l.bounds u hb).2.2.2 su
    simp [suitable] at su
  obtain ⟨lt,hi,_⟩ := gap_bounds u su
  have inside := (inserted_desc v (lo:=gapLo r) (hi:=gapHi r) (by omega)).2
  refine ⟨?_,fun x hx=>by have := inside x hx;omega⟩
  have bd : f (gapHi r)≤(V++tr f D).length := by
    rw [F.shift _ (by omega),List.length_append,tr_len]
    rw [List.length_append] at sz;have := F.le;omega
  have a : f (gapLo r)<f (gapHi r) := F.lt (F.high _ (by omega)) (F.high _ (by omega)) lt
  rw [show gapLo (mapRow f r)=f (gapLo r) from F.get _ _,
    show gapHi (mapRow f r)=f (gapHi r) from F.get _ _,Band.mirror_iff v w f lt (by omega) a bd]
  intro x hx
  have range : U.length<x ∧ x≤(U++D).length := by
    rcases List.mem_cons.mp hx with rfl|m
    · omega
    have := inside _ m;omega
  have idx : x-1-U.length<D.length := by rw [List.length_append] at range;omega
  have e : predecessor (V++tr f D) (f x)=f (predecessor (U++D) x) := by
    unfold predecessor
    have := F.le
    rw [F.shift _ range.1,List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega),
      show x+(V.length-U.length)-1-V.length=x-1-U.length by omega,
      List.getD_eq_getElem _ _ (by rw [tr_len];exact idx),List.getD_eq_getElem _ _ idx]
    simp only [tr,List.getElem_map]
    exact F.last _ _
  have sup : Zone h b (predecessor (U++D) x) := by
    rw [predecessor,List.getD_append_right _ _ _ _ (by omega),List.getD_eq_getElem _ _ idx]
    have r' := v.rows (x-1) (by omega)
    rw [List.getElem_append_right (by omega)] at r'
    exact z _ (List.getElem_mem idx) _ (end_mem (by decide) r'.nontrivial)
  simp only [Band.nextIn,e,F.cmp (F.high _ (by omega : U.length<gapLo r)) sup]
  split <;> rfl

theorem Enclosed.add (e : Enclosed h b D) (k : ∀ r∈B,Inside h b r) : Enclosed h b (D++B) := by
  obtain ⟨T,rfl,l⟩ := e
  exact ⟨T++B,List.append_assoc ..,fun r hr=>(List.mem_append.mp hr).elim (l _) (k _)⟩

theorem zone_call (a : At h b f) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : V.length+1=f b) (z : Enclosed h b D) (tall : Tall h b t)
    (v : Valid (U++D++[t])) (s : Stable (U++D))
    (w : Valid (V++tr f D++[mapRow f t])) (l : Stable (V++tr f D))
    (ok : copied (V++tr f D++[mapRow f t])≠none) :
    ∃ E, Enclosed h b E ∧ StepR rawStep (U++E) (U++D++[t]) ∧
      Branch (V++tr f D++[mapRow f t]) (fun _=>V++tr f E) := by
  have F := At.renameZone a hh hb ad eq
  have u := rowAt_last v
  obtain ⟨head,_,cut,_⟩ := tall.bounds u hb
  have head' : 3≤hd (mapRow f t) := by
    rw [F.head]
    exact F.big ((z.add (B:=[t]) (by simp only [List.forall_mem_singleton]; exact (Or.inl tall : Inside h b t))).zone
      t (by simp) _ (head_mem u)) (by omega)
  have ft := fits_of_copy w head' ok
  obtain ⟨fit,mirror⟩ := F.mirror v (z.add (B:=[t]) (by simp only [List.forall_mem_singleton]; exact
    (Or.inl tall : Inside h b t))).zone (by omega) ft
  let B := tr (act t) (spanRows (U++D) t)
  have cp : copied (U++D++[t])=some (U++D++B) := copied_of_fits v (by omega) fit
  have cq := copied_of_fits w head' ft
  erw [mirror] at cq
  change copied _=some (V++tr f D++tr f B) at cq
  have vp := copied_valid v cp
  have wp := copied_valid w cq
  have y : ∀ r∈B,Inside h b r := inside_copy z hh hb ad u tall fit
  have len : (V++tr f D).length=(U++D).length+(f b-b) := by
    simp only [List.length_append,tr_len];have := a.le;omega
  have pkt := At.packets a hh hb (by rw [List.length_append];obtain ⟨T,e,_⟩ := z;simp [e];omega :
    b≤(U++D).length) y (Packets.plan (U++D) t) (Packets.plan (V++tr f D) (mapRow f t))
  have pack := pkt (by
    intro k r er su
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp er
    have atB : (tr f B)[k]?=some (mapRow f B[k]) := by simp [tr,lt]
    have atP := vp.rows ((U++D).length+k) (by simp only [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at atP
    simp only [Nat.add_sub_cancel_left] at atP
    rw [work v s cp (List.getElem?_eq_getElem lt) su,←len,
      work w l cq atB (by simpa [mapRow,suitable] using su)]
    rw [List.append_assoc] at vp ⊢
    rw [List.append_assoc,←tr_add] at wp ⊢
    exact zone_gap F hb ad vp wp (z.add y).zone (y _ (List.getElem_mem lt)) atP su (by simp;omega))
  have ca := high_case w head' ft
  have ma := Packets.M_attach w l cq
  rw [len,←pack.2,List.append_assoc V (tr f D) (tr f _),←tr_add] at ma
  refine ⟨_,z.add pack.1,⟨0,?_⟩,fun _=>.single ⟨0,by erw [rawStep,ca];exact ma⟩,?_⟩
  · erw [rawStep,high_case v (by omega) fit]
    rw [Packets.M_attach v s cp,List.append_assoc U D (Packets.attach ..)];rfl
  simp only [forall_const]
  exact transRank ca ma

#print axioms zone_gap
#print axioms Enclosed.add
#print axioms zone_call
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
