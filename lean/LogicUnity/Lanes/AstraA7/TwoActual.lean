import LogicUnity.Lanes.AstraA7.TwoTests
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

theorem Assignment.forward (A : Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid (U++[t])) (vu : Valid U) (s : Stable U) (lo : 2≤cutLo t)
    (ca : Raw.case (U++[t])=.M) (ma : M (U++[t])=some Q)
    (w : Valid (image V f (U++[t]))) (l : Stable (image V f (U++[t]))) :
    StepR rawStep (image V f Q) (image V f (U++[t])) := by
  rw [image_snoc vu] at w l ⊢
  have z : 2≤(image V f U).length := by
    have := vu.base_len
    rw [image_len (by omega) ad];omega
  have p := List.prefix_append (image V f U) [mapRow f t]
  have wv := w.prefix (List.prefix_of_prefix_length_le w.starts p z) p
  have u := rowAt_last v
  have fit := Five.fits_of_copy v vu (by omega) (possible ca)
  have fit' : Fits (mapRow f t) (spanRows (image V f U) (mapRow f t)) := by
    rw [image,A.span vu u lo ad]
    intro r hr x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,e⟩ := fit _ hq _ hj
    exact ⟨f k,by rw [mapRow,A.entry u lo,e];rfl⟩
  have low : 1≤cutLo (mapRow f t) := by rw [Five.map_cut u,A.up _ lo];omega
  have ok : copied (image V f U++[mapRow f t])≠none := by
    rw [Five.copied_of_fits w wv low fit'];simp
  obtain ⟨T,_,mc,md⟩ := A.call ad v vu s lo w wv (stable_prefix w l p) ok
  obtain rfl := Option.some.inj (ma.symm.trans mc)
  exact ⟨0,by erw [rawStep,high w wv u A pos ok];exact md⟩

theorem Need.actual (n : Need P V h b Z p) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : (Valid P ∧ Stable P) ∨ P=[([0,1,2],1)])
    (w : Valid (placed P V h b)) (l : Stable (placed P V h b)) :
    Under (placed P V h b) (Z++[pt p (Z.length+1)]) := by
  induction n with
  | start =>
    rw [ad]
    exact .pre .self (List.prefix_append ..)
      (List.prefix_of_prefix_length_le w.starts (List.prefix_append ..) (by change 2≤_;simp;omega))
  | @lead P V h b len =>
    have v := (old.resolve_right (by intro e;simp [e] at len)).1
    have pre : V++[pt h b]++[Stages.pair h b (b+1)] <+: placed P V h b := by
      obtain ⟨D,e⟩ := v.starts
      rw [placed,←e,image_add (U:=base) (by decide),image_base]
      exact List.prefix_append ..
    have bs := List.prefix_of_prefix_length_le w.starts pre (by change 2≤_;simp)
    have br := leading_call (c:=b+1) (pointer _ _) hh hb ad rfl (w.prefix bs pre)
      (stable_prefix w l ((List.prefix_append ..).trans pre))
    have eq : tr (action h b (b+1) b) [pt h b]=[pt b (b+1)] := Frames.image hh hb (b+1) b [] 0
    rw [show (V++[pt h b]).length+1=b+1 by simp;omega,←eq]
    exact sub (.pre .self pre bs) (under_call (br.call 0))
  | @pop U V Z t h b p vu _ ih =>
    obtain ⟨v,s⟩ := old.resolve_right (by intro e;have := vu.base_len;have u := congrArg List.length e;simp at u;subst U;contradiction)
    have pre : placed U V h b <+: placed (U++[t]) V h b := by
      rw [placed,placed,image_snoc vu];exact List.prefix_append ..
    have a : Under (placed (U++[t]) V h b) (placed U V h b) :=
      .pre .self pre (List.prefix_of_prefix_length_le w.starts pre
        (by change 2≤_;unfold placed image;rw [List.length_append];simp;omega))
    obtain ⟨w',l'⟩ := post w l a
    exact sub a (ih hh hb ad (.inl ⟨vu,stable_prefix v s (List.prefix_append ..)⟩) w' l')
  | @call U V Q Z t h b p lo ca ma _ ih =>
    obtain ⟨v,s⟩ := old.resolve_right (by
      intro e
      have z : U=[] := by simpa using congrArg List.length e
      simp [z] at e
      rw [e] at lo;contradiction)
    have vu : Valid U := by
      have := cuts (rowAt_last v)
      simpa using v.dropLast (by simp;omega)
    have e := (assignment hb (show b<b+1 by omega)).forward
      (V:=V++[pt h b]) (by simp;omega) (show 0<h by omega)
      v vu (stable_prefix v s (List.prefix_append ..)) lo ca ma w l
    exact sub (.step .self e) (ih hh hb ad (.inl ⟨M_valid v ma,raw_stable v s
      ⟨0,by erw [rawStep,ca];exact ma⟩⟩) (raw_call_valid w e.choose_spec) (raw_stable w l e))
  | @read U V Z t h b p x y vu z _ ih =>
    obtain ⟨v,s⟩ := old.resolve_right (by intro e;have := vu.base_len;have u := congrArg List.length e;simp at u;subst U;contradiction)
    let f := rename h b (b+1)
    have size : (placed U V h b).length+1=f (U.length+1) := by
      have := vu.base_len
      unfold placed f
      rw [image_len (by omega) (d:=b+1-2) (by simp;omega),(assignment hb (by omega : b<b+1)).up _ (by omega)];omega
    have bds : 2≤x ∧ x≤y ∧ y<U.length+1 := by have := vu.base_len;unfold ReadAt at z;omega
    have high : 3<f y := by unfold f rename;split_ifs <;> omega
    have inc : f y<f (U.length+1) := (assignment hb (by omega : b<b+1)).mono bds.2.2
    rw [placed,image_snoc vu] at w l ⊢
    have br := read_call hh hb ad vu z w l
    have step := under_call (br.call 0)
    rw [read_prefix] at step
    obtain ⟨w',l'⟩ := post w l step
    refine sub step (ih high inc size ?_ w' l')
    by_cases e : x=2
    · right
      obtain ⟨B,u⟩ := vu.starts
      rw [←u,e];rfl
    left
    have pre := (List.take_prefix (x-1) U).trans (List.prefix_append U [t])
    exact ⟨v.prefix (List.prefix_of_prefix_length_le v.starts pre
      (by change 2≤_;rw [List.length_take];omega)) pre,stable_prefix v s pre⟩

#print axioms Assignment.forward
#print axioms Need.actual
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
