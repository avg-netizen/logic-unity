import LogicUnity.Lanes.AstraA7.RepeatLocal
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

def Carries (V : Pat) (h b : ℕ) (X : Pat) :=
  ∀ (D : Pat) c,b+D.length=c → Enclosed h b D → Ranked (V++D) →
    Under Floor.F (image (V++D) (rename h b c) X) →
    Ranked (image (V++D) (rename h b c) X)

theorem body_shift (hh : 3<h) (hb : h<b) (bc : b<c) (X : Pat) (d) :
    tr (sh c d) (body h b c X)=body h b (c+d) X := by
  simpa [sh,hb.trans bc,bc] using body_map X (Over.shift hh hb bc d)

theorem body_inside (v : Valid U) (l : LongTail U) (bc : b<c) :
    ∀ t∈body h b c U,Inside h b t := by
  obtain ⟨B,e⟩ := v.starts
  rw [←e] at l ⊢
  change ∀ t∈tr (rename h b c) (([0,1,2,3],1)::B),Inside h b t
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have z : 4≤r.1.length := by
    rcases List.mem_cons.mp hr with rfl|q
    · exact le_rfl
    exact (l _ q).1
  left
  refine ⟨by simpa [mapRow] using z,fun x hx=>?_⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  unfold rename;split_ifs <;> omega

theorem Carries.localize (k : Carries V h b U) (hh : 3<h) (hb : h<b) (bc : b<c)
    (v : Valid U) (l : LongTail U) : Local V h b c (body h b c U) := by
  refine ⟨by have := body_len v h b c;have := v.base_len;omega,fun d=>?_⟩
  rw [body_shift hh hb bc]
  exact ⟨body_inside v l (by omega),fun D eq=>k D _ eq⟩

theorem start_rank (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (P++[rt h]++D))
    (v : Valid (image (P++[rt h]++D) (rename h (h+1) c) base))
    (s : Stable (image (P++[rt h]++D) (rename h (h+1) c) base)) :
    Ranked (image (P++[rt h]++D) (rename h (h+1) c) base) := by
  rw [image_base] at v s
  have p := List.prefix_append (P++[rt h]++D) [Stages.pair h (h+1) c]
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts p
    (by change 2≤_;simp;omega)) p
  rw [image_base]
  have y := enclosed_good hh (by omega) (by simp;omega) z w (stable_prefix v s p) rd
  rw [List.append_assoc,List.append_assoc] at v s ⊢
  exact ((strong_root hh).child ((leading _ _ _).get y eq) hh rfl).apply ad v s r

theorem root_output (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (eq : b+D.length=c) (z : Enclosed h b D) (rd : Ranked (V++D))
    (v : Valid U) (l : LongTail U) (k : Carries V h b U)
    (u : Under Floor.F (image (V++D) (rename h b c) U++
      [mapRow (rename h b c) (rt (U.length+1))])) :
    Ranked (image (V++D) (rename h b c) U++[mapRow (rename h b c) (rt (U.length+1))]) := by
  let S := body h b c U
  let i := c+S.length
  have bc : b<c := by obtain ⟨B,e,_⟩ := z;simp [e] at eq;omega
  have e : mapRow (rename h b c) (rt (U.length+1))=row h b c i .root := by
    have := v.base_len
    have sz := body_len v h b c
    simp [rt,mapRow,rename,row,i,S,show U.length≠0 by omega];omega
  rw [e] at u ⊢
  have g := AstraA9.under_floor _ u
  have pre : V++D <+: image (V++D) (rename h b c) U := List.prefix_append ..
  have gd := AstraA9.under_floor _ (floor_pre u (pre.trans (List.prefix_append ..)) (by simp;omega))
  have y := enclosed_good hh hb ad z gd.valid gd.stable rd
  have br := root_copy (y.get hh hb).1 hh hb ad eq pre g.valid g.stable
  exact br.iff_rank.mpr fun m=>local_action (k.localize hh hb bc v l) hh hb ad eq z rd rfl
    (sub u (under_call (br.call m)))

#print axioms body_shift
#print axioms body_inside
#print axioms Carries.localize
#print axioms start_rank
#print axioms root_output
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
