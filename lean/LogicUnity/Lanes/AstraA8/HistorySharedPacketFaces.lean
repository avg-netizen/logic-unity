import LogicUnity.Lanes.AstraA8.HistoryNextCompletedObstruction

/-! A route mismatch is not necessarily a failure of the first
face. Common initial inserted names give a transportable prefix
of even faces. The final odd face is not part of that prefix. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K B : Pat} {t : R} {T S : Row} {i k : ℕ} {L : ℕ→Prop} {f : ℕ→ℕ}

theorem comp_initial_even (bound : k≤T.length) :
    (compBlock t i T).take k=(List.range k).map (evenFace t i T) := by
  rw [comp_faces,List.take_append_of_le_length (by simp;omega),←List.map_take,List.take_range,
    Nat.min_eq_left bound]

theorem comp_even_take_route (bound : k≤T.length) :
    (compBlock t i T).take k=(compBlock t i (T.take k)).take k := by
  rw [comp_initial_even bound,comp_initial_even (by rw [List.length_take];omega : k≤(T.take k).length)]
  apply List.map_congr_left
  intro j mj
  have small := List.mem_range.mp mj
  unfold evenFace
  rw [List.take_take,Nat.min_eq_left (by omega)]

theorem shared_even_faces (F : Ren H.length K.length L f)
    (afterOwner : H.length < i) (left : k≤T.length) (right : k≤S.length)
    (row : ∀ x∈t.1,L x) (entered : ∀ x∈T.take k,L x)
    (matchNames : S.take k=(T.take k).map f) :
    ((compBlock t i T).take k).map (mapRow f)=
      (compBlock (mapRow f t) (f i) S).take k ∧
    OnRows L ((compBlock t i T).take k) := by
  have on : OnRows L (compBlock t i (T.take k)) :=
    faces_support row entered (fun x hi=>F.high _ (by omega))
  rw [comp_even_take_route left,comp_even_take_route right,matchNames]
  have supported : OnRows L ((compBlock t i (T.take k)).take k) :=
    fun u m x mx=>on _ (List.mem_of_mem_take m) _ mx
  let g := clip L (H.length+1) f
  have mapped := congrArg (List.take k)
    (map_faces (r:=t) (T:=T.take k) ((clip_placement F).after (by omega : H.length+1 ≤ i)))
  rw [←List.map_take] at mapped
  have im : mapRow g t=mapRow f t := by
    unfold mapRow
    rw [List.map_congr_left (fun _ m=>clip_eq (row _ m))]
  have inames : (T.take k).map g=(T.take k).map f :=
    List.map_congr_left (fun x m=>clip_eq (entered x m))
  change ((compBlock t i (T.take k)).take k).map (mapRow g)=
    (compBlock (mapRow g t) (g i) ((T.take k).map g)).take k at mapped
  rw [im,inames,show g i=f i from clip_eq (F.high _ afterOwner),
    show g=clip L (H.length+1) f from rfl,clip_map supported] at mapped
  exact ⟨mapped,supported⟩

/-- A write whose last ordinary writer is t begins with any
chosen common even-face prefix after completing B. -/
theorem finish_prefix_inside_packet {m : ℕ} (v : Valid (H++B)) (all : Valid (H++(B++[t])))
    (stable : Stable H) (awake : suitable t.1=true) :
    let i := H.length+1+B.length
    let D := (compBlock t i (names (H++(B++[t])) t)).take m
    H++sweep (H++B) (H.length+1) B D<+:finish (H++(B++[t])) := by
  intro i D
  rw [finish_block all stable,sweep_append_at,sweep,sweep,place,if_pos awake,put,List.map_nil,List.append_nil]
  rw [List.prefix_append_right_inj]
  have pre : H++B<+:H++(B++[t]) := by rw [←List.append_assoc];exact List.prefix_append ..
  have same : ∀ z∈B,suitable z.1=true → names (H++B) z=names (H++(B++[t])) z :=
    fun z mz su=>names_of_valid_prefix v pre (List.mem_append_right _ mz) su
  rw [sweep_eq_of_local_names same]
  exact sweep_tail_prefix (List.take_prefix ..)

#print axioms shared_even_faces
#print axioms finish_prefix_inside_packet
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawStablePrefixAccess RawLiteralReach LogicUnity.Lanes.AstraA8.Wide
variable {H K B D T V : Pat} {t : R} {Γ : List ℕ} {f : ℕ→ℕ}

/-- A shared prefix of the *next* packet can be paid even
when the rest of that packet differs. The source certificate
already carries the earlier ordinary writers' local routes,
and the new guards concern only the shared inserted names. -/
theorem Real.pay_inside_shared_packet
    (old : Real Complete Γ H)
    (move : SparseMove Γ (H.length+1) V f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Complete (Γ.map f) K)
    (minimum : NativeMinimalIn Complete H Γ (H.length+1) V)
    (rank : A (H++V))
    (step : StepR rawStep (finish ((H++(B++[t]))++T)) (H++V))
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (vNext : Valid (H++(B++[t]))) (wNext : Valid (K++(B++[t]).map (mapRow f)))
    (vFull : Valid ((H++(B++[t]))++T)) (wFull : Valid ((K++(B++[t]).map (mapRow f))++D))
    (left : Stable H) (right : Stable K)
    (on : OnRows (Names Γ (H.length+1) V) B)
    (onNext : ∀ x∈t.1,Names Γ (H.length+1) V x)
    (routes : DemandedRoutes H K (Names Γ (H.length+1) V) f B)
    (clear : Clear Γ (H.length+1) (B++[t]))
    (earlier : PacketsOn Γ H B)
    (awake : suitable t.1=true)
    (k : ℕ)
    (matchNames : (names (K++(B++[t]).map (mapRow f)) (mapRow f t)).take k=
      ((names (H++(B++[t])) t).take k).map f)
    (found : k≤(names (H++(B++[t])) t).length)
    (marked : ∀ x∈(names (H++(B++[t])) t).take k,Names Γ (H.length+1) V x)
    (safe : PacketNameSafe Γ (H.length+1) t ((names (H++(B++[t])) t).take k)) :
    let i := H.length+1+B.length
    let E := (compBlock t i (names (H++(B++[t])) t)).take k
    let U := sweep (H++B) (H.length+1) B E
    TransGen (StepR rawStep) (H++U) (H++V) ∧
      Real Complete Γ (H++U) ∧ Real Complete (Γ.map f) (K++U.map (mapRow f)) ∧
      K++U.map (mapRow f)<+:finish ((K++(B++[t]).map (mapRow f))++D) := by
  intro i E U
  have F : Ren H.length K.length (Names Γ (H.length+1) V) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  let j := K.length+1+(B.map (mapRow f)).length
  have jEq : f i=j := by
    unfold i j
    rw [F.shift _ (by omega),List.length_map]
    have := F.le
    omega
  let Nk := names (K++(B++[t]).map (mapRow f)) (mapRow f t)
  have kBound : k≤Nk.length := by
    have e := congrArg List.length matchNames
    change (Nk.take k).length=(((names (H++(B++[t])) t).take k).map f).length at e
    rw [List.length_map,List.length_take,List.length_take,Nat.min_eq_left found] at e
    omega
  obtain ⟨same,onE⟩ := shared_even_faces F (i:=i) (by unfold i;omega) found kBound onNext marked matchNames
  let Ek := (compBlock (mapRow f t) j Nk).take k
  have e : E.map (mapRow f)=Ek := by
    unfold E Ek Nk
    rwa [jEq] at same
  obtain ⟨align,onU⟩ := map_demanded_sweep_tail F v w on routes onE
  change U.map (mapRow f)=sweep (K++B.map (mapRow f)) (K.length+1)
    (B.map (mapRow f)) (E.map (mapRow f)) at align
  rw [e] at align
  have preNative := (finish_prefix_inside_packet (m:=k) v vNext left awake).trans
    (finish_prefix_of_stable_head left vNext vFull)
  have awakeK : suitable (mapRow f t).1=true := by
    simpa only [mapRow,suitable,List.length_map] using awake
  have preRecv : K++U.map (mapRow f)<+:finish ((K++(B++[t]).map (mapRow f))++D) := by
    have wLocal : Valid (K++(B.map (mapRow f)++[mapRow f t])) := by simpa using wNext
    have p := finish_prefix_inside_packet (m:=k) w wLocal right awakeK
    simp only [←List.map_cons,List.map_append,List.map_singleton] at p
    rw [align]
    have pk : K++sweep (K++B.map (mapRow f)) (K.length+1) (B.map (mapRow f)) Ek<+:
        finish (K++(B++[t]).map (mapRow f)) := by
      unfold Ek j Nk
      simpa only [List.map_append,List.map_singleton] using p
    exact pk.trans (finish_prefix_of_stable_head right wNext wFull)
  have vWhole := finish_complete vFull
  have wWhole := finish_complete wFull
  have pH : Complete (H++U) := complete_policy.pre vWhole preNative
    (List.prefix_of_prefix_length_le vWhole.1.starts preNative (by
      change 2≤(H++U).length
      rw [List.length_append];have := old.base.1;omega))
  have pK : Complete (K++U.map (mapRow f)) := complete_policy.pre wWhole preRecv
    (List.prefix_of_prefix_length_le wWhole.1.starts preRecv (by
      change 2≤(K++U.map (mapRow f)).length
      rw [List.length_append];have := recv.base.1;omega))
  have rankOut := (ranked_iff_acc vWhole.1).mpr (rank.inv step)
  have walk := complete_prefix_reached vWhole.1 vWhole.2 rankOut pH.1.base_len preNative.length_le
  rw [←List.prefix_iff_eq_take.mp preNative] at walk
  have strict : TransGen (StepR rawStep) (H++U) (H++V) := by
    rcases reflTransGen_iff_eq_or_transGen.mp walk with same|more
    · exact .single (same.symm ▸ step)
    exact more.trans (.single step)
  have rowT : RowAt i t := by
    have tv : Valid ((H++B)++[t]) := by simpa only [List.append_assoc] using vNext
    simpa only [i,List.length_append,Nat.add_right_comm] using rowAt_last tv
  have clT : Clear Γ (H.length+1) [t] :=
    fun z m x mx=>clear z (List.mem_append_right _ m) x mx
  have clE : Clear Γ (H.length+1) E := by
    unfold E
    rw [comp_even_take_route found]
    exact (Clear.packet_if_safe (by unfold i;omega) clT rowT awake safe).pre (List.take_prefix ..)
  have rowB (a : ℕ) (ha : a<B.length) : RowAt (H.length+1+a) B[a] := by
    have vr := v.rows (H.length+a) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at vr
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using vr
  have Bclear : Clear Γ (H.length+1) B :=
    fun z m x mx=>clear z (List.mem_append_left _ m) x mx
  have good : Clear Γ (H.length+1) U := Clear.sweep_if_safe
    (by have := old.base.1;omega) le_rfl rowB Bclear clE earlier
  have cert := minimum U strict pH good
  have mb := cert.map (Unbounded.payment_shift_inherit move onU)
  rw [←pin] at mb
  exact ⟨strict,old.extend complete_policy cert pH,recv.extend complete_policy mb pK,preRecv⟩

#print axioms Real.pay_inside_shared_packet
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
