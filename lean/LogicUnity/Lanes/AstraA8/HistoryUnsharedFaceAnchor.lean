import LogicUnity.Lanes.AstraA8.HistorySharedPacketFaces

/-! The next unshared face of a high packet does not send the
proof back to an unspecified earlier address. Its source is
the last shared name (or the original lower endpoint). -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {C B : Pat} {t : R} {T : Row} {i k : ℕ}

theorem sweep_tail_action :
    ∃ g : ℕ→ℕ, StrictMono g ∧ (∀ x < i,g x=x) ∧
      ∀ D,sweep C i B D=sweep C i B []++D.map (mapRow g) := by
  induction B generalizing i with
  | nil =>
    refine ⟨id,strictMono_id,fun _ _=>rfl,fun D=>?_⟩
    simp [sweep,show mapRow id=id by funext t;simp [mapRow]]
  | cons t B ih =>
    obtain ⟨g,strict,fix,tail⟩ := ih (i:=i+1)
    by_cases active : suitable t.1=true
    · let h := sh (i+1) (names C t).length
      refine ⟨h∘g,(RawStableCopy.shift_mono ..).comp strict,?_,?_⟩
      · intro x lo
        unfold Function.comp
        rw [fix x (by omega)]
        exact if_pos (by omega)
      intro D
      rw [sweep,sweep,place,place,if_pos active,if_pos active,put,put,tail D,List.map_append,
        List.map_map,List.append_assoc]
      have eq : mapRow h ∘ mapRow g=mapRow (h∘g) := by
        funext t
        simp [mapRow,List.map_map,Function.comp_def]
      change _++(_++List.map (mapRow h ∘ mapRow g) D)=_
      rw [eq]
    refine ⟨g,strict,fun x lo=>fix x (by omega),fun D=>?_⟩
    rw [sweep,sweep,place,place,if_neg active,if_neg active,tail D,List.cons_append]

def packetAnchor (t : R) (T : Row) (k : ℕ) : ℕ := (gapLo t::T).getD k 0

theorem packet_at_anchor (row : RowAt i t) (awake : suitable t.1=true) (idx : k≤T.length)
    (positive : 0<T.length) :
    let z := (compBlock t i T).getD k ([],0)
    hd z=hd t ∧ cutLo z=packetAnchor t T k := by
  intro z
  by_cases inside : k<T.length
  · have shape : z=evenFace t i T k := by
      unfold z
      rw [comp_faces,List.getD_append _ _ _ _ (by simp;omega),
        List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getElem_range]
    exact ⟨shape.symm ▸ even_face_head row,shape.symm ▸ (even_cuts row awake inside).1⟩
  have atEnd : k=T.length := by omega
  have zEq : z=lastFace t i T := by
    unfold z
    rw [comp_faces,List.getD_append_right _ _ _ _ (by simp;omega),
      List.length_map,List.length_range,atEnd,Nat.sub_self,List.getD_cons_zero]
  refine ⟨zEq.symm ▸ last_face_head row,?_⟩
  rw [zEq,(last_cuts row awake positive).1]
  unfold packetAnchor
  have exp : k=k-1+1 := by omega
  rw [exp,List.getD_cons_succ]
  have ne : T≠[] := List.ne_nil_of_length_pos positive
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [Option.getD_some,List.getLast_eq_getElem ne,atEnd]

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H B : Pat} {t : R} {k : ℕ}

/-- The very next actual row after a partial packet is the
corresponding original face translated through the earlier
packet lengths. The translation fixes the entire old frame. -/
theorem next_actual_packet_row (v : Valid (H++B))
    (w : Valid (H++(B++[t]))) (stable : Stable H) (awake : suitable t.1=true)
    (kBound : k≤(names (H++(B++[t])) t).length) :
    let i := H.length+1+B.length
    let P := compBlock t i (names (H++(B++[t])) t)
    let W := H++sweep (H++B) (H.length+1) B (P.take k)
    ∃ u : R, Realizes H.length u (P.getD k ([],0)) ∧
      W++[u]<+:finish (H++(B++[t])) := by
  intro i P W
  have inside : k<P.length := by unfold P;rw [comp_block_length];omega
  obtain ⟨g,mono,fix,tail⟩ := sweep_tail_action (C:=H++B) (B:=B) (i:=H.length+1)
  let u := mapRow g P[k]
  refine ⟨u,⟨g,mono,fun x h=>fix _ (by omega),?_⟩,?_⟩
  · unfold u
    rw [List.getD_eq_getElem _ _ inside]
  have q := finish_prefix_inside_packet (m:=k+1) v w stable awake
  change H++sweep (H++B) (H.length+1) B (P.take (k+1))<+:_ at q
  have e : sweep (H++B) (H.length+1) B (P.take (k+1))=
      sweep (H++B) (H.length+1) B (P.take k)++[u] := by
    rw [tail (P.take (k+1)),tail (P.take k),List.take_succ_eq_append_getElem inside,
      List.map_append,List.map_singleton,List.append_assoc]
  rw [e,←List.append_assoc] at q
  exact q

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {W : Pat} {t u : R} {T : Row} {i k n : ℕ} {Γ : List ℕ}

/-- At a high packet, the first face not yet carried has a
paid source: the last carried inserted name, or the original
paid lower cut. If that face is unranked over the real prefix,
it is a genuine nonaffine M at that exact anchor. -/
theorem Real.unshared_high_face_at_paid_anchor
    (old : Real Complete Γ W) (v : Complete (W++[u])) (bad : ¬Ranked (W++[u]))
    (row : RowAt i t) (awake : suitable t.1=true) (high : 3≤hd t)
    (idx : k≤T.length) (nonempty : 0<T.length)
    (cap : gapHi t≤n) (band : ∀ x∈T,3≤x ∧ x≤n)
    (born : Realizes n u ((compBlock t i T).getD k ([],0)))
    (plain : Clear Γ (n+1) [t])
    (paid : PacketNameSafe Γ (n+1) t (T.take k)) :
    src u=packetAnchor t T k ∧ src u∈Γ ∧
      Raw.case (W++[u])=.M ∧ ¬Affine (W++[u]) := by
  let z := (compBlock t i T).getD k ([],0)
  obtain ⟨hz,az⟩ := packet_at_anchor row awake idx nonempty
  change hd z=hd t at hz
  change cutLo z=packetAnchor t T k at az
  have atZ : z∈compBlock t i T := by
    unfold z
    have h : k<(compBlock t i T).length := by rw [comp_block_length];omega
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem _
  have bounds := packet_cuts_bound row awake nonempty cap (fun x m=>(band x m).2) atZ
  have eq := (born.cuts bounds.1 bounds.2).1
  have held : hd u=hd t := by
    obtain ⟨g,_,fix,e⟩ := born
    rw [e]
    have fix0 := fix 0 (by omega)
    have h : hd (mapRow g z)=g (hd z) := by
      unfold hd mapRow
      cases z.1 <;> simp [fix0]
    have lo := (gap_bounds row awake).1
    have le : hd t≤gapLo t := by
      have rlen := (suitable_size row awake).1
      have tLo : src t=gapLo t := by
        rw [src,if_neg (by omega)]
        unfold cutLo fromEnd gapLo
        rw [rlen,show 2*t.2+1-(t.2+2)=t.2-1 by omega]
      exact (hd_src row).trans_eq tLo
    rw [h,hz,fix _ (by omega)]
  have highU : 3≤hd u := held.symm ▸ high
  have se : src u=packetAnchor t T k := by
    rw [src,if_neg (by omega : ¬hd u<3)]
    exact eq.trans az
  have kind := (gap_bounds row awake).1
  have tSrc : src t=gapLo t := by
    rw [src,if_neg (by omega)]
    have e := (suitable_size row awake).1
    unfold cutLo fromEnd gapLo
    rw [e,show 2*t.2+1-(t.2+2)=t.2-1 by omega]
  have payA : packetAnchor t T k∈Γ := by
    cases k with
    | zero =>
      change gapLo t∈Γ
      rcases plain t (by simp) _ (src_mem row) with low|saved|late|free
      · have := hd_src row;omega
      · exact tSrc ▸ saved
      · omega
      exact (free.2 rfl).elim
    | succ j =>
      have idx0 : j<T.length := by omega
      have takeIdx : j<(T.take (j+1)).length := by rw [List.length_take];omega
      have m : T[j]∈T.take (j+1) := List.getElem_take.symm ▸ List.getElem_mem takeIdx
      have rng := band _ (List.getElem_mem idx0)
      have g := paid _ m rng.1 (by omega)
      change (gapLo t::T).getD (j+1) 0∈Γ
      rw [List.getD_cons_succ,List.getD_eq_getElem _ _ idx0]
      exact g.resolve_right (fun h=>by omega)
  have save : src u∈Γ := se.symm ▸ payA
  have fit : Fits u (spanRows W u) := by
    apply fits_of_copy v.1 highU
    intro no
    have cl : Raw.case (W++[u])=.del := by
      unfold Raw.case
      simp only [List.length_append,List.length_singleton]
      have l := old.base.1
      rw [if_neg (by omega),if_pos no]
    apply bad
    apply (ranked_iff_acc v.1).mpr
    refine Acc.intro _ ?_
    rintro Z ⟨j,go⟩
    rw [step_del cl go,List.dropLast_concat]
    exact old.base.2
  have cs := high_case v.1 highU fit
  exact ⟨se,save,cs,fun aff=>bad (old.paid_affine (by rwa [src,if_neg (by omega)] at save) v.1 v.2 cs aff)⟩

#print axioms next_actual_packet_row
#print axioms Real.unshared_high_face_at_paid_anchor
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
