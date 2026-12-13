import LogicUnity.Lanes.AstraA8.MovingSides

/-! If the whole copying interval is before an insertion, even a
target beyond the insertion commutes with the step. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

theorem shift_before_entry (u : RowAt i t) (lo : 3≤p) (l : cutHi t<p) (hi : p ≤ i)
    (k : ℕ) (a : k<p) :
    apEntry (t.1.map (sh p d)) t.2 k=(apEntry t.1 t.2 k).map (sh p d) := by
  have b := cuts u
  have h := head_le_cut u.increasing u.step_fits
  have F := shift_ren lo d
  have mem : k ∈ t.1.map (sh p d) ↔ k∈t.1 := by
    rw [List.mem_map]
    exact ⟨by rintro ⟨z,m,e⟩; unfold sh at e;split at e <;> first | subst z;exact m | omega,
      fun m=>⟨k,m,if_pos a⟩⟩
  have idx : (t.1.map (sh p d)).idxOf k=t.1.idxOf k := by
    simpa only [sh,if_pos a] using F.idx (x:=k) trivial t.1 (by intros;trivial)
  have hh : (t.1.map (sh p d)).headD 0=t.1.headD 0 :=
    (F.head t).trans (if_pos (by change hd t≤cutLo t at h;omega))
  unfold apEntry
  simp only [F.last,hh,mem,idx,F.get,u.own]
  unfold cutHi at l
  have lt : fromEnd t.1 (t.2+2)<p := b.1.trans l
  simp only [sh,if_pos l,if_pos lt,if_neg (not_lt.mpr hi)]
  unfold cutLo cutHi at b
  split_ifs <;> simp only [Option.map_some,Option.some.injEq,Option.map_none,sh] <;>
    first | omega | split_ifs <;> omega

theorem span_before (sub : H<+:W) (l : cutHi t≤H.length) (u : RowAt i t) :
    spanRows W t=spanRows H t := by
  obtain ⟨U,rfl⟩ := sub
  have b := cuts u
  rw [spanRows,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]
  rfl

theorem shift_before_mirror (v : Valid (H++B++[t])) (sub : H<+:K)
    (lo : 3≤p) (eq : H.length+1=p) (l : cutHi t<p)
    (fit : Fits (mapRow (sh p d) t)
      (spanRows (K++B.map (mapRow (sh p d))) (mapRow (sh p d) t))) :
    Fits t (spanRows (H++B) t) ∧
    (spanRows (K++B.map (mapRow (sh p d))) (mapRow (sh p d) t)).map
      (mapRow (act (mapRow (sh p d) t))) =
      ((spanRows (H++B) t).map (mapRow (act t))).map (mapRow (sh p d)) := by
  have u := rowAt_last v
  have b := cuts u
  have F := shift_ren lo d
  have cl : cutLo (mapRow (sh p d) t)=cutLo t := (F.last _ _).trans (if_pos (by change cutLo t<p;omega))
  have ch : cutHi (mapRow (sh p d) t)=cutHi t := (F.last _ _).trans (if_pos l)
  have span : spanRows (K++B.map (mapRow (sh p d))) (mapRow (sh p d) t)=
      spanRows (H++B) t := by
    unfold spanRows
    rw [cl,ch]
    exact (span_before (sub.trans (List.prefix_append ..)) (by omega) u).trans
      (span_before (List.prefix_append ..) (by omega) u).symm
  rw [span] at fit ⊢
  have ok (q) (m : q∈spanRows (H++B) t) (k) (mk : k∈q.1) :
      ∃ z, apEntry t.1 t.2 k=some z ∧
        apEntry (t.1.map (sh p d)) t.2 k=some (sh p d z) := by
    obtain ⟨z,hz⟩ := fit q m k mk
    change apEntry (t.1.map (sh p d)) t.2 k=some z at hz
    have le : k≤cutHi t := by
      unfold apEntry at hz
      erw [F.last,sh,if_pos l] at hz
      split at hz
      · contradiction
      exact le_of_not_gt (by assumption)
    rw [shift_before_entry u lo l (by rw [List.length_append];omega) k (by omega)] at hz ⊢
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨_,ha,by rw [ha];rfl⟩
  refine ⟨fun q m k mk=>by obtain ⟨z,g,_⟩ := ok q m k mk;exact ⟨z,g⟩,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro q m
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro k mk
  obtain ⟨z,g,h⟩ := ok q m k mk
  simp only [Function.comp_apply,act_eq u g]
  have u' : RowAt ((H++B).length+1+d) (mapRow (sh p d) t) := by
    refine ⟨u.increasing.map _ (fun _ _ a=>shift_mono _ _ a),by simpa [mapRow] using u.nontrivial,
      ?_,?_,by simpa [mapRow] using u.step⟩
    · rw [mapRow,F.last,u.own,sh,if_neg (by simp;omega)]
    rw [mapRow,F.last,u.next,sh,if_neg (by simp;omega)]
    omega
  exact act_eq u' h

#print axioms shift_before_entry
#print axioms span_before
#print axioms shift_before_mirror
end LogicUnity.Lanes.AstraA8.Transform

