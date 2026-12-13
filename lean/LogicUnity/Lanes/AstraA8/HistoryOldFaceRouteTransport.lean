import LogicUnity.Lanes.AstraA8.HistoryCompletedArchiveFace

/-! A physical face number is not a transport law.
The old route is an initial segment of the increasing
completion chain, however. Only the number of old
route entries reached by the selected face matters. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {H K B : Pat} {f : ℕ→ℕ} {r : R} {L : ℕ→Prop} {x : ℕ}

private theorem take_filter_low (l : List ℕ) (bound k : ℕ) (ord : l.Pairwise (·≤·)) :
    (l.take k).filter (fun x=>decide (x≤bound))=(l.filter (fun x=>decide (x≤bound))).take k := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ordered,rest⟩ := List.pairwise_cons.mp ord
    cases k with
    | zero => simp
    | succ k =>
      have tail := ih k rest
      by_cases yes : a≤bound
      · simp only [List.take_succ_cons,List.filter_cons,decide_eq_true_eq.mpr yes,if_true,tail]
      have empty : l.filter (fun x=>decide (x≤bound))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro y mem
        exact fun hit=>yes ((ordered _ mem).trans (decide_eq_true_eq.mp hit))
      simp [yes,tail,empty]

theorem names_increasing (v : Valid B) (fit : gapHi r≤B.length) :
    (names B r).Pairwise (·≤·) := by
  unfold names
  exact List.pairwise_reverse.mpr ((inserted_desc v (lo:=gapLo r) fit).1.imp (fun z=>z.le))

/-- Transport a prefix by its old depth, even
when the two increasing routes have different
lengths past the old part. -/
theorem filtered_route_prefix_transport {S T : Row} {h k u z : ℕ}
    (sortedS : S.Pairwise (·≤·)) (sortedT : T.Pairwise (·≤·))
    (routes : T.filter (fun y=>decide (y≤k))=(S.filter (fun y=>decide (y≤h))).map f)
    (depth : min u (S.filter (fun y=>decide (y≤h))).length=
      min z (S.filter (fun y=>decide (y≤h))).length) :
    (T.take z).filter (fun y=>decide (y≤k))=((S.take u).filter (fun y=>decide (y≤h))).map f := by
  rw [take_filter_low _ _ _ sortedT,take_filter_low _ _ _ sortedS,routes,←List.map_take]
  let old := S.filter (fun y=>decide (y≤h))
  have trim (n : ℕ) : old.take n=old.take (min n old.length) := by
    rw [←List.take_take,List.take_length]
  change (old.take z).map f=(old.take u).map f
  rw [trim z,trim u,depth]

/-- The old-route ledger supplies exactly the
prefix transport condition in the usual sparse
world interface. -/
theorem old_completion_routes_prefix_matched
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (routes : OldCompletionRoutes H K B f)
    (mem : r∈B) (awake : suitable r.1=true) (u z : ℕ)
    (same : min u ((names (H++B) r).filter (fun x=>decide (x≤H.length))).length=
      min z ((names (H++B) r).filter (fun x=>decide (x≤H.length))).length) :
    (((names (K++B.map (mapRow f)) (mapRow f r)).take z).filter (fun x=>decide (x≤K.length)))=
      ((((names (H++B) r).take u).filter (fun x=>decide (x≤H.length))).map f) := by
  obtain ⟨i,hi,a⟩ := List.getElem_of_mem (List.mem_append_right H mem)
  obtain ⟨j,hj,b⟩ := List.getElem_of_mem (List.mem_append_right K (List.mem_map_of_mem (f:=mapRow f) mem))
  have tag : RowAt (i+1) r := a ▸ v.rows i hi
  have other : RowAt (j+1) (mapRow f r) := b ▸ w.rows j hj
  have oa : suitable (mapRow f r).1=true := by simpa [mapRow,suitable] using awake
  have hfit : gapHi r≤(H++B).length := by have := (gap_bounds tag awake).2.1;omega
  have kfit : gapHi (mapRow f r)≤(K++B.map (mapRow f)).length := by
    have := (gap_bounds other oa).2.1
    omega
  exact filtered_route_prefix_transport (names_increasing v hfit) (names_increasing w kfit)
    (routes r mem awake) same

/-- Matched old depth, rather than equality of
physical indices or full insertion lists, preserves
every low reference at corresponding actual faces.
The source and target packets can be drawn from
different ordinary writer histories. -/
theorem old_field_at_matched_face {i j u z h k : ℕ} {S T : Row}
    (F : Ren h k L f) (tag : RowAt i r) (recv : RowAt j (mapRow f r))
    (sortedS : S.Pairwise (·≤·)) (sortedT : T.Pairwise (·≤·))
    (routes : T.filter (fun y=>decide (y≤k))=(S.filter (fun y=>decide (y≤h))).map f)
    (previous : x≤h) (moved : L x)
    (oldI : h ≤ i) (oldJ : k ≤ j)
    (fields : ∀ x∈r.1,L x)
    (routeNames : ∀ y∈S,y≤h → L y)
    (uLive : u≤S.length) (zLive : z≤T.length)
    (depth : min (u+1) (S.filter (fun y=>decide (y≤h))).length=
      min (z+1) (S.filter (fun y=>decide (y≤h))).length) :
    f x∈((compBlock (mapRow f r) j T).getD z ([],0)).1 ↔ x∈((compBlock r i S).getD u ([],0)).1 := by
  have fx := F.low moved previous
  rw [compBlock_getD_old recv (by omega),compBlock_getD_old tag (by omega),
    and_iff_right zLive,and_iff_right uLive]
  have once (y : ℕ) (ym : L y) : f y=f x → y=x := by
    intro eq
    rcases lt_trichotomy y x with lt|same|gt
    · exact ((F.lt ym moved lt).ne eq).elim
    · exact same
    exact ((F.lt moved ym gt).ne' eq).elim
  have oldOrd : f x∈(mapRow f r).1 ↔ x∈r.1 := by
    change f x∈r.1.map f ↔ x∈r.1
    constructor
    · rintro occ
      obtain ⟨y,ym,e⟩ := List.mem_map.mp occ
      exact once y (fields _ ym) e ▸ ym
    exact List.mem_map_of_mem
  apply or_congr oldOrd
  have routeEq := filtered_route_prefix_transport sortedS sortedT routes depth
  constructor
  · intro hit
    have small : f x∈(T.take (z+1)).filter (fun y=>decide (y≤k)) :=
      List.mem_filter.mpr ⟨hit,decide_eq_true_eq.mpr fx⟩
    rw [routeEq] at small
    obtain ⟨y,ys,e⟩ := List.mem_map.mp small
    obtain ⟨ys,below⟩ := List.mem_filter.mp ys
    exact once y (routeNames _ (List.mem_of_mem_take ys) (decide_eq_true_eq.mp below)) e ▸ ys
  · intro hit
    have small : f x∈((S.take (u+1)).filter (fun y=>decide (y≤h))).map f :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hit,decide_eq_true_eq.mpr previous⟩)
    rw [←routeEq] at small
    exact (List.mem_filter.mp small).1

#print axioms filtered_route_prefix_transport
#print axioms old_completion_routes_prefix_matched
#print axioms old_field_at_matched_face
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
