import LogicUnity.Lanes.AstraA8.HistoryFreshRelayAncestor

/-! The gap is enforced by the copy action's literal
support, not by the tape remaining the exact initial
copy. It survives arbitrary native continuation and
sparse reindexing of the saved context. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {K V : Pat} {q r t : R} {g : ℕ→ℕ} {n i a b : ℕ}

def HeadGap (V : Pat) (a b : ℕ) : Prop :=
  ∀ t∈V,hd t<a ∨ b≤hd t

/-- Every supported intermediate row has its head
strictly below the old head or at/above the lower
cut after the first action. No direct-copy assumption
is necessary. -/
theorem head_gap_of_action (row : RowAt n q) (high : 3≤hd q)
    (sup : OnRows (Dom q) V) :
    HeadGap (V.map (mapRow (act q))) (hd q) (cutLo q) := by
  intro t mt
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mt
  rw [(act_ren row high).head]
  by_cases early : hd u<hd q
  · exact .inl (by rwa [Loose.fix row early])
  have dom : Dom q (hd u) := by
    unfold hd
    cases e : u.1 with
    | nil =>
      rw [List.headD_nil]
      exact (act_ren row high).small _ (by decide)
    | cons x T => exact sup _ mu _ (by rw [e];simp)
  exact .inr (act_band row dom (by omega))

/-- Sparse reindexing preserves a head gap provided
its two endpoints are names in the test world. No
assumption on unnamed numbers in the gap is needed. -/
theorem HeadGap.sparse_map (gap : HeadGap V a b)
    (move : SparseMove Γ i V g) (na : Names Γ i V a) (nb : Names Γ i V b) :
    HeadGap (V.map (mapRow g)) (g a) (g b) := by
  intro t mt
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mt
  rw [move.ren.head]
  have name : Names Γ i V (hd u) := by
    unfold hd
    cases e : u.1 with
    | nil => exact .inl (by decide)
    | cons x T => exact .inr (.inr (.inr ⟨u,mu,by rw [e];simp⟩))
  rcases gap _ mu with small|large
  · exact .inl (move.lt name na small)
  exact .inr (le_of_not_gt ((move.ren.cmp name nb).not.mpr (not_lt.mpr large)))

theorem supported_sparse_relay_head_gap (row : RowAt n q) (high : 3≤hd q)
    (sup : OnRows (Dom q) V)
    (move : SparseMove Γ i (V.map (mapRow (act q))) g)
    (a : hd q∈Γ) (b : cutLo q∈Γ) :
    HeadGap (V.map (mapRow (g∘act q))) (g (hd q)) (g (cutLo q)) := by
  have h := (head_gap_of_action row high sup).sparse_map move
    (.inr (.inl a)) (.inr (.inl b))
  simpa only [List.map_map,show mapRow g ∘ mapRow (act q)=mapRow (g∘act q) by
    funext u; simp [mapRow,List.map_map]] using h

/-- In the exact current receiving tape the return
comes from its old archive, even if the newly written
part contains arbitrarily many reminted native rows. -/
theorem right_donor_of_head_gap {B : Pat}
    (v : Valid K) (v₁ : Valid (K++B))
    (pos : 0<cutLo r) (gap : HeadGap B a (hd r))
    (mt : t∈spanRows (K++B) r) (lo : a≤hd t) (hi : hd t<hd r) :
    t∈K.drop (cutLo r-1) := by
  have old : t∈K := (List.mem_append.mp (sub_span mt)).resolve_right
    (fun m=>(gap _ m).elim lo.not_gt hi.not_ge)
  have atCut : cutLo r≤fromEnd t.1 2 := by
    obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem mt
    obtain ⟨dj,e⟩ := span_get j jl
    rw [e,(v₁.rows _ dj).own]
    omega
  exact Five.in_drop v old atCut

/-- Right budget in the actual receiving archive:
once the returned upper cut is affine, the child has
strictly less right room than remains at the relay
cut in that world. This compares quantities within
one test, not numerical widths across test worlds. -/
theorem affine_bounce_shrinks_receiving_room {B : Pat}
    (v : Valid K) (v₁ : Valid (K++B)) (v₂ : Valid (K++B++[r]))
    (rHigh : 3≤hd r) (gap : HeadGap B a (hd r))
    (mt : t∈spanRows (K++B) r) (lo : a≤hd t) (hi : hd t<hd r)
    (affine : cutLo r≤cutHi t) :
    t∈K.drop (cutLo r-1) ∧ rightRoom (mapRow (act r) t)<K.length+1-cutLo r := by
  have hcut : hd r≤cutLo r :=
    head_le_cut (rowAt_last v₂).increasing (rowAt_last v₂).step_fits
  have pos : 0<cutLo r := by omega
  have old := right_donor_of_head_gap v v₁ pos gap mt lo hi
  refine ⟨old,?_⟩
  have addr := (Five.addr v (List.mem_of_mem_drop old)).2.1
  have start := Five.drop_addr v old
  have row := rowAt_last v₂
  let δ := (K++B).length+1-cutLo r
  have shift {x : ℕ} (l : cutLo r≤x) : act r x=x+δ := by
    rw [act,if_neg (by omega),row.own]
  have zero : act r 0=0 := (act_ren row rHigh).fix _ (by omega)
  have e : cutHi (mapRow (act r) t)=cutHi t+δ := by
    change fromEnd (mapRow (act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ zero]
    exact shift affine
  unfold rightRoom
  rw [e,RawNodeProjection.mapped_fromEnd _ zero,shift start]
  omega

/-- The bound is uniform in the sparse test and in the
supported native history that reached the relay. Both
anchors are tracked by their saved names, not by the
distance between them before reindexing. -/
theorem supported_sparse_advance_shrinks_room
    (row : RowAt n q) (qHigh : 3≤hd q) (sup : OnRows (Dom q) V)
    (move : SparseMove Γ i (V.map (mapRow (act q))) g)
    (a : hd q∈Γ) (b : cutLo q∈Γ)
    (v : Valid K)
    (placed : Valid (K++V.map (mapRow (g∘act q))))
    (next : Valid (K++V.map (mapRow (g∘act q))++[r]))
    (rHead : hd r=g (cutLo q)) (rHigh : 3≤hd r)
    (rWidth : r.1.length=6) (rStep : r.2=3)
    (fit : Fits r (spanRows (K++V.map (mapRow (g∘act q))) r))
    (mt : t∈spanRows (K++V.map (mapRow (g∘act q))) r)
    (lo : g (hd q)≤hd t) (hi : hd t<hd r) (advance : src t=hd r) :
    t∈K.drop (cutLo r-1) ∧ rightRoom (mapRow (act r) t)<K.length+1-cutLo r := by
  have gap := supported_sparse_relay_head_gap row qHigh sup move a b
  rw [←rHead] at gap
  have head : 3≤hd t := by
    have h := move.lt (.inl (show 2≤2 by decide)) (.inr (.inl a))
      (show 2<hd q by omega)
    rw [move.fix 2 (by decide)] at h
    omega
  exact affine_bounce_shrinks_receiving_room v placed next rHigh gap mt lo hi
    (relay_advance_has_affine_upper placed next rWidth rStep fit mt advance head)

#print axioms supported_sparse_relay_head_gap
#print axioms right_donor_of_head_gap
#print axioms supported_sparse_advance_shrinks_room

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
