import LogicUnity.CrossRepo.WideHeaderTicket
import LogicUnity.CrossRepo.RawLiteralReach

/-! The atom-to-caller rank identity has an actual raw
witness: a positive fan, then deletion of its two atoms. -/
namespace LogicUnity.CrossRepo.WideHeaderRawPrimitive

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmAtom WideBareWarmTile
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderTileView
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace RawLiteralReach

theorem lone_atom_reaches {P : Pat} {s t p H : ℕ} (B : Fault P s t p H)
    {u v j : ℕ} (ph : p≤H) (hu : H<u) (uv : u<v) (vj : v+1<j)
    (addr : P.length+1=j) (baseP : base<+:P) :
    Reaches ((P++[atomAt s t p H u v j])++[nodeRow j (j+1)]) P := by
  let W := [atomAt s t p H u v j]
  have st := B.headSmall
  have tp := B.bad_after.trans B.bad_before
  have bound : ∀ r∈W,∀ x∈r.1,x≤j+W.length := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [atomAt,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [W,List.length_cons,List.length_nil]
    omega
  have len : 2≤P.length := baseP.length_le
  have lim : case ((P++W)++[nodeRow j (j+1)])=.limit := by
    obtain ⟨D,eq⟩ := baseP.trans (List.prefix_append P W)
    rw [←eq,case_node]
    simp [show j≠0 by omega]
  have e := E_suffix addr (show 3≤j by omega) (by simp [W] : 0<W.length) bound (j+1) 1
  have img := replicas_layout st tp ph hu uv vj bound (2^1)
  change E ((P++W)++[nodeRow j (j+1)]) 1=some _ at e
  rw [img] at e
  exact (Reaches.openAt (m:=0) lim e).trans
    (replay_reaches (replicas_return B ph hu uv vj len (2^1)))

theorem tile_zero_reaches {k : ℕ} (T : Tile k) :
    Reaches (T.pattern 0) T.stamp.atomPrefix := by
  have anchors := T.stamp.anchors
  simpa only [Tile.pattern,Tile.band,blocks,List.append_nil,WideBareWarmTile.width,
    Nat.mul_zero,Nat.add_zero,Tile.atom] using
      lone_atom_reaches T.fault anchors.1.le anchors.2 T.chart.head_order
        T.chart.parent_gap T.stamp.addr T.baseBefore

theorem zero_reaches {r : ℕ} {root : Tag} (X : Active r root) (h : X.words=0) :
    Reaches X.pattern (X.caller h).pattern := by
  have move : X.pattern=X.tile.pattern 0 := congrArg X.tile.pattern h
  rw [move]
  have e : (X.caller h).pattern=X.tile.stamp.atomPrefix := X.base.shape.symm
  rw [e]
  exact tile_zero_reaches X.tile

end LogicUnity.CrossRepo.WideHeaderRawPrimitive

#print axioms LogicUnity.CrossRepo.WideHeaderRawPrimitive.zero_reaches
