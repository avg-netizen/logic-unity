import LogicUnity.Lanes.AstraA8.RetainedRead

/-! Count the old rows from the moving address inclusive. A caller
occurring anywhere in the repeat spends at least one such row. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

def Checked.distance (i : ℕ) (x : Checked) := x.op.K.length+1-x.op.f i

theorem WideCaller.image (w : WideCaller i y q) (l : i≤y.op.H.length)
    (late : y.op.H.length+1<y.op.f i) : y.op.f i∈q.1 := by
  obtain ⟨s,hi,_,_,f,len,_⟩ := w
  have u := rowAt_last s.1
  have h : hd q≤cutLo q := head_le_cut u.increasing u.step_fits
  rw [f] at late ⊢
  exact (act_old u (by omega) (by omega) (by omega)).2

theorem copies_origin (m : r∈RawTransientClosure.copies p B n) :
    ∃ t∈B, ∃ d, r=mapRow (sh p d) t := by
  induction n with
  | zero => simp [RawTransientClosure.copies] at m
  | succ n ih =>
    rcases List.mem_append.mp m with u|u
    · exact ih u
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp u
    exact ⟨t,mt,_,rfl⟩

theorem shift_not_lower (lo : 3≤p) (d : ℕ) : ¬Lower (p-1) t (mapRow (sh p d) t) := by
  rintro ⟨a,m,l,no,_⟩
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  rw [sh] at l no
  split_ifs at l no <;> first | contradiction | omega

theorem moving_distance {T : Pat} (kt : x.op.K<+:T)
    (v : Valid T) (u : RowAt (y.op.K.length+1) q)
    (lo : 3≤x.op.f i) (le : x.op.f i≤x.op.K.length)
    (far : T.length<y.op.f i) (hit : y.op.f i∈q.1)
    (h : BoundedFrom x.op.K.length (x.op.f i-1) q T)
    (m : q∈T.take (x.op.f i-1)++
      RawTransientClosure.copies (x.op.f i) (T.drop (x.op.f i-1)) n) :
    y.distance i<x.distance i := by
  have big := kt.length_le
  rcases List.mem_append.mp m with a|a
  · have b := (Five.addr v (List.mem_of_mem_take a)).2.1
    have old := u.own
    have small := u.entry_le hit
    unfold Checked.distance
    omega
  obtain ⟨t,mt,d,rfl⟩ := copies_origin a
  have pos := Five.drop_addr v mt
  have limit : fromEnd t.1 2≤x.op.K.length := by
    by_contra! hi
    have mem := Five.in_drop (a:=x.op.K.length+1) v (List.mem_of_mem_drop mt) hi
    rw [Nat.add_sub_cancel] at mem
    exact shift_not_lower lo d (h t mem)
  have own := u.own
  change fromEnd (t.1.map _) 2=_ at own
  rw [(shift_ren lo d).last,sh,if_neg (by omega)] at own
  obtain ⟨a,_,eq⟩ := List.mem_map.mp hit
  rw [sh] at eq
  unfold Checked.distance
  split_ifs at eq <;> omega

theorem MovingName.literal (e : MovingName i y x) (w : WideCaller i y q)
    (le : x.op.f i≤x.op.K.length) {T : Pat}
    (kt : x.op.K<+:T) (ty : T<+:y.op.K) (far : T.length<y.op.f i)
    (h : BoundedFrom x.op.K.length (x.op.f i-1) q T)
    (m : q∈T.take (x.op.f i-1)++
      RawTransientClosure.copies (x.op.f i) (T.drop (x.op.f i-1)) n) :
    y.distance i<x.distance i := by
  have v := w.1.1.prefix (x.test.right.trans kt) (ty.trans (List.prefix_append ..))
  have a := e.2.2.1
  have b := e.1.1.2.2.2.1
  have l := e.2.1
  have old := x.test.ren.baseLen
  rw [b] at l a old
  have := kt.length_le
  exact moving_distance kt v (rowAt_last w.1.1) (by omega) le far
    (w.image l (by omega)) h m

#print axioms WideCaller.image
#print axioms copies_origin
#print axioms shift_not_lower
#print axioms moving_distance
#print axioms MovingName.literal
end LogicUnity.Lanes.AstraA8.Transform
