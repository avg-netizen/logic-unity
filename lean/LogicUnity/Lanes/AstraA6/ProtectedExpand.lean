import LogicUnity.Lanes.AstraA6.GapCompletion

/-! Fundamental branches with their pointer in the protected suffix. -/
namespace LogicUnity.Lanes.AstraA6.ProtectedExpand

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open GapCopy GapSeam

theorem copied_retains {P Q : Pat} {r : Row × ℕ} (h : copied (P++[r]) = some Q) :
    P <+: Q := by
  unfold copied at h
  split at h
  · contradiction
  split at h
  · contradiction
  · unfold copiedWith at h
    split at h
    · contradiction
    · obtain ⟨C,_,he⟩ := Option.map_eq_some_iff.mp h
      exact ⟨C,by simpa only [List.dropLast_concat] using he⟩

theorem Estep_retains {a : ℕ} {P Q : Pat} (e : Estep a P = some Q) : P <+: Q :=
  copied_retains e

theorem Estep_frame (U D B : Pat) (a : ℕ)
    (Ulen : 2 ≤ U.length) (ha : U.length+1 ≤ a) (inP : a ≤ (U++B).length+1) :
    let f := sh (U.length+1) D.length
    Estep (f a) (frame U D B) =
      (Estep a (U++B)).map (fun q => frame U D (q.drop U.length)) := by
  let P := U++B
  let f := sh (U.length+1) D.length
  let t : Row := [a,P.length+1,P.length+2]
  have e := copied_internal (D:=D) (B:=B) (t:=t) (l:=1) Ulen
      (by simp [t]) (by exact ha) (by exact inP) (by rfl) (by rfl)
  have ht : t.map f=[f a,(frame U D B).length+1,(frame U D B).length+2] := by
    rw [frame_length]
    simp only [t,List.map_cons,List.map_nil,List.cons.injEq,true_and,f,sh]
    split_ifs <;> simp [P] at * <;> omega
  dsimp only at e
  change copied (frame U D B ++ [(t.map f,1)]) = _
    at e
  rw [ht] at e
  exact e

theorem Eiter_frame (U D B : Pat) (a m : ℕ)
    (Ulen : 2 ≤ U.length) (ha : U.length+1 ≤ a) (inP : a ≤ (U++B).length+1) :
    let f := sh (U.length+1) D.length
    Eiter (f a) m (frame U D B) =
      (Eiter a m (U++B)).map (fun q => frame U D (q.drop U.length)) := by
  let f := sh (U.length+1) D.length
  induction m generalizing B with
  | zero => simp [Eiter]
  | succ m ih =>
    change (Estep (f a) (frame U D B)).bind (Eiter (f a) m) =
      ((Estep a (U++B)).bind (Eiter a m)).map (fun q => frame U D (q.drop U.length))
    rw [Estep_frame U D B a Ulen ha inP]
    cases e : Estep a (U++B) with
    | none => rfl
    | some P =>
      have kep := Estep_retains e
      have bound : a ≤ P.length+1 := by have := kep.length_le; omega
      obtain ⟨C,eq⟩ := (List.prefix_append U B).trans kep
      rw [←eq] at bound
      rw [←eq]
      simp only [Option.map_some,Option.bind_some,List.drop_left]
      exact ih C bound

theorem case_frame_node (U D B : Pat) (hbase : base <+: U) (a j : ℕ)
    (hi : U.length+1 ≤ j) :
    let f := sh (U.length+1) D.length
    mapRow f (nodeRow a j) = nodeRow (f a) (f j) ∧
    Raw.case (frame U D B ++ [nodeRow (f a) (f j)]) =
      Raw.case ((U++B)++[nodeRow a j]) := by
  let f := sh (U.length+1) D.length
  have h3 : 3 ≤ U.length+1 := by
    have := hbase.length_le
    change 2 ≤ _ at this
    omega
  have fa : f a = 0 ↔ a = 0 := by
    unfold f sh
    split_ifs <;> omega
  have fj : f (j+1) = f j+1 := by
    unfold f sh
    rw [if_neg (by omega : ¬ j < U.length+1),if_neg (by omega : ¬ j+1 < U.length+1)]
    omega
  change mapRow f (nodeRow a j) = nodeRow (f a) (f j) ∧
    Raw.case (frame U D B ++ [nodeRow (f a) (f j)]) =
      Raw.case ((U++B)++[nodeRow a j])
  constructor
  · simp only [nodeRow,fa]
    split <;> simp only [mapRow,List.map_cons,List.map_nil,fj]
    all_goals simp [f,sh,show 0 < U.length+1 by omega,
      show 1 < U.length+1 by omega,show 2 < U.length+1 by omega, *]
  · obtain ⟨T,rfl⟩ := hbase
    have L : frame (base++T) D B = base ++ ((T++D)++B.map (mapRow f)) := by
      simp [frame,List.append_assoc,f]
    rw [L,case_node]
    change _ = Raw.case ((base++T)++B++[nodeRow a j])
    rw [List.append_assoc base T B,case_node]
    simp only [fa]

theorem E_frame_node (U D B : Pat) (a j m : ℕ)
    (Ulen : 2 ≤ U.length) (ha : U.length+1 ≤ a) (hj : a ≤ (U++B).length+1) :
    let f := sh (U.length+1) D.length
    E (frame U D B ++ [nodeRow (f a) (f j)]) m =
      (E ((U++B)++[nodeRow a j]) m).map (fun q => frame U D (q.drop U.length)) := by
  let f := sh (U.length+1) D.length
  have z : a ≠ 0 := by omega
  have fz : f a ≠ 0 := by unfold f sh; split <;> omega
  change E (frame U D B ++ [nodeRow (f a) (f j)]) m = _
  simp only [nodeRow,z,fz,if_false,E_concat]
  exact Eiter_frame U D B a m Ulen ha hj

end LogicUnity.Lanes.AstraA6.ProtectedExpand
