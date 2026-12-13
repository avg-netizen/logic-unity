import LogicUnity.Lanes.AstraA8.RemoteCopy

/-! One full duplicate of an arbitrary suffix subsumes the partial
copies after any number of identical blocks. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {Z P H K T V W B : Pat} {r t q : R} {a b c p d e i j n : ℕ}

def Squares :=
  ∀ H U : Pat, 2≤H.length → Six (H++U) → Ranked (H++U) →
    Ranked (H++U++U.map (mapRow (sh (H.length+1) U.length)))

theorem square_six (lo : 2≤H.length) (s : Six (H++V)) :
    Six (H++V++V.map (mapRow (sh (H.length+1) V.length))) := by
  have fr : Ren H.length (H++V).length (fun _=>True) (sh (H.length+1) V.length) := by
    rw [List.length_append]
    exact shift_ren (Nat.succ_le_succ lo) _
  refine ⟨valid_concat s.1 s.1,clean_app s.2.1 ?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact fr.nice (clean_tail s.1 s.2.1 lo q hq) (fun _ _=>trivial)
  intro r hr
  rcases List.mem_append.mp hr with m|m
  · exact s.2.2 r m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  simpa only [mapRow,List.length_map] using s.2.2 q (List.mem_append_right _ hq)

theorem squares_iff : AllCrossings ↔ Squares := by
  rw [AllCrossings,replicas_iff]
  constructor
  · intro h H U lo s a
    have v := square_six lo s
    apply (ranked_iff_acc v.1).mpr
    exact h (H.length+1) H (H++U) U U.length ⟨Nat.succ_le_succ lo,rfl,List.length_append,
      ⟨U,1,le_rfl,List.prefix_refl _,(rep_first ..).symm,by omega⟩,
      List.prefix_refl _,s,(ranked_iff_acc s.1).mp a,v⟩
  intro h p H K V d r
  obtain ⟨l,rfl,len,_,⟨T,eq⟩,s,a,_⟩ := r
  rw [List.append_assoc] at eq
  subst K
  rw [List.length_append] at len
  have e : d=(V++T).length := by omega
  subst d
  have v := square_six (by omega) s
  have out := (ranked_iff_acc v.1).mp (h _ _ (by omega) s ((ranked_iff_acc s.1).mpr a))
  apply acc_pre v.1 v.2.1 out (s.1.starts.trans (List.prefix_append ..))
  rw [List.map_append,List.prefix_append_right_inj]
  exact List.prefix_append ..

#print axioms square_six
#print axioms squares_iff
end LogicUnity.Lanes.AstraA8.Transform
