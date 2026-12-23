import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
/-!
# CROSS-ROOT: every valid tape stands once in the list of `OpsCount`, and the numbers up to six rows

`tapes_iff` says which tapes are in the list `tapes k`, and `count5` is the length of a list. Here:
* **`tapes_nodup`**: no tape stands twice in `tapes k`, for every `k`.
* **`valid_ncard`**: so the length of `tapes k` is the number of valid tapes with `k+2` rows.
* **`valid_counts`**: these numbers are 1, 7, 112, 4032 and 318528 for two to six rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed

theorem subs_nodup : ∀ n, (subs n).Nodup
  | 0 => List.nodup_singleton _
  | n+1 => by
    rw [subs]
    refine List.Nodup.append (subs_nodup n) ((subs_nodup n).map fun a b h => List.append_cancel_right h) fun s a b => ?_
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
    exact Nat.lt_irrefl n (((subs_iff n _).mp a).2 n (List.mem_append_right _ (List.mem_singleton_self n)))

theorem rowsAt_nodup (i : ℕ) : (rowsAt i).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun s _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2,?_⟩)
  refine (subs_nodup i).imp fun {s t} ne r a b => ?_
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨m,_,e⟩ := List.mem_map.mp b
  exact ne (List.append_cancel_right (Prod.mk.inj e).1).symm

/-- **No valid tape stands twice in the list.** -/
theorem tapes_nodup : ∀ k, (tapes k).Nodup
  | 0 => List.nodup_singleton _
  | k+1 => by
    refine List.nodup_flatMap.mpr ⟨fun P _ => (rowsAt_nodup _).map fun a b h => List.singleton_inj.mp (List.append_cancel_left h),?_⟩
    refine (tapes_nodup k).imp fun {P Q} ne R a b => ?_
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨s,_,e⟩ := List.mem_map.mp b
    exact ne (List.append_inj_left' e rfl).symm

theorem tapes_len (k : ℕ) : (tapes (k+1)).length = (tapes k).length * (rowsAt (k+3)).length := by
  rw [tapes,List.length_flatMap]
  simp

/-- **The length of the list is the number of valid tapes with `k+2` rows.** -/
theorem valid_ncard (k : ℕ) : {P : Pat | Valid P ∧ P.length = k+2}.ncard = (tapes k).length := by
  have e : {P : Pat | Valid P ∧ P.length = k+2} = ((tapes k).toFinset : Set Pat) := by
    ext P
    rw [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,tapes_iff]
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup (tapes_nodup k)]

/-- **The numbers of valid tapes with two to six rows.** -/
theorem valid_counts : {P : Pat | Valid P ∧ P.length = 2}.ncard = 1 ∧ {P : Pat | Valid P ∧ P.length = 3}.ncard = 7 ∧
    {P : Pat | Valid P ∧ P.length = 4}.ncard = 112 ∧ {P : Pat | Valid P ∧ P.length = 5}.ncard = 4032 ∧
    {P : Pat | Valid P ∧ P.length = 6}.ncard = 318528 := by
  have r3 : (rowsAt 3).length = 7 := by decide +kernel
  have r4 : (rowsAt 4).length = 16 := by decide +kernel
  have r5 : (rowsAt 5).length = 36 := by decide +kernel
  have r6 : (rowsAt 6).length = 79 := by decide +kernel
  have t0 : (tapes 0).length = 1 := rfl
  have t1 : (tapes 1).length = 7 := by rw [tapes_len,t0,r3]
  have t2 : (tapes 2).length = 112 := by rw [tapes_len,t1,r4]
  have t3 : (tapes 3).length = 4032 := by rw [tapes_len,t2,r5]
  have t4 : (tapes 4).length = 318528 := by rw [tapes_len,t3,r6]
  exact ⟨(valid_ncard 0).trans t0,(valid_ncard 1).trans t1,(valid_ncard 2).trans t2,(valid_ncard 3).trans t3,(valid_ncard 4).trans t4⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count.valid_counts
