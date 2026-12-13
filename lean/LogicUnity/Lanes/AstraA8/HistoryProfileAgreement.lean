import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemand
import LogicUnity.Lanes.AstraA8.HistoryProfileTrim

/-! Saved addresses alone do not carry a completion route. A certified
profile at each used root is sufficient, and those profiles persist
when the underlying prefix is retained. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {P Q H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {lo hi : ℕ} {r : R}

theorem profile_prefix_eq (v : Valid P) (p : P<+:Q) (fit : hi≤P.length) :
    Profile P hi=Profile Q hi := by
  have eq := RawSpineCompletion.chain_same
    (RawPersistentPrefix.prefix_take p (show P.length≤P.length from le_rfl))
    v (le_refl P.length) 0 hi hi fit
  unfold Profile
  rw [eq]

theorem takeWhile_map_supported (T : Row) (match_lt : ∀ x∈T, lo<x ↔ f lo<f x) :
    ((T.takeWhile (fun x=>decide (lo<x))).map f) =
      (T.map f).takeWhile (fun x=>decide (f lo<x)) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have m := match_lt a (by simp)
    by_cases h : lo<a
    · have h' := m.mp h
      have t := ih (fun _ e=>match_lt _ (List.mem_cons_of_mem _ e))
      simp only [List.takeWhile_cons,decide_eq_true h,if_true,List.map_cons,
        decide_eq_true h',t]
    have h' : ¬f lo<f a := fun yes=>h (m.mpr yes)
    simp [h,h']

theorem inserted_of_profile_agreement {a b : ℕ}
    (v : Valid P) (w : Valid Q) (aP : a<b) (bP : b≤P.length)
    (aQ : f a<f b) (bQ : f b≤Q.length)
    (profile : Profile Q (f b)=(Profile P b).map f)
    (compare : ∀ x∈Profile P b, a<x ↔ f a<f x) :
    inserted Q (f a) (f b)=(inserted P a b).map f := by
  rw [insertion_profile w aQ bQ,insertion_profile v aP bP,profile,
    takeWhile_map_supported _ compare]

/-- A width-independent completion route follows from a supported
profile match at the upper gap endpoint. The sparse action is ordered
only on those profile entries that the test actually retains. -/
theorem route_of_profile_agreement (F : Ren H.length K.length L f)
    (v : Valid P) (w : Valid Q) (m : r∈P) (mr : mapRow f r∈Q)
    (suit : suitable r.1=true) (lower : L (gapLo r))
    (cover : ∀ x∈Profile P (gapHi r),L x)
    (profile : Profile Q (f (gapHi r))=(Profile P (gapHi r)).map f) :
    Wide.Path Q (gapLo (mapRow f r)) (gapHi (mapRow f r)) ((names P r).map f).reverse := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem m
  have row := v.rows j hj
  rw [e] at row
  obtain ⟨k,hk,ek⟩ := List.getElem_of_mem mr
  have out := w.rows k hk
  rw [ek] at out
  have s := gap_bounds row suit
  have s' := gap_bounds out (by simpa [mapRow,suitable] using suit)
  have bP : gapHi r≤P.length := by omega
  have bQ : gapHi (mapRow f r)≤Q.length := by omega
  have loEq : gapLo (mapRow f r)=f (gapLo r) := by simp only [gapLo,mapRow,F.get]
  have hiEq : gapHi (mapRow f r)=f (gapHi r) := by simp only [gapHi,mapRow,F.get]
  have oldLo := s'.1
  have oldHi := bQ
  rw [loEq,hiEq] at s'
  rw [hiEq] at bQ
  have h := inserted_of_profile_agreement v w s.1 bP s'.1 bQ profile
    (fun x mx=>(F.cmp lower (cover _ mx)).symm)
  have eq : names Q (mapRow f r)=(names P r).map f := by
    rw [names,names,loEq,hiEq,h,List.map_reverse]
  exact (names_iff w oldLo oldHi).mp eq

#print axioms profile_prefix_eq
#print axioms inserted_of_profile_agreement
#print axioms route_of_profile_agreement
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
