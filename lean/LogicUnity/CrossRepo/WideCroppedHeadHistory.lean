import LogicUnity.CrossRepo.WideOuterHeadRank

/-! Reading a head history does not depend on unused rows
later than its last literal source. A valid stable prefix
also remains stable when cut back to an earlier prefix. -/
namespace LogicUnity.CrossRepo.WideCroppedHeadHistory

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideFirstHistory WideHeadHistory WideHeadRowTrace WideNativeEmptyLead
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy

theorem shorter_prefix {A P Q : Pat} (a : A<+:Q) (p : P<+:Q) (len : A.length≤P.length) : A<+:P := by
  have c := a.take P.length
  rw [List.take_of_length_le len,←List.prefix_iff_eq_take.mp p] at c
  exact c

theorem slice_crop {S : Slice} {P Q : Pat} (source : S.Present Q) (p : P<+:Q)
    (fit : S.stop≤P.length+1) : S.Present P := by
  obtain ⟨U,V,pos,eq⟩ := source
  have u : (U++S.rows)<+:Q := ⟨V,eq.symm⟩
  have len : (U++S.rows).length≤P.length := by
    simp only [Slice.stop,List.length_append] at fit ⊢
    omega
  obtain ⟨B,copy⟩ := shorter_prefix u p len
  exact ⟨U,B,pos,copy.symm⟩

theorem first_crop {P Q : Pat} {u v d : ℕ} (H : FirstHistory Q u v d)
    (p : P<+:Q) (len : v≤P.length) : FirstHistory P u v d := by
  induction H with
  | native lo uv first =>
    exact .native lo uv (slice_crop first p (by simp [Slice.stop]; omega))
  | shifted prev lo hi read ih =>
    exact .shifted (ih (by omega)) lo hi (slice_crop read p (by simp [Slice.stop]; omega))

theorem history_crop {P Q : Pat} {u v d : ℕ} (H : History Q u v d)
    (p : P<+:Q) (len : v+1≤P.length) : History P u v d := by
  induction H with
  | native lo uv first last =>
    exact .native lo uv (slice_crop first p (by simp [Slice.stop]; omega))
      (slice_crop last p (by simp [Slice.stop]; omega))
  | shifted prev lo hi both ih =>
    exact .shifted (ih (by omega)) lo hi (slice_crop both p (by simp [Slice.stop]; omega))

theorem firstTrace_crop {P Q : Pat} {s t d : ℕ} (H : RowTrace Q s t d)
    (p : P<+:Q) (len : t≤P.length) : RowTrace P s t d := by
  cases H with
  | native => exact .native
  | history h => exact .history (first_crop h p len)

theorem leadTrace_crop {P Q : Pat} {s t k h : ℕ} (H : LeadTrace Q s t k h)
    (p : P<+:Q) (len : t+1≤P.length) : LeadTrace P s t k h := by
  cases H with
  | native => exact .native
  | history h => exact .history (history_crop h p len)

theorem predecessor_prefix {P Q : Pat} (p : P<+:Q) {x : ℕ} (hx : 0<x) (len : x≤P.length) :
    predecessor Q x=predecessor P x := by
  unfold predecessor
  have a : x-1<P.length := by omega
  have b : x-1<Q.length := a.trans_le p.length_le
  rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b,p.getElem a]
  rfl

theorem stable_prefix {P Q : Pat} (p : P<+:Q) (vp : Valid P) (vq : Valid Q) (good : Stable Q) :
    Stable P := by
  intro D r hr suit
  obtain ⟨i,idx,eq⟩ := List.getElem_of_mem hr
  have v := vp.rows i idx
  rw [eq] at v
  obtain ⟨lt,hi,_,_⟩ := gap_bounds v suit
  have prev := (triv_iff_predecessor vq lt (by have := p.length_le; omega)).mp
    (by simpa only [List.append_nil] using good [] r (p.sublist.subset hr) suit)
  apply triv_of_predecessor lt
  rwa [predecessor_prefix (List.prefix_append P D) (by omega) (by omega),
    ←predecessor_prefix p (by omega) (by omega)]

end LogicUnity.CrossRepo.WideCroppedHeadHistory
