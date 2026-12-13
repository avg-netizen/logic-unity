import LogicUnity.Lanes.AstraA8.HistoryArchivedSavedWorlds
import LogicUnity.Lanes.AstraA8.HistoryPacketReturn

/-! Pay an actual, possibly moving old-source M using its earlier
saved block and the actual quiet-return guards. Unlike a whole
archive comparison, no unused old predecessor is a premise. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R}

def QuietRead (W : Pat) (q : R) : Prop :=
  ∀ r∈spanRows W q, suitable r.1=true → gapHi r∈inputs q →
    predecessor W (act q (gapHi r))≤act q (gapLo r)

theorem Real.paid_moving_quiet (u : Real Complete (cutLo q::Γ) W)
    (recv : Real Complete (Γ.map (act q)) W)
    (v : Valid (W++[q])) (s : Stable W) (high : 3≤hd q)
    (fit : Fits q (spanRows W q)) (named : ∀ x∈Γ,Dom q x)
    (guard : QuietRead W q) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    M (W++[q])=some Y ∧ Complete Y ∧
      Real Complete (Γ.map (act q)) Y ∧ Receipts Y (Γ.map (act q))=Receipts W (Γ.map (act q)) := by
  intro Y
  obtain ⟨_,lo,bound,_,whole⟩ := pushed.mp u
  let H := W.take (cutLo q-1)
  let B := spanRows W q
  have len : H.length+1=cutLo q := by unfold H;rw [List.length_take];omega
  have start := act_ren (rowAt_last v) high
  have F : Ren H.length W.length (Dom q) (act q) := by
    rw [show H.length=cutLo q-1 by omega]
    simpa using start
  have pin : act q (cutLo q)=W.length+1 := by
    rw [←len,F.shift _ (by omega)];have := F.le;omega
  have on : OnRows (Dom q) B := fun _ m _ mx=>fit.dom _ m _ mx
  have cert := (whole.pre (List.take_prefix ..)).map_ren
    (by rw [←len,Nat.add_sub_cancel];exact F) lo named on
  rw [pin] at cert
  have cp : copied (W++[q])=some Y := copied_of_fits v high fit
  have run : M (W++[q])=some Y := (literal_quiet_return v s high fit guard).trans cp
  have out : Complete Y := ⟨copied_valid v cp,RawStableSweep.M_stabilizes v run⟩
  have real : Real Complete (Γ.map (act q)) Y := recv.extend complete_policy cert out
  have vW := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    recv.base.1) (List.prefix_append ..)
  have stay (i : ℕ) (m : i∈Γ.map (act q)) : i≤W.length := by
    obtain ⟨_,_,_,endAt,_,_⟩ := recv.split_saved m
    exact endAt
  exact ⟨run,out,real,receipts_persist vW (List.prefix_append ..) stay⟩

theorem Real.rank_paid_moving_quiet (u : Real Complete (cutLo q::Γ) W)
    (recv : Real Complete (Γ.map (act q)) W)
    (v : Valid (W++[q])) (s : Stable W) (high : 3≤hd q)
    (caseM : Raw.case (W++[q])=.M) (named : ∀ x∈Γ,Dom q x)
    (guard : QuietRead W q) : Ranked (W++[q]) := by
  have fit := fits_of_copy v high (by
    intro bad
    unfold Raw.case at caseM
    split at caseM
    · contradiction
    · simp at caseM)
  obtain ⟨run,_,out,_⟩ := u.paid_moving_quiet recv v s high fit named guard
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Y ⟨k,m⟩
  rw [step_M caseM run m]
  exact out.base.2

/-- Once the required receiving saves are available, an unranked
actual old-source M must activate at least one exact seam test.
The failed test is specific to a suitable row actually copied. -/
theorem Real.unranked_paid_moving_opens_gap (u : Real Complete (cutLo q::Γ) W)
    (recv : Real Complete (Γ.map (act q)) W)
    (v : Valid (W++[q])) (s : Stable W) (high : 3≤hd q)
    (caseM : Raw.case (W++[q])=.M) (named : ∀ x∈Γ,Dom q x)
    (bad : ¬Ranked (W++[q])) :
    ∃ r∈spanRows W q, suitable r.1=true ∧ gapHi r∈inputs q ∧
      act q (gapLo r)<predecessor W (act q (gapHi r)) := by
  have no : ¬QuietRead W q := fun guard=>bad (u.rank_paid_moving_quiet recv v s high caseM named guard)
  unfold QuietRead at no
  push Not at no
  exact no

#print axioms Real.paid_moving_quiet
#print axioms Real.unranked_paid_moving_opens_gap
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
