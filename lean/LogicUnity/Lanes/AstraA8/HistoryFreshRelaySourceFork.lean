import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturn

/-! A literal return to the old head is not one
unqualified descent or advance. Its source either
rewinds unchanged below the first lower cut or uses
the sole advertised new Fresh target. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {W B : Pat} {q r t : R}

def RelaySourceFork (q r : R) (p : ℕ) : Prop :=
  (p<cutLo q ∧ act r p=p) ∨
    (p=cutLo q ∧ act r p=History.receiving r ∧ cutHi q<act r p)

/-- All supported external sources of the step-three
relay have an exact fork, not a numerical bound. -/
theorem relay_source_fork {n p : ℕ} (row : RowAt n r)
    (width : r.1.length=6) (step : r.2=3) (high : 3≤hd r)
    (head : hd r=cutLo q) (source : cutLo r=cutHi q)
    (external : p<cutLo r) (dom : Dom r p) :
    RelaySourceFork q r p := by
  have good := step_three_old_read row width step external dom
  have le : p≤cutLo q := head ▸ good.1
  rcases le.eq_or_lt with equal|earlier
  · have upper := History.step_three_upper row width step high
    have cutR := (cuts row).1.trans upper.2.2
    have actEq : act r p=History.receiving r := by
      rw [good.2,replaceHead,if_pos (equal.trans head.symm)]
    exact .inr ⟨equal,actEq,by rw [←source,actEq];exact cutR⟩
  exact .inl ⟨earlier,Loose.fix row (head.symm ▸ earlier)⟩

/-- A genuine old-head bounce must come from the old
right archive. Its source is either an old left rewind
or an advance past the first upper cut. The premise on
the original donor stamp lets this conclusion survive
internal native moves before the external exit. -/
theorem marked_relay_bounce_fork
    (v : Valid W) (start : Valid (W++[q])) (placed : Valid (W++B))
    (next : Valid (W++B++[r])) (high : 3≤hd q)
    (width : q.1.length=6) (step : q.2=2) (fit : Fits q (spanRows W q))
    (copies : B⊆(spanRows W q).map (mapRow (act q)))
    (rHead : hd r=cutLo q) (rSource : src r=History.receiving q)
    (rWidth : r.1.length=6) (rStep : r.2=3) (rFit : Fits r (spanRows (W++B) r))
    {p b : ℕ} {shape : Stamp}
    (origin : Unbounded.ActualDonorOrigin (W++B) r p b shape)
    (bounce : hd q≤b) (earlier : b<hd r) (external : p<cutLo r) :
    (∃ u∈W.drop (cutHi q-1),src u=p ∧ hd u=b ∧ stamp u=shape) ∧ RelaySourceFork q r p := by
  have loc := marked_relay_return_right_archive v start placed next high width step fit copies rHead rSource origin earlier
  have rBig : 3≤hd r := by
    rw [rHead]
    exact high.trans (head_le_cut (rowAt_last start).increasing (rowAt_last start).step_fits)
  have rCut : cutLo r=cutHi q := by
    have e : src r=cutLo r := if_neg (by omega)
    exact e.symm.trans (rSource.trans (step_two_target_eq_upper width step))
  obtain ⟨u,mu,owner,_,_⟩ := origin
  obtain ⟨i,row⟩ := row_mem placed (sub_span mu)
  have atU := rFit.dom _ mu _ (src_mem row)
  rw [owner] at atU
  exact ⟨loc.resolve_left (not_lt.mpr bounce),
    relay_source_fork (rowAt_last next) rWidth rStep rBig rHead rCut external atU⟩

#print axioms relay_source_fork
#print axioms marked_relay_bounce_fork
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
