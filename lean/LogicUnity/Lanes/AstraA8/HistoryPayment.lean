import LogicUnity.Lanes.AstraA8.HistoryHardFresh

/-! In clean width six, reclaiming the actual receiving suffix pays all
external names needed by a simple donor. The receiver can contain moving
rows, provided that its external calls are simple (or a block for it has
already been certified by another argument). -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {W : Pat} {q t : R}

def needsTarget (Γ : List ℕ) (W : Pat) (q : R) :=
  ∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧
    ∀ y∈Γ, y<act q (src t)

def receiving (q : R) := q.1.getD 3 0

theorem copyFits (s : Six (W++[q])) (high : 3≤hd q) (cs : Raw.case (W++[q])=.M) :
    Fits q (spanRows W q) := by
  apply fits_of_copy s.1 high
  intro no
  unfold Raw.case at cs
  split at cs
  · contradiction
  · simp [no] at cs

theorem right_prefix (u : Real Γ W) (s : Six (W++[q])) : Six W := by
  have b : Raw.base<+:W := List.prefix_of_prefix_length_le s.1.starts
    (List.prefix_append ..) (by simpa [Raw.base] using u.base.1)
  exact six_closed.pre s (List.prefix_append ..) b

structure TargetData (Γ : List ℕ) (W : Pat) (q : R) : Prop where
  head_lt : hd q<cutLo q
  head_save : hd q∈Γ
  cut_save : cutLo q∈Γ
  target_hi : 3≤receiving q
  target_le : receiving q≤W.length
  target_new : ∀ z∈Γ, z<receiving q

theorem targetData (u : Real Γ W) (s : Six (W++[q]))
    (save : Saved Γ q) (hi : 3≤hd q) (width : q.1.length=6)
    (fit : Fits q (spanRows W q)) (need : needsTarget Γ W q) : TargetData Γ W q := by
  obtain ⟨t,mt,ext,late,above⟩ := need
  have row := rowAt_last s.1
  have v := right_prefix u s
  obtain ⟨_,r⟩ := row_mem v.1 (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem r)
  have neq := (fresh_image row width dom ext late).1
  have lt : hd q<cutLo q := by
    by_contra! h
    have e := Loose.fix row (show src t<hd q by omega)
    omega
  have eq : src q=cutLo q := if_neg (by omega)
  have cut := save _ (src_mem row) (by rw [eq];omega) le_rfl
  rw [eq] at cut
  have up : act q (src t)≤W.length := (act_ren row hi).low dom (by omega)
  refine ⟨lt,save _ (head_mem row) hi (by rw [eq];omega),cut,?_,?_,?_⟩
  · unfold receiving;omega
  · unfold receiving;omega
  · rw [receiving,←neq]
    exact above

/-- The new address pays all actual unsaved external images, even though
an endpoint mentioned by the caller need not itself be a saved address. -/
theorem targets_paid (u : Real Γ W) (s : Six (W++[q]))
    (save : Saved Γ q) (hi : 3≤hd q) (width : q.1.length=6)
    (fit : Fits q (spanRows W q)) (need : needsTarget Γ W q) :
    ∀ t∈spanRows W q, ∀ x∈t.1, 3≤x → x<cutLo q → act q x∈receiving q::Γ := by
  have a := targetData u s save hi width fit need
  have row := rowAt_last s.1
  intro t m x mx large ext
  by_cases fixed : x<hd q
  · rw [Loose.fix row fixed]
    rcases u.exposed a.cut_save a.head_save a.head_lt (List.mem_of_mem_take m) mx fixed with sm|good
    · omega
    exact List.mem_cons_of_mem _ good
  have dom := fit.dom _ m _ mx
  have low := act_band row dom (not_lt.mp fixed)
  by_cases e : act q x=cutLo q
  · rw [e];exact List.mem_cons_of_mem _ a.cut_save
  have o := fresh_image row width dom ext (by omega)
  rw [o.1]
  exact List.mem_cons_self ..

def CertifiedReceiver (Γ : List ℕ) (W : Pat) (q : R) :=
  Block Γ (receiving q) (W.drop (receiving q-1))

theorem fresh_paid (u : Real Γ W) (s : Six (W++[q])) (save : Saved Γ q)
    (hi : 3≤hd q) (width : q.1.length=6) (cs : Raw.case (W++[q])=.M)
    (need : needsTarget Γ W q) (recv : CertifiedReceiver Γ W q)
    (donor : Simple (cutLo q-1) (spanRows W q)) : Ranked (W++[q]) := by
  have fit := copyFits s hi cs
  have a := targetData u s save hi width fit need
  have sW := right_prefix u s
  have r := (u.saveAbove sW a.target_hi a.target_le a.target_new).mpr recv
  exact (wide r sW s.1 hi fit donor (targets_paid u s save hi width fit need)).1

theorem certified_of_internal_moves (u : Real Γ W) (s : Six (W++[q])) (save : Saved Γ q)
    (hi : 3≤hd q) (width : q.1.length=6) (cs : Raw.case (W++[q])=.M)
    (need : needsTarget Γ W q)
    (internal : Simple (receiving q-1) (W.drop (receiving q-1)))
    (support : Tight Γ (receiving q) (W.drop (receiving q-1))) :
    CertifiedReceiver Γ W q := by
  have a := targetData u s save hi width (copyFits s hi cs) need
  have v := right_prefix u s
  exact (u.saveAbove v a.target_hi a.target_le a.target_new).mp
    (u.reclaimAbove v a.target_hi a.target_le a.target_new internal support)

def LastFresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
    needsTarget Γ W q → ¬SimpleStem W q Γ →
    (¬ CertifiedReceiver Γ W q ∨ ¬Simple (cutLo q-1) (spanRows W q)) →
    Ranked (W++[q])

theorem fresh_iff_last : Fresh ↔ LastFresh := by
  rw [fresh_iff_hard]
  constructor
  · intro f Γ W q u save z s hi width cs need no _
    exact f Γ W q u save z s hi width cs need no
  intro f Γ W q u save z s hi width cs need no
  by_cases a : CertifiedReceiver Γ W q
  · by_cases b : Simple (cutLo q-1) (spanRows W q)
    · exact fresh_paid u s save hi width cs need a b
    exact f _ _ _ u save z s hi width cs need no (.inr b)
  exact f _ _ _ u save z s hi width cs need no (.inl a)

theorem six_iff_last : LateClosure Six ↔ LastFresh := fresh_iff.trans fresh_iff_last

#print axioms copyFits
#print axioms right_prefix
#print axioms targetData
#print axioms targets_paid
#print axioms fresh_paid
#print axioms certified_of_internal_moves
#print axioms fresh_iff_last
#print axioms six_iff_last
end LogicUnity.Lanes.AstraA8.Transform.History

