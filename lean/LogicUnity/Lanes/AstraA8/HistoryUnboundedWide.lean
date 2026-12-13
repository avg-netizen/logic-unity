import LogicUnity.Lanes.AstraA8.HistoryUnboundedClosure
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ} {f : ℕ→ℕ} {L : ℕ→Prop}

/-- One terminal of arbitrary width over a certified Six history.
The M output itself remains certified for subsequent operations. -/
theorem wide (u : Real Γ W) (s : Tape W) (v : Valid (W++[q]))
    (h : 3≤hd q) (fit : Fits q (spanRows W q))
    (z : Simple (cutLo q-1) (spanRows W q))
    (targets : ∀ t∈spanRows W q, ∀ x∈t.1, 3≤x → x<cutLo q → act q x∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧ Tape Y ∧ Real Γ Y := by
  have row := rowAt_last v
  have bd := cuts row
  have lo : 3≤cutLo q := h.trans (head_le_cut row.increasing row.step_fits)
  let H := W.take (cutLo q-1)
  have len : H.length=cutLo q-1 := by rw [List.length_take];omega
  have base : Ren H.length W.length (Dom q) (act q) := by rw [len];exact act_ren row h
  have fr : Ren H.length W.length (available W q) (act q) :=
    ⟨base.baseLen,base.le,fun x l=>⟨base.small x l,.inl l⟩,base.fix,
      fun x l=>⟨base.high _ l,.inr (.inr (by omega))⟩,base.shift,
      fun a b=>base.lt a.1 b.1⟩
  have sup : OnRows (available W q) (spanRows W q) :=
    fun r m x mx=>⟨fit.dom _ m _ mx,.inr (.inl ⟨r,m,mx⟩)⟩
  have off : Offered Γ H.length (available W q) (act q) := by
    rintro x ⟨_,dx⟩ e
    by_cases sm : x≤2
    · exact .inl (by rwa [fr.fix x sm])
    rcases dx with l|⟨r,m,mx⟩|l
    · omega
    · exact .inr (targets r m x mx (by omega) (by omega))
    omega
  have bh : Raw.base <+: H := List.prefix_of_prefix_length_le s.1.starts
    (List.take_prefix ..) (by change 2≤H.length;omega)
  have pre : H++spanRows W q<+:W := by
    unfold H spanRows;rw [←List.take_add];exact List.take_prefix ..
  have sub := bh.trans (List.prefix_append H (spanRows W q))
  have b := simple_action fr bh (s.1.prefix sub pre) (clean_pre s.2 pre)
    (acc_pre s.1 s.2 u.base.2 sub pre) sup off (by rwa [len])
  have sy : Tape (W++(spanRows W q).map (mapRow (act q))) :=
    ⟨copied_valid v (copied_of_fits v h fit),clean_copied v s.2 h fit⟩
  have y := u.extend policy b sy
  have run := m_run v s.2 h fit
  refine ⟨?_,run,sy,y⟩
  obtain ⟨α,a⟩ := (ranked_iff_acc sy.1).mpr y.base.2
  exact ⟨α,.trans (high_case v h fit) run a⟩

#print axioms wide
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
