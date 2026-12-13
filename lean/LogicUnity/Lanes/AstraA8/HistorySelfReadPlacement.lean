import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebt
import LogicUnity.Lanes.AstraA8.HistoryRewindSplice

/-! A Clean call can use the certificate of its own actual donor.
It need not compare the donor with a slice in another tape.
Unused older saves are placed in order, not acted on by the
partial literal copy function. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R} {f : ℕ→ℕ}

def SelfReadNames (Γ : List ℕ) (W : Pat) (q : R) (x : ℕ) : Prop :=
  x≤2 ∨ x∈Γ ∨ cutLo q≤x ∨ ∃ t∈spanRows W q,x∈t.1

/-- The source certificate supplies its native span. The placement
need only agree with the actual copy on names this span uses.
It may send a dormant save to another place, even if literal
action on that save is undefined. -/
theorem Real.clean_self_read_placement
    (donor : Real Unbounded.Tape (cutLo q::Γ) W)
    (recv : Real Unbounded.Tape (Γ.map f) W)
    (tape : Unbounded.Tape (W++[q])) (high : 3≤hd q)
    (fit : Fits q (spanRows W q))
    (place : Ren (cutLo q-1) W.length (SelfReadNames Γ W q) f)
    (reads : ∀ t∈spanRows W q,∀ x∈t.1,f x=act q x) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧
      Real Unbounded.Tape (Γ.map f) Y ∧
      Receipts Y (Γ.map f)=Receipts W (Γ.map f) := by
  intro Y
  obtain ⟨_,lo,_,_,whole⟩ := pushed.mp donor
  have on : OnRows (SelfReadNames Γ W q) (spanRows W q) :=
    fun t m x mx=>Or.inr (Or.inr (Or.inr ⟨t,m,mx⟩))
  have cert := (whole.pre (List.take_prefix ..)).map_ren place lo
    (fun x m=>Or.inr (Or.inl m)) on
  have pin : f (cutLo q)=W.length+1 := by
    rw [place.shift _ (by omega)]
    have := place.le
    omega
  have out : (spanRows W q).map (mapRow f)=(spanRows W q).map (mapRow (act q)) := by
    apply List.map_congr_left
    intro t m
    unfold mapRow
    rw [List.map_congr_left (reads t m)]
  change Block Unbounded.Tape (Γ.map f) (f (cutLo q)) ((spanRows W q).map (mapRow f)) at cert
  rw [pin,out] at cert
  have v := tape.1
  have sW : Clean W := clean_pre tape.2 (List.prefix_append ..)
  have run := m_run v sW high fit
  have tY : Unbounded.Tape Y :=
    ⟨M_valid v run,clean_copied v sW high fit⟩
  have pay := recv.extend Unbounded.policy cert tY
  have kind := high_case v high fit
  have rank : Ranked (W++[q]) := by
    apply (ranked_iff_acc v).mpr
    refine Acc.intro _ ?_
    rintro Z ⟨j,go⟩
    rw [step_M kind run go]
    exact pay.base.2
  have vW := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    recv.base.1) (List.prefix_append ..)
  have stay (x : ℕ) (mx : x∈Γ.map f) : x≤W.length := by
    obtain ⟨_,_,_,le,_,_⟩ := recv.split_saved mx
    exact le
  exact ⟨rank,run,pay,receipts_persist vW (List.prefix_append ..) stay⟩

private theorem span_member_from_own {t : R} (v : Valid (W++[q]))
    (read : t∈spanRows W q) : t∈W.drop (fromEnd t.1 2-1) := by
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (sub_span read)
  have kr := v.rows k (by rw [List.length_append];omega)
  rw [List.getElem_append_left hk] at kr
  rw [kr.own,Nat.add_sub_cancel]
  have z : 0<(W.drop k).length := by rw [List.length_drop];omega
  have has := List.getElem_mem (l:=W.drop k) z
  rw [List.getElem_drop] at has
  simpa only [Nat.add_zero] using has

/-- When the moved image is paid before the native occurrence
of its source, the same tape still has to pay the original
source. Since its own slot is used for the moved image, an
earlier slot must be used to keep the old address. -/
theorem Real.self_read_crossed_source_spare
    (u : Real Unbounded.Tape (Γ.map f) W)
    (v : Valid (W++[q])) (high : 3≤hd q)
    (place : Ren (cutLo q-1) W.length (SelfReadNames Γ W q) f)
    {t : R} (read : t∈spanRows W q) (saved : src t∈Γ)
    (moved : hd q≤src t) (strict : src t<f (src t))
    (early : f (src t)≤fromEnd t.1 2) :
    ∃ z∈Γ, 3≤z ∧ z<src t ∧ f z=src t := by
  obtain ⟨_,trow⟩ := row_mem v (List.mem_append_left _ (sub_span read))
  have keep : src t∈Γ.map f := by
    by_contra absent
    exact (Unbounded.Real.open_source_does_not_cross_save u (span_member_from_own v read)
      (high.trans moved) (src_mem trow) absent (List.mem_map_of_mem saved) strict early) rfl
  obtain ⟨z,m,e⟩ := List.mem_map.mp keep
  exact ⟨z,m,by
    by_contra! lo
    rw [place.fix _ (by omega)] at e
    omega, (place.cmp (Or.inr (Or.inl m)) (Or.inr (Or.inl saved))).mp (by omega),e⟩

/-- The directly acted-on family cannot retain the old source:
images below the head are fixed and every other supported
image is at least the lower cut. -/
theorem not_direct_self_read_across_source
    (v : Valid (W++[q])) (high : 3≤hd q) (all : ∀ z∈Γ,Dom q z)
    {t : R} (read : t∈spanRows W q) (saved : src t∈Γ)
    (moved : hd q≤src t) (old : src t<cutLo q)
    (early : act q (src t)≤fromEnd t.1 2) :
    ¬Real Unbounded.Tape (Γ.map (act q)) W := by
  intro u
  have row := rowAt_last v
  have later := act_band row (all _ saved) moved
  have no : src t∉Γ.map (act q) := by
    intro got
    obtain ⟨z,m,e⟩ := List.mem_map.mp got
    by_cases zLow : z<hd q
    · rw [Loose.fix row zLow] at e
      omega
    have b := act_band row (all _ m) (by omega : hd q≤z)
    omega
  obtain ⟨_,trow⟩ := row_mem v (List.mem_append_left _ (sub_span read))
  exact (Unbounded.Real.open_source_does_not_cross_save u (span_member_from_own v read)
    (high.trans moved) (src_mem trow) no (List.mem_map_of_mem saved) (old.trans_le later) early) rfl

#print axioms Real.clean_self_read_placement
#print axioms Real.self_read_crossed_source_spare
#print axioms not_direct_self_read_across_source
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
