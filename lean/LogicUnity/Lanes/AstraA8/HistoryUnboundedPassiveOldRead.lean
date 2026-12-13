import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemandBirth

/-! A passive old name need not be paid just because
the moving map changes it. A simple old donor can
transfer over all sparse worlds if every old source
is paid and remaining used names pass Horizon. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {H D W : Pat} {q : R} {L : ℕ→Prop} {n : ℕ} {f : ℕ→ℕ}

/-- Only an actual old source needs its own saved
receipt. Other old names are admitted by the
chronological guard. Every sparse test is preserved. -/
theorem simple_action_with_passive_names
    (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : OnRows L D) (offer : Admitted Γ H.length L f)
    (simple : Simple H.length D)
    (sources : ∀ t∈D,src t≤H.length → f (src t)≤2 ∨ f (src t)∈Γ) :
    Block Γ (n+1) (D.map (mapRow f)) := by
  let E := fun p b (_ : Stamp)=>(f p≤2 ∨ f p∈Γ) ∧ (b<3 ∨ b=p)
  have mark : Mark H.length L E D := ⟨s,fun t mt low=>⟨sources _ mt low,simple _ mt low⟩⟩
  apply action F bh v c a mark offer (fun _ _ _ e _ _=>e.1)
  intro g K C t move pin u bad _ _ _ _ _ _ allowed se he _
  have high : 3≤src (mapRow (g∘f) t) := by
    by_contra! low
    exact no_base_exit (by omega) bad.bad
  have paid : src (mapRow (g∘f) t)∈Γ.map g := by
    rcases allowed.1 with small|old
    · rw [se,move.fix _ small] at high
      omega
    exact se.symm ▸ List.mem_map_of_mem old
  obtain ⟨hi,lt,_⟩ := moving u paid bad
  rcases allowed.2 with sm|eq
  · rw [he,F.fix _ (by omega),move.fix _ (by omega)] at hi
    omega
  rw [he,eq,se] at lt
  exact lt.false

/-- A fitted moving copy with simple old sources and
no missing active image leaves an actual Real world
with the same saves. This includes old callers that
mention, but do not call, an unsaved moved name. -/
theorem Real.simple_read_no_missing
    (u : Real Γ W) (w : Tape W) (v : Valid (W++[q]))
    (high : 3≤hd q) (strict : hd q<cutLo q)
    (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (hz : Horizon Γ q) (fit : Fits q (spanRows W q))
    (simple : Simple (cutLo q-1) (spanRows W q)) (no : ¬Missing Γ W q) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧ Tape Y ∧ Real Γ Y := by
  intro Y
  have row := rowAt_last v
  let H := W.take (cutLo q-1)
  let D := spanRows W q
  have lo : 3≤cutLo q := by omega
  have hlen : H.length=cutLo q-1 := by
    unfold H
    rw [List.length_take]
    have := (u.bound cut).2
    omega
  have first : Ren H.length W.length (Dom q) (act q) := by
    rw [hlen]
    exact act_ren row high
  have ren : Ren H.length W.length (available W q) (act q) :=
    ⟨first.baseLen,first.le,fun x m=>⟨first.small x m,.inl m⟩,first.fix,
      fun x m=>⟨first.high x m,.inr (.inr (by omega))⟩,first.shift,
      fun a b e=>first.lt a.1 b.1 e⟩
  have allowed : OnRows (available W q) D :=
    fun t mt x mx=>⟨fit.dom _ mt _ mx,.inr (.inl ⟨t,mt,mx⟩)⟩
  have ad : Admitted Γ H.length (available W q) (act q) := offer u cut row high head strict hz
  have used : ∀ t∈D,src t≤H.length → act q (src t)≤2 ∨ act q (src t)∈Γ := by
    intro t mt before
    obtain ⟨_,tt⟩ := row_mem w.1 (sub_span mt)
    rcases ad (src t) (allowed _ mt _ (src_mem tt)) before with sm|paid|late
    · exact .inl sm
    · exact .inr paid
    exact .inr (Classical.byContradiction fun missing=>no
      ⟨t,mt,by omega,late _ cut,missing⟩)
  have pre : H++D<+:W := by unfold H D spanRows;rw [←List.take_add];exact List.take_prefix ..
  have baseH : base<+:H := List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have bh := baseH.trans (List.prefix_append H D)
  have sim : Simple H.length D := by rw [hlen]; exact simple
  have cert := simple_action_with_passive_names ren baseH (w.1.prefix bh pre)
    (clean_pre w.2 pre) (acc_pre w.1 w.2 u.base.2 bh pre) allowed ad sim used
  have run := m_run v w.2 high fit
  have out : Tape Y := ⟨M_valid v run,clean_copied v w.2 high fit⟩
  have full := u.extend policy cert out
  apply And.intro _ ⟨run,out,full⟩
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro P ⟨k,e⟩
  rw [step_M (high_case v high fit) run e]
  exact full.base.2

#print axioms simple_action_with_passive_names
#print axioms Real.simple_read_no_missing

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
