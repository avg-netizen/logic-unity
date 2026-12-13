import LogicUnity.Lanes.AstraA8.HistoryLiveReceiptCharge

/-! A rewinding charged exit can activate a dormant
earlier name only by actually reading it from the
replacement archive. The transported native tile
cannot manufacture this type of innovation. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {W K C : Pat} {q t : R} {g : ℕ→ℕ} {y : ℕ}

theorem earlier_name_in_copied_tile_for {Accept : Pat→Prop}
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q)
    (moving : hd q < cutLo q) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (on : OnRows (available W q) (C++[t])) (big : 3≤y) (before : y < g (hd q))
    {r : R} (found : r∈C.map (mapRow (g∘act q))) (read : y∈r.1) :
    y∈(liveLowerReceipts Γ W q).image g := by
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp found
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp read
  have rs : r∈C++[t] := List.mem_append_left _ mr
  have marked : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q x) :=
    .inr (.inr (.inr ⟨_,List.mem_map_of_mem rs,List.mem_map_of_mem mx⟩))
  have xBefore := (move.ren.cmp marked (.inr (.inl head))).mp before
  have domain := on r rs x mx
  have xEarlier : x < hd q := by
    by_contra! later
    have band := act_band row domain.1 later
    omega
  have fix := Loose.fix row xEarlier
  change 3≤g (act q x) at big
  have xBig : 3≤x := by
    by_contra! small
    rw [fix,move.fix _ (by omega)] at big
    omega
  have save := (Worlds.saved_of_supported_left_for u head cut moving domain xEarlier).resolve_left (by omega)
  have used : ∃ r∈spanRows W q,x∈r.1 := by
    rcases domain.2 with small|seen|late
    · omega
    · exact seen
    omega
  exact Finset.mem_image.mpr ⟨x,liveLowerReceipts_mem.mpr ⟨save,xEarlier,used⟩,congrArg g fix.symm⟩

theorem earlier_name_in_copied_tile_already_live
    (u : Real Γ W) (row : RowAt (W.length+1) q)
    (moving : hd q < cutLo q) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (on : OnRows (available W q) (C++[t])) (big : 3≤y) (before : y < g (hd q))
    {r : R} (found : r∈C.map (mapRow (g∘act q))) (read : y∈r.1) :
    y∈(liveLowerReceipts Γ W q).image g :=
  earlier_name_in_copied_tile_for u row moving head cut move on big before found read

theorem earlier_live_innovation_reads_replacement
    (u : Real Γ W) (row : RowAt (W.length+1) q)
    (moving : hd q < cutLo q) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (on : OnRows (available W q) (C++[t])) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Obstruction (Γ.map g) Z r →
    y∈liveLowerReceipts (Γ.map g) Z r →
    y∉(liveLowerReceipts Γ W q).image g → y < g (hd q) →
    ∀ s∈spanRows Z r,y∈s.1 → s∈K := by
  intro r Z bad live missing before s ms ys
  have big := (bad.1.bound (liveLowerReceipts_mem.mp live).1).1
  have inFull := sub_span ms
  rcases List.mem_append.mp inFull with archive|inTile
  · exact archive
  exact (missing (earlier_name_in_copied_tile_already_live u row moving head cut
    move on big before inTile ys)).elim

/-- The same real post-payment witness now either
has a strict live grade, activates a role at/above
the old head, or activates an older role by reading
it exclusively from the replacement archive. -/
theorem Obstruction.full_paid_live_grade_or_archive (o : Obstruction Γ W q)
    (h : Horizon Γ q) (w : Tape W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      let Δ := Paid Γ q W.length
      let r := mapRow (g∘act q) t
      let Z := K++C.map (mapRow (g∘act q))
      Carries Δ g ∧
      TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
        (W.take (cutLo q-1)++spanRows W q) ∧
      ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
      Obstruction (Δ.map g) Z r ∧ Horizon (Δ.map g) r ∧
      (LiveInputGrade Γ W q (Δ.map g) Z r ∨
        ∃ x∈Δ,g x∈liveLowerReceipts (Δ.map g) Z r ∧ x∉liveLowerReceipts Γ W q ∧
          (hd q≤x ∨
            (x∈Γ ∧ ¬(∃ t∈spanRows W q,x∈t.1) ∧
              ∀ s∈spanRows Z r,g x∈s.1 → s∈K))) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have hdPaid := o.2.1 _ (head_mem row) high move.le
  have pivot : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := pivot ▸ move
  have cut : cutLo q∈Δ := by
    have pay := o.2.1 _ (src_mem row) (pivot.symm ▸ high.trans strict.le) le_rfl
    exact pivot ▸ paid_contains pay
  have keep : Saved Δ q := fun x m hi le=>paid_contains (o.2.1 _ m hi le)
  have real : Real Δ W := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h hdPaid
  obtain ⟨g,K,C,t,sparse,pin,desc,origin,used,bad,hz,weight⟩ := o.full_paid_actual_exit h w plan
  have ord : Carries Δ g := fun _ mx _ my=>sparse.lt (.inr (.inl mx)) (.inr (.inl my))
  refine ⟨g,K,C,t,ord,desc,origin,bad,hz,?_⟩
  rcases live_grade_or_innovation_of_charged real row high strict keep sparse pin used bad weight
      with grade|⟨y,m,absent⟩
  · left
    unfold LiveInputGrade at grade ⊢
    rwa [same] at grade
  right
  obtain ⟨my,_,_⟩ := liveLowerReceipts_mem.mp m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  have no : x∉liveLowerReceipts Γ W q := by
    intro yes
    apply absent
    rw [same]
    exact Finset.mem_image_of_mem _ yes
  refine ⟨x,mx,m,no,?_⟩
  by_cases before : x < hd q
  · right
    have was : x∈Γ := by
      rcases List.mem_append.mp mx with fresh|paid
      · obtain ⟨mr,hi,_,unpaid⟩ := due_mem.mp (List.mem_reverse.mp fresh)
        exact ((h _ mr hi unpaid _ hdPaid).not_gt before).elim
      exact paid
    have old : ¬∃ r∈spanRows W q,x∈r.1 := fun existsRow=>
      no (liveLowerReceipts_mem.mpr ⟨was,before,existsRow⟩)
    exact ⟨was,old,earlier_live_innovation_reads_replacement real row strict
      (paid_contains hdPaid) cut sparse used bad m absent (ord _ mx _ (paid_contains hdPaid) before)⟩
  exact .inl (le_of_not_gt before)

#print axioms earlier_name_in_copied_tile_already_live
#print axioms Obstruction.full_paid_live_grade_or_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
