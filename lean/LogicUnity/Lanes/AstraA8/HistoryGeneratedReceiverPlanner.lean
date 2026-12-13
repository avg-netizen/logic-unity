import LogicUnity.Lanes.AstraA8.HistoryOneLowerLocalStageFailure

/-! Once old references in the generated tile are
paid, exact Clear closure cannot force a rewind into
the old archive. Construct the least append-only
schedule and expose its actual first rank debt. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {P K V W : Pat} {q : R} {g : ℕ→ℕ}
variable {b : ℕ} {S : Finset ℕ}

/-- Every name appearing in the actual tile from the
old side of its boundary already has its receipt. -/
def TileOlderPaid (Γ : List ℕ) (W : Pat) (b : ℕ) : Prop :=
  ∀ r∈W.drop (b-1),∀ x∈r.1,3≤x → x<b → x∈Γ

theorem step_three_paid_tile_older
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) :
    TileOlderPaid (Γ.map g) (K++V.map (mapRow (g∘act q))) (g (P.length+1)) := by
  intro r mr x mx hi before
  rw [←pin,Nat.add_sub_cancel,List.drop_left] at mr
  exact step_three_mapped_old_reference_paid world row width step head cut recv
    support move mr mx hi before

theorem tile_clearIter_forward (old : TileOlderPaid Γ W b)
    (seed : ∀ x∈S,b≤x) (n : ℕ) :
    ∀ x∈Unbounded.clearIter W Γ S n,b≤x := by
  induction n with
  | zero => exact seed
  | succ n ih =>
    intro x mx
    change x∈Unbounded.clearAdvance W Γ (Unbounded.clearIter W Γ S n) at mx
    rcases Finset.mem_union.mp mx with was|fresh
    · exact ih _ was
    obtain ⟨p,mp,dep⟩ := Finset.mem_biUnion.mp fresh
    obtain ⟨⟨r,mr,mx⟩,lo,earlier,absent⟩ :=
      Unbounded.dep_mem.mp (Unbounded.forcedAt_iff.mp dep).1
    have prior := ih p mp
    have inTile := List.drop_subset_drop_left W (by omega : b-1≤p-1) mr
    by_contra! e
    exact absent (old _ inTile _ mx lo e)

/-- For any finite set of cuts born in the generated
tile, exact dependency closure constructs an
append-only Clear schedule. Its semantic failure, if
any, is at a generated cut, with every earlier entry
in that same schedule already realized. -/
theorem generated_clear_schedule_or_rank_debt
    (old : TileOlderPaid Γ W b) (chronology : ∀ x∈Γ,x<b)
    (w : Unbounded.Tape W) (u : Unbounded.Real Γ W)
    (valid : ∀ x∈S,3≤x ∧ x≤W.length ∧ x∉Γ) (seed : ∀ x∈S,b≤x) :
    let B := (Unbounded.clearAugment W Γ S).sort (·≤·)
    Unbounded.AppendClearSchedule W Γ S B ∧ (∀ x∈B,b≤x) ∧
      (Plan Unbounded.Tape W Γ B ∨
        ∃ (L : List ℕ) (p : ℕ) (R : List ℕ),
          B=L++p::R ∧ b≤p ∧ Unbounded.Real (L.reverse++Γ) W ∧
          Unbounded.RankPaymentDebt (L.reverse++Γ) W p) := by
  intro B
  let F := Unbounded.clearAugment W Γ S
  have equal : B.toFinset=F := by
    ext x
    rw [List.mem_toFinset,Finset.mem_sort]
  obtain ⟨grow,closed,_⟩ := Unbounded.clearAugment_exact valid
  have sorted : B.Pairwise (·<·) := F.sortedLT_sort.pairwise
  have clear : Unbounded.ClearSchedule W Γ B :=
    Unbounded.clear_schedule_iff.mpr ⟨sorted,by rwa [equal]⟩
  have forward : ∀ x∈B,b≤x := by
    intro x mx
    have e := (Finset.mem_sort (·≤·)).mp mx
    exact tile_clearIter_forward old seed (W.length+2) _ e
  have bounds : ∀ x∈B,3≤x ∧ x≤W.length ∧ ∀ k∈Γ,k<x := by
    intro x mx
    have e := Unbounded.clearIter_bounds (n:=W.length+2) valid x
      ((Finset.mem_sort (·≤·)).mp mx)
    exact ⟨e.1,e.2.1,fun k mk=>(chronology _ mk).trans_le (forward _ mx)⟩
  refine ⟨⟨clear,by rwa [equal],bounds⟩,forward,?_⟩
  rcases Unbounded.clear_schedule_rank_outcomes u w clear bounds with good|⟨L,p,R,h,paid,debt⟩
  · exact .inl good
  have m : p∈B := h.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
  exact .inr ⟨L,p,R,h,forward _ m,paid,debt⟩

#print axioms step_three_paid_tile_older
#print axioms tile_clearIter_forward
#print axioms generated_clear_schedule_or_rank_debt

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
