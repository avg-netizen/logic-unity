import LogicUnity.Lanes.AstraA8.HistoryClearPlanner

/-! Least Clear repair of an existing saved family: rewind only the forced
suffix of the *chronological* schedule, then replay in ascending order.
A syntactic repair does not transport rank certificates. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {W : Pat} {Γ Δ : List ℕ} {S F T : Finset ℕ} {x p : ℕ}

theorem Real.descending (u : Real Γ W) : Γ.Pairwise (·>·) := by
  induction Γ with
  | nil => simp
  | cons i Γ ih =>
    obtain ⟨later,_,_,earlier,_⟩ := Worlds.pushed.mp u
    refine List.pairwise_cons.mpr ⟨?_,ih later⟩
    intro k mk
    have bound := (Real.bound earlier mk).2
    simp only [List.length_take] at bound
    omega

private theorem Real.older (u : Real (p::Γ) W) (mk : x∈Γ) : x<p :=
  (List.pairwise_cons.mp u.descending).1 x mk

/-- Existing rank certificates already provide the global Clear test for
the old save set, with respect to the original chronological order. -/
theorem Real.clearClosed (u : Real Γ W) : ClearClosed W [] Γ.toFinset := by
  induction Γ with
  | nil => simp [ClearClosed]
  | cons i Γ ih =>
    obtain ⟨earlier,_,_,_,block⟩ := Worlds.pushed.mp u
    have prev := ih earlier
    intro p mp x mx
    rw [List.mem_toFinset,List.mem_cons] at mp ⊢
    obtain ⟨dep,why⟩ := forcedAt_iff.mp mx
    have d := dep_mem.mp dep
    by_cases saved : x∈Γ
    · exact .inr saved
    have useClear (r : R) (mr : r∈W.drop (i-1)) (mem : x∈r.1)
        (notfree : ¬((∀ k∈Γ,k<x) ∧ x≠src r)) : False := by
      rcases block.1 r mr x mem with small|old|inside|free
      · omega
      · exact saved old
      · have eq : p = i ∨ p < i := mp.imp_right u.older
        rcases eq with e|e <;> omega
      exact notfree free
    rcases mp with rfl|mp
    · exfalso
      rcases why with ⟨r,mr,mem,eq⟩|⟨k,mk,_⟩|⟨k,mk,lb,ub⟩
      · exact useClear r mr mem (fun ff=>ff.2 eq.symm)
      · simp at mk
      rw [List.mem_toFinset,List.mem_cons] at mk
      have old := mk.resolve_left (by omega)
      obtain ⟨r,mr,mem⟩ := d.1
      exact useClear r mr mem (fun ff=>(ff.1 k old).not_ge lb)
    apply Or.inr
    apply List.mem_toFinset.mp
    apply prev p (List.mem_toFinset.mpr mp)
    refine forcedAt_iff.mpr ⟨dep,?_⟩
    rcases why with a|⟨k,mk,_⟩|⟨k,mk,lb,ub⟩
    · exact .inl a
    · simp at mk
    rw [List.mem_toFinset,List.mem_cons] at mk
    refine .inr (.inr ⟨k,List.mem_toFinset.mpr (mk.resolve_left ?_),lb,ub⟩)
    exact fun e=>(u.older mp).not_gt (e ▸ ub)

/-- The old family and the future additions can be checked as one
global closure as long as every addition is chronologically later. -/
theorem join_clear_closed (old : Real Δ W) (next : ClearClosed W Δ T)
    (after : ∀ x∈T,∀ k∈Δ,k<x) : ClearClosed W [] (Δ.toFinset∪T) := by
  intro p mp x mx
  obtain ⟨d,why⟩ := forcedAt_iff.mp mx
  have d₀ := dep_mem.mp d
  by_cases paid : x∈Δ
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr paid)
  rcases Finset.mem_union.mp mp with was|will
  · apply Finset.mem_union_left
    apply old.clearClosed p was
    apply forcedAt_iff.mpr
    refine ⟨d,?_⟩
    rcases why with src|⟨k,mk,_⟩|⟨k,mk,lb,ub⟩
    · exact .inl src
    · simp at mk
    rcases Finset.mem_union.mp mk with oldK|newK
    · exact .inr (.inr ⟨k,oldK,lb,ub⟩)
    exact (ub.not_ge (after _ newK _ (List.mem_toFinset.mp was)).le).elim
  apply Finset.mem_union_right
  apply next p will
  apply forcedAt_iff.mpr
  refine ⟨dep_mem.mpr ⟨d₀.1,d₀.2.1,d₀.2.2.1,paid⟩,?_⟩
  rcases why with src|⟨k,mk,_⟩|⟨k,mk,lb,ub⟩
  · exact .inl src
  · simp at mk
  rcases Finset.mem_union.mp mk with oldK|newK
  · exact .inr (.inl ⟨k,List.mem_toFinset.mp oldK,lb⟩)
  exact .inr (.inr ⟨k,newK,lb,ub⟩)

theorem split_clear_closed (closed : ClearClosed W [] F) (retained : Δ.toFinset⊆F)
    (after : ∀ x∈F\Δ.toFinset,∀ k∈Δ,k<x) : ClearClosed W Δ (F\Δ.toFinset) := by
  intro p mp x mx
  obtain ⟨d,why⟩ := forcedAt_iff.mp mx
  have d₀ := dep_mem.mp d
  refine Finset.mem_sdiff.mpr ⟨?_,fun m=>d₀.2.2.2 (List.mem_toFinset.mp m)⟩
  refine closed p (Finset.mem_sdiff.mp mp).1 (forcedAt_iff.mpr ⟨?_,?_⟩)
  · exact dep_mem.mpr ⟨d₀.1,d₀.2.1,d₀.2.2.1,by simp⟩
  rcases why with src|⟨k,mk,lb⟩|⟨k,mk,lb,ub⟩
  · exact .inl src
  · exact .inr (.inr ⟨k,retained (List.mem_toFinset.mpr mk),lb,after p mp k mk⟩)
  exact .inr (.inr ⟨k,(Finset.mem_sdiff.mp mk).1,lb,ub⟩)

def replayFamily (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Finset ℕ :=
  clearAugment W [] (Γ.toFinset∪S)

private theorem replay_seed (W : Pat) (Γ : List ℕ) (S : Finset ℕ) :
    Γ.toFinset∪S⊆replayFamily W Γ S := clearIter_grows

private theorem replay_bounds (old : Real Γ W) (valid : ∀ x∈S,3≤x ∧ x≤W.length) :
    ∀ x∈Γ.toFinset∪S,3≤x ∧ x≤W.length ∧ x∉([]:List ℕ) := by
  intro x hx
  rcases Finset.mem_union.mp hx with a|b
  · exact ⟨(old.bound (List.mem_toFinset.mp a)).1,(old.bound (List.mem_toFinset.mp a)).2,by simp⟩
  exact ⟨(valid x b).1,(valid x b).2,by simp⟩

/-- Replay must restore every old or requested name not kept, possibly
adding other names. This does not require the rank tests to pass. -/
def CanReplay (W : Pat) (Γ Δ : List ℕ) (S : Finset ℕ) (B : List ℕ) : Prop :=
  AppendClearSchedule W Δ ((Γ.toFinset∪S)\Δ.toFinset) B

theorem replay_exact (old : Real Γ W) (keep : Real Δ W) (sub : Δ⊆Γ)
    (valid : ∀ x∈S,3≤x ∧ x≤W.length) :
    let F := replayFamily W Γ S
    let B := (F\Δ.toFinset).sort (·≤·)
    ((∃ C,CanReplay W Γ Δ S C) ↔ ∀ x∈F\Δ.toFinset,∀ k∈Δ,k<x) ∧
    ((∀ x∈F\Δ.toFinset,∀ k∈Δ,k<x) → CanReplay W Γ Δ S B) := by
  intro F B
  have incl : Δ.toFinset⊆F := fun x m=>replay_seed W Γ S
    (Finset.mem_union_left _ (List.mem_toFinset.mpr (sub (List.mem_toFinset.mp m))))
  have v := replay_bounds old valid
  obtain ⟨grow,closed,least⟩ := clearAugment_exact (W:=W) (Γ:=[]) v
  have suffice (after : ∀ x∈F\Δ.toFinset,∀ k∈Δ,k<x) : CanReplay W Γ Δ S B := by
    have E : B.toFinset=F\Δ.toFinset := by ext y;rw [List.mem_toFinset,Finset.mem_sort]
    refine ⟨clear_schedule_iff.mpr ⟨(F\Δ.toFinset).sortedLT_sort.pairwise,?_⟩,?_,?_⟩
    · rw [E]
      exact split_clear_closed closed incl after
    · rw [E]
      exact fun y m=>Finset.mem_sdiff.mpr ⟨grow (Finset.mem_sdiff.mp m).1,(Finset.mem_sdiff.mp m).2⟩
    intro y my
    have hit : y∈F\Δ.toFinset := (Finset.mem_sort (·≤·)).mp my
    have b := clearIter_bounds (n:=W.length+2) v y (Finset.mem_sdiff.mp hit).1
    exact ⟨b.1,b.2.1,after y hit⟩
  refine ⟨⟨?_,fun go=>⟨B,suffice go⟩⟩,suffice⟩
  rintro ⟨C,hC⟩ x mx k mk
  have total : Γ.toFinset∪S⊆Δ.toFinset∪C.toFinset := by
    intro y my
    by_cases before : y∈Δ.toFinset
    · exact Finset.mem_union_left _ before
    exact Finset.mem_union_right _ (hC.2.1 (Finset.mem_sdiff.mpr ⟨my,before⟩))
  have h := least (Δ.toFinset∪C.toFinset)
    (join_clear_closed keep (clear_schedule_iff.mp hC.1).2
      (fun y my=> (hC.2.2 y (List.mem_toFinset.mp my)).2.2)) total
  have inC := (Finset.mem_union.mp (h (Finset.mem_sdiff.mp mx).1)).resolve_left (Finset.mem_sdiff.mp mx).2
  exact (hC.2.2 _ (List.mem_toFinset.mp inC)).2.2 k mk

/-- New forced names fence off exactly a leading block of the old
newest-first list. Keep its longest unaffected tail. -/
def replayKeep (Γ : List ℕ) (F : Finset ℕ) : List ℕ :=
  Γ.dropWhile fun k=>decide (∃ x∈F\Γ.toFinset,x≤k)

private theorem mem_dropWhile_replay {L : List ℕ} {N : Finset ℕ}
    (sorted : L.Pairwise (·>·)) :
    x∈L.dropWhile (fun k=>decide (∃ y∈N,y≤k)) ↔ x∈L ∧ ∀ y∈N,x<y := by
  induction L with
  | nil => simp
  | cons k L ih =>
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp sorted
    by_cases n : ∃ y∈N,y≤k
    · rw [List.dropWhile_cons,if_pos (decide_eq_true n),ih sorted]
      simp only [List.mem_cons]
      exact ⟨fun ⟨mx,h⟩=>⟨.inr mx,h⟩,fun ⟨mx,h⟩=>⟨mx.resolve_left (fun e=>by
        obtain ⟨y,my,le⟩ := n
        exact (h y my).not_ge (e.symm ▸ le)),h⟩⟩
    rw [List.dropWhile_cons,if_neg (by simpa using n)]
    refine ⟨fun mx=>⟨mx,?_⟩,And.left⟩
    intro y my
    have bound : k<y := lt_of_not_ge (fun le=>n ⟨y,my,le⟩)
    rcases List.mem_cons.mp mx with rfl|late
    · exact bound
    exact (before _ late).trans bound

theorem mem_replayKeep (old : Real Γ W) :
    x∈replayKeep Γ F ↔ x∈Γ ∧ ∀ y∈F\Γ.toFinset,x<y :=
  mem_dropWhile_replay old.descending

theorem Real.dropWhile_saves (old : Real Γ W) (f : ℕ→Bool) :
    Real (Γ.dropWhile f) W := by
  induction Γ with
  | nil => exact old
  | cons k Γ ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih old.tail
    exact old

/-- The maximal retained family is a real old tail and always permits
syntactic replay. Any other successful rewind retains only its names. -/
theorem minimum_rewind (old : Real Γ W) (valid : ∀ x∈S,3≤x ∧ x≤W.length) :
    let F := replayFamily W Γ S
    let D := replayKeep Γ F
    let B := (F\D.toFinset).sort (·≤·)
    Real D W ∧ CanReplay W Γ D S B ∧
    ∀ E, Real E W → E⊆Γ → (∃ C,CanReplay W Γ E S C) → E⊆D := by
  intro F D B
  have real : Real D W := old.dropWhile_saves _
  have inc : D⊆Γ := fun x m=>(mem_replayKeep (F:=F) old).mp m |>.1
  have sep : ∀ x∈F\D.toFinset,∀ k∈D,k<x := by
    intro x mx k mk
    have safe := (mem_replayKeep (F:=F) old).mp mk
    by_cases before : x∈Γ
    · have unfit : ¬∀ y∈F\Γ.toFinset,x<y :=
        fun h=>(Finset.mem_sdiff.mp mx).2 (List.mem_toFinset.mpr ((mem_replayKeep old).mpr ⟨before,h⟩))
      push Not at unfit
      obtain ⟨y,my,lb⟩ := unfit
      exact (safe.2 y my).trans_le lb
    exact safe.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp mx).1,by simpa using before⟩)
  refine ⟨real,(replay_exact old real inc valid).2 sep,?_⟩
  intro E realE incE yes k mk
  have go := (replay_exact old realE incE valid).1.mp yes
  refine (mem_replayKeep old).mpr ⟨incE mk,?_⟩
  intro y my
  exact go y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp my).1,fun h=>
    (Finset.mem_sdiff.mp my).2 (List.mem_toFinset.mpr (incE (List.mem_toFinset.mp h)))⟩) k mk

/-- After the least rewind, any remaining failure is a genuine
changed-world rank test, not an omitted support name. -/
theorem minimum_rewind_rank_outcomes (old : Real Γ W) (syn : Tape W)
    (valid : ∀ x∈S,3≤x ∧ x≤W.length) :
    let F := replayFamily W Γ S
    let D := replayKeep Γ F
    let B := (F\D.toFinset).sort (·≤·)
    Real (B.reverse++D) W ∨ ∃ (P : List ℕ) (p : ℕ) (Q : List ℕ),
      B=P++p::Q ∧ Real (P.reverse++D) W ∧ RankPaymentDebt (P.reverse++D) W p := by
  intro F D B
  obtain ⟨kept,go,_⟩ := minimum_rewind old valid
  exact (clear_schedule_rank_outcomes kept syn go.1 go.2.2).imp_left
    ((kept.plan_iff syn.1 (clean_stable syn.1 syn.2) go.1.1 go.2.2).mp)

#print axioms minimum_rewind
#print axioms minimum_rewind_rank_outcomes
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
