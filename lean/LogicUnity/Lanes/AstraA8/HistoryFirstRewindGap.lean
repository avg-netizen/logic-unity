import LogicUnity.Lanes.AstraA8.HistoryRewindSplice

/-! The least global Clear plan automatically permits splicing every
new cut in the first reopened gap. The already-certified upper cut
never needs an independent new rank test in that gap. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo RawBLPWellFormed
variable {Accept : Pat→Prop} {Γ E : List ℕ} {W : Pat} {F : Finset ℕ} {a z : ℕ}

/-- A chronological prefix of a globally closed family inherits an
old future Clear certificate. Old external sources were already in
the old family, and any new fence would force a name into the prefix. -/
theorem initial_replay_tail_clear (closed : ClearClosed W [] F) (ma : a∈F)
    (old : Clear Γ a (W.drop (a-1))) (cap : z≤a)
    (previous : ∀ k∈E,k∈F ∧ k<z)
    (includes : ∀ x∈F,x<z → x∈E++Γ) :
    Clear (E++Γ) a (W.drop (a-1)) := by
  intro r m x mx
  rcases old r m x mx with low|paid|inside|free
  · exact .inl low
  · exact .inr (.inl (List.mem_append_right _ paid))
  · exact .inr (.inr (.inl inside))
  by_cases low : x≤2
  · exact .inl low
  by_cases hi : a≤x
  · exact .inr (.inr (.inl hi))
  by_cases saved : x∈E++Γ
  · exact .inr (.inl saved)
  refine .inr (.inr (.inr ⟨?_,free.2⟩))
  intro k mk
  rcases List.mem_append.mp mk with new|old
  · obtain ⟨inF,lt⟩ := previous k new
    by_contra! ge
    have dep : x∈deps W [] a := dep_mem.mpr ⟨⟨r,m,mx⟩,by omega,by omega,by simp⟩
    have force := closed a ma (forcedAt_iff.mpr ⟨dep,.inr (.inr ⟨k,inF,ge,lt.trans_le cap⟩)⟩)
    exact saved (includes _ force (ge.trans_lt lt))
  exact free.1 k old

theorem initial_replay_no_new_fence (closed : ClearClosed W [] F) (ma : a∈F) (mz : z∈F)
    (lt : z<a) (includes : ∀ x∈F,x<z → x∈E++Γ) :
    ¬NewlyFenced (E++Γ) z a (W.drop (a-1)) := by
  rintro ⟨r,m,x,mx,lo,xz,xa,absent⟩
  change x < z at xz
  change x < a at xa
  have dep : x∈deps W [] a := dep_mem.mpr ⟨⟨r,m,mx⟩,lo,xa,by simp⟩
  have force := closed a ma (forcedAt_iff.mpr ⟨dep,.inr (.inr ⟨z,mz,xz.le,lt⟩)⟩)
  exact absent (includes _ force xz)

/-- At any new address before the earliest reopened old save, the
full block test is precisely the block test ending before that old
save. The global fixed point already enforces the tail guard. -/
theorem first_gap_single_test (policy : Worlds.PrefixClass Accept)
    (closed : ClearClosed W [] F) (ma : a∈F) (mz : z∈F)
    (paid : Worlds.Block Accept Γ a (W.drop (a-1))) (pos : 0<z) (lt : z<a)
    (previous : ∀ k∈E,k∈F ∧ k<z)
    (includes : ∀ x∈F,x<z → x∈E++Γ) :
    Worlds.Block Accept (E++Γ) z (W.drop (z-1)) ↔
      Worlds.Block Accept (E++Γ) z ((W.take (a-1)).drop (z-1)) := by
  have early := initial_replay_tail_clear closed ma paid.1 lt.le previous includes
  have reuse := block_add_newest paid early
  have guard := initial_replay_no_new_fence closed ma mz lt includes
  have cut : ((W.take (a-1)).drop (z-1))=(W.drop (z-1)).take (a-z) := by
    rw [List.drop_take,show a-1-(z-1)=a-z by omega]
  rw [cut]
  exact block_splice_at_saved policy pos lt reuse guard

private theorem plan_congr_block {T : List ℕ} {V : Pat} (same :
    ∀ (L : List ℕ) (i : ℕ) (R : List ℕ), T=L++i::R →
      (Worlds.Block Accept (L.reverse++Γ) i (W.drop (i-1)) ↔
        Worlds.Block Accept (L.reverse++Γ) i (V.drop (i-1)))) :
    Worlds.Plan Accept W Γ T ↔ Worlds.Plan Accept V Γ T := by
  induction T generalizing Γ with
  | nil => rfl
  | cons i T ih =>
    have first := same [] i T rfl
    change (Worlds.Block Accept Γ i (W.drop (i-1)) ∧ Worlds.Plan Accept W (i::Γ) T) ↔
      (Worlds.Block Accept Γ i (V.drop (i-1)) ∧ Worlds.Plan Accept V (i::Γ) T)
    have rest := ih (Γ:=i::Γ) (by
      intro P a Q e
      have sameBranch := same (i::P) a Q (by rw [e];rfl)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using sameBranch)
    exact and_congr first rest

def firstGap (F : Finset ℕ) (Γ : List ℕ) (a : ℕ) : List ℕ :=
  ((F\Γ.toFinset).filter fun x=>x<a).sort (·≤·)

theorem mem_firstGap {x : ℕ} :
    x∈firstGap F Γ a ↔ x∈F ∧ x∉Γ ∧ x<a := by
  unfold firstGap
  rw [Finset.mem_sort]
  simp only [Finset.mem_filter,Finset.mem_sdiff,List.mem_toFinset,and_assoc]

theorem first_gap_plan_exact (policy : Worlds.PrefixClass Accept)
    (closed : ClearClosed W [] F) (ma : a∈F)
    (paid : Worlds.Block Accept Γ a (W.drop (a-1))) (bound : ∀ k∈F,0<k) :
    let B := firstGap F Γ a
    (Worlds.Plan Accept W Γ B ↔ Worlds.Plan Accept (W.take (a-1)) Γ B) ∧
    Worlds.Block Accept (B.reverse++Γ) a (W.drop (a-1)) := by
  intro B
  have order : B.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have oldCert : Worlds.Block Accept (B.reverse++Γ) a (W.drop (a-1)) := by
    apply block_add_newest paid
    refine initial_replay_tail_clear (z:=a) closed ma paid.1 le_rfl ?_ ?_
    · intro x m
      obtain ⟨mF,_,below⟩ := mem_firstGap.mp (List.mem_reverse.mp m)
      exact ⟨mF,below⟩
    intro x m below
    by_cases earlier : x∈Γ
    · exact List.mem_append_right _ earlier
    exact List.mem_append_left _ (List.mem_reverse.mpr (mem_firstGap.mpr ⟨m,earlier,below⟩))
  refine ⟨plan_congr_block ?_,oldCert⟩
  intro P z Q form
  have hit : z∈B := form.symm ▸ List.mem_append_right P (List.mem_cons_self ..)
  obtain ⟨mz,_,lt⟩ := mem_firstGap.mp hit
  have sorted := List.pairwise_append.mp (form ▸ order)
  have prev (x : ℕ) (m : x∈P) : x<z := sorted.2.2 x m z (List.mem_cons_self ..)
  refine first_gap_single_test policy closed ma mz paid (bound _ mz) lt ?_ ?_
  · intro x m
    have old := List.mem_reverse.mp m
    exact ⟨(mem_firstGap.mp (form.symm ▸ List.mem_append_left _ old)).1,prev x old⟩
  intro x m prior
  by_cases known : x∈Γ
  · exact List.mem_append_right _ known
  have original : x∈B := mem_firstGap.mpr ⟨m,known,prior.trans lt⟩
  rw [form] at original
  rcases List.mem_append.mp original with earlier|late
  · exact List.mem_append_left _ (List.mem_reverse.mpr earlier)
  rcases List.mem_cons.mp late with rfl|late
  · omega
  exact ((List.pairwise_cons.mp sorted.2.1).1 _ late |>.not_gt prior).elim

/-- The original upper save at the end of the first gap is recovered
once the shorter chronological tests pass; no independent rank
payment at the old cutoff is necessary. -/
theorem first_gap_restore (policy : Worlds.PrefixClass Accept)
    (stable : Stable W) (v : Valid W) (world : Worlds.Real Accept Γ W)
    (closed : ClearClosed W [] F) (ma : a∈F) (alo : 3≤a) (hi : a≤W.length)
    (past : ∀ x∈Γ,x<a) (range : ∀ k∈F,3≤k)
    (ordered : ∀ x∈firstGap F Γ a,∀ k∈Γ,k<x)
    (prior : Worlds.Block Accept Γ a (W.drop (a-1)))
    (localPays : Worlds.Plan Accept (W.take (a-1)) Γ (firstGap F Γ a)) :
    Worlds.Real Accept (a::(firstGap F Γ a).reverse++Γ) W := by
  let B := firstGap F Γ a
  obtain ⟨same,reuse⟩ := first_gap_plan_exact policy closed ma prior (fun x m=>(by have := range x m;omega))
  have sorted : B.Pairwise (·<·) := (Finset.sortedLT_sort _).pairwise
  have lim (x : ℕ) (m : x∈B) : 3≤x ∧ x≤W.length ∧ ∀ k∈Γ,k<x := by
    obtain ⟨mem,_,below⟩ := mem_firstGap.mp m
    exact ⟨range x mem,below.le.trans hi,ordered x m⟩
  have paid := (world.plan_iff v stable sorted lim).mp (same.mpr localPays)
  have older (x : ℕ) (m : x∈B.reverse++Γ) : x<a := by
    rcases List.mem_append.mp m with added|old
    · exact (mem_firstGap.mp (List.mem_reverse.mp added)).2.2
    exact past _ old
  exact (paid.saveAbove v stable alo hi older).mpr reuse

/-- For the actual minimum rewind we do not have to assume the
chronology of the first gap or supply its upper certificate. Both
come from the real old family. -/
theorem minimum_rewind_first_gap {S : Finset ℕ} (old : Real Γ W) (syn : Tape W)
    (valid : ∀ x∈S,3≤x ∧ x≤W.length) :
    let F := replayFamily W Γ S
    let D := replayKeep Γ F
    D≠Γ →
    ∃ (P : List ℕ) (a : ℕ), Γ=P++a::D ∧
      (Worlds.Plan Tape W D (firstGap F D a) ↔ Worlds.Plan Tape (W.take (a-1)) D (firstGap F D a)) ∧
      (Worlds.Plan Tape (W.take (a-1)) D (firstGap F D a) →
        Real (a::(firstGap F D a).reverse++D) W) := by
  intro F D changed
  let f : ℕ→Bool := fun k=>decide (∃ x∈F\Γ.toFinset,x≤k)
  let L := Γ.takeWhile f
  have eq : L++D=Γ := List.takeWhile_append_dropWhile
  have nonempty : L≠[] := by
    intro e
    rw [e,List.nil_append] at eq
    exact changed eq
  let a := L.getLast nonempty
  have split : Γ=L.dropLast++a::D := by
    calc
      Γ=L++D := eq.symm
      _=(L.dropLast++[a])++D := congrArg (fun x=>x++D) (List.dropLast_append_getLast nonempty).symm
      _=L.dropLast++a::D := List.append_assoc ..
  have ma : a∈Γ := split.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
  have older (x : ℕ) (m : x∈D) : x<a := by
    have p := (List.pairwise_append.mp (split ▸ old.descending)).2.1
    exact (List.pairwise_cons.mp p).1 x m
  have drop {T L : List ℕ} (u : Real (L++T) W) : Real T W := by
    induction L with
    | nil => exact u
    | cons k L ih => exact ih u.tail
  have paid : Block D a (W.drop (a-1)) := (Worlds.pushed.mp (drop (split ▸ old))).2.2.2.2
  have seed : ∀ x∈Γ.toFinset∪S,3≤x ∧ x≤W.length ∧ x∉([]:List ℕ) := by
    intro x m
    have b : 3≤x ∧ x≤W.length := (Finset.mem_union.mp m).elim (fun h=>old.bound (List.mem_toFinset.mp h)) (valid _)
    exact ⟨b.1,b.2,by simp⟩
  obtain ⟨inc,closed,_⟩ := clearAugment_exact (W:=W) (Γ:=[]) seed
  have maF : a∈F := inc (Finset.mem_union_left _ (List.mem_toFinset.mpr ma))
  have range (k : ℕ) (m : k∈F) : 3≤k := (clearIter_bounds (n:=W.length+2) seed k m).1
  have bound := old.bound ma
  obtain ⟨port,go,_⟩ := minimum_rewind old valid
  have quiet := (first_gap_plan_exact policy closed maF paid (fun x m=>by have := range x m;omega)).1
  refine ⟨L.dropLast,a,split,quiet,?_⟩
  apply first_gap_restore policy (clean_stable syn.1 syn.2) syn.1 port closed maF bound.1 bound.2 older range ?_ paid
  intro x m k mk
  obtain ⟨mem,notKept,_⟩ := mem_firstGap.mp m
  exact (go.2.2 x ((Finset.mem_sort (·≤·)).mpr (Finset.mem_sdiff.mpr
    ⟨mem,fun h=>notKept (List.mem_toFinset.mp h)⟩))).2.2 _ mk

#print axioms first_gap_plan_exact
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
