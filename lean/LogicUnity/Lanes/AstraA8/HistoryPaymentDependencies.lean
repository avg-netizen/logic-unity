import LogicUnity.Lanes.AstraA8.HistoryFailedPayment

/-! Compute the least set of new cuts that can make every proposed
suffix tight. Edges point strictly to older addresses, so a single
descending scan closes the support obligations. Rank tests remain
separate. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Γ : List ℕ} {W : Pat} {S T : Finset ℕ} {p x n : ℕ}

def deps (W : Pat) (Γ : List ℕ) (p : ℕ) : Finset ℕ :=
  (((W.drop (p-1)).flatMap Prod.fst).filter fun x=>decide (3≤x ∧ x<p ∧ x∉Γ)).toFinset

theorem dep_mem :
    x∈deps W Γ p ↔ (∃ r∈W.drop (p-1),x∈r.1) ∧ 3≤x ∧ x<p ∧ x∉Γ := by
  rw [deps,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_flatMap]

def supportScan (W : Pat) (Γ : List ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0,S => S
  | n+1,S => supportScan W Γ n (if n+1∈S then S∪deps W Γ (n+1) else S)

def SupportClosed (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S,deps W Γ p⊆S

theorem supportScan_grows : S⊆supportScan W Γ n S := by
  induction n generalizing S with
  | zero => exact fun _ h=>h
  | succ n ih =>
    rw [supportScan]
    apply Finset.Subset.trans _ ih
    split
    · exact Finset.subset_union_left
    exact fun _ h=>h

theorem supportScan_above (h : n<x) : x∈supportScan W Γ n S ↔ x∈S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [supportScan,ih (by omega)]
    split
    · rw [Finset.mem_union]
      exact or_iff_left (fun m=>h.not_gt (dep_mem.mp m).2.2.1)
    rfl

theorem supportScan_upper (bound : ∀ x∈S,x≤W.length) :
    ∀ x∈supportScan W Γ n S,x≤W.length := by
  induction n generalizing S with
  | zero => exact bound
  | succ n ih =>
    rw [supportScan]
    apply ih
    split
    next hit =>
      intro x mx
      rcases Finset.mem_union.mp mx with prior|new
      · exact bound _ prior
      exact ((dep_mem.mp new).2.2.1.le).trans (bound _ hit)
    exact bound

theorem supportScan_closed_below :
    ∀ p≤n, p∈supportScan W Γ n S → deps W Γ p⊆supportScan W Γ n S := by
  induction n generalizing S with
  | zero =>
    intro p h _ x mx
    have eq := Nat.eq_zero_of_le_zero h
    subst p
    have := (dep_mem.mp mx).2.2.1
    omega
  | succ n ih =>
    intro p bound active
    rw [supportScan] at active ⊢
    rcases bound.eq_or_lt with e|lt
    · subst p
      have start := (supportScan_above (by omega : n<n+1)).mp active
      have inS : n+1∈S := by
        by_contra no
        simp [no] at start
      rw [if_pos inS]
      exact Finset.subset_union_right.trans supportScan_grows
    exact ih p (by omega) active

theorem supportScan_least (closed : SupportClosed W Γ T) (inc : S⊆T) :
    supportScan W Γ n S⊆T := by
  induction n generalizing S with
  | zero => exact inc
  | succ n ih =>
    rw [supportScan]
    apply ih
    split
    next hit => exact Finset.union_subset inc (closed _ (inc hit))
    exact inc

def supportAugment (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Finset ℕ :=
  supportScan W Γ W.length S

theorem supportAugment_exact (upper : ∀ x∈S,x≤W.length) :
    S⊆supportAugment W Γ S ∧ SupportClosed W Γ (supportAugment W Γ S) ∧
    ∀ T,SupportClosed W Γ T → S⊆T → supportAugment W Γ S⊆T := by
  refine ⟨supportScan_grows,?_,fun _=>supportScan_least⟩
  intro p mp
  exact supportScan_closed_below p (supportScan_upper upper _ mp) mp

/-- Each dependency test is exact for tightness at that cut once
the newly installed earlier cuts are known. -/
theorem tight_iff_deps {A : List ℕ} :
    Tight (A++Γ) p (W.drop (p-1)) ↔ ∀ x∈deps W Γ p,x∈A := by
  constructor
  · intro tight x mx
    obtain ⟨⟨r,mr,named⟩,lo,hi,old⟩ := dep_mem.mp mx
    rcases tight _ mr _ named with low|paid|inside
    · omega
    · exact (List.mem_append.mp paid).resolve_right old
    omega
  intro cover r mr x mx
  by_cases low : x≤2
  · exact .inl low
  by_cases inside : p≤x
  · exact .inr (.inr inside)
  by_cases saved : x∈Γ
  · exact .inr (.inl (List.mem_append_right _ saved))
  exact .inr (.inl (List.mem_append_left _ (cover x (dep_mem.mpr ⟨⟨r,mr,mx⟩,by omega,by omega,saved⟩))))

theorem supportScan_new_names (ok : ∀ x∈S,3≤x ∧ x∉Γ) :
    ∀ x∈supportScan W Γ n S,3≤x ∧ x∉Γ := by
  induction n generalizing S with
  | zero => exact ok
  | succ n ih =>
    rw [supportScan]
    apply ih
    split
    · intro x mx
      rcases Finset.mem_union.mp mx with prior|later
      · exact ok _ prior
      have h := dep_mem.mp later
      exact ⟨h.2.1,h.2.2.2⟩
    exact ok

theorem in_sorted_before {T : List ℕ} (sorted : T.Pairwise (·<·)) :
    x∈T.takeWhile (fun a=>decide (a<p)) ↔ x∈T ∧ x<p := by
  induction T with
  | nil => simp
  | cons y T ih =>
    have sub := List.pairwise_cons.mp sorted
    by_cases h : y<p
    · simp only [List.takeWhile_cons,decide_eq_true h,if_true,List.mem_cons,ih sub.2]
      exact ⟨fun z=>z.elim (fun eq=>⟨.inl eq,eq.symm ▸ h⟩) (fun z=>⟨.inr z.1,z.2⟩),
        fun z=>z.1.elim Or.inl (fun m=>.inr ⟨m,z.2⟩)⟩
    rw [List.takeWhile_cons,if_neg (fun yes=>h (of_decide_eq_true yes))]
    simp only [List.not_mem_nil,false_iff]
    intro a
    rcases List.mem_cons.mp a.1 with rfl|m
    · exact h a.2
    exact h ((sub.1 _ m).trans a.2)

def TightSchedule (W : Pat) (Γ : List ℕ) (T : List ℕ) : Prop :=
  T.Pairwise (·<·) ∧
  ∀ p∈T,Tight (T.takeWhile (fun a=>decide (a<p))++Γ) p (W.drop (p-1))

theorem tight_schedule_iff {T : List ℕ} :
    TightSchedule W Γ T ↔ T.Pairwise (·<·) ∧ SupportClosed W Γ T.toFinset := by
  constructor
  · rintro ⟨sorted,tight⟩
    refine ⟨sorted,?_⟩
    intro p mp x mx
    rw [List.mem_toFinset] at mp ⊢
    have mid := tight_iff_deps.mp (tight p mp) _ mx
    exact ((in_sorted_before sorted).mp mid).1
  rintro ⟨sorted,closed⟩
  refine ⟨sorted,?_⟩
  intro p mp
  apply tight_iff_deps.mpr
  intro x mx
  exact (in_sorted_before sorted).mpr ⟨List.mem_toFinset.mp
    (closed _ (List.mem_toFinset.mpr mp) mx),(dep_mem.mp mx).2.2.1⟩

def AppendTightSchedule (W : Pat) (Γ : List ℕ) (seed : Finset ℕ) (T : List ℕ) : Prop :=
  TightSchedule W Γ T ∧ seed⊆T.toFinset ∧
    ∀ p∈T,3≤p ∧ p≤W.length ∧ ∀ k∈Γ,k<p

/-- The minimal augmentation decides whether all support tests can
be met without reopening an earlier saved cut. This equivalence
does not assert that the separate rank tests will pass. -/
theorem append_tight_schedule_iff (valid : ∀ x∈S,3≤x ∧ x≤W.length ∧ x∉Γ) :
    (∃ T,AppendTightSchedule W Γ S T) ↔
    ∀ x∈supportAugment W Γ S,∀ k∈Γ,k<x := by
  have upper : ∀ x∈S,x≤W.length := fun x mx=>(valid x mx).2.1
  obtain ⟨incl,closed,least⟩ := supportAugment_exact (Γ:=Γ) upper
  constructor
  · rintro ⟨T,schedule,seed,order⟩ x mx k mk
    have inside := least T.toFinset (tight_schedule_iff.mp schedule).2 seed mx
    exact (order x (List.mem_toFinset.mp inside)).2.2 k mk
  intro earlier
  let A := supportAugment W Γ S
  let T := A.sort (·≤·)
  have same : T.toFinset=A := by ext x;rw [List.mem_toFinset,Finset.mem_sort]
  have sorted : T.Pairwise (·<·) := A.sortedLT_sort.pairwise
  refine ⟨T,?_,?_,?_⟩
  · exact tight_schedule_iff.mpr ⟨sorted,by rwa [same]⟩
  · rw [same];exact incl
  intro p mp
  have m := (Finset.mem_sort (·≤·)).mp mp
  have ok := supportScan_new_names (Γ:=Γ) (W:=W) (n:=W.length)
    (fun x mx=>⟨(valid x mx).1,(valid x mx).2.2⟩) p m
  exact ⟨ok.1,supportScan_upper upper _ m,earlier _ m⟩

/-- If an unsaved used name is already below an old save, adding
only later names cannot repair the clear defect at this cut. -/
theorem uncleared_lower_name {A : List ℕ} {r : R}
    (mr : r∈W.drop (p-1)) (mx : x∈r.1) (lo : 3≤x) (hi : x<p)
    (absent : x∉Γ) (older : ∃ k∈Γ,x≤k) (added : ∀ a∈A,x<a) :
    ¬Clear (A++Γ) p (W.drop (p-1)) := by
  intro claim
  rcases claim r mr x mx with small|saved|after|free
  · omega
  · rcases List.mem_append.mp saved with a|g
    · exact (Nat.lt_irrefl _ (added _ a)).elim
    exact absent g
  · omega
  obtain ⟨k,mk,kx⟩ := older
  exact (free.1 _ (List.mem_append_right _ mk)).not_ge kx

#print axioms append_tight_schedule_iff
#print axioms uncleared_lower_name
#print axioms supportAugment_exact
#print axioms tight_iff_deps
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
