import LogicUnity.Lanes.AstraA8.HistoryPaymentDependencies

/-! Exact Clear planning, weaker than tight support closure.
A non-source external name may remain unpaid if it is above
every previously installed save. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Γ : List ℕ} {W : Pat} {S T : Finset ℕ} {p x n : ℕ}

def queriedSource (W : Pat) (p x : ℕ) : Bool :=
  (W.drop (p-1)).any fun r=>r.1.contains x && decide (src r=x)

theorem queriedSource_iff :
    queriedSource W p x=true ↔ ∃ r∈W.drop (p-1),x∈r.1 ∧ src r=x := by
  simp only [queriedSource,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq]

def forcedAt (W : Pat) (Γ : List ℕ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (deps W Γ p).filter fun x=>
    queriedSource W p x || Γ.any (fun k=>decide (x≤k)) ||
      decide (∃ k∈S,x≤k ∧ k<p)

theorem forcedAt_iff :
    x∈forcedAt W Γ S p ↔ x∈deps W Γ p ∧
      ((∃ r∈W.drop (p-1),x∈r.1 ∧ src r=x) ∨
       (∃ k∈Γ,x≤k) ∨ (∃ k∈S,x≤k ∧ k<p)) := by
  simp only [forcedAt,Finset.mem_filter, Bool.or_eq_true,queriedSource_iff,List.any_eq_true,
    decide_eq_true_eq,or_assoc]

def ClearClosed (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S,forcedAt W Γ S p⊆S

def clearAdvance (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Finset ℕ :=
  S∪S.biUnion (forcedAt W Γ S)

theorem clearAdvance_grows : S⊆clearAdvance W Γ S := Finset.subset_union_left

theorem forcedAt_mono (sub : S⊆T) : forcedAt W Γ S p⊆forcedAt W Γ T p := by
  intro x m
  obtain ⟨dep,r|r|⟨k,mk,lb,ub⟩⟩ := forcedAt_iff.mp m
  · exact forcedAt_iff.mpr ⟨dep,.inl r⟩
  · exact forcedAt_iff.mpr ⟨dep,.inr (.inl r)⟩
  exact forcedAt_iff.mpr ⟨dep,.inr (.inr ⟨k,sub mk,lb,ub⟩)⟩

theorem clearAdvance_mono (sub : S⊆T) : clearAdvance W Γ S⊆clearAdvance W Γ T := by
  intro x m
  rcases Finset.mem_union.mp m with old|new
  · exact Finset.mem_union_left _ (sub old)
  obtain ⟨k,mk,h⟩ := Finset.mem_biUnion.mp new
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,sub mk,forcedAt_mono sub h⟩)

theorem clear_closed_iff : ClearClosed W Γ S ↔ clearAdvance W Γ S=S := by
  constructor
  · intro c
    apply Finset.Subset.antisymm _ clearAdvance_grows
    intro x m
    rcases Finset.mem_union.mp m with old|new
    · exact old
    obtain ⟨k,mk,h⟩ := Finset.mem_biUnion.mp new
    exact c k mk h
  intro h p mp x mx
  exact h ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,mp,mx⟩)

theorem clearAdvance_bounds {top : ℕ} (bounds : ∀ x∈S,3≤x ∧ x≤top ∧ x∉Γ) :
    ∀ x∈clearAdvance W Γ S,3≤x ∧ x≤top ∧ x∉Γ := by
  intro x m
  rcases Finset.mem_union.mp m with old|new
  · exact bounds _ old
  obtain ⟨p,mp,forced⟩ := Finset.mem_biUnion.mp new
  have d := dep_mem.mp (forcedAt_iff.mp forced).1
  exact ⟨d.2.1,d.2.2.1.le.trans (bounds p mp).2.1,d.2.2.2⟩

def clearIter (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : ℕ→Finset ℕ
  | 0=>S
  | n+1=>clearAdvance W Γ (clearIter W Γ S n)

def clearAugment (W : Pat) (Γ : List ℕ) (S : Finset ℕ) : Finset ℕ :=
  clearIter W Γ S (W.length+2)

theorem clearIter_grows : S⊆clearIter W Γ S n := by
  induction n with
  | zero => exact fun _ h=>h
  | succ n ih => exact ih.trans clearAdvance_grows

theorem clearIter_bounds {top : ℕ} (bounds : ∀ x∈S,3≤x ∧ x≤top ∧ x∉Γ) :
    ∀ x∈clearIter W Γ S n,3≤x ∧ x≤top ∧ x∉Γ := by
  induction n with
  | zero => exact bounds
  | succ n ih => exact clearAdvance_bounds ih

theorem clearIter_least (bound : ClearClosed W Γ T) (small : S⊆T) : clearIter W Γ S n⊆T := by
  induction n with
  | zero => exact small
  | succ n ih =>
    have e := clearAdvance_mono (W:=W) (Γ:=Γ) ih
    rw [(clear_closed_iff.mp bound)] at e
    exact e

private theorem clearIter_card_of_open (openStep : ¬ClearClosed W Γ (clearIter W Γ S n)) :
    S.card+n≤(clearIter W Γ S n).card := by
  induction n with
  | zero => simp [clearIter]
  | succ n ih =>
    have prior : ¬ClearClosed W Γ (clearIter W Γ S n) := by
      intro c
      apply openStep
      change ClearClosed W Γ (clearAdvance W Γ (clearIter W Γ S n))
      rwa [clear_closed_iff.mp c]
    have strict : clearIter W Γ S n ⊂ clearAdvance W Γ (clearIter W Γ S n) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨clearAdvance_grows,fun e=>prior (clear_closed_iff.mpr e.symm)⟩
    have grow := Finset.card_lt_card strict
    have below := ih prior
    change S.card+(n+1)≤(clearAdvance W Γ (clearIter W Γ S n)).card
    omega

theorem clearAugment_exact (upper : ∀ x∈S,3≤x ∧ x≤W.length ∧ x∉Γ) :
    S⊆clearAugment W Γ S ∧ ClearClosed W Γ (clearAugment W Γ S) ∧
      ∀ T,ClearClosed W Γ T → S⊆T → clearAugment W Γ S⊆T := by
  refine ⟨clearIter_grows,?_,fun _=>clearIter_least⟩
  by_contra no
  have large := clearIter_card_of_open no
  have fit : clearAugment W Γ S⊆Finset.range (W.length+1) := by
    intro x mx
    exact Finset.mem_range.mpr (by have := (clearIter_bounds upper x mx).2.1;omega)
  have cap := Finset.card_le_card fit
  rw [Finset.card_range] at cap
  change S.card+(W.length+2)≤(clearAugment W Γ S).card at large
  omega

def ClearSchedule (W : Pat) (Γ : List ℕ) (B : List ℕ) : Prop :=
  B.Pairwise (·<·) ∧
  ∀ p∈B,Clear (B.takeWhile (fun x=>decide (x<p))++Γ) p (W.drop (p-1))

theorem clear_schedule_iff {B : List ℕ} :
    ClearSchedule W Γ B ↔ B.Pairwise (·<·) ∧ ClearClosed W Γ B.toFinset := by
  constructor
  · rintro ⟨sorted,checked⟩
    refine ⟨sorted,?_⟩
    intro p mp x m
    rw [List.mem_toFinset] at mp ⊢
    obtain ⟨dep,why⟩ := forcedAt_iff.mp m
    obtain ⟨⟨r,mr,mx⟩,lo,hi,absent⟩ := dep_mem.mp dep
    have outcome := checked p mp r mr x mx
    have pay (r : R) (mr : r∈W.drop (p-1)) (mx : x∈r.1)
        (needed : ¬((∀ k∈B.takeWhile (fun x=>decide (x<p))++Γ,k<x) ∧ x≠src r)) :
        x∈B := by
      rcases checked p mp r mr x mx with small|saved|internal|free
      · omega
      · exact ((in_sorted_before sorted).mp ((List.mem_append.mp saved).resolve_right absent)).1
      · omega
      exact (needed free).elim
    rcases why with ⟨t,mt,named,eq⟩|⟨k,mk,lower⟩|⟨k,mk,lower,pre⟩
    · exact pay t mt named (fun ok=>ok.2 eq.symm)
    · exact pay r mr mx (fun ok=>(ok.1 _ (List.mem_append_right _ mk)).not_ge lower)
    have prev := (in_sorted_before sorted).mpr ⟨List.mem_toFinset.mp mk,pre⟩
    exact pay r mr mx (fun ok=>(ok.1 _ (List.mem_append_left _ prev)).not_ge lower)
  rintro ⟨sorted,c⟩
  refine ⟨sorted,?_⟩
  intro p mp r mr x mx
  by_cases low : x≤2
  · exact .inl low
  by_cases inside : p≤x
  · exact .inr (.inr (.inl inside))
  by_cases paid : x∈B.takeWhile (fun x=>decide (x<p))++Γ
  · exact .inr (.inl paid)
  have absent : x∉Γ := fun e=>paid (List.mem_append_right _ e)
  have dep : x∈deps W Γ p := dep_mem.mpr ⟨⟨r,mr,mx⟩,by omega,by omega,absent⟩
  have impossible (trigger : (∃ t∈W.drop (p-1),x∈t.1 ∧ src t=x) ∨
      (∃ k∈Γ,x≤k) ∨ (∃ k∈B.toFinset,x≤k ∧ k<p)) : False := by
    have forced := c _ (List.mem_toFinset.mpr mp) (forcedAt_iff.mpr ⟨dep,trigger⟩)
    exact paid (List.mem_append_left _ ((in_sorted_before sorted).mpr ⟨List.mem_toFinset.mp forced,by omega⟩))
  refine .inr (.inr (.inr ⟨?_,fun e=>impossible (.inl ⟨r,mr,mx,e.symm⟩)⟩))
  intro k mk
  by_contra! ge
  rcases List.mem_append.mp mk with pre|old
  · obtain ⟨m,h⟩ := (in_sorted_before sorted).mp pre
    exact impossible (.inr (.inr ⟨k,List.mem_toFinset.mpr m,ge,h⟩))
  exact impossible (.inr (.inl ⟨k,old,ge⟩))

def AppendClearSchedule (W : Pat) (Γ : List ℕ) (seed : Finset ℕ) (B : List ℕ) : Prop :=
  ClearSchedule W Γ B ∧ seed⊆B.toFinset ∧
    ∀ p∈B,3≤p ∧ p≤W.length ∧ ∀ k∈Γ,k<p

/-- The exact, not just tight, criterion for a forward schedule.
An earlier forced address not above the old family rules out every
append-only enlargement. Positive output does not certify rank. -/
theorem append_clear_schedule_iff (valid : ∀ x∈S,3≤x ∧ x≤W.length ∧ x∉Γ) :
    (∃ B,AppendClearSchedule W Γ S B) ↔
    ∀ x∈clearAugment W Γ S,∀ k∈Γ,k<x := by
  obtain ⟨incl,closed,least⟩ := clearAugment_exact valid
  constructor
  · rintro ⟨B,checked,seed,older⟩ x mx k mk
    have inB := least B.toFinset (clear_schedule_iff.mp checked).2 seed mx
    exact (older x (List.mem_toFinset.mp inB)).2.2 k mk
  intro forward
  let A := clearAugment W Γ S
  let B := A.sort (·≤·)
  have same : B.toFinset=A := by ext x;rw [List.mem_toFinset,Finset.mem_sort]
  refine ⟨B,clear_schedule_iff.mpr ⟨A.sortedLT_sort.pairwise,by rwa [same]⟩,?_,?_⟩
  · rw [same];exact incl
  intro x mx
  have inside := (Finset.mem_sort (·≤·)).mp mx
  have b := clearIter_bounds valid x inside
  exact ⟨b.1,b.2.1,forward _ inside⟩

/-- An unpaid name below a realized newest cut that survives into
a later suffix was allowed only as a free, non-source name. It
now lies in a genuine gap between already installed saves. -/
theorem fenced_old_nonsource {j : ℕ} {r : R} (world : Real (j::Γ) W)
    (jp : j<p) (mr : r∈W.drop (p-1)) (name : x∈r.1) (lo : 3≤x)
    (gap : x<j) (absent : x∉Γ) :
    (∀ k∈Γ,k<x) ∧ x≠src r := by
  have old : Clear Γ j (W.drop (j-1)) := (Worlds.pushed.mp world).2.2.2.2.1
  have sub : W.drop (p-1)<:+W.drop (j-1) := by
    have eq : (W.drop (j-1)).drop (p-j)=W.drop (p-1) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [←eq]
    exact List.drop_suffix _ _
  rcases old _ (sub.subset mr) _ name with small|paid|after|free
  · omega
  · exact (absent paid).elim
  · omega
  exact free

theorem horizon_of_extra_saves {q : R} {Δ : List ℕ} {top : ℕ}
    (older : Horizon Γ q) (included : Paid Γ q top⊆Δ)
    (bounded : ∀ x∈Δ,x∈Γ ∨ x≤top) : Horizon Δ q := by
  intro y my low no x mx
  have past : top<y := by
    by_contra! small
    exact no (included (paid_past my low small))
  rcases bounded x mx with prior|new
  · exact older _ my low (fun m=>no (included (paid_contains m))) _ prior
  exact new.trans_lt past

/-- Extra names in the least clear augmentation do not invalidate
the original caller horizon. Once their separate rank certificates
are supplied, the existing support descent applies to the enlarged
family, not only to the names on the original caller. -/
theorem Obstruction.pay_clear_augmentation {q : R} {top : ℕ}
    (o : Obstruction Γ W q) (h : Horizon Γ q) (s : Tape W) (cap : top≤W.length)
    (cover : ∀ r∈spanRows W q, src r<cutLo q → cutLo q<act q (src r) → act q (src r)≤top)
    (forward : ∀ x∈clearAugment W Γ (Due Γ q top).toFinset,∀ k∈Γ,k<x)
    (plan : Worlds.Plan Tape W Γ ((clearAugment W Γ (Due Γ q top).toFinset).sort (·≤·))) :
    let Δ := ((clearAugment W Γ (Due Γ q top).toFinset).sort (·≤·)).reverse++Γ
    ∃ g Y r, Carries Δ g ∧ Obstruction (Δ.map g) Y r ∧
      Horizon (Δ.map g) r ∧ weight (Δ.map g) r<weight Δ q := by
  intro Δ
  let A := clearAugment W Γ (Due Γ q top).toFinset
  let T := A.sort (·≤·)
  have seedBounds : ∀ x∈(Due Γ q top).toFinset,3≤x ∧ x≤top ∧ x∉Γ := by
    intro x mx
    have m := due_mem.mp (List.mem_toFinset.mp mx)
    exact m.2
  have bounds (x : ℕ) (mx : x∈T) := clearIter_bounds (n:=W.length+2) seedBounds x (Finset.mem_sort (·≤·)|>.mp mx)
  have ord : T.Pairwise (·<·) := A.sortedLT_sort.pairwise
  have orderBounds (x : ℕ) (mx : x∈T) : 3≤x ∧ x≤W.length ∧ ∀ j∈Γ,j<x :=
    ⟨(bounds x mx).1,(bounds x mx).2.1.trans cap,forward _ ((Finset.mem_sort (·≤·)).mp mx)⟩
  have u : Real Δ W := (o.1.plan_iff s.1 (clean_stable s.1 s.2) ord orderBounds).mp plan
  have coveredPaid : Paid Γ q top⊆Δ := by
    intro x mx
    rcases List.mem_append.mp mx with add|old
    · apply List.mem_append_left
      apply List.mem_reverse.mpr
      exact (Finset.mem_sort (·≤·)).mpr (clearIter_grows (List.mem_toFinset.mpr (List.mem_reverse.mp add)))
    exact List.mem_append_right _ old
  have bounded : ∀ x∈Δ,x∈Γ ∨ x≤top := by
    intro x mx
    rcases List.mem_append.mp mx with add|old
    · exact .inr (bounds x (List.mem_reverse.mp add)).2.1
    exact .inl old
  have ready : Obstruction Δ W q := ⟨u,fun x mx lo le=>coveredPaid (paid_contains (o.2.1 x mx lo le)),o.2.2⟩
  apply ready.descend_labeled (horizon_of_extra_saves h coveredPaid bounded)
  rintro ⟨r,m,low,high,no⟩
  have row := rowAt_last o.2.2.tape.1
  have a : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  have b := o.moving.1
  have inRow := (act_old row low (by omega) (by omega)).2
  exact no (coveredPaid (paid_past inRow (by omega) (cover _ m low high)))

/-- A syntactically correct schedule either pays, or supplies an exact
first rank debt with every earlier save already certified. -/
theorem clear_schedule_rank_outcomes (world : Real Γ W) (syn : Tape W) {B : List ℕ}
    (clear : ClearSchedule W Γ B)
    (bounds : ∀ x∈B,3≤x ∧ x≤W.length ∧ ∀ k∈Γ,k<x) :
    Worlds.Plan Tape W Γ B ∨ ∃ (P : List ℕ) (p : ℕ) (Q : List ℕ),
      B=P++p::Q ∧ Real (P.reverse++Γ) W ∧ RankPaymentDebt (P.reverse++Γ) W p := by
  have sorted := clear.1
  by_cases rank : Worlds.Plan Tape W Γ B
  · exact .inl rank
  right
  have stable := clean_stable syn.1 syn.2
  have no : ¬Real (B.reverse++Γ) W := fun paid=>rank ((world.plan_iff syn.1 stable sorted bounds).mpr paid)
  obtain ⟨P,p,Q,form,paid,failed⟩ := first_failed_receiving_cut world syn sorted bounds no
  have atP : p∈B := form.symm ▸ List.mem_append_right P (List.mem_cons_self ..)
  obtain ⟨low,high,old⟩ := bounds p atP
  have pair := List.pairwise_append.mp (form ▸ sorted)
  have prev (y : ℕ) (m : y∈P) : y<p := pair.2.2 y m p (List.mem_cons_self ..)
  have order : ∀ y∈P.reverse++Γ,y<p := by
    intro y my
    rcases List.mem_append.mp my with m|m
    · exact prev _ (List.mem_reverse.mp m)
    exact old _ m
  have sameNames (y : ℕ) : y∈B.takeWhile (fun x=>decide (x<p)) ↔ y∈P.reverse := by
    rw [in_sorted_before sorted,List.mem_reverse]
    constructor
    · rintro ⟨mb,before⟩
      rw [form] at mb
      rcases List.mem_append.mp mb with prior|late
      · exact prior
      rcases List.mem_cons.mp late with rfl|q
      · omega
      exact ((List.pairwise_cons.mp pair.2.1).1 _ q).not_ge before.le |>.elim
    exact fun m=>⟨form.symm ▸ List.mem_append_left _ m,prev _ m⟩
  have adm : Clear (P.reverse++Γ) p (W.drop (p-1)) := by
    intro t mt x mx
    rcases clear.2 p atP t mt x mx with low|saved|internal|ha
    · exact .inl low
    · rcases List.mem_append.mp saved with first|last
      · exact .inr (.inl (List.mem_append_left _ ((sameNames x).mp first)))
      exact .inr (.inl (List.mem_append_right _ last))
    · exact .inr (.inr (.inl internal))
    refine .inr (.inr (.inr ⟨?_,ha.2⟩))
    intro y m
    rcases List.mem_append.mp m with first|last
    · exact ha.1 _ (List.mem_append_left _ ((sameNames y).mpr first))
    exact ha.1 _ (List.mem_append_right _ last)
  exact ⟨P,p,Q,form,paid,(failed_payment_debt paid syn low high order failed).resolve_left
    (fun clash=>clash adm)⟩

/-- Running the least syntactic enlargement gives exactly one of
three useful outcomes: an older forced name, paid rank tests, or
a first genuine rank debt with no remaining Clear defect. -/
theorem clear_plan_outcomes (world : Real Γ W) (syn : Tape W)
    (valid : ∀ x∈S,3≤x ∧ x≤W.length ∧ x∉Γ) :
    let A := clearAugment W Γ S
    let B := A.sort (·≤·)
    (∃ x∈A,∃ k∈Γ,x≤k) ∨
      (AppendClearSchedule W Γ S B ∧
        (Worlds.Plan Tape W Γ B ∨ ∃ (P : List ℕ) (p : ℕ) (Q : List ℕ),
          B=P++p::Q ∧ Real (P.reverse++Γ) W ∧ RankPaymentDebt (P.reverse++Γ) W p)) := by
  intro A B
  by_cases forward : ∀ x∈A,∀ k∈Γ,k<x
  · right
    obtain ⟨seed,closed,_⟩ := clearAugment_exact valid
    have same : B.toFinset=A := by ext x;rw [List.mem_toFinset,Finset.mem_sort]
    have sorted : B.Pairwise (·<·) := A.sortedLT_sort.pairwise
    have clear : ClearSchedule W Γ B := clear_schedule_iff.mpr ⟨sorted,by rwa [same]⟩
    have bounds (x : ℕ) (mx : x∈B) : 3≤x ∧ x≤W.length ∧ ∀ k∈Γ,k<x := by
      have m := (Finset.mem_sort (·≤·)).mp mx
      have bb := clearIter_bounds valid x m
      exact ⟨bb.1,bb.2.1,forward _ m⟩
    refine ⟨⟨clear,by rw [same];exact seed,bounds⟩,?_⟩
    exact clear_schedule_rank_outcomes world syn clear bounds
  left
  push Not at forward
  exact forward

#print axioms clear_plan_outcomes
#print axioms Obstruction.pay_clear_augmentation
#print axioms clear_schedule_iff
#print axioms append_clear_schedule_iff
#print axioms fenced_old_nonsource
#print axioms clearAugment_exact
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
