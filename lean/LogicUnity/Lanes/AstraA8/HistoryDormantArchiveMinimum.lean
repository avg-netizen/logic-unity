import LogicUnity.Lanes.AstraA8.HistoryLiveMassDescent

/-! An executable guard for newly live names strictly
below the mapped old head. Store one minimum per
archive row, then query the exact half-open read. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {K C W : Pat} {q t r : R} {g : ℕ→ℕ}
variable {b : ℕ} {L : Finset ℕ}

def dormantBelow (Δ : List ℕ) (L : Finset ℕ) (b x : ℕ) : Prop :=
  3≤x ∧ x < b∧ x∈Δ ∧ x∉L

instance (Δ : List ℕ) (L : Finset ℕ) (b x : ℕ) : Decidable (dormantBelow Δ L b x) :=
  inferInstanceAs (Decidable (3≤x ∧ x < b∧ x∈Δ ∧ x∉L))

def rowDormantMinimum (Δ : List ℕ) (L : Finset ℕ) (b : ℕ) (r : R) : Option ℕ :=
  (r.1.filter fun x=>decide (dormantBelow Δ L b x)).min?

def archiveDormantMinimum (Δ : List ℕ) (L : Finset ℕ) (b : ℕ) (K : Pat) (r : R) : Option ℕ :=
  ((spanRows K r).filterMap (rowDormantMinimum Δ L b)).min?

def archiveDormantGuard (Δ : List ℕ) (L : Finset ℕ) (b : ℕ) (K : Pat) (r : R) : Bool :=
  (archiveDormantMinimum Δ L b K r).all fun x=>decide (hd r≤x)

def archiveDormantWitness (Δ : List ℕ) (L : Finset ℕ) (b : ℕ) (K : Pat) (r : R) :
    Option (ℕ × R) :=
  (archiveDormantMinimum Δ L b K r).bind fun x=>
    if x < hd r then ((spanRows K r).find? (fun q=>q.1.contains x)).map (x,·) else none

theorem rowDormantMinimum_spec {x : ℕ} :
    rowDormantMinimum Δ L b r=some x ↔
      x∈r.1 ∧ dormantBelow Δ L b x ∧ ∀ y∈r.1,dormantBelow Δ L b y → x≤y := by
  unfold rowDormantMinimum
  rw [List.min?_eq_some_iff]
  simp only [List.mem_filter,decide_eq_true_eq]
  tauto

theorem archiveDormantMinimum_less_iff :
    (∃ x,archiveDormantMinimum Δ L b K r=some x ∧ x < hd r) ↔
      ∃ s∈spanRows K r, ∃ x∈s.1,dormantBelow Δ L b x ∧ x < hd r := by
  constructor
  · rintro ⟨x,eq,lo⟩
    have mem := (List.min?_eq_some_iff.mp eq).1
    obtain ⟨s,ms,hit⟩ := List.mem_filterMap.mp mem
    have name := rowDormantMinimum_spec.mp hit
    exact ⟨s,ms,x,name.1,name.2.1,lo⟩
  rintro ⟨s,ms,x,mx,quiet,lo⟩
  have rowHit : ∃ y,rowDormantMinimum Δ L b s=some y := by
    cases eq : rowDormantMinimum Δ L b s with
    | none =>
      have empty := List.min?_eq_none_iff.mp eq
      exact ((by simp [empty] : x∉(s.1.filter fun z=>decide (dormantBelow Δ L b z)))
        (List.mem_filter.mpr ⟨mx,decide_eq_true_eq.mpr quiet⟩)).elim
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,hit⟩ := rowHit
  have inKeys : y∈(spanRows K r).filterMap (rowDormantMinimum Δ L b) :=
    List.mem_filterMap.mpr ⟨s,ms,hit⟩
  cases eq : archiveDormantMinimum Δ L b K r with
  | none =>
    have empty := List.min?_eq_none_iff.mp eq
    simp [empty] at inKeys
  | some z =>
    have zy := (List.min?_eq_some_iff.mp eq).2 y inKeys
    exact ⟨z,rfl,zy.trans_lt (((rowDormantMinimum_spec.mp hit).2.2 x mx quiet).trans_lt lo)⟩

theorem archiveDormantGuard_iff :
    archiveDormantGuard Δ L b K r=true ↔
      ¬∃ s∈spanRows K r, ∃ x∈s.1,dormantBelow Δ L b x ∧ x < hd r := by
  rw [←archiveDormantMinimum_less_iff]
  unfold archiveDormantGuard
  cases e : archiveDormantMinimum Δ L b K r <;> simp

theorem archiveDormantWitness_spec {x : ℕ} {s : R}
    (ok : archiveDormantWitness Δ L b K r=some (x,s)) :
    s∈spanRows K r ∧ x∈s.1 ∧ dormantBelow Δ L b x ∧ x < hd r ∧
      archiveDormantMinimum Δ L b K r=some x := by
  unfold archiveDormantWitness at ok
  cases e : archiveDormantMinimum Δ L b K r with
  | none => simp [e] at ok
  | some m =>
    simp only [e,Option.bind_some] at ok
    split at ok
    next lo =>
      have fEq := Option.map_eq_some_iff.mp ok
      obtain ⟨s0,hit,xy⟩ := fEq
      cases xy
      have hitM := List.mem_of_find?_eq_some hit
      have yes : s.1.contains x=true := List.find?_some (p:=fun q : R=>q.1.contains x) hit
      have cell := List.contains_iff_mem.mp yes
      obtain ⟨z,_,key⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp e).1
      exact ⟨hitM,cell,(rowDormantMinimum_spec.mp key).2.1,lo,rfl⟩
    next => simp at ok

/-- Validity makes the owner address unambiguous.
The literal old portion of the read is exactly the
same half-open interval restricted to the archive. -/
theorem archive_span_membership_exact (v : Valid (K++C)) {s : R} :
    s∈spanRows K r ↔ s∈K ∧ s∈spanRows (K++C) r := by
  constructor
  · intro hs
    have extension : spanRows K r<+:spanRows (K++C) r :=
      ((List.prefix_append K C).drop _).take _
    exact ⟨sub_span hs,extension.subset hs⟩
  rintro ⟨old,full⟩
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem full
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem old
  obtain ⟨pos,atPos⟩ := span_get i hi
  let z := cutLo r-1+i
  have e0 : (K++C)[z]=K[j] := atPos.symm.trans e
  have ownZ := (v.rows z pos).own
  have ownJ := (v.rows j ((by simp;omega) : j<(K++C).length)).own
  rw [List.getElem_append_left hj] at ownJ
  have same : z=j := by rw [e0,ownJ] at ownZ;omega
  have d : i<(K.drop (cutLo r-1)).length := by
    rw [List.length_drop]
    dsimp [z] at same
    omega
  have atK : i<(spanRows K r).length := by
    unfold spanRows at hi ⊢
    simp only [List.length_take] at hi ⊢
    omega
  have get : (spanRows K r)[i]=K[j] := by
    unfold spanRows
    rw [List.getElem_take,List.getElem_drop]
    dsimp [z] at same
    simp only [same]
  exact get ▸ List.getElem_mem atK

/-- In the real changed-world test, the executable
minimum detects exactly the innovations below the
old head. The forward above-head case is separate. -/
theorem earlier_live_innovation_iff_archive_minimum
    (u : Real Γ W) (row : RowAt (W.length+1) q) (moving : hd q < cutLo q)
    (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (on : OnRows (available W q) (C++[t])) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    let L := (liveLowerReceipts Γ W q).image g
    Obstruction (Γ.map g) Z r →
    ((∃ y∈liveLowerReceipts (Γ.map g) Z r,y∉L ∧ y < g (hd q)) ↔
      ∃ m,archiveDormantMinimum (Γ.map g) L (g (hd q)) K r=some m ∧ m < hd r) := by
  intro r Z L bad
  rw [archiveDormantMinimum_less_iff]
  constructor
  · rintro ⟨y,live,absent,below⟩
    obtain ⟨paid,before,s,ms,use⟩ := liveLowerReceipts_mem.mp live
    have old := earlier_live_innovation_reads_replacement u row moving head cut move on bad live absent below s ms use
    have sr := (archive_span_membership_exact bad.2.2.pre).mpr ⟨old,ms⟩
    exact ⟨s,sr,y,use,⟨(bad.1.bound paid).1,below,paid,absent⟩,before⟩
  rintro ⟨s,ms,y,use,⟨_,below,paid,absent⟩,before⟩
  have sr := (archive_span_membership_exact bad.2.2.pre).mp ms
  exact ⟨y,liveLowerReceipts_mem.mpr ⟨paid,before,s,sr.2,use⟩,absent,below⟩

/-- In a rewind the guard covers every possible new
live earlier role, and a passing result gives the
strict live-count/arity descent on this same test. -/
theorem rewind_guard_pays_live_grade
    (u : Real Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (on : OnRows (available W q) (C++[t])) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    let L := (liveLowerReceipts Γ W q).image g
    Obstruction (Γ.map g) Z r → hd r < g (hd q) →
    archiveDormantGuard (Γ.map g) L (g (hd q)) K r=true →
    LiveInputGrade Γ W q (Γ.map g) Z r := by
  intro r Z L bad older guard
  have eq : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (eq.symm ▸ moving.le)
  have cut : cutLo q∈Γ := by
    have s := saved _ (src_mem row) (eq.symm ▸ high.trans moving.le) le_rfl
    rwa [eq] at s
  have headR := bad.2.1 _ (head_mem (rowAt_last bad.2.2.tape.1)) bad.moving.1 bad.moving.2.1.le
  have oldCount := lowerReceipts_strict headR older
  have carries : Carries Γ g := fun _ mx _ my=>move.lt (.inr (.inl mx)) (.inr (.inl my))
  rw [lowerReceipts_card_map carries head] at oldCount
  rcases live_grade_or_innovation_of_charged u row high moving saved move pin on bad (.inl oldCount)
      with grade|⟨y,mem,no⟩
  · exact grade
  have min := (earlier_live_innovation_iff_archive_minimum u row moving head cut move on bad).mp
    ⟨y,mem,no,((liveLowerReceipts_mem.mp mem).2.1).trans older⟩
  exact ((archiveDormantGuard_iff.mp guard) (archiveDormantMinimum_less_iff.mp min)).elim

#print axioms archiveDormantMinimum_less_iff
#print axioms archiveDormantWitness_spec
#print axioms earlier_live_innovation_iff_archive_minimum
#print axioms rewind_guard_pays_live_grade
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
