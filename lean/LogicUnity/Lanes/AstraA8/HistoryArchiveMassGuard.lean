import LogicUnity.Lanes.AstraA8.HistoryDormantArchiveMinimum

/-! The archive-only alternative of the live-mass
theorem is decidable on the actual charged witness.
Exclude both transported live labels and labels
occurring on the transported side, then query the
remaining archived names below the new head. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {K D W : Pat} {r q : R} {g : ℕ→ℕ} {y b : ℕ} {L : Finset ℕ}

def tileFields (D : Pat) : Finset ℕ := D.toFinset.biUnion (fun r=>r.1.toFinset)

theorem tileFields_mem : y∈tileFields D ↔ ∃ r∈D,y∈r.1 := by
  simp only [tileFields,Finset.mem_biUnion,List.mem_toFinset]

def archiveMassGuard (Δ : List ℕ) (L : Finset ℕ) (K D : Pat) (r : R) : Bool :=
  archiveDormantGuard Δ (L∪tileFields D) (hd r) K r

def archiveMassWitness (Δ : List ℕ) (L : Finset ℕ) (K D : Pat) (r : R) : Option (ℕ × R) :=
  archiveDormantWitness Δ (L∪tileFields D) (hd r) K r

theorem archiveDormantWitness_complete
    (failed : archiveDormantGuard Δ L b K r=false) :
    ∃ x s,archiveDormantWitness Δ L b K r=some (x,s) := by
  have bad := (archiveDormantGuard_iff (Δ:=Δ) (L:=L) (b:=b) (K:=K) (r:=r)).not.mp
    (Bool.eq_false_iff.mp failed)
  obtain ⟨x,xMin,lt⟩ := archiveDormantMinimum_less_iff.mpr
    (Classical.byContradiction (fun no=>bad no))
  have ms := (List.min?_eq_some_iff.mp xMin).1
  obtain ⟨s,span,entry⟩ := List.mem_filterMap.mp ms
  have inRow := (rowDormantMinimum_spec.mp entry).1
  have found : ((spanRows K r).find? fun z=>z.1.contains x).isSome :=
    List.find?_isSome.mpr ⟨s,span,List.contains_iff_mem.mpr inRow⟩
  cases ff : ((spanRows K r).find? fun z=>z.1.contains x) with
  | none => rw [ff] at found; contradiction
  | some r0 =>
    refine ⟨x,r0,?_⟩
    simp only [archiveDormantWitness,xMin,Option.bind_some,if_pos lt,ff,Option.map_some]

/-- Exact guard for the already-defined internal
activation assertion. It does not require the old
and replacement arches to agree on any unused row. -/
theorem archiveMassGuard_iff_bound (bound : ∀ x∈Δ,3≤x) (v : Valid (K++D)) :
    archiveMassGuard Δ L K D r=true ↔
      ∀ y∈liveLowerReceipts Δ (K++D) r,y∉L → ∃ z∈D,y∈z.1 := by
  rw [archiveMassGuard,archiveDormantGuard_iff]
  constructor
  · intro pass y my no
    by_contra! outside
    obtain ⟨paid,lt,s,ms,used⟩ := liveLowerReceipts_mem.mp my
    have earlier : 3≤y := bound _ paid
    have old : s∈K := by
      rcases List.mem_append.mp (sub_span ms) with old|new
      · exact old
      exact (outside _ new used).elim
    have ar := (archive_span_membership_exact v).mpr ⟨old,ms⟩
    have excl : y∉L∪tileFields D := fun m=>
      (Finset.mem_union.mp m).elim no (fun m=>by
        obtain ⟨z,mz,p⟩ := tileFields_mem.mp m
        exact outside _ mz p)
    exact pass ⟨s,ar,y,used,⟨earlier,lt,paid,excl⟩,lt⟩
  rintro inside ⟨s,ar,y,used,⟨_,_,paid,excl⟩,lt⟩
  have sr := (archive_span_membership_exact v).mp ar
  have live := liveLowerReceipts_mem.mpr ⟨paid,lt,s,sr.2,used⟩
  obtain ⟨z,mz,p⟩ := inside y live (fun x=>excl (Finset.mem_union_left _ x))
  exact excl (Finset.mem_union_right _ (tileFields_mem.mpr ⟨z,mz,p⟩))

theorem archiveMassGuard_iff (u : Real Δ (K++D)) (v : Valid (K++D)) :
    archiveMassGuard Δ L K D r=true ↔
      ∀ y∈liveLowerReceipts Δ (K++D) r,y∉L → ∃ z∈D,y∈z.1 :=
  archiveMassGuard_iff_bound (fun _ m=>(u.bound m).1) v

theorem archiveMassWitness_sound (v : Valid (K++D)) {s : R}
    (hit : archiveMassWitness Δ L K D r=some (y,s)) :
    s∈K ∧ s∈spanRows (K++D) r ∧ y∈s.1 ∧
      y∈liveLowerReceipts Δ (K++D) r ∧ y∉L ∧ ¬∃ z∈D,y∈z.1 := by
  obtain ⟨span,field,⟨_,_,paid,notMarked⟩,lo,_⟩ := archiveDormantWitness_spec hit
  have residing := (archive_span_membership_exact v).mp span
  exact ⟨residing.1,residing.2,field,liveLowerReceipts_mem.mpr ⟨paid,lo,s,residing.2,field⟩,
    fun already=>notMarked (Finset.mem_union_left _ already),
    fun occurrence=>notMarked (Finset.mem_union_right _ (tileFields_mem.mpr occurrence))⟩

/-- At the actual post-payment width-six witness, a
passing range-minimum test yields the live mass
decrease; failing supplies a concrete archive row
and new live receipt rather than an opaque failure. -/
theorem Obstruction.six_full_paid_executable_archive_guard
    (o : Obstruction Γ W q) (h : Horizon Γ q) (w : Tape W) (width : Width W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      let Δ := Paid Γ q W.length
      let r := mapRow (g∘act q) t
      let D := C.map (mapRow (g∘act q))
      let L := (liveLowerReceipts Γ W q).image g
      Carries Δ g ∧
      Obstruction (Δ.map g) (K++D) r ∧ Horizon (Δ.map g) r ∧
      ((archiveMassGuard (Δ.map g) L K D r=true ∧ LiveMassDescends Γ W q (Δ.map g) (K++D) r) ∨
        ∃ y s,archiveMassWitness (Δ.map g) L K D r=some (y,s)) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have head := o.2.1 _ (head_mem row) high move.le
  have e : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := e ▸ move
  have keep : Saved Δ q := fun x m hi lo=>paid_contains (o.2.1 _ m hi lo)
  have real : Real Δ W := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h head
  obtain ⟨g,K,C,t,shift,pin,_,origin,used,bad,hz,charge,oldSrc⟩ := o.full_paid_native_actual_exit h w plan
  let r := mapRow (g∘act q) t
  let D := C.map (mapRow (g∘act q))
  let L := (liveLowerReceipts Γ W q).image g
  have ord : Carries Δ g := fun _ mx _ my=>shift.lt (.inr (.inl mx)) (.inr (.inl my))
  refine ⟨g,K,C,t,ord,bad,hz,?_⟩
  by_cases good : archiveMassGuard (Δ.map g) L K D r=true
  · left
    refine ⟨good,?_⟩
    have rTag := rowAt_last bad.2.2.tape.1
    have cap : arity r≤2 := by
      obtain ⟨z,mz,_,_,eq⟩ := origin
      have zl := width _ (sub_span mz)
      have tlen : z.1.length=t.1.length := congrArg Prod.fst eq
      have rlen : r.1.length=t.1.length := List.length_map _
      have leg := rTag.step
      change StepAllowed r.1.length r.2 at leg
      unfold StepAllowed arity at *
      omega
    have inner := (archiveMassGuard_iff bad.1 bad.2.2.pre).mp good
    have out := native_charged_live_mass real row high strict keep shift pin used oldSrc bad charge cap
      (by rw [same];exact inner)
    unfold LiveMassDescends liveMass at out ⊢
    rwa [same] at out
  right
  exact archiveDormantWitness_complete (Bool.eq_false_iff.mpr good)

#print axioms archiveMassGuard_iff
#print axioms archiveMassWitness_sound
#print axioms Obstruction.six_full_paid_executable_archive_guard
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
