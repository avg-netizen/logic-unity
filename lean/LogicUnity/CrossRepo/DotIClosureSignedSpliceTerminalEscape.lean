
import LogicUnity.CrossRepo.DotIClosureSignedSpliceTerminal
import LogicUnity.CrossRepo.ImageCoreEscapingAnswers

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q r : Ω} {xs : List Ω} {l : ℕ} {U : Ultrafilter (Ω→Ω)}

/-- True terminal fact at any higher roof recurs at a positive core,
provided its actual proper labels are below the core. Suitable rows
are included; no claim of completion at the core is made. -/
theorem recurs_at_positive (B : PosCoreI b) (lo : ∀ x∈xs,x<b)
    (bq : b≤q) (T : Fact (xs++[q]) l) : Recurs b xs l := by
  classical
  intro F low
  let G := insert q (xs.toFinset∪F)
  obtain ⟨f,J,L⟩:=B G
  have iq : q∈G := Finset.mem_insert_self _ _
  have is (x : Ω) (hx : x∈xs) : x∈G :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have iF (x : Ω) (hx : x∈F) : x∈G :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have eq : xs.map f=xs := (List.map_congr_left (g:=id)
    (fun x hx=>J.2.1 _ (is _ hx) (lo _ hx))).trans (List.map_id _)
  have T' := J.2.2 (xs++[q]) l (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact is _ h
    exact (List.mem_singleton.mp h).symm ▸ iq) T
  refine ⟨f q,L _ iq,fun x hx=>?_,?_⟩
  · exact (J.2.1 _ (iF _ hx) (low _ hx)).symm.trans_lt
      (J.1 _ (iF _ hx) _ iq ((low _ hx).trans_le bq))
  simpa only [List.map_append,List.map_singleton,eq] using T'

/-- A terminal sign disagreement above the core is a genuine
escaping-completion obstruction at that core. Moreover the same
recurring false row persists at every smaller positive core above
its proper support. -/
theorem terminal_disagreement (B : PosCoreI b) (lo : ∀ x∈xs,x<b)
    (bq : b≤q) (br : b≤r) (T : Fact (xs++[q]) l)
    (N : ¬Fact (xs++[r]) l) :
    Recurs b xs l ∧ ¬Fact (xs++[b]) l ∧
      ∀ d≤b,PosCoreI d → (∀ x∈xs,x<d) → Recurs d xs l ∧ ¬Fact (xs++[d]) l := by
  have h : ¬Fact (xs++[b]) l := fun V=>N (lift_fact ⟨br,Local.of_covers B⟩ V)
  exact ⟨recurs_at_positive B lo bq T,h,fun d db D low=>
    ⟨recurs_at_positive D low (db.trans bq) T,
      fun V=>h (lift_fact ⟨db,Local.of_covers D⟩ V)⟩⟩

/-- Retain arbitrary extra signed support H in the actual witness.
At a positive-core downward threshold, a terminal-only mixed sign
failure has a concrete recurring false row at the threshold and at
each positive core between its proper labels and the threshold. -/
theorem down_terminal_escape (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (B : PosCoreI b) (proper : ∀ z∈xs,z<c) (cq : c≤q)
    (C : ∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f)
    (H : Finset Ω) :
    ∃ g,Copy b (H∪(xs++[q]).toFinset) g ∧
      (∀ z∈H∪(xs++[q]).toFinset,g z<S) ∧
      (∀ z∈xs.map g,z<b) ∧ Recurs b (xs.map g) l ∧
      ¬Fact (xs.map g++[b]) l ∧
      ∀ d≤b,PosCoreI d→(∀ x∈xs.map g,x<d)→
        Recurs d (xs.map g) l ∧ ¬Fact (xs.map g++[d]) l := by
  classical
  obtain ⟨f,N,high⟩:=(C.and (u.high q cq)).exists
  have lo : ∀ᶠ g in U.toFilter,∀ z∈xs,g z<b := by
    have A : ∀ᶠ g in U.toFilter,∀ z∈xs.toFinset,g z<b :=
      (eventually_all_finset _).mpr fun z hz=>down z (proper _ (List.mem_toFinset.mp hz))
    exact A.mono fun _ j _ hz=>j _ (List.mem_toFinset.mpr hz)
  let G := H∪(xs++[q]).toFinset
  obtain ⟨g,N',J,lo,hq,hfq⟩:=
    ((v.change_after reg N).and ((v G).and
      (lo.and ((u.high q cq).and (u.high (f q) high))))).exists
  have low' : ∀ z∈xs.map g,z<b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact lo _ hx
  have eq : (xs++[q]).map (spliceAt c (g∘id) (g∘f))=xs.map g++[g (f q)] := by
    rw [List.map_append,List.map_singleton]
    congr 1
    · exact List.map_congr_left fun z hz=>if_pos (proper _ hz)
    · simp [spliceAt,not_lt.mpr cq]
  have diag : Fact (xs++[q]) l ↔ Fact (xs.map g++[g q]) l := by
    simpa only [List.map_append,List.map_singleton] using J.1.2.2 (xs++[q]) l
      (fun _ j=>Finset.mem_union_right _ (List.mem_toFinset.mpr j))
  have N'' : ¬(Fact (xs.map g++[g q]) l ↔ Fact (xs.map g++[g (f q)]) l) :=
    fun K=>N' (eq.symm ▸ (diag.trans K))
  refine ⟨g,J.1,J.2,low',?_⟩
  by_cases T : Fact (xs.map g++[g q]) l
  · have L : ¬Fact (xs.map g++[g (f q)]) l := fun h=>N'' ⟨fun _=>h,fun _=>T⟩
    exact terminal_disagreement B low' (u.lt.le.trans hq) (u.lt.le.trans hfq) T L
  have L : Fact (xs.map g++[g (f q)]) l := Classical.byContradiction
    fun h=>N'' ⟨fun z=>(T z).elim,fun z=>(h z).elim⟩
  exact terminal_disagreement B low' (u.lt.le.trans hfq) (u.lt.le.trans hq) L T

#print axioms recurs_at_positive
#print axioms terminal_disagreement
#print axioms down_terminal_escape
end LogicUnity.CrossRepo.DotIClosureSignedSplice
