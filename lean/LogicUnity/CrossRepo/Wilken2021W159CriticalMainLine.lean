import LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
namespace LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
noncomputable section

theorem run_index_chain (c : IndexChain) {n : ℕ} {g : Grid} (R : run n c.rows=some g) :
    ∃ d : IndexChain,d.rows=g := by
  induction n generalizing c with
  | zero => exact ⟨c,Option.some.inj R⟩
  | succ n ih =>
    rw [run,nextRows_eq_ec,ec] at R
    cases L : indexOf c with
    | none => simp [L] at R
    | some h =>
      have R' : run n (extendChain c h).rows=some g := by simpa [L,extend_rows] using R
      exact ih (extendChain c h) R'

theorem run_hits_prefix (c d : IndexChain) {n : ℕ} (R : run n c.rows=some d.rows)
    (q : IndexChain) (Q : q.rows=d.rows ∨ ProperPrefix q.rows d.rows) :
    ProperPrefix q.rows c.rows ∨ ∃ k, k≤n ∧ run k c.rows=some q.rows := by
  induction n generalizing d with
  | zero =>
    have E := Option.some.inj R
    rcases Q with Q | Q
    · exact .inr ⟨0,le_rfl,congrArg some (E.trans Q.symm)⟩
    · exact .inl (E.symm ▸ Q)
  | succ n ih =>
    rcases Q with Q | Q
    · exact .inr ⟨n+1,le_rfl,Q.symm ▸ R⟩
    rw [run_add] at R
    cases K : run n c.rows with
    | none => simp [K] at R
    | some r =>
      obtain ⟨t,T⟩ := run_index_chain c K
      rw [K,Option.bind_some,run,← T,nextRows_eq_ec,ec] at R
      cases I : indexOf t with
      | none => simp [I] at R
      | some h =>
        have D : append t.rows h=d.rows := by simpa [I,run] using R
        rcases ih t (T.symm ▸ K) (append_prefix_cases t h (D.symm ▸ Q)) with e | ⟨k,L,A⟩
        · exact .inl e
        · exact .inr ⟨k,L.trans (Nat.le_succ _),A⟩

theorem prefix_contains {g : Grid} {i j : ℕ} (J : (i,j)∈dom g) :
    (i,j)∈dom (indexPrefix g i j) := by
  obtain ⟨r,R,L⟩ := dom_iff_row.1 J
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have E : indexPrefix g i j=g.take i++[r.take (j+1)] := by simp [indexPrefix,R]
  apply dom_iff_row.2
  refine ⟨r.take (j+1),?_,by simp [min_eq_left (by omega : j+1≤r.length)]⟩
  rw [E,List.getElem?_append_right (by simp),List.length_take,min_eq_left I.le,Nat.sub_self]
  rfl

theorem prefix_dom_le {g : Grid} {i j k l : ℕ} {r : List O}
    (R : g[i]?=some r) (D : (k,l)∈dom (indexPrefix g i j)) :
    toLex (k,l) ≤ toLex (i,j) := by
  obtain ⟨w,W,L⟩ := dom_iff_row.1 D
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have E : indexPrefix g i j=g.take i++[r.take (j+1)] := by simp [indexPrefix,R]
  have N : (g.take i).length=i := by simp [min_eq_left I.le]
  have K := (List.getElem?_eq_some_iff.1 W).choose
  rw [E,List.length_append,List.length_singleton,N] at K
  apply Prod.Lex.toLex_le_toLex.2
  by_cases h : k < i
  · exact .inl h
  · have eq : k=i := by omega
    subst k
    rw [E,List.getElem?_append_right (by omega),N,Nat.sub_self] at W
    have F : w=r.take (j+1) := (Option.some.inj W).symm
    rw [F,List.length_take] at L
    exact .inr ⟨rfl,by omega⟩

theorem later_prefix_frame (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {p q : Pos} (P : CriticalAt c.rows p) (Q : q∈dom c.rows)
    (later : toLex (p.1,p.2+1) < toLex q) :
    ∃ f : Frame, f.grid=indexPrefix c.rows q.1 q.2 ∧
      CriticalFrame (p,endpoint c.rows (p.1+1) (p.2+1)) f ∧ Reaches f.grid c.rows := by
  obtain ⟨c₀,E,G₀,T₀,nz,P₀,I,J,A⟩ := prefix_at_critical c G T P
  obtain ⟨f,S,F⟩ := initialize_last_critical c₀ G₀ nz P₀ I J
  rw [A] at F
  obtain ⟨n,R⟩ := P.2.2
  rw [← E] at R
  obtain ⟨r,B,b⟩ := dom_iff_row.1 Q
  let v : IndexChain := ⟨indexPrefix c.rows q.1 q.2,by simp [indexPrefix],by
    intro w wm
    rw [indexPrefix,B,Option.getD_some,List.mem_append] at wm
    rcases wm with wm | wm
    · exact c.nonemptyRow w ((List.take_sublist _ _).subset wm)
    · rw [List.mem_singleton] at wm
      rw [wm]
      intro N
      have Y : (r.take (q.2+1)).length=q.2+1 := by simp [min_eq_left (by omega : q.2+1≤r.length)]
      rw [N] at Y
      simp at Y⟩
  have D : q∈dom v.rows := prefix_contains Q
  have C : v.rows=c.rows ∨ ProperPrefix v.rows c.rows := by
    by_cases e : v.rows=c.rows
    · exact .inl e
    · exact .inr ⟨q,Q,rfl,e⟩
  obtain ⟨_,_,N,_,_⟩ := P.1.1
  obtain ⟨z,Z,jz⟩ := dom_iff_row.1 (show (p.1,p.2)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [N]; rfl)
  have out : q∉dom c₀.rows := by
    rw [E]
    exact fun d => later.not_ge (prefix_dom_le Z d)
  have V : ¬ ProperPrefix v.rows c₀.rows := by
    rintro ⟨k,km,L,neq⟩
    obtain ⟨s,S,ls⟩ := dom_iff_row.1 km
    rw [L] at D
    obtain ⟨x,X⟩ := Option.isSome_iff_exists.mp (show (entryAt _ _ _).isSome=true from D)
    apply out
    change (entryAt _ _ _).isSome=true
    rw [prefix_entry S X]
    rfl
  rcases run_hits_prefix c₀ c R v C with l | ⟨m,mb,R'⟩
  · exact (V l).elim
  · cases m with
    | zero => exact (out ((Option.some.inj R').symm ▸ D)).elim
    | succ m =>
      have rf : run m f.grid=some v.rows := by simpa [run,S] using R'
      obtain ⟨w,W,Gw⟩ := every_run_frame F rf
      have rem : run (n-(m+1)) v.rows=some c.rows := by
        have eq : n=(m+1)+(n-(m+1)) := by omega
        conv at R => arg 1; rw [eq]
        rwa [run_add,R',Option.bind_some] at R
      exact ⟨w,W,Gw,_,by rwa [W]⟩

theorem frame_nonterminal_at_tracking {c : IndexChain} (T : Tracking c) {p : Pos}
    (P : CriticalAt c.rows p) {f : Frame}
    (H : CriticalFrame (p,endpoint c.rows (p.1+1) (p.2+1)) f) (R : Reaches f.grid c.rows) :
    nextRows f.grid ≠ none := by
  intro stop
  obtain ⟨n,L⟩ := R
  cases n with
  | zero =>
    have E := Option.some.inj L
    have W := terminal_run_exact H (n := 0) (rfl : run 0 f.grid=some f.grid) stop
    rw [E] at W
    exact exact_not_tracking P W T
  | succ n => simp [run,stop] at L

theorem main_line_strict (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {p q : Pos} (P : CriticalAt c.rows p) (Q : q∈dom c.rows)
    (later : toLex (p.1,p.2+1) < toLex q)
    (visible : (rowAt c.rows (q.1+1)).length=1 ∨ q.2+1 < (rowAt c.rows (q.1+1)).length) :
    let a := endpoint c.rows (p.1+1) (p.2+1)
    let b := endpoint c.rows (q.1+1) (q.2+1)
    a < b ∧ chiExt (baseΩ a) b=1 := by
  obtain ⟨r,R,J⟩ := dom_iff_row.1 Q
  have R' : rowAt c.rows (q.1+1)=r := by rw [rowAt,Nat.add_sub_cancel,R]; rfl
  rw [R'] at visible
  have End : endpoint c.rows (q.1+1) (q.2+1)=tEnd (r[q.2]?.getD 0) := by
    simp [endpoint,nth,entryAt,R]
  rcases visible with one | wide
  · obtain ⟨f,E,H,reach⟩ := later_prefix_frame c G T P Q later
    have N := frame_nonterminal_at_tracking T P H reach
    obtain ⟨L,W,_⟩ := prefix_last R J
    have z : q.2=0 := by omega
    have width : (rowAt f.grid f.grid.length).length=1 := by rw [E,L,W]; simp [z,one]
    cases f with
    | maximalMu C p pre u s eu e up G align =>
      simp [Frame.grid,rowAt] at width
    | singleton C g u s eu nz F base below align =>
      have Fl : g.length=q.1 := by have h := L; rw [← E,Frame.grid] at h; simp at h; omega
      have v : tEnd (r[q.2]?.getD 0)=s.x := by
        have W' := W
        rw [← E,Frame.grid,← Fl] at W'
        simp [rowAt] at W'
        have h := congrArg (fun w : List O => w[q.2]?) W'
        simp [z] at h
        rw [z,← h]
        exact eu
      have D := H.2
      change Dominant (endpoint c.rows (p.1+1) (p.2+1)) s.stack s.x at D
      rw [End,v]
      refine ⟨D.2.2.1.lt_of_ne ?_,D.2.2.2.1⟩
      intro e
      have eq : s.stack.base=s.x := le_antisymm below (e.symm.le.trans (s.stack.bases_le s.legal _ D.2.1))
      apply N
      change nextRows (g++[[u]])=none
      rw [choose_singleton,base,eu,(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,eq⟩))]
      rfl
  · let q' : Pos := (q.1,q.2+1)
    have D : q'∈dom c.rows := dom_iff_row.2 ⟨r,R,wide⟩
    have late : toLex (p.1,p.2+1) < toLex q' :=
      later.trans (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl,Nat.lt_succ_self _⟩))
    obtain ⟨f,E,H,_⟩ := later_prefix_frame c G T P D late
    obtain ⟨L,W,_⟩ := prefix_last R wide
    have width : (rowAt f.grid f.grid.length).length=q.2+2 := by
      rw [E,L,W]; simp [min_eq_left (by omega : q.2+2≤r.length)]
    cases f with
    | singleton C g u s eu nz F base below align =>
      simp [Frame.grid,rowAt] at width
    | maximalMu C g pre u s eu e up F align =>
      have Fl : g.length=q.1 := by have h := L; rw [← E,Frame.grid] at h; simp at h; omega
      have plen : pre.length=q.2 := by simp [Frame.grid,rowAt] at width; omega
      have W' := W
      rw [← E,Frame.grid,← Fl] at W'
      simp [rowAt] at W'
      have look : r[q.2]?.getD 0=u := by
        have eq := congrArg (fun w : List O => w[q.2]?) W'
        simp [← plen] at eq
        rw [← plen,← eq]
        rfl
      have D := H.2
      change Dominant (endpoint c.rows (p.1+1) (p.2+1)) s.stack s.x at D
      rw [End,look,eu]
      exact ⟨(s.stack.bases_le s.legal _ D.2.1).trans_lt up,D.2.2.2.1⟩

#print axioms later_prefix_frame
#print axioms main_line_strict
end
end LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
