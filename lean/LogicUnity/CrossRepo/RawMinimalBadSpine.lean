import LogicUnity.CrossRepo.RawCompleteObstruction
import LogicUnity.CrossRepo.RawLimitCofinal
import LogicUnity.CrossRepo.RawPointerAccessible

/-! The growing obstruction can be chosen with a permanently ranked frame
at every stage. A move here is one actual child followed by cutting to its
first unranked prefix. The cut is not asserted to be a literal raw call. -/
namespace LogicUnity.CrossRepo.RawMinimalBadSpine

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawStableFrontier RawStablePrefixAccess RawPersistentPrefix
open LogicUnity.CrossRepo.RawCompleteReduction RawBoundaryCompletion RawBoundaryCore
open LogicUnity.CrossRepo.RawProtectedBoundary RawInfiniteDichotomy RawLimitCofinal

structure FirstBad (P : Pat) : Prop where
  valid : Valid P
  complete : Stable P
  bad : ¬ Ranked P
  prior : ∀ R, R <+: P → 2 ≤ R.length → R.length < P.length → Ranked R

theorem first_bad_prefix {P : Pat} (v : Valid P) (st : Stable P) (bad : ¬Ranked P) :
    ∃ R, R <+: P ∧ FirstBad R := by
  classical
  let C := fun k => 2 ≤ k ∧ k ≤ P.length ∧ ¬Ranked (P.take k)
  have some_bad : ∃ k,C k :=
    ⟨P.length,v.base_len,le_rfl,by simpa using bad⟩
  let k := Nat.find some_bad
  have hk : C k := Nat.find_spec some_bad
  have pre : P.take k <+: P := List.take_prefix ..
  have kl : (P.take k).length = k := by simp [List.length_take,hk.2.1]
  have bp : base <+: P.take k :=
    List.prefix_of_prefix_length_le v.starts pre (by simpa [base,kl] using hk.1)
  refine ⟨P.take k,pre,⟨v.prefix bp pre,stable_prefix v st pre,hk.2.2,?_⟩⟩
  intro R rpre r2 rlt
  have RP := rpre.trans pre
  have rfit : R.length ≤ k := kl ▸ rpre.length_le
  by_contra rb
  have find_bound : k ≤ R.length := Nat.find_min' some_bad
    ⟨r2,RP.length_le,by rwa [← List.prefix_iff_eq_take.mp RP]⟩
  omega

theorem first_bad_unique {P X Y : Pat} (xp : X <+: P) (yp : Y <+: P)
    (x : FirstBad X) (y : FirstBad Y) : X = Y := by
  rcases lt_trichotomy X.length Y.length with short|eq|long
  · exact (x.bad (y.prior X (List.prefix_of_prefix_length_le xp yp short.le) x.valid.base_len short)).elim
  · apply (List.prefix_of_prefix_length_le xp yp eq.le).eq_of_length eq
  · exact (y.bad (x.prior Y (List.prefix_of_prefix_length_le yp xp long.le) y.valid.base_len long)).elim

def CutMove (R P : Pat) : Prop := ∃ Q, StepR rawStep Q P ∧ R <+: Q ∧ 2 ≤ R.length

theorem cut_refines_ranked {P R : Pat} (v : Valid P) (st : Stable P) (p : Ranked P)
    (move : CutMove R P) : TransGen (StepR rawStep) R P := by
  obtain ⟨Q,go,cut,len⟩ := move
  obtain ⟨j,run⟩ := go
  have go : StepR rawStep Q P := ⟨j,run⟩
  have vq := raw_call_valid v run
  have sq := raw_stable v st go
  have rq := (Reaches.call go).ranked p
  have qTake := complete_prefix_reached vq sq rq len cut.length_le
  have exactQ : Reaches Q R := (List.prefix_iff_eq_take.mp cut).symm ▸ qTake
  rcases reflTransGen_iff_eq_or_transGen.mp exactQ with eq|moves
  · subst R
    exact .single go
  · exact moves.tail go

/-- Cutting arbitrarily (not only to the first bad prefix) remains
exact for accessibility on every valid complete pattern. -/
theorem ranked_iff_cut_accessible {P : Pat} (v : Valid P) (st : Stable P) :
    Ranked P ↔ Acc CutMove P := by
  constructor
  · intro r
    have wf := ((ranked_iff_acc v).1 r).transGen
    clear r
    induction wf with
    | intro P h ih =>
      have r := (ranked_iff_acc v).2 (acc_transGen_iff.1 (Acc.intro P h))
      refine Acc.intro P ?_
      intro R move
      obtain ⟨Q,go,crop,len⟩ := move
      obtain ⟨j,run⟩ := go
      have vq := raw_call_valid v run
      have starts : base <+: R :=
        List.prefix_of_prefix_length_le vq.starts crop (by simpa [base] using len)
      exact ih R (cut_refines_ranked v st r ⟨Q,⟨j,run⟩,crop,len⟩) (vq.prefix starts crop)
        (stable_prefix vq (raw_stable v st ⟨j,run⟩) crop)
  · intro ready
    apply (ranked_iff_acc v).2
    induction ready with
    | intro P _ ih =>
      refine Acc.intro P ?_
      intro Q go
      obtain ⟨j,run⟩ := go
      have vq := raw_call_valid v run
      exact ih Q ⟨Q,⟨j,run⟩,List.prefix_rfl,vq.base_len⟩ vq (raw_stable v st ⟨j,run⟩)


/-- Arbitrary lower limits on the *actual* E choice do not matter when
searching for the first bad prefix. Unary calls are not pruned. -/
theorem first_bad_next {P : Pat} (p : FirstBad P) (bound : ℕ) :
    ∃ R Q j, rawStep P j = some Q ∧ R <+: Q ∧ FirstBad R ∧
      (case P = .limit → bound ≤ j) := by
  have gives (Q : Pat) {j : ℕ} (move : rawStep P j = some Q) (bad : ¬Ranked Q)
      (big : case P = .limit → bound ≤ j) :
      ∃ R Q j, rawStep P j = some Q ∧ R <+: Q ∧ FirstBad R ∧
        (case P = .limit → bound ≤ j) := by
    obtain ⟨R,pre,first⟩ := first_bad_prefix (raw_call_valid p.valid move)
      (raw_stable p.valid p.complete ⟨j,move⟩) bad
    exact ⟨R,Q,j,move,pre,first,big⟩
  by_cases lim : case P = .limit
  · obtain ⟨n,above⟩ := unranked_tail p.valid p.complete lim p.bad
    let j := max n bound
    obtain ⟨Q,go,_⟩ := required_valid_call p.valid (i:=j) (by simp [CheckedRawCallOrder.needs,lim])
    exact gives Q go (above _ (le_max_left ..) _ go) (fun _ => le_max_right ..)
  · have h : ∃ Q, StepR rawStep Q P ∧ ¬Ranked Q := by
      by_contra! no
      apply p.bad
      apply (ranked_iff_acc p.valid).2
      refine Acc.intro _ ?_
      intro Q e
      obtain ⟨j,go⟩ := e
      exact (ranked_iff_acc (raw_call_valid p.valid go)).1 (no Q ⟨j,go⟩)
    obtain ⟨Q,⟨j,go⟩,bad⟩ := h
    exact gives Q go bad (fun e => (lim e).elim)

theorem cut_frame {P R : Pat} (p : FirstBad P) (r : FirstBad R) (step : CutMove R P) :
    P.length ≤ R.length ∧ P.dropLast <+: R.dropLast := by
  obtain ⟨Q,go,crop,_⟩ := step
  have pre : P.dropLast <+: Q := stable_step_prefix p.valid p.complete go
  have longer : P.length ≤ R.length := by
    by_contra! short
    have incl : R <+: P.dropLast :=
      List.prefix_of_prefix_length_le crop pre (by rw [List.length_dropLast]; omega)
    exact r.bad (p.prior R (incl.trans (List.dropLast_prefix _)) r.valid.base_len short)
  have inR : P.dropLast <+: R :=
    List.prefix_of_prefix_length_le pre crop (by rw [List.length_dropLast]; omega)
  refine ⟨longer,List.prefix_of_prefix_length_le inR (List.dropLast_prefix _) ?_⟩
  simp only [List.length_dropLast]
  omega

/-- The shortcut only steals time from the larger child; it cannot
remove the strict local budget decrease at an unchanged frame length. -/
theorem cut_at_same_length {P R : Pat} (p : FirstBad P)
    (step : CutMove R P) (sz : R.length = P.length) :
    Less (atBudget R (P.length-1)) (atBudget P (P.length-1)) := by
  obtain ⟨Q,go,crop,_⟩ := step
  have pre : P.dropLast <+: Q := stable_step_prefix p.valid p.complete go
  let j := P.length-1
  have before : j < P.length := by have := p.valid.base_len; dsimp [j]; omega
  have rfit : j < R.length := by omega
  have after : j < Q.length := rfit.trans_le crop.length_le
  have n : P.length = j+1 := by omega
  have fj : j ≤ P.dropLast.length := by simp [j,List.length_dropLast]
  have eq : P.take j = Q.take j :=
    (prefix_take (List.dropLast_prefix P) fj).symm.trans (prefix_take pre fj)
  have dec := (boundary_budget p.valid before after eq go).2 n
  have same : atBudget R j = atBudget Q j :=
    atBudget_same (prefix_take crop (Nat.succ_le_of_lt rfit)) (Nat.lt_succ_self _)
  exact same.symm ▸ dec

theorem cut_grows (w : ℕ → Pat) (bad : ∀ n,FirstBad (w n))
    (step : ∀ n,CutMove (w (n+1)) (w n)) : Grows w := by
  have mono : Monotone (fun n => (w n).length) :=
    monotone_nat_of_le_succ (fun n => (cut_frame (bad n) (bad (n+1)) (step n)).1)
  intro bound
  by_contra! flat
  have bounded (n : ℕ) : (w n).length ≤ bound := by
    obtain ⟨m,nm,small⟩ := flat n
    exact (mono nm).trans small
  classical
  let hasLen : ℕ → Prop := fun m => ∃ n,(w n).length = m
  let m := Nat.findGreatest hasLen bound
  have H : hasLen m := Nat.findGreatest_spec (bounded 0) ⟨0,rfl⟩
  obtain ⟨N,hN⟩ := H
  have hn (t : ℕ) (nt : N ≤ t) : (w t).length = (w N).length := by
    apply le_antisymm
    · rw [hN]
      exact Nat.le_findGreatest (bounded t) ⟨t,rfl⟩
    · exact mono nt
  let j := (w N).length-1
  let σ (n : ℕ) := atBudget (w (N+n)) j
  have hold (n : ℕ) : (w (N+n)).length = (w N).length := hn _ (by omega)
  have lower (n : ℕ) : Less (σ (n+1)) (σ n) := by
    have sz : (w ((N+n)+1)).length = (w (N+n)).length :=
      (hold (n+1)).trans (hold n).symm
    simpa only [σ, j, Nat.add_assoc,hold n] using cut_at_same_length
      (bad (N+n)) (step (N+n)) sz
  exact (not_acc_iff_exists_descending_chain.mpr ⟨σ,rfl,lower⟩) (less_wf.apply (σ 0))

/-- Even after the cuts, an M-free tail is impossible. Skeletalization
commutes with an actual non-M rewrite and with taking a prefix. -/
theorem infinitely_many_M (w : ℕ → Pat) (good : ∀ n,Valid (w n))
    (go : ∀ n,CutMove (w (n+1)) (w n)) :
    ∀ N,∃ n,N ≤ n ∧ case (w n) = .M := by
  open RawNodeProjection RawPointerAccessible in
  intro N
  by_contra! no
  let s (n : ℕ) := skeleton (w (N+n))
  have descent (n : ℕ) : CutMove (s (n+1)) (s n) := by
    obtain ⟨Q,⟨j,run⟩,part,len⟩ := go (N+n)
    have e := projected_call (good (N+n)) run (no (N+n) (by omega))
    have pre : skeleton (w (N+n+1)) <+: skeleton Q := part.map skeletal
    exact ⟨skeleton Q,⟨j,e⟩,pre,by simpa only [s,Nat.add_assoc,skeleton_length] using len⟩
  have v := skeleton_valid (good (N+0))
  have pure := skeleton_pure (w (N+0))
  exact (not_acc_iff_exists_descending_chain.mpr ⟨s,rfl,descent⟩)
    ((ranked_iff_cut_accessible v (pure_stable v pure)).1 (pure_ranked _ v pure))

/-- Minimal bad frontiers use only the two genuinely opening cases,
since a deletion or successor would enter an already-ranked frame. -/
theorem first_bad_active {P : Pat} (p : FirstBad P) :
    case P = .M ∨ case P = .limit := by
  obtain ⟨R,Q,j,run,crop,next,_⟩ := first_bad_next p 0
  have incompatible (eq : Q = P.dropLast) : False := by
    have keep := (cut_frame p next ⟨Q,⟨j,run⟩,crop,next.valid.base_len⟩).1
    have len := crop.length_le
    rw [eq,List.length_dropLast] at len
    have := p.valid.base_len
    omega
  cases c : case P with
  | zero => simp [rawStep,c] at run
  | del =>
    exact (incompatible ((show j=0 ∧ P.dropLast=Q by simpa [rawStep,c] using run).2.symm)).elim
  | successor =>
    exact (incompatible ((show j=0 ∧ P.dropLast=Q by simpa [rawStep,c] using run).2.symm)).elim
  | M => exact .inl rfl
  | limit => exact .inr rfl

/-- All actual opening choices that find an unranked prefix agree
on the first such prefix. For E this is a consequence of literal
prefix nesting, not numerical coincidence of rank. -/
theorem first_bad_next_unique {P R S : Pat} (p : FirstBad P) (r : FirstBad R) (s : FirstBad S)
    (left : CutMove R P) (right : CutMove S P) : R = S := by
  obtain ⟨Q,⟨i,iq⟩,rq,_⟩ := left
  obtain ⟨T,⟨j,jt⟩,st,_⟩ := right
  rcases first_bad_active p with mat|lim
  · have ei : i=0 := (show i=0 ∧ M P=some Q by simpa [rawStep,mat] using iq).1
    have ej : j=0 := (show j=0 ∧ M P=some T by simpa [rawStep,mat] using jt).1
    rw [ei,←ej,jt] at iq
    cases Option.some.inj iq
    exact first_bad_unique rq st r s
  · rcases le_total i j with le|ge
    · exact first_bad_unique (rq.trans (children_nested p.valid lim le iq jt)) st r s
    · exact first_bad_unique rq (st.trans (children_nested p.valid lim ge jt iq)) r s

/-- The unique E projection is already visible in every sufficiently
large literal child. It need not be visible in very small children. -/
theorem first_bad_limit_tail {P : Pat} (p : FirstBad P) (lim : case P = .limit) :
    ∃ R,FirstBad R ∧ ∃ b,∀ j ≥ b,∃ Q,rawStep P j = some Q ∧ R <+: Q := by
  obtain ⟨R,Q,k,e,keep,good,_⟩ := first_bad_next p 0
  refine ⟨R,good,k,fun j kj => ?_⟩
  obtain ⟨T,run,_⟩ := required_valid_call p.valid (i:=j)
    (by simp [CheckedRawCallOrder.needs,lim])
  exact ⟨T,run,keep.trans (children_nested p.valid lim kj e run)⟩

theorem first_bad_frame_rank {P : Pat} (p : FirstBad P) :
    Valid P.dropLast ∧ Stable P.dropLast ∧ Ranked P.dropLast := by
  have nonzero : case P ≠ .zero := by rcases first_bad_active p with h|h <;> simp [h]
  have wide := case_nonzero_size p.valid nonzero
  have valid := p.valid.dropLast wide
  exact ⟨valid,stable_prefix p.valid p.complete (List.dropLast_prefix _),
    p.prior P.dropLast (List.dropLast_prefix _) valid.base_len (by rw [List.length_dropLast]; omega)⟩

def PermanentObstruction : Prop :=
  ∃ w : ℕ → Pat, (∀ n,FirstBad (w n)) ∧ (∀ n,CutMove (w (n+1)) (w n)) ∧
    Grows w ∧ (∀ n,(w n).dropLast <+: (w (n+1)).dropLast) ∧
    (∀ n,Ranked (w n).dropLast) ∧ ∀ N,∃ n,N ≤ n ∧ case (w n) = .M

theorem failure_iff_permanently_ranked_frames :
    (¬ ∀ P,Valid P → Ranked P) ↔ PermanentObstruction := by
  constructor
  · intro failure
    have bad : ¬∀ P,Valid P → Stable P → Ranked P := fun yes =>
      failure (general_i1_iff_complete.2 yes)
    push Not at bad
    obtain ⟨P,v,st,no⟩ := bad
    obtain ⟨R,_,first⟩ := first_bad_prefix v st no
    have out (X : {P : Pat // FirstBad P}) : ∃ Y : {P : Pat // FirstBad P},CutMove Y.val X.val := by
      obtain ⟨Y,Q,j,go,crop,next,_⟩ := first_bad_next X.prop 0
      exact ⟨⟨Y,next⟩,Q,⟨j,go⟩,crop,next.valid.base_len⟩
    classical
    choose next nxt using out
    let w : ℕ → {P : Pat // FirstBad P} := Nat.rec ⟨R,first⟩ (fun _ X => next X)
    let s (n : ℕ) : Pat := (w n).val
    have good (n : ℕ) : FirstBad (s n) := (w n).prop
    have go (n : ℕ) : CutMove (s (n+1)) (s n) := nxt (w n)
    exact ⟨s,good,go,cut_grows s good go,fun n=>(cut_frame (good n) (good (n+1)) (go n)).2,
      fun n => (first_bad_frame_rank (good n)).2.2,infinitely_many_M s (fun n => (good n).valid) go⟩
  · rintro ⟨w,bad,_,_,_,_,_⟩ all
    exact (bad 0).bad (all _ (bad 0).valid)

end LogicUnity.CrossRepo.RawMinimalBadSpine

#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_prefix
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_unique
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_next
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.cut_at_same_length
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.cut_grows
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.failure_iff_permanently_ranked_frames

#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.cut_refines_ranked
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.ranked_iff_cut_accessible

#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.infinitely_many_M
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_active
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_frame_rank

#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_next_unique
#print axioms LogicUnity.CrossRepo.RawMinimalBadSpine.first_bad_limit_tail
