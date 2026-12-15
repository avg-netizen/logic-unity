import LogicUnity.CrossRepo.QiEvaluatorFrozenSuffix
import LogicUnity.CrossRepo.NormalizedCoverings

/-! Two general upper-bound laws for Qi's numeric evaluator.

* `Dom`: numeric domination at every common input along value-preserving
  or value-decreasing calls: prefixes, `M` moves, and the first limit
  child `E(P,1)` (a prefix of every later child, so dominated at every
  positive input).
* `transfer`: monotonicity in the frozen base. Over an isolated suffix,
  a base that is pointwise numerically at least another base at every
  input from a threshold gives a pointwise larger output. This is the
  two-sided companion of `QiEvaluatorFrozenSuffix.amplify_at`. -/
namespace LogicUnity.CrossRepo.BOQiReverseTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawMacroLeaves RawCallOrder RawFrozenSuffixCopy
open RawStableFrontier RawStablePrefixAccess QiEvaluator

/-! ## Domination along calls -/

/-- `A` is numerically dominated by `B` at every input, and `A` is a
valid stable tape. -/
def Dom (A B : Pat) : Prop :=
  Valid A ∧ Stable A ∧ ∀ x y, Computes B x y → ∃ w, Computes A x w ∧ w ≤ y

theorem dom_refl {A : Pat} (v : Valid A) (s : Stable A) : Dom A A :=
  ⟨v,s,fun _ y run => ⟨y,run,le_rfl⟩⟩

theorem Dom.trans {A B C : Pat} (ab : Dom A B) (bc : Dom B C) : Dom A C := by
  refine ⟨ab.1,ab.2.1,fun x y run => ?_⟩
  obtain ⟨w,rw,le⟩ := bc.2.2 x y run
  obtain ⟨u,ru,le'⟩ := ab.2.2 x w rw
  exact ⟨u,ru,le'.trans le⟩

theorem dom_prefix {A B : Pat} (vB : Valid B) (sB : Stable B) (pre : A <+: B)
    (len : 2 ≤ A.length) : Dom A B := by
  have bA : base <+: A := List.prefix_of_prefix_length_le vB.starts pre (show base.length≤A.length from len)
  refine ⟨vB.prefix bA pre,stable_prefix vB sB pre,fun x y run => ?_⟩
  obtain ⟨w,h,le,_⟩ := run.prefix_input_down vB sB pre len run.positive.1 le_rfl
  exact ⟨w,h,le⟩

theorem comp_M_iff {P Q : Pat} {m z : ℕ} (tag : Raw.case P=.M)
    (call : M P=some Q) : Computes P m z ↔ Computes Q m z := by
  constructor
  · intro run
    cases run with
    | zero e _ | del e _ | succ e _ _ _ | lim e _ _ => rw [tag] at e; cases e
    | trans _ e sub => exact (Option.some.inj (e.symm.trans call)) ▸ sub
  · exact .trans tag call

theorem dom_M {A B : Pat} (vB : Valid B) (sB : Stable B) (tag : Raw.case B=.M)
    (call : M B=some A) : Dom A B := by
  have step : rawStep B 0=some A := by simp [rawStep,tag,call]
  exact ⟨raw_call_valid vB step,raw_stable vB sB ⟨0,step⟩,
    fun x y run => ⟨y,(comp_M_iff tag call).mp run,le_rfl⟩⟩

/-- Every limit child is a literal extension of the first child. -/
theorem E_one_prefix {P Q R : Pat} {m : ℕ} (hm : 0<m) (e1 : E P 1=some Q)
    (em : E P m=some R) : Q <+: R := by
  unfold E at e1 em
  cases hl : P.getLast? with
  | none => rw [hl] at e1; cases e1
  | some t =>
    obtain ⟨t,k⟩ := t
    rw [hl] at e1 em
    obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
    change (Estep _ _).bind (Eiter _ 0)=some Q at e1
    change (Estep _ _).bind (Eiter _ j)=some R at em
    cases es : Estep (fromEnd t 3) P.dropLast with
    | none => rw [es] at e1; cases e1
    | some S =>
      rw [es] at e1 em
      have eS : S=Q := Option.some.inj e1
      subst eS
      exact NormalizedCoverings.Eiter_prefix _ j S R em

/-- Bachmann-type law: the first limit child is dominated at every input. -/
theorem dom_E1 {A B : Pat} (vB : Valid B) (sB : Stable B) (tag : Raw.case B=.limit)
    (e1 : E B 1=some A) : Dom A B := by
  have step0 : rawStep B 0=some A := by simp [rawStep,tag,e1]
  have vA := raw_call_valid vB step0
  refine ⟨vA,raw_stable vB sB ⟨0,step0⟩,fun x y run => ?_⟩
  cases run with
  | zero c _ | del c _ | succ c _ _ _ | trans c _ _ => rw [tag] at c; cases c
  | @lim _ R _ _ _ eR sub =>
    have hm := sub.positive.1
    have pre := E_one_prefix hm e1 eR
    have step : rawStep B (x-1)=some R := by
      simp [rawStep,tag,show x-1+1=x by omega,eR]
    have vR := raw_call_valid vB step
    have sR := raw_stable vB sB ⟨x-1,step⟩
    obtain ⟨w,h,le,_⟩ := sub.prefix_input_down vR sR pre vA.base_len hm le_rfl
    exact ⟨w,h,le⟩

/-! ## Monotonicity in the frozen base -/

private theorem zero_length {P : Pat} (c : Raw.case P=.zero) : P.length=2 := by
  by_contra ne
  simp only [Raw.case,if_neg ne] at c
  split at c
  · contradiction
  unfold Raw.kind at c
  rw [if_neg ne] at c
  split at c
  · contradiction
  · split at c <;> try contradiction
    split at c <;> contradiction

private theorem sync {U U' D : Pat} (u : Valid U) (s : Stable U) (u' : Valid U')
    (s' : Stable U') (v : Valid (base++D)) (iso : Isolated D) (nd : D≠[]) (j : ℕ)
    {Q : Pat} (h : rawStep (inflate U D) j=some Q) :
    ∃ Z, Q=inflate U Z ∧ rawStep (base++D) j=some (base++Z) ∧
      rawStep (inflate U' D) j=some (inflate U' Z) ∧ Isolated Z := by
  obtain ⟨out,c,x,good⟩ := raw_step_at_cut u s v iso nd j
  obtain ⟨out',c',x',_⟩ := raw_step_at_cut u' s' v iso nd j
  rw [x] at h
  obtain ⟨Z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  have same : out'=out := by
    rw [c] at c'
    exact (Option.map_injective (fun a b e => List.append_cancel_left e) c').symm
  subst same
  exact ⟨Z,rfl,by rw [c,hz];rfl,by rw [x',hz];rfl,good Z hz⟩

private theorem build_trace {g : ℕ → ℕ} {P : Pat} {N m : ℕ}
    (initial : g 0 ≤ m)
    (next : ∀ i<N, ∀ y≥g i, ∃ z, Computes P y z ∧ g (i+1) ≤ z) :
    ∃ f : ℕ → ℕ, f 0=m ∧ (∀ i<N, Computes P (f i) (f (i+1))) ∧ (∀ i≤N, g i≤f i) := by
  induction N with
  | zero =>
    refine ⟨fun _ => m,rfl,by omega,?_⟩
    intro i hi
    have e : i=0 := by omega
    simpa [e] using initial
  | succ N ih =>
    obtain ⟨f,fz,fs,fb⟩ := ih (fun i hi => next i (by omega))
    obtain ⟨out,run,bd⟩ := next N (by omega) (f N) (fb N le_rfl)
    let h (j : ℕ) := if j≤N then f j else out
    refine ⟨h,by simpa [h] using fz,?_,?_⟩
    · intro i hi
      by_cases lt : i<N
      · simpa [h,lt.le,show i+1≤N by omega] using fs i lt
      · have e : i=N := by omega
        subst i
        simpa [h] using run
    · intro i hi
      by_cases old : i≤N
      · simpa [h,old] using fb i old
      · have e : i=N+1 := by omega
        simpa [h,old,e] using bd

/-- Monotonicity of an isolated suffix in its frozen base. The
induction is on raw accessibility of the standard-base copy `base++D`;
only the larger side needs stability. -/
theorem transfer {U U' P : Pat} (threshold : ℕ) (u : Valid U) (s : Stable U)
    (u' : Valid U') (s' : Stable U')
    (total' : ∀ x>0, ∃ y, Computes U' x y)
    (leaf : ∀ x>0, threshold≤x → ∀ y, Computes U x y → ∃ y', Computes U' x y' ∧ y≤y')
    (acc : Acc (StepR rawStep) P) :
    ∀ D, P=base++D → Valid P → Stable P → Isolated D →
      Valid (inflate U' D) → Stable (inflate U' D) →
      ∀ m v, threshold≤m → Computes (inflate U D) m v →
        ∃ v', Computes (inflate U' D) m v' ∧ v≤v' := by
  have baseLeaf : ∀ x>0, ∃ y, Computes U' x y ∧ x*2^x≤y := by
    intro x hx
    obtain ⟨y,run⟩ := total' x hx
    obtain ⟨w,h,le,_⟩ := run.prefix_input_down u' s' u'.starts (by decide) hx le_rfl
    have e := (Computes.zero (show Raw.case base=.zero by decide) hx).functional h
    exact ⟨y,run,e ▸ le⟩
  induction acc with
  | intro P down ih =>
    rintro D rfl valid stable iso v' st' m v lower run
    by_cases empty : D=[]
    · subst D
      have e1 : inflate U []=U := by simp [inflate,Lift]
      have e2 : inflate U' []=U' := by simp [inflate,Lift]
      rw [e1] at run
      rw [e2]
      exact leaf m run.positive.1 lower v run
    have al := same_case_above u valid iso empty
    have al' := same_case_above u' valid iso empty
    -- the recursive call for a synchronized step
    have go {j : ℕ} {Q : Pat} (h : rawStep (inflate U D) j=some Q) :
        ∃ Z, Q=inflate U Z ∧ rawStep (inflate U' D) j=some (inflate U' Z) ∧
          ∀ a b, threshold≤a → Computes (inflate U Z) a b →
            ∃ c, Computes (inflate U' Z) a c ∧ b≤c := by
      obtain ⟨Z,rfl,eb,eu',iz⟩ := sync u s u' s' valid iso empty j h
      refine ⟨Z,rfl,eu',ih _ ⟨j,eb⟩ Z rfl (raw_call_valid valid eb)
        (raw_stable valid stable ⟨j,eb⟩) iz (raw_call_valid v' eu') (raw_stable v' st' ⟨j,eu'⟩)⟩
    cases run with
    | zero tag hm =>
      have len := zero_length (al.symm.trans tag)
      simp only [List.length_append,show base.length=2 from rfl] at len
      exact (empty (List.length_eq_zero_iff.mp (by omega))).elim
    | del tag sub =>
      have h : rawStep (inflate U D) 0=some (inflate U D).dropLast := by simp [rawStep,tag]
      obtain ⟨Z,eq,move,next⟩ := go h
      obtain ⟨y,run,bd⟩ := next _ _ lower (eq ▸ sub)
      have k := al'.trans (al.symm.trans tag)
      have e : (inflate U' D).dropLast=inflate U' Z := by simpa [rawStep,k] using move
      exact ⟨y,.del k (e.symm ▸ run),bd⟩
    | @trans _ Q _ _ tag call sub =>
      have h : rawStep (inflate U D) 0=some Q := by simpa [rawStep,tag] using call
      obtain ⟨Z,rfl,move,next⟩ := go h
      obtain ⟨y,run,bd⟩ := next _ _ lower sub
      have k := al'.trans (al.symm.trans tag)
      exact ⟨y,.trans k (by simpa [rawStep,k] using move) run,bd⟩
    | @lim _ Q _ _ tag call sub =>
      have he : m-1+1=m := by have := sub.positive.1; omega
      have h : rawStep (inflate U D) (m-1)=some Q := by simpa [rawStep,tag,he] using call
      obtain ⟨Z,rfl,move,next⟩ := go h
      obtain ⟨y,run,bd⟩ := next _ _ lower sub
      have k := al'.trans (al.symm.trans tag)
      exact ⟨y,.lim k (by simpa [rawStep,k,he] using move) run,bd⟩
    | succ tag g start step finish =>
      have h : rawStep (inflate U D) 0=some (inflate U D).dropLast := by simp [rawStep,tag]
      obtain ⟨Zb,eq,eb,move,iz⟩ := sync u s u' s' valid iso empty 0 h
      have vZ := raw_call_valid valid eb
      have sZ := raw_stable valid stable ⟨0,eb⟩
      have accZ : Acc (StepR rawStep) (base++Zb) := down _ ⟨0,eb⟩
      have next := ih _ ⟨0,eb⟩ Zb rfl vZ sZ iz (raw_call_valid v' move) (raw_stable v' st' ⟨0,move⟩)
      have k := al'.trans (al.symm.trans tag)
      have e' : (inflate U' D).dropLast=inflate U' Zb := by simpa [rawStep,k] using move
      have vI := raw_call_valid v' move
      have sI := raw_stable v' st' ⟨0,move⟩
      obtain ⟨a,rank⟩ := (ranked_iff_acc vZ).mpr accZ
      have totalI (x : ℕ) (xp : 0<x) : ∃ y, Computes (inflate U' Zb) x y := by
        obtain ⟨o,ro⟩ := computes_of_rank rank x xp
        obtain ⟨y,hy,_⟩ := QiEvaluatorFrozenSuffix.amplify u' s' id (fun _ _ h => h) (fun _ => le_rfl)
          baseLeaf accZ Zb rfl vZ sZ iz x o ro
        exact ⟨y,hy⟩
      have grows (i : ℕ) (hi : i≤2^m) : m≤g i := by
        induction i with
        | zero => exact start.ge
        | succ i iH =>
          have one := (step i (by omega)).input_lt_output
          exact (iH (by omega)).trans one.le
      have nextEval (i : ℕ) (hi : i<2^m) (x : ℕ) (gx : g i≤x) :
          ∃ y, Computes (inflate U' Zb) x y ∧ g (i+1)≤y := by
        have r := step i hi
        rw [eq] at r
        obtain ⟨w,hw,bw⟩ := next _ _ (lower.trans (grows i hi.le)) r
        have xp : 0<x := r.positive.1.trans_le gx
        obtain ⟨y,hy⟩ := totalI x xp
        refine ⟨y,hy,bw.trans ?_⟩
        rcases eq_or_lt_of_le gx with ex|lt
        · exact (hw.functional (ex ▸ hy)).le
        · exact (hw.input_strictMono hy vI sI lt).le
      obtain ⟨f,f0,fs,fb⟩ := build_trace (g:=g) start.le nextEval
      refine ⟨f (2^m),.succ k f f0 (fun i hi => e'.symm ▸ fs i hi) rfl,?_⟩
      exact finish ▸ fb _ le_rfl

#print axioms dom_E1
#print axioms transfer
end LogicUnity.CrossRepo.BOQiReverseTransfer
