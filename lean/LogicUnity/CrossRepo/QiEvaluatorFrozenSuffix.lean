import LogicUnity.CrossRepo.RawFrozenSuffixRank
import LogicUnity.CrossRepo.QiEvaluatorPrefixControl

/-! The ordinal cut-erasure theorem has a numeric analogue, but now
changing the frozen base can strictly amplify the result even when
the ordinal rank increment is unchanged. -/
namespace LogicUnity.CrossRepo.QiEvaluatorFrozenSuffix

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawMacroLeaves RawCallOrder RawFrozenSuffixCopy
open RawStableFrontier RawStablePrefixAccess QiEvaluator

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

private theorem build_trace {W : ℕ → ℕ} {g : ℕ → ℕ} {P : Pat} {N m : ℕ}
    (initial : g 0 ≤ m)
    (next : ∀ i<N, ∀ y≥g i, ∃ z, Computes P y z ∧ W (g (i+1)) ≤ z)
    (wide : ∀ x, x ≤ W x) :
    ∃ f : ℕ → ℕ, f 0=m ∧ (∀ i<N, Computes P (f i) (f (i+1))) ∧
      (∀ i≤N, g i≤f i) ∧ (0<N → W (g N)≤f N) := by
  induction N with
  | zero =>
    refine ⟨fun _ => m,rfl,by omega,?_,by omega⟩
    intro i hi
    have e : i=0 := by omega
    simpa [e] using initial
  | succ N ih =>
    obtain ⟨f,fz,fs,fb,_⟩ := ih (fun i hi => next i (by omega))
    obtain ⟨out,run,bd⟩ := next N (by omega) (f N) (fb N le_rfl)
    let h (j : ℕ) := if j≤N then f j else out
    refine ⟨h,by simpa [h] using fz,?_,?_,?_⟩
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
        simpa [h,old,e] using (wide (g (N+1))).trans bd
    · intro _
      simpa [h] using bd

/-- Replace the terminating base of an isolated suffix. If the new
base always amplifies old outputs by W, the whole suffix does too.
The induction is on actual raw accessibility, not numerical input. -/
theorem amplify_at {U P : Pat} (threshold : ℕ) (u : Valid U) (s : Stable U) (W : ℕ → ℕ)
    (mono : Monotone W) (wide : ∀ x, x≤W x)
    (leaf : ∀ m>0, threshold≤m → ∃ y, Computes U m y ∧ W (m*2^m)≤y)
    (acc : Acc (StepR rawStep) P) :
    ∀ D, P=base++D → Valid P → Stable P → Isolated D →
      ∀ m v, threshold≤m → Computes P m v → ∃ y, Computes (inflate U D) m y ∧ W v≤y := by
  induction acc with
  | intro P down ih =>
    rintro D rfl valid stable iso m v lower run
    by_cases empty : D=[]
    · subst D
      simp only [List.append_nil] at run
      have eq := run.functional (Computes.zero (show Raw.case base=.zero by decide) run.positive.1)
      simpa [inflate,Lift,eq] using leaf m run.positive.1 lower
    have aligned := same_case_above u valid iso empty
    have next {Q : Pat} {j : ℕ} (e : rawStep (base++D) j=some Q) :
        ∃ Z, rawStep (inflate U D) j=some (inflate U Z) ∧
          ∀ a b, threshold≤a → Computes Q a b → ∃ c, Computes (inflate U Z) a c ∧ W b≤c := by
      obtain ⟨Z,eq,move,iz⟩ := lift_call u s valid iso e
      exact ⟨Z,move,ih Q ⟨j,e⟩ Z eq (raw_call_valid valid e) (raw_stable valid stable ⟨j,e⟩) iz⟩
    cases run with
    | zero tag hm =>
      have len := zero_length tag
      simp only [List.length_append,show base.length=2 from rfl] at len
      exact (empty (List.length_eq_zero_iff.mp (by omega))).elim
    | del tag sub =>
      have e : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,tag]
      obtain ⟨Z,move,go⟩ := next e
      obtain ⟨y,run,bd⟩ := go _ _ lower sub
      have k := aligned.trans tag
      have eq : (inflate U D).dropLast=inflate U Z := by simpa [rawStep,k] using move
      exact ⟨y,.del k (eq.symm ▸ run),bd⟩
    | @trans _ Q _ _ tag call sub =>
      have e : rawStep (base++D) 0=some Q := by simpa [rawStep,tag] using call
      obtain ⟨Z,move,go⟩ := next e
      obtain ⟨y,run,bd⟩ := go _ _ lower sub
      have k := aligned.trans tag
      exact ⟨y,.trans k (by simpa [rawStep,k] using move) run,bd⟩
    | @lim _ Q _ _ tag call sub =>
      have he : m-1+1=m := by have := sub.positive.1; omega
      have e : rawStep (base++D) (m-1)=some Q := by simpa [rawStep,tag,he] using call
      obtain ⟨Z,move,go⟩ := next e
      obtain ⟨y,run,bd⟩ := go _ _ lower sub
      have k := aligned.trans tag
      exact ⟨y,.lim k (by simpa [rawStep,k,he] using move) run,bd⟩
    | succ tag g start step finish =>
      let Q := (base++D).dropLast
      have e : rawStep (base++D) 0=some Q := by simp [rawStep,tag,Q]
      obtain ⟨Z,move,go⟩ := next e
      have k := aligned.trans tag
      have eq : (inflate U D).dropLast=inflate U Z := by simpa [rawStep,k] using move
      have vQ := raw_call_valid valid e
      have sQ := raw_stable valid stable ⟨0,e⟩
      obtain ⟨a,rank⟩ := (ranked_iff_acc vQ).mpr (down Q ⟨0,e⟩)
      have grows (i : ℕ) (hi : i≤2^m) : m≤g i := by
        induction i with
        | zero => exact start.ge
        | succ i iH =>
          have one := (step i (by omega)).input_lt_output
          exact (iH (by omega)).trans one.le
      have nextEval (i : ℕ) (hi : i<2^m) (x : ℕ) (gx : g i≤x) :
          ∃ y, Computes (inflate U Z) x y ∧ W (g (i+1))≤y := by
        have h := step i hi
        have xp : 0<x := h.positive.1.trans_le gx
        obtain ⟨o,big⟩ := computes_of_rank rank x xp
        have le : g (i+1)≤o := by
          rcases eq_or_lt_of_le gx with ex|lt
          · exact (h.functional (ex.symm ▸ big)).le
          · exact (h.input_strictMono big vQ sQ lt).le
        obtain ⟨y,hy,hbd⟩ := go x o (lower.trans ((grows i hi.le).trans gx)) big
        exact ⟨y,hy,(mono le).trans hbd⟩
      obtain ⟨f,f0,fs,_,last⟩ := build_trace (W:=W) start.le nextEval wide
      exact ⟨f (2^m),.succ k f f0 (fun i hi => eq.symm ▸ fs i hi) rfl,
        finish ▸ last (Nat.two_pow_pos _)⟩

theorem amplify {U P : Pat} (u : Valid U) (s : Stable U) (W : ℕ → ℕ)
    (mono : Monotone W) (wide : ∀ x, x≤W x)
    (leaf : ∀ m>0, ∃ y, Computes U m y ∧ W (m*2^m)≤y)
    (acc : Acc (StepR rawStep) P) (D : Pat) (eq : P=base++D)
    (v : Valid P) (st : Stable P) (iso : Isolated D)
    (m out : ℕ) (run : Computes P m out) :
    ∃ y, Computes (inflate U D) m y ∧ W out≤y :=
  amplify_at 0 u s W mono wide (fun x p _ => leaf x p) acc D eq v st iso m out (Nat.zero_le _) run

#print axioms amplify_at
#print axioms amplify
end LogicUnity.CrossRepo.QiEvaluatorFrozenSuffix
