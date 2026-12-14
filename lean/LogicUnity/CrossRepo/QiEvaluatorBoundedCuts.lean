import LogicUnity.CrossRepo.QiEvaluatorPrefixControl
import LogicUnity.CrossRepo.RawMinimalBadSpine

/-! A common numeric fuel witnesses well-foundedness for literal cut
moves with opening indices bounded by the chosen positive input.
This does not bound the choice of opening indices in arbitrary I-1. -/
namespace LogicUnity.CrossRepo.QiEvaluator

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder CheckedRawCallOrder
open RawStableFrontier RawStablePrefixAccess RawLimitCofinal

private theorem iterate_transfer {f g : ℕ → Option ℕ}
    (h : ∀ a b, f a = some b → g a = some b)
    {n m v : ℕ} (run : iterate f n m = some v) : iterate g n m = some v := by
  induction n generalizing v with
  | zero => exact run
  | succ k ih =>
    obtain ⟨w,prior,move⟩ := Option.bind_eq_some_iff.mp run
    exact Option.bind_eq_some_iff.mpr ⟨w,ih prior,h _ _ move⟩

private theorem eval_extend {k : ℕ} :
    ∀ {P : Pat} {m v : ℕ}, eval k P m = some v → eval (k+1) P m = some v := by
  induction k with
  | zero => intro P m v run; simp [eval] at run
  | succ k ih =>
    intro P m v run
    by_cases hm : m=0
    · simp [eval,hm] at run
    cases tag : Raw.case P with
    | zero => simpa [eval,hm,tag] using run
    | del =>
        have lower : eval k P.dropLast m = some v := by
          simpa [eval,hm,tag] using run
        simpa [eval,hm,tag] using ih lower
    | successor =>
        have lower : iterate (eval k P.dropLast) (2^m) m = some v := by
          simpa [eval,hm,tag] using run
        have upper := iterate_transfer
          (f := eval k P.dropLast) (g := eval (k+1) P.dropLast)
          (fun _ _ ev => ih ev) lower
        simpa [eval,hm,tag] using upper
    | limit =>
        have lower : (E P m).bind (fun Q => eval k Q m) = some v := by
          simpa [eval,hm,tag] using run
        obtain ⟨Q,e,ev⟩ := Option.bind_eq_some_iff.mp lower
        simpa [eval,hm,tag,e] using ih ev
    | M =>
        have lower : (M P).bind (fun Q => eval k Q m) = some v := by
          simpa [eval,hm,tag] using run
        obtain ⟨Q,e,ev⟩ := Option.bind_eq_some_iff.mp lower
        simpa [eval,hm,tag,e] using ih ev

private theorem trace_of_iterate {f : ℕ → Option ℕ} {m v n : ℕ}
    (h : iterate f n m = some v) :
    ∃ g : ℕ → ℕ, g 0 = m ∧ g n = v ∧ ∀ i < n, f (g i) = some (g (i+1)) := by
  induction n generalizing v with
  | zero =>
    have e : m=v := Option.some.inj h
    exact ⟨fun _ => m,rfl,e,by simp⟩
  | succ n ih =>
    obtain ⟨w,old,step⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f',h0,hn,move⟩ := ih old
    let g (i : ℕ) := if i ≤ n then f' i else v
    refine ⟨g,by simpa [g] using h0,by simp [g],?_⟩
    intro i hi
    by_cases lt : i < n
    · simpa [g,lt.le,show i+1 ≤ n by omega] using move i lt
    · have eq : i=n := by omega
      subst i
      simpa [g,hn] using step

private theorem take_before {Q P : Pat} (pre : Q <+: P) (ne : Q ≠ P) : Q <+: P.dropLast := by
  have short : Q.length < P.length := lt_of_le_of_ne pre.length_le (fun e => ne (pre.eq_of_length e))
  have le : Q.length ≤ P.length-1 := by omega
  rw [List.dropLast_eq_take]
  simpa [List.take_of_length_le le] using pre.take (P.length-1)

private theorem smaller_iteration {f g : ℕ → Option ℕ} {upper : ℕ → ℕ}
    {k K x : ℕ} (leK : k ≤ K) (start : x ≤ upper 0) (pos : 0 < x)
    (step : ∀ i < K, f (upper i) = some (upper (i+1)))
    (down : ∀ {a b u : ℕ}, f a = some b → 0 < u → u ≤ a →
      ∃ y, g u = some y ∧ 0 < y ∧ y ≤ b) :
    ∃ y, iterate g k x = some y ∧ 0 < y ∧ y ≤ upper k := by
  induction k with
  | zero => exact ⟨x,rfl,pos,start⟩
  | succ k ih =>
    obtain ⟨y,hy,yp,yl⟩ := ih ((Nat.le_succ k).trans leK)
    obtain ⟨z,hz,zp,zl⟩ := down (step k (by omega)) yp yl
    exact ⟨z,Option.bind_eq_some_iff.mpr ⟨y,hy,hz⟩,zp,zl⟩

/-- The mixed prefix/input result preserves the *same natural
depth budget*, even when the selected limit child changes. -/
theorem eval_prefix_input {fuel : ℕ} {P : Pat} {n v : ℕ}
    (run : eval fuel P n = some v) (vP : Valid P) (sP : Stable P)
    {Q : Pat} (preQ : Q <+: P) (base : 2 ≤ Q.length)
    {m : ℕ} (hm : 0 < m) (mn : m ≤ n) :
    ∃ w, eval fuel Q m = some w := by
  induction fuel generalizing P Q n m v with
  | zero => simp [eval] at run
  | succ k ih =>
    have hn : 0<n := (eval_sound run).positive.1
    have n0 := hn.ne'
    have m0 := hm.ne'
    cases tag : Raw.case P with
    | zero =>
      obtain rfl : Q = P := preQ.eq_of_length (by
        have p2 : P.length=2 := by
          by_contra h
          unfold Raw.case at tag
          rw [if_neg h] at tag
          split at tag
          · contradiction
          · cases pp : P.getLast? with
            | none => simp [kind,h,pp] at tag
            | some r =>
              rcases r with ⟨s,l⟩
              simp only [kind,h,if_false,pp] at tag
              split at tag
              · contradiction
              · split at tag <;> contradiction
        have := preQ.length_le
        omega)
      exact ⟨m * 2^m,by simp [eval,m0,tag]⟩
    | del =>
      have run' : eval k P.dropLast n = some v := by simpa [eval,n0,tag] using run
      have step : rawStep P 0 = some P.dropLast := by simp [rawStep,tag]
      have v' := raw_call_valid vP step
      have s' := raw_stable vP sP ⟨0,step⟩
      by_cases eq : Q = P
      · subst Q
        obtain ⟨w,h⟩ := ih run' v' s' List.prefix_rfl v'.base_len hm mn
        exact ⟨w,by simpa [eval,m0,tag] using h⟩
      · obtain ⟨w,h⟩ := ih run' v' s' (take_before preQ eq) base hm mn
        exact ⟨w,eval_extend h⟩
    | successor =>
      have run' : iterate (eval k P.dropLast) (2^n) n = some v := by
        simpa [eval,n0,tag] using run
      obtain ⟨upper,start,_,move⟩ := trace_of_iterate run'
      have step : rawStep P 0 = some P.dropLast := by simp [rawStep,tag]
      have v' := raw_call_valid vP step
      have s' := raw_stable vP sP ⟨0,step⟩
      by_cases eq : Q = P
      · subst Q
        obtain ⟨w,h,_,_⟩ := smaller_iteration (f := eval k P.dropLast) (g := eval k P.dropLast)
          (upper := upper) (k := 2^m) (K := 2^n) (by exact Nat.pow_le_pow_right (by decide) mn)
          (by simpa [start] using mn) hm move (fun ev hp hl => by
            obtain ⟨w,h⟩ := ih ev v' s' List.prefix_rfl v'.base_len hp hl
            have c := eval_sound h
            obtain ⟨t,ht,le,_⟩ := (eval_sound ev).prefix_input_down v' s' List.prefix_rfl v'.base_len hp hl
            exact ⟨w,h,c.positive.2,(c.functional ht).symm ▸ le⟩)
        exact ⟨w,by simpa [eval,m0,tag] using h⟩
      · have first := move 0 (by positivity)
        obtain ⟨w,h⟩ := ih first v' s' (take_before preQ eq) base hm (by simpa [start] using mn)
        exact ⟨w,eval_extend h⟩
    | limit =>
      have run' : (E P n).bind (fun R => eval k R n) = some v := by
        simpa [eval,n0,tag] using run
      obtain ⟨R,e,er⟩ := Option.bind_eq_some_iff.mp run'
      have ne : n-1+1=n := by omega
      have step : rawStep P (n-1)=some R := by simpa [rawStep,tag,ne] using e
      have v' := raw_call_valid vP step
      have s' := raw_stable vP sP ⟨_,step⟩
      by_cases eq : Q = P
      · subst Q
        obtain ⟨S,d,vs⟩ := required_valid_call vP (i := m-1) (Or.inl tag)
        have ps := children_nested vP tag (show m-1 ≤ n-1 by omega) d step
        obtain ⟨w,h⟩ := ih er v' s' ps vs.base_len hm mn
        have me : m-1+1=m := by omega
        have er' : E P m = some S := by simpa [rawStep,tag,me] using d
        exact ⟨w,by simpa [eval,m0,tag,er'] using h⟩
      · have pre := (take_before preQ eq).trans (stable_step_prefix vP sP ⟨_,step⟩)
        obtain ⟨w,h⟩ := ih er v' s' pre base hm mn
        exact ⟨w,eval_extend h⟩
    | M =>
      have run' : (M P).bind (fun R => eval k R n) = some v := by simpa [eval,n0,tag] using run
      obtain ⟨R,e,er⟩ := Option.bind_eq_some_iff.mp run'
      have step : rawStep P 0 = some R := by simp [rawStep,tag,e]
      have v' := raw_call_valid vP step
      have s' := raw_stable vP sP ⟨0,step⟩
      by_cases eq : Q = P
      · subst Q
        obtain ⟨w,h⟩ := ih er v' s' List.prefix_rfl v'.base_len hm mn
        exact ⟨w,by simpa [eval,m0,tag,e] using h⟩
      · have pre := (take_before preQ eq).trans (stable_step_prefix vP sP ⟨0,step⟩)
        obtain ⟨w,h⟩ := ih er v' s' pre base hm mn
        exact ⟨w,eval_extend h⟩

/-- One literal call, then any valid-length prefix. Only E opening
choices are capped; unary steps retain the ordinary raw semantics. -/
def BoundedCut (m : ℕ) (Q P : Pat) : Prop :=
  ∃ i R, rawStep P i = some R ∧ (Raw.case P = .limit → i+1 ≤ m) ∧
    Q <+: R ∧ 2 ≤ Q.length

theorem eval_boundedCut_descends {k m v : ℕ} {P Q : Pat}
    (run : eval (k+1) P m = some v) (vp : Valid P) (sp : Stable P)
    (cut : BoundedCut m Q P) :
    ∃ w, eval k Q m = some w := by
  obtain ⟨i,R,step,cap,pre,base⟩ := cut
  have hm := (eval_sound run).positive.1
  have m0 := hm.ne'
  have vr := raw_call_valid vp step
  have sr := raw_stable vp sp ⟨_,step⟩
  cases tag : Raw.case P with
  | zero => simp [rawStep,tag] at step
  | del =>
    have eq := (show i=0 ∧ P.dropLast=R by simpa [rawStep,tag] using step).2
    subst R
    have er : eval k P.dropLast m = some v := by simpa [eval,m0,tag] using run
    exact eval_prefix_input er vr sr pre base hm le_rfl
  | successor =>
    have eq := (show i=0 ∧ P.dropLast=R by simpa [rawStep,tag] using step).2
    subst R
    have er : iterate (eval k P.dropLast) (2^m) m = some v := by
      simpa [eval,m0,tag] using run
    obtain ⟨g,start,_,move⟩ := trace_of_iterate er
    have first := move 0 (by positivity)
    rw [start] at first
    exact eval_prefix_input first vr sr pre base hm le_rfl
  | limit =>
    have er : (E P m).bind (fun X => eval k X m) = some v := by
      simpa [eval,m0,tag] using run
    obtain ⟨S,e,es⟩ := Option.bind_eq_some_iff.mp er
    have me : m-1+1=m := by omega
    have bs : rawStep P (m-1)=some S := by simpa [rawStep,tag,me] using e
    have part := children_nested vp tag (show i ≤ m-1 by have := cap tag; omega) step bs
    exact eval_prefix_input es (raw_call_valid vp bs) (raw_stable vp sp ⟨_,bs⟩)
      (pre.trans part) base hm le_rfl
  | M =>
    have native := (show i=0 ∧ M P=some R by simpa [rawStep,tag] using step).2
    have er : eval k R m = some v := by simpa [eval,m0,tag,native] using run
    exact eval_prefix_input er vr sr pre base hm le_rfl

/-- A successful numeric run at m rules out all infinite complete
cut paths whose actual openings are at most m. No rank assumption. -/
theorem eval_boundedCut_accessible {k m v : ℕ} {P : Pat}
    (run : eval k P m = some v) (vp : Valid P) (sp : Stable P) :
    Acc (BoundedCut m) P := by
  induction k generalizing P v with
  | zero => simp [eval] at run
  | succ k ih =>
    refine Acc.intro P ?_
    intro Q go
    obtain ⟨w,h⟩ := eval_boundedCut_descends run vp sp go
    obtain ⟨i,R,step,_,pre,len⟩ := go
    have vr := raw_call_valid vp step
    have sr := raw_stable vp sp ⟨_,step⟩
    have bp : base <+: Q :=
      List.prefix_of_prefix_length_le vr.starts pre (by simpa [base] using len)
    exact ih h (vr.prefix bp pre) (stable_prefix vr sr pre)

open Relation RawMinimalBadSpine RawMacroLeaves in
/-- On a first-bad spine where the numeric evaluator is total, the
actual cutoff for reaching the next bad prefix is unbounded in every
tail. This is stronger than saying one happened to choose large E's. -/
theorem badSpine_has_late_limit_with_ranked_initial_children
    (w : ℕ → Pat) (first : ∀ j, FirstBad (w j))
    (cuts : ∀ j, CutMove (w (j+1)) (w j))
    (runs : ∀ j m, 0 < m → ∃ fuel v, eval fuel (w j) m = some v)
    (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ j ≥ N, Raw.case (w j) = .limit ∧
      ∀ i, i+1 ≤ m → ∀ Q, rawStep (w j) i = some Q → Ranked Q := by
  classical
  have out : ∃ j ≥ N, ¬ BoundedCut m (w (j+1)) (w j) := by
    by_contra! no
    obtain ⟨k,v,ev⟩ := runs N m hm
    have a := eval_boundedCut_accessible ev (first N).valid (first N).complete
    have d (j : ℕ) : BoundedCut m (w (N+(j+1))) (w (N+j)) := by
      simpa only [← Nat.add_assoc] using no (N+j) (by omega)
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun j => w (N+j), rfl, d⟩) a
  obtain ⟨j,jn,h⟩ := out
  have lim : Raw.case (w j) = .limit := by
    by_contra nonlim
    obtain ⟨R,⟨i,step⟩,pre,len⟩ := cuts j
    exact h ⟨i,R,step,fun e => (nonlim e).elim,pre,len⟩
  refine ⟨j,jn,lim,?_⟩
  intro i cap Q step
  by_contra bad
  have vr := raw_call_valid (first j).valid step
  have sr := raw_stable (first j).valid (first j).complete ⟨_,step⟩
  obtain ⟨R,pre,br⟩ := first_bad_prefix vr sr bad
  have go : CutMove R (w j) := ⟨Q,⟨i,step⟩,pre,br.valid.base_len⟩
  have same := first_bad_next_unique (first j) (first (j+1)) br (cuts j) go
  apply h
  exact ⟨i,Q,step,fun _ => cap,same.symm ▸ pre,(first (j+1)).valid.base_len⟩

end LogicUnity.CrossRepo.QiEvaluator

#print axioms LogicUnity.CrossRepo.QiEvaluator.eval_prefix_input
#print axioms LogicUnity.CrossRepo.QiEvaluator.eval_boundedCut_descends

#print axioms LogicUnity.CrossRepo.QiEvaluator.eval_boundedCut_accessible
#print axioms LogicUnity.CrossRepo.QiEvaluator.badSpine_has_late_limit_with_ranked_initial_children
