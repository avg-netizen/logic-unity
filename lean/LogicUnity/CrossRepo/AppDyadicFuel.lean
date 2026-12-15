import LogicUnity.CrossRepo.AppDyadicOutputBound

/-! An explicit stack-fuel budget for the literal numeric evaluator,
obtained from any integer descent on semantic capped application. -/
namespace LogicUnity.CrossRepo.AppDyadicFuel

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawCallOrder AppMixedSuffix AppNamedMove
open AppSuccessorChunks AppSemanticCompletion QiEvaluator AppDyadicCritical

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

private theorem capped_eq {x y : Capped E} (ht : x.top=y.top) (hw : x.word=y.word) :
    x=y := by cases x; cases y; simp_all

private theorem iterate_trace {g : ℕ → ℕ} {f : ℕ → Option ℕ} {n : ℕ}
    (h : ∀ i<n, f (g i)=some (g (i+1))) : iterate f n (g 0)=some (g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih (fun i hi => h i (by omega)),Option.bind_some,h n (by omega)]

private theorem key_lt_trans (key : Capped E → ℕ)
    (step : ∀ {x y}, Capped.Below x y → key x < key y)
    {x y} (h : Relation.TransGen Capped.Below x y) : key x < key y := by
  induction h with
  | single h => exact step h
  | tail h e ih => exact ih.trans (step e)

theorem eval_lined (key : Capped E → ℕ) (decreases : ∀ {x y}, Capped.Below x y → key x < key y)
    (parent : Capped E) :
    ∀ (P : Pat) (θ : ℕ → α) (ws : List E.A), Valid P → StrictMono θ →
    Rows E θ P ws → ws.getLast? = some parent.word →
    parent.top = θ (P.length+1) → ∀ m, 0 < m →
    LinedC E (θ 0) m (θ 1) (θ 2) →
    ∀ fuel, key parent < fuel → ∃ u, eval fuel P m=some u ∧ LinedC E (θ 0) u (θ 1) parent.top := by
  have wf : WellFounded (Capped.Below (E:=E)) := (measure key).wf.mono (fun _ _ => decreases)
  induction parent using wf.transGen.induction with
  | h parent ih =>
    intro P θ ws valid mono R lastP top m hm lining fuel budget
    cases fuel with
    | zero => omega
    | succ fuel =>
      have enough : ∀ {child}, Relation.TransGen Capped.Below child parent → key child < fuel :=
        fun rel => (key_lt_trans key decreases rel).trans_le (Nat.le_of_lt_succ budget)
      cases tag : Raw.case P with
      | zero =>
        have eq : P.length=2 := by
          by_contra h
          simp only [Raw.case,if_neg h] at tag
          split at tag
          · contradiction
          · unfold kind at tag
            rw [if_neg h] at tag
            cases e : P.getLast? with
            | none => simp [e] at tag
            | some r =>
              obtain ⟨s,l⟩ := r
              rw [e] at tag
              change (if s.take 3=[0,1,2] ∧ s.length=6 ∧ l=3 then Case.limit
                else if s.take 3=[0,1,2] ∧ s.length=5 then Case.successor else Case.M)=Case.zero at tag
              split at tag
              · contradiction
              · split at tag <;> contradiction
        have baseEq : base=P := valid.starts.eq_of_length (by simpa [base] using eq.symm)
        obtain ⟨r,lr,act⟩ := R.last lastP
        have ri : r=([0,1,2,3],1) := by rw [←baseEq] at lr; simpa [base] using lr.symm
        subst r
        have act' : RowActs E parent.word [θ 0, θ 1, θ 2, θ 3] 1 := act
        have target : parent.top = θ 3 := by rw [top,eq]
        rw [target]
        exact ⟨_,(by simp [eval,tag,hm.ne']),lined_aaab E lining parent.word act'.1.2
          (act'.2 0 (by simp)) (act'.2 1 (by simp)) (act'.2 2 (by simp))⟩
      | del =>
        have sz : 2<P.length := by
          have b := valid.base_len
          by_contra! e
          have t : P.length=2 := by omega
          simp [Raw.case,t] at tag
        let Y := P.dropLast
        have vY : Valid Y := valid.dropLast sz
        have len : Y.length+1=P.length := by simp [Y,List.length_dropLast]; omega
        let wy := ws.take Y.length
        have rY : Rows E θ Y wy := by
          rw [show Y=P.take Y.length by simp [Y,List.dropLast_eq_take]]
          exact AppPartialCopy.take_rows R (by omega)
        have ne : wy ≠ [] := by
          have e : Y.length=wy.length := rY.length_eq
          intro z; rw [z,List.length_nil] at e; omega
        obtain ⟨q,hq⟩ : ∃ q, wy.getLast? = some q := by
          cases e : wy.getLast? with
          | some q => exact ⟨q,rfl⟩
          | none => exact (ne (List.getLast?_eq_none_iff.mp e)).elim
        let child : Capped E := ⟨θ (Y.length+1),q,rows_last_crit_lt rY vY mono hq⟩
        have down : Capped.Below child parent := .inl (by
          change θ (Y.length+1)<parent.top
          rw [len,top]; exact mono (by omega))
        obtain ⟨out,co,lc⟩ := ih child (.single down) Y θ wy vY mono rY hq rfl m hm lining fuel (enough (.single down))
        have lc' : LinedC E (θ 0) out (θ 1) (θ P.length) := by simpa only [child,len] using lc
        have jump : Jump E (θ P.length) (θ (P.length+1)) :=
          named_jump valid R (by omega) le_rfl
        exact ⟨out,(by simpa [eval,tag,hm.ne'] using co),
          top.symm ▸ extend_lining_end (eval_sound co).positive.2 lc' jump⟩
      | successor =>
        have run : ∀ (child : Capped E), Relation.TransGen Capped.Below child parent →
            ∀ (ψ : ℕ → α) (wo : List E.A), StrictMono ψ →
            Rows E ψ P.dropLast wo → wo.getLast? = some child.word →
            child.top = ψ (P.dropLast.length+1) →
            ∀ n, 0<n → LinedC E (ψ 0) n (ψ 1) (ψ 2) →
            ∃ u, eval fuel P.dropLast n = some u ∧ LinedC E (ψ 0) u (ψ 1) child.top := by
          intro child down ψ wo mp rc lw cap n hn lc
          exact ih child down P.dropLast ψ wo (valid.dropLast (successor_shape valid tag).1)
            mp rc lw cap n hn lc fuel (enough down)
        obtain ⟨g,g0,gs,gl⟩ :=
          successor_trace (Run:=fun n u=>eval fuel P.dropLast n=some u)
            (fun hc => (eval_sound hc).positive.2) valid tag R mono parent top lastP hm lining run
        have ht := iterate_trace gs
        rw [g0] at ht
        exact ⟨g (2^m),(by simpa [eval,tag,hm.ne'] using ht),gl⟩
      | limit =>
        have m' : m-1+1=m := by omega
        obtain ⟨Q,ψ,wo,parent',mid,child,run,mp,vQ,rQ,hQ,ew,et,_,ct,cp,down,up,keep,lined⟩ :=
          realize_limit_step valid tag R mono lastP (m:=m-1) (m'.symm ▸ lining)
        have peq : parent'=parent := capped_eq (et.trans top.symm) ew
        have rel : Relation.TransGen Capped.Below child parent := peq ▸ (Relation.TransGen.single down).tail up
        obtain ⟨out,co,lc⟩ := ih child rel Q ψ wo vQ mp rQ hQ cp m hm (m' ▸ lined) fuel (enough rel)
        have step : Raw.E P m=some Q := by simpa [rawStep,tag,m'] using run
        have ht : child.top=parent.top := ct.trans (congrArg Capped.top peq)
        exact ⟨out,(by simp [eval,tag,hm.ne',step,co]),by simpa only [keep 0 (by decide),keep 1 (by decide),ht] using lc⟩
      | M =>
        have cp : copied P ≠ none := by
          intro e
          unfold Raw.case at tag
          split at tag
          · contradiction
          · contradiction
        obtain ⟨Q,run⟩ : ∃ Q, M P=some Q := by
          cases e : copied P with
          | none => exact (cp e).elim
          | some q =>
            refine ⟨((List.range q.length).reverse.filter
              (fun k => suitable (q.getD k ([],0)).1)).foldl
              (fun acc k => fullcomp acc (k+1)) q,?_⟩
            simp only [M,e,Option.map_some]
        obtain ⟨ψ,wo,parent',child,mp,vQ,rQ,hQ,ew,et,ct,eqCap,down,keep,lined⟩ :=
          realize_M valid R mono lastP run lining
        have peq : parent'=parent := capped_eq (et.trans top.symm) ew
        have rel : Relation.TransGen Capped.Below child parent := .single (peq ▸ down)
        obtain ⟨out,co,lc⟩ := ih child rel Q ψ wo vQ mp rQ hQ ct m hm lined fuel (enough rel)
        have ht : child.top=parent.top := eqCap.trans (congrArg Capped.top peq)
        exact ⟨out,(by simp [eval,tag,hm.ne',run,co]),by simpa only [keep 0 (by decide),keep 1 (by decide),ht] using lc⟩



/-- One value of F bounds the stack budget for *every* evaluation of
this input. This bound controls fuel, not running time: even one
successor layer can iterate very many subcalls. -/
theorem uniform_fuel_of_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    {P : Raw.Pat} (v : Valid P) {m : ℕ} (hm : 0<m) :
    ∃ u, Computes P m u ∧
      ∀ fuel ≥ 2^(sig (leveled_of_F h) (uL (m+P.length))+1), eval fuel P m=some u := by
  let H := leveled_of_F h
  let A := canonicalAlgebra H
  let θ := AppSourceSupply.chart A AppDyadicOutputBound.generator m
  obtain ⟨ws,R,mono,lining,cap⟩ :=
    AppSourceSupply.realize_valid A AppDyadicOutputBound.generator v hm
  have ne : ws ≠ [] := by
    have e := R.length_eq
    change P.length=ws.length at e
    have k := v.base_len
    intro h; rw [h,List.length_nil] at e; omega
  obtain ⟨j,lj⟩ : ∃ j, ws.getLast? = some j := by
    cases e : ws.getLast? with
    | none => exact (ne (List.getLast?_eq_none_iff.mp e)).elim
    | some j => exact ⟨j,rfl⟩
  let parent : Capped A := ⟨θ (P.length+1), j, rows_last_crit_lt R v mono lj⟩
  have cap' : parent.top = sig H (uL (m+P.length)) :=
    cap.trans (AppDyadicOutputBound.kappa_eq_F H _)
  have nz := active_at_cap H parent.top parent.word parent.active
  have order : AppDyadicOutputBound.fuelKey parent < 2^(sig H (uL (m+P.length))+1) := by
    unfold AppDyadicOutputBound.fuelKey
    rw [←cap']
    have z := Nat.two_pow_pos (parent.top+1)
    omega
  have run := eval_lined AppDyadicOutputBound.fuelKey (fun rel => AppDyadicOutputBound.fuelKey_lt rel)
    parent P θ ws v mono R lj rfl m hm lining
  obtain ⟨out,co,_⟩ := run _ order
  refine ⟨out,eval_sound co,?_⟩
  intro fuel le
  obtain ⟨other,c,_⟩ := run fuel (order.trans_le le)
  rw [(eval_sound c).functional (eval_sound co)] at c
  exact c

end LogicUnity.CrossRepo.AppDyadicFuel

#print axioms LogicUnity.CrossRepo.AppDyadicFuel.eval_lined

#print axioms LogicUnity.CrossRepo.AppDyadicFuel.uniform_fuel_of_F
