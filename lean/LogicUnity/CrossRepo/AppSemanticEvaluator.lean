import LogicUnity.CrossRepo.AppSuccessorChunks
import LogicUnity.CrossRepo.AppSemanticCompletion
import LogicUnity.CrossRepo.AppSourceSupply

/-! Qi's numeric evaluator under well-founded capped application.
Uses actual row actions for all five clauses; no raw rank assumption. -/
namespace LogicUnity.CrossRepo.AppSemanticEvaluator

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawCallOrder AppMixedSuffix AppNamedMove
open AppSuccessorChunks AppSemanticCompletion QiEvaluator

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

private theorem capped_eq {x y : Capped E} (ht : x.top=y.top) (hw : x.word=y.word) :
    x=y := by cases x; cases y; simp_all

/-- Qi v5 Theorem 2.25, in the abstract application algebra and for
every realized input. The final lining is proved jointly with the
numeric computation so that later calls can use its witnesses. -/
theorem computes_lined (wf : WellFounded (Capped.Below (E:=E))) (parent : Capped E) :
    ∀ (P : Pat) (θ : ℕ → α) (ws : List E.A), Valid P → StrictMono θ →
    Rows E θ P ws → ws.getLast? = some parent.word →
    parent.top = θ (P.length+1) → ∀ m, 0 < m →
    LinedC E (θ 0) m (θ 1) (θ 2) →
    ∃ u, Computes P m u ∧ LinedC E (θ 0) u (θ 1) parent.top := by
  induction parent using wf.transGen.induction with
  | h parent ih =>
    intro P θ ws valid mono R lastP top m hm lining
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
      exact ⟨_,.zero tag hm,lined_aaab E lining parent.word act'.1.2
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
      obtain ⟨out,co,lc⟩ := ih child (.single down) Y θ wy vY mono rY hq rfl m hm lining
      have lc' : LinedC E (θ 0) out (θ 1) (θ P.length) := by simpa only [child,len] using lc
      have jump : Jump E (θ P.length) (θ (P.length+1)) :=
        named_jump valid R (by omega) le_rfl
      exact ⟨out,.del tag co,top.symm ▸ extend_lining_end co.positive.2 lc' jump⟩
    | successor =>
      apply successor_computes valid tag R mono parent top lastP hm lining
      intro child down ψ wo mp rc lw cap n hn lc
      exact ih child down P.dropLast ψ wo (valid.dropLast (successor_shape valid tag).1)
        mp rc lw cap n hn lc
    | limit =>
      have m' : m-1+1=m := by omega
      obtain ⟨Q,ψ,wo,parent',mid,child,run,mp,vQ,rQ,hQ,ew,et,_,ct,cp,down,up,keep,lined⟩ :=
        realize_limit_step valid tag R mono lastP (m:=m-1) (m'.symm ▸ lining)
      have peq : parent'=parent := capped_eq (et.trans top.symm) ew
      have rel : Relation.TransGen Capped.Below child parent := peq ▸ (Relation.TransGen.single down).tail up
      obtain ⟨out,co,lc⟩ := ih child rel Q ψ wo vQ mp rQ hQ cp m hm (m' ▸ lined)
      have step : Raw.E P m=some Q := by simpa [rawStep,tag,m'] using run
      have ht : child.top=parent.top := ct.trans (congrArg Capped.top peq)
      exact ⟨out,.lim tag step co,by simpa only [keep 0 (by decide),keep 1 (by decide),ht] using lc⟩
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
      obtain ⟨out,co,lc⟩ := ih child rel Q ψ wo vQ mp rQ hQ ct m hm lined
      have ht : child.top=parent.top := eqCap.trans (congrArg Capped.top peq)
      exact ⟨out,.trans tag run co,by simpa only [keep 0 (by decide),keep 1 (by decide),ht] using lc⟩

/-- The finite-source supplier turns the realized-input theorem into
totality on all valid literal patterns and positive numeric inputs. -/
theorem computes_all_nat (A : EmbeddingAlgebra ℕ) (g : A.A)
    (wf : WellFounded (Capped.Below (E:=A))) {P : Pat} (v : Valid P)
    {m : ℕ} (hm : 0<m) : ∃! u, Computes P m u := by
  obtain ⟨ws,R,mono,lining,_⟩ := AppSourceSupply.realize_valid A g v hm
  have ne : ws ≠ [] := by
    have e := R.length_eq
    change P.length=ws.length at e
    have k := v.base_len
    intro h; rw [h,List.length_nil] at e; omega
  obtain ⟨j,lj⟩ : ∃ j, ws.getLast? = some j := by
    cases eq : ws.getLast? with
    | none => exact (ne (List.getLast?_eq_none_iff.mp eq)).elim
    | some j => exact ⟨j,rfl⟩
  let θ := AppSourceSupply.chart A g m
  let parent : Capped A := ⟨θ (P.length+1),j,rows_last_crit_lt R v mono lj⟩
  obtain ⟨u,hu,_⟩ := computes_lined wf parent P θ ws v mono R lj rfl m hm lining
  exact ⟨u,hu,fun _ ht => ht.functional hu⟩

/-- The repository's fuel-bounded implementation stabilizes to the
unique result. The theorem does not produce a computable fuel bound. -/
theorem eventual_eval_all_nat (A : EmbeddingAlgebra ℕ) (g : A.A)
    (wf : WellFounded (Capped.Below (E:=A))) {P : Pat} (v : Valid P)
    {m : ℕ} (hm : 0<m) :
    ∃ u bound, Computes P m u ∧ ∀ fuel ≥ bound, eval fuel P m=some u := by
  obtain ⟨u,hu,_⟩ := computes_all_nat A g wf v hm
  obtain ⟨bound,hb⟩ := hu.eventual_eval
  exact ⟨u,bound,hu,hb⟩

/-- A potentially different fixed observation for each cap suffices.
The first coordinate pays for changing the cap; a same-cap step
increases the table value at the selected common active level. -/
theorem observed_capped_wf (S : LevelSystem) (read : E.A → S.T)
    (app_ok : ∀ a b n, S.val n (read (E.app a b)) = S.val n (S.dot (read a) (read b)))
    (active : ∀ cap : α, ∃ n, ∀ a, E.crit a < cap → S.val n (read a) ≠ 0) :
    WellFounded (Capped.Below (E:=E)) := by
  classical
  let stage (cap : α) := (active cap).choose
  let key (x : Capped E) := (x.top,2^(stage x.top)-S.val (stage x.top) (read x.word))
  have wf : WellFounded (Prod.Lex (α:=α) (β:=ℕ) (·<·) (·<·)) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  apply (InvImage.wf key wf).mono
  intro x y h
  rcases h with lt|⟨tops,t,act⟩
  · exact Prod.Lex.left _ _ lt
  · change Prod.Lex (·<·) (·<·) (key x) (key y)
    dsimp only [key]
    rw [tops]
    apply Prod.Lex.right
    let n := stage y.top
    have xnz : S.val n (read x.word) ≠ 0 := (active y.top).choose_spec _ (tops ▸ x.active)
    have ynz : S.val n (read y.word) ≠ 0 := (active y.top).choose_spec _ y.active
    have edge : AppObserver.Application S (read x.word) (read y.word) :=
      ⟨read t,fun k => by rw [act,app_ok]⟩
    have rise := AppObserver.rises S edge xnz ynz
    have bd := S.bound n (read x.word)
    change 2^n - S.val n (read x.word) < 2^n - S.val n (read y.word)
    omega

/-- A precise conditional entry point for canonical table models.
It still requires a genuine action and cap-uniform observation. -/
theorem computes_all_observed (A : EmbeddingAlgebra ℕ) (g : A.A)
    (S : LevelSystem) (read : A.A → S.T)
    (app_ok : ∀ a b n, S.val n (read (A.app a b)) = S.val n (S.dot (read a) (read b)))
    (active : ∀ cap : ℕ, ∃ n, ∀ a, A.crit a < cap → S.val n (read a) ≠ 0)
    {P : Pat} (v : Valid P) {m : ℕ} (hm : 0<m) : ∃! u, Computes P m u :=
  computes_all_nat A g (observed_capped_wf S read app_ok active) v hm

end LogicUnity.CrossRepo.AppSemanticEvaluator

#print axioms LogicUnity.CrossRepo.AppSemanticEvaluator.computes_lined

#print axioms LogicUnity.CrossRepo.AppSemanticEvaluator.computes_all_nat
#print axioms LogicUnity.CrossRepo.AppSemanticEvaluator.eventual_eval_all_nat

#print axioms LogicUnity.CrossRepo.AppSemanticEvaluator.observed_capped_wf
#print axioms LogicUnity.CrossRepo.AppSemanticEvaluator.computes_all_observed
