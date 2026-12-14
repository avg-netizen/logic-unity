import LogicUnity.CrossRepo.RawMacroLeaves
import LogicUnity.CrossRepo.RawBLPWellFormed

/-! Qi, Notes on Laver Tables (v5), Definition 2.24. The numeric
evaluator follows the raw call cases but, at a successor, calls the
same deleted pattern repeatedly at changing positive inputs. -/
namespace LogicUnity.CrossRepo.QiEvaluator

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawMacroLeaves RawBLPWellFormed

/-- Finite computation of Qi's partial f. The successor witness contains
all intermediate inputs rather than just the first deletion call. -/
inductive Computes : Pat → ℕ → ℕ → Prop
  | zero {p m} : Raw.case p = .zero → 0 < m → Computes p m (m * 2^m)
  | del {p m v} : Raw.case p = .del → Computes p.dropLast m v → Computes p m v
  | succ {p m v} (tag : Raw.case p = .successor) (g : ℕ → ℕ) (start : g 0 = m)
      (step : ∀ i < 2^m, Computes p.dropLast (g i) (g (i+1))) (finish : g (2^m) = v) : Computes p m v
  | lim {p q m v} : Raw.case p = .limit → E p m = some q → Computes q m v → Computes p m v
  | trans {p q m v} : Raw.case p = .M → M p = some q → Computes q m v → Computes p m v

theorem Computes.positive {p m v} (h : Computes p m v) : 0 < m ∧ 0 < v := by
  induction h with
  | zero _ hm => exact ⟨hm,Nat.mul_pos hm (by positivity)⟩
  | del _ _ ih => exact ih
  | @succ p m v tag g start step finish ih =>
    have pos : 0 < 2^m := by positivity
    exact ⟨start ▸ (ih 0 pos).1, by simpa [show 2^m-1+1 = 2^m by omega,finish] using (ih (2^m-1) (by omega)).2⟩
  | lim _ _ _ ih => exact ih
  | trans _ _ _ ih => exact ih

theorem Computes.functional {p m v w} (a : Computes p m v) (b : Computes p m w) : v = w := by
  induction a generalizing w with
  | zero tag positive =>
    cases b <;> simp_all
  | del tag sub ih =>
    cases b
    case del c h => exact ih h
    all_goals simp_all
  | @succ p m v tag g eq hs finish ih =>
    cases b
    case succ g' c eq' hs' finish' =>
      have agree : ∀ i ≤ 2^m, g i = g' i := by
        intro i
        induction i with
        | zero => exact fun _ => eq.trans eq'.symm
        | succ i prev =>
          intro bd
          have fit : i < 2^m := by omega
          have e := prev (by omega)
          exact ih i fit (by simpa only [e] using hs' i fit)
      exact finish.symm.trans ((agree _ le_rfl).trans finish')
    all_goals simp_all
  | lim tag eq sub ih =>
    cases b
    case lim c e h => exact ih ((Option.some.inj (e.symm.trans eq)) ▸ h)
    all_goals simp_all
  | trans tag eq sub ih =>
    cases b
    case trans c e h => exact ih ((Option.some.inj (e.symm.trans eq)) ▸ h)
    all_goals simp_all

/-- Rank proof induction, not an argument that the numerical ordinal rank
strictly decreases on neutral or limit clauses. -/
theorem computes_of_rank {p : Pat} {a : Ordinal.{0}} (rank : HasRankRaw p a) :
    ∀ m > 0, ∃ v, Computes p m v := by
  classical
  induction rank with
  | zero tag => exact fun m hm => ⟨_,.zero tag hm⟩
  | del tag _ ih =>
    intro m hm
    obtain ⟨v,hv⟩ := ih m hm
    exact ⟨v,.del tag hv⟩
  | succ tag _ ih =>
    intro m hm
    let next (x : {v : ℕ // 0 < v}) : {v : ℕ // 0 < v} :=
      ⟨(ih x.val x.prop).choose, (ih x.val x.prop).choose_spec.positive.2⟩
    let trace : ℕ → {v : ℕ // 0 < v} := Nat.rec ⟨m,hm⟩ (fun _ v => next v)
    refine ⟨_,.succ tag (fun i => (trace i).val) rfl ?_ rfl⟩
    intro i _
    exact (ih (trace i).val (trace i).prop).choose_spec
  | @lim p f q tag child ranks ih =>
    intro m hm
    have eq : m-1+1 = m := by omega
    obtain ⟨v,hv⟩ := ih (m-1) m hm
    exact ⟨v,.lim tag (eq ▸ child (m-1)) hv⟩
  | trans tag move _ ih =>
    intro m hm
    obtain ⟨v,hv⟩ := ih m hm
    exact ⟨v,.trans tag move hv⟩

theorem qi_total_of_general_i1 (rank : ∀ p, Valid p → Ranked p)
    (p : Pat) (valid : Valid p) (m : ℕ) (positive : 0 < m) :
    ∃! v, Computes p m v := by
  obtain ⟨a,h⟩ := rank p valid
  obtain ⟨v,hv⟩ := computes_of_rank h m positive
  exact ⟨v,hv,fun _ hw => hw.functional hv⟩

/-- Partial numeric iteration used in a deterministic depth-bounded evaluator. -/
def iterate (f : ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0, m => some m
  | k+1, m => (iterate f k m).bind f

/-- The budget bounds call *depth*, not output, iterations, or pattern size. -/
def eval : ℕ → Pat → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel+1, p, m =>
    if m = 0 then none else
    match Raw.case p with
    | .zero => some (m * 2^m)
    | .del => eval fuel p.dropLast m
    | .successor => iterate (eval fuel p.dropLast) (2^m) m
    | .limit => (E p m).bind (fun q => eval fuel q m)
    | .M => (M p).bind (fun q => eval fuel q m)

private theorem iterate_from_trace {f : ℕ → Option ℕ} {g : ℕ → ℕ} (n : ℕ)
    (move : ∀ i < n, f (g i) = some (g (i+1))) :
    iterate f n (g 0) = some (g n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterate,ih (fun i hi => move i (hi.trans (Nat.lt_succ_self _))),Option.bind_some]
    exact move k (Nat.lt_succ_self _)

private theorem trace_from_iterate {f : ℕ → Option ℕ} {m v n : ℕ}
    (run : iterate f n m = some v) :
    ∃ g : ℕ → ℕ, g 0 = m ∧ g n = v ∧ ∀ i < n, f (g i) = some (g (i+1)) := by
  induction n generalizing v with
  | zero =>
    have e : m = v := Option.some.inj run
    exact ⟨fun _ => m,rfl,e,by simp⟩
  | succ n ih =>
    rw [iterate] at run
    obtain ⟨w,atW,move⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨old,at0,atN,steps⟩ := ih atW
    let g (i : ℕ) := if i ≤ n then old i else v
    refine ⟨g,by simpa [g] using at0,by simp [g],?_⟩
    intro i hi
    by_cases h : i < n
    · simpa [g,h.le,show i+1 ≤ n by omega] using steps i h
    · have eq : i = n := by omega
      subst i
      simpa [g,atN] using move

/-- Any successful finite-budget run is a legitimate evaluation of Definition 2.24. -/
theorem eval_sound {fuel : ℕ} {p : Pat} {m v : ℕ}
    (run : eval fuel p m = some v) : Computes p m v := by
  induction fuel generalizing p m v with
  | zero => simp [eval] at run
  | succ k ih =>
    have hm : m ≠ 0 := by
      rintro rfl
      simp [eval] at run
    cases tag : Raw.case p with
    | zero =>
      have eq : m*2^m = v := by simpa [eval,hm,tag] using run
      exact eq ▸ .zero tag (Nat.pos_of_ne_zero hm)
    | del => exact .del tag (ih (by simpa [eval,hm,tag] using run))
    | successor =>
      have r : iterate (eval k p.dropLast) (2^m) m = some v := by
        simpa [eval,hm,tag] using run
      obtain ⟨g,at0,atN,steps⟩ := trace_from_iterate r
      exact .succ tag g at0 (fun i hi => ih (steps i hi)) atN
    | limit =>
      have r : (E p m).bind (fun q => eval k q m) = some v := by
        simpa [eval,hm,tag] using run
      obtain ⟨q,eq,ev⟩ := Option.bind_eq_some_iff.mp r
      exact .lim tag eq (ih ev)
    | M =>
      have r : (M p).bind (fun q => eval k q m) = some v := by
        simpa [eval,hm,tag] using run
      obtain ⟨q,eq,ev⟩ := Option.bind_eq_some_iff.mp r
      exact .trans tag eq (ih ev)

theorem Computes.eventual_eval {p m v} (run : Computes p m v) :
    ∃ bound, ∀ fuel ≥ bound, eval fuel p m = some v := by
  classical
  induction run with
  | zero tag pos =>
    refine ⟨1,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [eval,tag,pos.ne']
  | del tag h ih =>
    obtain ⟨b,ih⟩ := ih
    refine ⟨b+1,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => simpa [eval,tag,h.positive.1.ne'] using ih k (by omega)
  | @succ p m v tag g start steps finish ih =>
    have pos : 0 < 2^m := by positivity
    have hm : 0 < m := start ▸ (steps 0 pos).positive.1
    let B (i : Fin (2^m)) := (ih i.val i.prop).choose
    let b := (Finset.univ : Finset (Fin (2^m))).sup B
    refine ⟨b+1,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have bk : b ≤ k := by omega
      have htrace := iterate_from_trace (f := eval k p.dropLast) (g := g) (2^m) (by
        intro i hi
        have bound : B ⟨i,hi⟩ ≤ b := Finset.le_sup (f := B) (Finset.mem_univ (⟨i,hi⟩ : Fin (2^m)))
        exact (ih i hi).choose_spec k (bound.trans bk))
      simpa [eval,tag,start,hm.ne',finish] using htrace
  | lim tag eq h ih =>
    obtain ⟨b,ih⟩ := ih
    refine ⟨b+1,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => simpa [eval,tag,eq,h.positive.1.ne'] using ih k (by omega)
  | trans tag eq h ih =>
    obtain ⟨b,ih⟩ := ih
    refine ⟨b+1,?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => simpa [eval,tag,eq,h.positive.1.ne'] using ih k (by omega)

/-- Increasing the budget eventually halts with the correct result for
every positive input of every ranked tape. -/
theorem eval_total_of_general_i1 (rank : ∀ p, Valid p → Ranked p)
    {p : Pat} (valid : Valid p) {m : ℕ} (hm : 0 < m) :
    ∃ v bound, Computes p m v ∧ ∀ fuel ≥ bound, eval fuel p m = some v := by
  obtain ⟨v,hv,_⟩ := qi_total_of_general_i1 rank p valid m hm
  obtain ⟨bound,run⟩ := hv.eventual_eval
  exact ⟨v,bound,hv,run⟩

section Tests

-- The zero case and the first nontrivial successor exercise different inputs
-- to the same deletion: at m=1 these produce 1 → 2 → 8.
example : eval 1 base 1 = some 2 := by decide
example : eval 1 (base ++ [([0,1,2,3,4],2)]) 1 = none := by decide
example : eval 2 (base ++ [([0,1,2,3,4],2)]) 1 = some 8 := by decide
example : eval 3 (base ++ [([0,1,2,3,4],2)]) 0 = none := by decide

end Tests

end LogicUnity.CrossRepo.QiEvaluator

#print axioms LogicUnity.CrossRepo.QiEvaluator.Computes.functional
#print axioms LogicUnity.CrossRepo.QiEvaluator.computes_of_rank
#print axioms LogicUnity.CrossRepo.QiEvaluator.Computes.eventual_eval
#print axioms LogicUnity.CrossRepo.QiEvaluator.eval_total_of_general_i1
#print axioms LogicUnity.CrossRepo.QiEvaluator.eval_sound
