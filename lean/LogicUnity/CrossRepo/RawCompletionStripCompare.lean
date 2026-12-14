import LogicUnity.CrossRepo.RawCompletionStripLimit

/-! A computable fragment of pattern comparison. This class includes a
literal limit with infinitely many children and unbounded high insertion.
Its numerical offsets can be compared without knowing the shared
prefix's rank and without running the literal evaluator. -/
namespace LogicUnity.CrossRepo.RawCompletionStripCompare

open LogicUnity.TrackA.Raw Ordinal
open RawCompletionStripFamily RawCompletionStripLimit RawMacroLeaves RawBLPWellFormed

inductive Code
  | normal (n : ℕ) (oneMore : Bool)
  | actualM (n : ℕ)
  | incomplete (n : ℕ)
  | limit
  deriving DecidableEq, Repr

inductive Offset
  | finite (n : ℕ)
  | omegaOne
  deriving DecidableEq, Repr

def Code.pattern : Code → Pat
  | .normal n false => closed n
  | .normal n true => closed n++[root (10+2*n)]
  | .actualM n => seed n
  | .incomplete n => opened (n+1)
  | .limit => limitSeed

def Code.offset : Code → Offset
  | .normal n false => .finite (2*n)
  | .normal n true => .finite (2*n+1)
  | .actualM n => .finite (2*(n+2))
  | .incomplete _ | .limit => .omegaOne

def Code.bound : Code → ℕ
  | .normal n _ | .actualM n | .incomplete n => n
  | .limit => 0

noncomputable def Offset.ordinal : Offset → Ordinal.{0}
  | .finite n => n
  | .omegaOne => ω+1

def Offset.compare (a b : Offset) : Ordering :=
  match a,b with
  | .finite m,.finite n => @Ord.compare Nat inferInstance m n
  | .finite _,.omegaOne => .lt
  | .omegaOne,.finite _ => .gt
  | .omegaOne,.omegaOne => .eq

private theorem context_rank : ∃ γ : Ordinal.{0}, HasRankRaw context γ := by
  obtain ⟨γ,h,_,_⟩ := RawCompletionRankShift.exact_fall
  exact ⟨γ,h⟩

theorem Code.rank {γ : Ordinal.{0}} (h : HasRankRaw context γ) (x : Code) :
    HasRankRaw x.pattern (γ+x.offset.ordinal) := by
  cases x with
  | normal n flag =>
    cases flag
    · exact rank_closed h n
    · have b : base<+:closed n := ctx_valid.starts.trans (List.prefix_append ..)
      obtain ⟨D,eq⟩ := b
      have c : case (closed n++[root (10+2*n)])=.successor := by
        simpa [← eq,root,nodeRow] using case_node D 0 (10+2*n)
      have next : HasRankRaw (closed n++[root (10+2*n)]) ((γ+↑(2*n))+1) :=
        .succ c (List.dropLast_concat.symm ▸ rank_closed h n)
      change HasRankRaw (closed n++[root (10+2*n)]) (γ+↑(2*n+1))
      rwa [Nat.cast_add_one,← add_assoc]
  | actualM n =>
    obtain ⟨β,q,r⟩ := seed_ranked n
    have e := hasRankRaw_unique h q
    exact e.symm ▸ r
  | incomplete n =>
    have eq : γ+(ω+1)=γ+ω+1 := (add_assoc ..).symm
    exact eq.symm ▸ opened_rank h n
  | limit =>
    obtain ⟨β,q,r⟩ := limit_seed_ranked
    have eq : γ+(ω+1)=β+ω+1 := by rw [hasRankRaw_unique h q,add_assoc]
    exact eq.symm ▸ r

theorem Offset.compare_lt (a b : Offset) :
    a.compare b = .lt ↔ a.ordinal<b.ordinal := by
  have tiny (n : ℕ) : (n:Ordinal)<ω+1 := (natCast_lt_omega0 _).trans (lt_add_one ω)
  cases a with
  | finite m =>
    cases b with
    | finite n => simp [Offset.compare,Offset.ordinal,Nat.compare_eq_lt]
    | omegaOne => exact iff_of_true rfl (tiny m)
  | omegaOne =>
    cases b with
    | finite n => exact iff_of_false (by simp [Offset.compare]) (not_lt_of_ge (tiny n).le)
    | omegaOne => simp [Offset.compare,Offset.ordinal]

theorem Offset.compare_eq (a b : Offset) :
    a.compare b = .eq ↔ a.ordinal=b.ordinal := by
  have tiny (n : ℕ) : (n:Ordinal)<ω+1 := (natCast_lt_omega0 _).trans (lt_add_one ω)
  cases a with
  | finite m =>
    cases b with
    | finite n => simp [Offset.compare,Offset.ordinal]
    | omegaOne => exact iff_of_false (by simp [Offset.compare]) (ne_of_lt (tiny m))
  | omegaOne =>
    cases b with
    | finite n => exact iff_of_false (by simp [Offset.compare]) (ne_of_gt (tiny n))
    | omegaOne => simp [Offset.compare]

/-- Every offset occurs already on a closed normal strip or the
genuine limit. Thus the quotient of this fragment by rank equality
has exactly the finite offsets followed by one last element. -/
theorem offset_surjective : Function.Surjective Code.offset := by
  intro o
  cases o with
  | omegaOne => exact ⟨.limit,rfl⟩
  | finite n =>
    by_cases h : n % 2 = 0
    · refine ⟨.normal (n / 2) false, ?_⟩
      change Offset.finite (2*(n/2)) = Offset.finite n
      congr 1
      omega
    · refine ⟨.normal (n / 2) true, ?_⟩
      change Offset.finite (2*(n/2)+1) = Offset.finite n
      congr 1
      omega

def candidates (k : ℕ) : List Code :=
  .limit :: (List.range (k+1)).flatMap (fun n =>
    [.normal n false,.normal n true,.actualM n,.incomplete n])

def recognize (P : Pat) : Option Code :=
  (candidates P.length).find? (fun x => decide (x.pattern=P))

def comparePatterns (P Q : Pat) : Option Ordering := do
  let x ← recognize P
  let y ← recognize Q
  pure (x.offset.compare y.offset)

private theorem pattern_size (x : Code) : x.bound≤x.pattern.length := by
  cases x with
  | normal n flag =>
    cases flag <;> simp [Code.pattern,Code.bound,closed_len] <;> omega
  | actualM n => simp [Code.pattern,Code.bound,seed,opened_len]; omega
  | incomplete n => simp [Code.pattern,Code.bound,opened_len]; omega
  | limit => simp [Code.bound]

private theorem mem_candidates (x : Code) {i : ℕ} (le : x.bound ≤ i) : x∈candidates i := by
  cases x with
  | limit => simp [candidates]
  | normal n b =>
    have fit : n < i+1 := by change n ≤ i at le; omega
    cases b <;> exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr fit,by simp⟩)
  | actualM n =>
    have fit : n < i+1 := by change n ≤ i at le; omega
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr fit,by simp⟩)
  | incomplete n =>
    have fit : n < i+1 := by change n ≤ i at le; omega
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr fit,by simp⟩)

theorem recognize_complete (x : Code) : ∃ y, recognize x.pattern=some y := by
  cases h : recognize x.pattern with
  | some y => exact ⟨y,rfl⟩
  | none =>
    unfold recognize at h
    have no := List.find?_eq_none.mp h
    have bad := no x (mem_candidates x (pattern_size x))
    simp at bad

theorem recognize_sound {P : Pat} {x : Code} (h : recognize P=some x) : x.pattern=P := by
  unfold recognize at h
  have ok := List.find?_some (p := fun u : Code => decide (u.pattern=P)) h
  exact of_decide_eq_true ok

theorem compare_sound {P Q : Pat} {o : Ordering} (h : comparePatterns P Q=some o) :
    ∃ α β : Ordinal.{0}, HasRankRaw P α ∧ HasRankRaw Q β ∧
      (o = .lt ↔ α<β) ∧ (o = .eq ↔ α=β) ∧ (o = .gt ↔ β<α) := by
  unfold comparePatterns at h
  cases ep : recognize P with
  | none => simp [ep] at h
  | some x =>
    cases eq : recognize Q with
    | none => simp [ep,eq] at h
    | some y =>
      simp [ep,eq] at h
      subst o
      obtain ⟨γ,γr⟩ := context_rank
      refine ⟨γ+x.offset.ordinal,γ+y.offset.ordinal,?_,?_,?_,?_,?_⟩
      · exact recognize_sound ep ▸ x.rank γr
      · exact recognize_sound eq ▸ y.rank γr
      · exact (Offset.compare_lt ..).trans (add_lt_add_iff_left (a := γ)).symm
      · exact (Offset.compare_eq ..).trans
          ⟨fun e => congrArg (γ+·) e, fun e => add_left_cancel e⟩
      · rw [add_lt_add_iff_left]
        have lt := Offset.compare_lt x.offset y.offset
        have eq := Offset.compare_eq x.offset y.offset
        cases ord : x.offset.compare y.offset with
        | lt => exact iff_of_false (by decide) (not_lt_of_ge (lt.mp ord).le)
        | eq => exact iff_of_false (by decide) (by rw [eq.mp ord]; exact lt_irrefl _)
        | gt =>
          refine iff_of_true rfl ?_
          rcases lt_trichotomy x.offset.ordinal y.offset.ordinal with h | h | h
          · exact False.elim (by have contra := lt.mpr h; rw [ord] at contra; contradiction)
          · exact False.elim (by have contra := eq.mpr h; rw [ord] at contra; contradiction)
          · exact h

theorem compare_complete (x y : Code) : ∃ o, comparePatterns x.pattern y.pattern=some o := by
  obtain ⟨u,eu⟩ := recognize_complete x
  obtain ⟨v,ev⟩ := recognize_complete y
  exact ⟨u.offset.compare v.offset,by simp [comparePatterns,eu,ev]⟩

/-- The algorithm is defined on exactly the advertised literal fragment. -/
theorem compare_defined_iff (P Q : Pat) :
    (∃ o, comparePatterns P Q = some o) ↔
      (∃ x : Code, x.pattern = P) ∧ (∃ y : Code, y.pattern = Q) := by
  constructor
  · rintro ⟨o,h⟩
    unfold comparePatterns at h
    cases ep : recognize P with
    | none => simp [ep] at h
    | some x =>
      cases eq : recognize Q with
      | none => simp [ep,eq] at h
      | some y => exact ⟨⟨x,recognize_sound ep⟩,⟨y,recognize_sound eq⟩⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact compare_complete x y

-- Execute the comparator on exact rows, not just abstract codes.
example : comparePatterns (Code.incomplete 1).pattern limitSeed = some .eq := by decide
example : comparePatterns (Code.actualM 3).pattern limitSeed = some .lt := by decide
example : comparePatterns limitSeed (Code.normal 3 true).pattern = some .gt := by decide
example : comparePatterns [] limitSeed = none := by decide

end LogicUnity.CrossRepo.RawCompletionStripCompare

#print axioms LogicUnity.CrossRepo.RawCompletionStripCompare.offset_surjective
#print axioms LogicUnity.CrossRepo.RawCompletionStripCompare.Code.rank
#print axioms LogicUnity.CrossRepo.RawCompletionStripCompare.compare_sound
#print axioms LogicUnity.CrossRepo.RawCompletionStripCompare.compare_complete
#print axioms LogicUnity.CrossRepo.RawCompletionStripCompare.compare_defined_iff
