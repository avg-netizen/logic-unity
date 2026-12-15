import LogicUnity.CrossRepo.ReflectionPointedPump

/-! Adjoin the masked last point as a singleton summand. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinNativeCap

open Ordinal Order TaggedSumGame VaryingSumGame
open AllFiniteScales PoweredCuts PumpConcatenation
open FirstDoubleLimit (target source_lt)
open PointedPump (retained_game)
open PureTailChart (pushCap pushCap_old pushCap_top)
abbrev O := Ordinal.{0}

def Fib (c : O) (i : Fin 2) : Type 1 := Fin.cases (Set.Iio c) (fun _ => PUnit) i

instance (c : O) (i : Fin 2) : LT (Fib c i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact inferInstanceAs (LT (Set.Iio c))
  · exact ⟨fun _ _ => False⟩

def FibRows (c : O) (i : Fin 2) : List (Fib c i) → ℕ → Prop :=
  Fin.cases (OpenRows c) (fun _ => emptyRows PUnit) i

def evalFib (c : O) (i : Fin 2) : Fib c i → Point c :=
  Fin.cases (fun x : Set.Iio c => ⟨x.val,(show x.val≤c from x.prop.le)⟩)
    (fun _ _ => ⟨c,show c≤c from le_rfl⟩) i

def eval (c : O) (x : Pos (Fib c)) : Point c := evalFib c x.idx x.val

theorem below_of_row {c : O} (ex : ∀ z<c, UnboundedScaleCore.Exact z)
    {xs : List (Point c)} {l : ℕ} (f : view Fact c true xs l) :
    ∀ x∈xs, x.val<c := by
  rcases f with ⟨_,all|⟨_,rfl⟩⟩
  · exact all
  rename_i f
  cases xs with
  | nil => simp
  | cons a as =>
    obtain ⟨z,zl⟩ : ∃ z, (a::as).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
    have last : ((a::as).map Subtype.val).getLast?=some z.val := by
      rw [List.getLast?_map,zl]; rfl
    exact (UnboundedScaleCore.no_one (fun u uz => ex u (uz.trans_le z.prop)) _ last f).elim

theorem eval_order (c : O) (x y : Pos (Fib c)) : x<y ↔ eval c x<eval c y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  fin_cases i <;> fin_cases j
  · change Pos.mk (0:Fin 2) x < Pos.mk (0:Fin 2) y ↔ x.val<y.val
    simp [mk_lt]
    rfl
  · exact iff_of_true (Or.inl (show (0:Fin 2)<1 by decide)) x.prop
  · exact iff_of_false (fun g => g.elim (show ¬ (1:Fin 2)<0 by decide)
      (fun ⟨eq,_⟩ => (by decide : (1:Fin 2)≠0) eq)) (not_lt_of_ge y.prop.le)
  · exact iff_of_false (fun g => g.elim (show ¬ (1:Fin 2)<1 by decide) (fun ⟨_,d⟩ => d)) (lt_irrefl _)

theorem eval_inj (c : O) : Function.Injective (eval c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  fin_cases i <;> fin_cases j
  · exact (mk_inj _ _).mpr (Subtype.ext (congrArg (fun z : Point c => z.val) eq))
  · exact ((ne_of_lt x.prop) (congrArg (fun z : Point c => z.val) eq)).elim
  · exact ((ne_of_gt y.prop) (congrArg (fun z : Point c => z.val) eq)).elim
  · exact (mk_inj _ _).mpr (Subsingleton.elim (_ : PUnit) _)

theorem eval_surj (c : O) : Function.Surjective (eval c) := by
  intro x
  rcases lt_or_eq_of_le (show x.val≤c from x.prop) with lt|eq
  · exact ⟨⟨0,⟨x.val,lt⟩⟩,rfl⟩
  · exact ⟨⟨1,PUnit.unit⟩,Subtype.ext eq.symm⟩

private theorem list_zero {U : Fin 2 → Type*} (xs : List (Pos U)) (idx : ∀ x∈xs, x.idx=0) :
    ∃ ys : List (U 0), xs=ys.map (Pos.mk 0) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,e⟩ := ih (fun y hy => idx y (List.mem_cons_of_mem _ hy))
    obtain ⟨i,a⟩ := x
    have iz : i=0 := idx ⟨i,a⟩ (by simp)
    subst i
    exact ⟨a::ys,by rw [List.map_cons,←e]⟩

theorem rows_eval {c : O} (ex : ∀ z<c, UnboundedScaleCore.Exact z)
    (xs : List (Pos (Fib c))) (l : ℕ) :
    rows (FibRows c) xs l ↔ view Fact c true (xs.map (eval c)) l := by
  constructor
  · rintro ⟨i,ys,rfl,hr⟩
    fin_cases i
    · refine ⟨?_,Or.inl ?_⟩
      · rw [List.map_map,List.map_map]
        exact hr
      · intro x xm
        rw [List.map_map] at xm
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp xm
        exact y.prop
    · exact hr.elim
  · intro f
    have all := below_of_row ex f
    have idx : ∀ x∈xs, x.idx=0 := by
      intro x xm
      have lt := all (eval c x) (List.mem_map.mpr ⟨x,xm,rfl⟩)
      obtain ⟨i,x⟩ := x
      fin_cases i
      · rfl
      · exact ((lt_irrefl c) lt).elim
    obtain ⟨ys,eq⟩ := list_zero xs idx
    refine ⟨0,ys,eq,?_⟩
    have fact := f.1
    rw [eq,List.map_map,List.map_map] at fact
    exact fact

noncomputable def capIso (c : O) (ex : ∀ z<c, UnboundedScaleCore.Exact z) :
    RowIso (rows (FibRows c)) (view Fact c true) :=
  ⟨Equiv.ofBijective (eval c) ⟨eval_inj c,eval_surj c⟩,eval_order c,rows_eval ex⟩

theorem capped_game (d n : ℕ) (a : Fin n → Point limit) :
    Game (view Fact limit true) (view Fact target true) d a (pushCap source_lt ∘ a) := by
  classical
  let L := capIso limit (fun _ zc _ _ l => exact_below_limit zc l)
  let R := capIso target (fun _ zc => PostLimitUniform.exact_below_double zc)
  let p : Fin n → Set.Iio limit := fun i =>
    if h : (a i).val<limit then ⟨(a i).val,h⟩ else ⟨0,PostLimitUniform.limit_isLimit.pos⟩
  let sz : Fin 2 → ℕ := Fin.cases n (fun _ => 1)
  let lft : ∀ i, Fin (sz i) → Fib limit i := by
    intro i; refine Fin.cases p ?_ i
    intro j k; exact PUnit.unit
  let rgt : ∀ i, Fin (sz i) → Fib target i := by
    intro i; refine Fin.cases (PointedPump.insert ∘ p) ?_ i
    intro j k; exact PUnit.unit
  have games : ∀ i, Game (FibRows limit i) (FibRows target i) d (lft i) (rgt i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact retained_game d n p
    · exact refl_game _ d _
  have hist : Hist (R:=FibRows limit) (S:=FibRows target) d n
      (L.equiv.symm ∘ a) (R.equiv.symm ∘ (pushCap source_lt ∘ a)) := by
    refine ⟨sz,lft,rgt,games,?_⟩
    intro j i eq
    rcases lt_or_eq_of_le (show (a j).val≤limit from (a j).prop) with lt|cap
    · have pl : p j=⟨(a j).val,lt⟩ := by simp [p,lt]
      have el : L.equiv.symm (a j)=Pos.mk 0 (p j) := by
        apply L.equiv.injective
        rw [Equiv.apply_symm_apply,pl]
        rfl
      have er : R.equiv.symm (pushCap source_lt (a j))=Pos.mk 0 (PointedPump.insert (p j)) := by
        apply R.equiv.injective
        rw [Equiv.apply_symm_apply,pl,pushCap_old source_lt _ lt]
        rfl
      change (L.equiv.symm (a j)).idx=i at eq
      rw [el] at eq
      change (0:Fin 2)=i at eq
      subst i
      exact ⟨j,el,er⟩
    · have aa : a j=(⟨limit,show limit≤limit from le_rfl⟩ : Point limit) := Subtype.ext cap
      have el : L.equiv.symm (a j)=Pos.mk 1 PUnit.unit := by
        rw [aa]
        apply L.equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      have er : R.equiv.symm (pushCap source_lt (a j))=Pos.mk 1 PUnit.unit := by
        rw [aa,pushCap_top]
        apply R.equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      change (L.equiv.symm (a j)).idx=i at eq
      rw [el] at eq
      change (1:Fin 2)=i at eq
      subst i
      exact ⟨⟨0,by change 0 < 1; omega⟩,el,er⟩
  exact game_pullback (symmIso L) (symmIso R) hist.game

noncomputable def firstInfiniteCapMap : Map Fact limit target true :=
  elementaryOfGames (view Fact limit true) (view Fact target true)
    (pushCap source_lt) capped_game

theorem first_infinite_cap_shift : FirstDoubleLimit.CapShift :=
  ⟨firstInfiniteCapMap,rfl⟩

theorem first_infinite_wave : Fact [limit,limit+1,target] 2 :=
  FirstDoubleLimit.wave_iff.mpr first_infinite_cap_shift

theorem exact_first_double_limit {xs : List O} {l : ℕ} (last : xs.getLast?=some target) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧ xs.head?=some limit :=
  (FirstDoubleLimit.exact_at_target last).trans
    ⟨fun ⟨a,b,c,d,_⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d,first_infinite_cap_shift⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinNativeCap

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinNativeCap.first_infinite_wave
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinNativeCap.exact_first_double_limit
