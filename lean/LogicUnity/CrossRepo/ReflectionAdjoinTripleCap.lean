
import LogicUnity.CrossRepo.ReflectionPointedTriplePump

/-! The first shared head in the actual native recursion. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinTripleCap

open Ordinal Order TaggedSumGame VaryingSumGame AllFiniteScales
open PumpConcatenation (refl_game)
open PoweredCuts (symmIso)
open TripleLimitSource (triple limit_lt_triple)
open PointedTriplePump (retained_game)
open PureTailChart (pushCap pushCap_old pushCap_top)
open AdjoinNativeCap (Fib FibRows eval eval_inj eval_surj eval_order)
abbrev O := Ordinal.{0}

theorem below_of_row {c : O} (ex : ∀ z<c, ExceptionalScaleCore.Exact z)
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
    exact (ExceptionalScaleCore.no_one (fun u uz => ex u (uz.trans_le z.prop)) _ last f).elim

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

theorem rows_eval {c : O} (ex : ∀ z<c, ExceptionalScaleCore.Exact z)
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

noncomputable def capIso (c : O) (ex : ∀ z<c, ExceptionalScaleCore.Exact z) :
    RowIso (rows (FibRows c)) (view Fact c true) :=
  ⟨Equiv.ofBijective (eval c) ⟨eval_inj c,eval_surj c⟩,eval_order c,rows_eval ex⟩

theorem capped_game (d n : ℕ) (a : Fin n → Point limit) :
    Game (view Fact limit true) (view Fact triple true) d a (pushCap limit_lt_triple ∘ a) := by
  classical
  let L := capIso limit (fun _ zc => PostInfiniteUniform.exact_below_triple (zc.trans limit_lt_triple))
  let R := capIso triple (fun _ zc => PostInfiniteUniform.exact_below_triple zc)
  let p : Fin n → Set.Iio limit := fun i =>
    if h : (a i).val<limit then ⟨(a i).val,h⟩ else ⟨0,PostLimitUniform.limit_isLimit.pos⟩
  let sz : Fin 2 → ℕ := Fin.cases n (fun _ => 1)
  let lft : ∀ i, Fin (sz i) → Fib limit i := by
    intro i; refine Fin.cases p ?_ i
    intro j k; exact PUnit.unit
  let rgt : ∀ i, Fin (sz i) → Fib triple i := by
    intro i; refine Fin.cases (PointedTriplePump.insert ∘ p) ?_ i
    intro j k; exact PUnit.unit
  have games : ∀ i, Game (FibRows limit i) (FibRows triple i) d (lft i) (rgt i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact retained_game d n p
    · exact refl_game _ d _
  have hist : Hist (R:=FibRows limit) (S:=FibRows triple) d n
      (L.equiv.symm ∘ a) (R.equiv.symm ∘ (pushCap limit_lt_triple ∘ a)) := by
    refine ⟨sz,lft,rgt,games,?_⟩
    intro j i eq
    rcases lt_or_eq_of_le (show (a j).val≤limit from (a j).prop) with lt|cap
    · have pl : p j=⟨(a j).val,lt⟩ := by simp [p,lt]
      have el : L.equiv.symm (a j)=Pos.mk 0 (p j) := by
        apply L.equiv.injective
        rw [Equiv.apply_symm_apply,pl]
        rfl
      have er : R.equiv.symm (pushCap limit_lt_triple (a j))=Pos.mk 0 (PointedTriplePump.insert (p j)) := by
        apply R.equiv.injective
        rw [Equiv.apply_symm_apply,pl,pushCap_old limit_lt_triple _ lt]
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
      have er : R.equiv.symm (pushCap limit_lt_triple (a j))=Pos.mk 1 PUnit.unit := by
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


noncomputable def firstRepeatedHeadCapMap : Map Fact limit triple true :=
  elementaryOfGames (view Fact limit true) (view Fact triple true)
    (pushCap limit_lt_triple) capped_game

theorem first_repeated_cap_shift : TripleLimitSource.CapShift :=
  ⟨firstRepeatedHeadCapMap,rfl⟩

theorem first_repeated_head : Fact [limit,limit+1,triple] 2 :=
  TripleLimitSource.wave_iff.mpr first_repeated_cap_shift

theorem exact_first_triple_limit {xs : List O} {l : ℕ} (last : xs.getLast?=some triple) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧ xs.head?=some limit :=
  (TripleLimitSource.exact_at_triple last).trans
    ⟨fun ⟨a,b,c,d,_⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d,first_repeated_cap_shift⟩⟩

theorem no_old_source_past_repetition {e c : O} {high : Bool} (tc : triple<c)
    (g : Map Fact e c high) : triple<e :=
  TripleLimitSource.source_after_triple tc first_repeated_cap_shift g

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinTripleCap

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinTripleCap.first_repeated_head
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AdjoinTripleCap.no_old_source_past_repetition
