import LogicUnity.CrossRepo.ReflectionPumpDouble

/-! Keep every old point named while comparing the two open cuts. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PointedPump

open Ordinal Order TaggedSumGame VaryingSumGame
open AllFiniteScales PoweredCuts SignedIntervalSums NativeOpenTranslation PumpConcatenation PumpDouble
open FirstDoubleLimit (target source_lt)
open PostLimitUniform (exact_below_double)
open LimitTailShift (cut cut_lt add_limit cut_cofinal no_cross_cut pair_shift)
abbrev O := Ordinal.{0}

def insert (x : Set.Iio limit) : Set.Iio target := ⟨x.val,x.prop.trans source_lt⟩
def splitLo (s : O) (i : Fin 2) : O := if i=0 then 0 else s
def splitHi (s c : O) (i : Fin 2) : O := if i=0 then s else c

noncomputable def splitPartition {s c : O} (sc : s≤c)
    (nc : ∀ {a b}, a<s → PairAtSomeScale a b → b<s) : Partition (Fin 2) c where
  lo := splitLo s
  hi := splitHi s c
  upper := by intro i; fin_cases i <;> simp_all [splitHi]
  separated := by intro i j lj; fin_cases i <;> fin_cases j <;> simp_all [splitHi,splitLo]
  covers := by
    intro z zc
    by_cases lt : z<s
    · exact ⟨0,by simp [splitLo],by simpa [splitHi] using lt⟩
    · exact ⟨1,by simpa [splitLo] using le_of_not_gt lt,by simpa [splitHi] using zc⟩
  no_cross := by
    intro i a b lt pair
    fin_cases i
    · simp [splitLo] at lt
    · exact nc lt pair

noncomputable def left (h : ℕ) : Partition (Fin 2) limit :=
  splitPartition (cut_lt h).le (fun al q => no_cross_cut al q)

noncomputable def right (h : ℕ) : Partition (Fin 2) target :=
  splitPartition ((cut_lt h).trans source_lt).le (fun al q => no_cross_cut al q)

noncomputable def tailLeft (h : ℕ) : RowIso (OpenRows limit) (FiberRows (left h) 1) := by
  let e := shiftedChart (d:=cut h) (u:=limit)
    (fun _ zc _ _ l => exact_below_limit zc l)
    (fun _ _ zc _ _ l => exact_below_limit (by rwa [add_limit] at zc) l)
    (pair_shift h)
  change RowIso (OpenRows limit) (IntervalRows (cut h) limit)
  exact Eq.mp (congrArg (fun z => RowIso (OpenRows limit) (IntervalRows (cut h) z)) (add_limit h)) e

theorem add_target (h : ℕ) : cut h+target=target := by
  unfold target
  rw [←add_assoc,add_limit]

noncomputable def tailRight (h : ℕ) : RowIso (OpenRows target) (FiberRows (right h) 1) := by
  let e := shiftedChart (d:=cut h) (u:=target)
    (fun _ zc => exact_below_double zc)
    (fun _ _ zc => exact_below_double (by rwa [add_target] at zc))
    (pair_shift h)
  change RowIso (OpenRows target) (IntervalRows (cut h) target)
  exact Eq.mp (congrArg (fun z => RowIso (OpenRows target) (IntervalRows (cut h) z)) (add_target h)) e

theorem retained_game (d n : ℕ) (a : Fin n → Set.Iio limit) :
    Game (OpenRows limit) (OpenRows target) d a (insert ∘ a) := by
  let ap : Fin n → Point limit := fun i => ⟨(a i).val,(show (a i).val≤limit from (a i).prop.le)⟩
  obtain ⟨q,ql,qb⟩ := FirstLongWave.pin_bound PostLimitUniform.limit_isLimit.pos n ap
  obtain ⟨h,qh⟩ := LimitTailShift.cut_cofinal ql
  have old (i : Fin n) : (a i).val<cut h := by
    have hi := (qb i).resolve_right (ne_of_lt (a i).prop)
    exact hi.trans_lt qh
  let L := partitionIso (left h) (fun _ zc _ _ l => exact_below_limit zc l)
  let R := partitionIso (right h) (fun _ zc => exact_below_double zc)
  let p : Fin n → Fiber (left h) 0 := fun i => ⟨(a i).val,zero_le,old i⟩
  let q : Fin n → Fiber (right h) 0 := p
  have la : L.equiv.symm ∘ a = fun i => Pos.mk 0 (p i) := by
    funext i
    apply L.equiv.injective
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  have rb : R.equiv.symm ∘ (insert ∘ a) = fun i => Pos.mk 0 (q i) := by
    funext i
    apply R.equiv.injective
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  let sz : Fin 2 → ℕ := Fin.cases n (fun _ => 0)
  let lft : ∀ i, Fin (sz i) → Fiber (left h) i := by
    intro i
    refine Fin.cases p ?_ i
    intro j k; exact Fin.elim0 k
  let rgt : ∀ i, Fin (sz i) → Fiber (right h) i := by
    intro i
    refine Fin.cases q ?_ i
    intro j k; exact Fin.elim0 k
  have game : ∀ i, Game (FiberRows (left h) i) (FiberRows (right h) i) d (lft i) (rgt i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact refl_game _ d p
    · have eq : j=0 := Subsingleton.elim _ _
      subst j
      exact unpointed_transport (tailLeft h) (tailRight h) (double_game d)
  have hist : Hist (R:=FiberRows (left h)) (S:=FiberRows (right h)) d n
      (fun i => Pos.mk 0 (p i)) (fun i => Pos.mk 0 (q i)) := by
    refine ⟨sz,lft,rgt,game,?_⟩
    intro j i eq
    change (0:Fin 2)=i at eq
    subst i
    exact ⟨j,rfl,rfl⟩
  apply game_pullback (symmIso L) (symmIso R)
  change Game (rows (FiberRows (left h))) (rows (FiberRows (right h))) d
    (L.equiv.symm ∘ a) (R.equiv.symm ∘ (insert ∘ a))
  rw [la,rb]
  exact hist.game

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PointedPump

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PointedPump.retained_game
