import LogicUnity.CrossRepo.JointPinsCardinalRecursion

/-!
# Direct evaluation of an omitted slot

The image of each retained coordinate is prescribed. The omitted
slot may be filled with an arbitrary value between the first two
prescribed images. A common bound on the tests is the obstruction
for that particular gap.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Direct
variable {n : ℕ} {y : IterUlt M} {ι : Type u}

theorem right (n : ℕ) : StrictMono (fun i => i+n) := fun _ _ h => Nat.add_lt_add_right h _

def advance (M : NormalMeasure Ω) (n : ℕ) := shift M _ (right n)

theorem two (M : NormalMeasure Ω) (z : IterUlt M) :
    advance M 2 z = kShift M (up M z) := by
  rw [k_up_first_square,up,←shift_comp]
  rfl

def axis (n : ℕ) (y : I) : ℕ → I
  | 0 => s n
  | 1 => y
  | i+2 => s (i+1+n)

theorem increasing (l : s n < y) (u : y < s (n+1)) : StrictMono (axis n y) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|i)
  · exact l
  · simpa only [axis,add_comm 1 n] using u
  exact seed_strictMono M (Nat.add_lt_add_right (Nat.lt_succ_self (i+1)) n)

noncomputable def place (n : ℕ) (y : I) := Full.Thin.fill (axis n y) id

theorem at_slot (n : ℕ) (y : I) (t : ℕ → Ω) (i : ℕ) :
    place n y t i = val (axis n y i) t := by
  unfold place Full.Thin.fill Full.Thin.read
  split <;> rfl

theorem at_old (n : ℕ) (y : I) (i : ℕ) :
    AE M {t | (place n y t ∘ skipSecond) i = t (i+n)} := by
  have e : axis n y (skipSecond i) = s (i+n) := by
    cases i with
    | zero => simp [axis,skipSecond]
    | succ => rfl
  simpa only [Function.comp_apply,at_slot,e] using (val_seed (M:=M) (i+n))

theorem along (n : ℕ) (y z : I)
    (w : AE M {t | val (kShift M z) (place n y t) = val z (place n y t ∘ skipSecond)}) :
    AE M {t | val (advance M n z) t = val (kShift M z) (place n y t)} := by
  have b := Full.Thin.ae_first (rep z).arity
    (fun i => {t | (place n y t ∘ skipSecond) i = t (i+n)}) (M:=M) (fun i _ => at_old _ _ i)
  refine ((w.inter b).inter (val_shift (right n) z)).mono ?_
  rintro t ⟨⟨a,h⟩,q⟩
  exact (Eq.trans q (Eq.symm (val_congr z h))).trans (Eq.symm a)

theorem pull (b : #ι < gapSize M n) (T : ι → Set (ℕ → Ω)) (h : ∀ i, AE M (T i)) :
    ∃ y : I, s n < y ∧ y < s (n+1) ∧ ∀ i, AE M {t | place n y t ∈ T i} := by
  choose H u N v using fun i => large_box (h i)
  obtain ⟨y,l,w,d⟩ := hits_small M (mk_range_le.trans_lt b) (A:=Set.range H)
    (by rintro _ ⟨i,rfl⟩;exact u i)
  refine ⟨y,l,w,fun i => ?_⟩
  have r (j : ℕ) : MemLift M (H i) (axis n y j) := by
    rcases j with _|_|j
    · exact (memLift_seed M (H i) n).mpr (u i)
    · exact d _ (Set.mem_range_self i)
    exact (memLift_seed _ _ _).mpr (u i)
  have g := Full.Thin.ae_first (N i) (fun j => {t | place n y t j ∈ H i}) (M:=M)
    (fun j _ => by simpa only [at_slot] using lift_ae.mp (r j))
  exact (g.inter (Full.Thin.sorted (increasing l w) strictMono_id (N i))).mono
    fun _ q => v i _ q.1 q.2

theorem pull_iff {c : Cardinal.{u}} :
    c < gapSize M n ↔ ∀ (ι : Type u), #ι ≤ c → ∀ (T : ι → Set (ℕ → Ω)),
      (∀ i, AE M (T i)) → ∃ y : I, s n < y ∧ y < s (n+1) ∧
        ∀ i, AE M {t | place n y t ∈ T i} := by
  refine ⟨fun m _ b => pull (b.trans_lt m),fun h => lt_of_not_ge fun l => ?_⟩
  obtain ⟨A,e,u,q⟩ := (gap_least M n).1
  let T (i : A) := {t : ℕ → Ω | t 1 ∈ i.val}
  have v (i : A) : AE M (T i) := by
    refine ((Full.Thin.ae_coord (u _ i.property) 1).inter (val_seed 1)).mono ?_
    rintro t ⟨a,b⟩
    exact (congrArg (· ∈ i.val) b).mp a
  obtain ⟨y,b,p,t⟩ := h A (e.trans_le l) T v
  refine q ⟨y,b,p,fun S a => lift_ae.mpr ?_⟩
  exact (t ⟨S,a⟩).mono fun w f => (congrArg (· ∈ S) (at_slot n y w 1)).mp f

end Direct

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.pull_iff
