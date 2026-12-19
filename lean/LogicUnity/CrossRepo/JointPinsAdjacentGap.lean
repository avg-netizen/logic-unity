import LogicUnity.CrossRepo.JointPinsAdjacentFull

/-!
# What separates the Qi bound from the first unrestricted stage

On every sufficiently large finite moving chart below a strict gap,
one of the tests with a single head move and a nonempty fixed
interior tail must fail. They are also sufficient for separation.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


structure FreeChart (m : ℕ) (x : ℕ → Ω) : Prop where
  inc : ∀ i j, i < j → j ≤ m → x i < x j
  row : ∀ (n : ℕ) (I J : ℕ → ℕ),
    (∀ i j, i < j → j ≤ n → I i < I j) →
    (∀ i j, i < j → j ≤ n → J i < J j) →
    (∀ i ≤ n, I i ≤ J i) → NoReturn n I J → J n ≤ m → E n (x ∘ I) (x ∘ J)

def TailTest (m : ℕ) (x : ℕ → Ω) (i : ℕ) :=
  E (m-(i+1)) (nextHead x i (fun j => i+1+j)) (fun j => x (i+1+j))

theorem MovingChart.free (h : MovingChart (2*m+1) x) :
    FreeChart m (fun i => x (2*i)) := by
  exact ⟨fun _ _ l b => h.inc _ _ (by omega) (by omega),
    fun _ _ _ => h.allow⟩

theorem Adjacent.free (h : Adjacent m x) : FreeChart m x :=
  ⟨h.inc,fun _ _ _ v w t _ b => h.row v w t b⟩

theorem FreeChart.upgrade (h : FreeChart m x) (t : ∀ i, i+3 ≤ m → TailTest m x i) :
    Adjacent m x := by
  refine ⟨h.inc,?_⟩
  intro i s
  by_cases r : i+3 ≤ m
  · exact t i r
  let I (j : ℕ) := if j = 0 then i else i+1+j
  let J (j : ℕ) := i+1+j
  have z : E (m-(i+1)) (x ∘ I) (x ∘ J) := by
    apply h.row
    · intro j k a _
      unfold I
      split_ifs <;> omega
    · intro j k a _
      unfold J
      omega
    · intro j _
      unfold I J
      split <;> omega
    · intro j k a b
      omega
    unfold J
    omega
  exact z.congr (fun j _ => by cases j <;> rfl) (fun _ _ => rfl)

include u in
theorem free_below (h : Enough (qiTests Ω) a) (m : ℕ) :
    ∃ x, FreeChart m x ∧ x m < a := by
  obtain ⟨x,v,t⟩ := moving_below u h (2*m+1)
  exact ⟨_,v.free,t _ (by omega)⟩

include u in
theorem stage_iff_adjacent : S ≤ a ↔ ∀ m, ∃ x, Adjacent m x ∧ x m < a := by
  constructor
  · intro v m
    obtain ⟨x,d,r⟩ := (least_adjacent u m).1
    exact ⟨_,d,r.trans_lt ((leastTop_lt_stageOne hreg (fullLeastTop_spec u _)).trans_le v)⟩
  intro e
  by_contra! l
  obtain ⟨t,_,⟨k,D,h⟩,b,_,_⟩ := limitOfTops_stageOne hreg a l
  obtain ⟨x,v,r⟩ := e k
  exact r.not_ge (b.trans ((leastTop_le_fullLeastTop u h).trans
    ((least_adjacent u _).2 ⟨x,v,rfl⟩)))

include u in
theorem gap_iff_tail (h : First (qiTests Ω) a) :
    a < S ↔ ∃ m, 3 ≤ m ∧ ∀ k ≥ m, (∃ x, FreeChart k x ∧ x k < a) ∧
      ∀ x, FreeChart k x → x k < a → ∃ i, i+3 ≤ k ∧ ¬TailTest k x i := by
  constructor
  · intro v
    have b := mt (stage_iff_adjacent hreg u (a:=a)).mpr v.not_ge
    push Not at b
    obtain ⟨m,e⟩ := b
    refine ⟨m+3,by omega,fun k t => ⟨free_below u h.1 k,?_⟩⟩
    intro x w r
    by_contra! d
    have q := w.upgrade d
    obtain ⟨y,g,z⟩ := (least_adjacent u m).1
    have l := e y g
    rw [z] at l
    exact r.not_ge (l.trans ((fullLeastTop_strictMono u (show m < k by omega)).le.trans
      ((least_adjacent u _).2 ⟨x,q,rfl⟩)))
  rintro ⟨m,_,b⟩
  by_contra! d
  obtain ⟨x,q,w⟩ := (stage_iff_adjacent hreg u).mp d m
  obtain ⟨i,y,z⟩ := (b m le_rfl).2 x q.free w
  exact z (q.step i (by omega))


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.MovingChart.free
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Adjacent.free
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FreeChart.upgrade
#print axioms LogicUnity.CrossRepo.JointPinsRoom.free_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.stage_iff_adjacent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_iff_tail
