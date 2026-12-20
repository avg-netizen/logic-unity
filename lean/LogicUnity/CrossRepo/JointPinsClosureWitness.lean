import LogicUnity.CrossRepo.JointPinsClosurePositions

/-!
# A single moving row witnesses the terminal losses

There are only finitely many relevant initial lists on one finite
support. A row that never loses after adding a finite test cannot be
responsible for a failure on a larger test above the same lower bound.
Taking the union of tests and a common bound isolates a single pair
of lists that still loses for arbitrarily large finite tests.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω} {f : Ω → Ω}

theorem finite_rows (A : Finset Ω) (j : A.Nonempty) :
    ∃ (k : ℕ) (L R : RowReq (k+1) → ℕ → Ω),
      ∀ n (x y : ℕ → Ω), E n x y → On A n x y →
        ∃ r : RowReq (k+1), r.1.1 = n ∧
          (∀ i ≤ n, L r i = x i) ∧ ∀ i ≤ n, R r i = y i := by
  classical
  obtain ⟨k,w,_,s,_⟩ := diagram j
  let L (r : RowReq (k+1)) := padIdx w (w 0) r.2.1
  let R (r : RowReq (k+1)) := padIdx w (w 0) r.2.2
  have ind (p) (m : p ∈ A) : ∃ i, w i = p := by
    change p ∈ Set.range w
    rwa [s]
  refine ⟨k,L,R,?_⟩
  intro n x y e v
  choose I ei using fun i : Fin (n+1) => ind _ (v i.val (Nat.le_of_lt_succ i.isLt)).1
  choose J ej using fun i : Fin (n+1) => ind _ (v i.val (Nat.le_of_lt_succ i.isLt)).2
  have si : StrictMono (w ∘ I) := by
    intro i j b
    rw [Function.comp_apply,Function.comp_apply,ei,ei]
    exact e.shape.left _ _ b (Nat.le_of_lt_succ j.isLt)
  have ni : Function.Injective I := fun _ _ g => si.injective (congrArg w g)
  have sn : n < k+1 := by simpa using Fintype.card_le_of_injective I ni
  let r : RowReq (k+1) := ⟨⟨n,sn⟩,I,J⟩
  refine ⟨r,rfl,?_,?_⟩
  · intro i h
    simp only [L,r,padIdx,dif_pos (Nat.lt_succ_of_le h)]
    exact ei ⟨i,_⟩
  intro i h
  simp only [R,r,padIdx,dif_pos (Nat.lt_succ_of_le h)]
  exact ej ⟨i,_⟩

def LossAt (a p : Ω) (F : Finset Ω) (n : ℕ) (x y : ℕ → Ω) : Prop :=
  Fits a F n x y ∧ (∃ i < n, p ≤ y i) ∧
    ∀ G : Finset Ω, ∀ b < a, ∃ f, PosCopy a p (insert a (F ∪ G)) f ∧
      b < f a ∧ f a < a ∧ ¬ Restored a n x y f

theorem transfer_fit {X Y : ℕ → Ω} (e : Fits a F n x y)
    (u : ∀ i ≤ n, X i = x i) (v : ∀ i ≤ n, Y i = y i) :
    Fits a F n X Y := by
  obtain ⟨E,j,k,h,i,b,d⟩ := e
  refine ⟨E.congr (fun _ j => (u _ j).symm) (fun _ j => (v _ j).symm),
    (u _ le_rfl).trans j,(v _ le_rfl).trans k,?_,i,b,?_⟩
  · intro z w
    rw [u _ w.le,v _ w.le]; exact h _ w
  rw [u _ b.le,v _ b.le]; exact d

theorem transfer_restored {X Y : ℕ → Ω} (e : Restored a n X Y f)
    (u : ∀ i ≤ n, X i = x i) (v : ∀ i ≤ n, Y i = y i) : Restored a n x y f := by
  refine E.congr e ?_ ?_
  · intro i r
    rcases r.eq_or_lt with rfl|r
    · simp
    simp [r.ne,u _ r.le]
  intro i r
  rcases r.eq_or_lt with rfl|r
  · simp
  simp [r.ne,v _ r.le]

theorem one_loss (gap : S < C) (D : Separate S) :
    ∃ (F : Finset Ω) (n : ℕ) (x y : ℕ → Ω),
      (∀ z ∈ F, z < S) ∧ LossAt S (leastFailParam hreg gap) F n x y := by
  classical
  let p := leastFailParam hreg gap
  obtain ⟨F,l,h⟩ := loss_positions hreg gap D
  obtain ⟨k,L,R,K⟩ := finite_rows (insert (S) F) (Finset.insert_nonempty _ _)
  by_contra! H
  have safe (r : RowReq (k+1)) :
      ∃ (G : Finset Ω) (b : Ω), b < S ∧
        (Fits S F r.1.1 (L r) (R r) → (∃ i < r.1.1, p ≤ R r i) →
        ∀ f, PosCopy S p (insert (S) (F ∪ G)) f →
        b < f (S) → f (S) < S → Restored S r.1.1 (L r) (R r) f) := by
    by_cases yes : Fits S F r.1.1 (L r) (R r) ∧ (∃ i < r.1.1, p ≤ R r i)
    · have bad : ¬ (∀ G : Finset Ω, ∀ b < S, ∃ f,
          PosCopy S p (insert (S) (F ∪ G)) f ∧ b < f (S) ∧ f (S) < S ∧
            ¬ Restored S r.1.1 (L r) (R r) f) :=
        fun d => H F _ _ _ l ⟨yes.1,yes.2,d⟩
      push Not at bad
      obtain ⟨G,b,t,v⟩ := bad
      exact ⟨G,b,t,fun _ _ => v⟩
    exact ⟨∅,o,JointPinsStageTwoTest.stageOne_ne_bot hreg,fun e q => (yes ⟨e,q⟩).elim⟩
  choose G b low protect using safe
  obtain ⟨t,w,_,v,u,j⟩ := level_between hreg (Finset.univ.image b)
  obtain ⟨f,z,i,y,n,X,Y,e,d,E⟩ := h (Finset.univ.biUnion G) w u
  have on' : On (insert (S) F) n X Y := by
    intro i s
    rcases s.eq_or_lt with rfl|s
    · simp [e.2.1,e.2.2.1]
    exact ⟨Finset.mem_insert_of_mem (e.2.2.2.1 _ s).1,
      Finset.mem_insert_of_mem (e.2.2.2.1 _ s).2⟩
  obtain ⟨r,rfl,rx,ry⟩ := K n X Y e.1 on'
  have P : ∃ a < r.1.1, p ≤ R r a := by
    obtain ⟨a,a',q⟩ := d
    exact ⟨a,a',q.trans_eq (ry _ a'.le).symm⟩
  have sb : insert (S) (F ∪ G r) ⊆ insert (S) (F ∪ Finset.univ.biUnion G) := by
    intro x m
    simp only [Finset.mem_insert,Finset.mem_union] at m ⊢
    exact m.imp_right fun d => d.imp_right fun t =>
      Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,t⟩
  have b' := (j _ (Finset.mem_image_of_mem b (Finset.mem_univ r)) (low r)).trans_lt
    (v.trans i)
  exact E (transfer_restored (protect r (transfer_fit e rx ry) P f (z.restrict sb) b' y) rx ry)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.one_loss

