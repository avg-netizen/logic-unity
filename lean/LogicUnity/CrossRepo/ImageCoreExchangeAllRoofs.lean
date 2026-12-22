import LogicUnity.CrossRepo.ImageCoreExchangeApprox

/-!
# Eventual survival for every fixed budget, simultaneously at all lower roofs

Every sufficiently late reply survives
the chosen finite tests at every height in [q,d), even though it is
false throughout a final interval. At d we obtain the root tests.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}

open ExchangeWindows
variable {N D : ℕ}

variable {P : Finset Ω} {Y B : ℕ → Ω} {i j : ℕ} {reg : Reg Ω}

open Filter in
theorem ExchangeWindows.Regular.far {α : Type u} {R : α → α → Prop}
    (u : Regular R) (f : ℕ → α) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ J, ∃ j, J < j ∧ R (f i) (f j) := by
  have z := u 1 (fun l => f (l.headD 0))
  rw [ExchangeWindows.succ] at z
  obtain ⟨i,k,h⟩ := (z.and ((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop)).exists
  rw [ExchangeWindows.succ] at k
  refine ⟨i,h,fun J => ?_⟩
  obtain ⟨j,m,l⟩ := (k.and ((eventually_gt_atTop J).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact ⟨j,l,ExchangeWindows.zero.mp m⟩

theorem ExchangeWindows.Regular.tail {α : Type u} {R : α → α → Prop}
    (u : Regular R) (f : ℕ → α) :
    ∃ L, ∀ i, L ≤ i → ∀ J, ∃ j, J < j ∧ R (f i) (f j) := by
  by_contra! h
  choose g t M w using h
  obtain ⟨i,_,k⟩ := u.far (f ∘ g) 0
  obtain ⟨j,a,r⟩ := k (M i)
  exact w i (g j) (a.trans_le (t j)) r

theorem Survives.reflect (u : Survives P N p q d D U V) :
    ReflectionTests P N p q d U V := by
  cases D with
  | zero => exact u.2
  | succ n => exact u.2.1

theorem ReplyMatrix.position (m : ReplyMatrix reg d p xs l x q b Y B)
    (i j : ℕ) (qy : q ≤ y) (h₁ : y ≤ Y j) :
    PositionAt p q y (xs.take l ++ [x]) (xs.drop l ++ [B i]) (xs.drop l ++ [B j]) := by
  let U := xs.take l ++ [x]
  change PositionAt p q y U _ _
  have w := m.test.wide
  have s := m.test.size
  have z : U.length = l+1 := by simp [U,s];omega
  have j₀ : U.head? = some p := by
    unfold U
    rw [List.head?_eq_getElem?,List.getElem?_append_left (by simp [s];omega),
      List.getElem?_take_of_lt (by omega),←List.head?_eq_getElem?]
    exact m.test.head
  have h (a y : Ω) : Fact (U ++ (xs.drop l ++ [a]) ++ [y]) U.length ↔
      Fact (extendPair xs l x a ++ [y]) (l+1) := by
    rw [z,←List.append_assoc _ (xs.drop l) [a]]
    rfl
  have early := (h _ _).mpr (m.correct i).2
  have late := (h _ _).mpr (m.correct j).2
  have low (a t) (e : Fact (U ++ (xs.drop l ++ [a]) ++ [t]) U.length) :
      ∀ z ∈ U ++ (xs.drop l ++ [a]), z < q := by
    have k := m.test.cut e (by simp)
      ⟨p,List.mem_append_left _ (List.mem_append_left _ (List.mem_of_head? j₀)),m.test.above⟩
    rwa [List.dropLast_concat] at k
  refine ⟨m.test.cut,qy,m.test.above,j₀,by omega,by simp [s];omega,by simp [s];omega,
    (List.pairwise_append.mp (fact_shape early).1).1,
    fun _ t => low _ _ early _ (List.mem_append_right _ t),?_,
    Cut.descend reg m.test.cut qy h₁ (low _ _ late) late⟩
  intro u t
  rcases List.mem_append.mp t with a|a
  · exact ⟨u,List.mem_append_left _ a,le_rfl⟩
  rw [List.mem_singleton.mp a]
  obtain ⟨v,i⟩ := List.exists_mem_of_ne_nil (xs.drop l)
    (List.ne_nil_of_length_pos (by simp [s];omega))
  exact ⟨v,List.mem_append_left _ i,(m.low_old _ _ (List.mem_of_mem_drop i)).le⟩

theorem ReplyMatrix.survives (m : ReplyMatrix reg d p xs l x q b Y B)
    (lo : ∀ z ∈ P, z < q) (N D : ℕ) :
    ∃ L, ∀ i, L ≤ i →
      (∀ y, q ≤ y → y < d → Survives P N p q y D (xs.take l ++ [x]) (xs.drop l ++ [B i])) ∧
      ReflectionTests P N p q d (xs.take l ++ [x]) (xs.drop l ++ [B i]) ∧
      ∀ y, Y (i+1) ≤ y → ¬Fact (extendPair xs l x (B i) ++ [y]) (l+1) := by
  let V i := xs.drop l ++ [B i]
  have sz (i) : Sized q (l+1) (V i) := by
    have t := m.test.size
    have v := (m.bounded i).trans m.inside
    refine ⟨by simp [V];omega,fun z j => ?_⟩
    rcases List.mem_append.mp j with s|s
    · exact (m.low_old _ _ (List.mem_of_mem_drop s)).trans v
    exact (List.mem_singleton.mp s).trans_lt v
  obtain ⟨L,k⟩ := (regular_play reg m.test.cut m.test.above m.test.room.le
    lo N (l+1) D).tail V
  refine ⟨L,fun i v => ?_⟩
  have pass (y) (qy : q ≤ y) (yd : y < d) :
      Survives P N p q y D (xs.take l ++ [x]) (xs.drop l ++ [B i]) := by
    obtain ⟨n,h⟩ := m.high _ yd
    obtain ⟨j,nj,r⟩ := k i v n
    exact (m.position i j qy (h.trans (m.roofs nj)).le).survives ((r (sz i) (sz j)).lower qy yd.le)
  refine ⟨pass,?_,fun y a t => ?_⟩
  · intro G low par size
    let H := insert q G
    have ne : H.Nonempty := Finset.insert_nonempty ..
    have md : H.max' ne < d := (Finset.mem_insert.mp (H.max'_mem ne)).elim
      (fun e => e.trans_lt m.test.room) (low _)
    obtain ⟨j,k⟩ := m.high _ md
    have bound (z) (a : z ∈ G) := (H.le_max' _ (Finset.mem_insert_of_mem a)).trans_lt k
    obtain ⟨g,e,u,b⟩ := (pass _ (m.levels j).1.le (m.levels j).2.1).reflect G bound par size
    exact ⟨g,e,u,fun _ r => (b _ r).trans (m.levels j).2.1⟩
  have low := m.test.answer_low reg (m.correct i).2
  exact (Nat.lt_succ_self i).not_ge ((m.signs i (i+1)).mp
    (Cut.descend reg m.test.cut (m.levels (i+1)).1.le a low t))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.far
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.tail
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Survives.reflect
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.position
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.survives
