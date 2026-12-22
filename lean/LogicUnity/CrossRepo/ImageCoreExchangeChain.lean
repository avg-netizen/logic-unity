import LogicUnity.CrossRepo.ImageCoreExchangeDefect

/-!
# Coherent shifts and witnesses at the first separating test

For each sufficiently late reply the very next test suffices to rule
out a positive comparison with every later reply. The order maps for
different pairs are restrictions of successive shifts in composition.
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


theorem IntervalShift.unique (h₁ : IntervalShift a t b f)
    (h₂ : IntervalShift a t b g) : f = g := by
  funext x
  induction x using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h x ih =>
    rcases lt_or_ge x a with low|low
    · exact (h₁.fixed _ (.inl low)).trans (h₂.fixed _ (.inl low)).symm
    rcases lt_trichotomy (f x) (g x) with u|u|u
    · obtain ⟨y,_,eq⟩ := h₂.onto _ (h₁.first.symm.trans_le (h₁.strict.monotone low))
      have k := h₂.strict.lt_iff_lt.mp (eq.trans_lt u)
      exact (h₁.strict k).ne ((ih y k).trans eq) |>.elim
    · exact u
    obtain ⟨y,_,eq⟩ := h₁.onto _ (h₂.first.symm.trans_le (h₂.strict.monotone low))
    have k := h₁.strict.lt_iff_lt.mp (eq.trans_lt u)
    exact (h₂.strict k).ne ((ih y k).symm.trans eq) |>.elim

omit [WellFoundedLT Ω] in
theorem IntervalShift.comp (h₂ : IntervalShift t s b g)
    (h₁ : IntervalShift a t b f) : IntervalShift a s b (g ∘ f) := by
  refine ⟨h₁.start.trans h₂.start,h₂.stop,h₂.strict.comp h₁.strict,
    by simp [h₁.first,h₂.first],?_,?_⟩
  · intro x k
    rw [Function.comp_apply,h₁.fixed _ k]
    exact h₂.fixed _ (k.imp_left (·.trans h₁.start))
  intro y l
  obtain ⟨u,k,rfl⟩ := h₂.onto y l
  obtain ⟨x,i,rfl⟩ := h₁.onto u k
  exact ⟨x,i,rfl⟩

variable {Y B : ℕ → Ω} {i j : ℕ} {reg : Reg Ω}

theorem ReplyMatrix.low_old (m : ReplyMatrix reg d p xs l x q b Y B) (i : ℕ) :
    ∀ z ∈ xs, z < B i := ((answer_one_iff m.test.size).mp (m.correct i).1).1

theorem ReplyMatrix.obstacle (m : ReplyMatrix reg d p xs l x q b Y B)
    (u : i < j) (s : IntervalShift (B i) (B j) b f) :
    ∃ F : Finset Ω, (∀ z ∈ F, z < Y (i+1)) ∧ ∀ g, PosCopy p F g →
      (∀ z ∈ F, g z < Y (i+1)) →
        ∃ z ∈ F, (z ∈ xs.drop l ∨ (B i ≤ z ∧ z < q)) ∧ g z ≠ f z :=
  s.obstacle m.inside.le (fun _ k => m.low_old i _ (List.mem_of_mem_drop k))
    (m.blocked (Nat.lt_succ_self i) u)

theorem ReplyMatrix.lost (m : ReplyMatrix reg d p xs l x q b Y B)
    (u : i < j) (s : IntervalShift (B i) (B j) b f) :
    ∃ zs n, LostOn (B i) b (Y (i+1)) f zs n :=
  s.lost m.inside.le (m.levels (i+1)).1.le
    (m.low_old i _ (List.mem_of_head? m.test.head))
    (fun _ k => m.low_old i _ (List.mem_of_mem_drop k))
    (m.blocked (Nat.lt_succ_self i) u)

theorem ReplyMatrix.shifts (m : ReplyMatrix reg d p xs l x q b Y B) :
    ∃ (n : ℕ) (T : ℕ → ℕ → Ω → Ω),
      (∀ i j, n ≤ i → i < j → IntervalShift (B i) (B j) b (T i j)) ∧
      (∀ i j k, n ≤ i → i < j → j < k → T i k = T j k ∘ T i j) ∧
      ∀ i j, n ≤ i → i < j → ∃ zs r, LostOn (B i) b (Y (i+1)) (T i j) zs r := by
  obtain ⟨n,h⟩ := tail_shifts m.replies m.bounded
  letI : Nonempty Ω := ⟨d⟩
  choose! T t using h
  exact ⟨n,T,t,fun i j k ni ij jk => (t i k ni (ij.trans jk)).unique
    ((t j k (ni.trans ij.le) jk).comp (t i j ni ij)),fun i j ni ij => m.lost ij (t i j ni ij)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.IntervalShift.unique
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.IntervalShift.comp
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.low_old
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.obstacle
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.lost
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.shifts
