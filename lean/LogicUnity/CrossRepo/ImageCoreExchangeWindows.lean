import LogicUnity.CrossRepo.ImageCoreExchangeUniform

/-!
# Comparisons on overlapping windows

Take the iterated product of a free ultrafilter on ℕ. Any function
of n entries into a well-order is nondecreasing on almost every
pair of successive windows. Otherwise, after n strict decreases,
two independent windows have strictly decreasing values.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows

open Filter
universe u v
variable {α : Type u} {β : Type v} {n r : ℕ} {P : List ℕ → Prop}


noncomputable def W : ℕ → Ultrafilter (List ℕ)
  | 0 => pure []
  | n+1 => (hyperfilter ℕ).bind fun i => (W n).map (i :: ·)

theorem zero : (∀ᶠ l in (W 0).toFilter, P l) ↔ P [] := by rw [W]; rfl

theorem succ : (∀ᶠ l in (W (n+1)).toFilter, P l) ↔
    ∀ᶠ i in (hyperfilter ℕ).toFilter, ∀ᶠ l in (W n).toFilter, P (i::l) := by rw [W];rfl

theorem length (n : ℕ) : ∀ᶠ l in (W n).toFilter, l.length = n := by
  induction n with
  | zero => exact zero.mpr rfl
  | succ n ih => exact succ.mpr (Eventually.of_forall fun _ => ih.mono fun _ h => by simp [h])

theorem append : (∀ᶠ l in (W (n+r)).toFilter, P l) ↔ ∀ᶠ i in (W n).toFilter, ∀ᶠ j in (W r).toFilter, P (i++j) := by
  induction n generalizing P with
  | zero => rw [Nat.zero_add,zero (P:=fun i => ∀ᶠ j in (W r).toFilter, P (i++j))];simp
  | succ n ih =>
    rw [Nat.succ_add,succ,succ (P:=fun i => ∀ᶠ j in (W r).toFilter, P (i++j))]
    exact eventually_congr (Eventually.of_forall fun _ => ih)

theorem initial (h : ∀ᶠ l in (W n).toFilter, P l) (r : ℕ) :
    ∀ᶠ l in (W (n+r)).toFilter, P (l.take n) := by
  apply append.mpr
  exact (h.and (length n)).mono fun i k => Eventually.of_forall fun _ => by
    rw [List.take_left' k.2];exact k.1

theorem suffix (h : ∀ᶠ l in (W n).toFilter, P l) (r : ℕ) :
    ∀ᶠ l in (W (r+n)).toFilter, P (l.drop r) := by
  apply append.mpr
  exact (length r).mono fun i k => h.mono fun j z => by rwa [List.drop_left' k]

def Regular (R : α → α → Prop) : Prop :=
  ∀ (n : ℕ) (X : List ℕ → α), ∀ᶠ l in (W (n+1)).toFilter, R (X (l.take n)) (X (l.drop 1))

theorem independent [LinearOrder α] [WellFoundedLT α] (X : List ℕ → α) (n : ℕ) :
    ¬∀ᶠ i in (W n).toFilter, ∀ᶠ j in (W n).toFilter, X j < X i := by
  intro h
  let T := X '' {i | ∀ᶠ j in (W n).toFilter, X j < X i}
  have ne : T.Nonempty := Set.Nonempty.image X h.exists
  obtain ⟨i,t,e⟩ := wellFounded_lt.min_mem T ne
  have v : ∀ᶠ j in (W n).toFilter, X j < X i := t
  obtain ⟨j,k,u⟩ := (h.and v).exists
  exact wellFounded_lt.not_lt_min T (show X j ∈ T from ⟨_,k,rfl⟩) (u.trans_eq e)

theorem regular_le [LinearOrder α] [WellFoundedLT α] : @Regular α (· ≤ ·) := by
  intro n X
  by_contra k
  have bad : ∀ᶠ l in (W (n+1)).toFilter, X (l.drop 1) < X (l.take n) :=
    (Ultrafilter.eventually_not.mpr k).mono fun _ h => lt_of_not_ge h
  have chain (r : ℕ) : ∀ᶠ l in (W (n+1+r)).toFilter, X (l.drop (r+1)) < X (l.take n) := by
    induction r with
    | zero => exact bad
    | succ r ih =>
      have e := suffix bad (r+1)
      rw [show r+1+(n+1) = n+1+(r+1) by omega] at e
      have t := initial ih 1
      rw [Nat.add_assoc (n+1) r 1] at t
      filter_upwards [e,t] with l u v
      rw [List.drop_drop] at u
      rw [List.take_take,min_eq_left (by omega),List.drop_take,
        show n+1+r-(r+1) = n by omega] at v
      exact u.trans v
  cases n with
  | zero =>
    obtain ⟨l,h,e⟩ := (bad.and (length 1)).exists
    rw [List.drop_eq_nil_of_le (by omega),List.take_zero] at h
    exact h.false
  | succ n =>
    have t := chain n
    rw [show n+1+1+n = n+1+(n+1) by omega] at t
    apply independent X (n+1)
    exact ((append.mp t).and (length (n+1))).mono fun i k => k.1.mono fun j a => by
      rwa [List.drop_left' k.2,List.take_left' k.2] at a

end LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.append
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.initial
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.suffix
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.independent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.regular_le
