import LogicUnity.CrossRepo.WindowMachine

/-! An exact, ordinal-free condition on relocation data. -/
namespace LogicUnity.CrossRepo.Window.Machine
open Ordinal LogicUnity.TrackA
private abbrev O := Ordinal.{0}
variable {D : Machine} {n i m j : ℕ}

/-- One expansion by a positive width followed by completion and
successor removal. The zero branch does not need a recursive call. -/
inductive Jump (D : Machine) : (ℕ × ℕ) → (ℕ × ℕ) → Prop
  | move {n i j : ℕ} (m : ℕ) (h : D.lift n i (m+1) = j+1) :
      Jump D (n+(m+1),j) (n,i)

private theorem scan_inv {a : O} (h : D.Rank (.scan n i m) a) :
    D.Rank (resolve (n+m) (D.lift n i m)) a := by
  cases h with
  | trans _ hm g =>
    have eq := Option.some.inj hm
    exact eq.symm ▸ g
  | _ => contradiction

private theorem tick_inv {a : O} (h : D.Rank (.tick n i) a) :
    ∃ b < a, D.Rank (.cut n i) b := by
  cases h with
  | succ _ r => exact ⟨_,lt_add_one _,r⟩
  | _ => contradiction

theorem jump_rank {x y : ℕ × ℕ} (h : D.Jump y x) {a : O}
    (r : D.Rank (.cut x.1 x.2) a) :
    ∃ b < a, D.Rank (.cut y.1 y.2) b := by
  cases h with
  | @move n i j m e =>
    cases r with
    | lim f q _ he hr =>
      have s : q m = .scan n i (m+1) := Option.some.inj (he m).symm
      have h := hr m
      rw [s] at h
      have g := scan_inv h
      rw [e] at g
      obtain ⟨b,lt,r⟩ := tick_inv g
      exact ⟨b,lt.trans_le (Ordinal.le_iSup f m),r⟩
    | _ => contradiction

theorem le_of_jumps {n i : ℕ} {a b : O} (r : D.Rank (.cut n i) a)
    (bound : ∀ w j, D.Jump (w,j) (n,i) → ∀ c, D.Rank (.cut w j) c → c < b) : a ≤ b := by
  cases r with
  | lim f q _ he hr =>
    apply Ordinal.iSup_le
    intro m
    have s : q m = .scan n i (m+1) := Option.some.inj (he m).symm
    have h := hr m
    rw [s] at h
    have g := scan_inv h
    cases e : D.lift n i (m+1) with
    | zero =>
      rw [e] at g
      exact (rank_unique g (rank_base _)).le.trans zero_le
    | succ j =>
      rw [e] at g
      obtain ⟨c,_,r⟩ := tick_inv g
      have eq := rank_unique g (Rank.succ rfl r)
      exact eq.le.trans (Order.add_one_le_of_lt (bound _ _ (.move m e) _ r))
  | _ => contradiction

theorem jump_acc {a : O} (r : D.Rank (.cut n i) a) : Acc D.Jump (n,i) := by
  induction a using WellFoundedLT.induction generalizing n i with
  | ind a ih =>
    refine .intro _ ?_
    rintro ⟨w,j⟩ h
    obtain ⟨b,lt,g⟩ := jump_rank h r
    exact ih b lt g

theorem rank_of_acc {x : ℕ × ℕ} (h : Acc D.Jump x) :
    ∃ a, D.Rank (.cut x.1 x.2) a := by
  induction h with
  | intro x _ ih =>
    obtain ⟨n,i⟩ := x
    have child (m : ℕ) : ∃ b, D.Rank (.scan n i (m+1)) b := by
      suffices r : ∃ b, D.Rank (resolve (n+(m+1)) (D.lift n i (m+1))) b by
        obtain ⟨b,h⟩ := r
        exact ⟨b,.trans rfl rfl h⟩
      cases eq : D.lift n i (m+1) with
      | zero => exact ⟨0,rank_base D⟩
      | succ j =>
        obtain ⟨b,g⟩ := ih _ (.move m eq)
        exact ⟨b+1,.succ rfl g⟩
    choose f hf using child
    exact ⟨_,.lim f (fun m => .scan n i (m+1)) rfl (fun _ => rfl) hf⟩

theorem rank_iff_acc (D : Machine) (n i : ℕ) :
    (∃ a, D.Rank (.cut n i) a) ↔ Acc D.Jump (n,i) :=
  ⟨fun ⟨_,r⟩ => jump_acc r,rank_of_acc⟩

/-- Two placements for the very same sequence of finite orders. -/
def inclusion : Machine := ⟨fun _ i _ => i⟩
def dilation : Machine := ⟨fun _ i m => 2^m * i⟩

theorem inclusion_rank (n i : ℕ) : inclusion.Rank (.cut n i) i := by
  induction i generalizing n with
  | zero =>
    have u : (⨆ _ : ℕ, (0:O)) = 0 := by simp
    rw [Nat.cast_zero,←u]
    exact .lim _ (fun m => .scan n 0 (m+1)) rfl (fun _ => rfl)
      (fun _ => .trans rfl rfl (rank_base _))
  | succ i ih =>
    have u : (⨆ _ : ℕ, ((i:O)+1)) = (i:O)+1 := by simp
    rw [Nat.cast_succ,←u]
    exact .lim _ (fun m => .scan n (i+1) (m+1)) rfl (fun _ => rfl)
      (fun m => .trans rfl rfl (.succ rfl (ih (n+(m+1)))))

theorem dilation_no_rank (n : ℕ) : ¬ ∃ a, dilation.Rank (.cut n 1) a := by
  rintro ⟨a,h⟩
  induction a using WellFoundedLT.induction generalizing n with
  | ind a ih =>
    have step : dilation.Jump (n+1,1) (n,1) := .move 0 rfl
    obtain ⟨b,lt,g⟩ := jump_rank step h
    exact ih b lt _ g

end LogicUnity.CrossRepo.Window.Machine
