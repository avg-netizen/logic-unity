import LogicUnity.CrossRepo.DotCrossRootJunkState
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkState
open Function

/-- Forget the last d slots, preserving every earlier transformer. -/
def dropS (h : ℕ) : (d : ℕ)→St (h+d)→St h
  | 0,x=>x
  | d+1,x=>dropS h d x.1

theorem drop_good (h d : ℕ) {x : St (h+d)} (H : Good (h+d) x) : Good h (dropS h d x) := by
  induction d with
  | zero => exact H
  | succ d IH => exact IH H.1

theorem drop_sup (h d : ℕ) (x : ℕ→St (h+d)) :
    dropS h d (supS (h+d) x)=supS h (fun m=>dropS h d (x m)) := by
  induction d with
  | zero => rfl
  | succ d IH => exact IH _

theorem drop_external (h d p : ℕ) (P : p<h+3) (x : St (h+d)) :
    dropS h d (advance (h+d) p x)=advance h p (dropS h d x) := by
  induction d with
  | zero => rfl
  | succ d IH =>
    change dropS h d ((advance (h+d+1) p x).1)=_
    rw [advance,if_neg (by omega),lift]
    exact IH _

def shift (a d p : ℕ) : ℕ := if p<a then p else p+d

/-- Logical relation for inserting d unused address slots at cutoff h.
At lower tier forget the inserted slots. At every subsequent tier
relate the functions on all pairs of related inputs. -/
def IRel (h d : ℕ) : (k : ℕ)→St (h+k)→St (h+d+k)→Prop
  | 0,x,y => x=dropS h d y
  | k+1,x,y => IRel h d k x.1 y.1 ∧
      ∀ s t,IRel h d k s t→IRel h d k (x.2 s) (y.2 t)

theorem irel_sup (h d k : ℕ) (x : ℕ→St (h+k)) (y : ℕ→St (h+d+k))
    (H : ∀ m,IRel h d k (x m) (y m)) :
    IRel h d k (supS (h+k) x) (supS (h+d+k) y) := by
  induction k with
  | zero =>
    change supS h x=dropS h d (supS (h+d) y)
    rw [drop_sup]
    congr 1;funext m;exact H m
  | succ k IH =>
    change IRel h d k (supS (h+k) (fun m=>(x m).1)) (supS (h+d+k) (fun m=>(y m).1)) ∧
      ∀ s t,IRel h d k s t→IRel h d k (supS (h+k) (fun m=>(x m).2 s)) (supS (h+d+k) (fun m=>(y m).2 t))
    exact ⟨IH _ _ (fun m=>(H m).1),fun s t R=>IH _ _ (fun m=>(H m).2 _ _ R)⟩

theorem irel_iterate {h d k : ℕ} {f : St (h+k)→St (h+k)} {g : St (h+d+k)→St (h+d+k)}
    (H : ∀ s t,IRel h d k s t→IRel h d k (f s) (g t)) (n : ℕ)
    {x : St (h+k)} {y : St (h+d+k)} (R : IRel h d k x y) :
    IRel h d k (f^[n] x) (g^[n] y) := by
  induction n with
  | zero => exact R
  | succ n IH => rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact H _ _ IH

theorem irel_loop {h d k : ℕ} {x : St (h+k+1)} {y : St (h+d+k+1)}
    (H : IRel h d (k+1) x y) :
    IRel h d (k+1) (loop (h+k) x) (loop (h+d+k) y) := by
  change IRel h d k (supS (h+k) (fun m=>x.2^[kpow m-1] x.1))
      (supS (h+d+k) (fun m=>y.2^[kpow m-1] y.1)) ∧
    ∀ s t,IRel h d k s t→IRel h d k (supS (h+k) (fun m=>x.2^[kpow m] s))
      (supS (h+d+k) (fun m=>y.2^[kpow m] t))
  exact ⟨irel_sup _ _ _ _ _ (fun m=>irel_iterate H.2 _ H.1),
    fun s t R=>irel_sup _ _ _ _ _ (fun m=>irel_iterate H.2 _ R)⟩

theorem advance_next (n p : ℕ) : advance (n+1) p=(if p=n+3 then loop n else lift n (advance n p)) := rfl

theorem shifted_lt (h d k p : ℕ) (P : p<h+k+3) : shift (h+3) d p<h+d+k+3 := by
  unfold shift;split <;>omega

/-- Each legal pointer action is compatible with insertion. Pointer
targets above the insertion are shifted; targets below remain fixed. -/
theorem irel_advance (h d k p : ℕ) (P : p<h+k+3) {x : St (h+k)} {y : St (h+d+k)}
    (H : IRel h d k x y) :
    IRel h d k (advance (h+k) p x) (advance (h+d+k) (shift (h+3) d p) y) := by
  induction k with
  | zero =>
    change advance h p x=dropS h d (advance (h+d) (shift (h+3) d p) y)
    rw [shift,if_pos (by omega),drop_external h d p (by omega)]
    exact congrArg (advance h p) H
  | succ k IH =>
    have Q : p≤h+k+3 := by omega
    by_cases E : p=h+k+3
    · have E' : shift (h+3) d p=h+d+k+3 := by rw [shift,if_neg (by omega)];omega
      rw [show advance (h+(k+1)) p=loop (h+k) from by change advance (h+k+1) p=loop (h+k);rw [advance_next,if_pos E],
          show advance (h+d+(k+1)) (shift (h+3) d p)=loop (h+d+k) from by change advance (h+d+k+1) (shift (h+3) d p)=loop (h+d+k);rw [advance_next,if_pos E']]
      exact irel_loop H
    · have LT : p<h+k+3 := by omega
      have LT' := shifted_lt h d k p LT
      rw [show advance (h+(k+1)) p=lift (h+k) (advance (h+k) p) from by change advance (h+k+1) p=lift (h+k) (advance (h+k) p);rw [advance_next,if_neg E],
          show advance (h+d+(k+1)) (shift (h+3) d p)=lift (h+d+k) (advance (h+d+k) (shift (h+3) d p)) from by change advance (h+d+k+1) (shift (h+3) d p)=lift (h+d+k) (advance (h+d+k) (shift (h+3) d p));rw [advance_next,if_neg (by omega : shift (h+3) d p≠h+d+k+3)]]
      change IRel h d k (advance (h+k) p x.1) (advance (h+d+k) (shift (h+3) d p) y.1) ∧
        ∀ s t,IRel h d k s t→IRel h d k (advance (h+k) p (x.2 s)) (advance (h+d+k) (shift (h+3) d p) (y.2 t))
      exact ⟨IH LT H.1,fun s t R=>IH LT (H.2 _ _ R)⟩

theorem irel_push (h d k p : ℕ) (P : p<h+k+3) {x : St (h+k)} {y : St (h+d+k)}
    (H : IRel h d k x y) :
    IRel h d (k+1) (push (h+k) p x) (push (h+d+k) (shift (h+3) d p) y) :=
  ⟨irel_advance h d k p P H,fun _ _ R=>irel_advance h d k p P R⟩

theorem irel_drop (h d k : ℕ) {x : St (h+k)} {y : St (h+d+k)} (H : IRel h d k x y) :
    dropS h k x=dropS h d (dropS (h+d) k y) := by
  induction k with
  | zero => exact H
  | succ k IH => exact IH H.1

theorem drop_base (h d : ℕ) (x : St (h+d)) : base h (dropS h d x)=base (h+d) x := by
  induction d with
  | zero => rfl
  | succ d IH => exact IH _

#print axioms irel_advance
#print axioms irel_push
#print axioms irel_drop
end LogicUnity.CrossRepo.DotCrossRootJunkState

