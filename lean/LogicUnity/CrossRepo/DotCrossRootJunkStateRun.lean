import LogicUnity.CrossRepo.DotCrossRootJunkStateInsert
import Mathlib.Data.List.TakeDrop
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkState

/-- Run a finite prefix; the bound is an explicit argument to avoid
dependent casts when advancing one address. -/
def readAt (w : List ℕ) (j : ℕ) : ℕ := (w[j]?).getD 0

noncomputable def run (h : ℕ) (w : List ℕ) : (k : ℕ)→St h→St (h+k)
  | 0,s=>s
  | k+1,s=>push (h+k) (readAt w k) (run h w k s)

theorem run_good (h : ℕ) (w : List ℕ) (k : ℕ) {s : St h} (H : Good h s) :
    Good (h+k) (run h w k s) := by
  induction k with
  | zero => exact H
  | succ k IH => exact good_push IH

def firstTest (h : ℕ) (t : St h) : (k : ℕ)→Test (h+k+1)
  | 0=>.here t
  | k+1=>.up (firstTest h t k)

def firstFrame (h : ℕ) : (k : ℕ)→St (h+k+1)→(St h→St h)
  | 0,x=>x.2
  | k+1,x=>firstFrame h k x.1

theorem first_frame_good (h k : ℕ) {x : St (h+k+1)} (H : Good (h+k+1) x) : GoodF h (firstFrame h k x) := by
  induction k with
  | zero => exact H.2
  | succ k IH => exact IH H.1

theorem first_holds (h k : ℕ) (t : St h) {x y : St (h+k+1)}
    (H : holds (firstTest h t k) x y) :
    dropS h (k+1) y=firstFrame h k x t := by
  induction k with
  | zero => exact H.2
  | succ k IH => exact IH H.2

theorem run_first_test (h : ℕ) (w : List ℕ) (k : ℕ) (s t : St h)
    (S : Good h s) (T : Good h t) :
    holds (firstTest h t k) (run h w (k+1) s) (run h w (k+1) t) := by
  induction k with
  | zero => exact push_here s t
  | succ k IH =>
    exact push_up (firstTest h t k) (run_good h w (k+1) S) (run_good h w (k+1) T) IH

/-- Replay of a nonempty block on any good context is given by its
stored transformer at the starting cutoff. -/
theorem replay (h : ℕ) (w : List ℕ) (k : ℕ) (s t : St h) (S : Good h s) (T : Good h t) :
    dropS h (k+1) (run h w (k+1) t)=firstFrame h k (run h w (k+1) s) t :=
  first_holds h k t (run_first_test h w k s t S T)

theorem readAt_shift (a d j : ℕ) (A : 0<a) (w : List ℕ) :
    readAt (w.map (shift a d)) j=shift a d (readAt w j) := by
  rw [readAt,List.getElem?_map,readAt]
  cases E : w[j]? with
  | none => simp [shift,A]
  | some p => rfl

theorem run_irel (h d k : ℕ) (w : List ℕ) (s : St h) (t : St (h+d)) (R : s=dropS h d t)
    (A : ∀ i<k,readAt w i<h+i+3) :
    IRel h d k (run h w k s) (run (h+d) (w.map (shift (h+3) d)) k t) := by
  induction k with
  | zero => exact R
  | succ k IH =>
    rw [run,run,readAt_shift _ _ _ (by omega)]
    exact irel_push h d k _ (A k (by omega)) (IH fun i H=>A i (by omega))

theorem readAt_append_left (u v : List ℕ) (j : ℕ) (H : j<u.length) :
    readAt (u++v) j=readAt u j := by rw [readAt,readAt,List.getElem?_append_left H]

theorem readAt_append_right (u v : List ℕ) (j : ℕ) :
    readAt (u++v) (u.length+j)=readAt v j := by
  rw [readAt,readAt,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem run_prefix (h : ℕ) (u v : List ℕ) (k : ℕ) (H : k≤u.length) (s : St h) :
    run h (u++v) k s=run h u k s := by
  induction k with
  | zero => rfl
  | succ k IH => rw [run,run,readAt_append_left _ _ _ (by omega),IH (by omega)]

theorem push_heq {n n' : ℕ} (e : n=n') {x : St n} {y : St n'} (H : HEq x y) (p : ℕ) :
    HEq (push n p x) (push n' p y) := by
  subst n';cases H;rfl

theorem fst_heq {n n' : ℕ} (e : n=n') {x : St (n+1)} {y : St (n'+1)} (H : HEq x y) :
    HEq x.1 y.1 := by subst n';cases H;rfl

/-- Concatenation law with no semantic assumptions on pointers. -/
theorem run_join (h : ℕ) (u v : List ℕ) (k : ℕ) (s : St h) :
    HEq (run h (u++v) (u.length+k) s)
      (run (h+u.length) v k (run h u u.length s)) := by
  induction k with
  | zero =>
    change HEq (run h (u++v) u.length s) (run h u u.length s)
    rw [run_prefix _ _ _ _ (Nat.le_refl _)]
  | succ k IH =>
    change HEq (push (h+(u.length+k)) (readAt (u++v) (u.length+k)) (run h (u++v) (u.length+k) s))
      (push (h+u.length+k) (readAt v k) (run (h+u.length) v k (run h u u.length s)))
    rw [readAt_append_right]
    exact push_heq (Nat.add_assoc ..).symm IH _

theorem dropS_add_heq (h a b : ℕ) {x : St (h+(a+b))} {y : St (h+a+b)} (H : HEq x y) :
    dropS h (a+b) x=dropS h a (dropS (h+a) b y) := by
  induction b with
  | zero => exact congrArg (dropS h a) (eq_of_heq H)
  | succ b IH => exact IH (fst_heq (Nat.add_assoc ..).symm H)

theorem drop_internal_loop (h k : ℕ) (x : St (h+k+1)) :
    dropS h (k+1) (advance (h+k+1) (h+3) x)=
      supS h (fun m=>(firstFrame h k x)^[kpow m-1] (dropS h (k+1) x)) := by
  induction k with
  | zero => rw [advance,if_pos rfl];rfl
  | succ k IH =>
    rw [advance,if_neg (by omega)]
    exact IH x.1

theorem base_root (n : ℕ) (x : St n) : base n (advance n 0 x)=base n x+1 := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [advance,if_neg (by omega)]
    exact IH x.1

theorem base_junk (n : ℕ) (x : St n) : base n (advance n 1 x)=base n x := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [advance,if_neg (by omega)]
    exact IH x.1

#print axioms replay
#print axioms run_irel
#print axioms run_join
#print axioms drop_internal_loop
end LogicUnity.CrossRepo.DotCrossRootJunkState

