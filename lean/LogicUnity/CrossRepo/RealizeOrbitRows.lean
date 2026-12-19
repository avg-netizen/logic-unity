import LogicUnity.CrossRepo.RealizeOrbitHoles

/-!
# Exact domain theorem for every compiled source row

Only the internal gaps are lost. This is independent of the stride
as soon as the stride is positive, and of the ambient well-order.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} {j : E.A}
  {xs pre : Row} {p q i l : ℕ} {a : E.A}

local notation "κ" => kappa E j

def endpoint : Row → ℕ → ℕ
  | [], n => n
  | b :: ys, _ => endpoint ys (b+1)

theorem end_le (ord : xs.Pairwise (· < ·)) (low : ∀ x ∈ xs, p ≤ x) :
    endpoint xs p ≤ i ↔ p ≤ i ∧ ∀ x ∈ xs, x < i := by
  induction xs generalizing p with
  | nil => simp [endpoint]
  | cons b ys ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    have l := low b (by simp)
    rw [endpoint,ih v (fun x hx => u x hx),List.forall_mem_cons]
    exact ⟨fun e => ⟨l.trans (Nat.le_of_lt e.1),e.1,e.2⟩,fun e => ⟨e.2.1,e.2.2⟩⟩

namespace Tracks

theorem pin (h : Tracks E j a l p pre) : Tracks E j a l (p+1) (pre ++ [p]) := by
  refine ⟨h.positive,?_,?_,fun i t => h.tail i (by omega),.inr ⟨p,by simp,?_⟩⟩
  · simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨fun x hx => (h.below _ hx).trans (Nat.lt_succ_self _),Nat.lt_succ_self _⟩
  · intro i
    rw [h.hit]
    rw [Visible,Visible,List.forall_mem_append,List.forall_mem_singleton,List.mem_append,List.mem_singleton]
    rcases lt_trichotomy i p with l|rfl|l
    · simp [l,l.not_ge,show ¬p+1 ≤ i by omega,l.ne]
    · simp
    simp [l.le,show p+1 ≤ i by omega]
  · rw [h.tail p le_rfl,show p+1+l-1=p+l by omega]

theorem gaps {w : Code} (h : Tracks E j (eval C j w) l p pre) (n : ℕ) :
    Tracks E j (eval C j (insertGap p w n)) l (p+n) pre := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [insertGap,eval,eval_orbit]
    exact ih.advance h.below (Nat.le_add_right ..)

theorem place_all {w : Code} (h : Tracks E j (eval C j w) l p pre)
    (ord : xs.Pairwise (· < ·)) (low : ∀ x ∈ xs, p ≤ x) :
    Tracks E j (eval C j (place xs p w)) l (endpoint xs p) (pre ++ xs) := by
  induction xs generalizing pre p w with
  | nil => rw [List.append_nil];exact h
  | cons b ys ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    have c := h.gaps (b-p)
    rw [Nat.add_sub_of_le (low b (by simp))] at c
    rw [place,endpoint,←List.singleton_append,←List.append_assoc]
    exact ih c.pin v fun _ m => u _ m

end Tracks

/-- A position strictly between two entries, absent from the list. -/
def Hole (xs : Row) (i : ℕ) := i ∉ xs ∧ (∃ b ∈ xs, b < i) ∧ ∃ c ∈ xs, i < c

def missing (xs : Row) (i : ℕ) : Bool :=
  !xs.contains i && xs.any (· < i) && xs.any (i < ·)

theorem missing_iff : missing xs i = true ↔ Hole xs i := by
  simp [missing,Hole,and_assoc]

variable (C : ComposeLaws E) (j : E.A)

theorem compiled (ord : xs.Pairwise (· < ·)) (pos : 0 < l) :
    Tracks E j (eval C j (compile (xs,l))) l (endpoint xs 0) xs :=
  (Tracks.start C j pos).place_all ord (fun _ _ => Nat.zero_le _)

theorem compiled_iff (ord : xs.Pairwise (· < ·)) (pos : 0 < l) (i : ℕ) :
    Hit E j (eval C j (compile (xs,l))) i ↔ ¬Hole xs i := by
  rw [(compiled C j ord pos).hit,Visible,end_le ord (fun _ _ => Nat.zero_le _),Hole]
  constructor
  · rintro (a|a|a) ⟨m,⟨b,bm,u⟩,c,cm,v⟩
    · exact v.not_gt (a.2 c cm)
    · exact m a
    · exact u.not_gt (a b bm)
  intro d
  by_cases m : i ∈ xs
  · exact .inr (.inl m)
  by_cases g : ∃ b ∈ xs, b < i
  · refine .inl ⟨Nat.zero_le _,fun x hx => ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt fun u => d ⟨m,g,x,hx,u⟩)
      (fun e => m (e ▸ hx))
  exact .inr (.inr fun x hx => lt_of_le_of_ne (le_of_not_gt fun u => g ⟨x,hx,u⟩)
    (fun e => m (e.symm ▸ hx)))

theorem compiled_tail (ord : xs.Pairwise (· < ·)) (pos : 0 < l) (a : ∀ x ∈ xs, x < i) :
    E.act (eval C j (compile (xs,l))) (kappa E j i) = kappa E j (i+l) :=
  (compiled C j ord pos).tail i ((end_le ord (fun _ _ => Nat.zero_le _)).mpr ⟨Nat.zero_le _,a⟩)


end LogicUnity.CrossRepo.RealizeOrbitRows

#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.Tracks.place_all
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.missing_iff
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.compiled
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.compiled_iff
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.compiled_tail
