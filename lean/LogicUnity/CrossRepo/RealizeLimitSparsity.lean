import LogicUnity.CrossRepo.RealizeCountableLimit
import LogicUnity.CrossRepo.RealizeLimitWitness

/-!
# Uniform sparsity away from the unit of the compact Laver algebra

Every nonunit loses unboundedly many input bits. Otherwise every
sufficiently late period would double. The first two columns would
then be literals, contradicting the right branch invariant of the
free LD algebra that such a sequence of doublings would itself imply.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical LaverDoughertyJech
open RealizeQiFactors (spine)
open RealizeAbstractTables (free_tables)

theorem right_length {a b : LTerm} (e : LDEq a b) : (spine a).length = (spine b).length := by
  induction e with
  | rel a b r =>
    induction r with
    | dist | left => rfl
    | right a _ ih => simp only [spine,List.length_cons,ih]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

theorem literal_self (H : Leveled) {i j : ℕ}
    (e : app (word (shiftWord i)) (word (shiftWord i)) = word (shiftWord j)) : i = 0 := by
  have d := free_tables H (.dot (shiftWord i) (shiftWord i)) (shiftWord j)
    (fun n => congrArg (fun p : Point => p.val n) e)
  have l := right_length d
  cases i with
  | zero => rfl
  | succ i => cases j <;> simp [shiftWord,spine] at l

variable {x : Point} {n : ℕ}

/-- Doubling leaves the full old period unchanged as a list of outputs. -/
theorem doubled_half (h : width x n < width x (n+1)) :
    (app x (pin (width x n))).val (n+1) = 2^n := by
  have t := (image_at x (width x n) n).mpr le_rfl
  have d := mt (image_at x (width x n) (n+1)).mp h.not_ge
  rw [pow_succ] at d
  have := lifts (app x (pin (width x n))) n
  omega

theorem doubled_read (h : width x n < width x (n+1)) (y : Point)
    (b : y.val (width x (n+1)) ≤ 2^(width x n)) :
    (app x y).val (n+1) = (app x y).val n := by
  have p : (pin (width x n)).val (width x (n+1)) = 2^(width x n) :=
    numeral_at (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) h.le)
  have l : (app x y).val (n+1) ≤ 2^n := by
    rw [← doubled_half h]
    rcases (b.trans_eq p.symm).eq_or_lt with a|a
    · exact ((app_eq_iff _ _ _ _).mpr a).le
    · exact (strict_at _ _ _ _ a).le
  have := lifts (app x y) n
  have := (range (app x y) n).1
  omega

theorem literal_of_stable (N : ℕ) (s : ∀ n ≥ N, x.val (n+1) = x.val n) :
    ∃ i, x = word (shiftWord i) := by
  refine ⟨x.val N-1,ext _ _ (fun n => ?_)⟩
  have a (m : ℕ) (l : N ≤ m) : x.val m = x.val N := by
    induction m,l using Nat.le_induction with
    | base => rfl
    | succ j l ih => exact (s _ l).trans ih
  apply earlier _ _ (le_max_left n N)
  rw [a _ (le_max_right _ _)]
  exact (numeral_at (range x N).1 ((range x N).2.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right n N)))).symm

theorem eventual_doubling (N : ℕ) (s : ∀ n ≥ N, width x n < width x (n+1)) :
    x = top := by
  have a (i) : i ≤ width x (N+i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact lt_of_le_of_lt ih (s _ (Nat.le_add_right _ _))
  have r : Regular x := fun k => ⟨N+(k+1),a _⟩
  by_contra u
  have H := leveled_of_F (criterion.mpr ⟨_,u,r⟩)
  obtain ⟨i,e⟩ := literal_of_stable (x:=app x gen) N (fun n l =>
    doubled_read (s n l) gen Nat.one_le_two_pow)
  obtain ⟨j,g⟩ := literal_of_stable (x:=app x (app gen gen)) (N+1) (by
    intro n l
    have b := (a 1).trans (width_mono x l)
    have c := s n (by omega)
    apply doubled_read c
    have p : (app gen gen).val (width x (n+1)) = 2 :=
      numeral_at (a:=2) (by decide)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (b.trans c.le) : 2^1 ≤ _)
    rw [p]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) b)
  rw [ld,e] at g
  obtain rfl := literal_self H g
  exact u ((gen_inj _ _).mp (e.trans (top_app gen).symm))

theorem later_flat (u : x ≠ top) (N : ℕ) :
    ∃ n ≥ N, width x (n+1) = width x n := by
  by_contra! d
  exact u (eventual_doubling N fun n l => lt_of_le_of_ne (width_mono x (Nat.le_succ n))
    (Ne.symm (d n l)))

theorem deficit_mono (x : Point) : Monotone fun n => n - width x n := by
  apply monotone_nat_of_le_succ
  intro n
  have := width_succ x n
  omega

theorem deficit_escape (u : x ≠ top) (d : ℕ) : ∃ n, d ≤ n - width x n := by
  induction d with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨m,b⟩ := ih
    obtain ⟨n,l,e⟩ := later_flat u m
    have v : d ≤ n - width x n := b.trans (deficit_mono x l)
    have := width_le x n
    exact ⟨n+1,by omega⟩

/-- The loss is uniform once the first nonidentity level is bounded. -/
theorem uniform_loss (m d : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ y : Point, y.val m ≠ 2^m → width y n + d ≤ n := by
  let U (n : ℕ) := {y : Point | d ≤ n - width y n}
  have o (n) : IsOpen (U n) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y h
    refine ⟨cylinder y n,fun z e => ?_,(clopen_cylinder _ _).isOpen,rfl⟩
    change d ≤ n - width z n
    rw [width_congr z y e]
    exact h
  have a : Monotone U := fun _ _ b y h => le_trans h (deficit_mono y b)
  have v : (cylinder top m)ᶜ ⊆ ⋃ n, U n := by
    intro y h
    have p : y ≠ top := fun e => h (show y ∈ cylinder top m from congrArg (fun z : Point => z.val m) e)
    exact Set.mem_iUnion.mpr (deficit_escape p d)
  obtain ⟨N,e⟩ := (clopen_cylinder top m).compl.isClosed.isCompact.elim_directed_cover U o v a.directed_le
  refine ⟨N,fun n l y b => ?_⟩
  have p : d ≤ n - width y n := a l (e b)
  have := width_le y n
  omega

theorem image_displacement (u : x ≠ top) (r : Regular x) (d : ℕ) :
    ∃ N, ∀ k ≥ N, k + d ≤ image r k := by
  obtain ⟨m,e⟩ := deficit_escape u d
  refine ⟨m,fun k l => ?_⟩
  have b : d ≤ image r k - width x (image r k) := e.trans (deficit_mono x (l.trans (image_ge _ _)))
  rw [width_image] at b
  have := image_ge r k
  omega

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.doubled_read
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.eventual_doubling
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.deficit_escape
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.uniform_loss
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.image_displacement
