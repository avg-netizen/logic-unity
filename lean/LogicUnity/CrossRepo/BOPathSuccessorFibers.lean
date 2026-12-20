import LogicUnity.CrossRepo.BOPathSuccessorStretch

/-!
# Ordering the copies of each value by their numerical addresses

Every fiber is finite. Only the values with finitely many successors
remaining must have unique representatives.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

variable {f : ℕ → O} {r : ℕ → ℕ → Prop}

structure Padding (a : O) (f : ℕ → O) : Prop where
  bound : ∀ n, f n<a
  onto : ∀ x<a, ∃ n, f n=x
  finite : ∀ x, ∃ k, ∀ n, f n=x → n<k
  unique : ∀ i j, f i=f j → a<f i+ω → i=j

def Breaks (r : ℕ → ℕ → Prop) (f : ℕ → O) :=
  ∀ i j, r i j ↔ f i < f j ∨ f i=f j ∧ i<j

theorem Padding.labels (h : Padding a f) (e : Breaks r f) :
    ∃ g : ℕ → O, (∀ n,g n<a) ∧ ∀ i j,r i j → g i < g j := by
  classical
  choose k u using h.finite
  let w : O → ℕ := fun x=>if a<x+ω then 1 else k x
  let offset : ℕ → ℕ := fun n=>if a<f n+ω then 0 else n
  let g (n : ℕ) := start w (f n)+(offset n:O)
  have t : start w a≤a := start_end w a fun x _ l=>by simp [w,l]
  have gap (n : ℕ) (x : O) (l : f n<x) : g n < start w x := by
    refine lt_of_lt_of_le ((isNormal_add_right _).strictMono ?_) (start_next w l)
    apply Nat.cast_lt.mpr
    by_cases p : a<f n+ω
    · simp [w,offset,p]
    simpa [w,offset,p] using u (f n) n rfl
  refine ⟨g,fun n=>(gap n a (h.bound _)).trans_le t,?_⟩
  intro i j c
  rcases (e i j).mp c with l|⟨q,l⟩
  · exact (gap _ _ l).trans_le le_self_add
  have p : ¬a<f i+ω := fun v=>l.ne (h.unique i j q v)
  have b : ¬a<f j+ω := q ▸ p
  simp only [g,offset,if_neg b,q]
  exact (isNormal_add_right _).strictMono (Nat.cast_lt.mpr l)

theorem Breaks.cases (e : Breaks r f) (i j : ℕ) : r i j ∨ i=j ∨ r j i := by
  rw [e i j,e j i]
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact .inl (.inl h)
  · rcases lt_trichotomy i j with l|l|l
    · exact .inl (.inr ⟨h,l⟩)
    · exact .inr (.inl l)
    exact .inr (.inr (.inr ⟨h.symm,l⟩))
  exact .inr (.inr (.inl h))

theorem Padding.embedding (h : Padding a f) (e : Breaks r f) :
    Nonempty (r ↪r ((· < ·) : Set.Iio a → _ → Prop)) := by
  obtain ⟨g,t,s⟩ := h.labels e
  have u (i j : ℕ) (q : g i=g j) : i=j := by
    rcases e.cases i j with l|l|l
    · exact ((s i j l).ne q).elim
    · exact l
    exact ((s j i l).ne q.symm).elim
  refine ⟨⟨⟨fun i=>⟨_,t i⟩,fun i j l=>u i j (congrArg Subtype.val l)⟩,?_⟩⟩
  intro i j
  change g i < g j ↔ r i j
  refine ⟨fun l=>?_,s i j⟩
  rcases e.cases i j with c|c|c
  · exact c
  · exact (l.ne (congrArg g c)).elim
  exact (l.asymm (s _ _ c)).elim

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Padding.labels
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Breaks.cases
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Padding.embedding
