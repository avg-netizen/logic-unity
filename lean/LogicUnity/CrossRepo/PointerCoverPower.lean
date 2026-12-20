import LogicUnity.CrossRepo.PointerCoverRank

/-!
# A staircase of links dominates every word of its length

The links need not meet, and may even belong to pairwise disjoint
trees. What matters is the strict increase of their cuts, each new cut
lying at or before the preceding head. This is exactly what is needed
to insert a maximal word using a separate map on cuts.
-/

namespace LogicUnity.CrossRepo.PointerCover

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible

variable {s t u v w z : Word} {f g F G : ℕ → ℕ} {a b i j k x y : ℕ}

open Ordinal RawRankCutCertificates RawNodeProjection RawBLPWellFormed
open BOPath BOPath.Above.Words
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {α β γ : O}


theorem chain_head {n : ℕ} (h : 0 < (chain n).length) :
    (chain n)[0] = 0 := by
  cases n with
  | zero => simp at h
  | succ n => rfl

theorem chain_step {n : ℕ} (h : i+1 < (chain n).length) :
    (chain n)[i+1] = i+3 := by
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    have l : i < (chain n).length := by simp only [chain_len] at *;omega
    simp only [chain,List.getElem_cons_succ,rise,List.getElem_map]
    cases i with
    | zero => rw [chain_head l];rfl
    | succ i => rw [ih l]; simp [high]; omega

theorem chain_hit {n : ℕ} (h : i < (chain n).length) (e : (chain n)[i] = a+3) :
    i = a+1 := by
  cases i with
  | zero => rw [chain_head h] at e;omega
  | succ i => rw [chain_step h] at e;omega

/-- A staircase is a time-ordered list of heads, linked to strictly
increasing cuts no later than the preceding heads. The initial
(free) slot and the final spare cut simplify the endpoint laws. -/
structure Stair (z : Word) (n : ℕ) (g f : ℕ → ℕ) : Prop where
  cuts : StrictMono g
  heads : StrictMono f
  overlap : ∀ j, g j ≤ f j
  bound : ∀ i < n, f i < z.length
  link : ∀ a (h : a+1 < n), z[f (a+1)]'(bound _ h) = g a+3

theorem Stair.fits {n : ℕ} (s : Stair z n g f) : Fits (chain n) z g f := by
  refine ⟨s.cuts,s.heads,s.overlap,fun i h => s.bound _ (by simpa using h),?_⟩
  intro i a h _ e
  obtain rfl := chain_hit h e
  exact s.link _ (by simpa using h)

theorem stair_iff {n : ℕ} :
    Stair z n g f ↔ Fits (chain n) z g f := by
  refine ⟨Stair.fits,fun h => ?_⟩
  exact ⟨h.cuts,h.slots,h.before,fun i k => h.bound _ (by simpa using k),
    fun a k => h.hit _ _ (by simpa using k) (by omega) (chain_step _)⟩

theorem Stair.lower {n : ℕ} (s : Stair z n g f)
    (h : Allowed z) (r : HasRankRaw (encode z) β) : cap n ≤ β :=
  Cuts.mono ⟨_,_,s.fits⟩ (chain_max n).1 h (chain_max n).2 r

theorem Cuts.length (c : Cuts w z) : w.length ≤ z.length := by
  obtain ⟨_,_,h⟩ := c
  by_contra! l
  exact (h.bound _ l).not_ge (h.slots.id_le _)

theorem chain_le (l : i ≤ j) : Cuts (chain i) (chain j) := by
  refine ⟨id,id,strictMono_id,strictMono_id,fun _ => le_rfl,?_,?_⟩
  · intro r h
    simp only [id,chain_len] at *
    omega
  intro r a h _ e
  obtain rfl := chain_hit h e
  clear e
  exact chain_step (by rw [chain_len] at h ⊢;omega)

/-- Either match the given pointers directly or exhibit enough
successively overlapping links to accommodate a maximum of this size.
Both alternatives use only finite word data. -/
def Power (w z : Word) : Prop := Cuts w z ∨ Cuts (chain w.length) z

theorem Power.refl (w : Word) : Power w w := .inl (Cuts.refl _)

theorem Power.length (c : Power w z) : w.length ≤ z.length := by
  rcases c with c|c
  · exact c.length
  simpa using c.length

theorem Power.trans (c : Power w z) (d : Power z v) : Power w v := by
  rcases d with d|d
  · rcases c with c|c
    · exact .inl (c.trans d)
    exact .inr (c.trans d)
  exact .inr ((chain_le c.length).trans d)

theorem Power.mono (c : Power w z) (h : Allowed w) (k : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α ≤ β := by
  rcases c with c|c
  · exact c.mono h k r d
  exact (bound h r).trans (c.mono (chain_max _).1 k (chain_max _).2 d)

/-- Every bad sequence has uniformly bounded staircase lengths.
Only the first word is needed for the bound on the remaining tail. -/
theorem bad_stairs (x : ℕ → Word) (bad : ∀ m n, m < n → ¬ Power (x m) (x n))
    {n k : ℕ} (s : Stair (x n) k g f) : k ≤ (x 0).length := by
  by_cases a : n = 0
  · subst n
    simpa using (show Cuts _ _ from ⟨_,_,s.fits⟩).length
  by_contra! l
  exact bad 0 n (by omega) (.inr ((chain_le l.le).trans ⟨_,_,s.fits⟩))

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Stair.lower
#print axioms LogicUnity.CrossRepo.PointerCover.Power.trans
#print axioms LogicUnity.CrossRepo.PointerCover.Power.mono
#print axioms LogicUnity.CrossRepo.PointerCover.bad_stairs
