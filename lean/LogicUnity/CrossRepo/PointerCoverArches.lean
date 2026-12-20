import LogicUnity.CrossRepo.PointerCoverPower

/-!
# Interlocking arches

This is the family proposed in the addendum to A-R999. Even allowing
a positive parent edge to stretch to a nonempty ancestral path gives
an antichain if the embedding also preserves time. Releasing cuts
from the images of their names changes that antichain into a chain.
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


variable {m n : ℕ}

/-- A literal edge. -/
def Edge (w : Word) (a i : ℕ) : Prop :=
  a < i ∧ ∃ h : i < w.length, w[i] = a + 3

abbrev Anc (w : Word) := Relation.TransGen (Edge w)

/-- Even reflection of incomparability is omitted. -/
def Timed (w z : Word) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i < w.length, f i < z.length) ∧
    ∀ a i, Edge w a i → Anc z (f a) (f i)

theorem Parent.timed (c : Parent w z) : Timed w z := by
  obtain ⟨f,h⟩ := c
  refine ⟨f,h.slots,h.bound,?_⟩
  rintro a i ⟨l,b,e⟩
  exact .single ⟨h.slots l,h.bound _ b,h.hit _ _ b l e⟩

/-- Slots 0,1,3 and 2n+2,2n+4,2n+5 are the two three-node
chains. At each even slot 2k, 1 ≤ k ≤ n, an arch starts. Its head
is at 2k+3. -/
def archVal (n i : ℕ) : ℕ :=
  if i = 1 then 3 else if i = 3 then 4 else
  if i = 2*n+4 then 2*n+5 else if i = 2*n+5 then 2*n+7 else
  if 5 ≤ i ∧ i % 2 = 1 then i else 0

def arch (n : ℕ) : Word := (List.range (2*n+6)).map (archVal n)

@[simp] theorem arch_len (n : ℕ) : (arch n).length = 2*n+6 := by simp [arch]

@[simp] theorem arch_get (h : i < (arch n).length) : (arch n)[i] = archVal n i := by
  simp [arch]

theorem arch_allowed (n : ℕ) : Allowed (arch n) := by
  intro i h
  rw [arch_get]
  unfold archVal
  split_ifs <;> omega

theorem arch_edge {a i : ℕ} :
    Edge (arch n) a i ↔ a < i ∧ i < 2*n+6 ∧ archVal n i = a+3 := by
  simp [Edge]

private def route (n a i : ℕ) : Prop :=
  (a < i ∧ i < 2*n+6 ∧ archVal n i = a+3) ∨
  (a = 0 ∧ i = 3) ∨ (a = 2*n+2 ∧ i = 2*n+5)

private theorem straight (a b c : ℕ)
    (h : route n a b) (k : route n b c) :
    (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 2*n+2 ∧ b = 2*n+4 ∧ c = 2*n+5) := by
  have val (x : ℕ) : archVal n x = 0 ∨ (x=1 ∧ archVal n x=3) ∨
      (x=3 ∧ archVal n x=4) ∨ (x=2*n+4 ∧ archVal n x=2*n+5) ∨
      (x=2*n+5 ∧ archVal n x=2*n+7) ∨ (5≤x ∧ x%2=1 ∧ archVal n x=x) := by
    unfold archVal
    split_ifs <;> omega
  have hb := val b
  have hc := val c
  unfold route at h k
  omega

private theorem arch_anc (h : Anc (arch n) a i) : route n a i := by
  induction h with
  | single edge => exact .inl (arch_edge.mp edge)
  | @tail b i _ e ih =>
    have := straight _ _ _ ih (.inl (arch_edge.mp e))
    exact .inr (by omega)

theorem arch_timed {m n : ℕ} (h : Timed (arch m) (arch n)) : m = n := by
  obtain ⟨f,s,b,k⟩ := h
  have bound (i : ℕ) (hi : i < 2*m+6) : f i < 2*n+6 := by
    simpa using b i (by simpa)
  have map (a i : ℕ) (ai : a < i) (l : i < 2*m+6)
      (e : archVal m i = a+3) : route n (f a) (f i) :=
    arch_anc (k _ _ (arch_edge.mpr ⟨ai,l,e⟩))
  have le : ∀ i, i ≤ f i := fun i => s.id_le i
  have mn : m ≤ n := by
    have le₁ : 2*m+5 ≤ f (2*m+5) := le _
    have := bound (2*m+5) (by omega)
    omega
  have first := straight _ _ _ (map 0 1 (by omega) (by omega) rfl)
    (map 1 3 (by omega) (by omega) rfl)
  have tail := straight _ _ _
    (map (2*m+2) (2*m+4) (by omega) (by omega) (by unfold archVal;split_ifs <;> omega))
    (map (2*m+4) (2*m+5) (by omega) (by omega) (by unfold archVal;split_ifs <;> omega))
  have f3 := s (show 3 < 2*m+5 by omega)
  have fixed (r : ℕ) (l : r ≤ m) : f (2*r+3) = 2*r+3 := by
    induction r with
    | zero => change f 3 = 3;omega
    | succ r ih =>
      have prev := ih (by omega)
      have a := le (2*r+2)
      have b' := s (show 2*r+2 < 2*r+3 by omega)
      have e := map (2*r+2) (2*r+5) (by omega) (by omega)
        (by unfold archVal;split_ifs <;> omega)
      have early : f (2*r+2)=2*r+2 := by omega
      rw [early] at e
      rw [show 2*(r+1)+3=2*r+5 by omega]
      rcases e with ⟨_,_,e⟩|⟨e,_⟩|⟨e,_⟩
      · unfold archVal at e
        split_ifs at e <;> omega
      · omega
      · omega
  have endpt := fixed m le_rfl
  have := s (show 2*m+2 < 2*m+3 by omega)
  omega

theorem arch_antichain (h : m ≠ n) : ¬ Parent (arch m) (arch n) :=
  fun e => h (arch_timed e.timed)

private def slide (n i : ℕ) : ℕ :=
  if i < 2*n+4 then i else i+1

/-- The old last two heads move forward by one slot. No cut moves at all. -/
theorem arch_next (n : ℕ) : Cuts (arch n) (arch (n+1)) := by
  refine ⟨id,slide n,strictMono_id,?_,?_,?_,?_⟩
  · intro i j h
    unfold slide
    split_ifs <;> omega
  · intro i
    unfold slide
    simp only [id]
    split_ifs <;> omega
  · intro i h
    rw [arch_len] at h ⊢
    unfold slide
    split_ifs <;> omega
  intro i a h _ e
  rw [arch_get] at e ⊢
  rw [arch_len] at h
  change archVal (n+1) (slide n i) = a+3
  rw [←e]
  clear e
  unfold slide
  split_ifs <;> unfold archVal <;> split_ifs <;> omega

theorem arch_iff : Cuts (arch m) (arch n) ↔ m ≤ n := by
  constructor
  · intro h
    have e := h.length
    rw [arch_len,arch_len] at e
    omega
  intro h
  induction h with
  | refl => exact Cuts.refl _
  | step _ ih => exact ih.trans (arch_next _)

theorem arch_stair (n : ℕ) :
    Stair (arch n) (n+1) (fun i => 2*i+2) (fun i => 2*i+3) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j h
    change 2*i+2 < 2*j+2
    omega
  · intro i j h
    change 2*i+3 < 2*j+3
    omega
  · intro i
    omega
  · intro i hi
    rw [arch_len]
    omega
  intro a h
  rw [arch_get]
  unfold archVal
  split_ifs <;> omega

theorem arch_bound (r : HasRankRaw (encode (arch n)) α) : cap (n+1) ≤ α :=
  (arch_stair n).lower (arch_allowed n) r

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.arch_timed
#print axioms LogicUnity.CrossRepo.PointerCover.arch_antichain
#print axioms LogicUnity.CrossRepo.PointerCover.arch_iff
#print axioms LogicUnity.CrossRepo.PointerCover.arch_bound
