import LogicUnity.CrossRepo.PointerCoverRank

/-!
# Higman on a bounded set of live cuts

There is no bound on the addresses themselves, the number of slots,
or the number of repeated references to an address. Give each live
cut its own colour. At each slot store both its incoming colour
(if named later) and the colour of its parent (if nonroot). Exact
subsequence matching then preserves roots and all parent edges.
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


/-- Exact timed parent embedding, with roots kept as roots. -/
def Tight (w z : Word) : Prop :=
  ∃ f, ∃ h : Fits w z f f, ∀ i (hi : i < w.length),
    w[i] = 0 ↔ z[f i]'(h.bound _ hi) = 0

theorem Tight.parent : Tight w z → Parent w z := fun ⟨_,p,_⟩ => ⟨_,p⟩

theorem Tight.refl (w : Word) : Tight w w :=
  ⟨_,Fits.refl _,fun _ _ => Iff.rfl⟩

theorem Tight.trans (c : Tight w z) (d : Tight z v) : Tight w v := by
  obtain ⟨_,h,m⟩ := c
  obtain ⟨_,e,n⟩ := d
  exact ⟨_,h.trans e,fun i hi => (m _ hi).trans (n _ (h.bound i hi))⟩

theorem Tight.mono (c : Tight w z) (h : Allowed w) (k : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α ≤ β :=
  c.parent.mono h k r d

private def shiftHead (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => f i+1

/-- Extract a single time injection from a Higman match. -/
theorem slots_of_match {A B : Type*} {R : A → B → Prop} {p : List A} {q : List B}
    (e : List.SublistForall₂ R p q) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i (h : i < p.length),
      ∃ l : f i < q.length, R p[i] q[f i] := by
  induction e with
  | nil => exact ⟨id,strictMono_id,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @cons a b p q ab _ ih =>
    obtain ⟨f,s,k⟩ := ih
    refine ⟨shiftHead f,strictMono_nat_of_lt_succ ?_,?_⟩
    · rintro (_|i)
      · exact Nat.zero_lt_succ _
      exact Nat.succ_lt_succ (s (Nat.lt_succ_self _))
    rintro (_|i) h
    · exact ⟨Nat.zero_lt_succ _,ab⟩
    obtain ⟨l,r⟩ := k i (by simpa using h)
    exact ⟨Nat.succ_lt_succ l,r⟩
  | @cons_right b p q _ ih =>
    obtain ⟨f,s,k⟩ := ih
    refine ⟨fun i => f i+1,fun _ _ l => Nat.succ_lt_succ (s l),?_⟩
    intro i h
    obtain ⟨l,r⟩ := k i h
    exact ⟨Nat.succ_lt_succ l,r⟩

def live (w : Word) : Finset ℕ := w.toFinset.erase 0

@[simp] theorem mem_live : i ∈ live w ↔ i ≠ 0 ∧ i ∈ w := by
  simp [live]

def Palette (k : ℕ) (w : Word) : Prop := (live w).card ≤ k

private noncomputable def colour (p : Palette k w) (i : ℕ) : Option (Fin k) :=
  if h : i ∈ live w then some ((Fin.castLEEmb p) ((live w).equivFin ⟨i,h⟩)) else none

private theorem colour_inj (p : Palette k w) (h : i ∈ live w)
    (e : colour p i = colour p j) : i = j := by
  unfold colour at e
  rw [dif_pos h] at e
  split at e
  · exact congrArg Subtype.val ((live w).equivFin.injective
      ((Fin.castLEEmb p).injective (Option.some.inj e)))
  contradiction

private theorem colour_zero (p : Palette k w) (h : i ∈ w) : colour p i = none ↔ i = 0 := by
  unfold colour
  simp [h]

private abbrev Label (k : ℕ) := Option (Fin k) × Option (Fin k)

private noncomputable def tags (p : Palette k w) : List (Label k) :=
  List.ofFn fun i : Fin w.length => (colour p (i.val+3), colour p w[i.val])

private theorem tags_len (p : Palette k w) : (tags p).length = w.length := by
  simp [tags]

private theorem tags_get (p : Palette k w) (h : i < w.length) :
    (tags p)[i]'(by rw [tags_len];exact h) = (colour p (i+3),colour p w[i]) := by
  simp [tags]

private theorem tight_of_tags (p : Palette k w) (q : Palette k z)
    (m : List.SublistForall₂ Eq (tags p) (tags q)) : Tight w z := by
  obtain ⟨f,s,h⟩ := slots_of_match m
  have bd (i : ℕ) (hi : i < w.length) : f i < z.length := by
    rw [←tags_len q]
    exact (h i (by rw [tags_len];exact hi)).choose
  have hit (i : ℕ) (hi : i < w.length) :
      colour p (i+3) = colour q (f i+3) ∧
      colour p w[i] = colour q (z[f i]'(bd _ hi)) := by
    obtain ⟨_,e⟩ := h i (by rw [tags_len];exact hi)
    rw [tags_get p hi,tags_get q (bd _ hi)] at e
    exact Prod.mk.inj e
  have root (i : ℕ) (hi : i < w.length) :
      w[i] = 0 ↔ z[f i]'(bd _ hi) = 0 := by
    rw [←colour_zero p (List.getElem_mem hi),←colour_zero q (List.getElem_mem (bd _ hi)),
      (hit i hi).2]
  refine ⟨_,⟨s,s,fun _ => le_rfl,bd,?_⟩,root⟩
  intro i a hi l e
  have nz : z[f i]'(bd _ hi) ≠ 0 := fun d => by have := (root i hi).mpr d;omega
  apply colour_inj q (mem_live.mpr ⟨nz,List.getElem_mem _⟩)
  rw [←(hit i hi).2,e,(hit a (l.trans hi)).1]

theorem palette_wqo (k : ℕ) : {w | Palette k w}.PartiallyWellOrderedOn Tight := by
  have letters : (Set.univ : Set (Label k)).PartiallyWellOrderedOn Eq :=
    Set.finite_univ.partiallyWellOrderedOn
  have lists := letters.partiallyWellOrderedOn_sublistForall₂
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro x p
  obtain ⟨i,j,l,e⟩ := lists.exists_lt (f:=fun n => tags (p n)) (fun _ _ _ => Set.mem_univ _)
  exact ⟨i,j,l,tight_of_tags (p i) (p j) e⟩

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Tight.trans
#print axioms LogicUnity.CrossRepo.PointerCover.Tight.mono
#print axioms LogicUnity.CrossRepo.PointerCover.palette_wqo

