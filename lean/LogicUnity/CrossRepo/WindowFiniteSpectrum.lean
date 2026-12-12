import LogicUnity.CrossRepo.WindowOrder
import LogicUnity.CrossRepo.WindowAtlas
import Proofs.N61.CoreExtraction

/-! Coherent finite windows admit ordinal labels when the realizations of
each fixed slot have finite future spectrum.  Preservation of finite signed
minimal witnesses supplies that hypothesis by the finite-minima theorem.
The construction is semantic: no decision procedure for minimality is assumed
or extracted. -/
namespace LogicUnity.CrossRepo.Window.Machine

open Ordinal OriginalProblems.Patterns Proofs.N61
private abbrev O := Ordinal.{0}

/-- A value appears arbitrarily far along a sequence. -/
def Recurrent (f : ℕ → O) (a : O) : Prop :=
  ∀ N, ∃ k, N ≤ k ∧ f k = a

/-- The least recurrent value, expressed without a choice of subsequence. -/
def TailMinimum (f : ℕ → O) (a : O) : Prop :=
  (∃ N, ∀ k, N ≤ k → a ≤ f k) ∧ Recurrent f a

private theorem finite_tail_bound {α : Type*} (s : Finset α) (P : α → ℕ → Prop) :
    (∀ a ∈ s, ∃ N, ∀ k, N ≤ k → P a k) →
    ∃ N, ∀ k, N ≤ k → ∀ a ∈ s, P a k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    intro h
    obtain ⟨A, hA⟩ := h a (by simp)
    obtain ⟨B, hB⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max A B, ?_⟩
    intro k hk b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hA k ((le_max_left A B).trans hk)
    · exact hB k ((le_max_right A B).trans hk) b hb

theorem finite_range_recurrent {f : ℕ → O} (hf : (Set.range f).Finite) :
    ∃ a, Recurrent f a := by
  classical
  by_contra hn
  have avoid : ∀ a ∈ hf.toFinset, ∃ N, ∀ k, N ≤ k → f k ≠ a := by
    intro a _
    have h : ¬ Recurrent f a := fun h => hn ⟨a,h⟩
    simpa only [Recurrent, not_forall, not_exists, not_and] using h
  obtain ⟨N,hN⟩ := finite_tail_bound hf.toFinset (fun a k => f k ≠ a) avoid
  exact hN N le_rfl (f N) (by simp) rfl

theorem finite_range_tailMinimum {f : ℕ → O} (hf : (Set.range f).Finite) :
    ∃ a, TailMinimum f a := by
  classical
  let s := hf.toFinset.filter (Recurrent f)
  have hs : s.Nonempty := by
    obtain ⟨a,ha⟩ := finite_range_recurrent hf
    obtain ⟨k,_,hk⟩ := ha 0
    refine ⟨a,Finset.mem_filter.mpr ⟨?_,ha⟩⟩
    exact hf.mem_toFinset.mpr ⟨k,hk⟩
  let a := s.min' hs
  have ha : a ∈ s := Finset.min'_mem s hs
  have recur : Recurrent f a := (Finset.mem_filter.mp ha).2
  let lower := hf.toFinset.filter (· < a)
  have avoid : ∀ b ∈ lower, ∃ N, ∀ k, N ≤ k → f k ≠ b := by
    intro b hb
    obtain ⟨hb,ba⟩ := Finset.mem_filter.mp hb
    have hn : ¬ Recurrent f b := by
      intro h
      have bs : b ∈ s := Finset.mem_filter.mpr ⟨hb,h⟩
      exact (not_lt_of_ge (Finset.min'_le s b bs)) ba
    simpa only [Recurrent, not_forall, not_exists, not_and] using hn
  obtain ⟨N,hN⟩ := finite_tail_bound lower (fun b k => f k ≠ b) avoid
  refine ⟨a,⟨N,?_⟩,recur⟩
  intro k hk
  apply le_of_not_gt
  intro hlt
  exact hN k hk (f k) (Finset.mem_filter.mpr ⟨by simp,hlt⟩) rfl

theorem TailMinimum.unique {f : ℕ → O} {a b : O}
    (ha : TailMinimum f a) (hb : TailMinimum f b) : a = b := by
  obtain ⟨A,hA⟩ := ha.1
  obtain ⟨B,hB⟩ := hb.1
  obtain ⟨k,hk,ek⟩ := hb.2 A
  obtain ⟨l,hl,el⟩ := ha.2 B
  exact le_antisymm (ek ▸ hA k hk) (el ▸ hB l hl)

theorem TailMinimum.shift {f : ℕ → O} {a : O}
    (ha : TailMinimum f a) (m : ℕ) : TailMinimum (fun k => f (m+k)) a := by
  obtain ⟨A,hA⟩ := ha.1
  refine ⟨⟨A,fun k hk => hA _ (by omega)⟩,?_⟩
  intro N
  obtain ⟨k,hk,ek⟩ := ha.2 (m+N)
  refine ⟨k-m,by omega,?_⟩
  have e : m+(k-m) = k := by omega
  simpa only [e] using ek

theorem TailMinimum.lt {f g : ℕ → O} {a b : O}
    (ha : TailMinimum f a) (hb : TailMinimum g b)
    (h : ∀ k, f k < g k) : a < b := by
  obtain ⟨N,hN⟩ := ha.1
  obtain ⟨k,hk,ek⟩ := hb.2 N
  exact (hN k hk).trans_lt ((h k).trans_eq ek)

/-- Finite future spectra give simultaneous ordinal labels.  Strictness is
preserved by taking a late occurrence of the upper slot's tail minimum. -/
theorem finite_spectrum_labels {D : Machine} {size : ℕ → ℕ}
    (C : D.Coherent size) (value : ℕ → ℕ → O)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (finite : ∀ n i, i < size n →
      (Set.range (fun m => value (n+m) (D.lift n i m))).Finite) :
    ∃ v, D.Labels size v := by
  classical
  let seq (n i : ℕ) (m : ℕ) := value (n+m) (D.lift n i m)
  have minima (n i : ℕ) (hi : i < size n) : ∃ a, TailMinimum (seq n i) a :=
    finite_range_tailMinimum (finite n i hi)
  let v (n i : ℕ) := if hi : i < size n then (minima n i hi).choose else (0 : O)
  have hv (n i : ℕ) (hi : i < size n) : TailMinimum (seq n i) (v n i) := by
    dsimp only [v]
    rw [dif_pos hi]
    exact (minima n i hi).choose_spec
  refine ⟨v,⟨?_,?_⟩⟩
  · intro n i j hj ij
    apply (hv n i (ij.trans hj)).lt (hv n j hj)
    intro m
    exact order _ _ _ (C.valid n j m hj) (C.mono n i j m hj ij)
  · intro n i m hi
    have hm := hv (n+m) (D.lift n i m) (C.valid n i m hi)
    have e : seq (n+m) (D.lift n i m) = fun k => seq n i (m+k) := by
      funext k
      dsimp only [seq]
      rw [C.comp n i m k hi, Nat.add_assoc]
    rw [e] at hm
    exact hm.unique ((hv n i hi).shift m)

theorem finite_spectrum_ranked {D : Machine} {size : ℕ → ℕ}
    (C : D.Coherent size) (value : ℕ → ℕ → O)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (finite : ∀ n i, i < size n →
      (Set.range (fun m => value (n+m) (D.lift n i m))).Finite) :
    D.Ranked size := by
  obtain ⟨v,hv⟩ := finite_spectrum_labels C value order finite
  exact hv.ranked C

/-- A fixed coordinate in signed minimal realizations of one finite diagram
can take only finitely many ordinal values. -/
theorem minimal_coordinate_spectrum {R : Rows} {r m : ℕ} {additive : Bool}
    (d : SignedDiagram r m) (p : Fin m) (f : ℕ → Fin m → O)
    (hf : ∀ k, SignedMinimal R r additive d (f k)) :
    (Set.range (fun k => f k p)).Finite := by
  apply ((finitely_many_signed_minima R r additive d).image
    (fun g : Fin m → O => g p)).subset
  rintro x ⟨k,rfl⟩
  exact ⟨f k,hf k,rfl⟩

/-- Every slot's future values belong to minimal realizations of one fixed
finite signed diagram.  These realizations need not be unique. -/
theorem minimal_witness_ranked {D : Machine} {size : ℕ → ℕ} {R : Rows}
    (C : D.Coherent size) (value : ℕ → ℕ → O)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (witness : ∀ n i, i < size n → ∃ m, ∃ d : SignedDiagram 1 m,
      ∃ p : Fin m, ∃ f : ℕ → Fin m → O,
        (∀ k, SignedMinimal R 1 true d (f k)) ∧
        (∀ k, f k p = value (n+k) (D.lift n i k))) :
    D.Ranked size := by
  apply finite_spectrum_ranked C value order
  intro n i hi
  obtain ⟨m,d,p,f,hf,e⟩ := witness n i hi
  have hrange : (fun k => value (n+k) (D.lift n i k)) = fun k => f k p := by
    funext k
    exact (e k).symm
  rw [hrange]
  exact minimal_coordinate_spectrum d p f hf

/-- Each slot belongs to a fixed finite source subchart whose whole image
remains a signed minimal realization after every future placement.  The
chosen diagram and source addresses do not change with the future width. -/
def PreservesMinimalWitnesses (D : Machine) (size : ℕ → ℕ)
    (value : ℕ → ℕ → O) (R : Rows) : Prop :=
  ∀ n i, i < size n → ∃ m, ∃ d : SignedDiagram 1 m,
    ∃ addresses : Fin m → ℕ, ∃ p : Fin m,
      (∀ q, addresses q < size n) ∧ addresses p = i ∧
      ∀ k, SignedMinimal R 1 true d
        (fun q => value (n+k) (D.lift n (addresses q) k))

/-- Preservation of finite minimal subcharts supplies a global rank for
every valid cut.  Minimality remains a semantic, potentially noncomputable
condition; the theorem does not assume that it is decidable. -/
theorem protected_minima_ranked {D : Machine} {size : ℕ → ℕ} {R : Rows}
    (C : D.Coherent size) (value : ℕ → ℕ → O)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (preserved : D.PreservesMinimalWitnesses size value R) : D.Ranked size := by
  apply minimal_witness_ranked C value order
  intro n i hi
  obtain ⟨m,d,addresses,p,_,ep,hp⟩ := preserved n i hi
  refine ⟨m,d,p,(fun k q => value (n+k) (D.lift n (addresses q) k)),hp,?_⟩
  intro k
  dsimp only
  rw [ep]

/-- The diagram and its witness may vary with the destination width.  A
single bound on their size along each slot orbit still makes its value
spectrum finite.  The bound may depend on the starting width and slot. -/
theorem bounded_witness_ranked {D : Machine} {size : ℕ → ℕ} {R : Rows}
    (C : D.Coherent size) (value : ℕ → ℕ → O)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (bounded : ∀ n i, i < size n → ∃ b, ∀ k,
      value (n+k) (D.lift n i k) ∈ pool R b) : D.Ranked size := by
  apply finite_spectrum_ranked C value order
  intro n i hi
  obtain ⟨b,hb⟩ := bounded n i hi
  apply (pool R b).finite_toSet.subset
  rintro a ⟨k,rfl⟩
  exact hb k

end LogicUnity.CrossRepo.Window.Machine
