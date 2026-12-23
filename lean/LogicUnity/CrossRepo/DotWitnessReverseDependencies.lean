import LogicUnity.CrossRepo.DotWitnessReversePinned

namespace LogicUnity.CrossRepo.DotWitnessReverseDependencies

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RawBLPWellFormed RawOrderedCopy
open AppDyadicCritical (Leveled)
open RealizeTapeRecognition RealizeCompletion RoadmapFront DotWitnessReversePinned
open RealizeTapePointwise (pointwise_iff read_pos read_lt)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys us : List ℕ} {H : Leveled}

def changed (xs ys : List ℕ) (i : ℕ) : Prop :=
  i < xs.length ∧ read xs i ≠ read ys i

/-- A downshift of i forces the downshift of j if a row sees both or
if the new value at i would otherwise cross the old value at j. Equal
coordinates are not propagated, even through shared row pins. -/
def dependency (P : Pat) (xs ys : List ℕ) (i j : ℕ) : Prop :=
  changed xs ys i ∧ changed xs ys j ∧
    ((∃ r ∈ P, i ∈ r.1 ∧ j ∈ r.1) ∨ (j < i ∧ read ys i ≤ read xs j))

def mix (xs ys : List ℕ) (takeLower : ℕ → Bool) : List ℕ :=
  (List.range xs.length).map (fun i => if takeLower i then read ys i else read xs i)

theorem mix_len (xs ys : List ℕ) (takeLower : ℕ → Bool) :
    (mix xs ys takeLower).length = xs.length := by simp [mix]

theorem read_mix (takeLower : ℕ → Bool) {i : ℕ} (I : i < xs.length) :
    read (mix xs ys takeLower) i = if takeLower i then read ys i else read xs i := by
  rw [read_pos (by simpa only [mix_len] using I : i < (mix xs ys takeLower).length)]
  simp [mix]

theorem mix_le (c : ℕ → Bool) (Le : ys ⊑ xs) : mix xs ys c ⊑ xs := by
  rw [pointwise_iff (mix_len _ _ _),mix_len]
  intro i I
  rw [read_mix c I]
  split
  · exact (pointwise_iff Le.length_eq).mp Le i (I.trans_eq Le.length_eq.symm)
  · exact le_rfl

theorem mix_admitted (X : Admitted P xs) (Y : Admitted P ys) (Le : ys ⊑ xs)
    (c : ℕ → Bool)
    (Rows : ∀ r ∈ P, ∃ b : Bool, ∀ i ∈ r.1, changed xs ys i → c i = b)
    (Order : ∀ i j, i < j → j < xs.length → read ys j ≤ read xs i → c j = true → c i = true) :
    Admitted P (mix xs ys c) := by
  refine ⟨X.valid,(mix_len _ _ _).trans X.length,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j I J L
    rw [←read_pos I,←read_pos J]
    rw [mix_len] at I J
    rw [read_mix c I,read_mix c J]
    have Iy : j < ys.length := J.trans_eq Le.length_eq.symm
    cases Ci : c i <;> cases Cj : c j
    · exact read_lt X.sorted L J
    · exact lt_of_not_ge (fun R => by have hu := Order i j L J R Cj; simp [Ci] at hu)
    · exact ((pointwise_iff Le.length_eq).mp Le i (I.trans_eq Le.length_eq.symm)).trans_lt
        (read_lt X.sorted L J)
    · exact read_lt Y.sorted L Iy
  · intro r R
    obtain ⟨b,B⟩ := Rows r R
    have key (i : ℕ) (I : i ∈ r.1) :
        read (mix xs ys c) i = if b then read ys i else read xs i := by
      have L : i < xs.length := by
        obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp R
        have a := (X.valid.rows j J).entry_le I
        rw [X.length]
        omega
      rw [read_mix c L]
      by_cases E : read xs i = read ys i
      · simp [E]
      · rw [B i I ⟨L,E⟩]
    cases b with
    | false =>
      have M : r.1.map (read (mix xs ys c)) = r.1.map (read xs) := by
        apply List.map_congr_left
        intro i I
        simpa using key i I
      change (RealizeRowSolver.witness (r.1.map (read (mix xs ys c))) r.2).isSome = true
      rw [M]
      exact X.rows r R
    | true =>
      have M : r.1.map (read (mix xs ys c)) = r.1.map (read ys) := by
        apply List.map_congr_left
        intro i I
        simpa using key i I
      change (RealizeRowSolver.witness (r.1.map (read (mix xs ys c))) r.2).isSome = true
      rw [M]
      exact Y.rows r R

/-- Each changed coordinate of every strict old dominator of an escaping
reply must lead to a changed pin of the selected row. This is a genuine
row-dependency and order-crossing obstruction, not a numerical scan. -/
theorem escape_dependency (s : Step P k) (X : Admitted P xs) (Y : Admitted P ys)
    (Le : ys ⊑ xs) (F : s.Escapes H xs us) {i : ℕ} (I : changed xs ys i) :
    ∃ j ∈ (P[k]'s.fit).1, changed xs ys j ∧ Relation.ReflTransGen (dependency P xs ys) i j := by
  classical
  by_contra! N
  let c : ℕ → Bool := fun j => decide (Relation.ReflTransGen (dependency P xs ys) i j)
  have RowLock : ∀ r ∈ P, ∃ b : Bool, ∀ j ∈ r.1, changed xs ys j → c j = b := by
    intro r R
    by_cases A : ∃ a ∈ r.1, changed xs ys a ∧ c a = true
    · obtain ⟨a,A,Xa,Ca⟩ := A
      refine ⟨true,fun j J Xj => ?_⟩
      have Ca' := of_decide_eq_true Ca
      exact decide_eq_true (Ca'.tail ⟨Xa,Xj,.inl ⟨r,R,A,J⟩⟩)
    · refine ⟨false,fun j J Xj => ?_⟩
      cases Q : c j
      · rfl
      · exact (A ⟨j,J,Xj,Q⟩).elim
  have OrderLock : ∀ a b, a < b → b < xs.length → read ys b ≤ read xs a →
      c b = true → c a = true := by
    intro a b A B E CB
    have XA : read xs a ≠ read ys a := by
      intro Q
      exact (not_lt_of_ge (E.trans_eq Q)) (read_lt Y.sorted A (B.trans_eq Le.length_eq.symm))
    have XB : read xs b ≠ read ys b := by
      intro Q
      exact (not_lt_of_ge (Q.trans_le E)) (read_lt X.sorted A B)
    exact decide_eq_true ((of_decide_eq_true CB).tail
      ⟨⟨B,XB⟩,⟨A.trans B,XA⟩,.inr ⟨A,E⟩⟩)
  have B := mix_admitted X Y Le c RowLock OrderLock
  have L := mix_le c Le
  have Different : mix xs ys c ≠ xs := by
    intro E
    have V := congrArg (fun u => read u i) E
    rw [read_mix c I.1,if_pos (decide_eq_true Relation.ReflTransGen.refl : c i = true)] at V
    exact I.2 V.symm
  have Keep : PinAgreement s xs (mix xs ys c) := by
    intro j J
    have bound := (s.valid.rows k s.fit).entry_le J
    have Pj : j < xs.length := by rw [X.length]; have := s.fit; omega
    rw [read_mix c Pj]
    split
    · rename_i Yes
      by_contra E
      exact N j J ⟨Pj,E⟩ (of_decide_eq_true Yes)
    · rfl
  obtain ⟨vs,G,W⟩ := lower_requests_same_word s B L Keep F.1
  exact F.2 _ B L Different vs G W

#print axioms mix_admitted
#print axioms escape_dependency
end LogicUnity.CrossRepo.DotWitnessReverseDependencies
