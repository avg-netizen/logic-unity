import LogicUnity.CrossRepo.ReflectionPumpConcatenation

/-! A five-piece sum can carry a single bracket relation across two
marked parts. Fiber games with unchanged indices preserve this
extra relation, including all legal signed arities. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.BracketGames

open TaggedSumGame VaryingSumGame

def Brace {I : Type*} {U : I → Type*} [LT I] [∀ i, LT (U i)]
    (head roof : I) (xs : List (Pos U)) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    (xs.map Pos.idx).head?=some head ∧ (xs.map Pos.idx).getLast?=some roof

def bracedRows {I : Type*} {U : I → Type*} [LT I] [∀ i, LT (U i)]
    (R : ∀ i, List (U i) → ℕ → Prop) (head roof : I)
    (xs : List (Pos U)) (l : ℕ) : Prop :=
  rows R xs l ∨ Brace head roof xs l

section
variable {I : Type*} [LinearOrder I] {U V : I → Type*} [∀ i, LT (U i)] [∀ i, LT (V i)]
variable {R : ∀ i, List (U i) → ℕ → Prop} {S : ∀ i, List (V i) → ℕ → Prop}

theorem Hist.braced_atomic {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) d n a b) (left right : I) :
    Atomic (bracedRows R left right) (bracedRows S left right) a b := by
  have atom := h.atomic
  refine ⟨atom.1,atom.2.1,?_⟩
  intro k l ids
  apply or_congr (atom.2.2 k l ids)
  unfold Brace
  simp only [List.length_ofFn]
  apply and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · rw [List.pairwise_iff_getElem,List.pairwise_iff_getElem]
    constructor
    · intro p i j hi hj ij
      have ff := p i j (by simpa only [List.length_ofFn] using hi)
        (by simpa only [List.length_ofFn] using hj) ij
      rw [List.getElem_ofFn,List.getElem_ofFn] at ff ⊢
      exact (atom.2.1 _ _).mp ff
    · intro p i j hi hj ij
      have ff := p i j (by simpa only [List.length_ofFn] using hi)
        (by simpa only [List.length_ofFn] using hj) ij
      rw [List.getElem_ofFn,List.getElem_ofFn] at ff ⊢
      exact (atom.2.1 _ _).mpr ff
  · have eq : (List.ofFn (a ∘ ids)).map Pos.idx=(List.ofFn (b ∘ ids)).map Pos.idx := by
      rw [List.map_ofFn,List.map_ofFn]
      exact congrArg List.ofFn (funext (fun i => h.idx (ids i)))
    rw [eq]

theorem Hist.braced_game {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) d n a b) (left right : I) :
    Game (bracedRows R left right) (bracedRows S left right) d a b := by
  induction d generalizing n with
  | zero => exact Hist.braced_atomic h left right
  | succ d ih =>
    refine ⟨Hist.braced_atomic h left right,?_,?_⟩
    · rintro ⟨i,x⟩
      obtain ⟨y,g⟩ := (h.games i).2.1 x
      exact ⟨⟨i,y⟩,ih (h.extend i x y g)⟩
    · rintro ⟨i,y⟩
      obtain ⟨x,g⟩ := (h.games i).2.2 y
      exact ⟨⟨i,x⟩,ih (h.extend i x y g)⟩

theorem braced_unpointed {d : ℕ} (left right : I)
    (games : ∀ i, Game (R i) (S i) d Fin.elim0 Fin.elim0) :
    Game (bracedRows R left right) (bracedRows S left right) d Fin.elim0 Fin.elim0 :=
  Hist.braced_game ⟨fun _ => 0,fun _ => Fin.elim0,fun _ => Fin.elim0,games,
    fun j => Fin.elim0 j⟩ left right

end
end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.BracketGames

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.BracketGames.braced_unpointed
