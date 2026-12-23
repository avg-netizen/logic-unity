import LogicUnity.CrossRepo.DotRecoverFullPriorityList
import LogicUnity.CrossRepo.DotRecoverFullDigits

namespace LogicUnity.CrossRepo.DotRecoverFullPriority
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [LinearOrder β]
def lexG : List β→List β→Prop
  | a::s,b::t => a<b ∨ a=b ∧ lexG s t
  | _,_ => False

namespace SignOrder
variable (S : SignOrder ι)

/-- A decisive coordinate is exactly the first differing position
in any full priority-ordered list. The ordered digits may live in
any other linear order, not only in the rationals of the original
comparison. -/
theorem list_lex_exact {l : List ι} (P : l.Pairwise S.beats)
    {a b : ι→β} {i : ι} (I : i∈l) (N : a i≠b i)
    (H : ∀ j∈l,a j≠b j→j≠i→S.beats i j) :
    lexG (l.map a) (l.map b) ↔ a i<b i := by
  induction l with
  | nil => simp at I
  | cons j l IH =>
    obtain ⟨Cross,Rest⟩ := List.pairwise_cons.mp P
    rcases eq_or_ne j i with rfl|J
    · simp [lexG,N]
    · have M := (List.mem_cons.mp I).resolve_left J.symm
      have E : a j=b j := by
        by_contra K
        exact (S.beats_asymm (Cross i M)) (H j (by simp) K J)
      simp only [List.map_cons,lexG,E,lt_irrefl,false_or,true_and]
      exact IH Rest M (fun j K E J=>H j (List.mem_cons_of_mem _ K) E J)

theorem permutation_lex_exact {a b : ι→β} {i : ι} (N : a i≠b i)
    (H : ∀ j,a j≠b j→j≠i→S.beats i j) :
    lexG (S.permutation.map a) (S.permutation.map b) ↔ a i<b i :=
  S.list_lex_exact S.permutation_order (S.permutation_members i) N (fun j _=>H j)

theorem lexG_ord (l r : List Ordinal.{u}) :
    lexG l r ↔ DotRecoverFullDigits.lex l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l IH =>
    cases r with
    | nil => rfl
    | cons b r => simp only [lexG,DotRecoverFullDigits.lex,IH]

#print axioms list_lex_exact
#print axioms permutation_lex_exact
end SignOrder
end LogicUnity.CrossRepo.DotRecoverFullPriority
