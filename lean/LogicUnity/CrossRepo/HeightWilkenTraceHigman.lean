import LogicUnity.CrossRepo.HeightWilkenTraceProduct

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

variable {α β γ : Type 1} {E : α → α → Prop} {F : β → β → Prop}
variable {S T : Set α} {U : Set β}

/-!
# A quantitative form of Higman's lemma

In a word which avoids a fixed nonempty pattern, split at the first
possible match for its head. Everything before the split lies over
a smaller alphabet. If there is a match then everything after it
avoids the shorter pattern. Each residual is bounded below the
epsilon assigned to the full alphabet.
-/

def Words (S : Set α) := {xs : List α | ∀ x ∈ xs, x ∈ S}

inductive Scattered (E : α → α → Prop) : List α → List α → Prop
  | nil {ys} : Scattered E [] ys
  | skip {xs ys z} : Scattered E xs ys → Scattered E xs (z::ys)
  | take {xs ys p q} : E p q → Scattered E xs ys → Scattered E (p::xs) (q::ys)

variable {xs ys zs ws : List α} {p q : α}

theorem Words.parts (h : p::xs ∈ Words S) : p ∈ S ∧ xs ∈ Words S :=
  ⟨h _ (List.mem_cons_self ..), fun _ hx => h _ (List.mem_cons_of_mem _ hx)⟩

theorem Words.cons (hp : p ∈ S) (h : xs ∈ Words S) : p::xs ∈ Words S := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hp
  · exact h _ hz

theorem Scattered.preface (zs : List α) (h : Scattered E xs ys) :
    Scattered E xs (zs ++ ys) := by
  induction zs with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

theorem Scattered.append (h : Scattered E xs ys) (g : Scattered E zs ws) :
    Scattered E (xs ++ zs) (ys ++ ws) := by
  induction h with
  | nil => exact g.preface _
  | skip _ ih => exact .skip ih
  | take a _ ih => exact .take a ih

def stitch (t : List α × α × List α) : List α := t.1 ++ t.2.1 :: t.2.2

theorem stitch_mono {u v : List α × α × List α}
    (h : Both (Scattered E) (Both E (Scattered E)) u v) :
    Scattered E (stitch u) (stitch v) := h.1.append (.take h.2.1 h.2.2)

theorem first_match (m : ys ∈ Words S) (no : ¬ Scattered E (p::xs) ys) :
    ys ∈ Words (Rest E S p) ∨
      ys ∈ stitch '' (Words (Rest E S p) ×ˢ S ×ˢ Rest (Scattered E) (Words S) xs) := by
  induction ys with
  | nil => exact Or.inl (by simp [Words])
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := Words.parts m
    by_cases a : E p y
    · exact Or.inr ⟨([],y,ys),⟨by simp [Words],hy,ht,fun g => no (.take a g)⟩,rfl⟩
    have b : y ∈ Rest E S p := ⟨hy,a⟩
    rcases ih ht (fun g => no (.skip g)) with q|⟨⟨l,z,r⟩,⟨g,h⟩,rfl⟩
    · exact Or.inl (Words.cons b q)
    · exact Or.inr ⟨(y::l,z,r),⟨Words.cons b g,h⟩,rfl⟩

theorem Budget.words (h : Budget E S a) : Budget (Scattered E) (Words S) (wordSize a) := by
  induction h with
  | @step S a r l t ih =>
    apply of_rest
    intro xs hx
    induction xs with
    | nil =>
      exact ⟨0,epsilon_pos _,(empty _).subset (fun _ h => (h.2 .nil).elim)⟩
    | cons p xs ih' =>
      obtain ⟨hp,hs⟩ := Words.parts hx
      obtain ⟨b,bw,w⟩ := ih' hs
      have tail := ih ⟨p,hp⟩
      have z := tail.product ((step r l t).product w)
      have pair := z.onto (E := Scattered E) (S := stitch '' _) stitch
        (fun _ h => h) (fun _ _ _ _ h => stitch_mono h)
      have g := wordSize_strict (l ⟨p,hp⟩)
      refine ⟨_,mix_below_word g (product_below_word g (product_below_word (lt_wordSize a) bw)),
        (tail.union pair).subset ?_⟩
      exact fun _ h => first_match h.1 h.2

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.first_match
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.words

