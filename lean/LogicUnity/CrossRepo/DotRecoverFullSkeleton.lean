import LogicUnity.CrossRepo.DotRecoverFullSplitData
namespace LogicUnity.CrossRepo.DotRecoverFullSkeleton
open Function DotRecoverFullPriority DotRecoverFullFamily DotRecoverFullSplitData DotRecoverFullAnchorUniform
variable {n m N M : ℕ}

abbrev Token (n : ℕ) := Sum ℕ (Fin n)

def values (a : Fin n→ℚ) (l : List (Token n)) : List ℚ :=
  l.map (Sum.elim (fun t : ℕ=>(t:ℚ)) a)

/-- Alignment is a purely syntactic invariant of two priority
words. After different tags comparison is already decided; after
equal tags or comparable window coordinates, recurse. Thus a
variable digit never needs comparison with an unrelated window
or a tag while a comparison is still undecided. -/
inductive Aligned (w : Fin n→ℕ) (v : Fin m→ℕ) : List (Token n)→List (Token m)→Prop
  | nil : Aligned w v [] []
  | tagDiff {t s : ℕ} {l r} : t≠s → Aligned w v (.inl t::l) (.inl s::r)
  | tagSame {t : ℕ} {l r} : Aligned w v l r → Aligned w v (.inl t::l) (.inl t::r)
  | field {i : Fin n} {j : Fin m} {l r} :
      w i=v j → Aligned w v l r → Aligned w v (.inr i::l) (.inr j::r)

def liftToken (f : Fin n→Fin N) : Token n→Token N := Sum.map id f

def liftWord (f : Fin n→Fin N) (l : List (Token n)) : List (Token N) :=
  l.map (liftToken f)

theorem aligned_lift {w : Fin n→ℕ} {v : Fin m→ℕ}
    {w' : Fin N→ℕ} {v' : Fin M→ℕ} {f : Fin n→Fin N} {g : Fin m→Fin M}
    (F : ∀ i,w i/2=w' (f i)) (G : ∀ j,v j/2=v' (g j))
    {l : List (Token n)} {r : List (Token m)} (A : Aligned w v l r) :
    Aligned w' v' (liftWord f l) (liftWord g r) := by
  induction A with
  | nil => exact .nil
  | tagDiff D => exact .tagDiff D
  | tagSame _ IH => exact .tagSame IH
  | field E _ IH =>
    exact .field ((F _).symm.trans ((congrArg (fun k=>k/2) E).trans (G _))) IH

/-- Translating each pair of aligned variable digits by the
common decoder of that window preserves the entire lexicographic
comparison. Tags remain literal naturals. -/
theorem lex_lift {w : Fin n→ℕ} {v : Fin m→ℕ}
    {f : Fin n→Fin N} {g : Fin m→Fin M}
    {a : Fin n→ℚ} {b : Fin m→ℚ} {a' : Fin N→ℚ} {b' : Fin M→ℚ}
    (k : ℕ) (r₀ : ℚ) (F : ∀ i,a' (f i)=decode k r₀ (w i) (a i))
    (G : ∀ j,b' (g j)=decode k r₀ (v j) (b j))
    {l : List (Token n)} {r : List (Token m)} (A : Aligned w v l r) :
    lexG (values a' (liftWord f l)) (values b' (liftWord g r)) ↔
      lexG (values a l) (values b r) := by
  induction A with
  | nil => rfl
  | @tagDiff t s l r D =>
    have E : (t:ℚ) ≠ (s:ℚ) := by exact_mod_cast D
    simp [values,liftWord,liftToken,lexG,E]
  | tagSame _ IH =>
    simpa [values,liftWord,liftToken,lexG] using IH
  | field E _ IH =>
    simp only [values,liftWord,List.map_cons,liftToken,Sum.map_inr,Sum.elim_inr,lexG] at IH ⊢
    rw [F,G,E,(decode_mono k r₀ _).lt_iff_lt,(decode_mono k r₀ _).injective.eq_iff,IH]

/-- The resulting words compare identically if rational digit
values are replaced by values in any linear order that preserves
the relative order of tags, and preserves order/equality
coordinatewise in each common window. This is the final abstract
step before inserting actual ordinal critical-name digits. -/
def evaluate {β : Type*} (tag : ℕ→β) (field : Fin n→β) (l : List (Token n)) : List β :=
  l.map (Sum.elim tag field)

theorem lex_evaluate {β : Type*} [LinearOrder β] {w : Fin n→ℕ} {v : Fin m→ℕ}
    {a : Fin n→ℚ} {b : Fin m→ℚ} (tag : ℕ→β) (F : StrictMono tag)
    (c : Fin n→β) (d : Fin m→β)
    (H : ∀ i j,w i=v j → (c i<d j↔a i<b j) ∧ (c i=d j↔a i=b j))
    {l : List (Token n)} {r : List (Token m)} (A : Aligned w v l r) :
    lexG (evaluate tag c l) (evaluate tag d r) ↔ lexG (values a l) (values b r) := by
  induction A with
  | nil => rfl
  | @tagDiff t s l r D =>
    have E : (t:ℚ) ≠ (s:ℚ) := by exact_mod_cast D
    simp only [evaluate,values,List.map_cons,Sum.elim_inl,lexG,F.lt_iff_lt,F.injective.eq_iff,D,
      false_and,or_false,E]
    exact_mod_cast (Iff.rfl : t<s ↔ t<s)
  | tagSame _ IH => simpa [evaluate,values,lexG] using IH
  | field E _ IH =>
    simp only [evaluate,values,List.map_cons,Sum.elim_inr,lexG] at IH ⊢
    rw [(H _ _ E).1,(H _ _ E).2,IH]

#print axioms aligned_lift
#print axioms lex_lift
#print axioms lex_evaluate
end LogicUnity.CrossRepo.DotRecoverFullSkeleton
