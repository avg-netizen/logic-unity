import LogicUnity.CrossRepo.DotRecoverFullUniversalTerms
namespace LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction
open Function Ordinal Order DotRecoverFullDigits DotRecoverFullUniversalTerms
universe u v

def rename (f : ℕ→ℕ) : (h : ℕ)→Term h→Term h
  | 0,n => n
  | _+1,.inl n => .inl n
  | h+1,.inr (t,l) => .inr (f t,l.map (rename f h))

theorem rename_below {f : ℕ→ℕ} (F : StrictMono f) (h t : ℕ) (a : Term h)
    (H : Below h t a) : Below h (f t) (rename f h a) := by
  cases h with
  | zero => trivial
  | succ h =>
    rcases a with n|⟨s,l⟩
    · trivial
    · exact F H

theorem rename_valid {f : ℕ→ℕ} (F : StrictMono f) (h : ℕ) :
    ∀ a : Term h,Valid h a→Valid h (rename f h a) := by
  induction h with
  | zero => intro a _;trivial
  | succ h IH =>
    rintro (n|⟨t,l⟩) H
    · trivial
    · intro a A
      obtain ⟨b,B,rfl⟩:=List.mem_map.mp A
      exact ⟨IH b (H b B).1,rename_below F h t b (H b B).2⟩

theorem compare_eq (C : Cuts.{u}) (D : Cuts.{v}) (h : ℕ) (a b : Term h)
    (A : Valid h a) (B : Valid h b) :
    value C h a=value C h b↔value D h a=value D h b := by
  have L := compare_values C D h a b A B
  have R := compare_values C D h b a B A
  constructor
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>((R.mpr H).ne E.symm))) (le_of_not_gt (fun H=>(L.mpr H).ne E))
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>((R.mp H).ne E.symm))) (le_of_not_gt (fun H=>(L.mp H).ne E))

/-- The arithmetic-tree action itself is independent of the
realizing sequence of ordinal cuts, even for arbitrary families
of increasing index actions. -/
theorem signed_transfer (C : Cuts.{u}) (D : Cuts.{v}) (h : ℕ)
    {ι K : Type*} (x : ι→Term h) (V : ∀ i,Valid h (x i))
    (f : K→ℕ→ℕ) (F : ∀ k,StrictMono (f k)) :
    (∀ i j,value C h (x i)<value C h (x j)↔value D h (x i)<value D h (x j)) ∧
      ∀ k i j,value C h (rename (f k) h (x i))=value C h (x j) ↔
        value D h (rename (f k) h (x i))=value D h (x j) :=
  ⟨fun i j=>compare_values C D h _ _ (V i) (V j),
    fun k i j=>compare_eq C D h _ _ (rename_valid (F k) h _ (V i)) (V j)⟩

/-- If a map commutes with all ordinal arithmetic operations
and sends each named base to the specified new name, it sends
every finite radix tree to its syntactic renaming. This lemma
records the exact interface needed of actual rank embeddings. -/
structure MapLaws (C : Cuts.{u}) (D : Cuts.{v}) (f : ℕ→ℕ) (g : Ordinal.{u}→Ordinal.{v}) : Prop where
  nat : ∀ n : ℕ,g n=n
  base : ∀ n,g (C.B n)=D.B (f n)
  plus : ∀ a b,g (a+b)=g a+g b
  times : ∀ a b,g (a*b)=g a*g b

theorem map_pow {C : Cuts.{u}} {D : Cuts.{v}} {f : ℕ→ℕ}
    {g : Ordinal.{u}→Ordinal.{v}} (H : MapLaws C D f g) (a : Ordinal.{u}) (n : ℕ) :
    g (a^n)=g a^n := by
  induction n with
  | zero =>
    simpa using H.nat 1
  | succ n IH => rw [pow_succ,H.times,IH,pow_succ]

theorem map_encode {C : Cuts.{u}} {D : Cuts.{v}} {f : ℕ→ℕ}
    {g : Ordinal.{u}→Ordinal.{v}} (H : MapLaws C D f g) (B : Ordinal.{u}) (l : List Ordinal.{u}) :
    g (encode B l)=encode (g B) (l.map g) := by
  induction l with
  | nil =>
    simpa [encode] using H.nat 0
  | cons a l IH =>
    rw [encode,H.plus,H.times,map_pow H,IH,List.map_cons,encode,List.length_map]

theorem map_value {C : Cuts.{u}} {D : Cuts.{v}} {f : ℕ→ℕ}
    {g : Ordinal.{u}→Ordinal.{v}} (H : MapLaws C D f g) (h : ℕ) :
    ∀ a : Term h,g (value C h a)=value D h (rename f h a) := by
  induction h with
  | zero =>
    intro a
    exact H.nat (show ℕ from a)
  | succ h IH =>
    rintro (n|⟨t,l⟩)
    · exact H.nat n
    · simp only [value,rename,H.plus,map_pow H,map_encode H,H.base,List.length_map]
      congr 2
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro a A
      exact IH a

#print axioms rename_valid
#print axioms signed_transfer
#print axioms map_value
end LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction
