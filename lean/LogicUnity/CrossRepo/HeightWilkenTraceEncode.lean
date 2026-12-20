import LogicUnity.CrossRepo.HeightWilkenTraceRoom

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Encoding the complete portions of a marked path

A label is a trace before encoding, and a finite tuple of bounded
ordinals afterwards. A comparison of encodings supplies the original
gap matching, with each paired label compared by its tuple.
-/

universe u v
variable {α : Type u} {β : Type v}

theorem Gap.pullback {E : α → α → Prop} {F : β → β → Prop}
    {w z : List (ℕ × α)} (f : α → β)
    (c : ∀ a b, F (f a) (f b) → E a b)
    (h : Gap F (w.map (Prod.map id f)) (z.map (Prod.map id f))) : Gap E w z := by
  induction z generalizing w with
  | nil =>
    cases w with
    | nil => exact .nil
    | cons => cases h
  | cons p z ih =>
    obtain ⟨l,b⟩ := p
    cases w with
    | nil => exact .nil
    | cons q w =>
      obtain ⟨k,a⟩ := q
      simp only [List.map_cons, Prod.map_apply, id_eq] at h
      cases h with
      | skip kl p => exact .skip kl (ih p)
      | take q p => exact .take (c _ _ q) (ih p)

def TagLE (N : ℕ) (s t : Trace) := tag N s ≤ tag N t

noncomputable def encodeTail (N : ℕ) (p : TailCode Trace) : TailCode (Tag N) :=
  (tag N p.1, p.2.map (Prod.map id (tag N)))

noncomputable def encodeSide (N : ℕ) (p : Side Trace) : Side (Tag N) :=
  (tag N p.1, encodeTail N p.2)

noncomputable def encode (N : ℕ) (p : Descriptor Trace) : Descriptor (Tag N) :=
  (encodeSide N p.1, p.2.map (Prod.map id (encodeSide N)))

theorem tail_of_encode {p q : TailCode Trace}
    (h : TailLE (· ≤ ·) (encodeTail N p) (encodeTail N q)) : TailLE (TagLE N) p q :=
  ⟨h.1, Gap.pullback (tag N) (fun _ _ t => t) h.2⟩

theorem side_of_encode {p q : Side Trace}
    (h : SideLE (· ≤ ·) (encodeSide N p) (encodeSide N q)) : SideLE (TagLE N) p q :=
  ⟨h.1, tail_of_encode h.2⟩

theorem descriptor_of_encode {p q : Descriptor Trace}
    (h : DescriptorLE (· ≤ ·) (encode N p) (encode N q)) : DescriptorLE (TagLE N) p q :=
  ⟨side_of_encode h.1, Gap.pullback (encodeSide N) (fun _ _ => side_of_encode) h.2⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Gap.pullback
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.descriptor_of_encode

