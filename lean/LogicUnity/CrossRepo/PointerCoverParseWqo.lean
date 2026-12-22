import LogicUnity.CrossRepo.PointerCoverParseCompare

/-!
# A decidable structural covering on the recognized tapes
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}

def source (B U : Pat) := (decode B U).getD .seed

theorem source_spec (g : Product.Segment T) (u : InLanguage T U) :
    decode (T 5) U = some (source (T 5) U) := by
  obtain ⟨_,a⟩ := Option.isSome_iff_exists.mp ((decode_spec g _).mpr u)
  rw [source,a]; rfl

theorem source_tape (g : Product.Segment T) (u : InLanguage T U) :
    (source (T 5) U).legal ∧ (source (T 5) U).tape T = U :=
  decoded g (source_spec g u)

/-- This relation uses the deterministic parse of the tape. We restrict
it to successful inputs. -/
def covers (B D U V : Pat) :=
  (decode B U).isSome && (decode D V).isSome && Mixed.test (source B U) (source D V)

theorem covers_iff : covers B D U V = true ↔
    (decode B U).isSome = true ∧ (decode D V).isSome = true ∧
    Mixed.Cover (source B U) (source D V) := by
  simp only [covers,Bool.and_eq_true,test_iff,and_assoc]

theorem covers_refl (u : (decode B U).isSome = true) : covers B B U U = true :=
  covers_iff.mpr ⟨u,u,.refl _⟩

theorem covers_trans {A W : Pat} (h : covers B D U V = true) (k : covers D A V W = true) :
    covers B A U W = true := by
  obtain ⟨a,_,f⟩ := covers_iff.mp h
  obtain ⟨_,b,g⟩ := covers_iff.mp k
  exact covers_iff.mpr ⟨a,b,f.trans g⟩

theorem covers_wqo (b f : ℕ → Pat) (u : ∀ i, (decode (b i) (f i)).isSome = true) :
    ∃ i j, i < j ∧ covers (b i) (b j) (f i) (f j) = true := by
  obtain ⟨i,j,l,h⟩ := Mixed.wqo fun i => source (b i) (f i)
  exact ⟨i,j,l,covers_iff.mpr ⟨u _,u _,h⟩⟩

theorem covers_mono (g : Jumps T F) (k : Jumps S G) (l : F ≤ G)
    (h : covers (T 5) (S 5) U V = true)
    (a : HasRankRaw U x) (b : HasRankRaw V y) : x ≤ y := by
  obtain ⟨u,v,d⟩ := covers_iff.mp h
  have r := source_spec g.toSegment ((decode_spec g.toSegment _).mp u)
  have t := source_spec k.toSegment ((decode_spec k.toSegment _).mp v)
  rw [← unique g r a,← unique k t b]
  exact (d.mono g).trans (Four.base g k l _)

theorem uniform_wqo (t : ℕ → ℕ → Pat) (f : ℕ → Pat)
    (g : ∀ i, Product.Segment (t i)) (v : ∀ i, InLanguage (t i) (f i)) :
    ∃ i j, i < j ∧ covers (t i 5) (t j 5) (f i) (f j) = true ∧
      ∀ F G, Jumps (t i) F → Jumps (t j) G → F ≤ G →
        ∀ x y : K, HasRankRaw (f i) x → HasRankRaw (f j) y → x ≤ y := by
  obtain ⟨i,j,l,h⟩ := covers_wqo (fun i => t i 5) f
    fun i => (decode_spec (g i) _).mpr (v i)
  exact ⟨i,j,l,h,fun _ _ a b z _ _ => covers_mono a b z h⟩

#print axioms source_tape
#print axioms covers_trans
#print axioms covers_wqo
#print axioms covers_mono
#print axioms uniform_wqo

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
