import LogicUnity.CrossRepo.PointerCoverWeighted

/-!
# A uniform covering for arbitrary words of moving blocks
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}

structure Plan (A : Type u) where
  start : ℕ
  index : ℕ → A
  word : Word

namespace Plan
variable {s t u : Plan A}

def legal (s : Plan A) := Allowed (lower s.start s.word)
def rows (b : A → Pat) (s : Plan A) := body 3 (b ∘ s.index) s.start s.word
def rank (f : A → K) (s : Plan A) := amount (f ∘ s.index) s.start s.word
def form (s : Plan A) := weighted s.start s.index s.word

def tags (R : A → A → Prop) (p q : Leaf A) : Prop := p.1=q.1 ∧ R p.2 q.2
def Emb (R : A → A → Prop) (s t : Plan A) := Term.Emb (tags R) s.form t.form

instance [DecidableRel R] : DecidableRel (tags R) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance [DecidableRel R] : DecidableRel (Emb R) :=
  fun s t => inferInstanceAs (Decidable (Term.Emb (tags R) s.form t.form))

theorem Emb.refl (r : ∀ a, R a a) (s : Plan A) : Emb R s s :=
  Term.Emb.refl (fun _ => ⟨rfl,r _⟩) _

theorem Emb.trans (tr : ∀ a b c, R a b → R b c → R a c) (x : Emb R s t) (y : Emb R t u) :
    Emb R s u :=
  Term.Emb.trans (fun _ _ _ h k => ⟨h.1.trans k.1,tr _ _ _ h.2 k.2⟩) x y

theorem wqo (w : WellQuasiOrdered R) (r : ∀ a, R a a)
    (tr : ∀ a b c, R a b → R b c → R a c) : WellQuasiOrdered (Emb R) := by
  have h : WellQuasiOrdered (tags R) := (Finite.wellQuasiOrdered (@Eq (Fin 3))).prod w
  exact fun x => Term.emb_wqo h (fun _ => ⟨rfl,r _⟩)
    (fun _ _ _ p q => ⟨p.1.trans q.1,tr _ _ _ p.2 q.2⟩) (fun i => (x i).form)

theorem Emb.le (c : Emb R s t) (g : ∀ a, 0 < f a) (m : ∀ a b, R a b → f a ≤ f b) :
    s.rank f ≤ t.rank f := by
  have k : ∀ p q, tags R p q → amountOf f p ≤ amountOf f q := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨e,u⟩
    change i=j at e
    subst j
    dsimp only [amountOf]
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact m _ _ u
  have z := Term.Emb.value_le k c
  unfold form at z
  rw [weighted_val (fun _ _ => g _),weighted_val (fun _ _ => g _)] at z
  exact z

theorem solid (stock : ∀ a, Solid (b a) (f a)) (v : s.legal) (l : 0 < s.word.length) :
    Solid (s.rows b) (s.rank f) :=
  substitute (D:=b ∘ s.index) (r:=f ∘ s.index) (fun _ _ => stock _) l v

theorem realizes (stock : ∀ a, Solid (b a) (f a)) (v : s.legal) :
    Valid (base++s.rows b) ∧ HasRankRaw (base++s.rows b) (s.rank f) := by
  rcases eq_or_ne s.word [] with z|z
  · rw [rows,rank,z]
    exact ⟨encode_valid_iff.mpr (show Allowed [] by simp [Allowed]),.zero rfl⟩
  have e := solid stock v (List.length_pos_iff.mpr z)
  exact ⟨e.ok,e.rank⟩

theorem Emb.rank_mono (c : Emb R s t) (stock : ∀ a, Solid (b a) (f a))
    (m : ∀ a b, R a b → f a ≤ f b) (v : s.legal) (u : t.legal)
    (h : HasRankRaw (base++s.rows b) α) (k : HasRankRaw (base++t.rows b) β) :
    α ≤ β := by
  rw [hasRankRaw_unique h (realizes stock v).2,hasRankRaw_unique k (realizes stock u).2]
  exact c.le (fun _ => rank_pos (stock _)) m

end Plan

#print axioms Plan.wqo
#print axioms Plan.Emb.le
#print axioms Plan.solid
#print axioms Plan.realizes
#print axioms Plan.Emb.rank_mono

end
end LogicUnity.CrossRepo.PointerCover.Stack
