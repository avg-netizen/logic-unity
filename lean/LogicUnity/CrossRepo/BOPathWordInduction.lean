import LogicUnity.CrossRepo.BOPathWordCalls

/-!
# Induction on pure pointer ranks with a prefix hypothesis

The premise at a link includes the pre-link word. A legal expansion
keeps that entire prefix, so ordinary call accessibility suffices.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Words
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}
open RawPointerWords RawNodeProjection RawPointerAccessible
variable {s t u v w : Word}


structure Closed (T : Word → O → Prop) : Prop where
  nil : T [] 0
  root : ∀ {w a}, T w a → T (w++[0]) (a+1)
  link : ∀ {s t : Word} {x : O} {g : ℕ → O}, 0<t.length → T (s++t) x →
    (∀ m, T (s++RawPointerWords.blocks (s.length+3) t (2^(m+1))) (g m)) →
    T ((s++t)++[s.length+3]) (⨆ m, g m)

variable {T : Word → O → Prop}

theorem Closed.calc_prefix (c : Closed T) (acc : Acc (StepR RawPointerWords.step) w) :
    Allowed w → ∀ s t, w = s++t → ∃ a, HasRankRaw (encode s) a ∧ T s a := by
  induction acc with
  | intro w _ ih =>
    intro ok u v e
    have smaller (r : Word) (p : ℕ) (eq : w = r++[p]) :
        ∀ s t, r=s++t → ∃ a, HasRankRaw (encode s) a ∧ T s a := by
      obtain ⟨q,h⟩ := step_extends r p 0 (fun _ => rfl)
      rw [← eq] at h
      intro s t d
      exact ih _ ⟨0,h⟩ (word_move_valid ok h) s (t++q) (by rw [d,List.append_assoc])
    rcases nil_or_snoc v with rfl|⟨v,p,rfl⟩
    · rw [List.append_nil] at e
      subst w
      rcases nil_or_snoc u with rfl|⟨r,p,rfl⟩
      · exact ⟨0,.zero rfl,c.nil⟩
      obtain ⟨x,rk,z⟩ := smaller r p rfl r [] (List.append_nil r).symm
      rcases allowed_last ok with rfl|⟨hi,l⟩
      · exact ⟨_,root_rank rk,c.root z⟩
      obtain ⟨s,t,rfl,rfl,pos⟩ := split_link hi l
      have kids (m : ℕ) : ∃ a, HasRankRaw
          (encode (s++RawPointerWords.blocks (s.length+3) t (2^(m+1)))) a ∧
          T (s++RawPointerWords.blocks (s.length+3) t (2^(m+1))) a :=
        ih _ ⟨m,cut_snoc s t m⟩ (word_move_valid ok (cut_snoc s t m)) _ []
          (List.append_nil _).symm
      choose g r h using kids
      exact ⟨_,link_rank ok r,c.link pos z h⟩
    exact smaller (u++v) p (by rw [e,List.append_assoc]) u v rfl

theorem Closed.all (c : Closed T) (ok : Allowed w) (r : HasRankRaw (encode w) a) : T w a := by
  obtain ⟨b,v,t⟩ := c.calc_prefix (pointer_words_accessible w ok) ok w [] (List.append_nil _).symm
  exact hasRankRaw_unique v r ▸ t


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.Closed.calc_prefix
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.Closed.all
