import LogicUnity.CrossRepo.BOPathAboveSum
import LogicUnity.CrossRepo.RawPointerAccessible

/-!
# Splitting a legal pointer word at its last link

The prefix and every actual child will be available at a limit.
Both facts follow from accessibility of the original word relation.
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


theorem allowed_prefix (h : Allowed (s++t)) : Allowed s := by
  intro j l
  have e := h j (by rw [List.length_append];omega)
  rw [List.getElem_append_left l] at e
  exact e

theorem allowed_last (h : Allowed (s++[i])) : i = 0 ∨ 3 ≤ i ∧ i < s.length+3 := by
  simpa using h s.length (by simp)

theorem cut_snoc (s t : Word) (m : ℕ) :
    RawPointerWords.step ((s++t)++[s.length+3]) m =
      some (s++RawPointerWords.blocks (s.length+3) t (2^(m+1))) := by
  rw [step_snoc_succ,show s.length+2+1-3=s.length by omega,List.take_left,List.drop_left]

theorem root_rank (h : HasRankRaw (encode s) a) : HasRankRaw (encode (s++[0])) (a+1) := by
  rw [encode_snoc]
  exact .succ (by rw [encode,case_node,if_pos rfl]) (by simpa using h)

theorem link_rank (h : Allowed ((s++t)++[s.length+3])) {g : ℕ → O}
    (r : ∀ m, HasRankRaw
      (encode (s++RawPointerWords.blocks (s.length+3) t (2^(m+1)))) (g m)) :
    HasRankRaw (encode ((s++t)++[s.length+3])) (⨆ m,g m) := by
  have c : Raw.case (encode ((s++t)++[s.length+3])) = .limit := by
    rw [encode_snoc,encode,case_node,if_neg (by omega)]
  refine .lim g _ c ?_ r
  intro m
  have e := word_move h m
  rw [rawStep,c,cut_snoc,Option.map_some] at e
  exact e

theorem split_link (h : 3 ≤ i) (l : i < w.length+3) :
    ∃ s t, w=s++t ∧ i=s.length+3 ∧ 0<t.length := by
  exact ⟨w.take (i-3),w.drop (i-3),(List.take_append_drop ..).symm,
    by rw [List.length_take];omega, by rw [List.length_drop];omega⟩


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.allowed_prefix
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.allowed_last
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.cut_snoc
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.root_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.link_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.split_link
