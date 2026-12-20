import LogicUnity.CrossRepo.BOPathSeriesEliminate
import LogicUnity.CrossRepo.BOPathAboveSum

/-!
# A translated sequence of isolated roots

Append an affine copy of the unit tower after a fixed block.
The resulting ranks are the left translates a + tower n.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open Above (Solid climb power stack leaf leaf_power)
open RawFrozenSuffixCopy (Lift)

def translated (D : Pat) (n : ℕ) := base ++ stack D (climb leaf 3 n)

theorem shift_pr (d : ℕ) : Primrec (sh 3 d) :=
  Primrec.ite (nat_lt.comp Primrec.id (const 3)) Primrec.id
    (nat_add.comp Primrec.id (const d))

theorem lift_pr (d : ℕ) : Primrec (Lift d) := by
  have r : Primrec (mapRow (sh 3 d)) :=
    (list_map fst ((shift_pr d).comp snd).to₂).pair snd
  exact list_map Primrec.id (r.comp snd).to₂

theorem translated_pr (D : Pat) : Primrec (translated D) := by
  have c : Primrec (climb leaf 3) :=
    (fst.comp (nat_iterate Primrec.id (const (leaf,3)) (turn_pr.comp snd).to₂)).of_eq
      fun n => count n _
  exact list_append.comp (const base)
    (list_append.comp (const D) ((lift_pr D.length).comp c))

theorem translated_chain {D : Pat} (h : Solid D a) :
    Chain (translated D) (fun n => a + power n) := by
  refine ⟨translated_pr _,fun n => (h.sum (leaf_power n)).root,
    fun n => (h.sum (leaf_power n)).rank,?_,?_⟩
  · intro m n l
    obtain ⟨Q,w⟩ := Above.climb_prefix leaf 3 l
    refine ⟨Lift D.length Q,?_⟩
    simp only [translated,stack,Lift,← w,List.map_append,List.append_assoc]
  intro m n l
  simp only [translated,stack,Lift,List.length_append,List.length_map,Above.climb_len]
  omega


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.shift_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.lift_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.translated_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.translated_chain
