import LogicUnity.CrossRepo.BOPathIndexNewLine
import LogicUnity.CrossRepo.BOPathSeriesDouble

/-!
# A primitive recursive comparison family for every repeated linked suffix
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
open Above.Product RawTransientClosure
open Alexander313.Carlson (coreBound)
open Ordinal
variable {U V : Pat} {T : ℕ → Pat} {F : O → O}

def extendCopies (c : ℕ) (V P : Pat) :=
  P ++ V.map (mapRow (sh c P.length))

theorem extend_pr (c : ℕ) (V : Pat) : Primrec (extendCopies c V) := by
  have f : Primrec (fun q : (Pat × Row × ℕ) × ℕ =>
      if q.2 < c then q.2 else q.2 + q.1.1.length) :=
    Primrec.ite (nat_lt.comp snd (const c)) snd
      (nat_add.comp snd (list_length.comp (fst.comp fst)))
  exact list_append.comp Primrec.id (list_map (const V)
    ((list_map (fst.comp snd) f.to₂).pair (snd.comp snd)).to₂)

theorem copies_eq (c : ℕ) (V : Pat) (n : ℕ) :
    (extendCopies c V)^[n] []=copies c V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,extendCopies,copies_len,copies]

theorem copies_pr (c : ℕ) (V : Pat) : Primrec (copies c V) :=
  (nat_iterate Primrec.id (const ([] : Pat)) ((extend_pr c V).comp snd).to₂).of_eq
    fun n=>copies_eq c V n

def repeatTape (U V : Pat) (n : ℕ) := stem++sequence U V n

theorem repeat_pr (U V : Pat) : Primrec (repeatTape U V) :=
  list_append.comp (const stem) (list_append.comp (const U) (copies_pr (slot U) V))

theorem repeat_ordered (U V : Pat) (g : m ≤ n) : repeatTape U V m <+: repeatTape U V n := by
  induction g with
  | refl => exact List.prefix_refl _
  | step g ih =>
    apply ih.trans
    rw [repeatTape,repeatTape,sequence_step,←List.append_assoc]
    exact ⟨_,rfl⟩

theorem repeat_chain {f : ℕ → O} (l : 0<V.length) (k : ∀ n, Block (sequence U V n) (f n)) :
    Chain (repeatTape U V) f := by
  refine ⟨repeat_pr U V,fun n=>(k n).root,fun n=>(k n).rank,fun g=>repeat_ordered U V g,?_⟩
  intro i j g
  simp only [repeatTape,Above.Product.sequence,List.length_append,copies_len]
  have := Nat.mul_lt_mul_of_pos_left g l
  omega


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.extend_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.copies_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.copies_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.repeat_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.repeat_ordered
#print axioms LogicUnity.CrossRepo.BOPath.Series.repeat_chain
