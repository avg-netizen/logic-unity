import LogicUnity.CrossRepo.BOPathAboveRelocate

/-!
# A uniform action by an exponent

A suffix at D acts on every sufficiently long starting tape of the
given family. Repetition then raises its multiplier to a finite power.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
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


variable {A : family} {f : O → O} {c d : ℕ}

def Acts (A : family) (D U : Pat) (x : O) :=
  ∀ {P b d}, A P b → point P = point D+d →
    A (P++liftAt (point D) d U) (b * ω^x)

def Over (A : family) (D Q : Pat) (x : O) :=
  0 < x ∧ ∃ U, Q = D++U ∧ 0 < U.length ∧ Acts A D U x

theorem Over.level (t : Over A D Q x) : point D < point Q := by
  obtain ⟨_,U,rfl,u,_⟩ := t
  rw [point_add]; omega

theorem Over.eval (t : Over A D Q x) (h : A D a) : A Q (a * ω^x) := by
  obtain ⟨_,U,rfl,_,v⟩ := t
  simpa only [lift_id] using v (d:=0) h rfl

theorem Over.suffix (t : Over A D (D++U) x) : Acts A D U x := by
  obtain ⟨_,V,u,_,v⟩ := t
  rw [List.append_cancel_left u]; exact v

theorem Scheme.begin (t : Scheme c A f) (h : A D a) :
    Over A D (push D c) 1 := by
  refine ⟨zero_lt_one,[nodeRow c (point D)],rfl,by simp,?_⟩
  intro P b d p e
  have l := t.level h
  rw [lift_row (t.high.trans l.le) t.high le_rfl,opow_one,
    show sh (point D) d c=c from if_pos l,← e]
  exact t.step p

theorem Acts.finite (v : Acts A D U x) (p : A P b) (e : point P=point D+d) (k : ℕ) :
    A (repeats P (liftAt (point D) d U) k) (b * (ω^x)^(k:O)) := by
  induction k with
  | zero => simpa [repeats,RawTransientClosure.copies] using p
  | succ k ih =>
    let j := (liftAt (point D) d U).length * k
    have q : point (repeats P (liftAt (point D) d U) k)=point D+(d+j) := by
      rw [repeats,point_add,copies_len,e,Nat.add_assoc]
    have r := v ih q
    rw [← lift_twice,← e] at r
    rw [Nat.cast_succ,opow_add_one,← mul_assoc]
    simpa only [repeats,RawTransientClosure.copies,List.append_assoc,liftAt,j] using r


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.Over.eval
#print axioms LogicUnity.CrossRepo.BOPath.Above.Over.suffix
#print axioms LogicUnity.CrossRepo.BOPath.Above.Scheme.begin
#print axioms LogicUnity.CrossRepo.BOPath.Above.Acts.finite
