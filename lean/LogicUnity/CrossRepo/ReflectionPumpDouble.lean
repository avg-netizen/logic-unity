import LogicUnity.CrossRepo.ReflectionPumpConcatenation

/-! The first infinite-scale open diagram and its double have the
same finite game types. This is the unpointed middle-game step. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpDouble

open Ordinal Order TaggedSumGame VaryingSumGame
open AllFiniteScales PoweredCuts SignedIntervalSums NativeOpenTranslation PumpConcatenation
open FiniteScaleGeometry (width)
open PostLimitUniform (exact_below_double)
open OrdinalSplitGame (unit unit_succ_limit)
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

def binLo (u : O) (i : Fin 2) : O := if i=0 then 0 else u
def binHi (u : O) (i : Fin 2) : O := if i=0 then u else u+u

noncomputable def binaryPartition (u : O) (nc : ∀ {a b}, a<u →
    PairAtSomeScale a b → b<u) : Partition (Fin 2) (u+u) where
  lo := binLo u
  hi := binHi u
  upper := by intro i; fin_cases i <;> simp [binHi]
  separated := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> simp_all [binHi,binLo]
  covers := by
    intro z zc
    by_cases small : z<u
    · exact ⟨0,by simp [binLo],by simpa [binHi] using small⟩
    · exact ⟨1,by simpa [binLo] using le_of_not_gt small,by simpa [binHi] using zc⟩
  no_cross := by
    intro i a b l p
    fin_cases i
    · simp [binLo] at l
    · exact nc l p

noncomputable def binaryFiberIso (u : O) (nc : ∀ {a b}, a<u → PairAtSomeScale a b → b<u)
    (ex : ∀ z<u+u, UnboundedScaleCore.Exact z)
    (shift : ∀ a b, PairAtSomeScale (u+a) (u+b) ↔ PairAtSomeScale a b)
    (i : Fin 2) : RowIso (OpenRows u) (FiberRows (binaryPartition u nc) i) := by
  by_cases hi : i=0
  · subst i
    have a : ∀ z<0+u, UnboundedScaleCore.Exact z := fun z zc =>
      ex z (zc.trans_le (by rw [zero_add]; exact le_self_add))
    let e := shiftedChart (d:=0) (u:=u)
      (fun z zc => ex z (zc.trans_le le_self_add))
      (fun z _ zc => a z zc)
      (fun a b => by simp)
    have eq : 0+u=u := zero_add _
    change RowIso (OpenRows u) (IntervalRows 0 u)
    exact Eq.mp (congrArg (fun t => RowIso (OpenRows u) (IntervalRows 0 t)) eq) e
  · have one : i=1 := by
      apply Fin.ext
      have v := i.isLt
      have nz : i.val≠0 := fun z => hi (Fin.ext z)
      change i.val=1
      omega
    subst i
    change RowIso (OpenRows u) (IntervalRows u (u+u))
    exact shiftedChart (d:=u) (u:=u) (fun z zc => ex z (zc.trans_le le_self_add))
      (fun z _ zc => ex z zc) shift

theorem doubled_game {u v : O} {d : ℕ}
    (g : Game (OpenRows u) (OpenRows v) d Fin.elim0 Fin.elim0)
    (nu : ∀ {a b}, a<u → PairAtSomeScale a b → b<u)
    (nv : ∀ {a b}, a<v → PairAtSomeScale a b → b<v)
    (eu : ∀ z<u+u, UnboundedScaleCore.Exact z)
    (ev : ∀ z<v+v, UnboundedScaleCore.Exact z)
    (su : ∀ a b, PairAtSomeScale (u+a) (u+b) ↔ PairAtSomeScale a b)
    (sv : ∀ a b, PairAtSomeScale (v+a) (v+b) ↔ PairAtSomeScale a b) :
    Game (OpenRows (u+u)) (OpenRows (v+v)) d Fin.elim0 Fin.elim0 :=
  unpointed_transport (partitionIso (binaryPartition u nu) eu) (partitionIso (binaryPartition v nv) ev)
    (unpointed (fun i => unpointed_transport (binaryFiberIso u nu eu su i) (binaryFiberIso v nv ev sv i) g))

theorem double_game (d : ℕ) :
    Game (OpenRows limit) (OpenRows (limit+limit)) d Fin.elim0 Fin.elim0 := by
  obtain ⟨h,g⟩ := pump_to_chart d
  let m := d+2
  let D := powered h m
  have two : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  have dd : D+D = D*2 := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have next : D+D<width (h+1) := by
    rw [dd]
    exact periodic_lt_next h m 2
  have below : ∀ z<D+D, UnboundedScaleCore.Exact z :=
    fun z zz _ _ last => exact_below_limit (zz.trans (next.trans (width_lt_limit (h+1)))) last
  have doub := doubled_game g
    (fun la q => DoubleLimitFold.no_cross_limit q la) (fun la q => powered_no_cross la q)
    (fun _ zt => exact_below_double zt) below DoubleLimitFold.pair_shift_limit (powered_pair _ _)
  have pw : Game (OpenRows D) (OpenRows (D+D)) d Fin.elim0 Fin.elim0 := by
    have lim : IsSuccLimit (unit (d+3)*2) := by
      rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      exact isSuccLimit_add _ (unit_succ_limit (d+2))
    have small : unit (d+3)*2≤rho := by
      apply le_of_lt
      have q : (2:O)<ω := by exact_mod_cast (natCast_lt_omega0 2)
      exact ((isNormal_mul_right (OrdinalSplitGame.unit_pos (d+3))).strictMono q).trans
        (OrdinalSplitGame.unit_succ (d+3) ▸ power_lt_rho (d+4))
    have p := powered_game h d two lim small
    rw [dd]
    change Game (OpenRows (width h*unit (d+3))) (OpenRows ((width h*unit (d+3))*2)) d Fin.elim0 Fin.elim0
    rwa [mul_assoc]
  exact trans_game g (trans_game pw (symm_game doub))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpDouble

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PumpDouble.double_game
