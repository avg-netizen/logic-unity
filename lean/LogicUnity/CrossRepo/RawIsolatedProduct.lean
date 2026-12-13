import LogicUnity.CrossRepo.BOGainSeriesValue
import LogicUnity.CrossRepo.RawFrozenSuffixRank

/-! Once an isolated tape is ranked, arbitrary affine
copies add exactly that rank. The native dyadic pointer
implements ordinal multiplication by ω on this whole
literal class. -/
namespace LogicUnity.CrossRepo.RawIsolatedProduct

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawStableFrontier RawFrozenSuffixCopy
open RawReplicaSweep
open RawAncestrySignatures RawPrefixRelativeRank
open LogicUnity.Lanes.AstraA6.BlockAmplification
open scoped Ordinal

private abbrev O := Ordinal.{0}

theorem add_isolated {U D : Pat} {b a : O} (u : Valid U) (su : Stable U)
    (v : Valid (base++D)) (iso : Isolated D) (ru : HasRankRaw U b)
    (r : HasRankRaw (base++D) a) : HasRankRaw (inflate U D) (b+a) :=
  (attach_suffix_rank u su r rfl v iso).attach ru

theorem repeated_isolated {D : Pat} {a : O}
    (v : Valid (base++D)) (s : Stable (base++D)) (iso : Isolated D)
    (r : HasRankRaw (base++D) a) (n : ℕ) :
    Valid (base++RawTransientClosure.copies 3 D n) ∧ Stable (base++RawTransientClosure.copies 3 D n) ∧
      HasRankRaw (base++RawTransientClosure.copies 3 D n) (a*(n:O)) := by
  induction n with
  | zero =>
    have vb : Valid base := valid_iff_syntax.mpr (by decide)
    have sb : Stable base := stable_of_local (by decide)
    have rb : HasRankRaw base 0 := .zero (by decide)
    simpa only [RawTransientClosure.copies,List.append_nil,Nat.cast_zero,mul_zero] using
      (show Valid base ∧ Stable base ∧ HasRankRaw base 0 from ⟨vb,sb,rb⟩)
  | succ n ih =>
    let U := base++RawTransientClosure.copies 3 D n
    have de : U.length-2=D.length*n := by simp [U,RawTransientClosure.copies_len,base]
    have e : inflate U D=base++RawTransientClosure.copies 3 D (n+1) := by
      simp only [inflate,Lift,de,RawTransientClosure.copies,U,List.append_assoc]
    have eq : a*(n+1:ℕ)=a*(n:O)+a := by rw [Nat.cast_succ,mul_add_one]
    have sv : Stable (inflate U D) := stable_after_copy v s (List.prefix_append base (RawTransientClosure.copies 3 D n)) ih.2.1
    rw [←e]
    exact ⟨inflate_valid ih.1 v,sv,by rw [eq];exact add_isolated ih.1 ih.2.1 v iso ih.2.2 r⟩

def omegaPointer (D : Pat) := base++D++[nodeRow 3 ((base++D).length+1)]

theorem omega_pointer_rank {D : Pat} {a : O} (pos : 0<D.length)
    (v : Valid (base++D)) (s : Stable (base++D)) (iso : Isolated D)
    (r : HasRankRaw (base++D) a) : HasRankRaw (omegaPointer D) (a*ω) := by
  have bd : ∀ r∈D,∀ x∈r.1,x≤3+D.length :=
    valid_suffix_bounds v rfl (show base.length+1=3 by decide)
  have e (m : ℕ) : E (omegaPointer D) (m+1)=some (base++RawTransientClosure.copies 3 D (2^(m+1))) := by
    simpa only [omegaPointer,RawTransientClosure.layout_copies 3 D pos bd] using
      (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl pos bd _ (m+1))
  have dyadic : (⨆ m : ℕ,a*((2^(m+1):ℕ):O))=a*ω := by
    rw [←iSup_mul_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun n : ℕ=>a*(n:O)) (2^(m+1))
    · apply Ordinal.iSup_le
      intro m
      have le : m ≤ 2^(m+1) := by have := Nat.lt_two_pow_self (n:=m+1);omega
      have b : a*(m:O) ≤ a*((2^(m+1):ℕ):O) := mul_le_mul_right (by exact_mod_cast le) a
      exact b.trans (Ordinal.le_iSup (fun n : ℕ=>a*((2^(n+1):ℕ):O)) m)
  rw [←dyadic]
  have k : Raw.case (omegaPointer D)=.limit := case_node D 3 _
  exact .lim _ _ k e (fun m=>(repeated_isolated v s iso r (2^(m+1))).2.2)

#print axioms omega_pointer_rank
end LogicUnity.CrossRepo.RawIsolatedProduct
