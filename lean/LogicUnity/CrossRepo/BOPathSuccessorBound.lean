import LogicUnity.CrossRepo.BOPathSuccessorSelect

/-!
# A cutoff protecting the finite final segment

For a limit ordinal every address is eligible to be repeated.
For a general ordinal induction increases the lower cutoff only
at successor steps with a canonical code for the new point.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open Order (IsSuccLimit)

theorem to_limit (l : x<a) (u : IsSuccLimit a) : x+ω≤a := by
  rw [←iSup_natCast,Ordinal.add_iSup]
  exact Ordinal.iSup_le fun n=>(u.add_natCast_lt l n).le

def Protects (h : Ready P) (a : O) (d : ℕ) :=
  ∀ i : Code P, d ≤ i.val → h.val i<a → h.val i+ω≤a

theorem Ready.all (h : Ready P) (l : IsSuccLimit a) (d : ℕ) : Protects h a d :=
  fun _ _ p=>to_limit p l

theorem Ready.protect (h : Ready P) (a : O) : ∃ d, Protects h a d := by
  induction a using Ordinal.limitRecOn with
  | zero => exact ⟨0,fun _ _ p=>(not_lt_zero p).elim⟩
  | limit a l _ => exact ⟨0,h.all l 0⟩
  | add_one a ih =>
    obtain ⟨d,t⟩ := ih
    have u : ∃ j, ∀ i : Code P, h.val i=a → i.val<j := by
      by_cases v : ∃ i,h.val i=a
      · obtain ⟨i,q⟩ := v
        exact ⟨i.val+1,fun k r=>by rw [h.inj (r.trans q.symm)];exact Nat.lt_succ_self _⟩
      exact ⟨0,fun i q=>(v ⟨_,q⟩).elim⟩
    obtain ⟨j,w⟩ := u
    refine ⟨max d j,fun i b l=>?_⟩
    obtain ⟨b,c⟩ := max_le_iff.mp b
    have e := (Order.lt_succ_iff.mp l).lt_of_ne (fun q=>(w i q).not_ge c)
    exact (t i b e).trans (lt_add_one a).le

theorem Ready.available (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (m : ℕ) :
    ∃ j, m≤j ∧ good P j=true := by
  choose f u using (fun n : ℕ=>h.onto r ((natCast_lt_omega0 n).trans_le l))
  have e : Function.Injective (fun n=>(f n).val) := by
    intro x y q
    have b : f x=f y := Subtype.ext q
    exact Nat.cast_injective (R:=O) ((u x).symm.trans ((congrArg h.val b).trans (u y)))
  by_contra! b
  exact (Set.infinite_range_of_injective e) ((Set.finite_Iio m).subset (by
    rintro _ ⟨n,rfl⟩
    exact lt_of_not_ge fun t=>b (f n).val t (f n).property))

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.to_limit
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.all
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.protect
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.available
