import LogicUnity.CrossRepo.BOPathSuccessorBound

/-!
# Reading a filled address

Use zero for the initial place. Give each canonical label x the
value 1+x, an order isomorphism onto the positive part below any
infinite ordinal.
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


variable {d : ℕ}

noncomputable def Ready.readKey (h : Ready P) : ℕ → O
  | 0 => 0
  | j+1 => if p : good P j=true then 1+h.val ⟨j,p⟩ else 0

noncomputable def Ready.value (h : Ready P) (d n : ℕ) : O :=
  h.readKey (select P d n)

theorem Ready.at_zero (h : Ready P) (t : select P d n=0) : h.value d n=0 := by
  rw [Ready.value,t,Ready.readKey]

theorem Ready.at_code (h : Ready P) (t : select P d n=j+1) :
    h.value d n=1+h.val ⟨j,(select_spec t).1⟩ := by
  rw [Ready.value,t,Ready.readKey,dif_pos (select_spec t).1]

theorem Ready.at_positive (h : Ready P) (t : select P d n=j+1) : 0<h.value d n := by
  rw [h.at_code t]
  exact zero_lt_one.trans_le le_self_add

theorem Ready.key_eq (h : Ready P) : h.value d m=h.value d n ↔ select P d m=select P d n := by
  refine ⟨fun v=>?_,fun t=>congrArg h.readKey t⟩
  cases p : select P d m <;> cases q : select P d n
  · rfl
  · exact ((h.at_positive q).ne ((h.at_zero p).symm.trans v)).elim
  · exact ((h.at_positive p).ne ((h.at_zero q).symm.trans v.symm)).elim
  rw [h.at_code p,h.at_code q] at v
  exact congrArg Nat.succ (congrArg Subtype.val (h.inj ((isNormal_add_right _).strictMono.injective v)))

theorem Ready.bound (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (d n : ℕ) :
    h.value d n<a := by
  cases p : select P d n with
  | zero => exact (h.at_zero p).trans_lt (omega0_pos.trans_le l)
  | succ j =>
    rw [h.at_code p]
    exact ((isNormal_add_right _).strictMono (h.below r _)).trans_eq (one_add_of_omega0_le l)

theorem Ready.covers (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (d : ℕ) (p : x<a) :
    ∃ n,h.value d n=x := by
  rcases eq_or_lt_of_le (show 0≤x from zero_le) with w|b
  · exact ⟨_,(h.at_zero (select_zero _ _)).trans w⟩
  have s := Ordinal.add_sub_cancel_of_le (show 1≤x by
    simpa [Order.succ_eq_add_one] using Order.succ_le_iff.mpr b)
  have u : x-1<a := (isNormal_add_right 1).strictMono.lt_iff_lt.mp
    (s.trans_lt (p.trans_eq (one_add_of_omega0_le l).symm))
  obtain ⟨i,q⟩ := h.onto r u
  exact ⟨_,(h.at_code (select_good d i.property)).trans ((congrArg (1+·) q).trans s)⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.at_zero
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.at_code
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.key_eq
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.bound
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.covers
