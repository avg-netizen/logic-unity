import LogicUnity.CrossRepo.PointerCoverProfile

/-!
# Exact elimination of any limit iteration that visits a live cut
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {f g : Act X} {c d : X}

theorem Profile.lower (h : Profile f α c) (p : 0 < α) (x : X) (b : K) :
    up x (α*b) ≤ run (rep f b) x := by
  induction b using Ordinal.limitRecOn with
  | zero => simp
  | add_one b ih =>
    rw [mul_add_one,up_add,run_succ]
    exact (up_le ih le_rfl).trans (h.floor _)
  | limit b l ih =>
    apply (rep_map ((isNormal_opow one_lt_omega0).comp (isNormal_mul_right p)) l).mpr
    exact fun i hi => (ih i hi).trans (ord (right f hi.le) x)

theorem fresh (hc : c ≤ y) (p : 0 < α) (i : K) :
    cat (up y (α*i)) c ≤ up y (α*(i+1)) := by
  rw [mul_add_one,up_add]
  have u := into y (α*i)
  have q : 1+1 ≤ (ω:K)^α := Order.succ_le_iff.mpr
    (one_lt_opow.mpr ⟨one_lt_omega0,p.ne'⟩)
  refine (mono le_rfl (hc.trans u)).trans ?_
  simpa only [rep_add,rep_one,up] using right (up y (α*i)) q

theorem Profile.upper (h : Profile f α c) (p : 0 < α) (x : X) (b : K) :
    run (rep f b) x ≤ cat (up (cat x c) (α*b)) c := by
  let y := cat x c
  have hc : c ≤ y := last ..
  induction b using Ordinal.limitRecOn with
  | zero =>
    rw [rep_zero,idle,mul_zero,up_zero];exact (first x c).trans (first ..)
  | add_one b ih =>
    rw [run_succ]
    rcases eq_or_ne b 0 with rfl|q
    · rw [rep_zero,idle,zero_add,mul_one];exact h.ceiling _
    have w := swallow (mul_pos p (pos_iff_ne_zero.mpr q))
    have v : 1 + (ω^(α*b) + 1) = ω^(α*b)+1 := by rw [← add_assoc,w]
    rw [mul_add_one,up_add]
    refine (h.ceiling _).trans (mono ?_ le_rfl)
    have j : cat (run (rep f b) x) c ≤ cat (rep y (ω^(α*b)+1)) c := by
      rw [rep_succ]
      exact mono (ih.trans (mono le_rfl hc)) le_rfl
    refine (up_le j le_rfl).trans ((sweep v p hc).trans ?_)
    rw [rep_succ]
    exact sweep w p le_rfl
  | limit b l ih =>
    refine le_trans ?_ (first ..)
    apply (run_le f l).mpr
    intro i u
    exact (ih i u).trans ((fresh hc p i).trans
      (up_le le_rfl ((isNormal_mul_right p).monotone (Order.succ_le_iff.mpr u))))

theorem Profile.exact (h : Profile f α c) (p : 0 < α) (l : Order.IsSuccLimit β) (x : X) :
    run (rep f β) x = up (cat x c) (α*β) := by
  apply le_antisymm
  · apply (run_le f l).mpr
    intro i u
    exact (h.upper p x i).trans ((fresh (last ..) p i).trans
      (up_le le_rfl ((isNormal_mul_right p).monotone (Order.succ_le_iff.mpr u))))
  have s : cat f (rep f β) = rep f β := by
    simpa only [rep_add,rep_one] using congrArg (rep f)
      (one_add_of_omega0_le (omega0_le_of_isSuccLimit l))
  refine (up_le (h.keep x) le_rfl).trans ((h.lower p _ β).trans ?_)
  rw [←next,s]

theorem Profile.iter (h : Profile f α c) (l : Order.IsSuccLimit β) :
    Profile (rep f β) (α*β) (rep c β) := by
  rcases eq_or_ne α 0 with a|a
  · rw [h.plain a,a,zero_mul,show rep (push c) β = push (rep c β) from
      Act.ext fun x => push_rep c x β]
    exact profile_push _
  have p : 0 < α := pos_iff_ne_zero.mpr a
  have lo : push c ≤ f := less h.keep
  refine ⟨fun z => ((mul_pos p l.bot_lt).ne' z).elim,fun x => h.lower p x _,fun x => ?_,fun x => ?_⟩
  · rw [←push_rep]; exact ord (left lo _) _
  rw [h.exact p l]
  exact (up_le (mono le_rfl (single _ l.bot_lt)) le_rfl).trans (first ..)

#print axioms Profile.exact
#print axioms Profile.iter

end
end LogicUnity.CrossRepo.PointerCover.Stack
