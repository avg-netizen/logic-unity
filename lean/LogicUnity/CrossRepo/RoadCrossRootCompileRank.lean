import LogicUnity.CrossRepo.RoadCrossRootCompile

/-!
# Soundness of compilation and the spare row

Every successful translation of a well-formed expression comes with
a literal rank and a stub in the specified reading interval.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}

structure DigitRank (T : ℕ → Pat) (n : ℕ) (ds : Digits) (x : O) : Prop where
  fits : Fits (pb T n) ds x
  pos : NonemptyDigits ds
  absorbs : 1+x=x ∨ (ds=[] ∧ x=0)

theorem DigitRank.empty : DigitRank T n [] 0 :=
  ⟨.nil _,by simp [NonemptyDigits],.inr ⟨rfl,rfl⟩⟩

theorem DigitRank.cons (g : Jumps T F) (h : Jumps S (stage F j))
    (d : Band S (stage F j) k X (u.val F)) (l : k≤n)
    (v : pick f fuel=some Y) (r : DigitRank S n ds (cnfVal F s))
    (a : cnfSorted F ((some u,f)::s)) :
    DigitRank S n (joinDigit (k,X) Y ds) (cnfVal F ((some u,f)::s)) := by
  have m := cnfVal_lt_opow_succ F (α:=optExp F (some u) f) a le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  obtain ⟨e,t⟩ := d.letter h l (u.val_eps g) v
  rw [cnfVal_cons]
  refine ⟨r.fits.count r.pos (pb_block h _) e t (le_add_self.trans_lt m),
    nonempty_count _ r.pos,Or.inl (Ordinal.one_add_of_omega0_le ?_)⟩
  apply le_trans _ le_self_add
  unfold optExp
  have i := epsilon_ge (u.val_eps g)
  exact i.trans ((u.val_eps g).symm.trans_le (opow_le_opow_right omega0_pos le_self_add))

theorem compile_rank_aux (g : Jumps T F) (h : Jumps S (stage F j)) (fuel m : ℕ) :
    (∀ u : Expr, u.wt < m → u.WF F → ∀ a, compile S j fuel u = some a →
      Band S (stage F j) a.1 a.2 (u.val F)) ∧
    (∀ s : Cnf, cnfWt s < m → cnfSorted F s → ∀ n ds, sumDigits S j fuel n s = some ds →
      DigitRank S n ds (cnfVal F s)) := by
  induction m with
  | zero => exact ⟨fun _ l=>(Nat.not_lt_zero _ l).elim,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l a z t
      cases u with
      | seed =>
        rw [compile] at t
        obtain rfl := Option.some.inj t
        exact seed_band h
      | move i u v s =>
        rw [Expr.wt] at l
        obtain ⟨r,b,c⟩ := a
        obtain ⟨A,B,ds,f,k,rfl,e,d,rfl⟩ := compile_move.mp t
        have m₀ := q s (by omega) c _ _ d
        exact band_move h (p u (by omega) r A f) (p v (by omega) b B k) e
          (pad_fits m₀.fits m₀.absorbs)
    intro s l a n ds t
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rw [sumDigits] at t
      obtain rfl := Option.some.inj t
      exact DigitRank.empty
    · simp [sumDigits] at t
    rw [cnfWt] at l
    obtain ⟨⟨k,X⟩,Y,d,f₀,e,v,t₀,rfl⟩ := sum_cons.mp t
    exact DigitRank.cons g h (p u (by omega) (cnfSorted_head_wf a) (k,X) f₀) e v
      (q s (by omega) (cnfSorted_tail a) _ _ t₀) a

theorem compile_rank (g : Jumps T F) (h : Jumps S (stage F j))
    (a : u.WF F) (t : compile S j fuel u=some (n,X)) : Band S (stage F j) n X (u.val F) :=
  (compile_rank_aux g h fuel (u.wt+1)).1 u (by omega) a _ t

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.DigitRank.empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.DigitRank.cons
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compile_rank_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compile_rank
