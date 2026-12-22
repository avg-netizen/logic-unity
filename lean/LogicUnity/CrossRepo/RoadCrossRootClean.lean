import LogicUnity.CrossRepo.RoadCrossRootLocate

/-!
# Well-formed expressions admitted by the plan are already canonical

The coefficient and index both remain strictly below the new rank.
This prevents the canonicalizer from erasing the enclosing move.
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
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}

theorem Fits.lt (r : Fits B ds x) (h : Block B b) : x<b := by
  induction r generalizing b with
  | nil => exact h.positive
  | @cons B U a y k t p d u ih =>
    obtain ⟨z,l,e⟩ := reach_rank (d.reaches h) h.rank
    rw [hasRankRaw_unique e p.first.rank] at l
    have s := (isNormal_add_right (a*(k:O))).strictMono (ih p)
    rw [←mul_add_one,←Nat.cast_succ] at s
    exact s.trans_le (((isNormal_mul_right p.positive).monotone
      (natCast_lt_omega0 _).le).trans l)

theorem plan_proper (g : Jumps T F) (a : u.WF F) (b : v.WF F) (t : cnfSorted F s)
    (p : plan j u=some n) (q : plan j v=some k) (le : k≤n) (r : admits j n s=true) :
    Proper F j u v s := by
  let S := lifted T j
  have h : Jumps S (stage F j) := support g j
  obtain ⟨U,m,d⟩ := plan_total S p
  obtain ⟨V,l,e⟩ := plan_total S q
  obtain ⟨ds,o,i⟩ := (plan_total_aux S j (cnfWt s +1)).2 s (by omega) n r
  have bp := compile_rank g h a (d _ le_rfl)
  have bq := compile_rank g h b (e _ le_rfl)
  have f := (compile_rank_aux g h o (cnfWt s+1)).2 s (by omega) t n ds (i _ le_rfl)
  have z := band_move h bp bq le (pad_fits f.fits f.absorbs)
  exact ⟨(bq.higher h le).trans_le z.lo,(f.fits.lt (pb_block h _)).trans_le z.lo⟩

theorem plan_clean_aux (g : Jumps T F) (j m : ℕ) :
    (∀ u : Expr, u.wt < m → u.WF F → ∀ n, plan j u=some n → Clean F u) ∧
    (∀ s : Cnf, cnfWt s < m → cnfSorted F s → ∀ n, admits j n s=true → CleanSum F s) := by
  induction m with
  | zero => exact ⟨fun _ l=>(Nat.not_lt_zero _ l).elim,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l a n t
      cases u with
      | seed => trivial
      | move i u v s =>
        rw [Expr.wt] at l
        obtain ⟨r,b,c⟩ := a
        obtain ⟨i,k,d,f,rfl,e,z,_⟩ := plan_move.mp t
        exact ⟨plan_proper g r b c d f e z,p u (by omega) r _ d,p v (by omega) b _ f,
          q s (by omega) c _ z,c⟩
    intro s l a n t
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · trivial
    · simp [admits] at t
    rw [cnfWt] at l
    obtain ⟨i,d,_,z⟩ := admits_cons.mp t
    exact ⟨p u (by omega) (cnfSorted_head_wf a) _ d,q s (by omega) (cnfSorted_tail a) _ z⟩

theorem plan_clean (g : Jumps T F) (a : u.WF F) (e : plan j u=some n) : Clean F u :=
  (plan_clean_aux g j (u.wt+1)).1 u (by omega) a _ e

theorem plan_outer (e : plan j u=some n) : plan (outer u) u=some n := by
  cases u with
  | seed => exact e
  | move i u v s =>
    have r := plan_move.mp e
    obtain ⟨_,_,_,_,rfl,_⟩ := r
    exact e

theorem source_total (g : Jumps T F) (h : p.legal) (e : plan j (p.toExpr 0)=some n) :
    ∃ fuel ij, transIndex T fuel (p.tape T) = some ij := by
  have w := (Mixed.toExpr_spec g p 0).1
  have t : form p = p.toExpr 0 := tidy_fixed g w (plan_clean g w e)
  exact (transIndex_domain g).mpr (indexDomain_iff.mpr
    ⟨_,_,describe_out g h,by rw [t];exact plan_outer e⟩)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_proper
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_clean_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_clean
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_outer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.source_total
