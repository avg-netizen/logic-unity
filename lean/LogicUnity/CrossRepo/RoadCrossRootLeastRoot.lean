import LogicUnity.CrossRepo.RoadCrossRootAllMixed

/-!
# The highest stage of a clean expression is exactly its first possible root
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}

theorem upper_stage (g : Jumps T F) (l : n < i)
    (m : headVal F i u v s<ceilingAt (stage F n)) : False := by
  have h := support g i
  have t := (head_data g i u v s).2
  have k := base_fix_of_sec _ h.normal (h.eps.pos 0) (v.val_pos g) t
  have y := stage_large_mem g l ⟨_,k⟩
  have d := support g n
  exact m.not_ge ((ceiling_spec d).2
    ⟨seed_lt g i u v s,(large_mem d.normal d.eps).mpr y⟩)

theorem lastStage_bound_aux (g : Jumps T F) (n m : ℕ) :
    (∀ u : Expr, u.wt<m → Clean F u → u.val F < ceilingAt (stage F n) → lastStage u≤n) ∧
    (∀ s : Cnf, cnfWt s<m → CleanSum F s → cnfVal F s < ceilingAt (stage F n) → lastSum s≤n) := by
  induction m with
  | zero => exact ⟨fun _ l=>(Nat.not_lt_zero _ l).elim,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l d k
      cases u with
      | seed => exact Nat.zero_le _
      | move i u v s =>
        rw [Expr.wt] at l
        obtain ⟨a,t,r,b,_⟩ := d
        simp only [lastStage,max_le_iff]
        exact ⟨le_of_not_gt (fun c=>upper_stage g c k),
          p u (by omega) t ((head_data g i u v s).1.trans k),
          p v (by omega) r (a.coeff.trans k),q s (by omega) b (a.last.trans k)⟩
    intro s l d k
    cases s with
    | nil => exact Nat.zero_le _
    | cons hd s =>
      obtain ⟨t,f⟩ := hd
      rw [cnfVal_cons] at k
      cases t with
      | none =>
        rw [cnfWt] at l
        rw [lastSum];exact q s (by omega) d (le_add_self.trans_lt k)
      | some u =>
        rw [cnfWt] at l
        rw [lastSum,max_le_iff]
        refine ⟨p u (by omega) d.1 ?_,q s (by omega) d.2 (le_add_self.trans_lt k)⟩
        apply lt_of_le_of_lt _ (le_self_add.trans_lt k)
        exact (u.val_eps g).symm.trans_le (opow_le_opow_right omega0_pos le_self_add)

theorem lastStage_iff (g : Jumps T F) (p : Printable i u) (d : Clean F u) (n : ℕ) :
    lastStage u≤n ↔ u.val F < ceilingAt (stage F n) := by
  constructor
  · intro l
    obtain ⟨c,_,_,v,_⟩ := nameAt_hits g p d l
    exact (named (dataAt g n).2).mp ⟨c,v⟩
  exact (lastStage_bound_aux g n (u.wt+1)).1 u (by omega) d

theorem first_root_iff (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P=some u)
    (r : HasRankRaw P x) (n : ℕ) : (∃ c, denotes T (n,c) x) ↔ lastStage u≤n := by
  obtain ⟨_,q,d,_⟩ := Mixed.Normal.describe_in g k
  rw [lastStage_iff g (described_printable g k) d,←hasRankRaw_unique r q]
  exact named (dataAt g n).2

theorem transMixed_first (g : Jumps T F) {ij : ℕ×ℕ} (k : transMixed T fuel P=some ij)
    (r : HasRankRaw P x) (n : ℕ) : (∃ c, denotes T (n,c) x) ↔ ij.1≤n := by
  obtain ⟨u,c,a⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨j,t,w,_⟩ := translateExpr_hits g (described_printable g c)
    (Mixed.Normal.describe_in g c).2.2.1
  obtain rfl := trial_value t a
  rw [w];exact first_root_iff g c r n

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.upper_stage
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lastStage_bound_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lastStage_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.first_root_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_first
