import LogicUnity.CrossRepo.RoadCrossRootAmounts

/-!
# Recording a moving section with any pattern of higher inner stages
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

theorem root_spare (_g : Jumps T F) (l : i≤n) :
    Spare (ceilingRows T n) (largeRows (lifted T i)) factorRows coreBound := by
  have e := lifted_prefix (T:=T) (Nat.succ_le_succ l) (slot factorRows)
  rw [lifted_succ,lifted_succ] at e
  exact ⟨⟨factor_block,List.prefix_refl _,core_power⟩,.pre
    ((List.prefix_append_right_inj _).mpr e) (.refl _)⟩

theorem recorded_seed (g : Jumps T F) (i n : ℕ) :
    Recorded (ceilingRows T n) T F i (factorRows,[]) coreBound := by
  have p := root_spare g (le_refl n)
  exact ⟨p.toBase,p.free.trans (.pre (ready_prefix (support g n).large.toSegment p.len)
    (.refl _)),.empty le_rfl⟩

def record (T : ℕ → Pat) (i : ℕ) (u v : Result) (r : Letters) : Trial Result :=
  let log := u.2++v.2++r.2
  (chooseBase i u.1 v.1 log).thenDo fun U=>
    (runMove (lifted T i) U u.1 v.1 r.1).thenDo fun Y=>
      ret (Y,⟨i,u.1,v.1,Y⟩::log)

theorem record_hits (g : Jumps T F) (u₁ : Recorded (ceilingRows T n) T F i r₁ (u.val F))
    (v₁ : Recorded (ceilingRows T n) T F i r₂ (v.val F))
    (s₁ : Written (ceilingRows T n) T F i r₃ (cnfVal F s))
    (p : Proper F i u v s) (l : i≤n) (j₀ : j ≤ i) :
    ∃ out, Hits (record T i r₁ r₂ r₃) out ∧
      Recorded (ceilingRows T n) T F j out (headVal F i u v s) := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  have t := head_data g i u v s
  have m := ((u₁.past.earlier t.1).merge (v₁.past.earlier p.coeff)).merge
    (s₁.past.earlier p.last)
  obtain ⟨U,z,k,o,c,d,a⟩ := choose_spec h g u₁.here v₁.here (root_spare g l)
    (u.val_ge_coreBound g) t.1 m
  have b := u₁.past.bounds g v₁.past s₁.past c a (v.val_pos g)
  have q := support g i
  obtain ⟨Y,r,y⟩ := run_move h q u₁.here v₁.here o s₁.cost b s₁.sz
    (strong.trans_le (v.val_ge_coreBound g)) p.coeff d
  let entry : Line := ⟨i,r₁.1,r₂.1,Y⟩
  have f : Logged (ceilingRows T n) T F entry (u.val F) (v.val F) (headVal F i u v s) :=
    ⟨u₁.here,v₁.here,y,t.2,v.val_pos g,t.1,p.coeff⟩
  have h₁ := History.move g u₁.past v₁.past s₁.past f p.last
  refine ⟨(Y,entry::(r₁.2++r₂.2++r₃.2)),k.next (r.next (ret_hits _)),
    y.toBase,y.free.trans (.pre ?_ (.refl _)),h₁.weaken j₀⟩
  exact ready_prefix (linked_level u₁.block v₁.block q).toSegment y.len

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.root_spare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.recorded_seed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.record_hits
