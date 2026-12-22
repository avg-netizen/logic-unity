import LogicUnity.CrossRepo.RoadCrossRootThresholds

/-!
# The free and exact starts of the index loop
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

def padded : List Pat → List Pat
  | [] => [[]]
  | X::xs => X::xs

theorem padded_cost (p : Here E U z) (q : factorRows <+: U) (d : Amount E xs x)
    (l : x=0 ∨ ω≤x) : Amount E (padded xs) (1+x) := by
  cases d with
  | nil =>
    have a : Here E [] 1 := ⟨unit,p.path.forget.trans (.pre q pick_zero)⟩
    exact .cons a .nil (by rw [add_zero,one_mul];exact one_lt_omega0)
  | @cons X x xs y v r w =>
    have pos : 0<x+y := v.block.positive.trans_le le_self_add
    rw [Ordinal.one_add_of_omega0_le (l.resolve_left pos.ne')]
    exact .cons v r w

def afterScan (T : ℕ → Pat) (V W : Pat) (xs : List Pat) (res : Pat × Bool) :=
  spend (writeAtPair T V W) res.1 (if res.2 then xs else padded xs)

theorem free_spend (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Block W b)
    (u : Spare E (upgrade (writeAtPair T V W)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (sz : x=0 ∨ ω≤x) (ka : a<z) (kb : b<z)
    (hi : z<nextOf (level a F b) a) :
    ∃ Y, Hits (afterScan T V W xs (U,false)) Y ∧
      Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  let H := sectionAfter F a b
  have s := free_advances g v w u.eps ka.le hi
  have e := pre_eps u.eps (section_eps g a b)
  have start : Spare E (upgrade (writeAtPair T V W)) U (pre z H 0) := by
    rw [pre_zero];exact u
  have q := padded_cost (u.here s.toSegment.feed.cap) u.factor d sz
  obtain ⟨Y,r,p⟩ := spend_total h s e start q (by
    intro t k f
    rw [pre_zero] at k
    apply one_add_lt_eps _ (l.amount t k (ka.trans k) (kb.trans k)
      (pre_fixed (section_eps g a b) k f))
    exact (congrArg (fun y:O=>(ω:O)^y) f).symm.trans ((e t).trans f))
  rw [zero_add,pre_add] at p
  exact ⟨Y,r,p⟩

theorem exact_spend (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Block W b)
    (u : Spare E (upgrade (writeAtPair T V W)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (ka : a<z) (kb : b<z)
    (st : sectionAfter F a b α=z) (eq : α+x=x) :
    ∃ Y, Hits (afterScan T V W xs (U,true)) Y ∧
      Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  have start : Spare E (upgrade (writeAtPair T V W)) U (sectionAfter F a b α) := st.symm ▸ u
  obtain ⟨Y,r,p⟩ := spend_total h (section_advances g v w) (section_eps g a b) start d (by
    intro t k f
    rw [st] at k
    exact l.amount t k (ka.trans k) (kb.trans k) f)
  rw [eq] at p
  exact ⟨Y,r,p⟩

theorem section_zero_eq (g : Jumps T F) (a b : O) :
    sectionAfter F a b 0=nextOf (level a F b) a := by
  rw [sectionAfter,add_zero];exact offset_next (level_normal g.normal g.eps _ _) _

theorem section_succ_eq (g : Jumps T F) (a b x : O) :
    sectionAfter F a b (x+1)=nextOf (level a F b) (sectionAfter F a b x) := by
  let G := level a F b
  have r := level_normal g.normal g.eps a b
  rw [sectionAfter,sectionAfter,←add_assoc]
  refine le_antisymm ?_ ((next_spec r _).2 ⟨r.strictMono (lt_add_one _),_,rfl⟩)
  obtain ⟨p,i,w⟩ := (next_spec r (G (offset G a+x))).1
  rw [←w] at p
  exact (r.monotone (Order.succ_le_iff.mpr (r.strictMono.lt_iff_lt.mp p))).trans_eq w

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.padded_cost
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.free_spend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exact_spend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.section_zero_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.section_succ_eq
