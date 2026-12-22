import LogicUnity.CrossRepo.RoadCrossRootPlan

/-!
# A tape-only translator and decidable domain

The canonical expression is read from the tape via the existing Mixed
parser. A move at a common outer stage uses the corresponding chain
root. The returned pair is an ordinary accepted name.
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

def outer : Expr → ℕ
  | .seed => 0
  | .move j _ _ _ => j

def locateExpr (T : ℕ → Pat) (fuel : ℕ) (u : Expr) : Option (ℕ × ℕ) :=
  (compile (lifted T (outer u)) (outer u) fuel u).bind fun v=>literal T fuel (stem++v.2)

def transIndex (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  (Mixed.Normal.describe (T 5) P).bind (locateExpr T fuel)

def indexDomain (T : ℕ → Pat) (P : Pat) : Bool :=
  (Mixed.Normal.describe (T 5) P).any fun u => (plan (outer u) u).isSome

variable {ij kl : ℕ × ℕ}

theorem locateExpr_sound (g : Jumps T F) (h : u.WF F)
    (t : locateExpr T fuel u = some ij) :
    accepts T ij=true ∧ denotes T ij (u.val F) ∧ u.val F < height F := by
  obtain ⟨⟨n,X⟩,e,d⟩ := Option.bind_eq_some_iff.mp t
  have b := compile_rank g (support g (outer u)) h e
  obtain ⟨v,_,x,r,y,l⟩ := literal_sound g d
  rw [hasRankRaw_unique r b.block.rank] at y l
  exact ⟨v,y,l⟩

theorem locateExpr_total (g : Jumps T F) (h : u.WF F) (p : plan (outer u) u=some n) :
    ∃ k ij, ∀ fuel≥k, locateExpr T fuel u=some ij := by
  let j := outer u
  obtain ⟨X,k,d⟩ := plan_total (lifted T j) p
  have t := compile_rank g (support g j) h (d k le_rfl)
  obtain ⟨c,e,_⟩ := named_ready (support g j) t.block t.readyAt
  have w : nameChild T (j,c) = some (stem++X) := e
  obtain ⟨m,ij,r⟩ := literal_halts_iff.mpr ⟨_,w⟩
  refine ⟨max k m,ij,?_⟩
  intro fuel l
  rw [locateExpr,d fuel (by omega),Option.bind_some]
  exact literal_mono (by omega) r

theorem transIndex_sound (g : Jumps T F) (t : transIndex T fuel P=some ij) :
    accepts T ij=true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x ∧ x < height F := by
  obtain ⟨u,e,h⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨p,r,_,a⟩ := Mixed.Normal.describe_in g e
  obtain ⟨b,c,d⟩ := locateExpr_sound g a h
  exact ⟨b,p,_,r,c,d⟩

theorem transIndex_cmp (g : Jumps T F) (t : transIndex T fuel P=some ij)
    (r : HasRankRaw P x) (k : denotes T kl y) : (cmpName T kl ij).Compares y x := by
  obtain ⟨_,_,z,s,q,_⟩ := transIndex_sound g t
  rw [←hasRankRaw_unique r s] at q
  exact cmpName_spec g q kl y k

theorem indexDomain_iff : indexDomain T P=true ↔
    ∃ u n, Mixed.Normal.describe (T 5) P=some u ∧ plan (outer u) u=some n := by
  cases e : Mixed.Normal.describe (T 5) P with
  | none => simp [indexDomain,e]
  | some u =>
    simp only [indexDomain,e,Option.any_some,Option.isSome_iff_exists]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨_,n,rfl,h⟩
    rintro ⟨v,n,h,k⟩
    obtain rfl := Option.some.inj h
    exact ⟨_,k⟩

theorem transIndex_domain (g : Jumps T F) :
    (∃ fuel ij, transIndex T fuel P=some ij) ↔ indexDomain T P=true := by
  rw [indexDomain_iff]
  constructor
  · rintro ⟨fuel,ij,r⟩
    obtain ⟨u,e,t⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨v,h,_⟩ := Option.bind_eq_some_iff.mp t
    exact ⟨_,_,e,compile_plan h⟩
  rintro ⟨u,n,e,t⟩
  obtain ⟨k,ij,l⟩ := locateExpr_total g (Mixed.Normal.describe_in g e).2.2.2 t
  exact ⟨k,ij,by rw [transIndex,e,Option.bind_some];exact l _ le_rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.locateExpr_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.locateExpr_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transIndex_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transIndex_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexDomain_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transIndex_domain
