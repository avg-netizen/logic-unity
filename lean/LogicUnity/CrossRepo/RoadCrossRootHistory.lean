import LogicUnity.CrossRepo.RoadCrossRootSelect

/-!
# The largest earlier higher head supplies all three bounds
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

structure History (E : Pat) (T : ℕ → Pat) (F : O → O) (i : ℕ) (rs : List Line) (y : O) : Prop where
  bounded : ∀ r∈rs, ∃ u v z, Logged E T F r u v z ∧ z≤y
  closed : ∀ {j a b z t}, j ≤ i → coreBound≤z → z<t → Barrier (stage F j) a b t →
    dominates E T F j a b z rs → y<t

theorem History.empty (l : x≤coreBound) : History E T F i [] x :=
  ⟨by simp,fun _ r p _ _=>(l.trans r).trans_lt p⟩

theorem dominates.take (u : dominates E T F i a b z log₁) (l : log₂ ⊆ log₁) :
    dominates E T F i a b z log₂ := fun r h=>u r (l h)

theorem History.weaken (u : History E T F i log₁ x) (d : j ≤ i) :
    History E T F j log₁ x := ⟨u.bounded,fun p=>u.closed (p.trans d)⟩

theorem History.earlier (u : History E T F i log₁ x) (d : x<y) :
    beforeMove E T F log₁ y := by
  intro r h
  obtain ⟨a,b,z,q,l⟩ := u.bounded _ h
  exact ⟨a,b,z,q,l.trans_lt d⟩

theorem beforeMove.merge (u : beforeMove E T F log₁ y) (v : beforeMove E T F log₂ y) :
    beforeMove E T F (log₁++log₂) y := by
  intro r h
  exact (List.mem_append.mp h).elim (u r) (v r)

theorem History.move (g : Jumps T F) (p : History E T F i log₁ a)
    (q : History E T F i log₂ b) (r : History E T F i log₃ x)
    (l : Logged E T F ⟨i,V,W,U⟩ a b (sectionAfter (stage F i) a b x))
    (k : x<sectionAfter (stage F i) a b x) :
    History E T F i (⟨i,V,W,U⟩::(log₁++log₂++log₃)) (sectionAfter (stage F i) a b x) := by
  constructor
  · intro e t
    rcases List.mem_cons.mp t with rfl|s
    · exact ⟨_,_,_,l,le_rfl⟩
    obtain ⟨u,v,y,d,h⟩ := ((p.earlier l.first).merge (q.earlier l.second) |>.merge
      (r.earlier k)) _ s
    exact ⟨_,_,_,d,h.le⟩
  intro j a' b' z t u v w f m
  by_cases d : Higher j a' b' i a b
  · exact (m _ List.mem_cons_self _ _ _ l d).trans_lt w
  exact f.lower g u d (p.closed u v w f (m.take (by intro e h; simp [h])))
    (q.closed u v w f (m.take (by intro e h; simp [h])))
    (r.closed u v w f (m.take (by intro e h; simp [h])))

theorem History.bounds (g : Jumps T F) (p : History E T F i log₁ a)
    (q : History E T F i log₂ b) (r : History E T F i log₃ x)
    (s : coreBound≤z) (d : dominates E T F i a b z (log₁++log₂++log₃)) (v : 0<b) :
    Bounds (stage F i) a b x z := by
  have u := support g i
  refine ⟨fun t l w=>p.closed le_rfl s l (Barrier.large u w a b) ?_,
    fun t l m w=>q.closed le_rfl s l (Barrier.diag u w (zero_le.trans_lt m) b) ?_,
    fun t l _ _ w=>r.closed le_rfl s l (Barrier.sectionPoint u v w) ?_⟩
  all_goals exact d.take (by intro e h; simp [h])

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.dominates.take
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.weaken
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.earlier
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.beforeMove.merge
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.bounds
