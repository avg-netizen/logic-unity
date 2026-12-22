import LogicUnity.CrossRepo.RoadCrossRootCalcIndex
import LogicUnity.CrossRepo.RankLinkedLaw

/-!
# Every lower power of omega occurs with an initial node

Descend along the linked part of the actual cone, stopping at the
first link whose predecessor has the requested rank.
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

def initial (U : Pat) := U ++ [nodeRow 3 (slot U)]

def Carries (B : Pat) (x : O) := ∃ U, Block U x ∧ InPlace B (initial U)

theorem carries_acc (x : O) (power : ∃ ξ : O, x = (ω:O)^ξ)
    (acc : Acc (StepR rawStep) P) :
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U a → Reaches P (stem++U) → x < a → Carries U x := by
  induction acc with
  | intro P _ ih =>
    intro U a h r lt
    rcases reach_cases r with rfl|⟨c,sc,rc⟩
    swap
    · exact ih c sc h rc lt
    rcases nil_or_last U with rfl|⟨D,t,rfl⟩
    · obtain ⟨ξ,rfl⟩ := power
      rw [hasRankRaw_unique h.rank Product.unit.rank] at lt
      exact False.elim ((not_lt.mpr (Order.one_le_iff_pos.mpr (opow_pos ξ omega0_pos))) lt)
    have v : Valid (stem++D++[t]) := by rw [List.append_assoc];exact h.root.valid
    rcases Form.view (i:=slot D) (RawAffineTransient.rowAt_last v) (h.linked t (by simp))
        with hi|⟨p,lo,fit,rfl⟩
    · obtain ⟨tag,_,run⟩ := upper_calls (pivot:=0) unit h hi
      obtain ⟨c,e,q⟩ := rank_m tag h.rank
      obtain ⟨W,rfl,_,l⟩ := run c e
      have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by
        simpa [rawStep,tag] using e
      obtain ⟨V,b,d⟩ := ih _ ⟨_,step⟩ ⟨l,h.root.child step,q⟩ (.refl _) lt
      exact ⟨V,b,.upper hi e d⟩
    obtain ⟨z,k,rD⟩ := h.prefix
    rcases lo.eq_or_lt with rfl|lo4
    · rw [hasRankRaw_unique h.rank k.first.rank] at lt
      rcases lt_or_ge x z with l|l
      · rcases reach_cases rD with eq|⟨c,sc,rc⟩
        · have := congrArg List.length eq;simp at this
        obtain ⟨V,b,d⟩ := ih c sc k rc l
        exact ⟨_,b,.pre (List.prefix_append ..) d⟩
      obtain ⟨ξ,rfl⟩ := power
      obtain ⟨η,rfl⟩ := (RankLinked.ofBlock k).power
      rw [←opow_add_one] at lt
      have v := (isNormal_opow one_lt_omega0).strictMono
      have e : ξ=η := le_antisymm (Order.lt_succ_iff.mp (v.lt_iff_lt.mp lt)) (v.le_iff_le.mp l)
      subst ξ
      exact ⟨_,k,.refl _⟩
    have big : 4 ≤ slot D := by rw [slot_eq];omega
    have tag := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=slot D) lo big).1
    obtain ⟨f,N,rfl,e,t⟩ := rank_lim tag h.rank
    obtain ⟨i,l⟩ := Ordinal.lt_iSup_iff.mp lt
    have run := later_calls (pivot:=0) unit k.root.valid k.linked lo4 fit big (i+1)
    obtain ⟨W,y,_,link⟩ := run _ (e i)
    have he := (e i).trans (congrArg some y)
    have step : rawStep (stem++(D++[nodeRow p (slot D)])) i=some (stem++W) := by
      simpa only [rawStep,tag] using he
    obtain ⟨V,b,d⟩ := ih _ ⟨_,step⟩ ⟨link,h.root.child step,y ▸ t i⟩ (.refl _) l
    exact ⟨_,b,.node lo4 fit he d⟩

theorem carries (h : Block U a) (l : (ω:O)^ξ < a) : Carries U ((ω:O)^ξ) :=
  carries_acc _ ⟨_,rfl⟩ (raw_calls_accessible h.rank) h (.refl _) l

theorem carries_eps (h : Block U a) (e : (ω:O)^x=x) (l : x<a) : Carries U x := by
  rw [←e] at l ⊢
  exact carries h l

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.carries_acc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.carries
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.carries_eps
