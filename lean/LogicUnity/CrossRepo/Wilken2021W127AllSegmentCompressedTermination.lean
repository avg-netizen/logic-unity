import LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification

namespace LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
noncomputable section

inductive Frame
  | singleton (C : Block) (p : Grid) (u : O) (s : State C)
      (endU : tEnd u=s.x) (nz : u ≠ 0) (G : Good (p++[[u]]))
      (base : (unit (p++[[u]]) (p.length+1)).value=s.stack.base)
      (below : s.stack.base ≤ s.x)
      (align : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
  | maximalMu (C : Block) (p : Grid) (pre : List O) (u : O) (s : State C)
      (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
      (G : Good (p++[pre++[u,s.enter.μ]]))
      (align : s.enter.fullRefs=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1))

def Frame.grid : Frame → Grid
  | .singleton _ p u _ .. => p++[[u]]
  | .maximalMu _ p pre u s .. => p++[pre++[u,s.enter.μ]]

def Frame.height : Frame → ℕ
  | .singleton _ _ _ s .. => 2*termRank s s.x+1
  | .maximalMu _ _ _ _ s .. => 2*termRank s s.x

theorem step_or_finish (f : Frame) :
    Terminates f.grid ∨ ∃ h : Frame, nextRows f.grid=some h.grid ∧ h.height < f.height := by
  cases f with
  | singleton C p u s eu nz G base below align =>
    let g := p++[[u]]
    have P : IsAddPrincipal s.x := eu ▸ tEnd_spec nz
    rcases below.eq_or_lt with eq | up
    · left
      refine ⟨0,g,rfl,?_⟩
      change nextRows (p++[[u]])=none
      rw [choose_singleton,base,eu,(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,eq⟩))]
      rfl
    · by_cases e : IsEps s.x
      · right
        have S := singleton_nu_general p u s base eu e up
        obtain ⟨N',A⟩ := nu_entry_general p [] u s eu e up G.nu align
        have G' := good_nu p [] u s.enter.μ G N' (mu_principal_pos s e up).1.2
        exact ⟨.maximalMu C p [] u s eu e up G' A,S,by simp [Frame.height]⟩
      · let a := log ω (s.x/s.stack.base)
        have bp : IsAddPrincipal s.stack.base := by
          rcases s.stack.baseE s.legal with h | h
          · rw [h]; exact ⟨isPrincipal_add_one,one_ne_zero⟩
          · exact epsP₁₉ h
        have na := log_notzero bp P up
        have D := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
          (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside P e
        have za : tEnd a ≤ s.x := (tEnd_le na).trans D.1
        have B : tEnd a ≤ tEnd u := eu.symm ▸ za
        have tail := singleton_tail_bound p u (tEnd a) B
        have S : nextRows g=some (g++[[a]]) := by
          change nextRows (p++[[u]])=_
          rw [choose_singleton,base,eu]
          simp [choose,interior_not_root s up,up,up.ne,e,append,g,a]
        have E := singleton_destination p u a G.rows G.links G.nu G.firstCap s align na B
          (za.trans s.cap) (za.trans_lt s.inside)
        rcases destination_unit G s a tail E with stop | ⟨J,t,X,U,L,R,T⟩
        · exact .inl (terminates_of_step S ⟨0,_,rfl,stop⟩)
        · right
          let G' := good_kappa G a na tail
          let h : Frame := .singleton J g a t X.symm na G' U L R
          have less : termRank t t.x < termRank s s.x := by
            rw [T,X]
            exact ((endpoint_length_le s D.1 na).1).trans_lt D.2
          refine ⟨h,S,?_⟩
          change 2*termRank t t.x+1 < 2*termRank s s.x+1
          omega
  | maximalMu C p pre u s eu e up G align =>
    let g := p++[pre++[u,s.enter.μ]]
    by_cases go : continuedNu s.x s.enter.μ s.enter.cap
    · right
      let t := (epsilonCall s e up).dst
      have es := epsilonCall_shape s e up
      have X : t.x=s.enter.μ := es.2.trans go.2.2.symm
      have et : tEnd s.enter.μ=t.x := by
        rw [X,tEnd_of_principal (mu_principal_pos s e up).1.1 (mu_principal_pos s e up).1.2]
      have E : IsEps t.x := X.symm ▸ go.2.1
      have U : t.stack.base < t.x := by change s.x < t.x; exact X.symm ▸ go.1
      have A : t.stack.fullRefs=rs (p++[(pre++[u])++[s.enter.μ]]) (p.length+1) (pre++[u]).length := by
        change (epsilonCall s e up).dst.stack.fullRefs=_
        simpa [es.1,List.append_assoc] using align
      have G₀ : Good (p++[(pre++[u])++[s.enter.μ]]) := by simpa [List.append_assoc] using G
      obtain ⟨N',A'⟩ := nu_entry_general p (pre++[u]) s.enter.μ t et E U G₀.nu A
      have G' := good_nu p (pre++[u]) s.enter.μ t.enter.μ G₀ N' (mu_principal_pos t E U).1.2
      refine ⟨.maximalMu C p (pre++[u]) s.enter.μ t et E U G' A',continue_nu p pre u s eu e up go,?_⟩
      have D := lambda_strict s e up
      change 2*termRank t t.x < 2*termRank s s.x
      change termRank t t.x < termRank s s.x at D
      omega
    · let y := (epsilonCall s e up).dst
      let a := s.enter.cap
      have es := epsilonCall_shape s e up
      have X : y.x=a := es.2
      have pA : 0 < a := (epsP₁₉ e).2.bot_lt.trans_le (mu_data s e up).2.2.2.1
      have az : tEnd a ≤ y.x := X.symm ▸ tEnd_le pA.ne'
      have A : y.stack.fullRefs=rs g (p.length+1) (pre.length+1) := by
        change (epsilonCall s e up).dst.stack.fullRefs=_
        rw [es.1]
        exact align
      have S : nextRows g=some (g++[[a]]) := nu_kappa p pre u s eu e up go
      have T := wide_destination p (pre++[u,s.enter.μ]) (pre.length+1) (by simp [Nat.add_assoc])
        (by omega) G.rows G.links G.nu G.firstCap y A a pA.ne'
        (az.trans y.cap) (az.trans_lt y.inside).le
      have tail := wide_tail_vacuous p pre u s.enter.μ (tEnd a)
      rcases destination_unit G y a tail T with stop | ⟨J,t,Y,B,L,R,M⟩
      · exact .inl (terminates_of_step S ⟨0,_,rfl,stop⟩)
      · right
        have G' := good_kappa G a pA.ne' tail
        have less : termRank t t.x < termRank s s.x := by
          rw [M,Y,← X]
          exact ((endpoint_length_le y le_rfl (X.symm ▸ pA.ne')).1).trans_lt (lambda_strict s e up)
        refine ⟨.singleton J g a t Y.symm pA.ne' G' B L R,S,?_⟩
        simp only [Frame.height]
        omega

theorem frame_termination (f : Frame) : Terminates f.grid := by
  have aux (n : ℕ) : ∀ f : Frame, f.height=n → Terminates f.grid := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn
      rcases step_or_finish f with B | ⟨t,S,d⟩
      · exact B
      · exact terminates_of_step S (ih _ (hn ▸ d) t rfl)
  exact aux f.height f rfl

end
end LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
#print axioms step_or_finish
#print axioms frame_termination
