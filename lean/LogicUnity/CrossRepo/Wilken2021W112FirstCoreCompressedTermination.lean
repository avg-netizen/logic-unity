import LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment

namespace LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
noncomputable section

inductive Frame (C : Block)
  | singleton (p : Grid) (u : O) (s : State C)
      (endU : tEnd u=s.x) (nz : u≠0)
      (N : NuRegularRows (p++[[u]])) (core : (initialSegment (p++[[u]])).1=0)
      (align : s.stack.refs=rs (p++[[u]]) (p.length+1) 0)
  | maximalMu (p : Grid) (pre : List O) (u : O) (s : State C)
      (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
      (N : NuRegularRows (p++[pre++[u,s.enter.μ]]))
      (core : (initialSegment (p++[pre++[u,s.enter.μ]])).1=0)
      (align : s.enter.refs=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1))

def Frame.grid {C : Block} : Frame C → Grid
  | .singleton p u _ .. => p++[[u]]
  | .maximalMu p pre u s .. => p++[pre++[u,s.enter.μ]]

def Frame.height {C : Block} : Frame C → ℕ
  | .singleton _ _ s .. => 2*termRank s s.x+1
  | .maximalMu _ _ _ s .. => 2*termRank s s.x

def Terminates (g : Grid) : Prop := ∃ n t, run n g=some t ∧ nextRows t=none

theorem terminates_of_step {g next : Grid} (S : nextRows g=some next) (T : Terminates next) :
    Terminates g := by
  obtain ⟨n,t,h,e⟩ := T
  exact ⟨n+1,t,by rwa [run,S,Option.bind_some],e⟩

theorem log_notzero {a x : O} (A : IsAddPrincipal a) (X : IsAddPrincipal x) (up : a < x) :
    log ω (x/a) ≠ 0 := by
  obtain ⟨_,P,H,_⟩ := principal_quotient A X up
  obtain ⟨j,J⟩ := principal_eq_opow P.1 P.2
  rw [← J,log_opow one_lt_omega0]
  rintro rfl
  exact H.ne (by simpa using J)

theorem step_or_stop {C : Block} (floor : C.floor=1) (f : Frame C) :
    nextRows f.grid=none ∨ ∃ h : Frame C, nextRows f.grid=some h.grid ∧ h.height < f.height := by
  cases f with
  | singleton p u s eu nz N c al =>
    have P : IsAddPrincipal s.x := eu ▸ tEnd_spec nz
    have b : (unit (p++[[u]]) (p.length+1)).value=s.stack.base := by
      rw [actual_unit p [u] N c,← al,stack_base_last,floor]
    have end1 : endpoint (p++[[u]]) (p.length+1) 1=tEnd u := by
      unfold endpoint nth entryAt
      simp
    have le : s.stack.base ≤ s.x := by
      rw [← b,← eu,← end1]
      exact core_unit_le_endpoint c (p.length+1) (by rw [end1,eu]; exact P.2.bot_lt)
    rcases le.eq_or_lt with eq | up
    · left
      change nextRows (p++[[u]])=none
      rw [choose_singleton,b,eu]
      rw [(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,eq⟩))]
      rfl
    · right
      by_cases e : IsEps s.x
      · have S := singleton_nu p u s floor eu e up N c al
        obtain ⟨N',c',A⟩ := nu_entry_aligned p [] u s eu e up N c al
        exact ⟨.maximalMu p [] u s eu e up N' c' A,S,by simp [Frame.height]⟩
      · let a := log ω (s.x/s.stack.base)
        obtain ⟨S,N',c',t,et,at',D⟩ := singleton_log_macro p u s floor eu P up e N c al
        have P' : IsAddPrincipal s.stack.base := by
          rcases s.stack.baseE s.legal with h | h
          · rw [h]; exact ⟨isPrincipal_add_one,one_ne_zero⟩
          · exact epsP₁₉ h
        refine ⟨.singleton (p++[[u]]) a t et.symm (log_notzero P' P up) N' c' ?_,S,?_⟩
        · simpa [Nat.add_assoc] using at'
        · simp only [Frame.height]
          omega
  | maximalMu p pre u s eu e up N c al =>
    right
    by_cases go : continuedNu s.x s.enter.μ s.enter.cap
    · let t := (epsilonCall s e up).dst
      have es := epsilonCall_shape s e up
      have X : t.x=s.enter.μ := es.2.trans go.2.2.symm
      have et : tEnd s.enter.μ=t.x := by
        rw [X,tEnd_of_principal (mu_principal_pos s e up).1.1 (mu_principal_pos s e up).1.2]
      have E : IsEps t.x := X.symm ▸ go.2.1
      have U : t.stack.base < t.x := by change s.x < t.x; exact X.symm ▸ go.1
      have A : t.stack.refs=rs (p++[(pre++[u])++[s.enter.μ]]) (p.length+1) (pre++[u]).length := by
        change (epsilonCall s e up).dst.stack.refs=_; simpa [es.1,List.append_assoc] using al
      obtain ⟨N',c',A'⟩ := nu_entry_aligned p (pre++[u]) s.enter.μ t et E U
        (by simpa [List.append_assoc] using N) (by simpa [List.append_assoc] using c) A
      refine ⟨.maximalMu p (pre++[u]) s.enter.μ t et E U N' c' A',continue_nu p pre u s eu e up go,?_⟩
      have D := lambda_strict s e up
      change 2*termRank t t.x < 2*termRank s s.x
      change termRank t t.x < termRank s s.x at D
      omega
    · obtain ⟨N',c',t,et,A',D⟩ := exit_nu p pre u s floor e up N c al
      have S := nu_kappa p pre u s eu e up go
      have nz : s.enter.cap ≠ 0 := ((epsP₁₉ e).2.bot_lt.trans_le (mu_data s e up).2.2.2.1).ne'
      refine ⟨.singleton (p++[pre++[u,s.enter.μ]]) s.enter.cap t et.symm nz N' c' ?_,S,?_⟩
      · simpa [Nat.add_assoc] using A'
      · simp only [Frame.height]
        omega

theorem frame_termination {C : Block} (floor : C.floor=1) (f : Frame C) :
    Terminates f.grid := by
  have aux (n : ℕ) : ∀ f : Frame C, f.height=n → Terminates f.grid := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn
      rcases step_or_stop floor f with B | ⟨t,S,d⟩
      · exact ⟨0,f.grid,rfl,B⟩
      · exact terminates_of_step S (ih _ (hn ▸ d) t rfl)
  exact aux f.height f rfl

end
end LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
#print axioms step_or_stop
#print axioms frame_termination
