import LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
namespace LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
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
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
noncomputable section

def CriticalFrame (a : Event) (f : Frame) : Prop :=
  CleanAfter f.grid a ∧ match f with
  | .singleton _ _ _ s .. => Dominant a.2 s.stack s.x
  | .maximalMu _ _ _ _ s .. => Dominant a.2 s.stack s.x

def ExactTerminal (a : Event) (g : Grid) : Prop :=
  ∃ p x, g=p++[[x]] ∧ x ≠ 0 ∧ tEnd x=a.2 ∧
    (unit g (p.length+1)).address=(a.1.1+1,a.1.2+1) ∧
    (unit g (p.length+1)).value=a.2 ∧
    ∃ c, x=a.2*(c+1)

private theorem find_retained {g : Grid} {a : Event} (H : CleanAfter g a) {z : O} (az : a.2 ≤ z) :
    ∃ b, query z (historyAt 0 g)=some b := by
  have M := clean_retained H az
  cases Q : query z (historyAt 0 g) with
  | none =>
    have E := (query_is_head z (compress (historyAt 0 g))).symm.trans ((query_compress _ _).trans Q)
    have N := List.head?_eq_none_iff.1 E
    simp [N] at M
  | some b => exact ⟨b,rfl⟩

private theorem named_destination_unit {g : Grid} {a : Event} {x : O} {C : Block}
    (t : State C) (H : CleanAfter g a) (az : a.2 ≤ tEnd x)
    (A : t.stack.fullRefs=rs (g++[[x]]) (g.length+1) 0) :
    (unit (g++[[x]]) (g.length+1)).value=t.stack.base := by
  obtain ⟨_,Q⟩ := find_retained H az
  have S := named_singleton_last x Q
  rw [← A] at S
  have ne : t.stack.fullRefs ≠ [] := by intro e; simp [e] at S
  exact Option.some.inj (S.symm.trans (stack_last_full t.stack ne))

private theorem source_base_lower {C : Block} {a : O} {r : Stack C} {z : O}
    (L : r.Legal) (H : Dominant a r z) : C.floor ≤ z := by
  exact ((mem_bases_iff.1 H.2.1).elim (fun e => e.ge) (fun m => (inner_ref_data L a m).1.le)).trans H.2.2.1

theorem critical_frame_step {a : Event} {f : Frame} (H : CriticalFrame a f) :
    (nextRows f.grid=none ∧ ExactTerminal a f.grid) ∨
      ∃ t : Frame, nextRows f.grid=some t.grid ∧ CriticalFrame a t := by
  cases f with
  | singleton C p u s eu nz G base below align =>
    let g := p++[[u]]
    obtain ⟨history,F⟩ := H
    change CleanAfter g a at history
    change Dominant a.2 s.stack s.x at F
    have P : IsAddPrincipal s.x := eu ▸ tEnd_spec nz
    rcases below.eq_or_lt with eq | up
    · left
      have mark : s.x=a.2 := eq ▸ equality_is_critical s.legal (eq.symm ▸ F)
      have atMark : tEnd u=a.2 := eu.trans mark
      have H₀ : CleanAfter p a := by simpa only [g,CleanAfter,history_kappa] using history
      obtain ⟨U,V,W⟩ := terminal_unit H₀ nz atMark
      refine ⟨?_,p,u,rfl,nz,atMark,U,V,W⟩
      change nextRows (p++[[u]])=none
      rw [choose_singleton,base,eu,(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,eq⟩))]
      rfl
    · by_cases e : IsEps s.x
      · right
        have S := singleton_nu_general p u s base eu e up
        obtain ⟨N',A⟩ := nu_entry_general p [] u s eu e up G.nu align
        have G' := good_nu p [] u s.enter.μ G N' (mu_principal_pos s e up).1.2
        have hi : a.2 < s.x := (s.stack.bases_le s.legal _ F.2.1).trans_lt up
        have hist : CleanAfter (p++[[u,s.enter.μ]]) a := by
          apply clean_after_nu history s.enter.μ (by simp)
          simpa [eu] using hi
        exact ⟨.maximalMu C p [] u s eu e up G' A,S,hist,F⟩
      · right
        let y := log ω (s.x/s.stack.base)
        obtain ⟨yn,dec,Y⟩ := quotient_dominant s F P e up
        have B : tEnd y ≤ tEnd u := eu.symm ▸ dec.le
        have tail := singleton_tail_bound p u (tEnd y) B
        have S : nextRows g=some (g++[[y]]) := by
          change nextRows (p++[[u]])=_
          rw [choose_singleton,base,eu]
          simp [choose,interior_not_root s up,up,up.ne,e,append,g,y]
        have I : tEnd y < infOp s.stack.base := dec.trans s.inside
        obtain ⟨b,Bb⟩ := clean_last_survives history Y.2.2.1
        obtain ⟨D,t,X,Bt,A,E⟩ := singleton_exact_filter p u y G.nu B s align yn (dec.le.trans s.cap) I b Bb
        have U := named_destination_unit t history Y.2.2.1 A
        have G' := good_kappa G y yn tail
        have Y' := dominant_filter s t (X.symm ▸ Y) (X.symm ▸ I) Bt (X.symm ▸ E)
        exact ⟨.singleton D g y t X.symm yn G' U Bt A,S,clean_after_kappa history y,Y'⟩
  | maximalMu C p pre u s eu e up G align =>
    let g := p++[pre++[u,s.enter.μ]]
    obtain ⟨history,F⟩ := H
    change CleanAfter g a at history
    change Dominant a.2 s.stack s.x at F
    obtain ⟨yn,Y⟩ := epsilon_dominant s F e up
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
      have Y' : Dominant a.2 t.stack t.x := by
        have Z : t.x=tEnd s.enter.cap := by rw [← go.2.2,et]
        rw [show t.stack=s.enter from es.1,Z]
        exact Y
      have hi : a.2 < tEnd s.enter.μ := (F.2.2.1.trans_lt go.1).trans_eq (X.symm.trans et.symm)
      have hist : CleanAfter (p++[(pre++[u])++[s.enter.μ,t.enter.μ]]) a := by
        have B : CleanAfter (p++[((pre++[u])++[s.enter.μ])]) a := by
          simpa [g,List.append_assoc] using history
        have N : ((pre++[u])++[s.enter.μ]) ≠ [] := by simp
        have lookup : (((pre++[u])++[s.enter.μ])[((pre++[u])++[s.enter.μ]).length-1]?).getD 0=s.enter.μ := by
          simp
        have T := clean_after_nu B t.enter.μ N (by rwa [lookup])
        simpa [List.append_assoc] using T
      exact ⟨.maximalMu C p (pre++[u]) s.enter.μ t et E U G' A',
        continue_nu p pre u s eu e up go,hist,Y'⟩
    · right
      let t := (epsilonCall s e up).dst
      let y := s.enter.cap
      have es := epsilonCall_shape s e up
      have X : t.x=y := es.2
      have A : t.stack.fullRefs=rs g (p.length+1) (pre.length+1) := by
        change (epsilonCall s e up).dst.stack.fullRefs=_
        rw [es.1]
        exact align
      have S : nextRows g=some (g++[[y]]) := nu_kappa p pre u s eu e up go
      have B : tEnd y ≤ t.stack.cap := (tEnd_le yn).trans (show y ≤ t.stack.cap by rw [← X]; exact t.cap)
      have I : tEnd y < infOp t.stack.base := (tEnd_le yn).trans_lt (show y < infOp t.stack.base by rw [← X]; exact t.inside)
      obtain ⟨b,Bb⟩ := clean_last_survives history Y.2.2.1
      obtain ⟨D,w,W,bt,R,E⟩ := wide_exact_filter p (pre++[u,s.enter.μ]) y (pre.length+1)
        (by simp [Nat.add_assoc]) (by omega) G.nu t A yn B I b Bb
      have Y₀ : Dominant a.2 t.stack (tEnd y) := es.1.symm ▸ Y
      have Y' := dominant_filter t w (W.symm ▸ Y₀) (W.symm ▸ I) bt (W.symm ▸ E)
      have R' : w.stack.fullRefs=rs (g++[[y]]) (g.length+1) 0 := by simpa [g] using R
      have U := named_destination_unit w history Y.2.2.1 R'
      have G' := good_kappa G y yn (wide_tail_vacuous p pre u s.enter.μ (tEnd y))
      exact ⟨.singleton D g y w W.symm yn G' U bt R',S,clean_after_kappa history y,Y'⟩

theorem every_run_frame {a : Event} {f : Frame} (H : CriticalFrame a f)
    {n : ℕ} {g : Grid} (R : run n f.grid=some g) :
    ∃ t : Frame, t.grid=g ∧ CriticalFrame a t := by
  induction n generalizing f with
  | zero => exact ⟨f,Option.some.inj R,H⟩
  | succ n ih =>
    rcases critical_frame_step H with ⟨stop,_⟩ | ⟨t,S,T⟩
    · simp [run,stop] at R
    · exact ih T (by simpa [run,S] using R)

theorem terminal_run_exact {a : Event} {f : Frame} (H : CriticalFrame a f)
    {n : ℕ} {g : Grid} (R : run n f.grid=some g) (stop : nextRows g=none) :
    ExactTerminal a g := by
  obtain ⟨t,rfl,T⟩ := every_run_frame H R
  rcases critical_frame_step T with h | ⟨u,S,U⟩
  · exact h.2
  · rw [stop] at S
    contradiction

theorem critical_frame_terminates_exact {a : Event} {f : Frame} (H : CriticalFrame a f) :
    ∃ n g, run n f.grid=some g ∧ nextRows g=none ∧ ExactTerminal a g := by
  obtain ⟨n,g,R,S⟩ := frame_termination f
  exact ⟨n,g,R,S,terminal_run_exact H R S⟩

#print axioms critical_frame_step
#print axioms every_run_frame
#print axioms terminal_run_exact
#print axioms critical_frame_terminates_exact
end
end LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
