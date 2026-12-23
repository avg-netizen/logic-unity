import LogicUnity.CrossRepo.DotCrossRootJunkNamedClear
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawFrozenSuffixCopy RawIsolatedProduct
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open scoped Ordinal
open Tm

/-- Use a fixed recursion-depth budget for the AllW branch, independent
of arithmetic fuel. This makes every successful leaf eventually constant. -/
def unionLeaf (fuel depth : ℕ) (P : Pat) : Option CutAddr :=
  ((clearName fuel P).orElse fun _=>comp fuel depth P).orElse fun _=>(allWS P depth).map toE

def unionAlt (rec : Pat→Option CutAddr) (fuel depth : ℕ) (P : Pat) : Option CutAddr :=
  (((unionLeaf fuel depth P).orElse fun _=>omegaName rec fuel P).orElse
    fun _=>firstSome (sumAt rec fuel P) P.length).orElse fun _=>backName rec fuel P

def unionComp (fuel : ℕ) : ℕ→Pat→Option CutAddr
  | 0,_=>none
  | k+1,P=>if OmegaLinedSeeds.patternSyntax P then unionAlt (unionComp fuel k) fuel (k+1) P else none

def unionName (fuel : ℕ) (P : Pat) : Option CutAddr := firstSome (fun k=>unionComp fuel k P) (fuel+1)

variable {P Q U D : Pat} {x y : O} {i j : CutAddr}

theorem unionLeaf_sound {f k : ℕ} (V : Valid P) (H : unionLeaf f k P=some i) : Names P i := by
  rcases orElse_cases H with H|H
  · rcases orElse_cases H with H|H
    · exact clearName_sound H
    · exact comp_sound f k H
  · obtain ⟨j,E,rfl⟩:=Option.map_eq_some_iff.mp H
    obtain ⟨x,R,d⟩:=allWS_free E
    exact ⟨V,x,R,denotesE_of d⟩

theorem unionAlt_sound {rec : Pat→Option CutAddr} (sound : ∀ {P i},rec P=some i→Names P i)
    {f k : ℕ} (V : Valid P) (H : unionAlt rec f k P=some i) : Names P i := by
  rcases orElse_cases H with H|H
  · rcases orElse_cases H with H|H
    · rcases orElse_cases H with H|H
      · exact unionLeaf_sound V H
      · unfold omegaName at H
        dsimp only at H
        split at H
        next c=>
          obtain ⟨e,s,d,l⟩:=c
          obtain ⟨j,p,h⟩:=Option.bind_eq_some_iff.mp H
          obtain ⟨w,x,r,t⟩:=sound p
          refine ⟨V,x*ω,?_,timesOmegaR_sound epsilon_jump t h⟩
          rw [e]
          exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
        next=>cases H
    · obtain ⟨c,H⟩:=firstSome_some H
      unfold sumAt at H
      dsimp only at H
      split at H
      next c=>
        obtain ⟨_,e,s,d⟩:=c
        obtain ⟨j,p,H⟩:=Option.bind_eq_some_iff.mp H
        obtain ⟨m,q,H⟩:=Option.bind_eq_some_iff.mp H
        obtain ⟨w,x,r,t⟩:=sound p
        obtain ⟨w',y,r',t'⟩:=sound q
        refine ⟨V,x+y,?_,addR_sound epsilon_jump t t' H⟩
        rw [e]
        exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
      next=>cases H
  · obtain ⟨Q,c,H⟩:=Option.bind_eq_some_iff.mp H
    obtain ⟨j,p,H⟩:=Option.bind_eq_some_iff.mp H
    obtain ⟨_,x,r,t⟩:=sound p
    exact ⟨V,backR_sound epsilon_jump (childOf_iff.mp c) r t H⟩

theorem unionComp_sound (f : ℕ) : ∀ k {P i},unionComp f k P=some i→Names P i
  | 0,_,_,H=>by cases H
  | k+1,P,i,H=>by
    rw [unionComp] at H
    split at H
    · rename_i V
      exact unionAlt_sound (fun h=>unionComp_sound f k h) (valid_iff_syntax.mpr V) H
    · contradiction

theorem unionName_sound {f : ℕ} (H : unionName f P=some i) : Names P i := by
  obtain ⟨k,H⟩:=firstSome_some H
  exact unionComp_sound f k H

theorem unionLeaf_ev (k : ℕ) (P : Pat) : Ev fun f=>unionLeaf f k P :=
  .or (.or (clearName_ev P) (comp_ev k P)) (.const _)

theorem unionComp_ev : ∀ k P,Ev fun f=>unionComp f k P
  | 0,_=>.const none
  | k+1,P=>by
    have ih:=unionComp_ev k
    unfold unionComp unionAlt
    refine .cond (.or (.or (.or (unionLeaf_ev (k+1) P) ?_) ?_) ?_)
    · refine .cond (.bind (ih _) fun f i E=>?_)
      obtain ⟨_,x,_,d⟩:=unionComp_sound f k E
      exact .of (timesOmegaR_settles epsilon_jump d).choose_spec.1
    · refine .first (fun c=>.cond (.bind (ih _) fun f i E=>.bind (ih _) fun g j F=>?_)) _
      obtain ⟨_,x,_,d⟩:=unionComp_sound f k E
      obtain ⟨_,y,_,d'⟩:=unionComp_sound g k F
      exact .of (addR_settles epsilon_jump d d').choose_spec.1
    · refine .bind (.const _) fun _ Q _=>.bind (ih _) fun f i E=>?_
      obtain ⟨_,x,_,d⟩:=unionComp_sound f k E
      exact .of (backR_settles epsilon_jump P d).choose_spec

#print axioms unionComp_sound
#print axioms unionName_sound
#print axioms unionComp_ev
end LogicUnity.CrossRepo.DotCrossRootJunkWord
