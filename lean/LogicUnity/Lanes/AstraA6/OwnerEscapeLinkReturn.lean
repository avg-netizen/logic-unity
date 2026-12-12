import LogicUnity.Lanes.AstraA6.OwnerEscapeAnchor
import LogicUnity.Lanes.AstraA6.InitFirstChildren

/-! The owner-link limit left by an empty template has only
length-preserving owner-chain work. Its next terminal pivot is
the prior owner address h. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

def EscapeSite.linkChild {d n : ℕ} (s : EscapeSite d n) (m : ℕ) : Pat :=
  s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v (2^m)

def EscapeSite.linkPrefix {d n : ℕ} (s : EscapeSite d n) (m : ℕ) : Pat :=
  s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v (2^m-1)

def EscapeSite.linkReturn {d n : ℕ} (s : EscapeSite d n) (m : ℕ) : Pat :=
  s.linkPrefix m++[nodeRow s.h (s.v+(2^m-1))]

theorem EscapeSite.E_anchorTerminal {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    E s.anchorTerminal m=some (s.linkChild m) := by
  have dh := s.dh
  have hv := s.hv
  rw [EscapeSite.anchorTerminal,E_concat,nodeRow,if_neg (show s.v≠0 by omega)]
  change Eiter s.v m (s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v 1)=_
  rw [Eiter_fixedStemRows s.size (by omega) (by simp; omega),one_mul]
  rfl

private theorem fixedStemRows_even (u : Row) (v k : ℕ) (h : u.length=4) :
    ∀ r∈fixedStemRows u 3 v k, suitable r.1=false := by
  induction k with
  | zero=>intro r hr; simp [fixedStemRows] at hr
  | succ k ih=>
    intro r hr
    rw [fixedStemRows,List.mem_append] at hr
    rcases hr with old|last
    · exact ih _ old
    · obtain rfl := List.mem_singleton.mp last
      simp [suitable,h]

theorem EscapeSite.linkPrefix_stable {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    Stable (s.linkPrefix m) := by
  intro tail r hr fit
  rcases List.mem_append.mp hr with hp|hq
  · simpa only [List.append_assoc,EscapeSite.linkPrefix] using
      s.stable (fixedStemRows [d,d+1,d+2,s.h] 3 s.v (2^m-1)++tail) r hp fit
  · have no := fixedStemRows_even [d,d+1,d+2,s.h] s.v (2^m-1) (by simp) r hq
    exact (Bool.noConfusion (fit.symm.trans no))

theorem EscapeSite.moves_linkReturn {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    moves n (s.linkChild m)=some (s.linkReturn m) := by
  let k := (2:ℕ)^m-1
  have pos : 0<(2:ℕ)^m := by positivity
  have K : (2:ℕ)^m=k+1 := by dsimp [k]; omega
  have eq : s.linkChild m=
      s.linkPrefix m++[([d,d+1,d+2,s.h,s.v+k,s.v+k+1],3)] := by
    unfold EscapeSite.linkChild
    rw [K,fixedStemRows,←List.append_assoc]
    rfl
  have ch : TerminalOwnerChain (s.linkPrefix m) d n := s.chain.append _
  have h0 := s.dh
  rw [eq]
  simpa only [EscapeSite.linkReturn,nodeRow,if_neg (show s.h≠0 by omega)] using
    ch.normalize (a:=s.h) (j:=s.v+k) (s.linkPrefix_stable m)

theorem EscapeSite.linkReturn_case {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    Raw.case (s.linkReturn m)=.limit := by
  obtain ⟨xs,e⟩ := s.starts
  let tail := xs++fixedStemRows [d,d+1,d+2,s.h] 3 s.v (2^m-1)
  have eq : s.linkPrefix m=([0,1,2],1)::tail := by simp [EscapeSite.linkPrefix,tail,e]
  have sz := s.size
  have dh := s.dh
  have hv := s.hv
  have eqpre := congrArg List.length e
  have pos : 0<tail.length := by simp [tail] at *; omega
  have H := shifted_successor_output_case (c:=s.h-2) (j:=s.v+(2^m-1)) pos
  change Raw.case (([([0,1,2],1)] : Pat)++tail++
    [([0,1,2,s.h-2+2,s.v+(2^m-1),s.v+(2^m-1)+1],3)])=.limit at H
  rw [EscapeSite.linkReturn,eq]
  simpa [nodeRow,show s.h-2+2=s.h by omega,show s.h≠0 by omega,List.singleton_append] using H

theorem EscapeSite.linkReturn_rank {d n : ℕ} (s : EscapeSite d n) {α : Ordinal.{0}} :
    HasRankRaw s.anchorTerminal α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m, HasRankRaw (s.linkReturn (m+1)) (f m)) ∧ α=⨆ m,f m := by
  have K := s.anchorTerminal_case
  constructor
  · intro h
    cases h with
    | zero bad | del bad _ | succ bad _ | trans bad _ _ => rw [K] at bad; cases bad
    | lim f q _ eq ranks =>
      exact ⟨f,fun m=>(moves_rank_iff (s.moves_linkReturn (m+1))).mp
        (Option.some.inj ((eq m).symm.trans (s.E_anchorTerminal (m+1))) ▸ ranks m),rfl⟩
  · rintro ⟨f,ranks,rfl⟩
    exact HasRankRaw.lim f (fun m=>s.linkChild (m+1)) K (fun m=>s.E_anchorTerminal (m+1))
      (fun m=>(moves_rank_iff (s.moves_linkReturn (m+1))).mpr (ranks m))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.linkReturn_rank
