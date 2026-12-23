import LogicUnity.CrossRepo.RoadCrossRootGenName
import LogicUnity.CrossRepo.DotCrossRootGapAll
import LogicUnity.CrossRepo.RoadCrossRootGenCut

/-!
# CROSS-ROOT: the writer without the letter scan

`writeC` is `writeF` with the computed block `cutOf`. `writeC_hits`: whatever `writeF` returns,
`writeC` returns. `nameC` names every described rank: with it from the seed on, and with Dot's
`DotCrossRootGapCompile.name` for the ranks ε_f, f < ε₀. `nameC_sound`, `nameC_total`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {T : ℕ → Pat} {U V : Pat} {D E : Desc}

theorem hits_split {ι κ : Type} {p : Trial ι} {q : ι → Trial κ} {w : κ} (h : Hits (p.thenDo q) w) :
    ∃ v, Hits p v ∧ Hits (q v) w := by
  obtain ⟨n,h⟩ := h
  obtain ⟨v,a,b⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v,⟨n,a⟩,⟨n,b⟩⟩

theorem small_cut {f : NONote} {Y : Pat} (h : Hits (smallTrialQ f) Y) : Y = cutOf f.1 :=
  h.elim fun _ h => pickQ_cut h

mutual
  def writeC (T : ℕ → Pat) : Expr → Trial Result
    | .seed => ret (factorRows,[])
    | .move i u v s => (writeC T u).thenDo fun a =>
        (writeC T v).thenDo fun b => (writeCS T s).thenDo (recordR T i a b)
  def writeCS (T : ℕ → Pat) : Cnf → Trial Letters
    | [] => ret ([],[])
    | (none,f)::s => (writeCS T s).thenDo fun t => ret (cutOf f.1 :: t.1,t.2)
    | (some u,f)::s => (writeC T u).thenDo fun a =>
          (writeCS T s).thenDo fun t => ret (putLetter a (cutOf f.1) t)
end

mutual
  /-- **The fast writer returns the same root.** -/
  theorem writeC_hits (T : ℕ → Pat) : ∀ (u : Expr) {r : Result},
      Hits (writeF T u) r → Hits (writeC T u) r
    | .seed, r, h => by rw [writeF] at h; rw [writeC]; exact h
    | .move i u v s, r, h => by
      rw [writeF] at h
      obtain ⟨a,ha,h⟩ := hits_split h
      obtain ⟨b,hb,h⟩ := hits_split h
      obtain ⟨c,hc,h⟩ := hits_split h
      rw [writeC]
      exact (writeC_hits T u ha).next ((writeC_hits T v hb).next ((writeCS_hits T s hc).next h))
  theorem writeCS_hits (T : ℕ → Pat) : ∀ (s : Cnf) {r : Letters},
      Hits (writeFS T s) r → Hits (writeCS T s) r
    | [], r, h => by rw [writeFS] at h; rw [writeCS]; exact h
    | (none,f)::s, r, h => by
      rw [writeFS] at h
      obtain ⟨Y,hY,h⟩ := hits_split h
      obtain ⟨t,ht,h⟩ := hits_split h
      obtain rfl := small_cut hY
      rw [writeCS]
      exact (writeCS_hits T s ht).next h
    | (some u,f)::s, r, h => by
      rw [writeFS] at h
      obtain ⟨a,ha,h⟩ := hits_split h
      obtain ⟨Y,hY,h⟩ := hits_split h
      obtain ⟨t,ht,h⟩ := hits_split h
      obtain rfl := small_cut hY
      rw [writeCS]
      exact (writeC_hits T u ha).next ((writeCS_hits T s ht).next h)
end

def idxNameC (T : ℕ → Pat) (w : Expr) (c : Cnf) : Trial (List Step) :=
  (writeC T w).thenDo fun r => (writeCS T c).thenDo fun s =>
    ((debitR r.1 s.1).thenDo fun e => spendR T r.1 (e.getD [])).thenDo fun Y =>
      atRootR T (lastSum c) Y

theorem idxNameC_hits {w : Expr} {c : Cnf} {m : List Step} (h : Hits (idxName T w c) m) :
    Hits (idxNameC T w c) m := by
  obtain ⟨r,hr,h⟩ := hits_split h
  obtain ⟨s,hs,h⟩ := hits_split h
  exact (writeC_hits T w hr).next ((writeCS_hits T c hs).next h)

/-- Names without a scan over tape codes. -/
def nameC (fuel : ℕ) : Desc → Option CutAddr
  | .low f => DotCrossRootGapCompile.name fuel f
  | .idx ((some w,f)::t) => ((idxNameC epsStep w ((some w,f)::t)).run fuel).map fun m =>
      toE (lastSum ((some w,f)::t),m)
  | .idx _ => none

theorem nameC_sound (ok : D.Ok) (h : nameC fuel D = some i) : denotesE epsStep i D.rank := by
  cases D with
  | low f => exact DotCrossRootGapCompile.name_sound h
  | idx c =>
    obtain ⟨gc,pc,w,f,t,rfl⟩ := ok
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m',hit,d⟩ := idxName_hits gc pc
    obtain rfl := trial_value (idxNameC_hits hit) hm
    exact denotesE_of d

/-- **Every described rank has a name.** -/
theorem nameC_total (ok : D.Ok) : Some' fun fuel => nameC fuel D := by
  cases D with
  | low f => exact DotCrossRootGapCompile.name_total f
  | idx c =>
    obtain ⟨gc,pc,w,f,t,rfl⟩ := ok
    obtain ⟨m,hit,_⟩ := idxName_hits gc pc
    obtain ⟨N,hit⟩ := idxNameC_hits hit
    refine ⟨N,fun fuel hf => ?_⟩
    change (((idxNameC epsStep w ((some w,f)::t)).run fuel).map _).isSome = true
    rw [(idxNameC epsStep w ((some w,f)::t)).stays hf hit]
    rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
