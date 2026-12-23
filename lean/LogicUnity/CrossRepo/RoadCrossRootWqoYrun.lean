import LogicUnity.CrossRepo.RoadCrossRootWqoYblk
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
/-!
# CROSS-ROOT: programs for `OrdW` that run

The programs of `WqoXcls` and `WqoXops` read blocks with `rdX`, a search through all trees below a bound. Here they are written again with `rdF`, and each is equal to the old one.
* `valWF_eq`, `termWF_eq`, `canonWF_eq`, `readWF_eq`, `cmpWF_eq`, `addWF_eq`, `timWF_eq`, `powWF_eq`.
* **`runW`**: a program from a tape and a depth to the canonical tape, without a proof as an argument. `runW_sound`: an answer means that the tape is in the class, and the answer is its
  canonical tape. `runW_found`: on the class every large depth answers.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te childOf childOf_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel lay_parts)
namespace Wide
variable {P Q U : Pat} {k n : ℕ} {t : Te NA} {x y : O}

/-! ## Leaves -/

def rdWG (rd : Pat → Option Tm) (h : rd = rdX) (U : Pat) : Option (Te NA) := match e : rd U with
  | none => none
  | some t => some (toW t (rdX_reads (by rw [← h]; exact e)).1.1)
/-- The term of the exponent of a wide block. -/
def rdWF (U : Pat) : Option (Te NA) := rdWG rdF rdF_eq U
theorem rdWG_eq {rd : Pat → Option Tm} (h : rd = rdX) : rdWG rd h = rdW := by subst h; rfl
theorem rdWF_eq : rdWF = rdW := funext fun U => congrFun (rdWG_eq rdF_eq) U

def leafWF (P : Pat) : Option (Te NA) :=
  ((LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor P).map fun m => toW (noteT m) (noteT_spec m).1).orElse fun _ =>
    if P = stem ++ P.drop 3 then (rdWF (P.drop 3)).map Te.pow else none
theorem leafWF_eq : leafWF = leafW := by funext P; unfold leafWF leafW; rw [rdWF_eq]
def leafWBF (P : Pat) : Bool := (leafWF P).isSome
theorem leafWBF_eq : leafWBF = leafWB := by funext P; unfold leafWBF leafWB; rw [leafWF_eq]

/-! ## The search -/

/-- **`OrdW` is decidable on valid ranked tapes**, by a program that runs. -/
def decWF (v : Valid P) (r : Ranked P) : Decidable (OrdW P) :=
  @decidable_of_iff _ _ (by rw [leafWBF_eq]; exact clsW_iff) (decCls leafWBF v r)

def valWF : ℕ → Pat → Option (Te NA)
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafWF P).orElse fun _ => omegaW (valWF k) P).orElse fun _ => firstSome (sumW (valWF k) P) P.length).orElse
        fun _ => backW (valWF k) P
    else none
theorem valWF_eq : ∀ k, valWF k = valW k
  | 0 => rfl
  | k+1 => by funext P; rw [valWF,valW,valWF_eq k,leafWF_eq]

theorem someF (p : OrdW P) : ∃ k, (valWF k P).isSome = true := by
  obtain ⟨k,h⟩ := p.some; exact ⟨k,by rw [valWF_eq]; exact h⟩
def termWF (P : Pat) (p : OrdW P) : Te NA := (valWF (Nat.find (someF p)) P).get (Nat.find_spec (someF p))
theorem termWF_eq (p : OrdW P) : termWF P p = termW P p :=
  (valW_sound (Nat.find (someF p)) (by rw [← valWF_eq]; exact (Option.some_get _).symm)).unique (termW_spec p)

def canonWF (P : Pat) (p : OrdW P) : Pat := tapeT (termWF P p)
theorem canonWF_eq (p : OrdW P) : canonWF P p = canonW P p := by rw [canonWF,termWF_eq]; rfl
def cmpWF (P Q : Pat) (p : OrdW P) (q : OrdW Q) : Ordering := Te.cmp (termWF P p) (termWF Q q)
theorem cmpWF_eq (p : OrdW P) (q : OrdW Q) : cmpWF P Q p q = cmpW P Q p q := by rw [cmpWF,termWF_eq,termWF_eq]; rfl
def addWF (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.add (termWF P p) (termWF Q q))
def timWF (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.mulT (termWF P p) (termWF Q q))
def powWF (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.opowT (termWF P p) (termWF Q q))
theorem addWF_eq (p : OrdW P) (q : OrdW Q) : addWF P p Q q = addW P p Q q := by rw [addWF,termWF_eq,termWF_eq]; rfl
theorem timWF_eq (p : OrdW P) (q : OrdW Q) : timWF P p Q q = timW P p Q q := by rw [timWF,termWF_eq,termWF_eq]; rfl
theorem powWF_eq (p : OrdW P) (q : OrdW Q) : powWF P p Q q = powW P p Q q := by rw [powWF,termWF_eq,termWF_eq]; rfl

/-- For a valid ranked tape: the canonical tape, or no. The two proofs are not used in the run. -/
def readWF (P : Pat) (v : Valid P) (r : Ranked P) : Option Pat :=
  match decWF v r with
  | .isTrue p => some (canonWF P p)
  | .isFalse _ => none
theorem readWF_eq (v : Valid P) (r : Ranked P) : readWF P v r = readW P v r := by
  unfold readWF
  split
  next p _ => rw [readW_eq v r p,canonWF_eq]
  next p _ =>
    symm
    exact Option.not_isSome_iff_eq_none.mp fun h => p ((readW_iff v r).mp h)

/-! ## Without a proof as an argument -/

/-- **An answer of the search shows that the tape is in the class.** -/
theorem valW_in : ∀ (k : ℕ) {P : Pat} {t : Te NA}, valW k P = some t → OrdW P
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have into := @valW_in k
    have V := (valW_sound (k+1) h).valid
    unfold valW at h
    split at h
    swap; · cases h
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · rcases leafW_iff.mp (by rw [h]; rfl) with ⟨v,c⟩|⟨U,rfl,b⟩
          · exact .clear v c
          · exact .block b
        · unfold omegaW at h
          dsimp only at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨e,s,d,l⟩ := c
          obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
          have q := into p
          rw [e]; exact .times q ((stableOK_iff q.valid).mp s) (isolatedOK_iff.mp d) l
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumW at h
        dsimp only at h
        split at h
        swap; · cases h
        next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp h
        have q1 := into p
        rw [e]; exact .add q1 (into q) ((stableOK_iff q1.valid).mp s) (isolatedOK_iff.mp d)
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .back (into p) V (childOf_iff.mp c)

/-- The canonical tape, by search to the depth `k`. -/
def runW (k : ℕ) (P : Pat) : Option Pat := (valWF k P).map tapeT
theorem runW_sound (h : runW k P = some Q) : ∃ p : OrdW P, Q = canonW P p := by
  obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [valWF_eq] at e
  exact ⟨valW_in k e,congrArg tapeT ((valW_sound k e).unique (termW_spec _))⟩
theorem runW_found (p : OrdW P) : ∃ N, ∀ k, N ≤ k → runW k P = some (canonW P p) := by
  obtain ⟨N,h⟩ := p.found
  refine ⟨N,fun k l => ?_⟩
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (h k l)
  rw [runW,valWF_eq,e,canonW,(valW_sound k e).unique (termW_spec p)]; rfl
/-- **The class is what the search finds.** -/
theorem runW_iff : (∃ k, (runW k P).isSome = true) ↔ OrdW P := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨Q,h⟩ := Option.isSome_iff_exists.mp h
    exact (runW_sound h).1
  · intro p
    obtain ⟨N,h⟩ := runW_found p
    exact ⟨N,by rw [h N le_rfl]; rfl⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
