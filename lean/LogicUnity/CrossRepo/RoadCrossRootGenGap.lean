import LogicUnity.CrossRepo.RoadCrossRootGenJoint
import LogicUnity.CrossRepo.DotCrossRootGapTermAll

/-!
# CROSS-ROOT: the joint translator with Dot's reader for gap terms

`joinC`: the clause `allC` of the general closings with Dot's `blockG`, which reads literal
blocks whose exponent is a term below `ε_ε₀`. `nameU` is total on the union of both classes.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open LogicUnity.CrossRepo.DotCrossRootGapTermAssembly (blockG blockG_sound blockG_settles GapAssembly
  AssemblyG redundant redundant_assembly)

/-- The clause of the general closings, then the gap-term reader. The cheap clauses go first. -/
def joinC : Clause := fun n P => (fastC n P).orElse fun _ => (blockG n P).orElse fun _ => allC n P

theorem joinC_sound : SoundOn Low joinC := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact fastC_sound h
  rcases orElse_split h with h|h
  · exact blockG_sound h
  · exact allC_sound l h

def WideU (P : Pat) : Prop := WideG P ∨ GapAssembly P

theorem joinC_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ WideU P) joinC := by
  rintro P ⟨v,l,h|⟨U,rfl,h⟩⟩
  · obtain ⟨N,a⟩ := allC_settles ⟨v,l,h⟩
    exact ⟨N,fun n hn => orElse_some (orElse_some (a n hn))⟩
  · obtain ⟨N,a⟩ := blockG_settles h
    exact ⟨N,fun n hn => orElse_some (orElse_some' (a n hn))⟩

def nameU : ℕ → Pat → Option CutAddr := nameJ joinC

/-- **Sound below the height.** -/
theorem nameU_sound {f : ℕ} (l : Low P) (h : nameU f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed joinC_sound l h

/-- **It names every target in the closure of both classes.** -/
theorem nameU_total (h : JointInput WideU P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameU fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed joinC_sound joinC_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameU_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

theorem wideG_U (h : JointInput WideG P) : JointInput WideU P := h.mono fun _ k => .inl k

/-- Dot's class is included. -/
theorem gap_U (h : JointInput DotCrossRootGapTermAssembly.WideG P) : JointInput WideU P :=
  h.mono fun _ k => k.elim .inr fun k => .inl (k.elim
    (fun ⟨U,e,s⟩ => .inl ⟨U,e,s.gen⟩) fun k => .inr (.inr k))

/-- **The rest.** A valid ranked tape is in the closure, or a prime part outside `WideU`
reaches a transient call. -/
theorem translator_restU (v : Valid P) (r : Ranked P) (h : ¬ JointInput WideU P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ WideU Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q,p,q,k,?_⟩
  by_contra m
  exact k (.inl (.inr (.inl fun R hR e => m ⟨R,hR,e⟩)))

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
