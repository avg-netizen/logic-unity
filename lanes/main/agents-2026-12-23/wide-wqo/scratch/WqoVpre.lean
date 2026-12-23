import LogicUnity.CrossRepo.RoadCrossRootWqoVcls

/-!
# CROSS-ROOT: relations on tapes that contain the prefixes

A tape is a prefix of longer tapes whose rank absorbs its own: in `x + z = y` the front `x` leaves no trace in the rank.

* `tape_prefix`: the canonical tape of a term is a prefix of that of every sum `app s u`.
* **`prefix_forces`**: let `R` be a relation on the tapes of `OrdP` of rank below `β` that holds between a tape and its extensions and does not separate tapes of equal rank.
  Then `R P Q` for all such tapes with `rank P ≤ rank Q`. No transitivity is used. So a covering that respects ranks, forgets how a rank is written, and
  contains any embedding of rows that extends the prefixes, is the comparison of ranks.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
variable {P Q : Pat} {s t u : Te Ix} {x y β : O}

theorem lift_prefix {A B : Pat} (d : ℕ) (h : A <+: B) : Lift d A <+: Lift d B := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨Lift d C,by simp [Lift]⟩
theorem stack_prefix {A B : Pat} (X : Pat) (h : A <+: B) : stack X A <+: stack X B := (List.prefix_append_right_inj _).mpr (lift_prefix _ h)
theorem parts_prefix : ∀ s u : Te Ix, partsZ s <+: partsZ (Te.app s u)
  | .z, _ => List.nil_prefix
  | .pw _ s, u => stack_prefix _ (parts_prefix s u)
  | .ep _ s, u => stack_prefix _ (parts_prefix s u)
theorem tape_prefix (s u : Te Ix) : tapeZ s <+: tapeZ (Te.app s u) := (List.prefix_append_right_inj _).mpr (parts_prefix s u)

/-- **Each rank of the class above that of `s` has a tape that begins with the tape of `s`.** -/
theorem over_prefix (hs : Nz s) (as : AllAtt s) (ht : Nz t) (at' : AllAtt t) (le : vl s ≤ vl t) :
    ∃ Q, OrdP Q ∧ HasRankRaw Q (vl t) ∧ tapeZ s <+: Q := by
  obtain ⟨_,e⟩ := Compose.Te.sub_spec ht hs le
  refine ⟨tapeZ (Te.app s (Compose.Te.sub t s)),tapeZ_inP ?_,?_,tape_prefix _ _⟩
  · exact allAtt_iff.mpr (Te.all_app.mpr ⟨allAtt_iff.mp as,allAtt_iff.mp (all_sub _ at')⟩)
  · have r := (tapeZ_rank (Te.app s (Compose.Te.sub t s))).2
    rwa [vl,Te.val_app,e] at r

/-- **Prefixes and equal ranks force the comparison of ranks.** -/
theorem prefix_forces (R : Pat → Pat → Prop)
    (pre : ∀ P Q x y, OrdP P → OrdP Q → HasRankRaw P x → HasRankRaw Q y → y < β → P <+: Q → R P Q)
    (inv : ∀ P P' Q Q' x y, OrdP P → OrdP P' → OrdP Q → OrdP Q' → HasRankRaw P x → HasRankRaw P' x → HasRankRaw Q y → HasRankRaw Q' y → y < β → R P Q → R P' Q')
    (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (lt : y < β) (le : x ≤ y) : R P Q := by
  have a := termP_spec p
  have b := termP_spec q
  obtain rfl := hasRankRaw_unique hx a.rank
  obtain rfl := hasRankRaw_unique hy b.rank
  obtain ⟨S,hS,rS,h⟩ := over_prefix a.nf (termP_all p) b.nf (termP_all q) le
  have T := tapeZ_inP (termP_all p)
  have rT := (tapeZ_rank (termP P p)).2
  exact inv _ _ _ _ _ _ T p hS q rT hx rS hy lt (pre _ _ _ _ T hS rT rS lt h)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.over_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.prefix_forces
