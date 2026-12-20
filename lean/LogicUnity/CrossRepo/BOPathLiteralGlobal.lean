import LogicUnity.CrossRepo.BOPathLiteralIndividual
import LogicUnity.CrossRepo.JointPinsFullDemandReduction

/-!
# One cut family through the supremum of all valid raw ranks
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}

open Primrec
open Notation (pathOf number path_number number_path)
variable {X : Type} [Primcodable X]

open OmegaLinedSeeds (patternSyntax)
open JointPinsFullDemandReduction (allRankSup)

def topPath : Address := ⟨[],rfl⟩

theorem root_bound [IsWellOrder Address AddressLT] {p : Pat} (syntaxOK : patternSyntax p=true)
    (ha : HasRankRaw p a) : a<Ordinal.typein AddressLT topPath := by
  classical
  let label (xs : List ℕ) : Ordinal.{0} :=
    if h : universalLive xs=true then Ordinal.typein AddressLT ⟨xs,h⟩ else 0
  have rise : ∀ s p q i,walk universalStep none s=some (some p) → rawStep p i=some q →
      label (s++[i])<label s := by
    intro s p q i atP m
    have last := walk_snoc atP m
    have a₀ : universalLive s=true := by simp [universalLive,atP]
    have a₁ : universalLive (s++[i])=true := by simp [universalLive,last]
    change (if h : universalLive (s++[i])=true then Ordinal.typein AddressLT ⟨s++[i],h⟩ else 0) <
      (if h : universalLive s=true then Ordinal.typein AddressLT ⟨s,h⟩ else 0)
    rw [dif_pos a₁,dif_pos a₀,Ordinal.typein_lt_typein]
    exact kb_extension s i
  let s := [Encodable.encode p]
  have path : walk universalStep none s=some (some p) := by
    simp [s,walk,universalStep,rootStep,startPattern,syntaxOK]
  have live : universalLive s=true := by simp [universalLive,path]
  have bound := raw_rank_bounded_by_addresses label rise ha s path
  have idx : label s=Ordinal.typein AddressLT ⟨s,live⟩ := dif_pos live
  have less : AddressLT ⟨s,live⟩ topPath := KB.beforeRoot _ _
  exact (idx ▸ bound).trans_lt ((Ordinal.typein_lt_typein AddressLT).mpr less)

theorem all_below [IsWellOrder Address AddressLT] : allRankSup < Ordinal.type AddressLT := by
  refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type AddressLT topPath)
  apply Ordinal.iSup_le
  intro p
  exact (root_bound (valid_iff_syntax.mp p.property.1) p.property.2.choose_spec).le

theorem global_segment (H : ∀ P,Valid P→Ranked P) (u : a≤allRankSup) :
    ∃ i, inOrder i=true ∧ Primrec (fun j=>below universalLive i (pathOf j)) ∧
      PrimrecRel leftOf ∧
      ∃ w : IsWellOrder _ (On (below universalLive i)),
        @Ordinal.type _ (On (below universalLive i)) w=a := by
  letI W : IsWellOrder Address AddressLT :=
    universal_isWellOrder (fun P v=>H P (valid_iff_syntax.mpr v))
  letI : IsWellOrder _ (Branch universalLive) := W
  obtain ⟨i,t,w⟩ := initial (l:=universalLive) (u.trans_lt all_below)
  exact ⟨i,t,(below_pr universal_pr).comp (const i) Primrec.id,leftOf_pr,w⟩

theorem common_iff : WellFounded (On universalLive) ↔ ∀ P, Valid P→Ranked P := by
  rw [←universal_literal_order_iff]
  exact ⟨(numberIso universalLive).symm.toRelEmbedding.wellFounded,
    (numberIso universalLive).toRelEmbedding.wellFounded⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.root_bound
#print axioms LogicUnity.CrossRepo.BOPath.Literal.all_below
#print axioms LogicUnity.CrossRepo.BOPath.Literal.global_segment
#print axioms LogicUnity.CrossRepo.BOPath.Literal.common_iff
