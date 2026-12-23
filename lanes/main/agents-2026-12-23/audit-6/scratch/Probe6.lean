import LogicUnity.CrossRepo.RoadCrossRootOpsNamTape
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
import LogicUnity.CrossRepo.RoadCrossRootOpsFacts
import LogicUnity.CrossRepo.RoadCrossRootWqoWnew
import LogicUnity.CrossRepo.RoadCrossRootWqoWex
import LogicUnity.CrossRepo.RoadCrossRootWqoWdec
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
#print PointerCover.Stack.height
#check @height_fixes
#check @epsilon_jump
/-- The height is closed under the epsilon function. -/
theorem height_epsilon {x : O} (h : x < height εF) : ε_ x < height εF := by
  have f := height_fixes epsilon_jump 0
  have : ε_ (height εF) = height εF := f
  rw [← this]; exact (epsilon_jump.normal.strictMono) h
/-- The "new" ranks of the wider class are ranks of `OrdK`. -/
theorem newI_low (n : ℕ) : ε_ ((ω:O)^Wide.newI n) < height εF := by
  have c : coreBound < height εF := by
    obtain ⟨x,r,_⟩ := nameOf_spec (OrdZ.base factor_tree).toK
    rw [hasRankRaw_unique factor_block.rank r]
    obtain ⟨y,s,l⟩ := OrdK.low (OrdZ.base factor_tree).toK
    rwa [hasRankRaw_unique r s]
  have w : (ω:O) < height εF := by
    have := nonote_repr_lt_coreBound omegaNote
    rw [omegaNote_repr] at this; exact this.trans c
  have o : (1:O) < height εF := one_lt_omega0.trans w
  refine height_epsilon (height_opow w (height_add (height_mul c ?_) o))
  exact (nat_lt_omega0 _).trans w
theorem new_ordK (n : ℕ) : ∃ P, OrdK P ∧ HasRankRaw P (ε_ ((ω:O)^Wide.newI n)) := ordK_ranks.mpr (newI_low n)
theorem mixP_namedC : NamedC tabS mixP := seeds_named (.mul (.leaf (.inr ⟨_,atom_asm⟩)) (.leaf (.inl rfl)))
#print axioms new_ordK
#eval canonK stem CNam.stemK_in
#eval canonK stem CNam.stemK_in == stem
#eval (canonK stem CNam.stemK_in).length
/-- `letter_new` needs a description `idx c`: a tree with a description `low f` is no letter of the wider class. -/
theorem low_no_letter (f : NONote) (ok : (Desc.low f).Ok) : Wide.letB (some (.at (Wide.ofD (.low f)) .z)) = false := by
  have h := Wide.ofD_spec ok
  have n := Wide.nf_atom h.1
  have v : (Wide.Tm.at (Wide.ofD (.low f)) .z).val = ε_ f.repr := by rw [Wide.vat]; exact h.2
  have a : Wide.small (.at (Wide.ofD (.low f)) .z) = false := Wide.at_not_small h.1
  have b : Wide.large (.at (Wide.ofD (.low f)) .z) = false := by
    by_contra k
    have k := (Wide.large_iff n).mp (by simpa using k)
    rw [v] at k
    have g : ε_ f.repr < ε_ (coreBound:O) := epsilon_jump.normal.strictMono (nonote_repr_lt_coreBound f)
    have g : ε_ f.repr < coreBound := g.trans_eq core_fixed
    exact absurd k (not_le.mpr g)
  simp [Wide.letB,a,b]
#print axioms low_no_letter
#eval (Wide.wA (.ix Wide.lowT)).rows.length
#eval ((stem ++ (Wide.wA (.ix Wide.lowT)).rows).length, newT.length, (selfT 0).length, mixP.length)
#check @cl_seed
#print axioms newT_spec
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
#eval (tapeZ (.pw .z (.pw .z .z)), tapeC (1+1), tapeZ (.pw (.pw .z .z) .z), tapeC (CNam.mulW 1))
