import LogicUnity.CrossRepo.SubtleSplit
import LogicUnity.CrossRepo.RnKunenCoiterationFodor

/-! The ZFC dichotomy for rank existence.

On the ordinals below a regular uncountable cardinal the club filter is a normal filter, and so
is its restriction to any stationary set `Z`.  So `ranked_or_split` applies with no hypothesis.

* `ranked_or_split_stationary`: for a regular uncountable `θ`, either every valid pattern has
  a rank, or **every** stationary `Z ⊆ θ` is cut into two stationary pieces by a set derived from
  the single assignment `assign` (parameters below `θ`, quantifiers "for club many in `Z`").
* `zfc_dichotomy`: the case `θ = ℵ₁`, `Z = ω₁`, a theorem of ZFC. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.RnKunenCoiterationFodor
open Cardinal

universe u

variable {θ : Cardinal.{u}}

/-- Sets that contain the points of `Z` in some club. -/
def clubOn (hθ : θ.IsRegular) (hω : ℵ₀ < θ) (Z : Set (Pt θ)) : Filter (Pt θ) where
  sets := {S | ∃ C : Set (Pt θ), IsClub C ∧ Z ∩ C ⊆ S}
  univ_sets := ⟨_, isClub_limit hθ hω, Set.subset_univ _⟩
  sets_of_superset := by
    rintro S T ⟨C, hC, h⟩ st
    exact ⟨C, hC, h.trans st⟩
  inter_sets := by
    rintro S T ⟨C, hC, h⟩ ⟨D, hD, h'⟩
    exact ⟨C ∩ D, isClub_inter hθ hω hC hD,
      fun x hx => ⟨h ⟨hx.1, hx.2.1⟩, h' ⟨hx.1, hx.2.2⟩⟩⟩

theorem mem_clubOn {hθ : θ.IsRegular} {hω : ℵ₀ < θ} {Z S : Set (Pt θ)} :
    S ∈ clubOn hθ hω Z ↔ ∃ C : Set (Pt θ), IsClub C ∧ Z ∩ C ⊆ S := Iff.rfl

theorem isClub_tail (hω : ℵ₀ < θ) (a : Pt θ) : IsClub (Set.Ioi a) := by
  constructor
  · intro d hd ne _ m lub
    obtain ⟨t, ht⟩ := ne
    exact lt_of_lt_of_le (hd ht) (lub.1 ht)
  · intro b
    obtain ⟨c, hc⟩ := above hω (max a b)
    exact ⟨c, (le_max_left _ _).trans_lt hc, ((le_max_right _ _).trans_lt hc).le⟩

/-- The club filter restricted to a stationary set is normal. -/
def clubNormal (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {Z : Set (Pt θ)} (hZ : IsStationary Z) :
    NormalFilter (Pt θ) where
  F := clubOn hθ hω Z
  proper := by
    refine ⟨fun e => ?_⟩
    have : (∅ : Set (Pt θ)) ∈ clubOn hθ hω Z := by rw [e]; exact Filter.mem_bot
    obtain ⟨C, hC, h⟩ := this
    obtain ⟨x, hx⟩ := hZ C hC
    exact h hx
  tail a := ⟨_, isClub_tail hω a, Set.inter_subset_right⟩
  countable H hH := by
    choose C hC h using hH
    refine ⟨⋂ i : ULift.{u + 1} ℕ, C i.down, isClub_iInter hθ hω (by simpa using hω) _
      fun i => hC _, ?_⟩
    rintro x ⟨hx, hx'⟩
    refine Set.mem_iInter.mpr fun n => h n ⟨hx, ?_⟩
    exact Set.mem_iInter.mp hx' ⟨n⟩
  diag H hH := by
    choose C hC h using hH
    refine ⟨_, isClub_diagInter hθ hω C hC, ?_⟩
    rintro x ⟨hx, hx'⟩ a ha
    exact h a ⟨hx, hx' a ha⟩

/-- A set outside the filter has a stationary complement in `Z`. -/
theorem stationary_of_notMem {hθ : θ.IsRegular} {hω : ℵ₀ < θ} {Z S : Set (Pt θ)}
    (h : S ∉ clubOn hθ hω Z) : IsStationary (Z ∩ Sᶜ) := by
  intro C hC
  by_contra no
  apply h
  refine ⟨C, hC, fun x hx => ?_⟩
  by_contra hS
  exact no ⟨x, ⟨hx.1, hS⟩, hx.2⟩

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves

/-- **If some valid pattern has no rank, every stationary set is split** by a set derived from
the assignment `assign`. -/
theorem ranked_or_split_stationary (hθ : θ.IsRegular) (hω : ℵ₀ < θ) :
    (∀ P : Pat, Valid P → Ranked P) ∨ ∀ Z : Set (Pt θ), IsStationary Z →
      ∃ p m k s, IsStationary (Z ∩ rankSet (clubOn hθ hω Z) p m k s) ∧
        IsStationary (Z ∩ (rankSet (clubOn hθ hω Z) p m k s)ᶜ) := by
  by_cases R : ∀ P : Pat, Valid P → Ranked P
  · exact Or.inl R
  · refine Or.inr fun Z hZ => ?_
    rcases ranked_or_split (clubNormal hθ hω hZ) with h | ⟨p, m, k, s, h1, h2⟩
    · exact absurd h R
    · refine ⟨p, m, k, s, ?_, stationary_of_notMem (hθ := hθ) (hω := hω) h1⟩
      have := stationary_of_notMem (hθ := hθ) (hω := hω) h2
      rwa [compl_compl] at this

theorem univ_stationary (hω : ℵ₀ < θ) :
    IsStationary (Set.univ : Set (Pt θ)) := by
  intro C hC
  obtain ⟨x, hx, -⟩ := hC.isCofinal (pt_zero hω)
  exact ⟨x, trivial, hx⟩

theorem reg1 : (aleph 1 : Cardinal.{0}).IsRegular := aleph1_isRegular_and_uncountable.1

theorem unc1 : ℵ₀ < (aleph 1 : Cardinal.{0}) := by simp [← Cardinal.aleph_zero]

/-- **ZFC dichotomy.**  Either every valid pattern has a rank, or a subset of `ω₁` derived from
the assignment `assign` is stationary and co-stationary. -/
theorem zfc_dichotomy :
    (∀ P : Pat, Valid P → Ranked P) ∨
      ∃ p m k s, IsStationary (rankSet (clubOn reg1 unc1 Set.univ) p m k s) ∧
        IsStationary (rankSet (clubOn reg1 unc1 Set.univ) p m k s)ᶜ := by
  rcases ranked_or_split_stationary reg1 unc1 with h | h
  · exact Or.inl h
  · obtain ⟨p, m, k, s, h1, h2⟩ := h Set.univ (univ_stationary unc1)
    rw [Set.univ_inter] at h1 h2
    exact Or.inr ⟨p, m, k, s, h1, h2⟩

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_or_split_stationary
#print axioms LogicUnity.CrossRepo.SubtleOmega.zfc_dichotomy
