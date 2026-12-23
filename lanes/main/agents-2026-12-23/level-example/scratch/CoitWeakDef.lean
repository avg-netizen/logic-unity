import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-!
# A filter game on κ

Two players take turns along the ordinals below δ. At step a the first gives at most |Ω| many subsets of Ω and at most |Ω| many
functions Ω → Ω. The second answers with a filter on Ω that contains her earlier filters and `Decides` what was given: it decides the
sets, it is normal for the functions, it contains the final segments, and countably many of its sets have a common element.

`Answers Ω δ`: no strategy of the first player wins, that is, against each one there is a play of length δ in which all answers are as
required. The definition does not mention an ultrafilter on all subsets of Ω. It is a variant of the γ-filter property of Holy and
Schlicht, "A hierarchy of Ramsey-like cardinals" (arXiv 1710.10043, Definitions 3.1 and 3.4, for γ ≤ κ⁺). There the first player gives
models, a filter is <κ-complete, and normality is asked at the end. No comparison of the two is proved here.

`answers_of_measure`: a normal measure on all subsets of Ω gives `Answers Ω δ` for every δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u

/-- **What an answer must do** for the sets X and the functions Y. -/
structure Decides {Ω : Type u} [LinearOrder Ω] (G : Filter Ω) (X : Set (Set Ω)) (Y : Set (Ω → Ω)) : Prop where
  tail : ∀ a : Ω, Ioi a ∈ G
  common : ∀ S : ℕ → Set Ω, (∀ n, S n ∈ G) → (⋂ n, S n).Nonempty
  ultra : ∀ S ∈ X, S ∈ G ∨ Sᶜ ∈ G
  normal : ∀ f ∈ Y, {x | f x < x} ∈ G → ∃ y, {x | f x = y} ∈ G

/-- A strategy of the first player: the step and the earlier answers determine the sets and the functions. -/
abbrev Strat (Ω : Type u) := ∀ a : Ordinal.{u}, (Iio a → Filter Ω) → Set (Set Ω) × Set (Ω → Ω)

/-- **No strategy of the first player wins the game of length δ.** -/
def Answers (Ω : Type u) [LinearOrder Ω] (δ : Ordinal.{u}) : Prop :=
  ∀ σ : Strat Ω, (∀ a < δ, ∀ h, #(σ a h).1 ≤ #Ω ∧ #(σ a h).2 ≤ #Ω) →
    ∃ G : Ordinal.{u} → Filter Ω, (∀ a b, a ≤ b → b < δ → G b ≤ G a) ∧
      ∀ a < δ, Decides (G a) (σ a fun b => G b).1 (σ a fun b => G b).2

/-- **Not empty**: with a normal measure on all subsets the second player gives this measure at each step. -/
theorem answers_of_measure {Ω : Type u} [LinearOrder Ω] (W : NormalMeasure Ω) (δ : Ordinal.{u}) : Answers Ω δ := by
  refine fun σ _ => ⟨fun _ => W.U, fun _ _ _ _ => le_rfl, fun a _ => ⟨W.tail, fun S h => ?_, fun S _ => W.U.mem_or_compl_mem S, ?_⟩⟩
  · exact W.U.nonempty_of_mem (W.countable S h)
  · intro f _ hf
    by_contra no
    push Not at no
    have d := W.diag (fun y => {x | f x = y}ᶜ) fun y => (W.U.mem_or_compl_mem _).resolve_left (no y)
    obtain ⟨x, h1, h2⟩ := W.U.nonempty_of_mem (Filter.inter_mem hf d)
    exact h2 (f x) h1 rfl

/-- A shorter game is easier for the second player. -/
theorem Answers.mono {Ω : Type u} [LinearOrder Ω] {δ δ' : Ordinal.{u}} (h : Answers Ω δ) (l : δ' ≤ δ) : Answers Ω δ' := by
  classical
  intro σ hσ
  obtain ⟨G, h1, h2⟩ := h (fun a k => if a < δ' then σ a k else (∅, ∅)) fun a _ k => by
    split_ifs with q
    · exact hσ a q k
    · simp
  refine ⟨G, fun a b ab hb => h1 a b ab (hb.trans_le l), fun a ha => ?_⟩
  have := h2 a (ha.trans_le l)
  simpa only [if_pos ha] using this

/-- The game depends on the order type of Ω only. -/
theorem Answers.iso {Ω Λ : Type u} [LinearOrder Ω] [LinearOrder Λ] {δ : Ordinal.{u}} (h : Answers Ω δ) (e : Ω ≃o Λ) : Answers Λ δ := by
  intro σ hσ
  have hc : #Ω = #Λ := mk_congr e.toEquiv
  obtain ⟨G, h1, h2⟩ := h (fun a k => ((fun S => e ⁻¹' S) '' (σ a fun b => (k b).map e).1, (fun f x => e.symm (f (e x))) '' (σ a fun b => (k b).map e).2))
    fun a ha k => ⟨mk_image_le.trans (hc ▸ (hσ a ha _).1), mk_image_le.trans (hc ▸ (hσ a ha _).2)⟩
  refine ⟨fun a => (G a).map e, fun a b ab hb => Filter.map_mono (h1 a b ab hb), fun a ha => ?_⟩
  have d := h2 a ha
  refine ⟨fun y => ?_, fun S hS => ?_, fun S hS => ?_, fun f hf k => ?_⟩
  · refine Filter.mem_map.mpr (Filter.mem_of_superset (d.tail (e.symm y)) fun x hx => ?_)
    exact (e.symm_apply_lt).mp hx
  · obtain ⟨x, hx⟩ := d.common (fun n => e ⁻¹' S n) hS
    exact ⟨e x, mem_iInter.mpr fun n => mem_iInter.mp hx n⟩
  · exact d.ultra _ ⟨S, hS, rfl⟩
  · obtain ⟨y, hy⟩ := d.normal _ ⟨f, hf, rfl⟩ (Filter.mem_of_superset (Filter.mem_map.mp k) fun x hx => e.symm_apply_lt.mpr hx)
    refine ⟨e y, Filter.mem_map.mpr (Filter.mem_of_superset hy fun x hx => ?_)⟩
    exact (e.symm_apply_eq).mp hx

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.answers_of_measure
#print axioms LogicUnity.CrossRepo.MainCoitPart.Answers.mono
#print axioms LogicUnity.CrossRepo.MainCoitPart.Answers.iso
