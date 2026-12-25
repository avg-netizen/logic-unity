import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons

/-!
# WEAK BASE: what is missing for "Peano arithmetic does not derive the finite form"

* `SOx`: ACA₀ with induction for every formula, also with quantifiers over sets. `ftm_u2_sox`: from it, `ftmSent` implies `u2Sent`; here nothing about conservation is needed.
* **`Cond T B C`**: the conditions for Gödel's second theorem, for a set T of sentences, a map B ("the code of φ has a derivation") and a sentence C ("no contradiction"): D1, D2, D3, a sentence G that says of itself that it has no derivation, and that C excludes a derivation of ⊥.
* **`Cond.second`**: if T is true on ℕ and the conditions hold, then T does not derive C.
* **`pax_unprov`**, **`sox_unprov`**: so, **under these conditions**, `PAx` derives neither `ftcSent` nor `ftmSent`, and `SOx` does not derive `ftmSent`.

**The conditions are hypotheses here**; in this module nothing is claimed on what the systems do not derive.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar patArSent)

set_option autoImplicit false

/-- **ACA₀ with induction for every formula.** -/
def SOx : Set Sentence := ACA ∪ {χ | ∃ m k, ∃ φ : Fml Tm (m+1) k, χ = indAx φ}
theorem sox_nat : Mod standard SOx := by
  rintro χ (h | ⟨m, k, φ, rfl⟩)
  · exact aca_iff.mpr ⟨inferInstance, fun _ _ => Set.mem_univ _⟩ χ h
  · exact (tru_ind φ).mpr fun V p z s x => Nat.rec (motive := fun x => Sat (𝔐 := standard) φ (cns x p) V) z s x
theorem Prv.mono {S T : Set Sentence} (h : S ⊆ T) {φ : Sentence} (p : Prv S φ) : Prv T φ := let ⟨Γ, a, d⟩ := p; ⟨Γ, fun ψ i => h (a ψ i), d⟩
theorem ftm_u2_sox : Prv SOx (Ftm.ftmSent ⟹ Gts.Hil.u2Sent) := Prv.mono (fun _ h => .inl (.inl h)) Ftm.ftm_u2_prv

/-- A contradiction. -/
def bot : Sentence := ∼(.zero ≐ .zero)

/-- **The conditions**, for sentences without set variables only (`Ar φ = true`): so a coded system without set variables can satisfy them. -/
structure Cond (T : Set Sentence) (B : Sentence → Sentence) (C : Sentence) : Prop where
  ar : ∀ φ, Ar φ = true → Ar (B φ) = true
  /-- what is derivable has a code of a derivation, and T derives this -/
  D1 : ∀ φ, Ar φ = true → Prv T φ → Prv T (B φ)
  D2 : ∀ φ ψ, Ar φ = true → Ar ψ = true → Prv T (B (φ ⟹ ψ) ⟹ B φ ⟹ B ψ)
  /-- D1 as a derivable implication -/
  D3 : ∀ φ, Ar φ = true → Prv T (B φ ⟹ B (B φ))
  /-- a sentence that says of itself that it has no derivation -/
  fix : ∃ G, Ar G = true ∧ Prv T (G ⟺ ∼(B G))
  con : Prv T (C ⟹ ∼(B bot))

/-- **Gödel's second theorem from the conditions**, for a set of sentences that is true on ℕ. -/
theorem Cond.second {T : Set Sentence} {B : Sentence → Sentence} {C : Sentence} (N : Mod standard T) (c : Cond T B C) : ¬ Prv T C := by
  intro p
  have mp {φ ψ : Sentence} (i : Prv T (φ ⟹ ψ)) (p : Prv T φ) : Prv T ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (i.sound 𝔐 M) (p.sound 𝔐 M)
  obtain ⟨G, aG, g⟩ := c.fix
  have aB := c.ar G aG
  have ab : Ar bot = true := rfl
  have ai : Ar (B G ⟹ bot) = true := ar_and.mpr ⟨aB, ab⟩
  have k : Prv T (B G ⟹ B (B G ⟹ bot)) := mp (c.D2 _ _ aG ai) (c.D1 _ (ar_and.mpr ⟨aG, ai⟩) (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun h => sat_imp.mpr fun b => absurd b ((sat_iff.mp (g.sound 𝔐 M)).mp h)))
  have G' : Prv T G := prv_iff.{0}.mpr fun 𝔐 M => by
    refine (sat_iff.mp (g.sound 𝔐 M)).mpr fun b => ?_
    have a := sat_imp.mp (k.sound 𝔐 M) b
    have e := sat_imp.mp (sat_imp.mp ((c.D2 _ _ aB ab).sound 𝔐 M) a) (sat_imp.mp ((c.D3 _ aG).sound 𝔐 M) b)
    exact sat_imp.mp (c.con.sound 𝔐 M) (p.sound 𝔐 M) e
  exact (sat_iff.mp (g.sound standard N)).mp (G'.sound standard N) ((c.D1 _ aG G').sound standard N)

/-- **Under the conditions for `PAx`**: it does not derive the finite forms for terms. -/
theorem pax_unprov {B : Sentence → Sentence} (c : Cond PAx B Fnf.paArSent ∨ Cond PAx B patArSent) : ¬ Prv PAx Ftm.ftcSent ∧ ¬ Prv PAx Ftm.ftmSent :=
  unprov_of (c.imp (·.second pax_nat) (·.second pax_nat))
/-- **Under the conditions for `SOx`**: it does not derive the finite form for terms over c, g, f. -/
theorem sox_unprov {B : Sentence → Sentence} (c : Cond SOx B Gts.Hil.u2Sent) : ¬ Prv SOx Ftm.ftmSent := fun p =>
  c.second sox_nat (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (ftm_u2_sox.sound 𝔐 M) (p.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.pax_unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.sox_unprov
