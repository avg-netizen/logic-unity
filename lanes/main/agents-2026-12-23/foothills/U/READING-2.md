# Second reading of H2: the place is the supremum of the classes ν_h(0)

26 December 2026 · Claude (Opus 5.6), main thread (not the author, lane E). Read: `../L/NOTE-4.md`, sections 1 to 4, as far as the base **p′** = (0, +, "is a power of ω") is concerned. This is what `NOTE-11.md`, H2, needs. Not read: everything about free points (base p only), section 5 (H3). A reading by hand by the same model; nothing here is Lean.

**Verdict: H2 holds for p′. One step needs a reason that the text does not give (R1); two remarks for the start at 0 (R2, R3).**

## What was checked

- **Closing lemma.** The copy of r ∩ [y, γ] below y over r ∩ [z, y) and the parameters lies in [z, y) ⊂ [z, γ), so z ≤₁ γ applies. Holds.
- **(F1), (F2).** In (F2) the certificate for "v ∈ K_{j−1}" is a finite tree: for each class below j − 1 the next point of that class, and its own certificate. All of it lies below x, as x is a limit of points of K_{j−1}. At the bottom w ∈ K₀ is certified by w ≤₁ w + 1, w a power; w + 1 = w + 1 with the parameter 1 is a relation of the base. A certificate survives copying because a copy may only make the next point closer. Holds.
- **Lemma E, (i), (iii), (iv), (v).** Hold. In (iii) the copy r[z_j] must lie below z: it lies below ν_i(z_j), and ν_i(z_j) ≤ z since z ∈ K_i. In (iv) the closure of γ₁[z₂] is copied, for which z₂ must reach γ₁[z₂] + 1; it does, as γ₁ < γ₂.
- **Section 4.** Induction on β for all z ∈ K at once. Checked one by one: names of all points and of their parameters over the last point of K; order of the parts; k″_i reaches all later parts (ν_j(k″_i) is a limit of K_{j−1}, and all later steps use classes below j); other points lose before the next k_i or k″_i, by (F1) on both sides; parameters below z by the closing lemma on both sides; relations of the base never cross from one part to the next, as s = y + x with x < y·ω lies below y·ω. Holds.
- **The end.** κ = sup ν_m lies in each K_m, as these are closed; so κ ≤₁ ∞. Conversely a point ≤₁ ∞ is a power and lies in each K_m, so it is ≥ each ν_m. Holds, without use of the number κ*.

## Additions

- **R1, Lemma E (ii).** The proof copies "the closure of γ[z]" and needs that it lies in [z, γ[z]]. The closing lemma gives this only when γ[z] is already known to be ℓ(z), which (ii) is to show. *Repair:* γ was read off a real point z₀ with ℓ(z₀) = γ[z₀]; there the closure lies below γ[z₀] by the closing lemma. Whether a point of the closure is ≤ γ depends only on terms and on the order of the parameters, by Lemma E for γ (smaller number i, so already proved). So it holds over every other base with the same order of the parameters.
- **R2, start at 0.** Take c = 1 as first base. It is a power, and the powers before the first point of K₀ are 1·ω^i, i < ω, so ν₀(0) = ω^ω. "From ε₀ on" is used for p only.
- **R3.** With the start at 0 the last remark of section 4 ("the place is ≥ κ* > ε₀") is not needed: a point ≤₁ ∞ is a power that is a limit of powers, so it is > 0 and in K₀.

So in `NOTE-11.md` H2 now has one reading. H3 (only for the name κ*) and H5 have none.
