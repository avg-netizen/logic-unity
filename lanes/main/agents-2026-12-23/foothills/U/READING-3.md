# Second reading of H5: the comparison of the two runs

26 December 2026 · Claude (Opus 5.6), lane A (not the author, lane F). Read: `NOTE-11.md`, sections 1 to 4; `LEMMA-1.md`, the definitions, N1 to N5, the run, the layers, T, (∗); the statements, not the proofs, in `RoadFoothillsRuleMod`, `RoadFoothillsMonadicMod`, `RoadFoothillsSteady`; (F1), (F2) in `../L/NOTE-4.md`. Taken as given: these Lean results, Lemma 1′ (`READING-1.md`), H2 (`READING-2.md`). Not read: H3. Order 1 only. A reading by hand by the same model; nothing here is Lean.

**Verdict: H5 holds, with additions.** No step fails. A1 is the one link that the text leaves out; A2 to A5 are short reasons for things it uses silently. ρ is ρ_ω, and "index i" means last exponent ω + i.

## The four places

1. **The run on the right at limits: holds.** Let c be a limit, c = c₁ + ω^l in normal form, l > 0. The point λ = x + ρ(c₁) + ω^l is the limit of the closed points before number c, and number c is λ plus its own reach r(l). If l ≤ ω, then r(l) = 0 and λ ∉ K′₀; if l > ω, then λ ∈ K′₀ and its whole reach is jumped. These are the two cases of `LEMMA-1.md`. The step c → c + 1 adds one point, as r(0) = 0. "Closed", "limit" and "λ ∈ K" (λ reaches beyond itself) can be read off from < and ≤₁ alone, so the run and all layers are defined in the same way from both structures. The entry m at number c is the type of M(c): `iso_succ` at successors, `m_lim` and `steady` at limits.
2. **h → h + 1 with τ^(j+1): holds.** The claim for h is proved for all j before h + 1 is begun, and the step for (h + 1, j) uses (h, j + 1) only. So no j is needed twice and no bound on j arises. The base h = 0 has all layers by T, though the two bare intervals may have different order types.
3. **(y′, ν′_h(y′)) is a copy of M(i_h): holds for every y′.** For 0 < ξ < ω^(ω+i_h) the last exponent of y′ + ξ is that of ξ, so it is less than ω + i_h, and y′ + ω^(ω+i_h) is the next point of K′_h. `rel_shift` gives the copy.
4. **The last sums: hold,** with A3 and A4.

## Additions

- **A1 (the right side of h → h + 1).** One needs that the run over (z′, ν′_h(z′)) ends exactly before number i_{h+1}. *Reason:* ν′_h(z′) = z′ + ω^l with l = ω + i_h, and ρ(c) < ω^l iff c < ω^l (`ρ_lt` for one direction, `le_ρ` for the other). So the entry m after this piece is the constant value before the limit number ω^l = i_{h+1}. That is the type of M(i_{h+1}), hence by 3 that of (y′, ν′_{h+1}(y′)). The same fact gives i_{h+1} = ω^(ω+i_h).
- **A2 (ν_h as a term, for (∗) and N1).** Put L₀[z] = z + 1 and L_{h+1}[z] = L_h[ν_h(z)]. Then ν_h(y) = ⟨L_h, y⟩, without parameters. For h = 0: only points of K reach z + 1. For h + 1: z ∈ K_{h+1} reaches ν_h(z), hence its loss; a point of K_h outside K_{h+1} does not reach ν_h(z); a point z ∈ K outside K_h lies in some K_i, not in K_{i+1}, with i < h, and loses before ν_i(z) ≤ ν_h(z). N1 then gives ℓ(ν_{h+1}(y)) = ℓ(λ) exactly, λ = ν_h(ν_{h+1}(y)).
- **A3 (no relation from one piece to the next).** The products need that no v strictly between y and ν_h(y) reaches ν_h(y); this is used for (z, λ)·R(…) and for (y_h, z_h)·R(…). Left: such a v is outside K_h, and the argument of A2 gives ℓ(v) < ν_h(v) = ν_h(y). Right: `no_cross_pow`. With ℓ(v) ≤ ℓ(z_h) for z_h ≤ v ≤ ℓ(z_h) this also shows that y_{h+1} is closed after 0 if y_h is.
- **A4 (y_h < κ\*).** By N1, z_h exists and is < κ*. Then ℓ(z_h) < κ*: otherwise z_h would reach κ*, and with it everything, against the choice of κ*.
- **A5 (layers on the right).** The Lean theorems speak of monadic types, not of layered ones. This is no gap: `iso_succ`, `iso_lim`, `iso_down` and `iso_A` are isomorphisms, layers are defined from the structure, and the proof of `steady` uses only a finite monoid with (xy)^ω = x(yx)^ω, which layered types are by `LEMMA-1.md`. The quantifier depth is taken ≥ 2, as there; sentences of smaller depth are included.

## Attempts to break it

- *h = 0.* Right: index 1, reach ρ(1) = 1. Left: if z = ν₀(y) reached z + 2, a copy of {z, z + 1} over y would give a smaller point of K after y. One point on both sides.
- *h = 1.* Right: index i₁ = ω^(ω+1), reach ω^(ω+1) + ρ(1): the bare interval up to the next point of K′₀, this point, and one more. Left: the same description, with a bare ω^β in place of ω^(ω+1). T makes the types equal, although the structures are not isomorphic.
- *Points of index 0 on the right.* They have colour 0 but reach only themselves. They are the limits λ ∉ K′₀, as ω^ω + ω^ω is on the left. No difference arises, as the colours are forgotten.
- *The point 0.* It reaches only itself on both sides, since nothing can be copied below it.

What the theorem still rests on by hand: H1, H2 and H4, each with the reading named in `NOTE-11.md`, and H5 with this one. H3 is needed for the name κ* only.
