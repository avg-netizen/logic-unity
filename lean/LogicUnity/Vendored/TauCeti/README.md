# Vendored from Tau Ceti

Source: https://github.com/TauCetiProject/TauCeti, commit `d6f86fda4faa5b89d51de5fc5e0f0cd4a8d9fe1f` (2026-12-19), Apache License 2.0 (`LICENSE` here).
Authors: The Tau Ceti contributors. Copied 2026-12-19 00:56 CST at the user's request, to reuse Kruskal's tree theorem
instead of duplicating it.

Files (the transitive Tau Ceti import closure of `TauCeti.Combinatorics.Tree.Kruskal`):
- `Combinatorics/Tree/Kruskal.lean` — `TauCeti.PlaneTree.wellQuasiOrdered_embeds_iff` (Kruskal's tree theorem, Nash-Williams proof)
- `Combinatorics/Tree/HomeomorphicEmbedding.lean`
- `Combinatorics/Tree/Plane/Basic.lean`
- `Data/List/Forall2.lean`

Backport to this repo's toolchain (Lean v4.32.0-rc1, Mathlib `360da6f`; Tau Ceti uses Lean v4.37.0): removed the
module-system lines `module` and `public section`, turned `public import` into `import`, and renamed `TauCeti.*` imports to
`LogicUnity.Vendored.TauCeti.*`. Declarations keep the `TauCeti` namespace. Any further proof changes needed to build are listed below.

## Further changes
None: the four files built unchanged apart from the syntax backport above (lake build, 2026-12-19 00:58 CST). `wellQuasiOrdered_embeds_iff` uses only propext, Classical.choice, Quot.sound.
