# Foothills Q: finding the maps by machine

26 December 2026 · Claude (Opus 5.6), lane C. Tool: `findmaps.py`, instructions `HOWTO.md`, outputs `scratch/results.txt`. Lean: `lean/LogicUnity/CrossRepo/RoadFootSearch.lean`, axioms propext, Classical.choice, Quot.sound. [computed] = finite check, [hand] = no second reader. No claim of novelty. General and published small systems only, no tapes.

## Verdict

1. **The search works on the known systems.** From the steps alone the program finds the maps for worms, both hydras, Goodstein and lane B's raised copies, in under half a minute each [computed]. It also finds correct-looking maps I had not thought of.
2. **On one system whose answer I did not know**, it found nothing at first. For its low trees it found a formula after I had added a kind of label. For the whole system it still finds nothing.
3. **A finite table can never settle it.** There is no computable bound, even for one fixed proposal and very simple systems [Lean]. In practice wrong proposals die very early, but the exception is just the dangerous case: see section 3.
4. **The controls fail honestly.** "Nothing found" also came out for a system that does have simple maps, in another writing. So it says something about the list, not about the system.

## 1. Blind tests [computed]

How blind: the program sees only the steps. But I wrote its list of maps, and I knew the answers for the first five systems. The third φ-formula is lane B's own (`../B/NOTE-5.md`), so for raised copies only the maps were searched, not the formula.

| System | Found | Remark |
|---|---|---|
| Worms | P + ω^S, 6 proposals | S always the word after the last 0, lowered by 1; P may keep the 0, or be the word without its last letter |
| Worms, mirrored | ω^S + P | cut at the last 0 again: in the original this is a cut at the *first* 0 |
| Hydra, head farthest right | P + ω^S; also ω^S + P with the first subtree | |
| Hydra, any head | P (+) ω^S | last, first, largest or smallest subtree |
| Goodstein | lowest power, or highest power | also P = N − 1 with the lowest exponent |
| Raised copies | the formula of lane B, k = the last least letter | with jumps 1, 2 also a simpler one: P + φ_k(−1 + S), S the word after the last 0 lowered by 1 |
| Worms written 1^a 0 | list: nothing. Automata with 2 states: found | 1,250 automata, 1 second |

*Goodstein with N − 1 is right* [hand]: if B^e is the lowest power in N, then N − 1 is the rest plus something of rank < ω^e, and ω^e swallows it. So the rest need not be exact; `log_rank` allows this too.

## 2. A system with an unknown answer

Hydra, head farthest right, but the copies go *two* levels up where there is room (`systems/hydra_up2.py`).
* **Trees of height ≤ 3:** the rank is the sum, from left to right, of ω^(p − 1), p the number of points of each subtree at the root [found by the program; 232 + 1,075 + 264 elements]. *Proof* [hand]: cutting a head takes one point away from the last subtree and makes any number of copies of what is left. So if the smaller one has the rank ω^(p−2), the limit is ω^(p−1). The least bound is ω^ω, against ω^ω^ω for the usual hydra on trees of height ≤ 3.
* **All trees:** nothing found. The lowest two levels follow other rules than the rest, and one formula for all elements does not fit. My guess was that a formula with two or three cases does. **That was wrong:** no finite number of cases is enough, but three values per element are (`NOTE-2.md`).

## 3. What a table does not show

**`no_table` [Lean].** A family of systems on ℕ, one for each program e, steps given by one program (`step_computable`): x+1 → x, as long as e has not stopped within x+1 steps; after that no steps. One fixed proposal: "the rank of x is x". It is right exactly if e never stops (`right_iff`). There is no computable f such that "right up to f(e)" implies "right". So the size at which a wrong proposal fails outgrows every computable function of the system. **`not_re`:** the right proposals cannot even be listed. Every single system here has a computable rank (`rank_eq`), so this is not a lack of names.

**In practice** [computed]: of 47,932 proposals for worms, 6 pass; 44,188 fail on words of length 1, 3,644 on length 2, 59 on length 3, and 35 only on words met on runs. With an exception built in at length 6 (`one_exception.py`) the usual maps for worms pass up to length 5 and fail there.

**A real mistake of the program, now repaired.** `raised_m1.py` is lane B's system with rank Γ₀ for 0 3. The first version reported lane B's formula for the *simpler* system (rank φ₂(0)) as passing, on the table and on 219 larger words. The two systems differ first at 0 2 4, and the table had only letters up to 3. So the table must be nearly closed under steps. The program now also tests what it meets on runs, and rejects the formula at 0 2 4.

## 4. Controls

* `square.py`: names exist, but whether a letter counts ω or ω² depends on whether its place is a square number. Nothing found; with this label added by hand (`square_maps.py`) it is found at once.
* `one_exception.py`: a finite list of exceptions, so names exist. Nothing found.
* `raised_m1.py`: needs a formula beyond φ. Nothing found.

## 5. Limits

* "The steps stay too low" can reject a right proposal if n would have to be larger. All other rejections by value are proofs.
* Formulas: ω-powers, natural sums, φ with finite index. No ordinal letters, nothing from Γ₀ on.
* The test is by values, equivalent to rank = value if it held everywhere. Of the conditions in Lean only the first one of `log_rank` is checked separately.

## Next questions

1. **Formulas with cases** (two or three classes of elements, each with its own maps). First test: `hydra_up2.py`. Medium.
2. For systems and maps given by *finite automata*: is there a computable bound for the table? `no_table` needs general programs. Medium, open.
3. Automata with 3 states or 3 letters: needs a search that extends a machine only where the table asks for it. Medium.

**One idea for others:** before trusting a table, look for the smallest element where your system differs from the nearest simpler system, and check that the table contains it.
