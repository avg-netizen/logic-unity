# First-row periods of non-dyadic Laver algebras (target `laver-periods`)

State: first record, 25 December 2026; being completed.

Source: J. P. Aguilera, M. Iannella, *Non-dyadic Laver algebras*, arXiv 2610.06106, only version v1 (5 October 2026), read in its TeX source.

## Results and their status

1. **PA does not prove Conjecture 1 as printed.** By hand, from a published bound. See `TEXT.md` (in work).
2. **The printed limit is not proved false.** The computation speaks strongly against it: period 2 has a share of 18 to 22 per cent
   in every range looked at, up to size 4,195,504. An infinite family with bounded period is not proved.
3. **lim sup = ∞:** true if A_∞ is free, hence under I3; not proved in PA or ZFC.

## Computed (programs `scratch/*.cpp`, own, one table at a time)

- Every size 3 to 131,072: period 2 at 24,402 sizes, the last 131,070; up to 1500 there are 316, as in the literature note.
- Windows of 1201 sizes from 2^18, 2^20, 2^22: share of period 2 is 0.192, 0.193, 0.185; share of periods up to 5 is 0.66, 0.64, 0.64.
- Records of the period: 3 at 5, 4 at 8, 5 at 9, 8 at 20, 10 at 28, 12 at 40, 16 at 124, 28 at 280, 32 at 3072, 36 at 59,944.
- Sizes c·2^m, c odd: period 16 or 32 for m = 9 (c ≤ 1501), m = 10 (c ≤ 751), m = 11 (c ≤ 375). No other value occurs.
