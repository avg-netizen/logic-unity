# I-1 application rank: the first literal limit defeats finite top labels

**Scope:** Candidate A / Qi's raw BLPs, programme components 4 and 12.
This carries out the first-limit test proposed in A-R1060, not a new
formalism for the whole I-1 programme.

## The finite-top repair really restores application

`AppTopFinite.Label` keeps a top stage separate from the term, with the
term nonzero at that stage. Compare smaller tops first. At the same top,
allow a child which is the parent's application to a third term, with
equality tested at all stages. This is a genuine clause: at stage 2 the
generator evaluates to 1, its self-application to 2, and both terms carry
the same top tag. Unlike the earlier critical-point comparison, the
application clause is not dead.

Nevertheless the finite left-strict law forces the child value larger
at a shared top. The natural-number key
`2^top + (2^top - 1 - value_at_top)` decreases on every call. Different
top blocks are disjoint and entirely ordered. Hence height is at most
that key, strictly below ω, for every label in every such LevelSystem.
Neither projectivity nor a total supply of term levels is used.

## Test on the actual raw limit

Use the literal tape `base ++ [(0,1,2,3,4)/2, (0,1,2,3,4,5)/3]`.
The actual limit call at raw index m (Qi input m+1) is `succPat (2^(m+1))`;
the copied single root block is just the successive root rows. Its
rank is 2^(m+1), and the parent has exact raw rank ω. Every root-chain
successor calls its previous member in one literal step.

**Obstruction.** No assignment of finite-top labels can preserve even
the individual calls of this one limit and its root chains. There is
no assumption of injectivity, rank equality, or reflection of order:
preserving the root-chain edges forces the key of its n-th member to
be at least n, while all the dyadic children would have keys below the
parent's fixed finite key. A fortiori no strict rank comparison for the
fragment is preserved.

## Programme consequence

This eliminates the particular finite-stage top repair, not the
application connection. An application-sensitive bridge must support
a genuine limit below one point, for example via a non-finitely
bounded secondary valuation or a genuine limit top with compatible
comparisons. A candidate replacement must pass this exact tape before
one tries to connect totality of Qi's f to Laver's F. Neither direction
of that totality comparison, nor unrestricted rank existence, is
proved here.

**Check:** Replayed the complete new module with the pinned Lean
4.32.0-rc1 toolchain against the branch dependencies. Eleven
`#print axioms` checks used only standard axioms. No `sorry`,
`native_decide`, or new axioms. The small concrete fixture checks
that the definition admits a same-top application; the obstruction
is a universal proof.
