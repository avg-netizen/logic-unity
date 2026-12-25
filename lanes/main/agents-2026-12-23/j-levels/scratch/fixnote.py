import re
p='NOTE.md'; s=open(p).read()
i=s.index("- **J ⊆ L.**"); j=s.index("- **Difference at d + ω.**")
s=s[:i]+"""- **Both inclusions come from one theorem** (`rec_sub`): let K be an increasing sequence of sets, K_{α+1} = F(K_α), unions at limits, and let M be a hierarchy in which each class is definable enough to be an
  element of the next (`Hi`). If at limits of limits M contains F(u) for its elements u and defines "y ∈ F(u)", then K_δ ⊆ M_δ whenever ω·δ = δ. It is used with K the J-levels and M the L-levels, and the
  other way round. The condition ω·δ = δ gives the room: the sequence (K_β)_{β<α} appears at the stage ω²·(α+1) of M.
- **F is definable** by certificates: a function rudimentary in V is a term, and the value of a term is certified by a set of triples (term, argument, value) that is closed downwards under the rules. For the step
  of L, formulas are written as terms (`fd_eq`). No hypothesis on V is needed.
"""+s[j:]
i=s.index("- **Uniqueness for J**"); j=s.index("- **Condensation**: the closed")
s=s[:i]+"""- **Uniqueness for J**: for a given γ take δ = ω^ω·(γ+1). There ω·δ = δ, so V and V' have the same elements in J_δ[V] = L_δ[V] by the theorem for L; and the J-levels below δ depend only on V ∩ J_δ[V]
  (`kj_local`).
"""+s[j:]
s=s.replace("""   and measurable cardinals, `RoadCrossRootMainPlainJ.lean` import nothing else but mathlib.\"""","""   and measurable cardinals, `RoadCrossRootMainPlainJ.lean` import nothing but mathlib and each other.\"""")
open(p,'w').write(s)
