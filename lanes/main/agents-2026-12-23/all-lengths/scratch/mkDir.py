from mk import *
s=rd('DirLos')
i=s.index("variable {A : Type u} [LinearOrder A]"); j=s.index("/-! ### Łoś -/")
m=s[i:j]
m=m.replace("hL : Lims (typeLT A)","hL : Order.IsSuccLimit (typeLT A)").replace("(hf k).re hL _","SFun.re hL (hf k) _")
a=m.index("/-- The sets given by relations that are definable over the levels are decided. -/"); b=m.index("theorem lg_not")
m=m[:a]+'''/-- The sets given by relations in `Bq` are decided. -/
theorem rel_tame {k : ℕ} (F : Fin k → SName c V I) {Q : (Fin k → ZFSet.{u}) → Prop} (hQ : Bq V (typeLT A) k Q) :
    (dm hL H).Tame {s : I → Iio c | Q fun i => (F i).1 s} := by
  obtain ⟨n, a, f, hf, e⟩ := common hL F
  refine ⟨n, _, a, rl_of hL hf hQ, ?_⟩
  ext s; simp only [e]; exact Iff.rfl
theorem fm_tame {k : ℕ} (φ : Fm k) (F : Fin k → SName c V I) : (dm hL H).Tame {s : I → Iio c | φ.Sat (ZV V) fun i => (F i).1 s} :=
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  rel_tame hL H F (.fm φ)
'''+m[b:]
doc='''import AleRel

/-!
# The iterates of (L_δ[V], ∈, V) from the functions in L_δ[V], for each limit δ

`DIter hL H I`: the functions (I → κ) → L_δ[V] that depend on finitely many coordinates through a function in L_δ[V], up to equality almost everywhere for the filter of V.
`dS`: the same as a structure (M_I, E, P). The definitions are those of `CoitDirLos`, for any limit δ, with the structure `dm` of `CoitAleRel`.
-/

'''
open('AleDir.lean','w').write(doc+HEAD+m+TAIL)
