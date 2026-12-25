s=open('MainCoitMnyHull.lean').read()
s=s.replace("      congr 2; funext i; fin_cases i <;> rfl\n","      exact congrArg (fun w => ev (fam U) (lz (fam U) m) q (vt w)) (snoc_val _ _ _ _)\n")
s=s.replace("/-- The rank of a tuple. -/","theorem snoc_val {S : Set ZFSet.{u}} (a b c z : S) : (fun i => ((Fin.snoc ![a, b, c] z : Fin 4 → S) i).1) = ![a.1, b.1, c.1, z.1] :=\n  funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩)\n\n/-- The rank of a tuple. -/",1)
open('MainCoitMnyHull.lean','w').write(s)
