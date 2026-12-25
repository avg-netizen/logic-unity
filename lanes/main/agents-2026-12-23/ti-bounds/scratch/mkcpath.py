# RoadWeakBaseTibCPath.lean from RoadWeakBaseTibPath.lean: S + TI along canonical codes
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseTibPath.lean').read()
def R(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index('/-!\n'); j=s.index('universe u')
s=s[:i]+'''/-!
# WEAK BASE, the system S + TI along canonical codes: the reduction along false formulas, in every model of RCA₀

`RoadWeakBaseTibPath` for the system of `RoadWeakBaseRacDrv`, with transfinite induction along each canonical code; the same names, in the namespace `Rac.Tib`.
* **`safe_desc`**: a derivation whose end sequent lies in W 0, W a set of false formulas, gives a descent of heights; the expression of the number i has at most 2^(k^(i+1)) symbols.
* **`no_safe`**: by the finite form of Kruskal's theorem for the terms over c, g, f (`Fin3 Tgf`) there is no such derivation. **`s_of_ftm`**: in particular none of the empty sequent.
-/

'''+s[j:]
R('RoadWeakBaseTibDesc','RoadWeakBaseTibCDesc'); s=s.replace('WeakBase.Ram','WeakBase.Rac').replace('S + TI**','S + TI along canonical codes**')
R('(∀ i, NFV (G i) ∧ vLt (G (i + 1)) (G i)) ∧ ∀ i, lv (G i) ≤ Fnl.hh k i','(∀ i, Vn (G i) ∧ vLt (G (i + 1)) (G i)) ∧ ∀ i, Feq.si (gE (G i)) ≤ Fnl.hh k i')
R('let k : 𝔐.N := kk (D + 1) + (1 + 1 + 1) * (d + dh d + 1)','let k : 𝔐.N := kk (D + 1) + (1 + 1 + 1) * (d + dh d + 1) + D')
R('have hk : kk (D + 1) ≤ k := le_self_add','have hk : kk (D + 1) ≤ k := le_self_add.trans le_self_add')
R('(le_add_self : _ ≤ k).trans this','((le_add_self.trans le_self_add : _ ≤ k)).trans this')
i=s.index('  refine ⟨k, fun i => tO (fst (F i))'); j=s.index('  beta_reduce; rw [Fs, fst_pair]')
s=s[:i]+'''  have kD (i : 𝔐.N) : D ≤ Fnl.hh k i := by
    refine (le_add_self : D ≤ k).trans (le_trans ?_ (le_self_add.trans (lt_pw T (pw k (i + 1)))))
    rw [pw_succ]; exact (_root_.one_mul k).symm.le.trans (mul_le _ _ _ _ (one_le_pw k1 i) le_rfl)
  refine ⟨24 * (k * k), fun i => tO (fst (F i)), by gdd [fn_tO.app1, hF.app1], fun i => ⟨(vn_tO _ (P i 0).1).1, ?_⟩, fun i => si_tO k1 (P i 0).1 ((P i 0).2.2.2.trans (kD i)) ((le_self_add.trans le_self_add).trans (sz i).1) (le_trans ?_ (sz i).2)⟩
  rotate_left
  · exact (_root_.one_mul _).symm.le.trans (mul_le _ _ _ _ (le_self_add.trans le_self_add) le_rfl)
'''+s[j:]
R('exact no_dsc (fnv_of_ftm f) hG nf sm','''exact dsc_of_ftm f hG nf sm
/-- **The finite form of Kruskal's theorem for terms over c, g, f with k + i symbols excludes a derivation of the empty sequent in S + TI along canonical codes**, whatever valid sequents are added, in every model of RCA₀. -/
theorem s_of_ftm (f : Fin3 (𝔐 := 𝔐) Tgf) {Λ : 𝔐.N} (hΛ : Val Λ) : ¬ ∃ d : 𝔐.N, Der Λ d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  refine no_safe f (p := 0) (C := 0) (W := fun _ _ => False) ⟨⟨fun _ => id, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩, (Fn.eqF (.const (0 : 𝔐.N)) (.const 1)).of_iff fun _ => ⟨fun h => h.elim, fun h => one_ne h.symm⟩⟩ hΛ ⟨d, hd, fun Y m => ?_⟩
  rw [h0] at m; exact mem_nil m''')
open(L+'RoadWeakBaseTibCPath.lean','w').write(s)
