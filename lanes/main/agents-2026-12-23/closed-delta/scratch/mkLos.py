from mk import *
s=rd('DirLos')
b=s[s.index('/-! ### Łoś -/'):s.index('end Dir\n')]
i=b.index('include hE H in\n/-- **Choice of functions.** -/'); j=b.index('/-- **Łoś\'s theorem for bounded formulas.** -/')
new='''/-- **Choice of functions**, almost everywhere. -/
theorem exists_sname {n : ℕ} (φ : Fm (n+1)) (F : Fin n → SName c V I) (j : Fin n)
    (h : Lg hE.lims H I {s | ∃ y ∈ (F j).1 s, φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u})}) : ∃ G : SName c V I,
    Lg hE.lims H I {s | G.1 s ∈ (F j).1 s ∧ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := by
  obtain ⟨k, f, a, hf, e⟩ := (F j).2
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE.lims hf
  obtain ⟨G, hG⟩ := choice_ae hE H F (R := fun x => x (Fin.last n) ∈ x j.castSucc ∧ φ.Sat (ZV V) x) (fun b => (Dl.mem _ _).and (φ.dl b)) hd
    (AE.mono h fun s ⟨y, hy, h⟩ => ⟨y, lev_transitive (V := V) d _ (by rw [e]; exact bd _) _ hy, by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact ⟨hy, h⟩⟩)
  refine ⟨G, AE.mono hG fun s hs => ?_⟩
  simpa only [Set.mem_setOf_eq, Fin.snoc_last, Fin.snoc_castSucc] using hs

'''
b=b[:i]+new+b[j:]
old=b[b.index('      obtain ⟨G, hG⟩ := exists_sname hE H (.imp φ .bot) F j'):b.index('      have k1 := (step G).mp')]
b=b.replace(old,'''      obtain ⟨G, l2⟩ := exists_sname hE H (.imp φ .bot) F j (AE.mono l fun s hs => by
          have hs : ¬ ∀ y, y ∈ (F j).1 s → φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u}) := hs
          push Not at hs
          exact hs)
      have l2 : Lg hE.lims H I {s | G.1 s ∈ (F j).1 s ∧ ¬ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := l2
''')
doc='''import CldChoice

/-!
# Iterates of L_δ[V] and Łoś's theorem, for ω·δ = δ

The iterate `dS` is the one of `CoitDirLos`; there it is defined for each limit δ of limits. `exists_sname`: choice almost everywhere (`choice_ae`). `los`: **Łoś's theorem for bounded formulas**
if ω·δ = δ. The proofs are those of `CoitDirLos`, with this choice.
-/

'''
v='''variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

'''
open('CldLos.lean','w').write(doc+HEAD+v+fix(b)+TAIL)
