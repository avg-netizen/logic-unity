import re
L=open('../../../../../lean/LogicUnity/CrossRepo/GeminiCrossRootEpsBlocks.lean').read()
hdr=L[L.index('open Ordinal LogicUnity.TrackA'):L.index('/-- Every epsilon number `e` satisfies')]
def cut(a,b): 
    i=L.index(a); return L[i:L.index(b,i)]
rs=cut('private theorem reaches_step_of_ne','private theorem block_descent_acc')
cf=cut('private theorem close_find','/-- Base case: `epsStep` covers')
up=cut('theorem coversBase_upgrade','/-- A position frame')
rest=cut('/-- A position frame','/-- **Main Part 2 theorem**')
new='''import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
/-!
# CROSS-ROOT: starting tapes for index runs, from C on

A *starting tape* W has rank ε_d, and the tape `W ++ feed epsStep (slot W)` is in the cone. From it every ε_a with d ≤ a < d+ε_d is reached by one index run.
* **`spine_above`**: for every epsilon number ε_a with C ≤ ε_a < H there is a starting tape W of rank ε_d with d ≤ a < d+ε_d.

The induction is the one of `GeminiCrossRootEpsBlocks` (`coversBase_large` and what it uses, by Gemini), copied with another conclusion: there the last epsilon block is kept, here the tape before the last index run. Existence only; nothing is said about epsilon numbers below C.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.JumpChain
'''+hdr+'''
theorem offset_eps (d : O) : offset εF (ε_ d) = d+1 := by
  have h := offset_spec epsilon_jump.normal (ε_ d)
  refine le_antisymm (h.2 (epsilon_jump.normal.strictMono (Order.lt_add_one_iff.mpr le_rfl))) ?_
  exact Order.add_one_le_iff.mpr (epsilon_jump.normal.strictMono.lt_iff_lt.mp h.1)
/-- The values from ε_d on. -/
theorem fromBase_eps (d x : O) : fromBase εF (ε_ d) x = ε_ (d+x) := by
  rcases eq_or_ne x 0 with rfl|h
  · rw [fromBase,pre_zero,add_zero]
  · obtain ⟨y,rfl⟩ := one_add_form h
    rw [fromBase,pre_add,offset_eps,add_assoc]

/-- Below `V` there is, in place, a starting tape for the epsilon number `e`. -/
def Good (V : Pat) (e : O) : Prop := ∀ a, e = ε_ a → ∃ W d, Block W (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d ∧ InPlace V (W ++ feed epsStep (slot W))
theorem hG {V V' : Pat} {e : O} (d : InPlace V V') (h : Good V' e) : Good V e := fun a q => by
  obtain ⟨W,c,b,l,r,p⟩ := h a q
  exact ⟨W,c,b,l,r,d.trans p⟩

def CoversBase (T : ℕ → Pat) (F : O → O) : Prop :=
  ∀ ⦃U : Pat⦄ ⦃z : O⦄, Block U z → (ω : O) ^ z = z → 0 < U.length →
    ∀ ⦃e : O⦄, z ≤ e → e < nextOf F z → (ω : O) ^ e = e → Good (U ++ T (slot U)) e
/-- The base step itself, or a step that has the property. -/
def Adm (T : ℕ → Pat) (F : O → O) : Prop := CoversBase T F ∨ (T = epsStep ∧ F = εF)

'''
up=up.replace('(cT : CoversBase T F)','(cT : Adm T F)')
i=up.index('  obtain ⟨β, hβ1, hβ2⟩')
up=up[:i]+'''  rcases cT with cT|⟨rfl,rfl⟩
  swap
  · obtain ⟨d,hd⟩ := eps_index eUk
    refine hG dstep fun a ha => ⟨Uk,d,hd ▸ hUk,?_,?_,.refl _⟩
    · rw [hd,ha] at hfk; exact epsilon_jump.normal.strictMono.le_iff_le.mp hfk
    · rw [hfk1_eq,hd,fromBase_eps,ha] at hfk1; exact epsilon_jump.normal.strictMono.lt_iff_lt.mp hfk1
'''+up[i:]
up=up.replace('  obtain ⟨X, hX, dX⟩ := cT hW eW lW hβ1 (hnext ▸ hβ2) he\n  exact ⟨X, hX, dstep.trans ((fed_inplace g hUk eUk lUk (.refl _)).trans (dW.trans dX))⟩','  exact hG (dstep.trans ((fed_inplace g hUk eUk lUk (.refl _)).trans dW)) (cT hW eW lW hβ1 (hnext ▸ hβ2) he)')
r=rest
r=r.replace('Jumps T F → CoversBase T F →','Jumps T F → Adm T F →')
a=r.index('private theorem covCoeff_iter'); b=r.index('private theorem covPos_coeff_acc')
r=r[:a]+'''private theorem covCoeff_iter {A : ℕ → ℕ → Pat} {π b : O} {V : Pat}
    (u : Coefficient A π V b) (cu : CovCoeff A π V b) :
    ∀ (n : ℕ) ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄, Jumps T F → Adm T F →
      CoversBase ((inscribe A V)^[n+1] T) (level π F (b * ((n+1:ℕ) : O)))
  | 0, T, F, g, cT => by
    simpa only [Nat.zero_add, Nat.cast_one, mul_one, Function.iterate_one] using cu g cT
  | n + 1, T, F, g, cT => by
    have ih := covCoeff_iter u cu n g cT
    have gn := u.iter g (n+1)
    have step := cu gn (.inl ih)
    rw [level_rebase g.normal g.eps] at step
    rw [Function.iterate_succ_apply', Nat.cast_succ (n+1), mul_add_one]
    exact step

'''+r[b:]
r=r.replace('obtain ⟨X, hX, dX⟩ := covCoeff_iter uD ihD (2 ^ (m + 1)) g cT hU ez lU zle (hy ▸ ey) he','''obtain ⟨q,hq⟩ : ∃ q, 2 ^ (m + 1) = q + 1 := ⟨2 ^ (m + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
            have it := covCoeff_iter uD ihD q g cT
            rw [← hq] at it
            have dX := it hU ez lU zle (hy ▸ ey) he''')
r=r.replace('obtain ⟨X, hX, dX⟩ :=','have dX :=')
r=r.replace('(cT : CoversBase T F)','(cT : Adm T F)')
r=re.sub(r'exact ⟨X, hX, (\w+)\.trans dX⟩',r'exact hG \1 dX',r)
r=re.sub(r'exact ⟨X, hX, (\w+)\.trans \((\w+)\.trans dX\)⟩',r'exact hG (\1.trans \2) dX',r)
r=r.replace('∀ n, CoversBase (lifted T n) (stage F n)','∀ n, Adm (lifted T n) (stage F n)').replace('    exact coversBase_large (support g n) (coversBase_lifted g cT n)','    exact .inl (coversBase_large (support g n) (coversBase_lifted g cT n))')
r=re.sub(r'^/-- Every stage.*$','/-- Every stage. -/',r,flags=re.M)
end='''
/-- **Starting tapes from C on.** -/
theorem spine_above {a : O} (lo : coreBound ≤ ε_ a) (hi : ε_ a < height εF) :
    ∃ n W d, Block W (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d ∧ Reaches (family epsStep n) (stem ++ (W ++ feed epsStep (slot W))) := by
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hi
  obtain ⟨W,d,b,l,r,p⟩ := coversBase_large (support epsilon_jump n) (coversBase_lifted epsilon_jump (.inr ⟨rfl,rfl⟩) n)
    factor_block core_power (by decide) lo hn (omega0_opow_epsilon a) a rfl
  exact ⟨n,W,d,b,l,r,(stem_root epsStep n).trans (InPlace.reaches p (ceiling_block (support epsilon_jump n)))⟩
end LogicUnity.CrossRepo.RoadCrossRoot.JumpChain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.JumpChain.spine_above
'''
open('RoadCrossRootJumpChain.lean','w').write(new+rs+cf+up+r+end)
