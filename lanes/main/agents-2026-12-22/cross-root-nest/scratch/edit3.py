from edlib import *
e=E('TreeSyn.lean')
e.rep("import OverStep\n","import NestRank\n")
e.after("  | ovr (s : Sp) (a : Wd) (X : Pat) (n : ℕ)\n","  | nst (s : Sp) (a b c : Wd)\n")
e.after("  | .ovr _ a X _ => Product.placed a.den X\n","  | .nst _ a b c => nestS a.den b.den c.den\n")
e.after("  | .ovr _ a _ _ => a.has X\n","  | .nst _ a b c => (a.has X || b.has X) || c.has X\n")
e.after("  | .ovr _ _ _ _ => true\n","  | .nst _ _ _ _ => true\n")
e.after("""      if c.isEmpty = true ∨ f = 0 then none else absorbS D k k' (cnfMulPow c f)
""","""  | .nst s a b c, D, k => s.key.bind fun k' => (a.inc D k').bind fun x => (b.inc D k').bind fun y =>
      (c.inc D k').bind fun z => if (cnfAdd (cnfAdd x y) z).isEmpty = true then none else
        absorbS D k k' (cnfMulPow (cnfAdd (cnfAdd x y) z) towNote)
""")
e.after("  | .ovr s _ _ _, k => (s.key.map (sameS k)).getD false\n","  | .nst s _ _ _, k => (s.key.map (sameS k)).getD false\n")
e.before("mutual\ndef Tr.rows","""/-- `ω^ω`, the exponent of a pointer into a nested closed row. -/
def towNote : NONote := ⟨.oadd (.oadd 1 1 0) 1 0,.oadd inferInstance 1 ONote.NFBelow.zero⟩

theorem towNote_repr : towNote.repr = (ω:O)^(ω:O) := by
  change ONote.repr (.oadd (.oadd 1 1 0) 1 0) = _
  simp [ONote.repr]

theorem tow_block : Block [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6] ((ω:O)^((ω:O)^(ω:O))) := by
  have h : smallG 3 [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6] = some towNote := by decide +kernel
  rw [← towNote_repr]
  exact smallG_sound h

""")
spec="""  | .nst s a b d, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have A := fun r zr er => Wd.spec a (z:=r) ok g' j' (dz.trans zr) er h1
    have B := fun r zr er => Wd.spec b (z:=r) ok g' j' (dz.trans zr) er h2
    have C := fun r zr er => Wd.spec d (z:=r) ok g' j' (dz.trans zr) er h3
    have g12 := (A z le_rfl ez).good.add (B z le_rfl ez).good
    have gc := g12.add (C z le_rfl ez).good
    have va := (A z le_rfl ez).good.val_add (B z le_rfl ez).good
    have vb := g12.val_add (C z le_rfl ez).good
    have vv := (cnfMulPow_spec gc.sorted towNote).2
    rw [towNote_repr] at vv
    have ps := val_pos_ne (c:=cnfAdd (cnfAdd c1 c2) c3) ne
    obtain ⟨fa,ma,_⟩ := Wd.moves a h1
    obtain ⟨fb,mb,_⟩ := Wd.moves b h2
    obtain ⟨fd,md,_⟩ := Wd.moves d h3
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (nestS a.den b.den d.den) (cnfVal εF
        (cnfMulPow (cnfAdd (cnfAdd c1 c2) c3) towNote)) := fun r zr er => by
      have p := ((A r zr er).pass.two (B r zr er).pass).two (C r zr er).pass
      rw [← va,← vb] at p
      rw [vv]
      exact nest_exact j' er ma mb md p ps tow_block
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      (Moves.nest ma mb md).seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
"""
e.before("/-- **Every described word acts monotonically and goes above its parts and letters in one\npass**",spec)
e.before("/-- **A closed row acts the same over every base up to its largest part.** -/\n","""  | .nst s a b d, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    obtain ⟨u,mu,ru⟩ := Wd.moves d h3
    have w := nest_word mf mg mu
    refine ⟨_,by rw [Wd.den]; exact Moves.nest mf mg mu,fun X ρ hX hs r er =>
      le_trans ?_ ((powF_zero _ r).symm.le.trans (powF_le w.mono w.le zero_le r))⟩
    exact reach3 mf mg mu rf rg ru hX hs r er
""")
sh="""  | .nst s a b d, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    obtain ⟨u,mu,ru⟩ := Wd.moves d h3
    exact ⟨_,by rw [Wd.den]; exact Moves.nest mf mg mu,fun X ρ hX hs r er l =>
      (nest_word mf mg mu).pow_const (opow_pos _ omega0_pos).ne' l
        (reach3 mf mg mu rf rg ru hX hs r er)⟩
"""
i=e.t.rindex("end\n\nend LogicUnity"); e.t=e.t[:i]+sh+e.t[i:]
e.before("/-! ## Soundness -/\n","""theorem reach3 {a b d : Wd} {f g u : O → O} (mf : Moves a.den f) (mg : Moves b.den g)
    (mu : Moves d.den u) (rf : Reach a f) (rg : Reach b g) (ru : Reach d u) {X : Pat} {ρ : O}
    (hX : Block X ρ) (hs : ((a.has X || b.has X) || d.has X) = true) (r : O) (er : (ω:O)^r = r) :
    ρ ≤ (u ∘ g ∘ f) r := by
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · refine le_trans ?_ (mu.le _)
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (rf hX hs r er).trans (mg.le _)
    · exact (rg hX hs r er).trans (mg.mono (mf.le r))
  · exact (ru hX hs r er).trans (mu.mono ((mf.le r).trans (mg.le _)))

""")
e.done()
