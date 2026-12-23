from edlib import *
e=E('TreeSyn.lean')
e.rep("import NestRank\n","import HighFlat\n")
e.after("  | nst (s : Sp) (a b c : Wd)\n","  | hi (s : Sp) (w : Wd) (N : ℕ)\n")
e.before("/-- `ω^ω`, the exponent of a pointer into a nested closed row. -/","""/-- The number of pieces after the first, along the right side. -/
def Wd.wide : Wd → ℕ
  | .cat _ b => b.wide+1
  | _ => 0

""")
e.rep("""  | .nst _ a b c => nestS a.den b.den c.den
end
""","""  | .nst _ a b c => nestS a.den b.den c.den
  | .hi _ w N => if N+2 ≤ w.wide then highS w.parts (w.tl (N+1)) N else w.den
/-- The pieces of a word along the right side. -/
def Wd.parts : Wd → ℕ → ℕ → Pat
  | .cat a _, 0 => a.den
  | .cat _ b, j+1 => b.parts j
  | _, _ => fun _ => []
/-- What stands after the piece `m`. -/
def Wd.tl : Wd → ℕ → ℕ → Pat
  | .cat _ b, 0 => b.den
  | .cat _ b, m+1 => b.tl m
  | _, _ => fun _ => []
end

theorem Wd.spine_den : ∀ (m : ℕ) (e : Wd), m+1 ≤ e.wide → Calc.two (wdsS e.parts m) (e.tl m) = e.den
  | 0, .cat a b, _ => by rw [wdsS,Wd.parts,Wd.tl,Wd.den]
  | m+1, .cat a b, h => by
    have q := Wd.spine_den m b (Nat.succ_le_succ_iff.mp h)
    have e : (fun j => (Wd.cat a b).parts (j+1)) = b.parts := by funext j; rw [Wd.parts]
    rw [wdsS_cons,e,Wd.parts,Wd.tl,two_assoc,q,Wd.den]
  | _, .one _, h => absurd h (by simp [Wd.wide])
  | _, .put _ _, h => absurd h (by simp [Wd.wide])
  | _, .sm _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .cap _ _, h => absurd h (by simp [Wd.wide])
  | _, .inn _ _, h => absurd h (by simp [Wd.wide])
  | _, .ptr _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .ovr _ _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .nst _ _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .hi _ _ _, h => absurd h (by simp [Wd.wide])

/-- The rows of a deep pointer over its word. -/
theorem Wd.hi_den {s : Sp} {w : Wd} {N : ℕ} (h : N+2 ≤ w.wide) (j : ℕ) : (Wd.hi s w N).den j =
    w.den j ++ zr (flA w.parts (N+1) j).reverse (j+(w.den j).length) ++
      [nodeRow (stA w.parts (N+2) j) (j+(w.den j).length+(N+2))] := by
  rw [Wd.den,if_pos h,high_flat,Wd.spine_den (N+1) w h]

theorem Wd.hi_ext (s : Sp) (w : Wd) (N j : ℕ) : ∃ Z, (Wd.hi s w N).den j = w.den j ++ Z := by
  by_cases h : N+2 ≤ w.wide
  · exact ⟨_,by rw [Wd.hi_den h,List.append_assoc]⟩
  · exact ⟨[],by rw [Wd.den,if_neg h,List.append_nil]⟩

""")
e.after("  | .nst _ a b c => (a.has X || b.has X) || c.has X\n","  | .hi _ w _ => w.has X\n")
e.after("  | .nst _ _ _ _ => true\n","  | .hi _ _ _ => true\n")
e.after("""        absorbS D k k' (cnfMulPow (cnfAdd (cnfAdd x y) z) towNote)
""","""  | .hi s w N, D, k => s.key.bind fun k' => (w.inc D k').bind fun c =>
      if c.isEmpty = true ∨ ¬ N+2 ≤ w.wide then none else absorbS D k k' (cnfMulPow c (towN N))
""")
e.after("  | .nst s _ _ _, k => (s.key.map (sameS k)).getD false\n","  | .hi s _ _, k => (s.key.map (sameS k)).getD false\n")
get="""    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine w (N+1) wd hc
"""
e.before("/-- **Every described word acts monotonically and goes above its parts and letters in one\npass**","""  | .hi s w N, D, k, L, c, z, ok, gk, jl, dz, ez, h => by
"""+get.replace("obtain ⟨a,g,ma","obtain ⟨g',j'⟩ := Sp.jumps s hk\n    obtain ⟨a,g,ma")+"""    have hS := (wds_moves' (N+1) ma).two mg
    rw [Wd.spine_den _ w wd] at hS
    have gc := (Wd.spec w ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted (towN N)).2
    have ps := val_pos_ne ne
    rw [Wd.den,if_pos wd,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (highS w.parts (w.tl (N+1)) N) (cnfVal εF
        (cnfMulPow c' (towN N))) := fun r zr er => by
      rw [vv]
      exact high_exact j' er ma mg hS (Wd.spec w ok g' j' (dz.trans zr) er hc).pass ps (towN_repr N)
        (small_ne_zero (towN_ne N)) (cutOf_spec (towN N)).1
    exact absorbS_spec ok gk g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      (Moves.high ma mg).seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
""")
e.before("/-- **A closed row acts the same over every base up to its largest part.** -/\n","""  | .hi s w N, D, k, c, h => by
"""+get+"""    have W := (wds_moves' (N+1) ma).two mg
    exact ⟨_,by rw [Wd.den,if_pos wd]; exact Moves.high ma mg,fun X ρ hX hs r er =>
      (rg hX hs r er).trans ((powF_zero _ r).symm.le.trans (powF_le W.mono W.le zero_le r))⟩
/-- The pieces of a described word act, and together reach every part and letter. -/
theorem Wd.spine : ∀ (e : Wd) (m : ℕ) {D : Desc} {k : SKey} {c : Cnf}, m+1 ≤ e.wide →
    e.inc D k = some c → ∃ (a : ℕ → O → O) (g : O → O), (∀ j, j ≤ m → Moves (e.parts j) (a j)) ∧
      Moves (e.tl m) g ∧ ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ρ ≤ (g ∘ wds a m) r
  | .cat x y, m, D, k, c, w, h => by
    rw [Wd.inc] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves x hp
    cases m with
    | zero =>
      obtain ⟨g,mg,rg⟩ := Wd.moves y hq
      refine ⟨fun _ => f,g,fun j l => ?_,by rw [Wd.tl]; exact mg,fun X ρ hX hs r er => ?_⟩
      · obtain rfl := Nat.le_zero.mp l
        rw [Wd.parts]; exact mf
      · rcases Bool.or_eq_true_iff.mp hs with hs|hs
        · exact (rf hX hs r er).trans (mg.le _)
        · exact (rg hX hs r er).trans (mg.mono (mf.le r))
    | succ m =>
      obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine y m (Nat.succ_le_succ_iff.mp w) hq
      have W := (wds_moves' m ma).two mg
      refine ⟨fun j => Nat.casesOn j f a,g,fun j l => ?_,by rw [Wd.tl]; exact mg,fun X ρ hX hs r er => ?_⟩
      · cases j with
        | zero => rw [Wd.parts]; exact mf
        | succ j => rw [Wd.parts]; exact ma j (Nat.succ_le_succ_iff.mp l)
      · rw [wds_cons]
        change ρ ≤ (g ∘ wds a m) (f r)
        rcases Bool.or_eq_true_iff.mp hs with hs|hs
        · exact (rf hX hs r er).trans (W.le _)
        · exact (rg hX hs r er).trans (W.mono (mf.le r))
  | .one _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .put _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .sm _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .cap _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .inn _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ptr _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ovr _ _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .nst _ _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .hi _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
""")
sh="""  | .hi s w N, D, k, c, _, h => by
"""+get+"""    have W := (wds_moves' (N+1) ma).two mg
    have t0 := small_ne_zero (towN_ne N)
    rw [towN_repr] at t0
    exact ⟨_,by rw [Wd.den,if_pos wd]; exact Moves.high ma mg,fun X ρ hX hs r er l =>
      W.pow_const t0 l (rg hX hs r er)⟩
"""
i=e.t.rindex("end\n\nend LogicUnity"); e.t=e.t[:i]+sh+e.t[i:]
e.done()
