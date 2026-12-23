from edlib import *
e=E('TreeFast.lean')
e.after("  | .hi _ w _ => w.trees\n","  | .mk _ w _ => w.trees\n")
e.before("  | .hi _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n","  | .mk _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n")
e.before("""  | .hi s w N => by
    obtain ⟨a,h⟩ := s.at_ev
""","""  | .mk s w p => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := w.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
""")
e.before("/-- The pieces of nested closed words, up to the slot `a`. -/","""/-- The way to the cut at the slot `a`. -/
def findCut (a : ℕ) : Wd → ℕ → Option (List Dir)
  | .cat x y, j =>
    let m := j+(x.den j).length
    if a = m then some [] else if a < m then (findCut a x j).map (Dir.l :: ·)
      else (findCut a y m).map (Dir.r :: ·)
  | .cap _ x, j => (findCut a x j).map (Dir.c :: ·)
  | _, _ => none

/-- A row to a cut inside a closed word on the stack. -/
def markS (a : ℕ) (st : List (ℕ × Wd)) : Option (List (ℕ × Wd)) :=
  match st.dropWhile (fun p => decide (a ≤ p.1)) with
  | [] => none
  | x::st' => (catT (st.takeWhile (fun p => decide (a ≤ p.1)) ++ [x])).bind fun w =>
    (findCut a w x.1).bind fun p => if (w.depT p).isSome then
      w.big.map fun s => (x.1,Wd.mk s w p)::st' else none

""")
e.rep("    else match (match st with\n","    else match ((match st with\n")
e.rep("      | _ => none : Option (List (ℕ × Wd))) with\n","      | _ => none : Option (List (ℕ × Wd))).orElse fun _ =>\n        if r = nodeRow a pos then markS a st else none) with\n")
e.done()
e=E('TreeAll.lean')
e.after("  | .hi _ w N => N+2 ≤ w.wide ∧ w.Small D\n","  | .mk _ w p => (w.depT p).isSome = true ∧ w.Small D\n")
e.after("  | .hi _ w N => N+2 ≤ w.wide ∧ w.FineW\n","  | .mk _ w p => (w.depT p).isSome = true ∧ w.FineW\n")
e.before("  | .hi _ w _, h, b => by rw [Wd.Small]","  | .mk _ w _, h, b => by rw [Wd.Small]; exact ⟨h.1,fine_small w h.2 b⟩\n")
e.before("  | .hi _ w _, X, h => by simp only [Wd.has]","  | .mk _ w _, X, h => by simp only [Wd.has]; exact Wd.trees_has w h\n")
e.before("""  | .hi s w N, h => by
    rw [Wd.Small] at h
""","""  | .mk s w p, h => by
    rw [Wd.Small] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s2,k2,c2,t2,hd,hp⟩ := small_mark w p none hm h.2
    have hd : w'.depT p = some m := hd
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.mk s2 w' p) D k' = absorbS D k' k2 (cnfMulPow c2 (dpN m)) := fun k' => by
      rw [Wd.inc,hd,Option.bind_some,t2.key,Option.bind_some,t2.inc,Option.bind_some,if_neg t2.sum.ne]
    refine ⟨.mk s2 w' p,s2,k2,cnfMulPow c2 (dpN m),?_,fun X => by simp only [Wd.has]; exact t2.has X,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos (dpN_ne m)) c2⟩⟩
    · funext j; rw [Wd.mk_den hd,Wd.mk_den hm,t2.den,hp]
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
""")
e.before("theorem small_spine : ","""theorem small_mark : ∀ (e : Wd) (p : List Dir) (o : Option Bool) {m : ℕ}, e.dG p o = some m → e.Small D →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dG p o = some m ∧ ∀ j, e'.mkpos p j = e.mkpos p j
  | .cat a b, [], o, m, hm, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,?_,fun j => by rw [Wd.mkpos,Wd.mkpos,t.den]⟩
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hm
    | some o => rw [Wd.dG,Wd.dep] at hm ⊢; exact hm
  | .cat a b, .l::p, o, m, hm, h => by
    rw [Wd.Small] at h
    rw [Wd.dG_l] at hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p o hm h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dG_l]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
  | .cat a b, .r::p, o, m, hm, h => by
    rw [Wd.Small] at h
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hm
    | some o =>
    rw [Wd.dG_r] at hm
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1,hd,hp⟩ := small_mark b p (some false) hm h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dG_r]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp,t.den]⟩
  | .cap s0 a, .c::p, o, m, hm, h => by
    rw [Wd.Small] at h
    obtain ⟨d',ed,hm⟩ := (Wd.dG_c s0 a p o).mp hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p (some true) hm h
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul nOne_pos c⟩⟩,(Wd.dG_c s a' p o).mpr ⟨d',ed,hd⟩,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
"""+"".join("  | .cat _ _, .c::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h\n" if q=="cat" else "  | .cap _ _, %s, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h\n"%q for q in ["cat","[]",".l::_",".r::_"])+"".join("  | .%s, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"]))
e.after("  | .hi _ _ _, _, w, _ => absurd w (by simp [Wd.wide])\n","  | .mk _ _ _, _, w, _ => absurd w (by simp [Wd.wide])\n")
e.done()
