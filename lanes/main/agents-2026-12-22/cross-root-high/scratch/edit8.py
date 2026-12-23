from edlib import *
s=open('TreeRead.lean').read()
a="(e.den (slot U.rows)).length+1) (pureD_ok gw)\n            (fun e'"
assert s.count(a)==1
s=s.replace(a,"(e.den (slot U.rows)).length+1) tr (steps_ok tr) (pureD_ok gw)\n            (fun e'")
open('TreeRead.lean','w').write(s)
e=E('TreeFast.lean')
e.after("  | .nst _ a b c => (a.trees ++ b.trees) ++ c.trees\n","  | .hi _ w _ => w.trees\n")
e.before("  | .nst _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n","  | .hi _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n")
e.before("""  | .nst s x y w => by
    obtain ⟨a,h⟩ := s.at_ev
""","""  | .hi s w N => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := w.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
""")
e.rep("""            w.splits.findSome? fun q => match q.2 with
              | .cap _ v =>
                let b0 := a0+(q.1.den a0).length
                if b0 < a then (v.splits.find? fun p => (p.1.den b0).length == a-b0).map fun p =>
                  (a0,Wd.nst s q.1 p.1 p.2)::st' else none
              | _ => none
""","""            (w.splits.findSome? fun q => match q.2 with
              | .cap _ v =>
                let b0 := a0+(q.1.den a0).length
                if b0 < a then (v.splits.find? fun p => (p.1.den b0).length == a-b0).map fun p =>
                  (a0,Wd.nst s q.1 p.1 p.2)::st' else none
              | _ => none).orElse fun _ =>
            (unwT a (r::rs).length.succ a0 w).bind fun l => if 4 ≤ l.length then
              (joinT l).map fun w => (a0,Wd.hi s w (l.length-3))::st' else none
""")
e.before("def scanT ","""def unwT (a : ℕ) : ℕ → ℕ → Wd → Option (List Wd)
  | 0, _, _ => none
  | f+1, a0, w => ((w.splits.find? fun q => (q.1.den a0).length == a-a0).map fun q => [q.1,q.2]).orElse
      fun _ => w.splits.findSome? fun q => match q.2 with
        | .cap _ v =>
          let b0 := a0+(q.1.den a0).length
          if b0 < a then (unwT a f b0 v).map fun l => q.1::l else none
        | _ => none

/-- The pieces along the right side of one word. -/
def joinT : List Wd → Option Wd
  | [] => none
  | [w] => some w
  | w::l => (joinT l).map fun e => .cat w e

""")
e.done()
s=open('TreeFast.lean').read(); i=s.index("def scanT"); print(s[i-900:i+60])
e=E('TreeAll.lean')
e.after("  | .nst _ a b c => (a.Small D ∧ b.Small D) ∧ c.Small D\n","  | .hi _ w _ => w.Small D\n")
e.after("  | .nst _ a b c => (a.FineW ∧ b.FineW) ∧ c.FineW\n","  | .hi _ w _ => w.FineW\n")
e.before("  | .nst _ x y w, h, b => ⟨⟨fine_small","  | .hi _ w _, h, b => by rw [Wd.Small]; exact fine_small w h b\n")
e.before("  | .nst _ a b c, X, h => Bool.or_eq_true_iff.mpr","  | .hi _ w _, X, h => by simp only [Wd.has]; exact Wd.trees_has w h\n")
e.before("""  | .nst _ a b d, h => by
    rw [Wd.Small] at h
""","""  | .hi s w N, h => by
    rw [Wd.Small] at h
    by_cases wd : N+2 ≤ w.wide
    · obtain ⟨w',s2,k2,c2,t2,wd',pe,te⟩ := small_spine w (N+1) wd h
      have g := (s2.jumps t2.key).1
      have q : ∀ k', Wd.inc (.hi s2 w' N) D k' = absorbS D k' k2 (cnfMulPow c2 (towN N)) := fun k' => by
        rw [Wd.inc,t2.key,Option.bind_some,t2.inc,Option.bind_some,
          if_neg (not_or.mpr ⟨t2.sum.ne,not_not.mpr wd'⟩)]
      refine ⟨.hi s2 w' N,s2,k2,cnfMulPow c2 (towN N),?_,fun X => by simp only [Wd.has]; exact t2.has X,
        t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
          ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos (towN_ne N)) c2⟩⟩
      · rw [Wd.den,Wd.den,if_pos wd,if_pos wd',te,highS_congr fun j l => pe j l]
      · rw [q,absorbS_same g]
      · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
    · sorry
""")
s=e.t
i=s.index("\n/-! ## Any word of described steps -/")
s=s[:i]+"""
theorem small_spine : ∀ (e : Wd) (m : ℕ), m+1 ≤ e.wide → e.Small D → ∃ e' s k c, Top D e e' s k c ∧
    m+1 ≤ e'.wide ∧ (∀ j, j ≤ m → e'.parts j = e.parts j) ∧ e'.tl m = e.tl m
  | .cat a b, 0, _, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,Nat.succ_le_succ (Nat.zero_le _),fun j l => ?_,by rw [Wd.tl,Wd.tl,t1.den]⟩
    obtain rfl := Nat.le_zero.mp l
    rw [Wd.parts,Wd.parts,t.den]
  | .cat a b, m+1, w, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1,w1,p1,e1⟩ := small_spine b m (Nat.succ_le_succ_iff.mp w) h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,Nat.succ_le_succ w1,fun j l => ?_,by rw [Wd.tl,Wd.tl,e1]⟩
    cases j with
    | zero => rw [Wd.parts,Wd.parts,t.den]
    | succ j => rw [Wd.parts,Wd.parts,p1 j (Nat.succ_le_succ_iff.mp l)]
"""+"".join("  | .%s, _, w, _ => absurd w (by simp [Wd.wide])\n"%p for p in ["one _","put _ _","sm _ _ _","cap _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _"])+"end\n"+s[i:]
j=s.index("theorem small_top"); j0=s.rindex("\n\n",0,j)+2; s=s[:j0]+"mutual\n"+s[j0:]
open('TreeAll.lean','w').write(s)
