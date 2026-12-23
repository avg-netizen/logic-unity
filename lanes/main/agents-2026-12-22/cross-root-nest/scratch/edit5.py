from edlib import *
e=E('TreeFast.lean')
e.after("  | .ovr _ a _ _ => a.trees\n","  | .nst _ a b c => (a.trees ++ b.trees) ++ c.trees\n")
e.before("  | .ptr _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n","  | .nst _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n")
e.before("""  | .ptr s x y => by
    obtain ⟨a,h⟩ := s.at_ev
""","""  | .nst s x y w => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    obtain ⟨c,m⟩ := y.at_ev
    obtain ⟨d,o⟩ := w.at_ev
    exact ⟨max (max a b) (max c d),fun n l => by
      rw [Wd.At]; exact ⟨h n (by omega),k n (by omega),m n (by omega),o n (by omega)⟩⟩
""")
e.rep("""            (w.splits.find? fun q => (q.1.den a0).length == a-a0).map fun q =>
              (a0,Wd.ptr s q.1 q.2)::st'
""","""            ((w.splits.find? fun q => (q.1.den a0).length == a-a0).map fun q =>
              (a0,Wd.ptr s q.1 q.2)::st').orElse fun _ =>
            w.splits.findSome? fun q => match q.2 with
              | .cap _ v =>
                let b0 := a0+(q.1.den a0).length
                if b0 < a then (v.splits.find? fun p => (p.1.den b0).length == a-b0).map fun p =>
                  (a0,Wd.nst s q.1 p.1 p.2)::st' else none
              | _ => none
""")
e.done()
e=E('TreeAll.lean')
e.after("  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.Small D\n","  | .nst _ a b c => (a.Small D ∧ b.Small D) ∧ c.Small D\n")
e.after("  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.FineW\n","  | .nst _ a b c => (a.FineW ∧ b.FineW) ∧ c.FineW\n")
e.before("  | .ptr _ x y, h, b => ⟨fine_small","""  | .nst _ x y w, h, b => ⟨⟨fine_small x h.1.1 fun X m => b X (List.mem_append_left _
      (List.mem_append_left _ m)),fine_small y h.1.2 fun X m => b X (List.mem_append_left _
      (List.mem_append_right _ m))⟩,fine_small w h.2 fun X m => b X (List.mem_append_right _ m)⟩
""")
e.before("  | .ptr _ a b, X, h => Bool.or_eq_true_iff.mpr\n","""  | .nst _ a b c, X, h => Bool.or_eq_true_iff.mpr ((List.mem_append.mp h).imp
      (fun h => Bool.or_eq_true_iff.mpr ((List.mem_append.mp h).imp (Wd.trees_has a) (Wd.trees_has b)))
      (Wd.trees_has c))
""")
e.before("""  | .ptr _ a b, h => by
    rw [Wd.Small] at h
""","""  | .nst _ a b d, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.1.2
    obtain ⟨d',s3,k3,c3,t3⟩ := small_top d h.2
    obtain ⟨s4,k4,c4,t4,_⟩ := t.cat t1
    obtain ⟨s2,k2,c2,t2,x,y,hx,hy,e⟩ := t4.cat t3
    rw [Wd.inc] at hx
    obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hx
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.nst s2 a' b' d') D k' = absorbS D k' k2 (cnfMulPow c2 towNote) := fun k' => by
      rw [Wd.inc,t2.key,Option.bind_some,hu,Option.bind_some,hv,Option.bind_some,hy,Option.bind_some,e,
        if_neg t2.sum.ne]
    refine ⟨.nst s2 a' b' d',s2,k2,cnfMulPow c2 towNote,by rw [Wd.den,Wd.den,t.den,t1.den,t3.den],t2.has,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos tow_ne) c2⟩⟩
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
""")
e.before("/-- **Every word of small steps has a sum in its largest step.** -/\n","""theorem tow_ne : towNote ≠ 0 := by decide

""")
e.done()
