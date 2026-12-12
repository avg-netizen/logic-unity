import LogicUnity.Lanes.AstraA7.TreeStep
import LogicUnity.CrossRepo.RawLiteralReach
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}
open Tree
variable {t u x y : Tree}

variable {V W P : Pat}

inductive Forest (h : ℕ) (U : Pat) : Pat → Prop
  | nil : Forest h U U
  | snoc {V D : Pat} {t : Tree} : Forest h U V → Has t h (V.length+1) D → Forest h U (V++D)

theorem Forest.pre (a : Forest h U V) : U <+: V := by
  induction a with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

theorem Forest.trans (a : Forest h U V) (c : Forest h V W) : Forest h U W := by
  induction c with
  | nil => exact a
  | snoc _ r ih => exact .snoc ih r

theorem Forest.rep (a : Has t h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b) (n) :
    Forest h U (U++copies b D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using (Forest.nil : Forest h U U)
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply Forest.snoc ih (t:=t)
    rw [List.length_append,copies_len,show U.length+D.length*n+1=b+D.length*n by omega]
    exact a.shift hh hb _

def Ends (stop : Tree → Prop) (U : Pat) (h : ℕ) (P V E : Pat) :=
  Forest h U V ∧ (∃ t,stop t ∧ Has t h (V.length+1) E) ∧
  Valid (V++E) ∧ Stable (V++E) ∧ Calls (V++E) P

theorem reduce (a : Has t h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) (stop guard : Tree → Prop)
    (init : guard t) (last : guard (leaf []) → stop (leaf []))
    (closed : ∀ x y,guard x → ¬stop x → Less y x → guard y) :
    (∃ V E, Ends stop U h (U++D) V E) ∧
    (Ranked (U++D) ↔ ∀ V E, Ends stop U h (U++D) V E → Ranked (V++E)) := by
  induction a.acc generalizing U b D with
  | intro t _ ih =>
    have fw : Ranked (U++D) → ∀ V E, Ends stop U h (U++D) V E → Ranked (V++E) :=
      fun r _ _ z=>RawLiteralReach.Reaches.ranked z.2.2.2.2 r
    by_cases e : stop t
    · have z : Ends stop U h (U++D) U D :=
        ⟨.nil,⟨t,e,by rw [ad];exact a⟩,v,s,.refl⟩
      exact ⟨⟨U,D,z⟩,fw,fun f=>f _ _ z⟩
    rcases advance a hh hb ad v s with ⟨rfl,_⟩|⟨Q,f,g⟩
    · exact (e (last init)).elim
    have subcase (m) : (∃ V E,Ends stop U h (U++D) V E) ∧
        ((∀ V E,Ends stop U h (U++D) V E → Ranked (V++E)) → Ranked (Q m)) := by
      obtain ⟨u,B,n,d,c,eq⟩ := g m
      let Z := U++copies b B n
      let C := B.map (mapRow (sh b (B.length*n)))
      have q : Q m=Z++C := by rw [eq,RawTransientClosure.copies,←List.append_assoc]
      have pre : Forest h U Z := Forest.rep c hh hb ad _
      have l : Z.length+1=b+B.length*n := by unfold Z;rw [List.length_append,copies_len];omega
      obtain ⟨r,p⟩ := f.post v s m
      rw [q] at r p ⊢
      have extend (V E) (z : Ends stop Z h (Z++C) V E) : Ends stop U h (U++D) V E := by
        have path := (f.call m).to_reflTransGen
        rw [q] at path
        exact ⟨pre.trans z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.trans path⟩
      obtain ⟨⟨V,E,z⟩,j⟩ := ih u d (c.shift hh hb (B.length*n)) (by omega) l r p
        (closed _ _ init e d)
      exact ⟨⟨V,E,extend V E z⟩,fun all=>j.mpr fun W F z=>all W F (extend _ _ z)⟩
    exact ⟨(subcase 0).1,fw,fun all=>f.iff_rank.mpr fun m=>(subcase m).2 all⟩

inductive Over (t : Tree) : Tree → Prop
  | same : Over t t
  | child {u x : Tree} : Over t u → Over t (add u x)
  | arg {u : Tree} {w : Word} : Over t u → Over t (localArg u w)

theorem Over.repeat (a : Over t u) (x n) : Over t (repeatChild u x n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact .child ih

theorem Over.closed (a : Over t x) (ne : x≠t) (d : Less y x) : Over t y := by
  cases a with
  | same => contradiction
  | child r =>
    cases d with
    | release => exact .arg r
    | siblings n _ => exact r.repeat _ n
  | arg r =>
    cases d with
    | done => exact r
    | resume => exact .arg r

theorem retained (a : Has t h b D) (c : Has u b (b+D.length) E)
    (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++(D++E))) (s : Stable (U++(D++E))) :
    (∃ V F, Ends (·=t) U h (U++(D++E)) V F) ∧
    (Ranked (U++(D++E)) ↔ ∀ V F, Ends (·=t) U h (U++(D++E)) V F → Ranked (V++F)) :=
  reduce (.child a c) hh hb ad v s _ (Over t) (.child .same)
    (by intro r;cases r;rfl) (fun _ _ r=>r.closed)

theorem uniform (a : Level (k+1) h b D) (c : Level k b (b+D.length) E)
    (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++(D++E))) (s : Stable (U++(D++E))) :
    ∃ t, Has t h b D ∧ (∃ V F,Ends (·=t) U h (U++(D++E)) V F) ∧
    (Ranked (U++(D++E)) ↔ ∀ V F,Ends (·=t) U h (U++(D++E)) V F → Ranked (V++F)) :=
  ⟨_,(read a).choose_spec,retained (read a).choose_spec (read c).choose_spec hh hb ad v s⟩

def AtRoot (U : Pat) (h : ℕ) (P V : Pat) :=
  Forest h U V ∧ Fit V h (V.length+1) [] ∧ Calls (showAt V h (V.length+1) []) P

theorem finish (a : Has t h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V,AtRoot U h (U++D) V) ∧
    (Ranked (U++D) ↔ ∀ V,AtRoot U h (U++D) V → Ranked (showAt V h (V.length+1) [])) := by
  have cast (V E) (z : Ends (·=leaf []) U h (U++D) V E) :
      AtRoot U h (U++D) V ∧ E=chunk h (V.length+1) [] := by
    obtain ⟨p,⟨_,rfl,c⟩,q,r,path⟩ := z
    have := p.pre.length_le
    cases c
    exact ⟨⟨p,⟨hh,by omega,rfl,by simp [Legal],q,r⟩,path⟩,rfl⟩
  obtain ⟨⟨V,E,z⟩,r⟩ := reduce a hh hb ad v s (·=leaf []) (fun _=>True)
    trivial (fun _=>rfl) (by intros;trivial)
  refine ⟨⟨V,(cast _ _ z).1⟩,fun j _ e=>RawLiteralReach.Reaches.ranked e.2.2 j,fun f=>?_⟩
  apply r.mpr
  intro W F e
  rw [(cast _ _ e).2]
  exact f _ (cast _ _ e).1

#print axioms Forest.pre
#print axioms Forest.trans
#print axioms Forest.rep
#print axioms reduce
#print axioms Over.repeat
#print axioms Over.closed
#print axioms retained
#print axioms uniform
#print axioms finish
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
