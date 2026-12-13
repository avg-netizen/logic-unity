import LogicUnity.Lanes.AstraA7.ActivationStep

/-! Complete the descent at a full cut. Histories contain whole
transformations rather than just ordinary Has trees. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}
open Plan
variable {t u x y : Plan}

inductive History (h : ℕ) (U : Pat) : Pat → Prop
  | nil : History h U U
  | snoc {V D : Pat} {t : Plan} :
      History h U V → Shape t h (V.length+1) (V.length+1) D → History h U (V++D)

theorem History.pre (a : History h U V) : U <+: V := by
  induction a with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

theorem History.trans (a : History h U V) (r : History h V W) : History h U W := by
  induction r with
  | nil => exact a
  | snoc _ g ih => exact .snoc ih g

theorem Shape.slide (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (d) :
    Shape t h (b+d) (b+d) (D.map (mapRow (sh b d))) := by
  have g := a.shift hh hb d
  rwa [show sh b d b=b+d from if_neg (by omega)] at g

theorem History.copies (a : Shape t h b b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (n) : History h U (U++RawTransientClosure.copies b D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using (History.nil : History h U U)
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply History.snoc ih (t:=t)
    rw [List.length_append,copies_len,show U.length+D.length*n+1=b+D.length*n by omega]
    exact a.slide hh hb _

def Restored (U : Pat) (h : ℕ) (P V : Pat) :=
  History h U V ∧ Fit V h (V.length+1) [] ∧ Calls (showAt V h (V.length+1) []) P

theorem Shape.finish (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V,Restored U h (U++D) V) ∧
    (Ranked (U++D) ↔ ∀ V,Restored U h (U++D) V → Ranked (showAt V h (V.length+1) [])) := by
  induction a.acc generalizing U b D with
  | intro t _ ih =>
    have fw : Ranked (U++D) → ∀ V,Restored U h (U++D) V →
        Ranked (showAt V h (V.length+1) []) :=
      fun r _ z=>RawLiteralReach.Reaches.ranked z.2.2 r
    rcases a.advance hh hb ad v s with (⟨_,_,rfl⟩|⟨no,_⟩)|⟨Q,f,g⟩
    · subst b
      have z : Restored U h (U++chunk h (U.length+1) []) U :=
        ⟨.nil,⟨hh,hb,rfl,by simp [Legal],v,s⟩,.refl⟩
      exact ⟨⟨_,z⟩,fw,fun all=>all _ z⟩
    · omega
    have subcase (m) : (∃ V,Restored U h (U++D) V) ∧
        ((∀ V,Restored U h (U++D) V → Ranked (showAt V h (V.length+1) [])) →
          Ranked (Q m)) := by
      obtain ⟨u,B,n,d,r,eq⟩ := g m
      let Z := U++copies b B n
      let C := B.map (mapRow (sh b (B.length*n)))
      have q : Q m=Z++C := by rw [eq,RawTransientClosure.copies,←List.append_assoc]
      have pre := History.copies r hh hb ad n
      have adr : Z.length+1=b+B.length*n := by unfold Z;rw [List.length_append,copies_len];omega
      obtain ⟨v',s'⟩ := f.post v s m
      rw [q] at v' s' ⊢
      have extend (V) (z : Restored Z h (Z++C) V) : Restored U h (U++D) V := by
        have path := (f.call m).to_reflTransGen
        rw [q] at path
        exact ⟨pre.trans z.1,z.2.1,z.2.2.trans path⟩
      obtain ⟨⟨V,z⟩,j⟩ := ih u d (r.slide hh hb (B.length*n)) (by omega) adr v' s'
      exact ⟨⟨V,extend V z⟩,fun all=>j.mpr fun V z=>all V (extend _ z)⟩
    exact ⟨(subcase 0).1,fw,fun all=>f.iff_rank.mpr fun m=>(subcase m).2 all⟩

theorem History.attach (a : Shape t h b b D) (ad : U.length+1=b) (r : History b (U++D) V) :
    ∃ x F,Shape x h b b F ∧ V=U++F := by
  induction r with
  | nil => exact ⟨_,_,a,rfl⟩
  | @snoc V E u _ z ih =>
    obtain ⟨y,F,k,rfl⟩ := ih
    rw [List.length_append,show U.length+F.length+1=b+F.length by omega] at z
    exact ⟨_,_,.child k z,List.append_assoc ..⟩

theorem carry (a : Shape t h b b D) (ad : U.length+1=b) (r : StemHistory h b (U++D) W) :
    ∃ x F, Shape x h b b F ∧ W=U++F := by
  induction r with
  | nil => exact ⟨_,_,a,rfl⟩
  | @snoc V E u _ z ih =>
    obtain ⟨y,F,k,rfl⟩ := ih
    rw [List.length_append,show U.length+F.length+1=b+F.length by omega] at z
    obtain ⟨_,r⟩ := of_stem z (by have := k.pos;omega)
    exact ⟨_,_,.save k r,List.append_assoc ..⟩

theorem saved_shape (ad : U.length+1=b) (r : StemHistory h b (prior U h b) W) :
    ∃ t D, Shape t h b b D ∧ W=U++D := by
  have eq : prior U h b=U++header h b 1 := by simp [prior,header]
  rw [eq] at r
  exact carry (of_header _ _ _) ad r

def Terminal (U : Pat) (h b : ℕ) (V W E : Pat) :=
  Back U h b V ∧ StemBareEnds (prior U h b) h b (showAt V (slotB b) (V.length+1) []) W E

theorem Terminal.bounds (a : Terminal U h b V W E) :
    3<h ∧ h<b ∧ U.length+1=b ∧ Valid (W++E) ∧ Stable (W++E) ∧
      Calls (W++E) (Stages.startTape 2) := by
  have r := Seen.ready a.1.1
  exact ⟨r.low,r.lt,r.addr,stem_terminal_literal a.1 a.2.1⟩

theorem Terminal.reparse (a : Terminal U h b V W E) :
    ∃ t D, Shape t h b b D ∧ W=U++D ∧
      Shape (save t (Plan.child single bottom)) h b b (D++E) := by
  obtain ⟨t,D,z,rfl⟩ := saved_shape a.bounds.2.2.1 a.2.1.1
  have eq := a.2.2
  have ad := a.bounds.2.2.1
  rw [List.length_append,show U.length+D.length+1=b+D.length by omega] at eq
  exact ⟨t,D,z,rfl,by rw [eq];exact .save z (.child (.face (by have := z.pos;omega))
    (.old (.base (by simp [Legal]))))⟩

theorem Terminal.comparison (a : Terminal U h b V W E) :
    ∃ t D, Shape t h b b D ∧ W=U++D ∧
      Acc Fall (save t (Plan.child single bottom)) ∧
      Branch (W++E) (draw U h b D ∘ opened D.length) ∧
      ∀ m, ∃ u, Fall u (save t (Plan.child single bottom)) ∧
        Acc Fall u ∧ Shape u h b b (mix h b D (opened D.length m)) := by
  obtain ⟨hh,hb,ad,v,s,_⟩ := a.bounds
  obtain ⟨t,D,z,rfl,k⟩ := a.reparse
  refine ⟨t,D,z,rfl,k.acc,?_,fun m=>?_⟩
  · have eq := a.2.2
    rw [List.length_append,show U.length+D.length+1=b+D.length by omega] at eq
    rw [eq,←List.append_assoc] at v s ⊢
    have f : Fit (U++D++[face h b (b+D.length)]) (b+D.length) (b+D.length+1) [] :=
      ⟨by omega,by omega,by simp;omega,by simp [Legal],v,s⟩
    simp only [Function.comp_def,opened_eq]
    exact open_root f
  have r := opened_ok z.wide m
  have sh := Shape.script z r (by simp [opened])
  exact ⟨_,.openOne (script_word_acc r.1 _),sh.acc,sh⟩

theorem Terminal.finish (a : Terminal U h b V W E) :
    (∃ Z,Restored U h (W++E) Z) ∧
    (Ranked (W++E) ↔ ∀ Z,Restored U h (W++E) Z → Ranked (showAt Z h (Z.length+1) [])) := by
  obtain ⟨hh,hb,ad,v,s,_⟩ := a.bounds
  obtain ⟨_,_,_,rfl,k⟩ := a.reparse
  rw [List.append_assoc] at v s ⊢
  exact k.finish hh hb ad v s

#print axioms History.pre
#print axioms History.trans
#print axioms Shape.slide
#print axioms History.copies
#print axioms Shape.finish
#print axioms History.attach
#print axioms carry
#print axioms saved_shape
#print axioms Terminal.bounds
#print axioms Terminal.reparse
#print axioms Terminal.comparison
#print axioms Terminal.finish
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
