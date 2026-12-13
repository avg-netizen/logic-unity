import LogicUnity.Lanes.AstraA8.FrameTests

/-! A new root may follow any local body. Its position and the start
of the body may vary independently. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}

/-- Uniform in both cuts. V, h and b remain fixed throughout. -/
def RootLayer (V : Pat) (h b c i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ f, Above h b c i f → f h=h → f b=b →
    (∀ r∈tr f T, Inside h b r) ∧
    ∀ D S : Pat, b+D.length=f c → f c+S.length=f i →
      Enclosed h b D → Ranked (V++D) → Local V h b (f c) S →
      Under Floor.F (V++D++S++tr f T) → Ranked (V++D++S++tr f T)

theorem RootLayer.map (a : RootLayer V h b c i T) (u : Above h b c i f)
    (l : f h=h) (r : f b=b) : RootLayer V h b (f c) (f i) (tr f T) := by
  refine ⟨by simpa using a.1,fun g w x y=>?_⟩
  rw [tr_comp]
  have z := u.comp (g:=g) (by rw [l,r]; exact w)
  exact a.2 _ z (by simp [l,x]) (by simp [r,y])

theorem RootLayer.get (a : RootLayer V h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c)
    (s : Local V h b c S) (eq : c+S.length=i) : Local V h b c (S++T) := by
  have := s.1
  refine ⟨by rw [List.length_append];omega,fun d=>?_⟩
  have t := a.2 _ ((Over.shift hh hb bc d).above (by omega))
    (if_pos (by omega)) (if_pos bc)
  rw [show sh c d c=c+d from if_neg (by omega),show sh c d i=i+d from if_neg (by omega)] at t
  rw [tr_add]
  refine ⟨fun r hr=>(List.mem_append.mp hr).elim ((s.2 d).1 r) (t.1 r),?_⟩
  intro D sz z rd u
  rw [←List.append_assoc] at u ⊢
  exact t.2 _ _ sz (by rw [tr_len];omega) z rd (s.shift d) u

theorem RootLayer.repeat (a : RootLayer V h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c)
    (s : Local V h b c S) (eq : c+S.length=i) (n) :
    Local V h b c (S++copies i T n) := by
  have ci : c< i := by have := s.1;omega
  induction n with
  | zero => simpa [RawTransientClosure.copies] using s
  | succ n ih =>
    let d := T.length*n
    have w : Above h b c i (sh i d) := by
      refine ⟨Move.shift (by omega) _,?_,?_,?_,?_⟩ <;>
        simp [sh,show h< i by omega,show b< i by omega,ci] <;> omega
    have y := a.map w (if_pos (by omega)) (if_pos (by omega))
    rw [show sh i d c=c from if_pos ci,show sh i d i=i+d from if_neg (by omega)] at y
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact y.get hh hb bc ih (by rw [List.length_append,copies_len];unfold d;omega)

def AfterRoot (i j : ℕ) (E : Pat) :=
  ∀ (V D S T : Pat) h b c, 3<h → h<b → V.length+1=b → b+D.length=c →
    c+S.length=i → i+T.length=j → Enclosed h b D → Ranked (V++D) →
    Local V h b c S → RootLayer V h b c i T →
    Under Floor.F (V++D++S++T++E) → Ranked (V++D++S++T++E)

theorem RootLayer.extend (a : RootLayer V h b c i T) (ad : V.length+1=b)
    (eq : i+T.length=j) (y : Mobile (Bound AfterRoot) i j E) :
    RootLayer V h b c i (T++E) := by
  have p := a.1
  refine ⟨by rw [List.length_append];omega,fun f w l r=>?_⟩
  have z := (y.2 _ (w.inner (by omega))).2
  have q := w.bc
  have u := w.ci
  have t := (w.inner (by omega : i<j)).lt
  rw [tr_add]
  refine ⟨fun x hx=>(List.mem_append.mp hx).elim ((a.2 _ w l r).1 x)
    (z.1.inner (by omega : b≤f i) t h x),?_⟩
  intro D S size len inside rd s path
  rw [←List.append_assoc] at path ⊢
  exact z.2 _ _ _ _ _ _ _ (l ▸ w.pos) (by have := w.lt;omega) ad size len
    (by rw [tr_len,←w.add,eq]) inside rd s (a.map w l r) path

theorem RootLayer.many (a : RootLayer V h b c i T) (ad : V.length+1=b)
    (hi : 3< i) (eq : i+T.length=j) (y : Mobile (Bound AfterRoot) i j E) (n) :
    RootLayer V h b c i (T++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using a
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend ad (by rw [List.length_append,copies_len];omega)
      (slide y hi (by have := a.1;omega) _)

theorem after_done (i j) : AfterRoot i j [pt i j] := by
  intro V D S T h b c hh hb ad sz eq len z rd s a u
  have bc : b<c := by obtain ⟨L,rfl,_⟩ := z;simp at sz;omega
  have g := AstraA9.under_floor _ u
  have br := limit_branch fun m=>(node_run (by omega : 3≤ i) g.valid m).2
  apply br.iff_rank.mpr
  intro m
  have path := sub u (under_call (br.call m))
  have cut : i-1=(V++D++S).length := by simp;omega
  rw [cut,List.take_left,List.drop_left,List.append_assoc] at path ⊢
  exact ((a.repeat hh hb bc s eq _).get sz z rd path).2

theorem after_step (i j E) (e : Next (Bound AfterRoot) i j E) : AfterRoot i j E := by
  intro V D S T h b c hh hb ad sz eq len z rd s a u
  have g := AstraA9.under_floor _ u
  obtain ⟨q,br,out⟩ := e (V++D++S++T) (by simp;omega) g.valid g.stable
  apply br.iff_rank.mpr
  intro m
  have path := sub u (under_call (br.call m))
  obtain ⟨F,n,x,y⟩ := out m
  rw [x,List.append_assoc,List.append_assoc] at path ⊢
  have bc : b<c := by obtain ⟨L,rfl,_⟩ := z;simp at sz;omega
  exact (((a.many ad (by omega) len y (n+1)).get hh hb bc s eq).get sz z rd path).2

#print axioms RootLayer.map
#print axioms RootLayer.get
#print axioms RootLayer.repeat
#print axioms RootLayer.extend
#print axioms RootLayer.many
#print axioms after_done
#print axioms after_step
end LogicUnity.Lanes.AstraA8.Transform
