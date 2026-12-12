import LogicUnity.Lanes.AstraA7.Boundary

/-! Quantification over continuations commutes with the reduction.
The grammar has a literal obstruction on its first return. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


variable {ι : Type} {D : Tests ι} {T : ι → State}

def ends (D : Tests ι) (T : ι → State) : Tests (ι × State) :=
  ⟨fun x=>D.useAt x.1 ∧ Relation.ReflTransGen Down x.2 (T x.1) ∧ x.2.w=[] ∧ x.2.k=0,
    fun x=>D.input x.1⟩

theorem red_frames (fit : ∀ i, D.useAt i → FitsState (T i)) :
    Red D (fun i=>tape (T i)) ↔
    Red (ends D T) (fun x=>boundary x.2.U x.2.a x.2.b) := by
  constructor
  · rintro r ⟨i,⟨U,a,b,w,k⟩⟩ ⟨d,e,ew,ek⟩ a0
    change w=[] at ew
    change k=0 at ek
    subst w k
    have go : ∀ y, Relation.ReflTransGen Down y (T i) → FitsState y ∧ Ranked (tape y) := by
      intro y h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨fit i d,r i d a0⟩
      | head step _ ih => exact ⟨ih.1.step step,forward ih.1 step ih.2⟩
    obtain ⟨f,g⟩ := go _ e
    exact (finish f).mp g
  · intro r i d a0
    have loop : ∀ x, Acc Down x → FitsState x → Relation.ReflTransGen Down x (T i) →
        Ranked (tape x) := by
      intro x z
      induction z with
      | intro x _ ih =>
        intro f e
        exact backward f (fun u v=>r (i,x) ⟨d,e,u,v⟩ a0)
          (fun y go=>ih y go (f.step go) (.head go e))
    apply loop _ _ (fit i d) .refl
    have g := RawPairWords.good_accessible _ (fit i d).plain.good
    exact accessible g

theorem red_path {P Q : ι → Pat} {n : ℕ}
    (path : ∀ i, D.useAt i → moves n (P i)=some (Q i)) : Red D P ↔ Red D Q := by
  have move i (h : D.useAt i) : Ranked (P i) ↔ Ranked (Q i) :=
    exists_congr fun _=>AstraA6.moves_rank_iff (path i h)
  exact ⟨fun p i h a=>(move i h).mp (p i h a),fun q i h a=>(move i h).mpr (q i h a)⟩

def opened (m : ℕ) := real (openAt [rt 9,pt 9 10] 10 m)

theorem trace (D : Tests ι) :
    (Red D (fun _=>Stages.startTape 2) ↔ Red D (fun _=>Floor.limit2)) ∧
    (Red D (fun _=>Floor.limit2) ↔ Red (branches D) (fun x=>opened x.2)) ∧
    (Red D (fun _=>Floor.limit2) → Red D (fun _=>opened 0)) ∧
    (Red D (fun _=>opened 0) ↔
      Red (ends D (fun _=>⟨start.U,5,7,turn [.root,.ptr 3] 4 0,0⟩))
        (fun x=>boundary x.2.U x.2.a x.2.b)) := by
  have v : Valid (real [rt 9,pt 9 10]++[pt 10 11]) :=
    M_valid Run.start.good.w seed_limit.2.1
  have child (m : ℕ) : E Floor.limit2 (m+1)=some (opened m) := by
    have e : rawStep Floor.limit2 m=some (opened m) := actual v (by decide) m
    simpa only [rawStep,Floor.controls.2.1] using e
  have step : Red D (fun _=>Floor.limit2) ↔ Red (branches D) (fun x=>opened x.2) :=
    red_limit (fun _ _=>⟨Floor.controls.2.1,child⟩)
  refine ⟨red_path (fun _ _=>Floor.controls.1),step,
    fun h i d a=>step.mp h (i,0) d a,?_⟩
  let t := State.mk start.U 5 7 (turn [.root,.ptr 3] 4 0) 0
  have ht : FitsState t := initial.1.step (Down.point (w:=[.root,.ptr 3]) (p:=4) 0)
  exact red_frames (T:=fun _=>t) fun _ _=>ht

private theorem last_cell (V : Pat) (x y c : ℕ) (w : Word) :
    (V++cell x y c w).getLast?=some (face x y c) ∨
    ∃ i l, (V++cell x y c w).getLast?=some (row x y c i l) := by
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · left;exact List.getLast?_concat ..
  right
  refine ⟨c+1+w.length,l,?_⟩
  rw [cell,append]
  simpa [rows] using
    @List.getLast?_concat R (V++face x y c::rows x y c (c+1) w) (row x y c (c+1+w.length) l)

private theorem last_run (V : Pat) (x y k : ℕ) (w : Word) :
    let R := run V x y w k
    R.getLast?=some (face x y (source y w k)) ∨
      ∃ i l, R.getLast?=some (row x y (source y w k) i l) := by
  simp only [run,batch,←List.append_assoc]
  exact last_cell _ _ _ _ _

/-- The second child in return_copy is outside all three shapes.
Even a pending E above the last cell would have the wrong pointer. -/
theorem outside (U : Pat) (d a : ℕ) :
    let Y := U++triple d a++triple d (a+3)
    (∀ x, FitsState x → Y≠tape x) ∧
    (∀ V b c w l, Y≠tip V b c w l) ∧
    (∀ V b c, Y≠boundary V b c) := by
  intro Y
  let j := a+3
  have eq : Y=U++triple d a++[pt d j]++[face d j (j+1)]++[pt j (j+2)] := by
    simp [Y,triple,j]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨V,b,c,w,k⟩ h e
    have hd : 3<b := h.low
    change Y=run V b c w k at e
    have t := last_run V b c k w
    dsimp only at t
    rw [←e,eq,List.getLast?_concat] at t
    rcases t with u|⟨i,l,u⟩
    · simp [pt,face] at u
    cases l <;> simp [row,pt] at u
    omega
  · intro V b c w l e
    have y := congrArg List.getLast? e
    have z := congrArg (fun P : Pat=>P.dropLast.getLast?) e
    simp only [eq,tip,List.dropLast_concat,List.getLast?_concat] at y z
    have cmp : j=name (c+1) l := by simp [pt] at y;exact y.1
    have lo : c+1≤j := by rw [cmp];cases l <;> simp [name]
    have t := last_run V b c 0 w
    dsimp only at t
    rw [←z] at t
    rcases t with t|⟨i,r,t⟩
    · simp [face,source] at t;omega
    cases r <;> simp [face,row] at t
  · intro V b c e
    have z := congrArg (fun P : Pat=>P.dropLast.getLast?) e
    rw [eq,show boundary V b c=V++[pt b c]++[pt c (c+1)] by simp [boundary]] at z
    simp only [List.dropLast_concat,List.getLast?_concat] at z
    simp [face,pt] at z

#print axioms red_frames
#print axioms red_path
#print axioms trace
#print axioms outside
end LogicUnity.Lanes.AstraA7.Resumption.Frames
