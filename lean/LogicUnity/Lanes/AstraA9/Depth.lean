import LogicUnity.Lanes.AstraA9.Repetition

/-! Installation raises the depth of simultaneously live levels. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)

abbrev raiseBy (h : ℕ) := rename h (h+1) (h+2)

theorem raise_eq (h v : ℕ) : raiseBy h v=h+v := by
  unfold raiseBy rename;split_ifs <;> omega

theorem install_length (ad : P.length+1=h) (u : Book U) :
    (install P h U).length=h+U.length := by
  have := u.size
  simp [install,placed,image];omega

theorem install_snoc (u : Book U) (P h r) :
    install P h (U++[r])=install P h U++[mapRow (raiseBy h) r] :=
  Two.image_snoc u.valid _ _ _

theorem install_sim (a : Under Floor.F (block P h)) (u : Book U) :
    Book (install P h U) ∧ Sim U (install P h U) (fun _ => True) (raiseBy h) (U.length+1) := by
  obtain ⟨p,ad,l⟩ := block_info a
  induction u with
  | base =>
    have eq : install P h base=frame P 0 1 2 h++[w4 h (h+1) (h+2)] := by
      rw [install,placed,Two.image_base];rfl
    rw [eq]
    have q := frame_book p l ad
    have e : (frame P 0 1 2 h).length+1=h+2 := by simp [frame]; omega
    have t : Live (frame P 0 1 2 h) (.link h (h+1)) :=
      .fresh (by simp [Key.endAt,ad]) .edge
    refine ⟨q.snoc (.entry e t),?_⟩
    intro key v _ _
    have := v.le
    rw [v.baseCases .base (by change _ ≤ 2 at this;omega)]
    exact Live.fresh e (.entry t.points)
  | @snoc W r b t ih =>
    rw [install_snoc b]
    have sz := install_length ad b
    have o : StrictMono (raiseBy h) := by
      intro i j lt
      change i<j at lt
      simp [raise_eq,lt]
    have q := Sim.step b ih.1 t (fun _ _ => trivial) (o.strictMonoOn _)
      (by rw [raise_eq,sz]; omega) (by rw [raise_eq,sz];omega)
      (fun key v d _ => ih.2 key v d (v.bounds b).2.1)
      (by
        rintro z i _ len ⟨Y,x,y,rfl⟩
        have w := b.rootEnd.1
        have le := b.rootEnd.2.1
        rw [install_snoc w]
        constructor
        · rw [List.length_append,List.length_singleton,raise_eq,install_length ad w];omega
        exact ⟨install P h Y,raiseBy h x,raiseBy h y,by simp [mapRow,w5,raise_eq,←Nat.add_assoc]⟩)
    rw [List.length_append,List.length_singleton]
    exact q

/-- A chain including the base. The new pointer targets the head of
the next level. All the indicated levels remain live together. -/
inductive Stack (P : Pat) : ℕ → ℕ → Prop
  | base : Live P (.level 0 1 2) → Stack P 0 0
  | next {d x j} : Stack P d x → x+2<j → w6 x (x+1) (x+2) j (j+1) ∈ P →
      Live P (.level j (j+1) (j+2)) → Stack P (d+1) j

theorem Book.seed (b : Book U) : Live U (.level 0 1 2) := by
  induction b with
  | base => exact Live.seed
  | snoc w t ih =>
    apply ih.add
    have := w.size
    cases t with
    | entry | root | pair => simp [gate,Key.bound,fromEnd,w4,w5];omega
    | node _ _ _ v => exact v.aimLo w

theorem Stack.lift (a : Under Floor.F (block P h)) (u : Book U) (s : Stack U n x) :
    Stack (install P h U) (n+1) (h+x) := by
  obtain ⟨w,sim⟩ := install_sim a u
  have move : ∀ j, Live U (.level j (j+1) (j+2)) →
      Live (install P h U) (.level (h+j) (h+j+1) (h+j+2)) := by
    intro j v
    simpa only [Key.rename,raise_eq,←Nat.add_assoc] using
      sim _ v ⟨trivial,trivial,trivial⟩ (v.bounds u).2.1
  induction s with
  | base v =>
    have l := (block_info a).2.1
    have := (block_info a).1.size
    exact .next (.base w.seed) (by omega) (by simp [install,placed,image,pt,w6]) (move 0 v)
  | @next d i j _ lt m v ih =>
    refine .next ih (by omega) ?_ (move j v)
    have t : w6 i (i+1) (i+2) j (j+1) ∈ U.drop 1 := by
      obtain ⟨D,e⟩ := u.starts
      rw [←e] at m ⊢
      simp [Raw.base,w6] at m ⊢
      exact m
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨_,t,by change mapRow (raiseBy h) _ = _; simp [w6,mapRow,raise_eq,←Nat.add_assoc]⟩

#print axioms raise_eq
#print axioms install_length
#print axioms install_snoc
#print axioms install_sim
#print axioms Book.seed
#print axioms Stack.lift
end LogicUnity.Lanes.AstraA9
