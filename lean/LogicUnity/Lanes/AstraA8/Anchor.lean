import LogicUnity.Lanes.AstraA8.Higher

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption Frames Frames.Saved
open RawPairWords (Word L)
namespace Reentry
open Tower.Stack
variable {x y : Point} {z i : Config}

/-- Refine A7 Stack.backward by using the preserved parameter from both branch lemmas. -/
theorem anchored (f : Tower.Stack.Fit x) (stop : Exit x → Ranked (printAt x))
    (ih : ∀ y, Move y x → y.g=x.g → Ranked (printAt y)) : Ranked (printAt x) := by
  obtain ⟨U,g,b,S,w⟩ := x
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · cases S with
    | nil => exact stop ⟨rfl,rfl⟩
    | cons w S =>
      rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
      · let D := stack g b S
        have s : Tower.Stack.Good ([]::S) := f.good
        have hd : 3≤D.length := (stack_level g b s.tail).wide
        have eq : stack g b ([]::S)=D++Tower.childBody b D := by simp [stack,D,chunk,arg,Tower.childBody]
        have p : Tower.Ready U b (D++Tower.childBody b D) [] := by rw [←eq];exact f.t
        change Ranked (Tower.render U b (stack g b ([]::S)) [])
        rw [eq]
        apply (Tower.peel p hd).iff_rank.mpr
        intro m
        let y := Point.mk U g b S (Tower.give D m)
        have d : Tower.Down (view y) (view ⟨U,g,b,[]::S,[]⟩) := by
          simp only [view,eq];exact .peel m hd
        have t : Tower.Stack.Fit y := ⟨f.pos,f.lt,s.tail,f.t.step d⟩
        exact ih _ (.parent t (.inl .pop) d) rfl
      rw [←here_eq]
      apply (reflect (here_ok f) (w:=w) (l:=l)).iff_rank.mpr
      intro m
      obtain ⟨y,r,e,g',_⟩ := sibling_step f m
      rw [e];exact ih y r g'
  apply (Tower.step f.t (w:=w) (l:=l)).iff_rank.mpr
  intro m
  obtain ⟨y,r,e,g'⟩ := parent_step f m
  erw [←e];exact ih y r g'


theorem fixed (f : Tower.Stack.Fit x)
    (stop : ∀ y, ReflTransGen Move y x → Exit y → y.g=x.g → Ranked (printAt y)) :
    Ranked (printAt x) := by
  induction accessible f with
  | intro x _ ih =>
    apply anchored f (fun e=>stop _ .refl e rfl)
    exact fun y d h=>ih _ d (post d).1 (fun z r e g=>stop z (.tail r d) e (g.trans h))

theorem load_below (t : Second z) {m k : ℕ} {a : Tower.State}
    (r : Tower.Route a (Tower.startAt z m k)) (e : Tower.Exit a) :
    ∃ x, Start x ∧ x.g<z.h ∧ printAt x=Tower.tape a ∧ x.U=a.U := by
  obtain ⟨g,hg,gb,c⟩ := Tower.second_stock t
  have f := (Donors.path (Tower.initial t m k).1 r).1
  obtain ⟨⟨lt,u⟩,_⟩ := Tower.core_fixed t m k r e hg gb c
  obtain ⟨S,v,q⟩ := flatten u
  let X := Point.mk a.U g a.b S []
  have eq : view X=a := by simp [view,X,q,←e.1]
  have init : Start X :=
    ⟨⟨hg,lt,v,by rw [eq];exact f⟩,rfl,a,⟨z,m,k,t,r,e⟩,by rw [printAt,eq,Tower.exit_eq e]⟩
  exact ⟨X,init,gb,by rw [printAt,eq],rfl⟩

/-- Only request restorations with a strictly smaller external frame parameter. -/
def lower (t : Second z) (m k : ℕ) : Job where
  run := Donors.family t m k
  ask := fun p=>∃ y, y.g<z.h ∧ p=frames (ResumeAt (restored y)) ∧
      (unwind t m k).ask p
  cover := by
    intro ih j h a
    obtain ⟨r,e⟩ := h
    obtain ⟨x,s,lt,u,_⟩ := load_below t r e
    change Ranked (Tower.tape j)
    rw [←u]
    apply fixed s.1
    intro y path stop same
    obtain ⟨g,h⟩ := decode (route s.1 path).1 stop
    rw [←h]
    obtain ⟨b,ok⟩ := resume g rfl
    apply b.iff_rank.mpr
    intro i
    exact frame_pass.mp (ih _ ⟨y,same.trans_lt lt,rfl,
      x,y,s,⟨j,⟨r,e⟩,a,u.symm⟩,path,stop,rfl⟩) _ ⟨i,rfl⟩ (ok i)
  bound := by
    rintro pass p ⟨y,_,_,ask⟩
    exact (unwind t m k).bound pass _ ask

theorem local_resume (i : Config) (n : ℕ) : Tower.Local 3 (resumed i n).w := by
  intro l a
  rcases List.mem_cons.mp a with rfl|a
  · exact .inl rfl
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
  exact ⟨.inl rfl,by decide,le_rfl⟩

theorem dispatch (g : First i) {n : ℕ} (r : Route z (resumed i n)) (e : z.w=[.ptr 4])
    (m k : ℕ) :
    let t : Second z := ⟨i,n,g,r,e⟩
    ∃ b, Request b (interpret (ResumeAt i)) ∧ Request (lower t m k) b ∧
      ∀ a, Request a (lower t m k) → ∃ y : Point, y.g < i.h ∧
        (∀ P, Produces (frames (ResumeAt (restored y))) P ↔ Produces a.run P) := by
  intro t
  have a := (resume g.ok g.choose_spec.2.2).2 n
  have f := (at_ptr t.ok e).2 m
  have d : Next (bare z m) z := by
    obtain ⟨U,h,b,w⟩ := z
    change w=_ at e
    subst w
    exact .apply (w:=[]) (l:=.ptr 4) m (.inl rfl)
  let v := Donors.viewSpill t m f
  refine ⟨Donors.evaluate v,⟨openedRoot _ f rfl,⟨_,_,⟨n,rfl⟩,a,.head d r,f,rfl,rfl⟩,
    fun _=>Iff.rfl⟩,⟨_,⟨k,trivial,control_rank f,rfl⟩,fun _=>Iff.rfl⟩,?_⟩
  rintro a ⟨_,⟨y,lt,rfl,_⟩,p⟩
  have eq : i.h=z.h := (Tower.local_save (local_resume _ _) r).2.1
  exact ⟨y,lt.trans_eq eq.symm,p⟩

#print axioms fixed
#print axioms lower
#print axioms dispatch
end Reentry
end LogicUnity.Lanes.AstraA8.Joint
