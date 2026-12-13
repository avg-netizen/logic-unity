import LogicUnity.Lanes.AstraA9.Mirror

/-! Rank transport across a fixed pointer. Only a translated base root
can require a new test. Low nodes are paid by old accessibility. -/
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
variable {b p : ℕ}

theorem Live.low (q : Book P) (l : Live P (.level x y z)) (lo : y<2) :
    x=0 ∧ y=1 ∧ z=2 := by
  rcases l.levelInfo q with a|⟨H,B,_,_,_,w,t⟩
  · exact a
  have := t.edgeOrd w
  omega

theorem G.low (g : G (U++[r])) (v : Valid U) (lo : cutLo r<2) :
    Book U ∧ (r=rt (U.length+1) ∨
      ∃ p, 3≤p ∧ p≤U.length ∧ Live U (.aim p) ∧ r=pt p (U.length+1)) := by
  generalize e : U++[r]=X at g
  cases g with
  | @cap P x y z i q d l =>
    obtain ⟨_,rfl⟩ := List.append_singleton_inj.mp e
    change z<2 at lo
    have := l.ord q
    omega
  | plain q =>
    rw [←e] at q
    obtain ⟨w,t⟩ := q.unsnoc v.base_len
    refine ⟨w,?_⟩
    cases t with
    | @entry x y k _ l =>
      change y<2 at lo
      have := l.edgeOrd w
      omega
    | @pair z i d _ =>
      change i<2 at lo
      have := v.base_len
      omega
    | root d l =>
      obtain ⟨rfl,rfl,rfl⟩ := l.low w lo
      exact .inl (by rw [d]; rfl)
    | node d l a t =>
      obtain ⟨rfl,rfl,rfl⟩ := l.low w lo
      exact .inr ⟨_,a,t.le,t,by rw [d]; rfl⟩

theorem G.rootEnd (g : G (U++[w5 x y z i])) :
    Book U ∧ U.length+1=i ∧ Live U (.level x y z) := by
  generalize e : U++[w5 x y z i]=X at g
  cases g with
  | cap => have bad := (List.append_singleton_inj.mp e).2; simp [w5,w7] at bad
  | plain q => exact Book.rootEnd (e.symm ▸ q)

def translatedRoot (U V : Pat) (h b : ℕ) :=
  placed U V h b++[w5 h b (b+1) ((placed U V h b).length+1)]

theorem root_map (ad : V.length+1=b) (vu : Valid U) :
    placed U V h b++[mapRow (rename h b (b+1)) (rt (U.length+1))] =
      translatedRoot U V h b := by
  have e : (placed U V h b).length=U.length+(b+1-2) := by
    apply Two.image_len (by have := vu.base_len;omega) (by simp;omega)
  have a := vu.base_len
  unfold translatedRoot
  rw [e]
  simp [rt,mapRow,w5,rename,show U≠[] by intro eq; simp [eq] at a]
  omega

def RootTest (P V : Pat) (h b : ℕ) : Prop :=
  ∀ U, Book U → Under P (U++[rt (U.length+1)]) → Ranked (U++[rt (U.length+1)]) →
    let Z := placed U V h b
    Book Z → Live Z (.level h b (b+1)) →
    Under (placed P V h b) (translatedRoot U V h b) →
    Raw.case (translatedRoot U V h b)=.M → Ranked Z → Ranked (translatedRoot U V h b)

theorem placed_iff (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : Under Floor.F P) (new : Under Floor.F (placed P V h b)) (r : Ranked P) :
    Ranked (placed P V h b) ↔ Ranked (placed base V h b) ∧ RootTest P V h b := by
  have g := under_floor _ old
  have w := under_floor _ new
  have A := Two.assignment hb (show b<b+1 by omega)
  have len : (V++[pt h b]).length=b+1-2+1 := by simp;omega
  constructor
  · intro rk
    exact ⟨((A.action len (show 0<h by omega) g.valid g.stable r w.valid w.stable).mp rk).1,
      fun _ _ _ _ _ _ q _ _ => (under_ranked w.valid w.stable rk _ q).2.2⟩
  rintro ⟨lead,test⟩
  have acc := acc_transGen_iff.mpr ((ranked_iff_acc g.valid).mp r)
  suffices ∀ X, Acc (Relation.TransGen (StepR rawStep)) X → Under P X →
      Under (placed P V h b) (placed X V h b) → Ranked (placed X V h b) from
    this _ acc .self .self
  intro X ax
  induction ax with
  | intro X _ ih =>
    intro path out
    obtain ⟨vx,sx,rx⟩ := under_ranked g.valid g.stable r _ path
    have z := under_floor _ (under_trans new out)
    refine (A.action len (show 0<h by omega) vx sx rx z.valid z.stable).mpr ⟨lead,?_⟩
    intro U t vu route vt _ rt' lo q wy sy ca rz
    have orig := under_trans path route.under
    have im := under_trans out q
    obtain ⟨u,kind⟩ := (under_floor _ (under_trans old orig)).low vu lo
    rcases kind with rfl|⟨p,hp,le,_,rfl⟩
    · have eq := root_map (h:=h) ad vu
      unfold placed at eq
      rw [eq] at im ca ⊢
      obtain ⟨book,_,live⟩ := (under_floor _ (under_trans new im)).rootEnd
      exact test U u orig rt' book live im ca rz
    · have br := node_mirror hh hb ad vu hp le wy sy
      apply br.iff_rank.mpr
      intro m
      have step : StepR rawStep (spread U p m) (U++[pt p (U.length+1)]) :=
        ⟨m,(node_run hp vt m).2⟩
      exact ih _ (route.descend vx sx rx (.single step)) (.step orig step)
        (under_trans im (Two.under_call (br.call m)))

#print axioms Live.low
#print axioms G.low
#print axioms G.rootEnd
#print axioms root_map
#print axioms placed_iff
end LogicUnity.Lanes.AstraA9
