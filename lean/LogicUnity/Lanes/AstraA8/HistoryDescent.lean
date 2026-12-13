import LogicUnity.Lanes.AstraA8.HistoryBudget
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

def Obstruction (Γ : List ℕ) (W : Pat) (q : R) :=
  Real Γ W ∧ Saved Γ q ∧ Failure W q

theorem Obstruction.moving (o : Obstruction Γ W q) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q]) := by
  have l : 3≤src q := by
    by_contra! k
    exact no_base_exit (by omega : src q≤2) o.2.2.bad
  exact History.moving o.1 (o.2.1 _ (src_mem (rowAt_last o.2.2.six.1)) l le_rfl) o.2.2

/-- Below the old tape boundary, an unsaved name in the exit row must
come from a named slot of the caller. The old tape itself need not be a
literal prefix of this test context. -/
structure Boundary (Γ : List ℕ) (W : Pat) (q : R) (g : ℕ→ℕ) (Z : Pat) (r : R) : Prop where
  fits : g (W.length+1) ≤ Z.length+1
  native : ExitTrace (W.take (cutLo q-1)) (spanRows W q) W.length (act q) g Z r
  provenance : ∀ y∈r.1, 3≤y → y<g (W.length+1) →
    y∈Γ.map g ∨ ∃ x∈q.1, x≤W.length ∧ g x=y

/-- When each external source lands on a saved name or the base, test the copied interval
against the entire world. Every possible external exit has smaller support, and
its old-area names come from the saved family or the actual caller. -/
theorem Obstruction.descend_traced (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ g Z r, Move (W.length+1) g ∧ Obstruction (Γ.map g) Z r ∧
      Horizon (Γ.map g) r ∧ weight (Γ.map g) r<weight Γ q ∧ Boundary Γ W q g Z r := by
  obtain ⟨h,lt,_⟩ := o.moving
  obtain ⟨u,save,f⟩ := o
  have row := rowAt_last f.six.1
  have cut : src q=cutLo q := if_neg (by omega)
  have top := save _ (src_mem row) (by omega) le_rfl
  have head := save _ (head_mem row) h lt.le
  rw [cut] at top
  have off := offer u top row h head (cut ▸ lt) z
  obtain ⟨v,s,fail⟩ := f.copy h
  let H := W.take (cutLo q-1)
  have old := (u.bound top).1
  have len : H.length=cutLo q-1 := by rw [List.length_take];have := (u.bound top).2;omega
  have base : Ren H.length W.length (Dom q) (act q) := v.ren
  have fr : Ren H.length W.length (available W q) (act q) :=
    ⟨base.baseLen,base.le,fun x l=>⟨base.small x l,.inl l⟩,base.fix,
      fun x l=>⟨base.high _ l,.inr (.inr (by omega))⟩,base.shift,
      fun a b=>base.lt a.1 b.1⟩
  have sup : OnRows (available W q) (spanRows W q) :=
    fun t m x mx=>⟨v.supported _ m _ mx,.inr (.inl ⟨t,m,mx⟩)⟩
  by_contra none
  apply fail
  let E := fun (p _ : ℕ) (_ : Stamp)=>act q p≤2 ∨ act q p∈Γ
  have mark : Mark H.length (available W q) E (spanRows W q) := by
    refine ⟨sup,?_⟩
    intro t mt ex
    obtain ⟨_,a⟩ := row_mem f.pre (sub_span mt)
    rcases off _ (sup _ mt _ (src_mem a)) ex with s|m|hi
    · exact .inl s
    · exact .inr m
    exact .inr (Classical.byContradiction fun k=>no ⟨t,mt,by omega,hi _ top,k⟩)
  have stop : TracedExits E Γ W.length H (spanRows W q) (available W q) (act q) := by
    rintro g a Z r ctx bad fits trace ext used ⟨p,_,_,paid,eq,_,_⟩
    have hz : Horizon (Γ.map g) r := by
      intro y my ly no x mx
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      have l := (u.bound m).2
      obtain ⟨y,d,byy,rfl⟩ := used y my (ge.trans_lt (a.mono (by omega : b<W.length+1)))
      rcases off y d byy with low|v|high
      · rw [a.fix _ low] at ly;omega
      · exact no (List.mem_map_of_mem v)
      exact ge.not_gt (a.mono (high _ m))
    have save : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra miss
      rw [eq] at le
      rcases paid with l|m
      · rw [a.fix _ l] at le;omega
      exact le.not_gt (hz y my ly miss _ (List.mem_map_of_mem m))
    apply none
    refine ⟨g,Z,r,a,⟨ctx,save,bad⟩,hz,u.decrease head (head_mem row) ?_,⟨fits,trace,?_⟩⟩
    · intro x m gx hi
      have l := (u.bound m).2
      obtain ⟨y,_,b,eq⟩ := used _ gx (a.mono (by omega : x<W.length+1))
      have e := a.mono.injective eq
      rw [←e] at hi ⊢
      exact act_old row (by omega) hi (by omega)
    intro y my ylo yhi
    obtain ⟨x,d,b,rfl⟩ := used y my yhi
    have lx : x<cutLo q := by rw [len] at b; omega
    have upper : act q x≤W.length := by
      by_contra! n
      exact yhi.not_ge (a.mono.monotone (by omega))
    by_cases fixed : x<hd q
    · have ex := Loose.fix row fixed
      have large : 3≤act q x := by
        by_contra! small
        rw [a.fix _ (by omega)] at ylo
        omega
      rcases d.2 with sm|⟨t,mt,mx⟩|internal
      · omega
      · rcases u.exposed top head (cut ▸ lt) (List.mem_of_mem_take mt) mx fixed with sm|p
        · omega
        rw [ex]
        exact .inl (List.mem_map_of_mem p)
      omega
    have spec := act_band row d.1 (not_lt.mp fixed)
    exact .inr ⟨_,(act_old row lx (by omega) (by omega)).2,upper,rfl⟩
  exact (action_traced fr v.left v.valid v.clean v.ranked mark off (fun _ _ _ e _ _=>e) stop).get rfl u s

theorem Obstruction.descend_map (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ g Z r, Move (W.length+1) g ∧ Obstruction (Γ.map g) Z r ∧
      Horizon (Γ.map g) r ∧ weight (Γ.map g) r<weight Γ q := by
  obtain ⟨g,Z,r,mv,b,h,lt,_⟩ := o.descend_traced z no
  exact ⟨g,Z,r,mv,b,h,lt⟩

theorem Obstruction.descend (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ weight Δ r<weight Γ q := by
  obtain ⟨g,Z,r,_,x,h,d⟩ := o.descend_map z no
  exact ⟨Γ.map g,Z,r,x,h,d⟩

/-- Carry the identity of every saved address through the finite search
for the next missing source, rather than retaining only a cardinality. -/
theorem Obstruction.escape_map (o : Obstruction Γ W q) (hz : Horizon Γ q) :
    ∃ g Z r, StrictMono g ∧ (∀ x, x≤2 → g x=x) ∧ Obstruction (Γ.map g) Z r ∧
      Horizon (Γ.map g) r ∧ Missing (Γ.map g) Z r ∧ weight (Γ.map g) r≤weight Γ q := by
  generalize e : weight Γ q=n
  induction n using Nat.strong_induction_on generalizing Γ W q with
  | h n ih =>
    by_cases m : Missing Γ W q
    · refine ⟨id,W,q,strictMono_id,by intros;rfl,?_⟩
      simp only [List.map_id]
      exact ⟨o,hz,m,e.le⟩
    obtain ⟨g,Z,r,mv,b,z,l⟩ := o.descend_map hz m
    obtain ⟨f,Y,t,mono,fix,d,hy,my,le⟩ := ih _ (l.trans_eq e) b z rfl
    refine ⟨f∘g,Y,t,mono.comp mv.mono,?_,?_⟩
    · intro x lx
      simp only [Function.comp_apply,mv.fix x lx,fix x lx]
    rw [←List.map_map]
    exact ⟨d,hy,my,le.trans (l.trans_eq e).le⟩

theorem Obstruction.escape (o : Obstruction Γ W q) (hz : Horizon Γ q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ Missing Δ Z r := by
  obtain ⟨g,Z,r,_,_,k,h,m,_⟩ := o.escape_map hz
  exact ⟨Γ.map g,Z,r,k,h,m⟩

theorem Obstruction.wide (o : Obstruction Γ W q) (m : Missing Γ W q) :
    q.1.length=6 ∧ Raw.case (W++[q])=.M := by
  have h := o.moving.1
  obtain ⟨u,_,f⟩ := o
  have fit := bad_fit f.six.1 f.pre f.start f.fail h
  refine ⟨?_,high_case f.six.1 h fit⟩
  obtain ⟨t,mt,lt,late,_⟩ := m
  obtain ⟨_,rt⟩ := row_mem f.pre (sub_span mt)
  have mx := src_mem rt
  have size := f.six.2.2 q (by simp)
  have small : 4<q.1.length := by
    by_contra! b
    exact late.not_ge (Five.short_image (rowAt_last f.six.1) b (fit.dom _ mt _ mx) lt)
  have ns : suitable q.1=false := by
    rcases f.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|g
    · rw [e] at h;contradiction
    · rw [e] at h;contradiction
    exact g.2
  by_contra ne
  simp [suitable,show q.1.length=5 by omega] at ns

#print axioms Obstruction.moving
#print axioms Obstruction.descend_traced
#print axioms Obstruction.descend_map
#print axioms Obstruction.descend
#print axioms Obstruction.escape_map
#print axioms Obstruction.escape
#print axioms Obstruction.wide
end LogicUnity.Lanes.AstraA8.Transform.History
