import LogicUnity.Lanes.AstraA8.HistoryUnboundedBudget
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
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
  exact Unbounded.moving o.1 (o.2.1 _ (src_mem (rowAt_last o.2.2.tape.1)) l le_rfl) o.2.2

def Carries (Γ : List ℕ) (g : ℕ→ℕ) :=
  ∀ x∈Γ, ∀ y∈Γ, x<y → g x<g y

theorem Carries.comp {g f : ℕ→ℕ} (a : Carries Γ g) (b : Carries (Γ.map g) f) :
    Carries Γ (f∘g) :=
  fun _ mx _ my lt=>b _ (List.mem_map_of_mem mx) _ (List.mem_map_of_mem my) (a _ mx _ my lt)

/-- Ordinary support descent works with sparse renamings, including
literal compression of unused gaps. No global map is used. -/
theorem Obstruction.descend_labeled (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ g Z r, Carries Γ g ∧ Obstruction (Γ.map g) Z r ∧ Horizon (Γ.map g) r ∧
      weight (Γ.map g) r<weight Γ q := by
  obtain ⟨h,lt,_⟩ := o.moving
  obtain ⟨u,save,f⟩ := o
  have row := rowAt_last f.tape.1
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
  let D := spanRows W q
  have stop : Exits E Γ W.length H D (available W q) (act q) := by
    intro g K C t mv len ctx bad _ _ _ _ _ ext paid se _ used
    let r := mapRow (g∘act q) t
    have bound (x : ℕ) (m : x∈Γ) : g x<g (W.length+1) :=
      mv.lt (.inr (.inl m)) (.inr (.inr (.inl le_rfl))) (by have := (u.bound m).2;omega)
    have hz : Horizon (Γ.map g) r := by
      intro y my ly absent x mx
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      obtain ⟨y,d,byy,rfl⟩ := used y my (ge.trans_lt (bound _ m))
      rcases off y d.1 byy with low|v|high
      · rw [mv.fix _ low] at ly;omega
      · exact absent (List.mem_map_of_mem v)
      exact ge.not_gt (mv.lt (.inr (.inl m)) d.2 (high _ m))
    have save : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra miss
      rw [se] at le
      rcases paid with l|m
      · rw [mv.fix _ l] at le;omega
      exact le.not_gt (hz y my ly miss _ (List.mem_map_of_mem m))
    apply none
    have keep : Carries Γ g := fun _ mx _ my lt=>mv.lt (.inr (.inl mx)) (.inr (.inl my)) lt
    refine ⟨g,_,r,keep,⟨ctx,save,bad⟩,hz,u.decrease head (head_mem row) ?_⟩
    intro x m gx hi
    obtain ⟨y,dy,b,eq⟩ := used _ gx (bound _ m)
    have e : act q y=x := by
      rcases lt_trichotomy (act q y) x with lt|same|gt
      · exact ((mv.lt dy.2 (.inr (.inl m)) lt).ne eq).elim
      · exact same
      exact ((mv.lt (.inr (.inl m)) dy.2 gt).ne eq.symm).elim
    rw [←e] at hi ⊢
    exact act_old row (by omega) hi (by omega)
  exact (action fr v.left v.valid v.clean v.ranked mark off (fun _ _ _ e _ _=>e) stop).get
    rfl u u.base.1 s

theorem Obstruction.descend (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ weight Δ r<weight Γ q := by
  obtain ⟨g,Z,r,_,b,h,lt⟩ := o.descend_labeled z no
  exact ⟨Γ.map g,Z,r,b,h,lt⟩

theorem Obstruction.escape_labeled (o : Obstruction Γ W q) (hz : Horizon Γ q) :
    ∃ g Z r, Carries Γ g ∧ Obstruction (Γ.map g) Z r ∧
      Horizon (Γ.map g) r ∧ Missing (Γ.map g) Z r := by
  generalize e : weight Γ q=n
  induction n using Nat.strong_induction_on generalizing Γ W q with
  | h n ih =>
    by_cases m : Missing Γ W q
    · refine ⟨id,W,q,fun _ _ _ _ h=>h,?_⟩
      rw [List.map_id]
      exact ⟨o,hz,m⟩
    obtain ⟨g,Z,r,gc,b,z,l⟩ := o.descend_labeled hz m
    obtain ⟨f,Y,t,fc,c,h,my⟩ := ih _ (l.trans_eq e) b z rfl
    refine ⟨f∘g,Y,t,gc.comp fc,?_⟩
    rw [←List.map_map]
    exact ⟨c,h,my⟩

theorem Obstruction.escape (o : Obstruction Γ W q) (hz : Horizon Γ q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ Missing Δ Z r := by
  obtain ⟨g,Z,r,_,b,h,m⟩ := o.escape_labeled hz
  exact ⟨Γ.map g,Z,r,b,h,m⟩

/-- Every genuine fresh source is a named input of a moving copier.
This classification has no width bound and does not assert uniqueness. -/
theorem Obstruction.named_missing (o : Obstruction Γ W q) (m : Missing Γ W q) :
    6≤q.1.length ∧ Raw.case (W++[q])=.M ∧
      ∃ t∈spanRows W q, src t∈Wide.inputs q ∧ cutLo q<act q (src t) ∧ act q (src t)∉Γ := by
  have hi := o.moving.1
  have f := o.2.2
  have row := rowAt_last f.tape.1
  have fit := bad_fit f.tape.1 f.pre f.start f.fail hi
  obtain ⟨t,mt,low,late,no⟩ := m
  obtain ⟨_,rt⟩ := row_mem f.pre (sub_span mt)
  obtain ⟨x,hx⟩ := fit.dom _ mt _ (src_mem rt) low
  have ist : src t∈Wide.inputs q := by
    rcases ((Wide.dispatch row).mp hx).1.2 with base|m|h
    · have same := Loose.fix row base
      omega
    · exact m
    omega
  have gt : 4<q.1.length := by
    by_contra! b
    exact late.not_ge (Five.short_image row b (fit.dom _ mt _ (src_mem rt)) low)
  have nice : suitable q.1=false := by
    rcases f.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|h
    · rw [e] at hi;contradiction
    · rw [e] at hi;contradiction
    exact h.2
  have sze : 6≤q.1.length := by
    by_contra! no
    simp [suitable,show q.1.length=5 by omega] at nice
  exact ⟨sze,high_case f.tape.1 hi fit,t,mt,ist,late,no⟩

#print axioms Obstruction.moving
#print axioms Obstruction.descend_labeled
#print axioms Obstruction.descend
#print axioms Obstruction.escape_labeled
#print axioms Obstruction.escape
#print axioms Obstruction.named_missing
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
