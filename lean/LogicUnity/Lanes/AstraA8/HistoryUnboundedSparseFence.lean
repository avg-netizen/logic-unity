import LogicUnity.Lanes.AstraA8.HistoryUnboundedInternalRelayBounce
import LogicUnity.Lanes.AstraA8.HistoryPaidBoundary

/-! A sparse receiving move can compress away an
unused boundary address. Preserve the old/new
partition on actual names by treating that boundary
as a cut, not by requiring its coordinate to be
mapped to a vacant old address. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {D : Pat} {i p j : ℕ} {g : ℕ→ℕ}

structure NamedFence (Γ : List ℕ) (i : ℕ) (D : Pat) (g : ℕ→ℕ) (p j : ℕ) : Prop where
  cap : j≤g i
  part : ∀ x, Names Γ i D x → (x<p ↔ g x<j)

/-- Take the first mapped name on or past the old
cut. There need not be a free address between the
last lower mapped name and that first upper name. -/
theorem SparseMove.namedFence (move : SparseMove Γ i D g) (cap : p ≤ i) :
    ∃ j, NamedFence Γ i D g p j := by
  classical
  let Has : ℕ→Prop := fun y=>∃ x,Names Γ i D x ∧ p≤x ∧ g x=y
  have h : ∃ y, Has y := ⟨g i,i,.inr (.inr (.inl le_rfl)),cap,rfl⟩
  let j := Nat.find h
  obtain ⟨x,mx,up,eq⟩ := Nat.find_spec h
  refine ⟨j,⟨Nat.find_min' h ⟨i,.inr (.inr (.inl le_rfl)),cap,rfl⟩,?_⟩⟩
  intro y my
  constructor
  · intro small
    change g y<Nat.find h
    rw [←eq]
    exact move.lt my mx (small.trans_le up)
  · intro small
    by_contra! le
    exact small.not_ge (Nat.find_min' h ⟨y,my,le,rfl⟩)

theorem NamedFence.baseHigh (f : NamedFence Γ i D g p j)
    (move : SparseMove Γ i D g) (hi : 3≤p) : 3≤j := by
  have e := (f.part 2 (.inl le_rfl)).mp (by omega)
  rw [move.fix 2 (by decide)] at e
  omega

theorem NamedFence.savedSplit (f : NamedFence Γ i D g p j) :
    ∀ x∈Γ, x<p ↔ g x<j :=
  fun _ m=>f.part _ (.inr (.inl m))

theorem NamedFence.comp {k : ℕ→ℕ} {l : ℕ}
    (first : NamedFence Γ i D g p j) (move : SparseMove Γ i D g)
    (next : NamedFence (Γ.map g) (g i) (D.map (mapRow g)) k j l) :
    NamedFence Γ i D (k∘g) p l := by
  refine ⟨next.cap,?_⟩
  intro x name
  exact (first.part _ name).trans (next.part _ (move.transports name))

namespace Unbounded

variable {W : Pat} {q : R} {Γ : List ℕ} {p : ℕ}

/-- Every step of paid sparse descent transports the
older paid frontier and the exact partition of the
retained saved names. Its numerical position may be
chosen afresh in the receiving test. -/
theorem Obstruction.descend_named_fence
    (o : Obstruction Γ W q) (hz : Horizon Γ q) (no : ¬Missing Γ W q)
    (cap : p≤W.length+1) (fence : History.Fence Γ q p) :
    ∃ g Z r j, Carries Γ g ∧ Obstruction (Γ.map g) Z r ∧ Horizon (Γ.map g) r ∧
      weight (Γ.map g) r<weight Γ q ∧ j≤Z.length+1 ∧
      History.Fence (Γ.map g) r j ∧ (∀ x∈Γ,x<p ↔ g x<j) ∧ (3≤p → 3≤j) := by
  obtain ⟨high,lt,_⟩ := o.moving
  obtain ⟨u,save,f⟩ := o
  have row := rowAt_last f.tape.1
  have cut : src q=cutLo q := if_neg (by omega)
  have top := save _ (src_mem row) (by omega) le_rfl
  have head := save _ (head_mem row) high lt.le
  rw [cut] at top
  have off := offer u top row high head (cut ▸ lt) hz
  obtain ⟨v,s,fail⟩ := f.copy high
  let H := W.take (cutLo q-1)
  have early := (u.bound top).1
  have len : H.length=cutLo q-1 := by
    rw [List.length_take]
    have := (u.bound top).2
    omega
  have original : Ren H.length W.length (Dom q) (act q) := v.ren
  have fr : Ren H.length W.length (available W q) (act q) :=
    ⟨original.baseLen,original.le,fun x lx=>⟨original.small x lx,.inl lx⟩,original.fix,
      fun x hx=>⟨original.high x hx,.inr (.inr (by omega))⟩,original.shift,
      fun a b e=>original.lt a.1 b.1 e⟩
  have sup : OnRows (available W q) (spanRows W q) :=
    fun t m x mx=>⟨v.supported _ m _ mx,.inr (.inl ⟨t,m,mx⟩)⟩
  by_contra none
  apply fail
  let E := fun (x _ : ℕ) (_ : Stamp)=>act q x≤2 ∨ act q x∈Γ
  have mark : Mark H.length (available W q) E (spanRows W q) := by
    refine ⟨sup,?_⟩
    intro t mt ex
    obtain ⟨_,tag⟩ := row_mem f.pre (sub_span mt)
    rcases off _ (sup _ mt _ (src_mem tag)) ex with sm|paid|late
    · exact .inl sm
    · exact .inr paid
    exact .inr (Classical.byContradiction fun k=>no ⟨t,mt,by omega,late _ top,k⟩)
  let D := spanRows W q
  have stop : Exits E Γ W.length H D (available W q) (act q) := by
    intro g K C t move pin ctx bad _ _ _ _ _ _ paid se _ used
    let r := mapRow (g∘act q) t
    obtain ⟨j,fj⟩ := move.namedFence cap
    have bound (x : ℕ) (m : x∈Γ) : g x<g (W.length+1) :=
      move.lt (.inr (.inl m)) (.inr (.inr (.inl le_rfl))) (by have := (u.bound m).2;omega)
    have hZ : Horizon (Γ.map g) r := by
      intro y my ly absent x mx
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      obtain ⟨y,d,byy,rfl⟩ := used y my (ge.trans_lt (bound _ m))
      rcases off y d.1 byy with low|v|up
      · rw [move.fix _ low] at ly
        omega
      · exact absent (List.mem_map_of_mem v)
      exact ge.not_gt (move.lt (.inr (.inl m)) d.2 (up _ m))
    have hSave : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra miss
      rw [se] at le
      rcases paid with l|m
      · rw [move.fix _ l] at le
        omega
      exact le.not_gt (hZ y my ly miss _ (List.mem_map_of_mem m))
    have jCap : j≤(K++C.map (mapRow (g∘act q))).length+1 := by
      have a := fj.cap
      rw [←pin] at a
      simp only [List.length_append,List.length_map]
      omega
    have hFence : History.Fence (Γ.map g) r j := by
      intro y my ly below
      obtain ⟨x,d,low,rfl⟩ := used y my (below.trans_le fj.cap)
      have lp : act q x<p := (fj.part _ d.2).mpr below
      rcases off x d.1 low with basic|paid|fresh
      · rw [move.fix _ basic] at ly
        omega
      · exact List.mem_map_of_mem paid
      have highImage := fresh _ head
      have named := (act_old row (by omega : x<cutLo q) highImage.le (by omega)).2
      exact List.mem_map_of_mem (fence _ named (by omega) lp)
    apply none
    have keep : Carries Γ g := fun _ mx _ my lt=>move.lt (.inr (.inl mx)) (.inr (.inl my)) lt
    refine ⟨g,_,r,j,keep,⟨ctx,hSave,bad⟩,hZ,u.decrease head (head_mem row) ?_,
      jCap,hFence,fj.savedSplit,fj.baseHigh move⟩
    intro x m gx hi
    obtain ⟨y,dy,b,e⟩ := used _ gx (bound _ m)
    have eq : act q y=x := by
      rcases lt_trichotomy (act q y) x with l|rfl|l
      · exact ((move.lt dy.2 (.inr (.inl m)) l).ne e).elim
      · rfl
      exact ((move.lt (.inr (.inl m)) dy.2 l).ne e.symm).elim
    rw [←eq] at hi ⊢
    exact act_old row (by omega) hi (by omega)
  exact (action fr v.left v.valid v.clean v.ranked mark off (fun _ _ _ e _ _=>e) stop).get
    rfl u u.base.1 s

/-- Move through any number of ordinary paid steps,
preserving the split of the entire numbered family.
No order comparison on an unused coordinate is ever
introduced. -/
theorem Obstruction.escape_named_fence
    (o : Obstruction Γ W q) (hz : Horizon Γ q)
    (cap : p≤W.length+1) (fence : History.Fence Γ q p) :
    ∃ g Z r j, Carries Γ g ∧ Obstruction (Γ.map g) Z r ∧ Horizon (Γ.map g) r ∧
      Missing (Γ.map g) Z r ∧ j≤Z.length+1 ∧ History.Fence (Γ.map g) r j ∧
      (∀ x∈Γ,x<p ↔ g x<j) ∧ (3≤p → 3≤j) ∧ weight (Γ.map g) r≤weight Γ q := by
  generalize e : weight Γ q=n
  induction n using Nat.strong_induction_on generalizing Γ W q p with
  | h n ih =>
    by_cases missing : Missing Γ W q
    · refine ⟨id,W,q,p,fun _ _ _ _ e=>e,?_⟩
      simp only [List.map_id,id_eq]
      exact ⟨o,hz,missing,cap,fence,by simp,id,e.le⟩
    obtain ⟨g,Z,r,j,keep,one,hr,lt,jCap,hf,split,minJ⟩ :=
      o.descend_named_fence hz missing cap fence
    obtain ⟨k,Y,s,l,keep₂,two,hs,new,lCap,lf,part,minL,wt⟩ :=
      ih _ (lt.trans_eq e) one hr jCap hf rfl
    refine ⟨k∘g,Y,s,l,keep.comp keep₂,?_⟩
    rw [←List.map_map]
    refine ⟨two,hs,new,lCap,lf,?_,minL∘minJ,wt.trans (lt.trans_eq e).le⟩
    intro x m
    exact (split x m).trans (part _ (List.mem_map_of_mem m))

end Unbounded
#print axioms SparseMove.namedFence
#print axioms NamedFence.comp
#print axioms Unbounded.Obstruction.descend_named_fence
#print axioms Unbounded.Obstruction.escape_named_fence

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
