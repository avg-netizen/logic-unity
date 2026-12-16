import LogicUnity.CrossRepo.O5Gain2Spine
import LogicUnity.CrossRepo.TransfinitePowers

/-! A finite marker calculus for upper bounds. A trace includes its own
support. A pure scale may need twice its value; reserve that buffer when
attaching a coefficient. -/
namespace LogicUnity.CrossRepo.O6Gain2
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.Lanes.OpusA
open scoped Ordinal Classical
abbrev O := Ordinal.{0}
abbrev Q := canon (· ≤ 1) true
theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
abbrev E (a : O) := ω ^ a = a
noncomputable abbrev nx (a : O) := nextEpsLevel hQ a 0
theorem nxE (a : O) : E (nx a) := (nextEpsLevel_isLeast hQ a 0).1.1
theorem nxL (a : O) : a < nx a := (nextEpsLevel_isLeast hQ a 0).1.2
variable {a b p q c : O} {F G k : O → O}
theorem ep (e : E a) : 0 < a := Proofs.N61.epsilon_pos e
theorem big (e : E a) : 1 < a := one_lt_omega0.trans (omega_lt_of_epsilon e)
theorem plus (e : E a) : IsPrincipal (·+·) a := e ▸ isPrincipal_add_omega0_opow _
theorem times (e : E a) : IsPrincipal (·*·) a := by
  have h := isPrincipal_mul_omega0_opow_opow a
  rwa [e,e] at h
theorem pow (e : E a) (h : b < a) : ω ^ b < a :=
  ((isNormal_opow one_lt_omega0).strictMono h).trans_eq e

def Mark (p : O) (F G : O → O) : Prop := ∀ {a}, E a → p < a →
  ∃ S : Finset O, F a ∈ S ∧ (∀ x ∈ S, x ≤ G a) ∧
    ∀ f, AddCopy Q 1 S f → (∀ x ∈ S, x < a → f x = x) → E (f a) → p < f a → F (f a) ≤ f (F a)

structure Trace (p : O) (F : O → O) : Prop where
  small : ∀ {a}, E a → p < a → F a < nx a
  mark : Mark p F F

theorem Trace.up (t : Trace p F) (h : p ≤ q) : Trace q F := by
  refine ⟨fun e u => t.small e (h.trans_lt u),fun e u => ?_⟩
  obtain ⟨S,m,l,g⟩ := t.mark e (h.trans_lt u)
  exact ⟨S,m,l,fun f d r ef v => g f d r ef (h.trans_lt v)⟩

theorem Trace.add (t : Trace p F) (u : Trace p G) : Trace p (fun a => F a + G a) := by
  refine ⟨fun e h => plus (nxE _) (t.small e h) (u.small e h),?_⟩
  intro a e h
  obtain ⟨S,m,l,g⟩ := t.mark e h
  obtain ⟨T,n,j,i⟩ := u.mark e h
  let U := insert (F a + G a) (S ∪ T)
  have s : S ⊆ U := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have r : T ⊆ U := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have z : F a + G a ∈ U := Finset.mem_insert_self ..
  refine ⟨U,z,?_,fun f d w ef v => ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact le_rfl
    exact (Finset.mem_union.mp hx).elim (fun h' => (l _ h').trans le_self_add)
      (fun h' => (j _ h').trans le_add_self)
  · exact (add_le_add (g f (d.restrict s) (fun _ hx => w _ (s hx)) ef v)
      (i f (d.restrict r) (fun _ hx => w _ (r hx)) ef v)).trans_eq (d.add _ (s m) _ (r n) _ z rfl)

theorem trId (p : O) : Trace p id :=
  ⟨fun _ _ => nxL _,fun {a} _ _ => ⟨{a},by simp,by simp,fun _ _ _ _ _ => le_rfl⟩⟩

theorem trConst (h : c ≤ p) : Trace p (fun _ => c) :=
  ⟨fun _ u => (h.trans_lt u).trans (nxL _), fun _ u => ⟨{c},by simp,by simp,
    fun _ _ w _ _ => (w c (by simp) (h.trans_lt u)).ge⟩⟩

structure Code (p : O) (F : O → O) : Prop extends Trace p F where
  large : ∀ {a}, E a → p < a → a+a ≤ F a

theorem Code.up (t : Code p F) (h : p ≤ q) : Code q F :=
  ⟨t.toTrace.up h,fun e u => t.large e (h.trans_lt u)⟩
theorem Code.add (t : Code p F) (u : Trace p G) : Code p (fun a => F a + G a) :=
  ⟨t.toTrace.add u,fun e h => (t.large e h).trans le_self_add⟩
theorem start (p : O) : Code p (fun a => a+a) := ⟨(trId p).add (trId p),fun _ _ => le_rfl⟩

/-- Strictly more room than the trace gives a smaller model of the same test. -/
theorem reflect (t : Code p F) (e : E a) (h : p < a) (r : Q 1 a b) (lt : F a < b)
    (x : O) (xa : x < a) : ∃ d, E d ∧ p < d ∧ x < d ∧ d < a ∧ Q 1 d (F d) := by
  obtain ⟨S,m,l,g⟩ := t.mark e h
  have dl := t.large e h
  have ab := (le_self_add.trans dl).trans_lt lt
  let y := max p x
  have ya := max_lt h xa
  let T := insert 0 (insert y (insert a (insert (a+a) S)))
  have s : S ⊆ T := by intro z hz; simp [T,hz]
  have ma : a ∈ T := by simp [T]
  have md : a+a ∈ T := by simp [T]
  have my : y ∈ T := by simp [T]
  have mz : 0 ∈ T := by simp [T]
  have bd (z : O) (hz : z ∈ T) : z < b := by
    simp only [T,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|rfl|u
    · exact (ep e).trans ab
    · exact ya.trans ab
    · exact ab
    · exact dl.trans_lt lt
    · exact (l _ u).trans_lt lt
  obtain ⟨f,sm,fix,ord,row,ad⟩ := ((rowOne_iff_finiteCopy hQ le_rfl _ _).mp r).2 T bd
  have fz := fix 0 mz (ep e)
  have cp : AddCopy Q 1 T f := by
    refine ⟨fun z hz w hw zw => lt_of_not_ge (fun v => zw.not_ge ((ord w hw z hz).mpr v)),?_,
      fun z hz w hw u hu v => (ad rfl z hz w hw u hu).mp v,
      fun j hj z hz w hw v => (row j hj z hz w hw).mp v⟩
    intro z hz
    constructor
    · rintro rfl; exact fz
    · intro u; exact le_antisymm ((ord z hz 0 mz).mpr (by rw [u,fz])) zero_le
  have yf : y < f a := (fix _ my ya).symm.trans_lt (cp.mono my ma ya)
  have pf := (le_max_left p x).trans_lt yf
  have dbl := cp.row 1 le_rfl _ ma _ md ((rowOne_double_iff hQ (ep e)).mpr e)
  rw [←cp.add _ ma _ ma _ md rfl] at dbl
  have ef := (rowOne_double_iff hQ (zero_le.trans_lt pf)).mp dbl
  have low := g f (cp.restrict s) (fun _ u => fix _ (s u)) ef pf
  exact ⟨_,ef,pf,(le_max_right p x).trans_lt yf,sm _ ma,rowOne_between hQ le_rfl
    (le_self_add.trans (t.large ef pf)) low (cp.row 1 le_rfl _ ma _ (s m)
      (rowOne_between hQ le_rfl (le_self_add.trans dl) lt.le r))⟩

noncomputable def R (k : O → O) (a : O) : O := ω ^ k a
noncomputable def block (k : O → O) (c : O) (a : O) := R k a*c + R k a + R k a
structure Scale (p : O) (k : O → O) : Prop where
  bounds : ∀ {a}, E a → p < a → a ≤ k a ∧ k a < nx a
  mark : Mark p (R k) (fun a => R k a + R k a)

theorem Scale.up (t : Scale p k) (h : p ≤ q) : Scale q k := by
  refine ⟨fun e u => t.bounds e (h.trans_lt u),fun e u => ?_⟩
  obtain ⟨S,m,l,g⟩ := t.mark e (h.trans_lt u)
  exact ⟨S,m,l,fun f d r ef v => g f d r ef (h.trans_lt v)⟩

theorem Scale.low (t : Scale p k) (e : E a) (h : p < a) : a ≤ R k a :=
  e.ge.trans ((isNormal_opow one_lt_omega0).monotone (t.bounds e h).1)

theorem Scale.trace (t : Scale p k) (h : c ≤ p) : Trace p (block k c) := by
  constructor
  · intro a e u
    have s := pow (nxE a) (t.bounds e u).2
    exact plus (nxE a) (plus (nxE a) (times (nxE a) s ((h.trans_lt u).trans (nxL a))) s) s
  intro a e u
  obtain ⟨S,m,l,g⟩ := t.mark e u
  have ca := h.trans_lt u
  have aux : ∃ T : Finset O, R k a*c ∈ T ∧ (∀ x ∈ T, x ≤ R k a*c + R k a) ∧
      ∀ f, AddCopy Q 1 T f → (∀ x ∈ T, x < a → f x = x) → E (f a) → p < f a →
        R k (f a) ≤ f (R k a) → R k (f a)*c ≤ f (R k a*c) := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with z|v
    · subst c; exact ⟨{0},by simp,by simp,by simp⟩
    obtain ⟨T,_,_,n,j,_,i⟩ := finite_protected_pure_scale_trace hQ e (t.bounds e u).1
      (t.bounds e u).2 c v ca
    refine ⟨T,n,fun x hx => (j x hx).trans (add_le_add_right
      ((scaleTail_le c).trans (ca.le.trans (t.low e u))) _),fun f d w ef pf => ?_⟩
    exact i f d w ef (h.trans_lt pf) _ (t.bounds ef pf).1 (t.bounds ef pf).2
  obtain ⟨T,n,j,i⟩ := aux
  let U := insert (block k c a) (insert (R k a*c + R k a) (S ∪ T))
  have s : S ⊆ U := by intro z hz; simp [U,hz]
  have r : T ⊆ U := by intro z hz; simp [U,hz]
  have z : block k c a ∈ U := by simp [U]
  have v : R k a*c + R k a ∈ U := by simp [U]
  refine ⟨U,z,?_,fun f d w ef pf => ?_⟩
  · intro x hx
    simp only [U,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|rfl|hx|hx
    · exact le_rfl
    · exact le_self_add
    · exact (l _ hx).trans (add_le_add le_add_self le_rfl)
    · exact (j _ hx).trans le_self_add
  · have A := g f (d.restrict s) (fun _ hx => w _ (s hx)) ef pf
    have D := i f (d.restrict r) (fun _ hx => w _ (r hx)) ef pf A
    exact (add_le_add ((add_le_add D A).trans_eq (d.add _ (r n) _ (s m) _ v rfl)) A).trans_eq
      (d.add _ v _ (s m) _ z rfl)

noncomputable def expK (F : O → O) (a : O) : O := ω ^ F a

theorem Code.scale (t : Code p F) : Scale p (expK F) := by
  refine ⟨fun e h => ⟨(le_self_add.trans (t.large e h)).trans (right_le_opow _ one_lt_omega0),
    pow (nxE _) (t.small e h)⟩,?_⟩
  intro a e h
  obtain ⟨S,m,l,g⟩ := t.mark e h
  let u := expK F a
  let v := R (expK F) a
  have au := (lt_add_of_pos_right a (ep e)).trans_le (t.large e h)
  have fu : F a < u := lt_of_le_of_ne (right_le_opow _ one_lt_omega0)
    (fun z => (t.small e h).not_ge ((nextEpsLevel_isLeast hQ a 0).2 ⟨z.symm,au⟩))
  have uv : u < v := (isNormal_opow one_lt_omega0).strictMono fu
  have fv := fu.trans uv
  have tr : trailingPower u = F a := by
    simpa only [u,expK,Nat.cast_one,mul_one] using trailingPower_of_pure_term (F a) (n:=1) Nat.one_pos
  have edge : Q 1 v (v+F a) := (nonEpsilon_rowOne_exact_terminal hQ
    (show 0 < u from opow_pos _ omega0_pos) uv.ne').mpr ⟨le_self_add,add_le_add_right tr.ge _⟩
  let T := insert v (insert (v+F a) S)
  have s : S ⊆ T := by intro z hz; simp [T,hz]
  have n : v ∈ T := by simp [T]
  have j : v+F a ∈ T := by simp [T]
  refine ⟨T,n,?_,fun f d w ef pf => ?_⟩
  · intro x hx
    simp only [T,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact le_self_add
    · exact add_le_add_right fv.le _
    · exact (l _ hx).trans (fv.le.trans le_self_add)
  · have r := d.row 1 le_rfl _ n _ j edge
    rw [←d.add _ n _ (s m) _ j rfl] at r
    have lo := g f (d.restrict s) (fun _ hx => w _ (s hx)) ef pf
    have pos := (ep ef).trans_le ((le_self_add.trans (t.large ef pf)).trans lo)
    have gt := d.mono (s m) n fv
    have D := closure_le pos.ne' (reach_closure hQ le_rfl _ _ r gt.le)
      ((Order.one_le_iff_pos.mpr pos).trans_lt gt)
    rw [one_mul] at D
    exact ((isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone lo)).trans D

#print axioms reflect
#print axioms Scale.trace
#print axioms Code.scale
end LogicUnity.CrossRepo.O6Gain2
