import LogicUnity.CrossRepo.RelativeMinShift
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents
import LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry

namespace LogicUnity.CrossRepo.DotRelativeFirstPair
open Ordinal
open scoped Ordinal
open Classical
open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_spec rel1_le rel2_le Pull Cover Up rel2_le_rel1 rel2_spec proper_rel1_dvd)
open DotWilkenHeight
open RelativeMinShift
open RnKappaIndex (Min1 IsLh Wall)
open RnCarlson2016Part1Sec2

def ProperPair (ρ x y : O) : Prop := x<y ∧ rel2 ρ x y

/-- Carlson I, Lemma 3.6(1), source clause. One bounded finite test,
with a divisible pin above the requested lower bound. -/
theorem incoming_cofinal {ρ a b : O} (p : 0<ρ) (r : ProperPair ρ a b)
    {u : O} (ua : u<a) : ∃ z, u<z ∧ z<a ∧ rel1 ρ z a := by
  obtain ⟨ab,_,down⟩ := rel2_spec.1 r.2
  have div := proper_rel1_dvd p r.1 (rel2_le_rel1 r.2)
  let X : Finset O := {u,fOp ρ 0 u}
  let Y : Finset O := {a}
  have xlt : ∀ x∈X,x<a := by
    intro x h
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ua
    · exact (fOp_zero_le ρ _).trans_lt ua
  have yy : ∀ y∈Y,a≤y ∧ y<b := by intro y h; simp only [Y,Finset.mem_singleton] at h; subst y; exact ⟨le_rfl,r.1⟩
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro x hx
    change x∈X∪Y at hx
    change fOp ρ 0 x∈X∪Y
    simp only [X,Y,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with ((rfl|rfl)|rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inr ((fOp_zero_eq_self_iff_dvd p).2 ⟨u/ρ,(fOp_zero ρ u)⟩))
    · exact Or.inr ((fOp_zero_eq_self_iff_dvd p).2 div)
  obtain ⟨h,_,cross,below,side⟩ := down X Y xlt yy cl
  have au : a∈Y := by simp [Y]
  exact ⟨h a,cross u (by simp [X]) a au,below a au,
    side a au (rel2_le_rel1 r.2)⟩

/-- Any globally first proper pair must lie at or beyond twice its row-one
component root. This is a transfer argument, not a numerical survey. -/
theorem firstPair_needs_long_component {ρ x y : O} (p : 0<ρ) (r : ProperPair ρ x y)
    (first : ∀ a b,b<y → ¬ProperPair ρ a b) :
    rel1 ρ (relRoot ρ y) (relRoot ρ y+relRoot ρ y) := by
  let d := relRoot ρ y
  have m := relRoot_minimal (b:=y) p
  have dh := relRoot_reaches ρ y
  have dx : d≤x := relRoot_le (rel2_le_rel1 r.2)
  have dx' : d<x := dx.lt_of_ne (fun e=>r.1.ne (rel2_eq_of_min1 p (e ▸ m) r.2))
  have dy : d<y := dx'.trans r.1
  have dvd := proper_rel1_dvd p dy dh
  by_cases h : d+d≤y
  · exact relative_first_between le_self_add h dh
  · exfalso
    have ex := Ordinal.add_sub_cancel_of_le dx
    have ey := Ordinal.add_sub_cancel_of_le dy.le
    have px : 0<x-d := (add_lt_add_iff_left d).mp (by rw [add_zero,ex]; exact dx')
    have ht : x-d<y-d := (add_lt_add_iff_left d).mp (by rw [ex,ey]; exact r.1)
    have small : y-d<d := (add_lt_add_iff_left d).mp (by rw [ey]; exact lt_of_not_ge h)
    have q := (min1_shift p dvd m (y-d) (x-d) px).2.mp (by rw [ex,ey]; exact r.2)
    exact first _ _ (small.trans dy) ⟨ht,q⟩

/-- A first target inside a region of short components is impossible. -/
theorem no_pair_below_short_components {ρ L : O} (p : 0<ρ)
    (short : ∀ y<L, ¬rel1 ρ (relRoot ρ y) (relRoot ρ y+relRoot ρ y)) :
    ∀ x y,y<L → ¬ProperPair ρ x y := by
  intro x y
  induction y using WellFoundedLT.induction generalizing x with
  | ind y ih =>
    intro yL r
    exact short y yL (firstPair_needs_long_component p r
      (fun a b by' => ih b by' a (by'.trans yL)))

/-- Carlson 8.1 cut clauses and the one grid predecessor clause of 8.6.
These are inputs, not consequences of the arithmetic statement `d = λ`. -/
structure SmallBlocks (ρ d : O) : Prop where
  no_incoming : ∀ q a e : O, a≤d*q → 0<e → e<d → ¬rel2 ρ a (d*q+e)
  inside : ∀ q a b : O, 0<a → b≤d →
    (rel1 ρ (d*q+a) (d*q+b) ↔ rel1 ρ a b) ∧
    (rel2 ρ (d*q+a) (d*q+b) ↔ rel2 ρ a b)
  incoming_grid : ∀ q a : O, rel1 ρ a (d*q) → d∣a

theorem no_pair_at_finite_grid {ρ d : O} (p : 0<ρ) (d0 : 0<d)
    (B : SmallBlocks ρ d) (n : ℕ) {b : O} : ¬ProperPair ρ (d*(n:O)) b := by
  intro h
  cases n with
  | zero =>
    have h1 := strict_rel1_pos p h.1 (rel2_le_rel1 h.2)
    simpa using h1
  | succ n =>
    have cut : d*(n:O)<d*(Nat.succ n:O) := ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 (by simp)
    obtain ⟨z,zlo,zhi,zr⟩ := incoming_cofinal p h cut
    obtain ⟨q,rfl⟩ := B.incoming_grid _ _ zr
    have qhi : q<(n:O)+1 := by
      simpa using ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).1 zhi
    have qlo : (n:O)<q := ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).1 zlo
    exact (Order.add_one_le_of_lt qlo).not_gt qhi

theorem below_omega_grid_iff {d x : O} (d0 : 0<d) (h : d∣x) :
    x<d*ω ↔ ∃ n : ℕ,x=d*(n:O) := by
  obtain ⟨q,rfl⟩ := h
  rw [(Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt,Ordinal.lt_omega0]
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨n,rfl⟩
  · rintro ⟨n,e⟩
    exact ⟨n,(Ordinal.isNormal_mul_right d0).strictMono.injective e⟩

/-- Under the small-interval laws, there is no proper pair anywhere below
the proposed first target. No full tracking-chain assignment enters. -/
theorem no_pair_below_firstTarget {ρ d : O} (p : 0<ρ) (d0 : 0<d)
    (B : SmallBlocks ρ d) (lo : ∀ a b,b<d → ¬ProperPair ρ a b) :
    ∀ a b,b<d*(ω+1) → ¬ProperPair ρ a b := by
  intro a b hb r
  let q := b/d
  let e := b%d
  have eq : d*q+e=b := Ordinal.div_add_mod b d
  have ed : e<d := Ordinal.mod_lt _ d0.ne'
  by_cases e0 : e=0
  · have dq : d*q=b := by simpa [e0] using eq
    have ag := B.incoming_grid q a (dq.symm ▸ rel2_le_rel1 r.2)
    have qle : q≤ω := Order.lt_add_one_iff.mp (((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).1 (dq ▸ hb))
    have alt : a<d*ω := r.1.trans_le (dq ▸ mul_le_mul_right qle d)
    obtain ⟨n,rfl⟩ := (below_omega_grid_iff d0 ag).1 alt
    exact no_pair_at_finite_grid p d0 B n r
  · by_cases a0 : a≤d*q
    · exact B.no_incoming q a e a0 (lt_of_le_of_ne zero_le (Ne.symm e0)) ed (eq.symm ▸ r.2)
    · have gt : d*q<a := lt_of_not_ge a0
      have eq' := Ordinal.add_sub_cancel_of_le gt.le
      have u0 : 0<a-d*q := (add_lt_add_iff_left (d*q)).1 (by rwa [add_zero,eq'])
      have ue : a-d*q<e := (add_lt_add_iff_left (d*q)).1 (by rw [eq',eq]; exact r.1)
      apply lo _ _ ed
      exact ⟨ue,(B.inside q (a-d*q) e u0 ed.le).2.mp (by rw [eq',eq]; exact r.2)⟩

/-- For a finite challenge across the first cut, a single earlier whole
block accommodates all moved points, preserving the protected parameters. -/
theorem firstPair_down {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (B : SmallBlocks ρ d)
    (lo : ∀ a b,b<d → ¬ProperPair ρ a b)
    (rail : ∀ n : ℕ, 0<n → rel1 ρ (d*(n:O)) (d*ω)) :
    Pull ρ (rel1 ρ) (rel2 ρ) (d*ω) (d*(ω+1))
      (fun y z=>rel1 ρ y (d*(ω+1)) → rel1 ρ z (d*ω)) := by
  classical
  let S := d*ω
  let T := d*(ω+1)
  have te : T=S+d := by simp [T,S,mul_add]
  have sd : ρ∣S := D.trans (dvd_mul_right _ _)
  have sT : S<T := te.symm ▸ lt_add_of_pos_right _ d0
  intro X Y hx hy cl
  obtain ⟨n,n0,top⟩ : ∃ n : ℕ,0<n ∧ ∀ x∈X,x<d*(n:O) := by
    by_cases ne : X.Nonempty
    · let z := X.max' ne
      have zS : z<S := hx _ (Finset.max'_mem _ _)
      have q : z/d<ω := (Ordinal.lt_mul_iff_div_lt d0.ne').1 zS
      obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 q
      have ze : z<d*(Nat.succ k:O) := (Ordinal.lt_mul_iff_div_lt d0.ne').2
        (by rw [ke]; simp)
      exact ⟨k+1,Nat.zero_lt_succ _,fun x h=>(Finset.le_max' _ _ h).trans_lt ze⟩
    · exact ⟨1,by decide,fun x hx=>False.elim (ne ⟨x,hx⟩)⟩
  let C := d*(n:O)
  have cd : ρ∣C := D.trans (dvd_mul_right _ _)
  have cS : C<S := ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 (Ordinal.lt_omega0.2 ⟨n,rfl⟩)
  have c1 : rel1 ρ C S := rail n n0
  have endC : C+d≤S := by
    rw [←mul_add_one]
    exact mul_le_mul_right ((Ordinal.lt_omega0.2 ⟨n+1,by simp⟩).le) _
  let f (z : O) := if z<S then z else C+(z-S)
  have fx (x : O) (xM : x∈X) : f x=x := if_pos (hx x xM)
  have fy (y : O) (yM : y∈Y) : f y=C+(y-S) := if_neg (hy y yM).1.not_gt
  have uy (y : O) (yM : y∈Y) : S+(y-S)=y := Ordinal.add_sub_cancel_of_le (hy y yM).1
  have wy (y : O) (yM : y∈Y) : y-S<d := by
    apply (add_lt_add_iff_left S).1
    rw [uy y yM,←te]
    exact (hy y yM).2
  have fc (y : O) (yM : y∈Y) : C≤f y := by rw [fy y yM]; exact le_self_add
  have fs (y : O) (yM : y∈Y) : f y<S := by
    rw [fy y yM]
    exact ((add_lt_add_iff_left C).2 (wy y yM)).trans_le endC
  have ff : ∀ z∈X∪Y, f z<T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · rw [fx z hz]; exact (hx z hz).trans sT
    · exact (fs z hz).trans sT
  have gg : ∀ z∈X∪Y, z<T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (hx z hz).trans sT
    · exact (hy z hz).2
  have lowSrc (z : O) (lt : z<S) (i : O) (ip : i<ρ) : fOp ρ i z<S :=
    relative_fOp_below_grid p sd ip lt
  have geo (z : O) (zM : z∈Y) (i : O) :
      fOp ρ i z=S+fOp ρ i (z-S) ∧ fOp ρ i (f z)=C+fOp ρ i (z-S) := by
    constructor
    · conv_lhs => rw [←uy z zM]
      exact relative_fOp_shift_grid p sd _ _
    · rw [fy z zM,relative_fOp_shift_grid p cd]
  have strict : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x mx y my h
    rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
    · rwa [fx x mx,fx y my]
    · rw [fx x mx]; exact (top x mx).trans_le (fc y my)
    · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans h.le))
    · rw [fy x mx,fy y my]
      apply (add_lt_add_iff_left C).2 ((add_lt_add_iff_left S).1 _)
      rwa [uy x mx,uy y my]
  have embed : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    refine ⟨strict,?_⟩
    intro x mx y my i ip
    rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
    · rw [fx x mx,fx y my]
    · rw [fx x mx]
      exact iff_of_false ((lowSrc x (hx x mx) i ip).trans_le (hy y my).1).ne
        ((relative_fOp_below_grid p cd ip (top x mx)).trans_le (fc y my)).ne
    · rw [fx y my,(geo x mx i).1,(geo x mx i).2]
      exact iff_of_false (((hx y my).trans_le le_self_add).ne.symm)
        (((top y my).trans_le le_self_add).ne.symm)
    · rw [(geo x mx i).1,(geo x mx i).2,fy y my]
      conv_lhs => rhs; rw [←uy y my]
      simp only [add_right_inj]
  have no2 := no_pair_below_firstTarget p d0 B lo
  refine ⟨f,⟨⟨cl,embed,?_⟩,fx⟩,?_,fs,?_⟩
  · intro x mx y my
    refine ⟨?_,?_⟩
    · intro r
      rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
      · rwa [fx x mx,fx y my]
      · rw [fx x mx]
        exact relative_first_between ((top x mx).le.trans (fc y my)) (fs y my).le
          (relative_first_between (hx x mx).le (hy y my).1 r)
      · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans (rel1_le r)))
      · by_cases e : x=S
        · have ex : f x=C := by rw [fy x mx,e,Ordinal.sub_self,add_zero]
          rw [ex]
          exact relative_first_between (fc y my) (fs y my).le c1
        · have ap : 0<x-S := (add_lt_add_iff_left S).1 (by rw [uy x mx,add_zero]; exact (hy x mx).1.lt_of_ne (Ne.symm e))
          have pair0 := (B.inside ω (x-S) (y-S) ap (wy y my).le).1.mp (by rwa [uy x mx,uy y my])
          rw [fy x mx,fy y my]
          exact (B.inside _ _ _ ap (wy y my).le).1.mpr pair0
    · intro r
      rcases (DotAnswerCoreWall.rel2_le r).lt_or_eq with h|rfl
      · exact (no2 x y (gg y my) ⟨h,r⟩).elim
      · exact rel2_refl _ _
  · intro x xm y ym
    exact (top x xm).trans_le (fc y ym)
  · intro y ym r
    have eq : y=S := by
      by_contra ne
      have ap : 0<y-S := (add_lt_add_iff_left S).1 (by rw [uy y ym,add_zero]; exact (hy y ym).1.lt_of_ne (Ne.symm ne))
      have rr := (B.inside ω (y-S) d ap (le_rfl : d≤d)).1
      exact M _ (wy y ym) (rr.mp (by rwa [uy y ym,←te]))
    rw [fy y ym,eq,Ordinal.sub_self,add_zero]
    exact c1

/-- The arithmetic lower bound and the explicit downward half leave
only the Carlson cofinal-up test at the proposed endpoints. -/
theorem firstPair_of_block_laws {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (B : SmallBlocks ρ d)
    (lo : ∀ a b,b<d → ¬ProperPair ρ a b)
    (rail : ∀ n : ℕ,0<n → rel1 ρ (d*(n:O)) (d*ω))
    (up : Up ρ (rel1 ρ) (rel2 ρ) (d*ω) (d*(ω+1))) :
    ProperPair ρ (d*ω) (d*(ω+1)) ∧
      ∀ a b, ProperPair ρ a b → d*(ω+1)≤b := by
  have lt : d*ω<d*(ω+1) := by rw [mul_add_one]; exact lt_add_of_pos_right _ d0
  refine ⟨⟨lt,rel2_spec.2 ⟨lt.le,up,firstPair_down p d0 D M B lo rail⟩⟩,?_⟩
  intro a b h
  exact le_of_not_gt (fun e=>no_pair_below_firstTarget p d0 B lo a b e h)

#print axioms firstPair_of_block_laws
#print axioms firstPair_down
#print axioms no_pair_below_firstTarget
#print axioms incoming_cofinal
#print axioms firstPair_needs_long_component
#print axioms firstPair_down
#print axioms no_pair_below_short_components
end LogicUnity.CrossRepo.DotRelativeFirstPair
