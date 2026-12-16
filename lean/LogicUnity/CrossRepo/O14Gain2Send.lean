import LogicUnity.CrossRepo.O14Gain2Rules

/-! Realizing absolute lower prices. One ω-train of self applications
advances exactly one epsilon band; longer trains iterate this operation. -/
namespace LogicUnity.CrossRepo.O14Gain2
open Ordinal Order O6Gain2 O10Gain2 O13Gain2
open O11Gain2 (Fam one Branch pre dyCof chain)
open O12Gain2 (run)
open scoped Ordinal
variable {p t i j : O} {u : D}

private theorem orbit {G : Fam F} (d : Base p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ Reflect (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n+1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest,ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0,d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest,ht] at hy
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g,hg,_,h.le,?_⟩
  simpa only [v,dy,Function.iterate_succ_apply'] using bound (2^n+1)

private theorem grove : Scheme ground forest := by
  refine ⟨fun l h => le_trans l h,?_,?_,?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3,ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest,ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change Base p (t+1) _
  constructor
  · rintro _ ⟨g,hg,_,rfl,rfl⟩ x hx; exact (orbit d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ Reflect b t := by
    obtain ⟨_,⟨g,hg,_,rfl,rfl⟩,x,hx,b⟩ := c _ (max_lt pa h)
    obtain ⟨l,r⟩ := orbit d hg ((le_max_left ..).trans hx)
    exact ⟨_,b,((le_max_right ..).trans hx).trans_lt l,r⟩
  rw [Reflect]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y,hy,m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b,ba,yb,r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b,k,m,r⟩ := co x l
  exact ⟨b,m,k,r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRank : bodies.R 0 Ω (one delta) := by
  change Lift ground (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonal grove r
  rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨g,hg,ground.refl ..⟩

private theorem stems : Scheme bodies body := by
  refine ⟨fun l h g => le_trans (l g) (h g),?_,?_,?_⟩
  · intro x g v n b; rw [body.eq_3,ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body,ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := rise ground (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body,ht]; exact Ordinal.le_iSup _ n) d
  apply bodies.project r
  rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨_,⟨g,hg,rfl⟩,bodies.refl _ _⟩

private theorem hanging (n : ℕ) : Scheme (stage n) hang := by
  constructor
  · rw [branch]; exact fun a b => chain a b
  · rw [branch]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [branch]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (stage n).R p (t+1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact rise bodies copy D.s (fun x b u k g => by rw [copy,ht]; exact Ordinal.le_iSup _ k) d
    | succ n => exact rise (stage n) request D.s (fun x g u k => by
        rw [branch,request]; exact .lim (n := k) (.same _)) d
  apply (stage n).project r
  rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; rw [hang]; exact ⟨_,⟨g,hg,rfl⟩,(stage n).refl ..⟩

abbrev Strong (t : O) (u : D) := ∀ n, (stage n).R 0 t (one u)

theorem start : Strong (band 0) .z := by
  rw [bandZero]; intro n
  cases n with
  | zero =>
    change Lift bodies copy _ _ _
    intro p v G _ r
    apply diagonal stems r
    rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨g,hg,fun b => by rw [copy]⟩
  | succ n =>
    change Lift (stage n) request _ _ _
    intro p v G _ r
    apply diagonal (hanging n) r
    rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; rw [branch,request]; exact ⟨g,hg,.ask (.same _)⟩

theorem runRank (d : Strong t u) : Base 0 t (one (run u)) := by
  have k : Base 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1,?_⟩
    intro a p c; rw [Reflect]
    exact ⟨(O11Gain2.kRank.2 p c).1,fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : Lift bodies copy 0 t (one u) := d 0
  have b : Lift ground (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRank
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply ground.project (ground.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_,⟨_,rfl,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,le_rfl⟩

theorem boost (d : Strong t u) (y : S) : Strong (O13Gain2.bill t t) (send u y) := by
  intro n
  have f : Lift (stage n) request 0 t (one u) := d (n+1)
  apply (stage n).project (f le_rfl (d n))
  rintro x _ _ rfl; rw [branch]; refine ⟨_,⟨_,rfl,_,rfl,rfl⟩,?_⟩
  induction y with
  | z => rw [send]; exact .ask (.same _)
  | s y ih => rw [send]; exact .lim (n := 0) ih
  | lim v ih => rw [send]; exact .lim (n := 0) (ih 0)

theorem extract {v : S} (l : i < ht v) (u : D) :
    ∃ y, i ≤ ht y ∧ ∀ x, Branch x (send u (.s y)) (send u v) := by
  induction v with
  | z => exact False.elim ((not_lt_of_ge zero_le) l)
  | s y => exact ⟨y,lt_add_one_iff.mp l,fun _ => .same _⟩
  | lim v ih =>
    rw [ht] at l; obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨y,b,r⟩ := ih j h
    exact ⟨y,b,fun x => by rw [send.eq_3]; exact .lim (n := j) (r x)⟩

/-- One more self-request raises a price by at least a pure power.
Even restricted to dyadic indices these prices exhaust the next band. -/
theorem tower (i : O) {z : O} (l : z < band (i+1)) :
    ∃ n : ℕ, z < (fun t => O13Gain2.bill t t)^[2^n] (band i) := by
  let f := fun t => O13Gain2.bill t t
  have inc : StrictMono (fun n : ℕ => f^[n] (band i)) := by
    apply strictMono_nat_of_lt_succ; intro n; rw [Function.iterate_succ_apply']
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  by_contra! b
  apply l.not_ge; rw [bandSucc]; apply nfp_le; intro n
  have m : (fun t : O => ω^t)^[n] (band i+1) ≤ f^[n+1] (band i) := by
    induction n with
    | zero => exact add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos _ omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  exact m.trans ((inc.monotone Nat.lt_two_pow_self).trans (b n))

private theorem pass {v : D} {f : ℕ → D} {w : ℕ → O}
    (h : ∀ n, Strong (w n) (f n)) (s : ∀ x n, Branch x (f n) v)
    (c : ∀ z < t, ∃ n, z < w n) : Strong t v := by
  intro k
  have sub (n) : Part (stage k).r (stage k).R (one v) 0 (w n) := by
    refine ⟨_,h n k,?_⟩; rintro x _ _ rfl; rw [branch]; exact ⟨_,rfl,s x n⟩
  refine (stage k).join ⟨0,le_rfl,_,sub 0⟩ ?_
  intro _ _ l z hz _; obtain ⟨n,r⟩ := c z hz; exact ⟨0,l,_,r,sub n⟩

theorem trainBand (y : S) (j : O) (d : Strong (band i) u)
    (step : ∀ {i u}, Strong (band i) u → Strong (band (i+ω^j)) (send u y)) (n : ℕ) :
    Strong (band (i+ω^j*(n:O))) (train u y n) := by
  induction n with
  | zero => simpa [train] using d
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,train,Function.iterate_succ_apply']; exact step ih

theorem sendRank (j : O) {v : S} (l : 1+j ≤ ht v) (d : Strong (band i) u) :
    Strong (band (i+ω^j)) (send u v) := by
  induction j using Ordinal.limitRecOn generalizing i u v with
  | zero =>
    rw [opow_zero]
    obtain ⟨y,_,b⟩ := extract (one_le_iff_pos.mp (by simpa using l)) u
    have h (n : ℕ) : Strong ((fun t => O13Gain2.bill t t)^[n] (band i)) (train u y n) := by
      induction n with
      | zero => exact d
      | succ n ih => rw [train,Function.iterate_succ_apply',Function.iterate_succ_apply']; exact boost ih y
    apply pass (fun n => h (2^n)) _ (fun _ => tower i)
    intro x n; apply chain _ (b x); rw [send]; exact .lim (n := n) (.same _)
  | add_one j ih =>
    rw [←add_assoc] at l; rw [opow_add_one]
    obtain ⟨y,k,b⟩ := extract ((lt_add_one _).trans_le l) u
    have h := trainBand y j d (fun a => ih k a)
    apply pass (fun n => h (2^n))
    · intro x n; apply chain _ (b x); rw [send]; exact .lim (n := n) (.same _)
    · intro z hz; exact dyCof (bandNormal.comp ((isNormal_add_right i).comp
        (isNormal_mul_right (opow_pos j omega0_pos)))) hz
  | limit j lj ih =>
    intro k
    have sub (a) (h : a < j) : Part (stage k).r (stage k).R (one (send u v)) 0 (band (i+ω^a)) :=
      ⟨_,ih a h ((add_le_add le_rfl h.le).trans l) d k,fun _ _ _ m => ⟨_,m,(stage k).refl ..⟩⟩
    refine (stage k).join ⟨0,le_rfl,_,sub 0 lj.pos⟩ ?_
    intro _ _ p z hz _
    obtain ⟨a,h,m⟩ := pre (bandNormal.comp ((isNormal_add_right i).comp
      (isNormal_opow one_lt_omega0))) lj.pos hz
    exact ⟨0,p,_,m _ (lt_add_one a),sub _ (lj.add_one_lt h)⟩

#print axioms boost
#print axioms tower
#print axioms start
#print axioms runRank
#print axioms extract
#print axioms trainBand
#print axioms sendRank
end LogicUnity.CrossRepo.O14Gain2
