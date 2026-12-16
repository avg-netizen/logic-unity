import LogicUnity.CrossRepo.O14Gain2Hull

/-! Lower semantics dual to O13 caps. Each test only needs projections
cofinal on supported prices. Families allow a different witness at each input. -/
namespace LogicUnity.CrossRepo.O14Gain2
open Ordinal Order O6Gain2 O10Gain2 O13Gain2
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open scoped Ordinal
variable {α β : Type} {p q t w i : O} {P : Fam α} {L : Fam β}

abbrev Check (α : Type) := O → O → Fam α → Prop

def Part (r : Rel α) (R : Check α) (P : Fam α) (q w : O) :=
  ∃ L, R q w L ∧ Drop r q P L

structure Test (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, Part r R P b w) →
    (∀ a, E a → p < a → ∀ z < t, Hull a z → ∃ q < a, ∃ w, z < w ∧ Part r R P q w) → R p t P

theorem Test.project (A : Test α) (d : A.R p t P) {Q} (l : Drop A.r p Q P) : A.R p t Q :=
  A.join ⟨p,le_rfl,t,P,d,l⟩ fun _ _ h _ z _ => ⟨p,h,t,z,P,d,l⟩

theorem Test.weaken (A : Test α) (d : A.R p t P) (h : p ≤ q) (k : w ≤ t) : A.R q w P := by
  have u : Part A.r A.R P p t := ⟨P,d,fun _ _ _ v => ⟨_,v,A.refl ..⟩⟩
  exact A.join ⟨p,h,t,u⟩ fun _ _ l _ z _ => ⟨p,h.trans_lt l,t,z.trans_le k,u⟩

def Lift (A : Test α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promote (A : Test α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : Test β where
  r := r
  refl := re
  R := Lift A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part r (Lift A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L,l,s⟩ := h
      refine ⟨_,l bc (A.weaken d qc le_rfl),?_⟩
      rintro x hx _ ⟨g,hg,y,hy,rfl⟩
      obtain ⟨u,hu,le⟩ := s (bc.trans hx) hy
      exact ⟨_,⟨g,hg,u,hu,rfl⟩,mo le g⟩
    obtain ⟨b,bp,u,h⟩ := first
    refine A.join ⟨q,le_rfl,_,sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl|k
    · exact ⟨q,qa,_,hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y,l,f,m⟩ := interpolate e c k v hz
    obtain ⟨b,ba,w,j,s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_,max_lt ba qa,bill v w,m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))),sub s (le_max_left ..) (le_max_right ..)⟩

def Base : Check F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → Reflect a t

def ground : Test F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := Base
  join := by
    rintro p t G ⟨b,bp,u,L,d,s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w,hw,l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) Base G q w) :
        Reflect a w := by
      obtain ⟨J,j,k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g,hg,x,hx,l⟩ := c _ (max_lt qa ya)
      obtain ⟨w,hw,m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_,hw,_,(le_max_right ..).trans hx,m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L,d,s⟩).e
    rw [Reflect]; refine ⟨e,?_⟩
    intro z hz f y l
    obtain ⟨q,qa,w,j,v⟩ := co a e pa z hz f
    obtain ⟨b,h,k,r⟩ := (close qa v).sub j f l
    exact ⟨b,h,k,r⟩

def bodies : Test B := promote ground (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem through {x v w} (h : Branch x v w) (b : B) : bodies.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy,ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem via {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

def layers : ℕ → {A : Test D // A.r = Branch}
  | 0 => ⟨promote bodies copy Branch (fun _ _ => .same _) through,rfl⟩
  | n+1 => ⟨promote (layers n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(layers n).2]; exact via h u),rfl⟩

abbrev stage (n : ℕ) := (layers n).1

theorem branch (n : ℕ) : (stage n).r = Branch := (layers n).2

theorem roll (A : Test α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v+w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t+w*ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t+w*(j:O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero,mul_zero,add_zero]; exact ⟨P,d,fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H,r,h⟩ := ih
      rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
      refine ⟨_,step r,fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_,h g hg b hb,b,hb,rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (t+w*((2^n:ℕ):O)) := by
    obtain ⟨H,r,h⟩ := aux (2^n)
    refine ⟨H,r,fun x hx v hv => ?_⟩
    obtain ⟨g,hg,b,hb,l⟩ := sel hx hv n
    exact ⟨_,h g hg b hb,l⟩
  refine A.join ⟨p,le_rfl,_,sub 0⟩ ?_
  intro a _ pa z hz _
  obtain ⟨j,h⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p,pa,_,h,sub j⟩

theorem rise (A : Test α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (d : Lift A op p t L) : Lift A op p (t+1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [O13Gain2.bill,opow_add_one]
  refine roll A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g,hg,_,⟨b,hb,rfl⟩,rfl⟩ n
  exact ⟨g,hg,b,hb,sel ..⟩

structure Scheme (A : Test α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p t P}, A.R p t P → A.R p (t+1) (pair op P (· = .z))

theorem nodes {A : Test α} {op : α → S → α} (m : Scheme A op) (i : O)
    (d : A.R p t P) : A.R p (t+ω^i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]; apply A.project (m.zero d)
    rintro x _ _ ⟨g,hg,y,_,rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_,⟨g,hg,.z,rfl,rfl⟩,h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine roll A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g,hg,y,hy,rfl⟩ n
    refine ⟨g,hg,?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y,lt_add_one_iff.mp k,m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b,bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w,hw,r⟩ := hv b bh
      exact ⟨w,hw,m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (t+ω^j) := by
      refine ⟨_,ih j u d,?_⟩
      rintro x _ _ ⟨g,hg,y,hy,rfl⟩
      exact ⟨_,⟨g,hg,y,u.le.trans hy,rfl⟩,A.refl ..⟩
    refine A.join ⟨p,le_rfl,_,sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y,hy,b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p,pa,_,b (y+1) (lt_add_one y),sub _ (li.add_one_lt hy)⟩

theorem diagonal {A : Test α} {op : α → S → α} (m : Scheme A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (t+ω^i) := by
    refine ⟨_,nodes m i (A.weaken d l le_rfl),fun x hx v hv => ?_⟩
    obtain ⟨g,hg,u⟩ := s (l.trans hx) hv
    exact ⟨_,⟨g,hg,x,hx,rfl⟩,u⟩
  refine A.join ⟨p,le_rfl,_,sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y,hy,f,b⟩ := interpolate e c (omega_pos 1) t hz
  have ya := plus e (oldHull e f hy) (big e)
  exact ⟨_,max_lt pa ya,_,b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))),sub _ (le_max_left ..)⟩

#print axioms Test.project
#print axioms Test.weaken
#print axioms promote
#print axioms ground
#print axioms bodies
#print axioms layers
#print axioms branch
#print axioms roll
#print axioms rise
#print axioms nodes
#print axioms diagonal
end LogicUnity.CrossRepo.O14Gain2
