import LogicUnity.CrossRepo.O11Gain2Band

/-! Uniform lower bounds on families. A projection may depend on x, so
an ask may be opened at exactly the input where it will be evaluated. -/
namespace LogicUnity.CrossRepo.O11Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61 O6Gain2 O10Gain2
open scoped Ordinal
abbrev Fam (α : Type) := α → Prop
abbrev Rel (α : Type) := S → α → α → Prop
abbrev Law (α : Type) := O → Cost → Fam α → Prop
variable {α β : Type} {p q a : O} {T U : Cost} {P L : Fam α}

def Drop (r : Rel α) (q : O) (P L : Fam α) :=
  ∀ ⦃x⦄, q ≤ ht x → ∀ ⦃v⦄, P v → ∃ w, L w ∧ r x w v

def Part (r : Rel α) (R : Law α) (P : Fam α) (q : O) (U : Cost) :=
  ∃ L, R q U L ∧ Drop r q P L

structure Rule (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Law α
  join : ∀ {p T P}, Form p T → (∃ b ≤ p, ∃ U, Part r R P b U) →
    (∀ a, E a → p < a → ∀ z < T a, ∃ q < a, ∃ U, z < U a ∧ Part r R P q U) → R p T P

theorem Rule.up (A : Rule α) (t : Form p T) (d : A.R p T P) (l : p ≤ q) : A.R q T P := by
  have sub : Part A.r A.R P p T := by
    -- Instead of assuming weakening, keep the original threshold in the projection.
    exact ⟨P,d,fun _ _ _ v => ⟨_,v,A.refl ..⟩⟩
  exact A.join (t.up l) ⟨p,l,T,sub⟩ fun _ _ h _ z => ⟨p,l.trans_lt h,T,z,sub⟩

/- Normal maps send cofinal approximations to cofinal approximations. -/
theorem pre {f : O → O} (n : Order.IsNormal f) {z : O} (ha : 0 < a) (h : z < f a) :
    ∃ y < a, ∀ w, y < w → z < f w := by
  induction a using Ordinal.limitRecOn with
  | zero => exact False.elim (ha.false)
  | add_one i =>
    refine ⟨i,lt_add_one _,fun w hw => h.trans_le (n.monotone ?_)⟩
    rw [←succ_eq_add_one]; exact succ_le_of_lt hw
  | limit i li =>
    rw [n.apply_of_isSuccLimit li] at h
    obtain ⟨j,u⟩ := Ordinal.lt_iSup_iff.mp h
    exact ⟨_,j.2,fun _ v => u.trans (n.strictMono v)⟩

def pair (op : α → β → α) (G : Fam α) (P : Fam β) : Fam α :=
  fun w => ∃ g, G g ∧ ∃ v, P v ∧ w = op g v

def Lift (A : Rule α) (op : α → β → α) : Law β := fun p T P =>
  ∀ ⦃q V G⦄, p ≤ q → Form q V → A.R q V G → A.R q (bump V T) (pair op G P)

def liftRule (A : Rule α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : Rule β where
  r := r
  refl := re
  R := Lift A op
  join := by
    intro p T P t first co q V G pq f d
    have sub {b U} (h : Part r (Lift A op) P b U) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bump V U) := by
      obtain ⟨L,l,s⟩ := h
      refine ⟨_,l bc (f.up qc) (A.up f d qc),?_⟩
      rintro x hx _ ⟨g,hg,v,hv,rfl⟩
      obtain ⟨w,hw,le⟩ := s (bc.trans hx) hv
      exact ⟨_,⟨g,hg,w,hw,rfl⟩,mo le g⟩
    obtain ⟨b,bp,U,u⟩ := first
    refine A.join (f.push (t.up pq)) ⟨q,le_rfl,_,sub u (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz
    have pa := pq.trans_lt qa
    obtain ⟨y,hy,m⟩ := pre ((isNormal_add_right (V a)).comp (isNormal_opow one_lt_omega0))
      ((ep e).trans_le (t.low e pa)) hz
    obtain ⟨b,ba,W,l,s⟩ := co a e pa y hy
    exact ⟨_,max_lt ba qa,bump V W,m (W a) l,sub s (le_max_left ..) (le_max_right ..)⟩

def Cof (G : Fam F) (a : O) := ∀ y < a, ∃ g, G g ∧ ∃ x, y ≤ ht x ∧ ht (g x) < a

def Ground : Law F := fun p T G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → E a ∧ Hit a (T a)

private theorem hitJoin (e : E a) (ap0 : a ≤ p) (h : ∀ z < p, ∃ b, z < b ∧ Hit a b) : Hit a p := by
  by_cases top : ∃ b, p ≤ b ∧ Hit a b
  · obtain ⟨_,b,c⟩ := top; exact down c ap0 b
  have l {b} (u : Hit a b) : b < p := lt_of_not_ge fun v => top ⟨b,v,u⟩
  have ap : a < p := ap0.lt_of_ne fun eq => by
    subst p; exact top ⟨a,le_rfl,down ((rowOne_double_iff hQ (ep e)).mpr e) le_rfl le_self_add⟩
  apply rowOne_right_at_limit hQ le_rfl ap
  · intro z hz; obtain ⟨b,u,v⟩ := h z hz; exact ⟨b,l v,u⟩
  · intro z az hz; obtain ⟨_,u,v⟩ := h z hz; exact down v az u.le

def ground : Rule F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := Ground
  join := by
    rintro p T G t ⟨b,bp,U,L,d,s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w,hw,l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q U} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) Ground G q U) :
        E a ∧ Hit a (U a) := by
      obtain ⟨J,j,k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g,hg,x,hx,l⟩ := c _ (max_lt qa ya)
      obtain ⟨w,hw,m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_,hw,_,(le_max_right ..).trans hx,m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (U := U) ⟨L,d,s⟩).1
    refine ⟨e,hitJoin e (t.low e pa) ?_⟩
    intro z hz
    obtain ⟨q,qa,W,u,v⟩ := co a e pa z hz
    exact ⟨_,u,(close qa v).2⟩

def bodies : Rule B := liftRule ground (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

inductive Branch (x : S) : D → D → Prop
  | same (v) : Branch x v v
  | lim {v f n} : Branch x v (f n) → Branch x v (.lim f)
  | ask {v f} : Branch x v (f x) → Branch x v (.ask f)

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

def layers : ℕ → {A : Rule D // A.r = Branch}
  | 0 => ⟨liftRule bodies copy Branch (fun _ _ => .same _) through,rfl⟩
  | n+1 => ⟨liftRule (layers n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(layers n).2]; exact via h u),rfl⟩

abbrev dialogues (n : ℕ) := (layers n).1

theorem branch (n : ℕ) : (dialogues n).r = Branch := (layers n).2

#print axioms ground
#print axioms bodies
#print axioms layers
#print axioms liftRule
#print axioms Rule.up
#print axioms pre
#print axioms branch
end LogicUnity.CrossRepo.O11Gain2
