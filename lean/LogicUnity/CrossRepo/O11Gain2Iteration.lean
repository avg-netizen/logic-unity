import LogicUnity.CrossRepo.O11Gain2Rules

/-! A uniform ω-power iteration lemma for all three levels. -/
namespace LogicUnity.CrossRepo.O11Gain2
open Ordinal Order O6Gain2 O10Gain2
open scoped Ordinal
variable {α β : Type} {p i : O} {T U : Cost} {P : Fam α} {L : Fam β}

theorem Rule.project (A : Rule α) (t : Form p T) (d : A.R p T P) {Q}
    (l : Drop A.r p Q P) : A.R p T Q :=
  A.join t ⟨p,le_rfl,T,P,d,l⟩ fun _ _ h _ z => ⟨p,h,T,z,P,d,l⟩

theorem dyCof {f : O → O} (n : Order.IsNormal f) {z : O} (h : z < f ω) :
    ∃ j : ℕ, z < f ((2^j : ℕ) : O) := by
  obtain ⟨y,b,l⟩ := pre n omega0_pos h
  obtain ⟨k,rfl⟩ := lt_omega0.mp b
  exact ⟨k,l _ (Nat.cast_lt.mpr Nat.lt_two_pow_self)⟩

theorem roll (A : Rule α) (op : α → β → α) (t : Form p T) (d : A.R p T P)
    (u : ∀ a, 0 < U a)
    (step : ∀ {V G}, Form p V → A.R p V G →
      Form p (fun a => V a + U a) ∧ A.R p (fun a => V a + U a) (pair op G L))
    {Q W} (w : Form p W) (eq : ∀ a, W a = T a + U a * ω)
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p W Q := by
  let C (j : ℕ) : Cost := fun a => T a + U a * (j:O)
  have aux (j : ℕ) : ∃ H, Form p (C j) ∧ A.R p (C j) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero =>
      have z : C 0 = T := by funext; simp [C]
      rw [z]; exact ⟨P,t,d,fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H,f,r,h⟩ := ih
      have e : C (j+1) = fun a => C j a + U a := by funext; simp [C,mul_add,add_assoc]
      rw [e]
      refine ⟨_,(step f r).1,(step f r).2,fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_,h g hg b hb,b,hb,rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (C (2^n)) := by
    obtain ⟨H,_,r,h⟩ := aux (2^n)
    refine ⟨H,r,fun x hx v hv => ?_⟩
    obtain ⟨g,hg,b,hb,l⟩ := sel hx hv n
    exact ⟨_,h g hg b hb,l⟩
  refine A.join w ⟨p,le_rfl,_,sub 0⟩ ?_
  intro a _ pa z hz
  rw [eq] at hz
  obtain ⟨j,h⟩ := dyCof ((isNormal_add_right (T a)).comp (isNormal_mul_right (u a))) hz
  exact ⟨p,pa,C (2^j),h,sub j⟩

theorem rise (A : Rule α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (t : Form p T) (d : Lift A op p T L) :
    Lift A op p (shift T 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q V G pq f r
  have u := t.up pq
  refine roll A op (U := fun a => ω ^ T a) (L := L) f r (fun _ => opow_pos _ omega0_pos)
    (fun j h => ⟨j.push u,d pq j h⟩) (f.push (u.shifted (fun _ e _ => big e)))
    (fun _ => by simp only [bump,shift,opow_add_one]) ?_
  rintro x _ _ ⟨g,hg,_,⟨b,hb,rfl⟩,rfl⟩ n
  exact ⟨g,hg,b,hb,sel ..⟩

structure Scheme (A : Rule α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p T P}, Form p T → A.R p T P → A.R p (shift T 1) (pair op P (· = .z))

def above (i : O) : Fam S := fun x => i ≤ ht x

private theorem old {p i} (t : Form p T) (l : i ≤ p) : Form p (shift T (ω ^ i)) :=
  t.shifted fun _ e h => pow e (l.trans_lt h)

theorem nodes {A : Rule α} {op : α → S → α} (m : Scheme A op) (l : i ≤ p)
    (t : Form p T) (d : A.R p T P) : A.R p (shift T (ω ^ i)) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P T with
  | zero =>
    rw [opow_zero]
    apply A.project (t.shifted fun _ e _ => big e) (m.zero t d)
    rintro x _ _ ⟨g,hg,y,_,rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_,⟨g,hg,.z,rfl,rfl⟩,h y⟩
  | add_one i ih =>
    have j := (lt_add_one i).le.trans l
    refine roll A op (U := fun _ => ω ^ i) (L := above i) t d (fun _ => opow_pos _ omega0_pos)
      (fun f r => ⟨old f j,ih j f r⟩) (old t l) (fun _ => by rw [shift,opow_add_one]) ?_
    rintro x _ _ ⟨g,hg,y,hy,rfl⟩ n
    refine ⟨g,hg,?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y =>
      rw [ht,←succ_eq_add_one] at k
      exact ⟨y,lt_succ_iff.mp k,m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b,bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w,hw,r⟩ := hv b bh
      exact ⟨w,hw,m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (shift T (ω ^ j)) := by
      refine ⟨_,ih j u (u.le.trans l) t d,?_⟩
      rintro x _ _ ⟨g,hg,y,hy,rfl⟩
      exact ⟨_,⟨g,hg,y,u.le.trans hy,rfl⟩,A.refl ..⟩
    refine A.join (old t l) ⟨p,le_rfl,_,sub 0 li.pos⟩ ?_
    intro a _ pa z hz
    obtain ⟨y,hy,b⟩ := pre ((isNormal_add_right (T a)).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p,pa,shift T (ω ^ (y+1)),b (y+1) (lt_add_one y),sub _ (li.add_one_lt hy)⟩

theorem diagonal {A : Rule α} {op : α → S → α} (m : Scheme A op) (t : Form p T)
    (d : A.R p T P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bump T id) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (shift T (ω ^ i)) := by
    refine ⟨_,nodes m le_rfl (t.up l) (A.up t d l),fun x hx v hv => ?_⟩
    obtain ⟨g,hg,u⟩ := s (l.trans hx) hv
    exact ⟨_,⟨g,hg,x,hx,rfl⟩,u⟩
  refine A.join (t.push (anchor p)) ⟨p,le_rfl,_,sub p le_rfl⟩ ?_
  intro a e pa z hz
  obtain ⟨y,hy,b⟩ := pre ((isNormal_add_right (T a)).comp (isNormal_opow one_lt_omega0)) (ep e) hz
  have ya := plus e hy (big e)
  exact ⟨_,max_lt pa ya,shift T (ω ^ max p (y+1)),b _ ((lt_add_one y).trans_le (le_max_right ..)),
    sub _ (le_max_left ..)⟩

theorem orbit {G : Fam F} (d : Ground p T G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ E (ht (forest g .z x)) ∧ Hit (ht (forest g .z x)) (T (ht (forest g .z x))) := by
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

theorem grove : Scheme ground forest := by
  refine ⟨fun l h => le_trans l h,?_,?_,?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3,ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest,ht]; exact Ordinal.le_iSup _ n
  intro p T G t d
  change Ground p (shift T 1) _
  constructor
  · rintro _ ⟨g,hg,_,rfl,rfl⟩ x hx; exact (orbit d hg hx).1
  intro a pa c
  have co (u) (h : u < a) : ∃ b < a, u < b ∧ E b ∧ p < b ∧ Hit b (T b) := by
    obtain ⟨_,⟨g,hg,_,rfl,rfl⟩,x,hx,b⟩ := c _ (max_lt pa h)
    have px := (le_max_left ..).trans hx
    obtain ⟨l,e,r⟩ := orbit d hg px
    exact ⟨_,b,((le_max_right ..).trans hx).trans_lt l,e,px.trans_lt l,r⟩
  have e : E a := by
    refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y,hy,m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b,ba,yb,e,_⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq e).le
  exact ⟨e,t.step e pa co⟩

def one (v : α) : Fam α := (· = v)

theorem deltaRank : bodies.R 0 id (one delta) := by
  change Lift ground (fun g (b : B) => b g) _ _ _
  intro p V G _ f r
  apply diagonal grove f r
  rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨g,hg,ground.refl ..⟩

theorem stems : Scheme bodies body := by
  refine ⟨fun l h g => le_trans (l g) (h g),?_,?_,?_⟩
  · intro x g v n b; rw [body.eq_3,ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body,ht]; exact Ordinal.le_iSup _ n
  intro p T P f d
  have r := rise ground (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body,ht]; exact Ordinal.le_iSup _ n) f d
  exact bodies.project (f.shifted (fun _ e _ => big e)) r (by
    rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨_,⟨g,hg,rfl⟩,bodies.refl _ _⟩)

theorem chain {x u v w} (a : Branch x u v) (b : Branch x v w) : Branch x u w := by
  induction b with
  | same => exact a
  | lim _ ih => exact .lim ih
  | ask _ ih => exact .ask ih

theorem hanging (n : ℕ) : Scheme (dialogues n) hang := by
  constructor
  · rw [branch]; exact fun a b => chain a b
  · rw [branch]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [branch]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p T P f d
  have r : (dialogues n).R p (shift T 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero =>
      exact rise bodies copy D.s (fun x b u k g => by rw [copy,ht]; exact Ordinal.le_iSup _ k) f d
    | succ n =>
      exact rise (dialogues n) request D.s (fun x g u k => by
        rw [branch,request]; exact .lim (n := k) (.same _)) f d
  apply (dialogues n).project (f.shifted (fun _ e _ => big e)) r
  rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; rw [hang]; exact ⟨_,⟨g,hg,rfl⟩,(dialogues n).refl ..⟩

theorem origin (n : ℕ) : (dialogues n).R 0 id (one D.z) := by
  cases n with
  | zero =>
    change Lift bodies copy _ _ _
    intro p V G _ f r
    apply diagonal stems f r
    rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; exact ⟨g,hg,fun b => by rw [copy]⟩
  | succ n =>
    change Lift (dialogues n) request _ _ _
    intro p V G _ f r
    apply diagonal (hanging n) f r
    rintro x _ _ ⟨g,hg,_,rfl,rfl⟩; rw [branch,request]; exact ⟨g,hg,.ask (.same _)⟩

#print axioms orbit
#print axioms grove
#print axioms deltaRank
#print axioms stems
#print axioms chain
#print axioms hanging
#print axioms origin
#print axioms Rule.project
#print axioms dyCof
#print axioms roll
#print axioms rise
#print axioms nodes
#print axioms diagonal
end LogicUnity.CrossRepo.O11Gain2
