import LogicUnity.CrossRepo.RoadCrossRootDigitsSum
import LogicUnity.CrossRepo.RoadCrossRootAssemblyDomain
import LogicUnity.CrossRepo.RoadCrossRootWalkNameQ
/-!
# Terms below epsilon indexed by omega to the omega, with their arithmetic
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- `pw e r` is ω^e + r, `ep f r` is ε_f + r. -/
inductive Tm
  | z
  | pw (e r : Tm)
  | ep (f : NONote) (r : Tm)
  deriving DecidableEq

namespace Tm

noncomputable def val : Tm → O
  | z => 0
  | pw e r => ω^val e + val r
  | ep f r => ε_ f.repr + val r

def Nf : Tm → Prop
  | z => True
  | pw e r => Nf e ∧ Nf r ∧ val r < ω^(val e+1) ∧ (ω:O)^val e ≠ val e
  | ep f r => Nf r ∧ val r < ω^(ε_ f.repr+1)

def sz : Tm → ℕ
  | z => 0
  | pw e r => sz e + sz r + 1
  | ep _ r => sz r + 1

/-- ω^e + r, with an epsilon exponent kept as an atom. -/
def cons : Tm → Tm → Tm
  | ep f z, r => ep f r
  | e, r => pw e r

def split : Tm → Option (Tm × Tm)
  | z => none
  | pw e r => some (e,r)
  | ep f r => some (ep f z,r)

theorem eps_fix (a : O) : (ω:O)^(ε_ a) = ε_ a := omega0_opow_epsilon a

theorem val_eq_zero {t : Tm} (h : val t = 0) : t = z := by
  cases t with
  | z => rfl
  | pw e r => exact absurd h (((opow_pos _ omega0_pos).trans_le le_self_add).ne')
  | ep f r => exact absurd h (((epsilon_pos _).trans_le le_self_add).ne')

theorem val_cons (e r : Tm) : val (cons e r) = ω^val e + val r := by
  unfold cons
  split
  · simp [val]
  · rfl

/-- Values that are epsilon numbers are atoms. -/
theorem eps_form {e : Tm} (h : Nf e) (x : (ω:O)^val e = val e) : ∃ f, e = ep f z := by
  have key : ∀ {a s : O}, val e = ω^a+s → s < ω^(a+1) → val e = a ∧ s = 0 := by
    intro a s q l
    have up : val e < ω^(a+1) := by
      rw [q]
      exact isPrincipal_add_omega0_opow _
        ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l
    rw [←x] at up
    have le := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp up)
    have ge : a ≤ val e := (right_le_opow a one_lt_omega0).trans (q ▸ le_self_add)
    have eq := le_antisymm le ge
    refine ⟨eq,?_⟩
    have w : ω^a+s = ω^a+0 := by rw [←q,add_zero,←eq,x]
    exact add_left_cancel w
  cases e with
  | z => simp [val] at x
  | pw e r =>
    obtain ⟨a,b⟩ := key (a:=val e) (s:=val r) rfl h.2.2.1
    exact absurd (by rw [a] at x; exact x) h.2.2.2
  | ep f r =>
    obtain ⟨_,b⟩ := key (a:=ε_ f.repr) (s:=val r) (by rw [eps_fix]; rfl) h.2
    exact ⟨f,by rw [val_eq_zero b]⟩

theorem nf_cons {e r : Tm} (h : Nf e) (k : Nf r) (l : val r < ω^(val e+1)) : Nf (cons e r) := by
  by_cases x : (ω:O)^val e = val e
  · obtain ⟨f,rfl⟩ := eps_form h x
    exact ⟨k,by simpa [val] using l⟩
  · have c : cons e r = pw e r := by
      unfold cons
      split
      · exact absurd (by simp [val]) x
      · rfl
    rw [c]; exact ⟨h,k,l,x⟩

theorem nf_split {t e r : Tm} (h : Nf t) (s : split t = some (e,r)) :
    t = cons e r ∧ Nf e ∧ Nf r ∧ val r < ω^(val e+1) := by
  cases t with
  | z => cases s
  | pw a b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj s)
    refine ⟨?_,h.1,h.2.1,h.2.2.1⟩
    unfold cons
    split
    · exact absurd (by simp [val]) h.2.2.2
    · rfl
  | ep f b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj s)
    exact ⟨rfl,⟨trivial,opow_pos _ omega0_pos⟩,h.1,by simpa [val] using h.2⟩

theorem split_none {t : Tm} (s : split t = none) : t = z := by cases t <;> simp_all [split]

theorem head_le {e : Tm} (r : Tm) : ω^val e ≤ val (cons e r) := by rw [val_cons]; exact le_self_add

theorem head_lt {e r : Tm} (l : val r < ω^(val e+1)) : val (cons e r) < ω^(val e+1) := by
  rw [val_cons]
  exact isPrincipal_add_omega0_opow _
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l

/-! ## Comparison -/

def vsEps : Tm → NONote → Ordering
  | z,_ => .lt
  | pw e _,f => vsEps e f
  | ep g r,f => if g < f then .lt else if f < g then .gt else if r = z then .eq else .gt

def cmp : Tm → Tm → Ordering
  | z,z => .eq
  | z,_ => .lt
  | _,z => .gt
  | pw e r,pw e' r' => (cmp e e').then (cmp r r')
  | pw e _,ep f _ => vsEps e f
  | ep f _,pw e _ => (vsEps e f).swap
  | ep f r,ep g s => if f < g then .lt else if g < f then .gt else cmp r s

theorem eps_lt {f g : NONote} : (ε_ f.repr : O) < ε_ g.repr ↔ f < g :=
  base_step.normal.strictMono.lt_iff_lt

theorem lt_by_head {a b s t : O} (h : a < b) (l : s < ω^(a+1)) : ω^a+s < ω^b+t := by
  refine lt_of_lt_of_le ?_ le_self_add
  refine lt_of_lt_of_le (isPrincipal_add_omega0_opow _
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l) ?_
  exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)

theorem vsEps_spec : ∀ {t : Tm} (f : NONote), Nf t → (vsEps t f).Compares (val t) (ε_ f.repr)
  | z,f,_ => epsilon_pos _
  | pw e r,f,h => by
    have ih := vsEps_spec f h.1
    show (vsEps e f).Compares _ _
    cases q : vsEps e f with
    | lt =>
      rw [q] at ih
      have w := lt_by_head (t:=0) (show val e < ε_ f.repr from ih) h.2.2.1
      rwa [eps_fix,add_zero] at w
    | eq =>
      rw [q] at ih
      have w : val e = ε_ f.repr := ih
      exact absurd (by rw [w,eps_fix]) h.2.2.2
    | gt =>
      rw [q] at ih
      exact (show ε_ f.repr < val e from ih).trans_le
        ((right_le_opow _ one_lt_omega0).trans le_self_add)
  | ep g r,f,h => by
    unfold vsEps
    split_ifs with a b c
    · have w := lt_by_head (t:=0) (eps_lt.mpr a) h.2
      rwa [eps_fix,eps_fix,add_zero] at w
    · exact (eps_lt.mpr b).trans_le le_self_add
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      show val _ = _
      rw [c]; simp [val]
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      show ε_ _ < ε_ _ + val r
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr fun e => c (val_eq_zero e))

theorem cmp_spec : ∀ {a b : Tm}, Nf a → Nf b → (cmp a b).Compares (val a) (val b)
  | z,z,_,_ => rfl
  | z,pw e r,_,_ => (opow_pos _ omega0_pos).trans_le le_self_add
  | z,ep f r,_,_ => (epsilon_pos _).trans_le le_self_add
  | pw e r,z,_,_ => (opow_pos _ omega0_pos).trans_le le_self_add
  | ep f r,z,_,_ => (epsilon_pos _).trans_le le_self_add
  | pw e r,pw e' r',h,k => by
    have p := cmp_spec h.1 k.1
    have q := cmp_spec h.2.1 k.2.1
    show ((cmp e e').then (cmp r r')).Compares _ _
    cases c : cmp e e' with
    | lt => rw [c] at p; exact lt_by_head p h.2.2.1
    | gt => rw [c] at p; exact lt_by_head p k.2.2.1
    | eq =>
      rw [c] at p
      have p : val e = val e' := p
      show (cmp r r').Compares (ω^val e+val r) (ω^val e'+val r')
      rw [p]
      cases d : cmp r r' <;> rw [d] at q
      · exact add_lt_add_right (show val r < val r' from q) _
      · exact congrArg _ (show val r = val r' from q)
      · exact add_lt_add_right (show val r' < val r from q) _
  | pw e r,ep f s,h,k => by
    have p := vsEps_spec f h.1
    show (vsEps e f).Compares _ _
    cases c : vsEps e f with
    | lt =>
      rw [c] at p
      have w := lt_by_head (t:=val s) p h.2.2.1
      rwa [eps_fix] at w
    | eq =>
      rw [c] at p
      have w : val e = ε_ f.repr := p
      exact absurd (by rw [w,eps_fix]) h.2.2.2
    | gt =>
      rw [c] at p
      have w := lt_by_head (t:=val r) p k.2
      rwa [eps_fix] at w
  | ep f s,pw e r,h,k => by
    have p := vsEps_spec f k.1
    show (vsEps e f).swap.Compares _ _
    cases c : vsEps e f with
    | lt =>
      rw [c] at p
      have w := lt_by_head (t:=val s) p k.2.2.1
      rwa [eps_fix] at w
    | eq =>
      rw [c] at p
      have w : val e = ε_ f.repr := p
      exact absurd (by rw [w,eps_fix]) k.2.2.2
    | gt =>
      rw [c] at p
      have w := lt_by_head (t:=val r) p h.2
      rwa [eps_fix] at w
  | ep f r,ep g s,h,k => by
    have q := cmp_spec h.1 k.1
    unfold cmp
    split_ifs with a b
    · have w := lt_by_head (t:=val s) (eps_lt.mpr a) h.2
      rwa [eps_fix,eps_fix] at w
    · have w := lt_by_head (t:=val r) (eps_lt.mpr b) k.2
      rwa [eps_fix,eps_fix] at w
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      cases d : cmp r s <;> rw [d] at q
      · exact add_lt_add_right (show val r < val s from q) _
      · show ε_ _ + val r = ε_ _ + val s
        exact congrArg _ (show val r = val s from q)
      · exact add_lt_add_right (show val s < val r from q) _

theorem cmp_lt {a b : Tm} (h : Nf a) (k : Nf b) : cmp a b = .lt ↔ val a < val b :=
  (cmp_spec h k).eq_lt
theorem cmp_eq {a b : Tm} (h : Nf a) (k : Nf b) : cmp a b = .eq ↔ val a = val b :=
  (cmp_spec h k).eq_eq

/-- Normal terms with the same value are the same term. -/
theorem val_inj : ∀ {a b : Tm}, Nf a → Nf b → val a = val b → a = b := by
  have hd : ∀ {x y s t : O}, s < ω^(x+1) → t < ω^(y+1) → ω^x+s = ω^y+t → x = y ∧ s = t := by
    intro x y s t p q e
    have eq : x = y := by
      rcases lt_trichotomy x y with l|l|l
      · exact absurd e (lt_by_head l p).ne
      · exact l
      · exact absurd e (lt_by_head l q).ne'
    subst eq
    exact ⟨rfl,add_left_cancel e⟩
  intro a
  induction a with
  | z => intro b _ _ e; exact (val_eq_zero e.symm).symm
  | pw e r ih jh =>
    intro b h k q
    cases b with
    | z => exact absurd (val_eq_zero q) (by simp)
    | pw e' r' =>
      obtain ⟨x,y⟩ := hd h.2.2.1 k.2.2.1 q
      rw [ih h.1 k.1 x,jh h.2.1 k.2.1 y]
    | ep f s =>
      obtain ⟨x,_⟩ := hd h.2.2.1 k.2 (by rw [eps_fix]; exact q)
      exact absurd (by rw [x,eps_fix]) h.2.2.2
  | ep f r ih =>
    intro b h k q
    cases b with
    | z => exact absurd (val_eq_zero q) (by simp)
    | pw e' r' =>
      obtain ⟨x,_⟩ := hd h.2 k.2.2.1 (by rw [eps_fix]; exact q)
      exact absurd (by rw [←x,eps_fix]) k.2.2.2
    | ep g s =>
      obtain ⟨x,y⟩ := hd h.2 k.2 (by rw [eps_fix,eps_fix]; exact q)
      have : f = g := le_antisymm (not_lt.mp fun l => (eps_lt.mpr l).ne' x)
        (not_lt.mp fun l => (eps_lt.mpr l).ne x)
      rw [this,ih h.1 k.1 y]

/-! ## Sum, left difference, leading exponent -/

/-- ω^e + s in normal form. -/
def place (e s : Tm) : Tm :=
  match split s with
  | none => cons e z
  | some (e',_) => if cmp e e' = .lt then s else cons e s

theorem place_spec {e s : Tm} (h : Nf e) (k : Nf s) :
    Nf (place e s) ∧ val (place e s) = ω^val e + val s := by
  unfold place
  cases q : split s with
  | none =>
    obtain rfl := split_none q
    exact ⟨nf_cons h trivial (opow_pos _ omega0_pos),val_cons _ _⟩
  | some p =>
    obtain ⟨e',r⟩ := p
    obtain ⟨eq,he,_,lr⟩ := nf_split k q
    dsimp only
    split_ifs with c
    · have lt := (cmp_lt h he).mp c
      refine ⟨k,(Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr lt) ?_).symm⟩
      rw [eq]; exact head_le r
    · have le : val e' ≤ val e := not_lt.mp fun l => c ((cmp_lt h he).mpr l)
      refine ⟨nf_cons h k ?_,val_cons _ _⟩
      rw [eq]
      exact (head_lt lr).trans_le (opow_le_opow_right omega0_pos (add_le_add_left le 1))

def add : Tm → Tm → Tm
  | z,b => b
  | pw e r,b => place e (add r b)
  | ep f r,b => place (ep f z) (add r b)

theorem nf_atom (f : NONote) : Nf (ep f z) := ⟨trivial,opow_pos _ omega0_pos⟩
@[simp] theorem val_atom (f : NONote) : val (ep f z) = ε_ f.repr := by simp [val]

theorem add_spec : ∀ {a b : Tm}, Nf a → Nf b → Nf (add a b) ∧ val (add a b) = val a + val b
  | z,b,_,k => ⟨k,(zero_add _).symm⟩
  | pw e r,b,h,k => by
    obtain ⟨p,q⟩ := add_spec h.2.1 k
    obtain ⟨u,v⟩ := place_spec h.1 p
    exact ⟨u,by rw [add,v,q,val,add_assoc]⟩
  | ep f r,b,h,k => by
    obtain ⟨p,q⟩ := add_spec h.1 k
    obtain ⟨u,v⟩ := place_spec (nf_atom f) p
    exact ⟨u,by rw [add,v,q,val_atom,eps_fix,val,add_assoc]⟩

/-- ω^e. -/
def pow (e : Tm) : Tm := cons e z
theorem pow_spec {e : Tm} (h : Nf e) : Nf (pow e) ∧ val (pow e) = ω^val e :=
  ⟨nf_cons h trivial (opow_pos _ omega0_pos),by rw [pow,val_cons]; simp [val]⟩

/-- The q with d + q = a, for d ≤ a. -/
def sub : Tm → Tm → Tm
  | z,_ => z
  | pw e r,d => match split d with
    | none => pw e r
    | some (e',r') => if cmp e e' = .eq then sub r r' else pw e r
  | ep f r,d => match split d with
    | none => ep f r
    | some (e',r') => if cmp (ep f z) e' = .eq then sub r r' else ep f r

theorem sub_sz : ∀ a d : Tm, sz (sub a d) ≤ sz a
  | z,_ => le_rfl
  | pw e r,d => by
    unfold sub
    split
    · exact le_rfl
    · split_ifs
      · exact (sub_sz r _).trans (by simp [sz]; omega)
      · exact le_rfl
  | ep f r,d => by
    unfold sub
    split
    · exact le_rfl
    · split_ifs
      · exact (sub_sz r _).trans (by simp [sz])
      · exact le_rfl

theorem sub_spec : ∀ {a d : Tm}, Nf a → Nf d → val d ≤ val a →
    Nf (sub a d) ∧ val d + val (sub a d) = val a := by
  have step : ∀ {e r e' r' : Tm}, Nf e → Nf r → Nf e' → val r < ω^(val e+1) →
      val r' < ω^(val e'+1) → val (cons e' r') ≤ val (cons e r) →
      (∀ {d}, Nf d → val d ≤ val r → Nf (sub r d) ∧ val d + val (sub r d) = val r) → Nf r' →
      (cmp e e' = .eq → Nf (sub r r') ∧ val (cons e' r') + val (sub r r') = val (cons e r)) ∧
      (cmp e e' ≠ .eq → val (cons e' r') + val (cons e r) = val (cons e r)) := by
    intro e r e' r' he hr he' lr lr' le ih hr'
    constructor
    · intro c
      have q := (cmp_eq he he').mp c
      rw [val_cons,val_cons,q] at le
      obtain ⟨u,v⟩ := ih hr' (le_of_add_le_add_left le)
      exact ⟨u,by rw [val_cons,val_cons,add_assoc,v,q]⟩
    · intro c
      have ne : val e ≠ val e' := fun q => c ((cmp_eq he he').mpr q)
      have lt : val e' < val e := by
        refine lt_of_le_of_ne (not_lt.mp fun l => ?_) ne.symm
        have w := lt_by_head (t:=val r') l lr
        rw [←val_cons,←val_cons] at w
        exact w.not_ge le
      refine Ordinal.add_of_omega0_opow_le ((head_lt lr').trans_le ?_) (head_le r)
      exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr lt)
  intro a
  induction a with
  | z =>
    intro d _ _ l
    have := val_eq_zero (le_antisymm (l.trans_eq rfl) zero_le)
    subst this
    exact ⟨trivial,by simp [sub,val]⟩
  | pw e r _ ih =>
    intro d h k l
    unfold sub
    split
    next q => obtain rfl := split_none q; exact ⟨h,by simp [val]⟩
    next e' r' q =>
      obtain ⟨eq,a,b,c⟩ := nf_split k q
      have ce : cons e r = pw e r := (nf_split h rfl).1.symm
      obtain ⟨s,t⟩ := step h.1 h.2.1 a h.2.2.1 c (by rw [←eq,ce]; exact l) (ih h.2.1) b
      rw [←eq,ce] at s t
      split_ifs with w
      · exact s w
      · exact ⟨h,t w⟩
  | ep f r ih =>
    intro d h k l
    unfold sub
    split
    next q => obtain rfl := split_none q; exact ⟨h,by simp [val]⟩
    next e' r' q =>
      obtain ⟨eq,a,b,c⟩ := nf_split k q
      have ce : cons (ep f z) r = ep f r := rfl
      obtain ⟨s,t⟩ := step (nf_atom f) h.1 a (by simpa using h.2) c (by rw [←eq,ce]; exact l)
        (ih h.1) b
      rw [←eq,ce] at s t
      split_ifs with w
      · exact s w
      · exact ⟨h,t w⟩

/-- The leading exponent. -/
def lead (t : Tm) : Tm := match split t with | none => z | some (e,_) => e

theorem lead_spec {t : Tm} (h : Nf t) (p : 0 < val t) :
    Nf (lead t) ∧ ω^val (lead t) ≤ val t ∧ val t < ω^(val (lead t)+1) := by
  unfold lead
  cases q : split t with
  | none => obtain rfl := split_none q; exact absurd p (lt_irrefl _)
  | some w =>
    obtain ⟨e,r⟩ := w
    obtain ⟨eq,a,_,c⟩ := nf_split h q
    exact ⟨a,by rw [eq]; exact head_le r,by rw [eq]; exact head_lt c⟩

/-- a·ω^b for a positive a. -/
def mulPow (a b : Tm) : Tm := if b = z then a else pow (add (lead a) b)

theorem mulPow_spec {a b : Tm} (h : Nf a) (k : Nf b) (p : 0 < val a) :
    Nf (mulPow a b) ∧ val (mulPow a b) = val a * ω^val b := by
  unfold mulPow
  split_ifs with c
  · subst c; exact ⟨h,by simp [val]⟩
  · obtain ⟨u,v,w⟩ := lead_spec h p
    obtain ⟨m,n⟩ := add_spec u k
    obtain ⟨i,j⟩ := pow_spec m
    refine ⟨i,?_⟩
    have pos : 0 < val b := pos_iff_ne_zero.mpr fun e => c (val_eq_zero e)
    have g : Ordinal.log ω (val a) = val (lead a) := by
      refine le_antisymm (Order.lt_add_one_iff.mp ?_) ?_
      · exact (lt_opow_iff_log_lt one_lt_omega0 p.ne').mp w
      · exact (opow_le_iff_le_log one_lt_omega0 p.ne').mp v
    have e := first_power p
    rw [g] at e
    rw [j,n,mul_power_of_first e pos]

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.cmp_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.mulPow_spec
