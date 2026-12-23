/-- `pw e r` is ω^e + r, `ep f r` is ε_f + r. -/
inductive Te (ι : Type)
  | z
  | pw (e r : Te ι)
  | ep (f : ι) (r : Te ι)
  deriving DecidableEq

namespace Te

noncomputable def val : Te ι → O
  | z => 0
  | pw e r => ω^val κ e + val κ r
  | ep f r => ε_ (κ f) + val κ r

def Nf : Te ι → Prop
  | z => True
  | pw e r => Nf κ e ∧ Nf κ r ∧ val κ r < ω^(val κ e+1) ∧ (ω:O)^val κ e ≠ val κ e
  | ep f r => Nf κ r ∧ val κ r < ω^(ε_ (κ f)+1)

def sz : Te ι → ℕ
  | z => 0
  | pw e r => sz e + sz r + 1
  | ep _ r => sz r + 1

/-- ω^e + r, with an epsilon exponent kept as an atom. -/
def cons : Te ι → Te ι → Te ι
  | ep f z, r => ep f r
  | e, r => pw e r

def split : Te ι → Option (Te ι × Te ι)
  | z => none
  | pw e r => some (e,r)
  | ep f r => some (ep f z,r)

theorem eps_fix (a : O) : (ω:O)^(ε_ a) = ε_ a := omega0_opow_epsilon a

theorem val_eq_zero {t : Te ι} (h : val κ t = 0) : t = z := by
  cases t with
  | z => rfl
  | pw e r => exact absurd h (((opow_pos _ omega0_pos).trans_le le_self_add).ne')
  | ep f r => exact absurd h (((epsilon_pos _).trans_le le_self_add).ne')

theorem val_cons (e r : Te ι) : val κ (cons e r) = ω^val κ e + val κ r := by
  unfold cons
  split
  · simp [val]
  · rfl

/-- Values that are epsilon numbers are atoms. -/
theorem eps_form {e : Te ι} (h : Nf κ e) (x : (ω:O)^val κ e = val κ e) : ∃ f, e = ep f z := by
  have key : ∀ {a s : O}, val κ e = ω^a+s → s < ω^(a+1) → val κ e = a ∧ s = 0 := by
    intro a s q l
    have up : val κ e < ω^(a+1) := by
      rw [q]
      exact isPrincipal_add_omega0_opow _
        ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l
    rw [←x] at up
    have le := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp up)
    have ge : a ≤ val κ e := (right_le_opow a one_lt_omega0).trans (q ▸ le_self_add)
    have eq := le_antisymm le ge
    refine ⟨eq,?_⟩
    have w : ω^a+s = ω^a+0 := by rw [←q,add_zero,←eq,x]
    exact add_left_cancel w
  cases e with
  | z => simp [val] at x
  | pw e r =>
    obtain ⟨a,b⟩ := key (a:=val κ e) (s:=val κ r) rfl h.2.2.1
    exact absurd (by rw [a] at x; exact x) h.2.2.2
  | ep f r =>
    obtain ⟨_,b⟩ := key (a:=ε_ (κ f)) (s:=val κ r) (by rw [eps_fix]; rfl) h.2
    exact ⟨f,by rw [val_eq_zero b]⟩

theorem nf_cons {e r : Te ι} (h : Nf κ e) (k : Nf κ r) (l : val κ r < ω^(val κ e+1)) : Nf κ (cons e r) := by
  by_cases x : (ω:O)^val κ e = val κ e
  · obtain ⟨f,rfl⟩ := eps_form h x
    exact ⟨k,by simpa [val] using l⟩
  · have c : cons e r = pw e r := by
      unfold cons
      split
      · exact absurd (by simp [val]) x
      · rfl
    rw [c]; exact ⟨h,k,l,x⟩

theorem nf_split {t e r : Te ι} (h : Nf κ t) (s : split t = some (e,r)) :
    t = cons e r ∧ Nf κ e ∧ Nf κ r ∧ val κ r < ω^(val κ e+1) := by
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

theorem split_none {t : Te ι} (s : split t = none) : t = z := by cases t <;> simp_all [split]

theorem head_le {e : Te ι} (r : Te ι) : ω^val κ e ≤ val κ (cons e r) := by rw [val_cons]; exact le_self_add

theorem head_lt {e r : Te ι} (l : val κ r < ω^(val κ e+1)) : val κ (cons e r) < ω^(val κ e+1) := by
  rw [val_cons]
  exact isPrincipal_add_omega0_opow _
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l

/-! ## Comparison -/

def vsEps : Te ι → ι → Ordering
  | z,_ => .lt
  | pw e _,f => vsEps e f
  | ep g r,f => if g < f then .lt else if f < g then .gt else if r = z then .eq else .gt

def cmp : Te ι → Te ι → Ordering
  | z,z => .eq
  | z,_ => .lt
  | _,z => .gt
  | pw e r,pw e' r' => (cmp e e').then (cmp r r')
  | pw e _,ep f _ => vsEps e f
  | ep f _,pw e _ => (vsEps e f).swap
  | ep f r,ep g s => if f < g then .lt else if g < f then .gt else cmp r s

theorem eps_lt {f g : ι} : (ε_ (κ f) : O) < ε_ (κ g) ↔ f < g :=
  base_step.normal.strictMono.lt_iff_lt

theorem lt_by_head {a b s t : O} (h : a < b) (l : s < ω^(a+1)) : ω^a+s < ω^b+t := by
  refine lt_of_lt_of_le ?_ le_self_add
  refine lt_of_lt_of_le (isPrincipal_add_omega0_opow _
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l) ?_
  exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)

theorem vsEps_spec : ∀ {t : Te ι} (f : ι), Nf κ t → (vsEps t f).Compares (val κ t) (ε_ (κ f))
  | z,f,_ => epsilon_pos _
  | pw e r,f,h => by
    have ih := vsEps_spec f h.1
    show (vsEps e f).Compares _ _
    cases q : vsEps e f with
    | lt =>
      rw [q] at ih
      have w := lt_by_head (t:=0) (show val κ e < ε_ (κ f) from ih) h.2.2.1
      rwa [eps_fix,add_zero] at w
    | eq =>
      rw [q] at ih
      have w : val κ e = ε_ (κ f) := ih
      exact absurd (by rw [w,eps_fix]) h.2.2.2
    | gt =>
      rw [q] at ih
      exact (show ε_ (κ f) < val κ e from ih).trans_le
        ((right_le_opow _ one_lt_omega0).trans le_self_add)
  | ep g r,f,h => by
    unfold vsEps
    split_ifs with a b c
    · have w := lt_by_head (t:=0) (eps_lt.mpr a) h.2
      rwa [eps_fix,eps_fix,add_zero] at w
    · exact (eps_lt.mpr b).trans_le le_self_add
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      show val κ _ = _
      rw [c]; simp [val]
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      show ε_ _ < ε_ _ + val κ r
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr fun e => c (val_eq_zero e))

theorem cmp_spec : ∀ {a b : Te ι}, Nf κ a → Nf κ b → (cmp a b).Compares (val κ a) (val κ b)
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
      have p : val κ e = val κ e' := p
      show (cmp r r').Compares (ω^val κ e+val κ r) (ω^val κ e'+val κ r')
      rw [p]
      cases d : cmp r r' <;> rw [d] at q
      · exact add_lt_add_right (show val κ r < val κ r' from q) _
      · exact congrArg _ (show val κ r = val κ r' from q)
      · exact add_lt_add_right (show val κ r' < val κ r from q) _
  | pw e r,ep f s,h,k => by
    have p := vsEps_spec f h.1
    show (vsEps e f).Compares _ _
    cases c : vsEps e f with
    | lt =>
      rw [c] at p
      have w := lt_by_head (t:=val κ s) p h.2.2.1
      rwa [eps_fix] at w
    | eq =>
      rw [c] at p
      have w : val κ e = ε_ (κ f) := p
      exact absurd (by rw [w,eps_fix]) h.2.2.2
    | gt =>
      rw [c] at p
      have w := lt_by_head (t:=val κ r) p k.2
      rwa [eps_fix] at w
  | ep f s,pw e r,h,k => by
    have p := vsEps_spec f k.1
    show (vsEps e f).swap.Compares _ _
    cases c : vsEps e f with
    | lt =>
      rw [c] at p
      have w := lt_by_head (t:=val κ s) p k.2.2.1
      rwa [eps_fix] at w
    | eq =>
      rw [c] at p
      have w : val κ e = ε_ (κ f) := p
      exact absurd (by rw [w,eps_fix]) k.2.2.2
    | gt =>
      rw [c] at p
      have w := lt_by_head (t:=val κ r) p h.2
      rwa [eps_fix] at w
  | ep f r,ep g s,h,k => by
    have q := cmp_spec h.1 k.1
    unfold cmp
    split_ifs with a b
    · have w := lt_by_head (t:=val κ s) (eps_lt.mpr a) h.2
      rwa [eps_fix,eps_fix] at w
    · have w := lt_by_head (t:=val κ r) (eps_lt.mpr b) k.2
      rwa [eps_fix,eps_fix] at w
    · obtain rfl := le_antisymm (not_lt.mp b) (not_lt.mp a)
      cases d : cmp r s <;> rw [d] at q
      · exact add_lt_add_right (show val κ r < val κ s from q) _
      · show ε_ _ + val κ r = ε_ _ + val κ s
        exact congrArg _ (show val κ r = val κ s from q)
      · exact add_lt_add_right (show val κ s < val κ r from q) _

theorem cmp_lt {a b : Te ι} (h : Nf κ a) (k : Nf κ b) : cmp a b = .lt ↔ val κ a < val κ b :=
  (cmp_spec h k).eq_lt
theorem cmp_eq {a b : Te ι} (h : Nf κ a) (k : Nf κ b) : cmp a b = .eq ↔ val κ a = val κ b :=
  (cmp_spec h k).eq_eq

/-- Normal terms with the same value are the same term. -/
theorem val_inj : ∀ {a b : Te ι}, Nf κ a → Nf κ b → val κ a = val κ b → a = b := by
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
def place (e s : Te ι) : Te ι :=
  match split s with
  | none => cons e z
  | some (e',_) => if cmp e e' = .lt then s else cons e s

theorem place_spec {e s : Te ι} (h : Nf κ e) (k : Nf κ s) :
    Nf κ (place e s) ∧ val κ (place e s) = ω^val κ e + val κ s := by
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
    · have le : val κ e' ≤ val κ e := not_lt.mp fun l => c ((cmp_lt h he).mpr l)
      refine ⟨nf_cons h k ?_,val_cons _ _⟩
      rw [eq]
      exact (head_lt lr).trans_le (opow_le_opow_right omega0_pos (add_le_add_left le 1))

def add : Te ι → Te ι → Te ι
  | z,b => b
  | pw e r,b => place e (add r b)
  | ep f r,b => place (ep f z) (add r b)

theorem nf_atom (f : ι) : Nf κ (ep f z) := ⟨trivial,opow_pos _ omega0_pos⟩
@[simp] theorem val_atom (f : ι) : val κ (ep f z) = ε_ (κ f) := by simp [val]

theorem add_spec : ∀ {a b : Te ι}, Nf κ a → Nf κ b → Nf κ (add a b) ∧ val κ (add a b) = val κ a + val κ b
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
def pow (e : Te ι) : Te ι := cons e z
theorem pow_spec {e : Te ι} (h : Nf κ e) : Nf κ (pow e) ∧ val κ (pow e) = ω^val κ e :=
  ⟨nf_cons h trivial (opow_pos _ omega0_pos),by rw [pow,val_cons]; simp [val]⟩

/-- The q with d + q = a, for d ≤ a. -/
def sub : Te ι → Te ι → Te ι
  | z,_ => z
  | pw e r,d => match split d with
    | none => pw e r
    | some (e',r') => if cmp e e' = .eq then sub r r' else pw e r
  | ep f r,d => match split d with
    | none => ep f r
    | some (e',r') => if cmp (ep f z) e' = .eq then sub r r' else ep f r

theorem sub_sz : ∀ a d : Te ι, sz (sub a d) ≤ sz a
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

theorem sub_spec : ∀ {a d : Te ι}, Nf κ a → Nf κ d → val κ d ≤ val κ a →
    Nf κ (sub a d) ∧ val κ d + val κ (sub a d) = val κ a := by
  have step : ∀ {e r e' r' : Te ι}, Nf κ e → Nf κ r → Nf κ e' → val κ r < ω^(val κ e+1) →
      val κ r' < ω^(val κ e'+1) → val κ (cons e' r') ≤ val κ (cons e r) →
      (∀ {d}, Nf κ d → val κ d ≤ val κ r → Nf κ (sub r d) ∧ val κ d + val κ (sub r d) = val κ r) → Nf κ r' →
      (cmp e e' = .eq → Nf κ (sub r r') ∧ val κ (cons e' r') + val κ (sub r r') = val κ (cons e r)) ∧
      (cmp e e' ≠ .eq → val κ (cons e' r') + val κ (cons e r) = val κ (cons e r)) := by
    intro e r e' r' he hr he' lr lr' le ih hr'
    constructor
    · intro c
      have q := (cmp_eq he he').mp c
      rw [val_cons,val_cons,q] at le
      obtain ⟨u,v⟩ := ih hr' (le_of_add_le_add_left le)
      exact ⟨u,by rw [val_cons,val_cons,add_assoc,v,q]⟩
    · intro c
      have ne : val κ e ≠ val κ e' := fun q => c ((cmp_eq he he').mpr q)
      have lt : val κ e' < val κ e := by
        refine lt_of_le_of_ne (not_lt.mp fun l => ?_) ne.symm
        have w := lt_by_head (t:=val κ r') l lr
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
def lead (t : Te ι) : Te ι := match split t with | none => z | some (e,_) => e

theorem lead_spec {t : Te ι} (h : Nf κ t) (p : 0 < val κ t) :
    Nf κ (lead t) ∧ ω^val κ (lead t) ≤ val κ t ∧ val κ t < ω^(val κ (lead t)+1) := by
  unfold lead
  cases q : split t with
  | none => obtain rfl := split_none q; exact absurd p (lt_irrefl _)
  | some w =>
    obtain ⟨e,r⟩ := w
    obtain ⟨eq,a,_,c⟩ := nf_split h q
    exact ⟨a,by rw [eq]; exact head_le r,by rw [eq]; exact head_lt c⟩

/-- a·ω^b for a positive a. -/
def mulPow (a b : Te ι) : Te ι := if b = z then a else pow (add (lead a) b)

theorem mulPow_spec {a b : Te ι} (h : Nf κ a) (k : Nf κ b) (p : 0 < val κ a) :
    Nf κ (mulPow a b) ∧ val κ (mulPow a b) = val κ a * ω^val κ b := by
  unfold mulPow
  split_ifs with c
  · subst c; exact ⟨h,by simp [val]⟩
  · obtain ⟨u,v,w⟩ := lead_spec h p
    obtain ⟨m,n⟩ := add_spec u k
    obtain ⟨i,j⟩ := pow_spec m
    refine ⟨i,?_⟩
    have pos : 0 < val κ b := pos_iff_ne_zero.mpr fun e => c (val_eq_zero e)
    have g : Ordinal.log ω (val κ a) = val κ (lead a) := by
      refine le_antisymm (Order.lt_add_one_iff.mp ?_) ?_
      · exact (lt_opow_iff_log_lt one_lt_omega0 p.ne').mp w
      · exact (opow_le_iff_le_log one_lt_omega0 p.ne').mp v
    have e := first_power p
    rw [g] at e
    rw [j,n,mul_power_of_first e pos]


/-- The index of the largest epsilon number up to the value. -/
def top : Te ι → Option ι
  | z => none
  | pw e _ => top e
  | ep f _ => some f

/-- The interval between epsilon numbers named by an optional index. -/
def Zone : Option ι → O → Prop
  | none,x => x < ε₀
  | some f,x => ε_ (κ f) ≤ x ∧ x < ε_ ((κ f)+1)

theorem climb {x a : O} (h : x < ε_ a) : (ω:O)^(x+1) ≤ ε_ a :=
  (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)).trans_eq (eps_fix a)

theorem top_spec : ∀ {t : Te ι}, Nf κ t → Zone κ (top t) (val κ t)
  | z,_ => epsilon_pos 0
  | pw e r,h => by
    have ih := top_spec h.1
    have l : val κ (pw e r) < ω^(val κ e+1) := by
      have := head_lt h.2.2.1
      rwa [val_cons] at this
    show Zone κ (top e) _
    cases q : top e with
    | none => rw [q] at ih; exact l.trans_le (climb ih)
    | some f =>
      rw [q] at ih
      exact ⟨ih.1.trans ((right_le_opow _ one_lt_omega0).trans le_self_add),l.trans_le (climb ih.2)⟩
  | ep f r,h => ⟨le_self_add,by
      have w := lt_by_head (t:=0) (base_step.normal.strictMono (lt_add_one (κ f))) h.2
      rwa [eps_fix,eps_fix,add_zero] at w⟩

theorem Zone.unique {g h : Option ι} {x : O} (p : Zone κ g x) (q : Zone κ h x) : g = h := by
  have low : ∀ f : ι, (ε₀:O) ≤ ε_ (κ f) := fun f => base_step.normal.monotone zero_le
  have one : ∀ {f k : ι}, (ε_ (κ f):O) ≤ x → x < ε_ ((κ k)+1) → ((κ f):O) ≤ (κ k) := fun u v =>
    (Order.lt_add_one_iff (α:=O)).mp
      (base_step.normal.strictMono.lt_iff_lt.mp (u.trans_lt v))
  cases g with
  | none => cases h with
    | none => rfl
    | some f => exact absurd ((low f).trans q.1) p.not_ge
  | some f => cases h with
    | none => exact absurd ((low f).trans p.1) q.not_ge
    | some k =>
      exact congrArg some (le_antisymm (show f ≤ k from one p.1 q.2) (show k ≤ f from one q.1 p.2))

/-- A natural number as a value. -/
def nat : Te ι → Option ℕ
  | z => some 0
  | pw z r => (nat r).map (·+1)
  | _ => none

theorem nat_val : ∀ {t : Te ι} {n : ℕ}, nat t = some n → val κ t = n
  | z,_,h => by obtain rfl := Option.some.inj h; simp [val]
  | pw z r,_,h => by
    obtain ⟨m,k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [val,nat_val k,opow_zero]
    exact_mod_cast Nat.add_comm 1 m
  | pw (pw _ _) _,_,h => by cases h
  | pw (ep _ _) _,_,h => by cases h
  | ep _ _,_,h => by cases h

theorem nat_total : ∀ {t : Te ι}, Nf κ t → val κ t < ω → ∃ n, nat t = some n
  | z,_,_ => ⟨0,rfl⟩
  | pw z r,h,l => by
    obtain ⟨n,k⟩ := nat_total h.2.1 (lt_of_le_of_lt le_add_self l)
    exact ⟨n+1,by simp [nat,k]⟩
  | pw (pw a b) r,h,l => by
    exfalso
    have p : (1:O) ≤ val κ (pw a b) := Order.one_le_iff_pos.mpr ((opow_pos _ omega0_pos).trans_le le_self_add)
    have w := opow_le_opow_right omega0_pos p
    rw [opow_one] at w
    exact (w.trans le_self_add).not_gt l
  | pw (ep f b) r,h,l => by
    exfalso
    have p : (1:O) ≤ val κ (ep f b) := Order.one_le_iff_pos.mpr ((epsilon_pos _).trans_le le_self_add)
    have w := opow_le_opow_right omega0_pos p
    rw [opow_one] at w
    exact (w.trans le_self_add).not_gt l
  | ep f r,h,l => absurd l (not_lt.mpr ((omega0_lt_epsilon _).le.trans le_self_add))

def rep (e : Te ι) : ℕ → Te ι → Te ι
  | 0,r => r
  | n+1,r => cons e (rep e n r)

theorem rep_spec {e r : Te ι} (h : Nf κ e) (k : Nf κ r) (l : val κ r < ω^(val κ e+1)) :
    ∀ n, Nf κ (rep e n r) ∧ val κ (rep e n r) = ω^val κ e*(n:O)+val κ r ∧ val κ (rep e n r) < ω^(val κ e+1)
  | 0 => ⟨k,by simp [rep],l⟩
  | n+1 => by
    obtain ⟨a,b,c⟩ := rep_spec h k l n
    refine ⟨nf_cons h a c,?_,head_lt c⟩
    rw [rep,val_cons,b,←add_assoc]
    congr 1
    have : ((n+1:ℕ):O) = 1+(n:O) := by exact_mod_cast Nat.add_comm n 1
    rw [this,mul_add,mul_one]


noncomputable def bv : Option ι → O
  | none => 1
  | some f => ε_ (κ f)

def tow (g : Option ι) : ℕ → Pat
  | 0 => bot π g
  | n+1 => Calc.ready (tow π g n)

noncomputable def tv (g : Option ι) : ℕ → O
  | 0 => bv κ g
  | n+1 => tv κ g n*ω^tv κ g n

def eT (g : Option ι) : ℕ → Te ι
  | 0 => match g with | none => z | some f => ep f z
  | n+1 => add (eT g n) (pow (eT g n))

theorem eT_spec (g : Option ι) : ∀ n, Nf κ (eT g n) ∧ ω^val κ (eT g n) = tv κ g n
  | 0 => by
    cases g with
    | none => exact ⟨trivial,by simp [eT,val,tv,bv]⟩
    | some f => exact ⟨nf_atom f,by simp [eT,tv,bv]⟩
  | n+1 => by
    obtain ⟨a,b⟩ := eT_spec g n
    obtain ⟨c,d⟩ := pow_spec a
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [eT,v,d,opow_add,b]; rfl⟩

theorem eT_next (g : Option ι) (n : ℕ) : val κ (eT g (n+1)) = val κ (eT g n)+tv κ g n := by
  obtain ⟨a,b⟩ := eT_spec g n
  obtain ⟨c,d⟩ := pow_spec a
  rw [eT,(add_spec a c).2,d,b]

theorem tv_pos (g : Option ι) (n : ℕ) : 0 < tv κ g n := by
  rw [←(eT_spec g n).2]; exact opow_pos _ omega0_pos

theorem eT_mono (g : Option ι) : StrictMono fun n => val κ (eT g n) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [eT_next]; exact lt_add_of_pos_right _ (tv_pos g n)

theorem bot_block {g : Option ι} (h : Low g) : Block (bot π g) (ω^bv κ g) := by
  cases g with
  | none => rw [bv,opow_one]; exact atom_block
  | some f => rw [bv,eps_fix]; exact (eps_base h).1

theorem bot_front (g : Option ι) : fronted (bot π g) := by
  cases g with
  | none => exact List.prefix_refl _
  | some f => exact epsilonBody_front _

theorem tow_pos (g : Option ι) : ∀ n, 0 < (tow π g n).length
  | 0 => List.IsPrefix.length_le (bot_front g)
  | n+1 => by simp [tow,Calc.ready]

theorem tow_block {g : Option ι} (h : Low g) : ∀ n, Block (tow π g n) (ω^tv κ g n)
  | 0 => bot_block h
  | n+1 => powerBody_block (d:=true) (tow_block h n) (tow_block h n) (tow_pos g n) (fun _ => rfl)

/-! ## The tape -/

def findN (g : Option ι) (e : Te ι) : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => if cmp e (eT g (n+1)) = .lt then n else findN g e k (n+1)

def pT : ℕ → Te ι → Pat
  | 0,_ => []
  | _+1,z => []
  | k+1,ep f r => product (bot π (some f)) (pT π k r)
  | k+1,pw e r =>
    let g := top e
    let n := findN g e (sz e) 0
    product (layer 1 (tow π g n) (pT π k (sub e (eT g n)))) (pT π k r)

/-- **The literal block of rank ω^val κ t.** -/
def pTape (t : Te ι) : Pat := pT π (sz t) t

theorem pT_stable : ∀ k {t : Te ι}, sz t ≤ k → ∀ m, sz t ≤ m → pT π k t = pT π m t := by
  intro k
  induction k with
  | zero =>
    intro t h m _
    cases t with
    | z => cases m <;> rfl
    | pw e r => simp [sz] at h
    | ep f r => simp [sz] at h
  | succ k ih =>
    intro t h m l
    cases m with
    | zero => cases t with
      | z => rfl
      | pw e r => simp [sz] at l
      | ep f r => simp [sz] at l
    | succ m =>
      cases t with
      | z => rfl
      | pw e r =>
        simp only [sz] at h l
        simp only [pT]
        have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
        rw [ih (by omega) m (by omega),ih (t:=r) (by omega) m (by omega)]
      | ep f r =>
        simp only [sz] at h l
        simp only [pT]
        rw [ih (by omega) m (by omega)]

/-- The block of the summand ω^e. -/
def sT (e : Te ι) : Pat :=
  let g := top e
  let n := findN g e (sz e) 0
  layer 1 (tow π g n) (pTape π (sub e (eT g n)))

def Loc (g : Option ι) (n : ℕ) (e : Te ι) : Prop :=
  val κ (eT g n) ≤ val κ e ∧ val κ e < val κ (eT g (n+1))

theorem findN_spec {g : Option ι} {e : Te ι} (h : Nf κ e) : ∀ k n,
    val κ (eT g n) ≤ val κ e → val κ e < val κ (eT g (n+k+1)) → Loc κ g (findN g e k n) e
  | 0,n,a,b => ⟨a,b⟩
  | k+1,n,a,b => by
    unfold findN
    split_ifs with c
    · exact ⟨a,(cmp_lt h (eT_spec g _).1).mp c⟩
    · refine findN_spec h k (n+1) ?_ (by convert b using 4; omega)
      exact not_lt.mp fun l => c ((cmp_lt h (eT_spec g _).1).mpr l)

theorem Loc.unique {g : Option ι} {e : Te ι} {n m : ℕ} (a : Loc κ g n e) (b : Loc κ g m e) :
    n = m := by
  have key : ∀ {n m : ℕ}, Loc κ g n e → Loc κ g m e → n ≤ m := by
    intro n m a b
    by_contra! l
    exact (((eT_mono g).monotone (Nat.succ_le_of_lt l)).trans a.1).not_gt b.2
  exact le_antisymm (key a b) (key b a)

theorem low_eT (g : Option ι) : val κ (eT g 0) ≤ bv κ g := by
  cases g <;> simp [eT,val,bv]

theorem tv_ge (g : Option ι) : ∀ n, bv κ g ≤ tv κ g n
  | 0 => le_rfl
  | n+1 => (tv_ge g n).trans (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))

theorem climb_tow (g : Option ι) {a : O} {n : ℕ} (h : a < tv κ g n) :
    (ω:O)^(a+1) ≤ tv κ g (n+1) :=
  (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)).trans
    (Ordinal.le_mul_right _ (tv_pos g n))

/-- A term lies below the tower of its own size. -/
theorem below_tow : ∀ {t : Te ι}, Nf κ t → val κ t < tv κ (top t) (sz t)
  | z,_ => by simp [val,top,sz,tv,bv]
  | pw e r,h => by
    have l : val κ (pw e r) < ω^(val κ e+1) := by
      have := head_lt h.2.2.1
      rwa [val_cons] at this
    refine (l.trans_le (climb_tow _ (below_tow h.1))).trans_le ?_
    have mono : Monotone (tv κ (top e)) := monotone_nat_of_le_succ fun n =>
      Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    exact mono (by simp [sz])
  | ep f r,h => by
    have l : val κ (ep f r) < ω^(ε_ (κ f)+1) := by
      have := lt_by_head (t:=0) (lt_add_one (ε_ (κ f))) h.2
      rwa [eps_fix,add_zero] at this
    have mono : Monotone (tv κ (some f)) := monotone_nat_of_le_succ fun n =>
      Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    refine lt_of_lt_of_le l (le_trans ?_ (mono (show 1 ≤ sz (ep f r) by simp [sz])))
    show _ ≤ ε_ (κ f)*ω^ε_ (κ f)
    have one : (ω:O)^(ε_ (κ f)+1) = ε_ (κ f)*ω := by rw [opow_add_one,eps_fix]
    rw [one,eps_fix]
    exact mul_le_mul_right (omega0_lt_epsilon _).le _

theorem loc_find {e : Te ι} (h : Nf κ e) : Loc κ (top e) (findN (top e) e (sz e) 0) e := by
  refine findN_spec h _ 0 ?_ ?_
  · have t := top_spec h
    cases q : top e with
    | none => simp [eT,val]
    | some f => rw [q] at t; simpa [eT] using t.1
  · rw [Nat.zero_add,eT_next]
    exact (below_tow h).trans_le le_add_self

/-- The zone of an epsilon tower. -/
theorem Loc.zone {g : Option ι} {n : ℕ} {e : Te ι} (h : Loc κ g n e) : Zone κ g (val κ e) := by
  have stay : ∀ a : O, bv κ g < ε_ a → ∀ n, val κ (eT g n) < ε_ a ∧ tv κ g n < ε_ a := by
    intro a b n
    induction n with
    | zero => exact ⟨(low_eT g).trans_lt b,b⟩
    | succ n ih =>
      have x : val κ (eT g (n+1)) < ε_ a := by
        rw [eT_next]
        have p := isPrincipal_add_omega0_opow (ε_ a)
        rw [eps_fix] at p
        exact p ih.1 ih.2
      exact ⟨x,by
        rw [←(eT_spec g (n+1)).2]
        exact ((opow_lt_opow_iff_right one_lt_omega0).mpr x).trans_eq (eps_fix a)⟩
  cases g with
  | none => exact h.2.trans (stay 0 (one_lt_omega0.trans (omega0_lt_epsilon 0)) _).1
  | some f =>
    refine ⟨?_,h.2.trans (stay _ (base_step.normal.strictMono (lt_add_one _)) _).1⟩
    have := ((eT_mono (some f)).monotone (Nat.zero_le n)).trans h.1
    simpa [eT] using this

/-- **The block of a summand depends only on its place in a tower.** -/
theorem sT_eq {g : Option ι} {n : ℕ} {e s : Te ι} (h : Nf κ e) (k : Nf κ s) (l : Loc κ g n e)
    (v : val κ e = val κ (eT g n)+val κ s) : sT π e = layer 1 (tow π g n) (pTape π s) := by
  have eg := (top_spec h).unique l.zone
  have w := loc_find h
  unfold sT
  dsimp only
  rw [eg] at w ⊢
  rw [w.unique l]
  obtain ⟨a,b⟩ := sub_spec h (eT_spec g n).1 l.1
  rw [val_inj a k (add_left_cancel (b.trans v))]

theorem layer_nil (U : Pat) (j : ℕ) : layer j U [] = U := by simp [layer,relabel]

theorem sT_atom (f : ι) : sT π (ep f z) = bot π (some f) := by
  have l : Loc κ (some f) 0 (ep f z) := ⟨le_rfl,eT_mono (some f) (Nat.zero_lt_one)⟩
  rw [sT_eq (s:=z) (nf_atom f) trivial l (by simp [eT,val])]
  exact layer_nil _ _

theorem pTape_cons {e r : Te ι} (h : Nf κ (cons e r)) (he : Nf κ e) :
    pTape π (cons e r) = product (sT π e) (pTape π r) := by
  by_cases x : (ω:O)^val κ e = val κ e
  · obtain ⟨f,rfl⟩ := eps_form he x
    rw [sT_atom]
    rfl
  · have c : cons e r = pw e r := by
      unfold cons
      split
      · exact absurd (by simp [val]) x
      · rfl
    rw [c]
    have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
    show pT π (sz e+sz r+1) (pw e r) = _
    simp only [pT,sT,pTape]
    rw [pT_stable _ (by omega) (sz (sub e _)) le_rfl,pT_stable _ (t:=r) (by omega) (sz r) le_rfl]

theorem sT_block {e : Te ι} (h : Nf κ e) (l : val κ e < powerLimit)
    (b : Block (pTape π (sub e (eT (top e) (findN (top e) e (sz e) 0))))
      (ω^val κ (sub e (eT (top e) (findN (top e) e (sz e) 0))))) : Block (sT π e) (ω^((ω:O)^val κ e)) := by
  have w := loc_find h
  obtain ⟨_,v⟩ := sub_spec h (eT_spec _ _).1 w.1
  have c := (tow_block (low_top h l) (findN (top e) e (sz e) 0)).opow b (tow_pos _ _)
  rw [←opow_mul,←(eT_spec _ _).2,←opow_add,v] at c
  exact c

theorem pTape_block : ∀ {t : Te ι}, Nf κ t → val κ t < powerLimit → Block (pTape π t) (ω^val κ t) := by
  suffices ∀ k {t : Te ι}, sz t ≤ k → Nf κ t → val κ t < powerLimit → Block (pTape π t) (ω^val κ t) from
    fun {_} h l => this _ le_rfl h l
  intro k
  induction k with
  | zero =>
    intro t s h l
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | pw e r => simp [sz] at s
    | ep f r => simp [sz] at s
  | succ k ih =>
    intro t s h l
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | ep f r =>
      simp only [sz] at s
      have a : Low (some f) := low_top h l
      have b := ih (by omega) h.1 (lt_of_le_of_lt le_add_self l)
      have c := (bot_block a).mul b
      rw [bv,←opow_add] at c
      have e := pTape_cons (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atom] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact c
    | pw e r =>
      simp only [sz] at s
      have le : val κ e < powerLimit := lt_of_le_of_lt
        ((right_le_opow _ one_lt_omega0).trans le_self_add) l
      have b := ih (by omega) h.2.1 (lt_of_le_of_lt le_add_self l)
      have w := loc_find h.1
      obtain ⟨n₀,v⟩ := sub_spec h.1 (eT_spec _ _).1 w.1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have c := (sT_block h.1 le (ih (by omega) n₀ (lt_of_le_of_lt (v ▸ le_add_self) le))).mul b
      rw [←opow_add] at c
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_cons (q ▸ h) h.1,val_cons]
      exact c


structure Lib (U : Pat) (x : O) : Prop where
  block : Block U (ω^x)
  cuts : ∀ ⦃t⦄, Nf κ t → val κ t < x → InPlace U (Calc.initial (pTape π t))

theorem rep_tape {e r : Te ι} (h : Nf κ e) (k : Nf κ r) (l : val κ r < ω^(val κ e+1)) : ∀ n,
    pTape π (rep e n r) = product (RawTransientClosure.copies 4 (sT π e) n) (pTape π r) := by
  intro n
  induction n generalizing r with
  | zero =>
    simp only [rep,RawTransientClosure.copies,product,liftAt,List.nil_append,List.length_nil]
    exact ((List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)).symm
  | succ n ih =>
    have sw : ∀ n, rep e (n+1) r = rep e n (cons e r) := by
      intro n
      induction n with
      | zero => rfl
      | succ n jh => rw [rep,jh]; rfl
    have c := nf_cons h k l
    rw [sw,ih c (head_lt l),pTape_cons c h,copies_step,product_assoc]

/-- Cuts below finitely many copies of a summand block. -/
theorem copies_cuts {e : Te ι} (h : Nf κ e) (b : Block (sT π e) (ω^((ω:O)^val κ e)))
    (p : ∀ ⦃t⦄, Nf κ t → val κ t < ω^val κ e → InPlace (sT π e) (Calc.initial (pTape π t))) :
    ∀ (k : ℕ) ⦃t⦄, Nf κ t → val κ t < ω^val κ e*(k:O) →
      InPlace (RawTransientClosure.copies 4 (sT π e) k) (Calc.initial (pTape π t)) := by
  intro k
  have bk : ∀ k : ℕ, Block (RawTransientClosure.copies 4 (sT π e) k) (ω^((ω:O)^val κ e*(k:O))) := by
    intro k
    induction k with
    | zero => simpa [RawTransientClosure.copies] using unit
    | succ k ih =>
      rw [copies_step,Nat.cast_succ,mul_add_one,opow_add]
      exact ih.mul b
  induction k with
  | zero => intro t _ l; exact absurd l (by simp)
  | succ k ih =>
    intro t n l
    rw [copies_step]
    rcases lt_or_ge (val κ t) (ω^val κ e*(k:O)) with q|q
    · exact .pre (List.prefix_append ..) (ih n q)
    have a := Ordinal.add_sub_cancel_of_le q
    have small : val κ t-ω^val κ e*(k:O) < ω^val κ e := by
      rw [Nat.cast_succ,mul_add_one] at l
      exact lt_of_add_lt_add_left (a.trans_lt l)
    -- the remainder is a term: cut the first copies off
    have peel : ∀ (k : ℕ) {t : Te ι}, Nf κ t → ω^val κ e*(k:O) ≤ val κ t →
        val κ t < ω^(val κ e+1) → ∃ r, Nf κ r ∧ ω^val κ e*(k:O)+val κ r = val κ t := by
      intro k t n q _
      obtain ⟨m,ek⟩ := rep_spec h (r:=z) trivial (opow_pos _ omega0_pos) k
      have ev : val κ (rep e k z) = ω^val κ e*(k:O) := by rw [ek.1]; simp [val]
      obtain ⟨u,v⟩ := sub_spec n m (ev ▸ q)
      exact ⟨_,u,by rw [←ev,v]⟩
    have up : val κ t < ω^(val κ e+1) := by
      refine l.trans ?_
      rw [opow_add_one]
      exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
    obtain ⟨r,nr,er⟩ := peel k n q up
    have rs : val κ r < ω^val κ e := by
      have : val κ r = val κ t-ω^val κ e*(k:O) := add_left_cancel (er.trans a.symm)
      rwa [this]
    have rl : val κ r < ω^(val κ e+1) := rs.trans
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _))
    obtain ⟨nt,et,_⟩ := rep_spec h nr rl k
    obtain rfl := val_inj n nt (by rw [et,er])
    rw [rep_tape h nr rl k]
    have w := InPlace.layered (pivot:=0) (bk k) (p nr rs) b
    rwa [layer_mul,initial_product] at w

