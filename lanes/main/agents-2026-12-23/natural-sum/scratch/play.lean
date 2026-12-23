
variable {P Q : Pat} {us : List CNam} {t d : ℕ}
open CNam

namespace CNam
/-! ## Left first, on names -/

theorem parts_succ (a : CNam) : (a+1).parts = a.parts++[1] := by
  have := parts_add (r:=1) (u:=a) (v:=1) (fun q m => by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is a).2 q m)))
    fun q m => by rw [parts_indec indec_one,List.mem_singleton] at m; exact m.le
  rwa [parts_indec indec_one] at this

/-- **`H_b ∘ H_a` is at most the Hardy function of the natural sum**, at every argument. -/
theorem left_le (a b : CNam) (k : ℕ) : hardy b (hardy a k) ≤ hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,zero_nsum]
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [hardy_succ,nsum_succ,hardy_succ]; exact ih w (lt_succ.mpr le_rfl) _
    | limit => rw [hardy_limit c]; exact (ih _ (fs_lt (limit_iff.mp c).1 k) k).trans (step_hardy c b k).1

/-- Strictly smaller, if some part of `b` is below some part of `a`. -/
theorem left_lt (r : CNam) (hr : r ∈ a.parts) (hq : q ∈ b.parts) (l : q < r) (k : ℕ) : hardy b (hardy a k) < hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,parts_zero] at hr; cases hr
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hardy_succ,nsum_succ,hardy_succ]
      rw [parts_succ] at hr
      rcases List.mem_append.mp hr with h|h
      · exact ih w (lt_succ.mpr le_rfl) h _
      · rw [List.mem_singleton.mp h] at l
        have : (1:CNam) ≤ q := by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is b).2 q hq))
        exact absurd l (not_lt.mpr this)
    | limit =>
      rw [hardy_limit c]
      obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part c
      have s := step_hardy c b k
      by_cases h : hardy (nsum (fs a k) b) k = hardy (nsum a b) k
      · have pm : p ∈ a.parts := by rw [pa]; simp
        have small : ∀ q ∈ a.parts, p ≤ q := fun q m => by
          rw [pa] at m
          rcases List.mem_append.mp m with m|m
          · exact gu q m
          · rw [List.mem_singleton.mp m]
        have := s.2.mp h p pm small q hq
        rw [← h]
        refine ih _ (fs_lt (limit_iff.mp c).1 k) ?_ k
        rw [fa,parts_add gu (part_lt (fs_lt hp.1 k))]
        rw [pa] at hr
        rcases List.mem_append.mp hr with m|m
        · exact List.mem_append_left _ m
        · rw [List.mem_singleton.mp m] at l; exact absurd l (not_lt.mpr this)
      · exact (left_le (fs a k) b k).trans_lt (s.1.lt_of_ne h)

/-- **Three functions**: the run of the ordinal sum `b+a`, first `a` and then `b`, and the natural sum.
If no part of `b` is below the first part of `a`, all three agree at every argument; otherwise both inequalities are strict at every argument. -/
theorem left_first (a b : CNam) (k : ℕ) :
    ((∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k = hardy b (hardy a k) ∧ hardy b (hardy a k) = hardy (nsum a b) k) ∧
    (¬ (∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k < hardy b (hardy a k) ∧ hardy b (hardy a k) < hardy (nsum a b) k) := by
  constructor
  · intro h
    have e := hardy_add h k
    have le := add_le_nsum b a
    refine ⟨e,e.symm.trans ?_⟩
    congr 1
    refine cnt_ext fun q => ?_
    rw [cnt_nsum,cnt_add h fun q m => le_head m]; omega
  · intro h
    push Not at h
    obtain ⟨q,m,l⟩ := h
    have a0 : a ≠ 0 := by rintro rfl; rw [headP_zero] at l; exact absurd l (zero_le' _).not_gt
    refine ⟨?_,left_lt a.leadP (by rw [parts_cons a0]; exact List.mem_cons_self) m l k⟩
    rw [hardy_add_all]
    have e : keepC b a = hiP a.leadP b := rfl
    have z : loP a.leadP b ≠ 0 := fun z => by
      have : q ∈ (loP a.leadP b).parts := by rw [loP_parts]; exact List.mem_filter.mpr ⟨m,by simpa using l⟩
      rw [z,parts_zero] at this; cases this
    nth_rw 2 [← hi_lo a.leadP b]
    rw [e,hardy_add (lead_of_ge (hiP_ge _ b) (loP_lt (headP_indec a0) b).le)]
    refine hardy_strict _ ?_
    have := rows_hardy (loP a.leadP b) (hardy a k)
    have := rowsC_three z
    omega
end CNam

/-! ## Plays on tapes -/

/-- **A play** on finitely many tapes with one counter: at each step any tape that is not at its end makes one step `rstep t d` of a run with the common counter.
`PlayT t d l k n`: some play from the tapes `l` and the counter `k` ends with the counter `n`, all tapes at rule 1. -/
inductive PlayT (t d : ℕ) : List Pat → ℕ → ℕ → Prop
  | done {l : List Pat} (k : ℕ) : (∀ P ∈ l, Raw.case P = .zero) → PlayT t d l k k
  | step (l : List Pat) {P : Pat} (l' : List Pat) {k n : ℕ} : Raw.case P ≠ .zero →
      PlayT t d (l++(rstep t d (P,k)).1::l') (rstep t d (P,k)).2 n → PlayT t d (l++P::l') k n

/-- `P` is a tape of a chain cone and `u` the name of its rank. -/
def Cn (P : Pat) (u : CNam) : Prop := (∃ m, Reaches (family epsStep m) P) ∧ HasRankRaw P u.ord

/-- One step of a run, in names: the name stays and the counter too, or the name is `v+1`, or a limit. -/
theorem cn_step (h : Cn P u) (c : Raw.case P ≠ .zero) (k : ℕ) :
    ∃ v, Cn (rstep 0 0 (P,k)).1 v ∧ ((v = u ∧ (rstep 0 0 (P,k)).2 = k ∧ (Raw.case P = .M ∨ Raw.case P = .del)) ∨
      (u = v+1 ∧ (rstep 0 0 (P,k)).2 = k+1 ∧ Raw.case P = .successor) ∨
      (u.kindC = .limit ∧ v = fs u k ∧ (rstep 0 0 (P,k)).2 = k ∧ Raw.case P = .limit)) := by
  obtain ⟨⟨m,w⟩,r⟩ := h
  have go : ∀ {i Q}, rawStep P i = some Q → ∃ m, Reaches (family epsStep m) Q := fun e => ⟨m,w.trans (.call ⟨_,e⟩)⟩
  cases c' : Raw.case P with
  | zero => exact absurd c' c
  | del =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | del _ r => rw [rstep_del c']; exact ⟨u,⟨go (i:=0) (by simp [rawStep,c']),hx ▸ r⟩,.inl ⟨rfl,rfl,.inr rfl⟩⟩
    | zero h | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | M =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | trans _ e r => rw [rstep_M c' e]; exact ⟨u,⟨go (i:=0) (by simp [rawStep,c',e]),hx ▸ r⟩,.inl ⟨rfl,rfl,.inl rfl⟩⟩
    | zero h | succ h _ | del h _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | successor =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | @succ _ a _ r =>
      have w' : ∃ m, Reaches (family epsStep m) P.dropLast := go (i:=0) (by simp [rawStep,c'])
      obtain ⟨m',w'⟩ := w'
      obtain ⟨v,hv⟩ := name_of w' r
      rw [rstep_succ c']
      exact ⟨v,⟨⟨m',w'⟩,hv ▸ r⟩,.inr (.inl ⟨ord_inj (by rw [← hx,ord_add,ord_one,hv]),rfl,rfl⟩)⟩
    | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | limit =>
    obtain ⟨Q,e⟩ := lim_call c' r k
    have lim := limit_rank ((rootAt epsilon_jump m).1.reached w) c' r
    have ku : u.kindC = .limit := (kindC_spec _ _).mpr lim
    rw [rstep_lim c' e]
    exact ⟨fs u k,⟨go e,fs_any ⟨m,w⟩ c' r e⟩,.inr (.inr ⟨ku,rfl,rfl,rfl⟩)⟩

theorem nsumL_mid (l : List CNam) (u : CNam) (l' : List CNam) : nsumL (l++u::l') = nsum u (nsumL (l++l')) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,nsumL,List.foldr_cons,← nsumL,ih,← nsum_assoc,nsum_comm a u,nsum_assoc]; rfl

theorem forall_mid {l l' : List Pat} (h : List.Forall₂ Cn (l++P::l') us) :
    ∃ vs u vs', us = vs++u::vs' ∧ List.Forall₂ Cn l vs ∧ Cn P u ∧ List.Forall₂ Cn l' vs' := by
  induction l generalizing us with
  | nil => cases h with | cons a b => exact ⟨[],_,_,rfl,.nil,a,b⟩
  | cons A l ih =>
    cases h with
    | cons a b =>
      obtain ⟨vs,u,vs',rfl,x,y,z⟩ := ih b
      exact ⟨_::vs,u,vs',rfl,.cons a x,y,z⟩
theorem forall_mid' {l : List Pat} {vs vs' : List CNam} (h : List.Forall₂ Cn l (vs++u::vs')) :
    ∃ x P y, l = x++P::y ∧ List.Forall₂ Cn x vs ∧ Cn P u ∧ List.Forall₂ Cn y vs' := by
  induction vs generalizing l with
  | nil => cases h with | cons a b => exact ⟨[],_,_,rfl,.nil,a,b⟩
  | cons A vs ih =>
    cases h with
    | cons a b =>
      obtain ⟨x,P,y,rfl,i,j,k⟩ := ih b
      exact ⟨_::x,P,y,rfl,.cons a i,j,k⟩
theorem forall_put {l l' : List Pat} {vs vs' : List CNam} (a : List.Forall₂ Cn l vs) (b : Cn P u) (c : List.Forall₂ Cn l' vs') : List.Forall₂ Cn (l++P::l') (vs++u::vs') := by
  induction a with
  | nil => exact .cons b c
  | cons x _ ih => exact .cons x ih

theorem cn_zero (h : Cn P u) (c : Raw.case P = .zero) : u = 0 := by
  have r := h.2
  exact ord_inj (by rw [hasRankRaw_unique r (.zero c),ord_zero])

/-- **A bound for every strategy.** Finitely many tapes of the chain cones, one counter, rule 3 raises it: every play from `k` ends at most at `H_s(k)`, `s` the natural sum of the ranks. For every `k`. -/
theorem play_le {l : List Pat} (h : List.Forall₂ Cn l us) (p : PlayT 0 0 l k n) : n ≤ hardy (nsumL us) k := by
  induction p generalizing us with
  | done k _ => exact le_hardy _ _
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    have := ih (forall_put x cv z)
    rw [nsumL_mid] at this ⊢
    rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,e,f,-⟩
    · rwa [f,e] at this
    · rw [f] at this; rwa [e,nsum_succ,hardy_succ]
    · rw [f,e] at this; exact this.trans (step_hardy ku _ k).1

/-- **From below**: no play ends before the run of any one of its tapes alone. -/
theorem play_ge {l : List Pat} (h : List.Forall₂ Cn l us) (p : PlayT 0 0 l k n) : k ≤ n ∧ ∀ u ∈ us, hardy u k ≤ n := by
  induction p generalizing us with
  | @done l k z =>
    refine ⟨le_rfl,fun u m => ?_⟩
    obtain ⟨P,m',c⟩ : ∃ P ∈ l, Cn P u := by
      clear z
      induction h with
      | nil => cases m
      | cons a _ ih =>
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,List.mem_cons_self,a⟩
        · obtain ⟨P,i,c⟩ := ih m; exact ⟨P,List.mem_cons_of_mem _ i,c⟩
    rw [cn_zero c (z P m'),hardy_zero]
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    obtain ⟨a,b⟩ := ih (forall_put x cv z)
    have le : k ≤ (rstep 0 0 (P,k)).2 := by rcases g with ⟨-,f,-⟩|⟨-,f,-⟩|⟨-,-,f,-⟩ <;> omega
    refine ⟨le.trans a,fun w m => ?_⟩
    have old : w ∈ vs ∨ w ∈ vs' → hardy w k ≤ n := fun m => ((hardy_strict w).monotone le).trans (b w (by
      rcases m with m|m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)))
    rcases List.mem_append.mp m with m|m
    · exact old (.inl m)
    rcases List.mem_cons.mp m with rfl|m
    · have := b v (by simp)
      rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,e,f,-⟩
      · rwa [f,e] at this
      · rw [f] at this; rwa [e,hardy_succ]
      · rw [f,e] at this; rwa [hardy_limit ku]
    · exact old (.inr m)

/-- A tape that is not at its end takes a call. -/
theorem rstep_call (r : Ranked P) (c : Raw.case P ≠ .zero) (k : ℕ) : StepR rawStep (rstep t d (P,k)).1 P := by
  obtain ⟨x,r⟩ := r
  cases r with
  | zero h => exact absurd h c
  | del h _ => rw [rstep_del h]; exact ⟨0,by simp [rawStep,h]⟩
  | succ h _ => rw [rstep_succ h]; exact ⟨0,by simp [rawStep,h]⟩
  | trans h e _ => rw [rstep_M h e]; exact ⟨0,by simp [rawStep,h,e]⟩
  | lim f q h e _ => have e' : rawStep P k = some (q k) := by simp only [rawStep,h]; exact e k
                     rw [rstep_lim h e']; exact ⟨k,e'⟩

theorem mem_nsumL : ∀ {l : List CNam}, q ∈ (nsumL l).parts ↔ ∃ w ∈ l, q ∈ w.parts := by
  intro l
  induction l with
  | nil => rw [show nsumL [] = 0 from rfl,parts_zero]; simp
  | cons a l ih =>
    rw [nsumL,List.foldr_cons,← nsumL,parts_nsum,(merge_perm _ _).mem_iff,List.mem_append,ih]; simp

/-- **The bound is attained**, for every list of tapes of the chain cones and every `k`: by the plays that always move a tape whose last part is least. -/
theorem play_max {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : PlayT 0 0 l k (hardy (nsumL us) k) := by
  have rk : ∀ {l : List Pat} {us}, List.Forall₂ Cn l us → ∀ P ∈ l, Ranked P := by
    intro l us h P m
    obtain ⟨x,y,rfl⟩ := List.append_of_mem m
    obtain ⟨-,u,-,-,-,c,-⟩ := forall_mid h
    exact ⟨_,c.2⟩
  obtain ⟨acc,-⟩ := list_all l (rk h)
  induction acc generalizing us k with
  | intro l _ ih =>
    by_cases H : ∃ P ∈ l, Raw.case P ≠ .zero ∧ Raw.case P ≠ .limit
    · obtain ⟨P,m,c,c'⟩ := H
      obtain ⟨x,y,rfl⟩ := List.append_of_mem m
      obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
      obtain ⟨v,cv,g⟩ := cn_step hP c k
      have := ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) (rstep 0 0 (P,k)).2
      refine .step x y c ?_
      convert this using 1
      rw [nsumL_mid,nsumL_mid]
      rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨-,-,-,e⟩
      · rw [f,e]
      · rw [f,e,nsum_succ,hardy_succ]
      · exact absurd e c'
    push Not at H
    by_cases Z : ∀ P ∈ l, Raw.case P = .zero
    · have : nsumL us = 0 := by
        rw [← parts_inj,parts_zero,List.eq_nil_iff_forall_not_mem]
        intro q m
        obtain ⟨w,m,n⟩ := mem_nsumL.mp m
        obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
        obtain ⟨x,P,y,rfl,-,hP,-⟩ := forall_mid' h
        rw [cn_zero hP (Z P (by simp)),parts_zero] at n; cases n
      rw [this,hardy_zero]; exact .done k Z
    push Not at Z
    obtain ⟨P0,m0,c0⟩ := Z
    have ne : ∃ p, ∃ w ∈ us, p ∈ w.parts := by
      obtain ⟨x,y,rfl⟩ := List.append_of_mem m0
      obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
      obtain ⟨m,w⟩ := hP.1
      have lim := limit_rank ((rootAt epsilon_jump m).1.reached w) (H P0 m0 c0) hP.2
      have u0 : u ≠ 0 := by rintro rfl; rw [ord_zero] at lim; exact lim.ne_bot rfl
      exact ⟨u.leadP,u,by simp,by rw [parts_cons u0]; exact List.mem_cons_self⟩
    obtain ⟨p,⟨u,mu,mp⟩,least⟩ : ∃ p, (∃ w ∈ us, p ∈ w.parts) ∧ ∀ q, (∃ w ∈ us, q ∈ w.parts) → p ≤ q := by
      have wf : WellFounded ((· < ·) : CNam → CNam → Prop) := wellFounded_lt
      exact ⟨wf.min _ ne,wf.min_mem _ ne,fun q hq => not_lt.mp (wf.not_lt_min _ hq)⟩
    obtain ⟨vs,vs',rfl⟩ := List.append_of_mem mu
    obtain ⟨x,P,y,rfl,hx,hP,hy⟩ := forall_mid' h
    have c : Raw.case P ≠ .zero := fun c => by rw [cn_zero hP c,parts_zero] at mp; cases mp
    obtain ⟨v,cv,g⟩ := cn_step hP c k
    have := ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) (rstep 0 0 (P,k)).2
    refine .step x y c ?_
    convert this using 1
    rw [nsumL_mid,nsumL_mid]
    have cl := H P (by simp) c
    rcases g with ⟨-,-,e|e⟩|⟨-,-,e⟩|⟨ku,e,f,-⟩
    · rw [cl] at e; cases e
    · rw [cl] at e; cases e
    · rw [cl] at e; cases e
    · rw [f,e]
      refine ((step_hardy ku _ k).2.mpr fun p' m' sm q mq => (sm p mp).trans (least q ?_)).symm
      obtain ⟨w,mw,mq⟩ := mem_nsumL.mp mq
      exact ⟨w,by rcases List.mem_append.mp mw with m|m <;> simp [m],mq⟩

/-- **The longest play**: the greatest final counter over all strategies is `H_s(k)`, `s` the natural sum of the ranks. -/
theorem play_greatest {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : IsGreatest {n | PlayT 0 0 l k n} (hardy (nsumL us) k) :=
  ⟨play_max h k,fun _ p => play_le h p⟩

/-! ## Strategies for two tapes -/

/-- Two tapes and the counter. -/
abbrev Duo := Pat × Pat × ℕ
/-- One step number `i` for the strategy `σ`: `true` is the left tape. If the chosen tape is at its end, the other one moves; at the end of both nothing moves. -/
def turn (t d : ℕ) (σ : ℕ → Duo → Bool) (i : ℕ) (s : Duo) : Duo :=
  if Raw.case s.1 ≠ .zero ∧ (σ i s = true ∨ Raw.case s.2.1 = .zero) then ((rstep t d (s.1,s.2.2)).1,s.2.1,(rstep t d (s.1,s.2.2)).2)
  else ((s.1,(rstep t d (s.2.1,s.2.2)).1,(rstep t d (s.2.1,s.2.2)).2))
/-- `n` steps from step number `i` on. -/
def duo (t d : ℕ) (σ : ℕ → Duo → Bool) : ℕ → ℕ → Duo → Duo
  | _,0,s => s
  | i,n+1,s => duo t d σ (i+1) n (turn t d σ i s)
/-- Both tapes are at their end. -/
def BothEnd (s : Duo) : Prop := Raw.case s.1 = .zero ∧ Raw.case s.2.1 = .zero
instance (s : Duo) : Decidable (BothEnd s) := inferInstanceAs (Decidable (_ ∧ _))

theorem turn_over (σ : ℕ → Duo → Bool) (i : ℕ) {s : Duo} (h : BothEnd s) : turn t d σ i s = s := by
  obtain ⟨P,Q,k⟩ := s
  have e : rstep t d (Q,k) = (Q,k) := by simp only [rstep,h.2]
  rw [turn,if_neg fun g => g.1 h.1]; simp only [e]
theorem duo_over (σ : ℕ → Duo → Bool) {s : Duo} (h : BothEnd s) : ∀ n i, duo t d σ i n s = s := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro i; rw [duo,turn_over σ i h,ih]

/-- **Every strategy ends, and is a play.** For any two ranked tapes and any way of counting. -/
theorem duo_ends (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (i k : ℕ) :
    ∃ N, BothEnd (duo t d σ i N (P,Q,k)) ∧ PlayT t d [P,Q] k (duo t d σ i N (P,Q,k)).2.2 := by
  obtain ⟨acc,-⟩ := pair_all p q
  obtain ⟨s,hs⟩ : ∃ s, s = (P,Q) := ⟨_,rfl⟩
  rw [← hs] at acc
  induction acc generalizing P Q i k with
  | intro s _ ih =>
    subst hs
    by_cases o : BothEnd (P,Q,k)
    · exact ⟨0,o,.done k fun R m => by
        rcases List.mem_cons.mp m with rfl|m
        · exact o.1
        · rw [List.mem_singleton.mp m]; exact o.2⟩
    by_cases g : Raw.case P ≠ .zero ∧ (σ i (P,Q,k) = true ∨ Raw.case Q = .zero)
    · have e : turn t d σ i (P,Q,k) = ((rstep t d (P,k)).1,Q,(rstep t d (P,k)).2) := if_pos g
      have c := rstep_call (t:=t) (d:=d) p g.1 k
      obtain ⟨N,a,b⟩ := ih _ (.left Q c) (ranked_on_call c p) q (i+1) (rstep t d (P,k)).2 rfl
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact .step [] [Q] g.1 b⟩
    · have e : turn t d σ i (P,Q,k) = (P,(rstep t d (Q,k)).1,(rstep t d (Q,k)).2) := if_neg g
      have cq : Raw.case Q ≠ .zero := fun cq => by
        by_cases cp : Raw.case P = .zero
        · exact o ⟨cp,cq⟩
        · exact g ⟨cp,.inr cq⟩
      have c := rstep_call (t:=t) (d:=d) q cq k
      obtain ⟨N,a,b⟩ := ih _ (.right P c) p (ranked_on_call c q) (i+1) (rstep t d (Q,k)).2 rfl
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact .step [P] [] cq b⟩

/-- **The final counter of a strategy.** -/
def duoK (t d : ℕ) (σ : ℕ → Duo → Bool) (P Q : Pat) (p : Ranked P) (q : Ranked Q) (k : ℕ) : ℕ :=
  (duo t d σ 0 (Nat.find (p:=fun N => BothEnd (duo t d σ 0 N (P,Q,k))) (by obtain ⟨N,h,-⟩ := duo_ends (t:=t) (d:=d) σ p q 0 k; exact ⟨N,h⟩)) (P,Q,k)).2.2

theorem duo_add (σ : ℕ → Duo → Bool) : ∀ n m i (s : Duo), duo t d σ i (n+m) s = duo t d σ (i+n) m (duo t d σ i n s) := by
  intro n
  induction n with
  | zero => intro m i s; rw [Nat.zero_add]; rfl
  | succ n ih => intro m i s; rw [Nat.succ_add,duo,ih,duo,Nat.add_right_comm]; rfl
/-- Any number of steps after which both tapes are at their end gives the final counter. -/
theorem duoK_eq (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (h : BothEnd (duo t d σ 0 n (P,Q,k))) : duoK t d σ P Q p q k = (duo t d σ 0 n (P,Q,k)).2.2 := by
  have ex : ∃ N, BothEnd (duo t d σ 0 N (P,Q,k)) := ⟨n,h⟩
  have key : ∀ m, Nat.find ex ≤ m → duo t d σ 0 m (P,Q,k) = duo t d σ 0 (Nat.find ex) (P,Q,k) := by
    intro m l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [duo_add,duo_over σ (Nat.find_spec ex)]
  rw [key n (Nat.find_min' ex h)]; rfl
theorem duoK_play (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (k : ℕ) : PlayT t d [P,Q] k (duoK t d σ P Q p q k) := by
  obtain ⟨N,a,b⟩ := duo_ends (t:=t) (d:=d) σ p q 0 k
  rw [duoK_eq σ p q a]; exact b

/-- **Two tapes of the chain cones: a bound for every strategy**, at every `k`; from below the run of each tape alone. -/
theorem duo_le {a b : CNam} (σ : ℕ → Duo → Bool) (p : Cn P a) (q : Cn Q b) (k : ℕ) :
    hardy a k ≤ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ hardy b k ≤ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ≤ hardy (nsum a b) k := by
  have h : List.Forall₂ Cn [P,Q] [a,b] := .cons p (.cons q .nil)
  have g := duoK_play (t:=0) (d:=0) σ ⟨_,p.2⟩ ⟨_,q.2⟩ k
  have e : nsumL [a,b] = nsum a b := by rw [nsumL,List.foldr_cons,List.foldr_cons,List.foldr_nil,nsum_zero]
  exact ⟨(play_ge h g).2 a (by simp),(play_ge h g).2 b (by simp),e ▸ play_le h g⟩

/-- Left first. -/
def leftS : ℕ → Duo → Bool := fun _ _ => true
/-- Alternating, the left tape at steps 0, 2, 4, …; a tape at its end is passed over. -/
def altS : ℕ → Duo → Bool := fun i _ => i%2 == 0

/-- **Left first is the run of `P` and then the run of `Q`**, for all ranked tapes and every way of counting. -/
theorem duo_left (p : Ranked P) (q : Ranked Q) (k : ℕ) : duoK t d leftS P Q p q k = runK t d Q q (runK t d P p k) := by
  have right : ∀ {Q} (q : Ranked Q) i k, ∀ {P}, Raw.case P = .zero → ∃ N, BothEnd (duo t d leftS i N (P,Q,k)) ∧ (duo t d leftS i N (P,Q,k)).2.2 = runK t d Q q k := by
    intro Q ⟨y,q⟩ i k
    have acc := raw_calls_accessible q
    induction acc generalizing y i k with
    | intro Q _ ih =>
      intro P z
      by_cases c : Raw.case Q = .zero
      · exact ⟨0,⟨z,c⟩,by rw [(run_zero _ c k).2]; rfl⟩
      have s := rstep_call (t:=t) (d:=d) ⟨y,q⟩ c k
      obtain ⟨y',q'⟩ := ranked_on_call s ⟨y,q⟩
      have e : turn t d leftS i (P,Q,k) = (P,(rstep t d (Q,k)).1,(rstep t d (Q,k)).2) := if_neg fun g => g.1 z
      obtain ⟨N,a,b⟩ := ih _ s y' q' (i+1) (rstep t d (Q,k)).2 z
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e,b]; exact (run_next ⟨y,q⟩ ⟨y',q'⟩ c rfl).2.symm⟩
  have left : ∀ {P} (p : Ranked P) i k, ∃ N, BothEnd (duo t d leftS i N (P,Q,k)) ∧ (duo t d leftS i N (P,Q,k)).2.2 = runK t d Q q (runK t d P p k) := by
    intro P ⟨x,p⟩ i k
    have acc := raw_calls_accessible p
    induction acc generalizing x i k with
    | intro P _ ih =>
      by_cases c : Raw.case P = .zero
      · rw [(run_zero _ c k).2]; exact right q i k c
      have s := rstep_call (t:=t) (d:=d) ⟨x,p⟩ c k
      obtain ⟨x',p'⟩ := ranked_on_call s ⟨x,p⟩
      have e : turn t d leftS i (P,Q,k) = ((rstep t d (P,k)).1,Q,(rstep t d (P,k)).2) := if_pos ⟨c,.inl rfl⟩
      obtain ⟨N,a,b⟩ := ih _ s x' p' (i+1) (rstep t d (P,k)).2
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact b.trans (congrArg _ (run_next ⟨x,p⟩ ⟨x',p'⟩ c rfl).2.symm)⟩
  obtain ⟨N,a,b⟩ := left p 0 k
  rw [duoK_eq leftS p q a,b]

/-- **In Hardy functions**: left first ends at `H_b(H_a(k))`. -/
theorem duo_left_hardy {a b : CNam} (p : Cn P a) (q : Cn Q b) (k : ℕ) : duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k = hardy b (hardy a k) := by
  rw [duo_left,run_name p.1 p.2,run_name q.1 q.2]

/-- **Left first and the literal sum.** The tape `inflate U D` (rank of `U` plus rank of `D`, `rank_inflate`) has the same run as "first `base++D`, then `U`". No condition on absorption. -/
theorem duo_left_sum {U D : Pat} (u : Valid U) (s : Stable U) (ru : Ranked U) (v : Valid (base++D)) (iso : Isolated D) (rd : Ranked (base++D))
    (r : Ranked (inflate U D)) (k : ℕ) : duoK t d leftS (base++D) U rd ru k = runK t d (inflate U D) r k := by
  rw [duo_left,run_sum u s ru v iso rd r k]

/-- **When left first is the longest play, and when it is the run of the ordinal sum.** `R` is a tape of a chain cone whose rank is `b+a`.
The run of `R` is never longer than left first, and left first is never longer than the longest play. At every `k`: each of the two is an equality exactly if no part of `b` is below the first part of `a`. -/
theorem duo_left_iff {a b : CNam} {R : Pat} (p : Cn P a) (q : Cn Q b) (r : Cn R (b+a)) (k : ℕ) :
    runK 0 0 R ⟨_,r.2⟩ k ≤ duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ≤ hardy (nsum a b) k ∧
    (runK 0 0 R ⟨_,r.2⟩ k = duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ↔ ∀ x ∈ b.parts, a.leadP ≤ x) ∧
    (duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k = hardy (nsum a b) k ↔ ∀ x ∈ b.parts, a.leadP ≤ x) := by
  rw [duo_left_hardy p q,run_name r.1 r.2]
  obtain ⟨h1,h2⟩ := left_first a b k
  by_cases c : ∀ x ∈ b.parts, a.leadP ≤ x
  · obtain ⟨e,f⟩ := h1 c
    exact ⟨e.le,f.le,⟨fun _ => c,fun _ => e⟩,⟨fun _ => c,fun _ => f⟩⟩
  · obtain ⟨e,f⟩ := h2 c
    exact ⟨e.le,f.le,⟨fun g => absurd g e.ne,fun g => absurd g c⟩,⟨fun g => absurd g f.ne,fun g => absurd g c⟩⟩
