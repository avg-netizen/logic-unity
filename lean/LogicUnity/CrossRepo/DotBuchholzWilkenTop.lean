import LogicUnity.CrossRepo.DotBuchholzWilken
import LogicUnity.CrossRepo.Wilken2021OneInf
import Mathlib.SetTheory.Ordinal.FixedPoint

namespace LogicUnity.CrossRepo.DotBuchholzWilken
open Ordinal Order Wilken2021
open scoped Ordinal

theorem C_extend_back {Ω N v a x} (h : C Ω N v a x) 
    (l : IsSuccLimit a) : ∃ b<a, C Ω N v b x := by
  have w := C_iff.1 h
  clear h
  induction w with
  | low d => exact ⟨0,l.bot_lt,C_low d⟩
  | add _ _ ih jh =>
    obtain ⟨b,t,w⟩ := ih
    obtain ⟨c,k,z⟩ := jh
    exact ⟨max b c, max_lt t k,C_add (C_mono w le_rfl (le_max_left _ _))
      (C_mono z le_rfl (le_max_right _ _))⟩
  | @call u x n xa g hx ih =>
    obtain ⟨b,t,w⟩ := ih
    exact ⟨max b (x+1),max_lt t (by simpa only [succ_eq_add_one] using l.succ_lt xa),
      C_call n ((lt_add_one _).trans_le (le_max_right _ _)) g (C_mono w le_rfl (le_max_left _ _))⟩

theorem psi_succ (L : Ladder Ω) {N v a} (V : v<N) (A : C Ω N v a a) :
    psi Ω N v (a+1) = psi Ω N v a * ω := by
  let p := psi Ω N v a
  have pp : 0<p := (L.pos _).trans_le (Omega_le_psi L)
  have P : IsPrincipal (·+·) (p*ω) := by
    rcases isPrincipal_add_iff_zero_or_omega0_opow.1 (psi_principal L (N:=N) (v:=v) (a:=a))
    with e|⟨r,e⟩
    · exact (pp.ne' e).elim
    · rw [show p = ω^r from e.symm,←opow_add_one]; exact isPrincipal_add_omega0_opow _
  have rise : p < p*ω := by
    simpa only [mul_one] using (isNormal_mul_right pp).strictMono one_lt_omega0
  have upper {x} (h : C Ω N v (a+1) x) (l : x < Ω (v+1)) : x < p*ω := by
    have H := C_iff.1 h
    clear h
    induction H with
    | low q => exact (q.trans_le (Omega_le_psi L)).trans rise
    | add _ _ ih jh => exact P (ih (le_self_add.trans_lt l)) (jh (le_add_self.trans_lt l))
    | @call u x n ax g h ih =>
      change psi Ω N u x < _ at l ⊢
      have uv : u≤v := by
        by_contra e
        exact l.not_ge ((L.strictMono.monotone (by omega : v+1≤u)).trans (Omega_le_psi L))
      rcases uv.lt_or_eq with z|rfl
      · exact ((psi_lt L).trans_le ((L.strictMono.monotone z).trans (Omega_le_psi L))).trans rise
      · have le : x≤a := by simpa only [←succ_eq_add_one,lt_succ_iff] using ax
        exact (psi_mono le).trans_lt rise
  refine le_antisymm ?_ ?_
  · apply le_of_not_gt
    intro h
    exact (lt_irrefl _) (upper (lt_psi_mem h) (h.trans (psi_lt L)))
  · have hp : C Ω N v (a+1) p := C_call V (lt_add_one _) A (C_mono A le_rfl (lt_add_one _).le)
    have all (n : ℕ) : C Ω N v (a+1) (p*(n:O)) ∧ p*(n:O)<Ω (v+1) := by
      induction n with
      | zero => simpa only [Nat.cast_zero,mul_zero] using
          (show C Ω N v (a+1) 0 ∧ 0 < Ω (v+1) from ⟨C_low (L.pos v),L.pos _⟩)
      | succ n ih =>
        rw [Nat.cast_succ,mul_add,mul_one]
        exact ⟨C_add ih.1 hp,L.principal _ ih.2 (psi_lt L)⟩
    rw [←iSup_natCast, (isNormal_mul_right pp).map_iSup bddAbove_of_small]
    exact Ordinal.iSup_le fun n=>(mem_lt_psi L (all n).1 (all n).2).le

noncomputable def F (c a : O) : O := ω^(c+a)
noncomputable def d (c : O) : O := nfp (F c) 0

theorem F_normal (c : O) : IsNormal (F c) :=
  (isNormal_opow one_lt_omega0).comp (isNormal_add_right c)
theorem F_gt {c a : O} (h : a<d c) : a<F c a := by
  refine lt_of_le_of_ne (F_normal c).strictMono.le_apply ?_
  intro e
  exact h.not_ge (nfp_le_fp (F_normal c).monotone zero_le e.ge)

theorem psi_initial_exponential (L : Ladder Ω) {N v : ℕ} (V : v<N)
    {c : O} (base : Ω v = ω^c) :
    ∀ a<d c, C Ω N v a a ∧ psi Ω N v a = F c a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have earlier : ∀ b<a, C Ω N v b b ∧ psi Ω N v b = F c b := fun b l=>ih b l (l.trans ha)
    have admitted : C Ω N v a a := by
      obtain ⟨xs,e,D,P⟩ := parts_ex a
      have all : ∀ x∈xs,C Ω N v a x := by
        intro x hx
        have hxa : x≤a := (head_le_sumL hx).trans_eq e
        by_cases low : x<Ω v
        · exact C_low low
        · have pp := P x hx
          rcases isPrincipal_add_iff_zero_or_omega0_opow.1 pp.2 with z|⟨k,kx⟩
          · exact (pp.1.ne' z).elim
          · change ω^k = x at kx
            have ck : c≤k := by
              rw [base,←kx] at low
              exact ((isNormal_opow one_lt_omega0).strictMono.le_iff_le).1 (le_of_not_gt low)
            let b := k-c
            have ke : F c b = x := by
              change ω^(c+(k-c))=x
              rw [Ordinal.add_sub_cancel_of_le ck,kx]
            have l : b<a := by
              by_contra h
              exact (F_gt ha).not_ge (((F_normal c).monotone (le_of_not_gt h)).trans (ke.le.trans hxa))
            obtain ⟨g,w⟩ := earlier b l
            rw [←ke,←w]
            exact C_call V l g (C_mono g le_rfl l.le)
      have total : ∀ ys : List O, (∀ y∈ys,C Ω N v a y) → C Ω N v a (sumL ys) := by
        intro ys S
        induction ys with
        | nil => exact C_low (L.pos _)
        | cons x xs I =>
          exact C_add (S _ List.mem_cons_self) (I fun y m=>S y (List.mem_cons_of_mem _ m))
      exact e ▸ total xs all
    refine ⟨admitted,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨b,rfl⟩|l
    · rw [psi_zero L,base,F,add_zero]
    · have h : b<succ b := lt_succ b
      obtain ⟨g,e⟩ := earlier b h
      rw [succ_eq_add_one,psi_succ L V g,e,F,F,←opow_add_one,add_assoc]
    · apply le_antisymm
      · apply le_of_forall_lt
        intro x hx
        obtain ⟨b,ba,hb⟩ := C_extend_back (lt_psi_mem hx) l
        exact ((mem_lt_psi L hb (hx.trans (psi_lt L))).trans_eq (earlier b ba).2).trans_le
          ((F_normal c).monotone ba.le)
      · apply le_of_not_gt
        intro h
        obtain ⟨b,ba,hb⟩ := ((F_normal c).lt_iff_exists_lt l).1 h
        exact hb.not_ge (((earlier b ba).2).symm ▸ psi_mono ba.le)


/-- The two published collapses agree on their full common top
exponential interval, not just at the first tower input. -/
theorem top_theta_psi (L : Ladder Ω) {v : ℕ} {c : O} (base : Ω v = ω^c) :
    ∀ a<d c, theta Ω (v+1) v a = psi Ω (v+1) v a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    let q := psi Ω (v+1) v a
    let T := theta Ω (v+1)
    let E := C Ω (v+1) v a
    have dom : C Ω (v+1) v a a := (psi_initial_exponential L (Nat.lt_succ_self v) base a ha).1
    have fromB {x} (H : E x) (b : O) : Wilken2021.C Ω (v+1) v a b x := by
      have W := C_iff.1 H
      clear H
      induction W with
      | low h => exact .lowΩ h
      | add _ _ p r => exact .add p r
      | @call u x hu lt g h p =>
        by_cases uv : u<v
        · exact .lowΩ ((psi_lt L).trans_le (L.strictMono.monotone uv))
        · have e : u=v := by omega
          subst u
          change Wilken2021.C Ω (v+1) v a b (psi Ω (v+1) v x)
          rw [←ih x lt (lt.trans ha)]
          exact .self lt p
    have fromW {x} (h : Wilken2021.C Ω (v+1) v a q x) : E x := by
      show C Ω (v+1) v a x
      induction h with
      | lowΩ t => exact C_low t
      | lowβ t => exact lt_psi_mem t
      | add _ _ p r => exact C_add p r
      | high x y _ _ _ => omega
      | @self b l _ w =>
        have W := (psi_initial_exponential L (Nat.lt_succ_self v) base b (l.trans ha)).1
        change C Ω (v+1) v a (theta Ω (v+1) v b)
        rw [ih b l (l.trans ha)]
        exact C_call (Nat.lt_succ_self v) l W w
    have upper : theta Ω (v+1) v a ≤ q :=
      theta_le_of_candidate (Nat.lt_succ_self v)
        ⟨psi_lt L,fun x h t=>mem_lt_psi L (fromW h) t,fromB dom q⟩
    have Tlt := upper.trans_lt (psi_lt L)
    refine upper.antisymm (le_of_not_gt fun h=>?_ )
    have H := fromB (lt_psi_mem h) (theta Ω (v+1) v a)
    exact theta_not_mem (Nat.lt_succ_self v) Tlt H

theorem top_iterate (L : Ladder Ω) {v c} (base : Ω v=ω^c) (k : ℕ) :
    (theta Ω (v+1) v)^[k] 0 = (F c)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    have start : 0 < F c 0 := opow_pos _ omega0_pos
    have lt : (F c)^[k] 0 < d c := iterate_lt_nfp (F_normal c).strictMono start k
    rw [top_theta_psi L base _ lt,(psi_initial_exponential L (Nat.lt_succ_self v) base _ lt).2]

/-- The top of every Wilken finite tower is exactly the first fixed
point of the same principal-exponential law as guarded Buchholz. -/
theorem top_thetaSup_eq (L : Ladder Ω) {v c} (base : Ω v=ω^c) :
    thetaSup Ω (v+1) v = d c := by
  unfold thetaSup d
  rw [←iSup_iterate_eq_nfp]
  congr 1
  funext k
  rw [bigTheta_top (not_lt_of_ge le_rfl),top_iterate L base]


theorem d_lt_next (L : Ladder Ω) {v c} (base : Ω v=ω^c) : d c < Ω (v+1) := by
  rw [←top_thetaSup_eq L base]
  exact thetaSup_lt L (Nat.lt_succ_self v)

theorem d_principal (c : O) : IsPrincipal (·+·) (d c) := by
  rw [←show F c (d c) = d c from nfp_fp (F_normal c) _]
  exact isPrincipal_add_omega0_opow _

/-- The same top symbol first diverges at the first fixed point:
the guarded Buchholz hull stops introducing new top arguments there. -/
theorem top_psi_plateau (L : Ladder Ω) {v c} (base : Ω v=ω^c) {a : O} (ha : d c≤a) :
    psi Ω (v+1) v a = d c := by
  have oD : Ω v < d c := by
    have f0 : F c 0 < d c := by
      exact (apply_lt_nfp (F_normal c)).2 (iterate_lt_nfp (F_normal c).strictMono
        (opow_pos _ omega0_pos) 0)
    simpa only [F,add_zero,←base] using f0
  have small {x} (H : C Ω (v+1) v a x) : x<d c := by
    have hh := C_iff.1 H
    clear H
    induction hh with
    | low l => exact l.trans oD
    | add _ _ ihr ihs => exact d_principal c ihr ihs
    | @call u x un l g h ih =>
      have uv := Nat.le_of_lt_succ un
      rcases uv.lt_or_eq with lt|e
      · exact (psi_lt L).trans_le ((L.strictMono.monotone lt).trans oD.le)
      · subst u
        change psi Ω (v+1) v x < d c
        rw [(psi_initial_exponential L (Nat.lt_succ_self v) base x ih).2]
        exact (apply_lt_nfp (F_normal c)).2 ih
  refine le_antisymm ?_ ?_
  · apply le_of_not_gt
    intro l
    exact (lt_irrefl _) (small (lt_psi_mem l))
  · change nfp (F c) 0 ≤ _
    rw [←iSup_iterate_eq_nfp]
    apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => exact zero_le
    | succ n =>
      have h := iterate_lt_nfp (F_normal c).strictMono (opow_pos _ omega0_pos) n
      rw [Function.iterate_succ_apply',←(psi_initial_exponential L (Nat.lt_succ_self v) base _ h).2]
      exact psi_mono (h.le.trans ha)

theorem first_top_disagreement (L : Ladder Ω) {v c} (base : Ω v=ω^c) :
    psi Ω (v+1) v (d c) = d c ∧ d c < theta Ω (v+1) v (d c) :=
  ⟨top_psi_plateau L base le_rfl,lt_theta (Nat.lt_succ_self v) L (d_lt_next L base)⟩

/-- Allowing the next symbol supplies exactly the first new high
argument and forces the first new low principal jump. -/
theorem fresh_high_step (L : Ladder Ω) {v c} (base : Ω v=ω^c) :
    psi Ω (v+2) v (Ω (v+1)) = d c ∧
      psi Ω (v+2) v (Ω (v+1)+1) = d c * ω := by
  have e : psi Ω (v+2) v (Ω (v+1)) = d c := by
    rw [(semantic_horizon L (K:=v+2) (M:=v+1) (r:=v+1) (by omega) le_rfl _ le_rfl).2 v (by omega)]
    exact top_psi_plateau L base (d_lt_next L base).le
  have h : C Ω (v+2) v (Ω (v+1)) (Ω (v+1)) := by
    have w : C Ω (v+2) v (Ω (v+1)) (psi Ω (v+2) (v+1) 0) :=
      C_call (by omega) (L.pos _) (C_low (L.pos _)) (C_low (L.pos _))
    simpa only [psi_zero L] using w
  exact ⟨e,by rw [psi_succ L (by omega) h,e]⟩

#print axioms psi_succ
#print axioms psi_initial_exponential
#print axioms top_theta_psi
#print axioms top_thetaSup_eq
#print axioms first_top_disagreement
#print axioms fresh_high_step
end LogicUnity.CrossRepo.DotBuchholzWilken

