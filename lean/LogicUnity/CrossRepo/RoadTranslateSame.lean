import LogicUnity.CrossRepo.RoadTranslate
/-!
# Translations: the same sequences do not suffice without the Bachmann property

* **`same_not_enough`**: two computable systems S and T. T has exactly one element for each rank below ω²+ω, a program for comparison and strict sequences. S has strict sequences, and at each limit of S its sequence is, rank by rank and place by place, the sequence of T at the limit of the same rank. Still no program finds for each element of S the element of T of the same rank.

So in `RoadTranslateTwo.translate_iff` the Bachmann property of T cannot be left out: here entry 1 of each limit of S lies above entry 0 and at entry 1 of the limit of T (`Spans` with places 1, 1), but infinitely many limits of T have the same first entries.
-/
namespace LogicUnity.CrossRepo.RoadTranslateSame
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open LogicUnity.CrossRepo.RoadNamesInfo LogicUnity.CrossRepo.RoadTranslate
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## T: (k+1,n) has rank ω·k+n, and (0,n) has rank ω²+n -/

/-- Entry m of a sequence that climbs by ω until c and then by 1. -/
def ent (c m : ℕ) : ℕ × ℕ := (min m c+1,m-c)
def kT (p : ℕ × ℕ) : Case := if 0 < p.2 then .successor else if p.1 = 1 then .zero else .limit
def nT (p : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := if 0 < p.2 then (p.1,p.2-1) else if p.1 = 0 then (m+1,0) else ent (p.1-2) m
theorem ent_prim : Primrec₂ ent :=
  (Primrec.succ.comp (Primrec.nat_min.comp .snd .fst)).pair (Primrec.nat_sub.comp .snd .fst)
theorem kT_prim : Primrec kT :=
  Primrec.ite (Primrec.nat_lt.comp (.const 0) .snd) (Primrec.const _) (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.const _) (Primrec.const _))
theorem nT_prim : Primrec₂ nT := by
  have a : Primrec fun q : (ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp .fst
  have b : Primrec fun q : (ℕ × ℕ) × ℕ => q.1.2 := Primrec.snd.comp .fst
  exact Primrec.ite (Primrec.nat_lt.comp (.const 0) b) (a.pair (Primrec.nat_sub.comp b (.const 1)))
    (Primrec.ite (Primrec.eq.comp a (.const 0)) ((Primrec.succ.comp .snd).pair (.const 0)) (ent_prim.comp (Primrec.nat_sub.comp a (.const 2)) .snd))
def T : Calls (ℕ × ℕ) := ⟨kT,nT,kT_prim.to_comp,nT_prim.to_comp⟩
/-- The rank. -/
noncomputable def ρ (p : ℕ × ℕ) : O := (if p.1 = 0 then ω*ω else ω*((p.1-1 : ℕ) : O))+(p.2 : O)

theorem sup_ent (c : ℕ) : ⨆ m, ρ (ent c m) = ω*((c+1 : ℕ) : O) := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    have h : ω*((min m c : ℕ) : O)+((m-c : ℕ) : O) < ω*((min m c : ℕ) : O)+ω := (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
    have e : ω*((min m c : ℕ) : O)+ω = ω*((min m c+1 : ℕ) : O) := by push_cast; rw [mul_add,mul_one]
    simp only [ρ,ent,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact (h.trans_le (e ▸ mul_le_mul_right (by exact_mod_cast (show min m c+1 ≤ c+1 by omega)) ω)).le
  · push_cast
    rw [mul_add,mul_one]
    refine (add_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun b hb => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hb
    refine le_trans (le_of_eq ?_) (Ordinal.le_iSup (fun m => ρ (ent c m)) (c+n))
    simp [ρ,ent]
theorem sup_top : ⨆ m : ℕ, ρ (m+1,0) = ω*ω := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    simp only [ρ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.cast_zero,add_zero]
    exact mul_le_mul_right (natCast_lt_omega0 m).le ω
  · refine (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun b hb => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hb
    refine le_trans (le_of_eq ?_) (Ordinal.le_iSup (fun m : ℕ => ρ (m+1,0)) n)
    simp [ρ]

theorem T_rank : ∀ p, T.Rank p (ρ p) := by
  have up {k : ℕ} (h : T.Rank (k,0) (ρ (k,0))) : ∀ n, T.Rank (k,n) (ρ (k,n)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      have e : ρ (k,n+1) = ρ (k,n)+1 := by simp only [ρ]; rw [Nat.cast_succ n,add_assoc]
      rw [e]; exact .succ (by simp [T,kT]) (by simpa [T,nT] using ih)
  have low : ∀ k n, T.Rank (k+1,n) (ρ (k+1,n)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine up ?_
      cases k with
      | zero => have : ρ (1,0) = 0 := by simp [ρ]
                rw [show 0+1 = 1 from rfl,this]; exact .zero (by simp [T,kT])
      | succ k =>
        have h := Calls.Rank.lim (S := T) (x := (k+1+1,0)) (fun m => ρ (ent k m)) (by simp [T,kT]) fun m => by
          have := ih (min m k) (by omega) (m-k)
          simpa [T,nT,ent] using this
        rw [sup_ent] at h
        simpa [ρ] using h
  rintro ⟨k,n⟩
  cases k with
  | succ k => exact low k n
  | zero =>
    refine up ?_ n
    have h := Calls.Rank.lim (S := T) (x := (0,0)) (fun m => ρ (m+1,0)) (by simp [T,kT]) fun m => by simpa [T,nT] using low m 0
    rw [sup_top] at h
    simpa [ρ] using h

/-- The program for comparison. -/
def cT (p q : ℕ × ℕ) : Prop := p.1 = q.1 ∧ p.2 < q.2 ∨ p.1 ≠ q.1 ∧ (q.1 = 0 ∨ p.1 ≠ 0 ∧ p.1 < q.1)
theorem cT_prim : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => cT q.1 q.2 := by
  have a : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 := Primrec.fst.comp .fst
  have b : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 := Primrec.fst.comp .snd
  have e : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1 := Primrec.eq.comp a b
  exact (e.and (Primrec.nat_lt.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).or
    (e.not.and ((Primrec.eq.comp b (.const 0)).or ((PrimrecPred.not (Primrec.eq.comp a (.const 0))).and (Primrec.nat_lt.comp a b))))
theorem cT_lt {p q : ℕ × ℕ} (h : cT p q) : ρ p < ρ q := by
  obtain ⟨k,m⟩ := p; obtain ⟨l,n⟩ := q
  have block (i j : ℕ) (r : O) (h : ω*((i+1 : ℕ) : O) ≤ r) : ω*(i : O)+(j : O) < r := by
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 j)) (le_trans (le_of_eq ?_) h)
    push_cast; rw [mul_add,mul_one]
  rcases h with ⟨h,u⟩ | ⟨h,u⟩
  · simp only at h u; subst h; simpa [ρ] using u
  · simp only at h u
    have pk : k ≠ 0 := by rcases u with u | u <;> omega
    simp only [ρ,pk,if_false]
    refine (block _ _ _ ?_).trans_le le_self_add
    split_ifs with z
    · exact mul_le_mul_right (natCast_lt_omega0 _).le ω
    · exact mul_le_mul_right (by exact_mod_cast (show k-1+1 ≤ l-1 by omega)) ω
theorem cT_iff (p q : ℕ × ℕ) : cT p q ↔ ρ p < ρ q := by
  refine ⟨cT_lt,fun h => ?_⟩
  by_contra n
  by_cases e : p = q
  · exact h.ne (by rw [e])
  · have : cT q p := by
      have e' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun i => e (Prod.ext i.1 i.2)
      simp only [cT] at n ⊢; omega
    exact h.not_gt (cT_lt this)
theorem ρ_inj {p q : ℕ × ℕ} (h : ρ p = ρ q) : p = q := by
  have a := mt (cT_iff p q).mp h.not_lt; have b := mt (cT_iff q p).mp h.not_gt
  simp only [cT] at a b
  exact Prod.ext (by omega) (by omega)

/-! ## S: T and one limit for each program -/

/-- For how many i < m program e has not ended at step i. -/
def run (e : ℕ) (m : ℕ) : ℕ := Nat.rec 0 (fun i c => c+if ended e i = true then 0 else 1) m
theorem run_prim : Primrec₂ run := by
  refine Primrec.nat_rec (f := fun _ : ℕ => 0) (g := fun (e : ℕ) (q : ℕ × ℕ) => q.2+if ended e q.1 = true then 0 else 1) (.const 0) ?_
  exact Primrec.nat_add.comp (Primrec.snd.comp .snd) (Primrec.ite (Primrec.eq.comp (ended_prim.comp (Primrec.fst.pair (Primrec.fst.comp .snd))) (.const true)) (.const 0) (.const 1))
theorem run_free {e : ℕ} (h : ¬ H e) : ∀ m, run e m = m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show run e m+(if ended e m = true then 0 else 1) = _; rw [if_neg fun k => h ⟨m,k⟩,ih]
theorem run_end {e s : ℕ} (h : ended e s = true) (l : ∀ i < s, ¬ ended e i = true) : ∀ m, run e m = min m s := by
  intro m
  induction m with
  | zero => simp [run]
  | succ m ih =>
    show run e m+(if ended e m = true then 0 else 1) = _
    rw [ih]
    by_cases k : m < s
    · rw [if_neg (l m k)]; omega
    · rw [if_pos (ended_mono (not_lt.mp k) h)]; omega

/-- (0,p) is the element p of T. The limit (e+1,_) climbs by ω until program e ends, and from there on by 1. -/
def S : Calls (ℕ × ℕ × ℕ) where
  kind x := if x.1 = 0 then kT x.2 else .limit
  next x m := (0,if x.1 = 0 then nT x.2 m else (run (x.1-1) m+1,m-run (x.1-1) m))
  kind_comp := (Primrec.ite (Primrec.eq.comp Primrec.fst (.const 0)) (kT_prim.comp .snd) (Primrec.const _)).to_comp
  next_comp := by
    have r : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => run (q.1.1-1) q.2 := run_prim.comp (Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1)) .snd
    exact ((Primrec.const 0).pair (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (.const 0)) (nT_prim.comp (Primrec.snd.comp .fst) .snd)
      ((Primrec.succ.comp r).pair (Primrec.nat_sub.comp .snd r)))).to_comp

theorem S_low {p : ℕ × ℕ} {r : O} (h : T.Rank p r) : S.Rank (0,p) r := by
  induction h with
  | zero k => exact .zero (by simpa [S,T] using k)
  | del k _ ih => exact .del (by simpa [S,T] using k) (by simpa [S,T] using ih)
  | trans k _ ih => exact .trans (by simpa [S,T] using k) (by simpa [S,T] using ih)
  | succ k _ ih => exact .succ (by simpa [S,T] using k) (by simpa [S,T] using ih)
  | lim f k _ ih => exact .lim f (by simpa [S,T] using k) fun m => by simpa [S,T] using ih m

open Classical in
/-- The limit of T that belongs to program e. -/
noncomputable def goal (e : ℕ) : ℕ × ℕ := if h : H e then (Nat.find h+2,0) else (0,0)
theorem goal_kind (e : ℕ) : T.kind (goal e) = .limit := by unfold goal; split_ifs <;> simp [T,kT]
theorem goal_next (e m : ℕ) (q : ℕ × ℕ) : S.next (e+1,q) m = (0,T.next (goal e) m) := by
  classical
  unfold goal; split_ifs with h
  · have := run_end (Nat.find_spec h) (fun i l => Nat.find_min h l) m
    simp only [S,T,nT,ent,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,lt_irrefl,this]
    exact congrArg (Prod.mk 0) (Prod.ext rfl (by simp only; omega))
  · simp [S,T,nT,run_free h m]
theorem S_goal (e : ℕ) (q : ℕ × ℕ) : S.Rank (e+1,q) (ρ (goal e)) := by
  have k := goal_kind e
  have h := T_rank (goal e)
  generalize ρ (goal e) = r at h
  cases h with
  | lim f _ h => exact .lim f (by simp [S]) fun m => by rw [goal_next]; exact S_low (h m)
  | zero c => rw [k] at c; cases c
  | del c _ => rw [k] at c; cases c
  | succ c _ => rw [k] at c; cases c
  | trans c _ => rw [k] at c; cases c

/-- Each limit of S has a limit of T with the same rank and, place by place, the same ranks in its sequence. -/
theorem same {x : ℕ × ℕ × ℕ} (h : S.kind x = .limit) : ∃ y, T.kind y = .limit ∧ (∀ r, S.Rank x r ↔ T.Rank y r) ∧ ∀ m r, S.Rank (S.next x m) r ↔ T.Rank (T.next y m) r := by
  have eq {x : ℕ × ℕ × ℕ} {y : ℕ × ℕ} (h : S.Rank x (ρ y)) (r : O) : S.Rank x r ↔ T.Rank y r :=
    ⟨fun k => h.unique k ▸ T_rank y,fun k => (T_rank y).unique k ▸ h⟩
  obtain ⟨e,p⟩ := x
  cases e with
  | zero => exact ⟨p,by simpa [S,T] using h,eq (S_low (T_rank p)),fun m => eq (by
      have : S.next (0,p) m = (0,T.next p m) := by simp [S,T]
      rw [this]; exact S_low (T_rank _))⟩
  | succ e => exact ⟨goal e,goal_kind e,eq (S_goal e p),fun m => eq (by rw [goal_next]; exact S_low (T_rank _))⟩

theorem T_strict : T.Strict := by
  intro x f k h
  have e : f = fun m => ρ (T.next x m) := funext fun m => (h m).unique (T_rank _)
  rw [e]
  refine strictMono_nat_of_lt_succ fun m => cT_lt ?_
  obtain ⟨a,b⟩ := x
  have hb : b = 0 := by by_contra hb; simp [T,kT,Nat.pos_of_ne_zero hb] at k
  subst hb
  by_cases ha : a = 0
  · simp [T,nT,cT,ha]
  · simp only [T,nT,lt_irrefl,if_false,ha,ent,cT]; omega

/-- **The same sequences do not suffice.** -/
theorem same_not_enough :
    ((∀ y, ∃ a, T.Rank y a) ∧ (∀ y z a, T.Rank y a → T.Rank z a → y = z) ∧ T.Strict ∧ ∃ l : ℕ × ℕ → ℕ × ℕ → Bool, Computable₂ l ∧ ∀ y z a b, T.Rank y a → T.Rank z b → (l y z = true ↔ a < b)) ∧
    ((∀ x, ∃ a, S.Rank x a) ∧ S.Strict) ∧
    (∀ x, S.kind x = .limit → ∃ y, T.kind y = .limit ∧ (∀ r, S.Rank x r ↔ T.Rank y r) ∧ ∀ m r, S.Rank (S.next x m) r ↔ T.Rank (T.next y m) r) ∧
    ¬ ∃ f : ℕ × ℕ × ℕ →. ℕ × ℕ, Partrec f ∧ ∀ x r, S.Rank x r → ∃ y ∈ f x, T.Rank y r := by
  classical
  refine ⟨⟨fun y => ⟨_,T_rank y⟩,fun y z a hy hz => ρ_inj ((T_rank y).unique hy |>.trans ((T_rank z).unique hz).symm),T_strict,?_⟩,⟨?_,?_⟩,fun _ => same,?_⟩
  · refine ⟨fun y z => decide (cT y z),cT_prim.decide.to_comp,fun y z a b hy hz => ?_⟩
    rw [decide_eq_true_eq,cT_iff,(T_rank y).unique hy,(T_rank z).unique hz]
  · rintro ⟨e,p⟩
    cases e with
    | zero => exact ⟨_,S_low (T_rank p)⟩
    | succ e => exact ⟨_,S_goal e p⟩
  · intro x f k h
    obtain ⟨y,ly,_,e⟩ := same k
    exact T_strict y f ly fun m => (e m _).mp (h m)
  · rintro ⟨f,cf,hf⟩
    let g : ℕ →. ℕ := fun e => (f (e+1,0,0)).map Prod.fst
    have cg : Partrec g := (cf.comp (Computable.succ.pair (.const (0,0)))).map (Computable.fst.comp .snd).to₂
    have hg (e : ℕ) : (goal e).1 ∈ g e := by
      obtain ⟨y,m,h⟩ := hf _ _ (S_goal e (0,0))
      obtain rfl := ρ_inj ((T_rank y).unique h)
      exact Part.mem_map _ m
    have c : Computable fun e => (goal e).1 := Partrec.of_eq_tot cg hg
    have d : Computable fun e : Code => decide (0 < (goal (Encodable.encode e)).1) := Primrec.nat_lt.decide.to_comp.comp (.const 0) (c.comp .encode)
    refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr ⟨_,d,?_⟩)
    funext e
    rw [decide_eq_true_eq]
    have out : H (Encodable.encode e) ↔ (e.eval 0).Dom := by rw [H,ended_iff,Denumerable.ofNat_encode]
    rw [← out,goal]
    split_ifs with h <;> simp [h]

end LogicUnity.CrossRepo.RoadTranslateSame

#print axioms LogicUnity.CrossRepo.RoadTranslateSame.same_not_enough
