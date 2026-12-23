import LogicUnity.CrossRepo.RoadCrossRootAnyFlat

/-!
# CROSS-ROOT: several rows to one cut

After the row to the cut come more rows, each to the cut or to one of the enclosing starts, in any order.
`Moves.rep`: with `m` rows to the cut in all, the last row being one of them, the exponent is the tower
over `ω^m`; the rows to the enclosing starts do not matter. The cut is treated as a start of its own.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {k j N : ℕ} {rs : List ℕ} {f g u : O → O} {x y z e : O} {b : ℕ → Pat} {I : ℕ → List Itm}

/-! ## Rows to any open start -/

/-- A row to the open start number `t`; the piece's own start is number 0. -/
def rowP (t : ℕ) (V : Pc) : Pc := fun rs i => V rs i ++ [nodeRow ((i::rs).getD t 0) (i+(V rs i).length)]

noncomputable def rt : (k t : ℕ) → Sem (k+1) → Sem (k+1)
  | _, 0, F => limS F
  | 0, _+1, F => F
  | k+1, t+1, F => fun T0 => rt k t (F T0)

theorem Mv.rowTo : ∀ {t k : ℕ} {V : Pc} {F : Sem (k+1)}, t ≤ k → Mv k V F → Mv k (rowP t V) (rt k t F)
  | 0, k, V, F, _, h => by
    have q := h.clo
    cases k <;> exact q
  | t+1, k+1, V, F, l, h => by
    refine ⟨⟨fun _ _ => by rw [rowP,List.length_append]; exact Nat.succ_pos _,
      fun {rs j c} lr g hc cj d => ?_⟩,fun S0 T0 h0 => ?_⟩
    · have n := h.1.len lr g hc cj d
      have lt : t < rs.length := by omega
      have e1 : (j::rs).getD (t+1) 0 = rs[t] := by
        rw [List.getD_cons_succ,List.getD_eq_getElem _ _ lt]
      have e2 : ((j+d)::rs.map (sh c d)).getD (t+1) 0 = sh c d rs[t] := by
        rw [List.getD_cons_succ,List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),
          List.getElem_map]
      have a := g.low _ (List.getElem_mem lt)
      have b := g.lt _ (List.getElem_mem lt)
      rw [rowP,lift_append,h.1.shift lr g hc cj d,e1,lift_row (by omega) (by omega) (by omega),rowP,n,e2,
        show j+(V rs j).length+d = j+d+(V rs j).length by omega]
    · have e : app S0 (rowP (t+1) V) = rowP t (app S0 V) := by
        funext rs i
        simp only [app,rowP,List.length_append,List.append_assoc,Nat.add_assoc,List.getD_cons_succ]
      rw [e]
      exact Mv.rowTo (Nat.le_of_succ_le_succ l) (h.2 S0 T0 h0)

/-- Several rows. -/
def seqP : List ℕ → Pc → Pc
  | [], V => V
  | t::l, V => seqP l (rowP t V)
noncomputable def seqF (k : ℕ) : List ℕ → Sem (k+1) → Sem (k+1)
  | [], F => F
  | t::l, F => seqF k l (rt k t F)
def trR (st : List ℕ) : List ℕ → ℕ → Pat
  | [], _ => []
  | t::l, p => nodeRow (st.getD t 0) p :: trR st l (p+1)

theorem Mv.seq : ∀ {l : List ℕ} {V : Pc} {F : Sem (k+1)}, (∀ t ∈ l, t ≤ k) → Mv k V F →
    Mv k (seqP l V) (seqF k l F)
  | [], _, _, _, h => h
  | t::l, _, _, q, h => Mv.seq (l:=l) (fun s m => q s (List.mem_cons_of_mem _ m))
      (Mv.rowTo (q t List.mem_cons_self) h)

theorem seqP_rows : ∀ (l : List ℕ) (V : Pc) (rs : List ℕ) (i : ℕ), seqP l V rs i =
    V rs i ++ trR (i::rs) l (i+(V rs i).length)
  | [], V, rs, i => by rw [seqP,trR,List.append_nil]
  | t::l, V, rs, i => by
    rw [seqP,seqP_rows l,trR,rowP,List.length_append,List.append_assoc,← Nat.add_assoc]; rfl

/-! ## Values -/

section
variable (h : O → O) (a : ℕ → O → O)
/-- Adds one to everything that already completes the word. -/
def RP : (j : ℕ) → Sem (j+2) → Prop
  | 0, F => ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ r, powF h (e+1) r ≤ F u r
  | j+1, F => (∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → RL h a j (F T) (x*ω)) ∧
      ∀ T : Sem (j+2), RW h a j T → RL h a j (F T) 1
end

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

theorem RP.start (I : ℕ → List Itm) (ng : ∀ r, r ≤ g r) : ∀ {j : ℕ}, (∀ t, t ≤ j → none ∈ I t) →
    RP h a j (zq I (j+1) (upw (j+1) g))
  | 0, n => fun u e hu => low_close m i (n 0 le_rfl) (fun r => (hu r).trans (ng _))
  | j+1, n => ⟨fun T x hx hT => RL.zq m i I (mul_pos hx omega0_pos)
        (RL.close m i (n _ le_rfl) hx (RL.word ng hT)),
      fun T hT => RW.zq_one m i I (fun t l => n t (l.trans (Nat.le_succ j)))
        (RW.items m i (I (j+1)) (RW.word ng hT))⟩

omit m i in
theorem omega_steps (F : ℕ → O) (h : ∀ n, F n = (n:O)) : (⨆ n : ℕ, F n) = ω := by
  rw [funext h]; exact Ordinal.iSup_natCast

omit m i in
theorem pick (n : ℕ) : ∃ t, 2^(n+1) = t+2 ∧ n ≤ t :=
  ⟨2^(n+1)-2,by have := pow_succ 2 n; have := Nat.one_le_two_pow (n:=n); omega,by
    have := pow_succ 2 n; have := Nat.lt_two_pow_self (n:=n); omega⟩

/-- The first row to the cut. -/
theorem RP.star : ∀ {j : ℕ} {F : Sem (j+2)}, RW h a j F → RP h a j F → RL h a j (limS F) ω
  | 0, F, w, q => by
    have it : ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ (n : ℕ) r,
        powF h (e+(n:O)) r ≤ (F^[n] u : O → O) r := fun u e hu n => by
      induction n with
      | zero => rw [Nat.cast_zero,add_zero]; exact hu
      | succ n ih => rw [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]; exact q _ _ ih
    have e : (⨆ n : ℕ, ((n:ℕ):O)) = ω := Ordinal.iSup_natCast
    refine ⟨fun u e' hu r => ?_,fun r => ?_⟩
    · rw [← e,sup_add,powF_sup m i]
      refine Ordinal.iSup_le fun n => ?_
      obtain ⟨t,ht,l⟩ := pick n
      refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] u : O → O) r : O)) n)
      rw [ht]
      exact (powF_le m i ((add_le_add_iff_left e').mpr (Nat.cast_le.mpr (l.trans (Nat.le_add_right t 2)))) r).trans
        (it u e' hu (t+2) r)
    · rw [← e,powF_sup m i]
      refine Ordinal.iSup_le fun n => ?_
      obtain ⟨t,ht,l⟩ := pick n
      refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] (a 0) : O → O) r : O)) n)
      rw [ht,Function.iterate_succ_apply]
      have p := it (F (a 0)) 0 w.2 (t+1) r
      rw [zero_add] at p
      exact (powF_le m i (Nat.cast_le.mpr (l.trans (Nat.le_succ t))) r).trans p
  | j+1, F, w, q => by
    have it : ∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → ∀ n : ℕ,
        RL h a j (F^[n] T) (x*(ω:O)^((n:ℕ):O)) := fun T x hx hT n => by
      induction n with
      | zero => rw [Nat.cast_zero,opow_zero,mul_one]; exact hT
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,opow_add,opow_one,← mul_assoc]
        exact q.1 _ _ (pow_pos hx) ih
    have e : ∀ x : O, 0 < x → x*(ω:O)^(ω:O) = ⨆ n : ℕ, x*(ω:O)^((n:ℕ):O) := fun x hx => by
      rw [← sup_pow x hx]; congr 1; congr 1; exact Ordinal.iSup_natCast.symm
    refine ⟨fun T z hz hT => ?_,ω,le_add_self,?_⟩
    · rw [e z hz]
      refine RL.sup m i (F:=fun n => F^[2^(n+1)] T) fun n => ?_
      obtain ⟨t,ht,l⟩ := pick n
      rw [ht]
      exact (it T z hz hT (t+2)).mono m i (mul_le_mul_right (opow_le_opow_right omega0_pos
        (Nat.cast_le.mpr (l.trans (Nat.le_add_right t 2)))) z)
    · have e1 := e 1 zero_lt_one
      simp only [one_mul] at e1
      rw [e1]
      refine RL.sup m i (F:=fun n => F^[2^(n+1)] (upw (j+1) (a (j+1)))) fun n => ?_
      obtain ⟨t,ht,l⟩ := pick n
      have p := it _ 1 zero_lt_one (q.2 _ w.2.2) t
      rw [one_mul,← Function.iterate_succ_apply,← Function.iterate_succ_apply] at p
      rw [ht]
      exact p.mono m i (opow_le_opow_right omega0_pos (Nat.cast_le.mpr l))

theorem RL.rowTo : ∀ {t j : ℕ} {F : Sem (j+2)} {y : O}, t ≤ j+1 → 0 < y → RL h a j F y →
    RL h a j (rt (j+1) t F) y
  | 0, _, _, _, _, _, q => (q.star m i).mono m i (le_mul_of_one_le_right zero_le one_lt_omega0.le)
  | 1, 0, _, _, _, _, q => ⟨fun u e hu r => (powF_le m i le_self_add r).trans (lowN_clo m i (q.1 u e hu) r),
      fun r => (powF_le m i le_self_add r).trans (lowN_clo m i q.2 r)⟩
  | t+2, 0, _, _, l, _, _ => absurd l (by omega)
  | t+1, j+1, _, _, l, _, ⟨p,y',l',b⟩ => ⟨fun T z hz hT => RL.rowTo (Nat.le_of_succ_le_succ l) (pow_pos hz)
        (p T z hz hT),y',l',RL.rowTo (Nat.le_of_succ_le_succ l) (opow_pos _ omega0_pos) b⟩

theorem RU.rowTo : ∀ {t j : ℕ} {F : Sem (j+2)} {y : O}, t ≤ j → 1 ≤ y → RU h j F y →
    RU h j (rt (j+1) (t+1) F) (y+1)
  | 0, 0, _, _, _, _, q => Upp.clo m i q
  | t+1, 0, _, _, l, _, _ => absurd l (by omega)
  | 0, j+1, _, _, _, _, q => fun T z hz hT => by
    rw [opow_add,opow_one,← mul_assoc]
    exact (q T z hz hT).star m i
  | t+1, j+1, _, _, l, _, q => fun T z hz hT => by
    refine (RU.rowTo (Nat.le_of_succ_le_succ l) (one_pw hz) (q T z hz hT)).mono m i ?_
    rw [opow_add,opow_one,← mul_assoc]
    exact one_up (one_pw hz)

/-- A finite number of items adds a finite amount. -/
theorem Upp.few : ∀ (l : List Itm) {Φ : (O → O) → O → O} {x : O},
    (∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ h r) → Upp h Φ x →
    Upp h (fun u => tmF 0 l (Φ u)) (x+((l.length : ℕ):O))
  | [], Φ, x, _, q => by rw [List.length_nil,Nat.cast_zero,add_zero]; exact q
  | none::l, Φ, x, lh, q => by
    rw [List.length_cons,Nat.add_comm,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact Upp.few l (Φ:=fun u => limF (Φ u)) (fun c n => lh c (List.mem_cons_of_mem _ n)) (Upp.clo m i q)
  | some c::l, Φ, x, lh, q => by
    rw [List.length_cons,Nat.add_comm,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact Upp.few l (Φ:=fun u => c.1.2 ∘ Φ u) (fun c n => lh c (List.mem_cons_of_mem _ n))
      (Upp.word m i q c.2.mono (lh c List.mem_cons_self))

omit m i in
theorem add_nat (hx : 1 ≤ x) : ∀ n : ℕ, x+(n:O) ≤ x*(ω:O)^(n:O)
  | 0 => by rw [Nat.cast_zero,add_zero,opow_zero,mul_one]
  | n+1 => by
    rw [Nat.cast_succ,← add_assoc,opow_add,opow_one,← mul_assoc]
    exact (add_le_add_left (add_nat hx n) 1).trans (one_up (one_pw hx))

theorem RU.few (I : ℕ → List Itm) : ∀ {j : ℕ} {F : Sem (j+2)} {y : O},
    (∀ t, t ≤ j → ∀ c : Mw, some c ∈ I t → ∀ r, c.1.2 r ≤ h r) → RU h j F y →
    RU h j (Gen.zq I (j+1) F) (y+((cq I (j+1) : ℕ):O))
  | 0, _, x, lh, q => Upp.few m i (I 0) (lh 0 le_rfl) q
  | j+1, F, y, lh, q => fun T z hz hT => by
    have s := RU.few I (fun t l => lh t (l.trans (Nat.le_succ j)))
      (RU.items m i (I (j+1)) (lh _ le_rfl) (one_pw hz) (q T z hz hT))
    refine s.mono m i ((add_nat (one_pw (one_pw hz)) _).trans_eq ?_)
    rw [show cq I (j+1+1) = (I (j+1)).length+cq I (j+1) from rfl,Nat.cast_add,← add_assoc,opow_add,opow_add,
      ← mul_assoc,← mul_assoc]

/-- The number of rows to the cut. -/
def zeros (l : List ℕ) : ℕ := l.count 0

theorem seq_low : ∀ (l : List ℕ) {j n : ℕ} {F : Sem (j+2)}, (∀ t ∈ l, t ≤ j+1) →
    RL h a j F ((ω:O)^((n:ℕ):O)) → RL h a j (seqF (j+1) l F) ((ω:O)^((n+zeros l : ℕ):O))
  | [], _, _, _, _, q => q
  | 0::l, j, n, F, lt, q => by
    have p := seq_low l (n:=n+1) (fun t m => lt t (List.mem_cons_of_mem _ m)) (F:=limS F) (by
      rw [Nat.cast_succ,opow_add,opow_one]; exact q.star m i)
    rw [zeros,List.count_cons_self,show n+(l.count 0+1) = n+1+zeros l by rw [zeros]; omega]
    exact p
  | (t+1)::l, j, n, F, lt, q => by
    have p := seq_low l (fun t m => lt t (List.mem_cons_of_mem _ m))
      (q.rowTo m i (lt _ List.mem_cons_self) (opow_pos _ omega0_pos))
    rw [zeros,List.count_cons_of_ne (Nat.succ_ne_zero t)]
    exact p

theorem seq_upp : ∀ (l : List ℕ) {j n c : ℕ} {F : Sem (j+2)}, (∀ t ∈ l, t ≤ j+1) →
    RU h j F ((ω:O)^((n:ℕ):O)*((c+1 : ℕ):O)) → ∃ c' : ℕ, (l.getLastD 1 = 0 → c' = 0) ∧
      RU h j (seqF (j+1) l F) ((ω:O)^((n+zeros l : ℕ):O)*((c'+1 : ℕ):O))
  | [], _, _, c, _, _, q => ⟨c,fun h => absurd h (by simp),q⟩
  | 0::l, j, n, c, F, lt, q => by
    have s := q.star m i
    rw [mul_assoc,natCast_mul_omega0 (Nat.succ_pos c)] at s
    obtain ⟨c',h',p⟩ := seq_upp l (n:=n+1) (c:=0) (fun t m => lt t (List.mem_cons_of_mem _ m)) (F:=limS F) (by
      rw [Nat.cast_succ,opow_add,opow_one,Nat.zero_add,Nat.cast_one,mul_one]; exact s)
    rw [zeros,List.count_cons_self,show n+(l.count 0+1) = n+1+zeros l by rw [zeros]; omega]
    cases l with
    | nil =>
      refine ⟨0,fun _ => rfl,?_⟩
      rw [Nat.zero_add,Nat.cast_one,mul_one,Nat.cast_add,Nat.cast_succ,opow_add,opow_add,opow_one]
      simpa [zeros,seqF,rt] using s
    | cons t l => exact ⟨c',h',p⟩
  | (t+1)::l, j, n, c, F, lt, q => by
    have one : (1:O) ≤ (ω:O)^((n:ℕ):O) := Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
    have s := (q.rowTo m i (Nat.le_of_succ_le_succ (lt _ List.mem_cons_self)) (one.trans
      (le_mul_of_one_le_right zero_le (by exact_mod_cast Nat.succ_pos c)))).mono m i
        (y:=(ω:O)^((n:ℕ):O)*((c+1+1 : ℕ):O)) (by
          rw [Nat.cast_succ (c+1),mul_add_one]; exact (add_le_add_iff_left _).mpr one)
    obtain ⟨c',h',p⟩ := seq_upp l (fun t m => lt t (List.mem_cons_of_mem _ m)) s
    rw [zeros,List.count_cons_of_ne (Nat.succ_ne_zero t)]
    cases l with
    | nil => exact ⟨c+1,fun h => absurd h (by simp),s⟩
    | cons t l => exact ⟨c',h',p⟩
end

/-- **The value**: a row to the cut, then the rows `l`, the last of all rows going to the cut. -/
theorem rep_value {a : ℕ → O → O} (na : ∀ j, Nice (a j)) (ng : Nice g) (N : ℕ) (cl : ∀ t, t ≤ N → none ∈ I t)
    (l : List ℕ) (lt : ∀ t ∈ l, t ≤ N+1) (last : (0::l).getLastD 1 = 0) :
    dnF a (N+1) (seqF (N+1) (0::l) (zq I (N+1) (upw (N+1) g))) =
      powF (wr a I (N+1) g) (twr N ((ω:O)^((1+zeros l : ℕ):O))) := by
  set h := wr a I (N+1) g with hh
  obtain ⟨nh,q1,s1,t1⟩ := wr_nice (I:=I) na (N+1) ng
  rw [← hh] at nh q1 s1 t1
  have m := nh.mono
  have i := nh.le
  have w : RW h a N (zq I (N+1) (upw (N+1) g)) := by
    refine RW.of (fun j => (na j).le) (PW.zq m i I (PW.alone ng.le)) fun r => ?_
    rw [dn_wr]
  have low := seq_low m i l (n:=1) (a:=a) lt (F:=limS (zq I (N+1) (upw (N+1) g))) (by
    rw [Nat.cast_one,opow_one]; exact RP.star m i w (RP.start m i I ng.le cl))
  have up0 := RU.few m i I (fun t l => t1 t (Nat.lt_succ_of_le l)) (RU.alone m i ng.mono q1 (j:=N))
  have lt' : ∀ t ∈ 0::l, t ≤ N+1 := fun t q => (List.mem_cons.mp q).elim (fun e => e ▸ Nat.zero_le _) (lt t)
  obtain ⟨c',e,upp⟩ := seq_upp m i (0::l) (n:=0) (c:=cq I (N+1)) lt' (by
    rw [Nat.cast_zero,opow_zero,one_mul,Nat.add_comm,Nat.cast_add,Nat.cast_one]; exact up0)
  obtain rfl := e last
  rw [Nat.zero_add,Nat.zero_add,Nat.cast_one,mul_one,show zeros (0::l) = 1+zeros l by
    rw [zeros,List.count_cons_self,zeros,Nat.add_comm]] at upp
  have big : ω ≤ (ω:O)^((1+zeros l : ℕ):O) := by
    have p := opow_le_opow_right omega0_pos (show (1:O) ≤ ((1+zeros l : ℕ):O) by
      exact_mod_cast Nat.le_add_right 1 _)
    rwa [opow_one] at p
  funext r
  exact le_antisymm (dn_upp' m i (fun j => (na j).mono) (fun j l => s1 j (Nat.lt_succ_of_le l)) upp r)
    (dn_low m i big low r)

/-! ## The rows -/

/-- The enclosing starts, the nearest first, after the cut. -/
def opens (n : ℕ) (L : ℕ → Lvl) (j : ℕ) : List ℕ := ct (n+1) L j :: (flA (fun i => (L i).1.1.1) n j).reverse

/-- **Several rows after a marked word.** Row number 0 goes to the cut, row number `t+1` to the enclosing
start number `t`. -/
theorem Moves.rep (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List ℕ)
    (lt : ∀ t ∈ l, t ≤ n+1) (last : (0::l).getLastD 1 = 0) :
    ∃ h : O → O, Moves (fr (n+1) L b.1.1) h ∧
      Moves (fun j => fr (n+1) L b.1.1 j ++ trR (opens n L j) (0::l) (j+(fr (n+1) L b.1.1 j).length))
        (powF h (twr n ((ω:O)^((1+zeros l : ℕ):O)))) ∧ ∀ c, InL (n+1) L b c → ∀ r, c.1.2 r ≤ h r := by
  have na : ∀ i, Nice (L i).1.1.2 := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (L i).1.1.2 := fun i => (L i).1.2
  have B := Mv.outer (fun i => (L i).2) (Mv.word b.2 (n+1))
  have lt' : ∀ t ∈ 0::l, t ≤ n+1 := fun t q => (List.mem_cons.mp q).elim (fun e => e ▸ Nat.zero_le _) (lt t)
  obtain ⟨nh,q1,s1,t1⟩ := wr_nice (I:=fun i => (L i).2) na (n+1) b.nice
  refine ⟨wr (fun i => (L i).1.1.2) (fun i => (L i).2) (n+1) b.1.2,?_,?_,?_⟩
  · have p := dnP_mv mw B
    rw [dn_wr] at p
    refine (funext fun j => ?_ : fr (n+1) L b.1.1 = _) ▸ p
    rw [fr_flat,dnP_flat,ct_st]; rfl
  · have p := dnP_mv mw (Mv.seq lt' B)
    rw [rep_value na b.nice n (fun t q => cl t (Nat.lt_succ_of_le q)) l lt last] at p
    refine (funext fun j => ?_ : (fun j => fr (n+1) L b.1.1 j ++ trR (opens n L j) (0::l)
      (j+(fr (n+1) L b.1.1 j).length)) = _) ▸ p
    have e : fr (n+1) L b.1.1 j = wdsS (fun i => (L i).1.1.1) n j ++
        addQ (fun i => (L i).2) (n+1) (wordP b.1.1) (flA (fun i => (L i).1.1.1) n j).reverse
          (ct (n+1) L j) := fr_flat b.1.1 n L j
    rw [dnP_flat,seqP_rows,← ct_st,e,opens,List.append_assoc,List.length_append]
    congr 3
    rw [ct_st,stA]; omega
  · rintro c (rfl|⟨i,q,rfl|e⟩) r
    · exact q1 r
    · exact s1 i q r
    · exact t1 i q c e r

/-! ## Repeated rows to the cut -/

/-- `n` rows to the slot `a`, the first in the slot `p`. -/
def rowsTo (a : ℕ) : ℕ → ℕ → Pat
  | _, 0 => []
  | p, n+1 => nodeRow a p :: rowsTo a (p+1) n

theorem rowsTo_tr (a : ℕ) (st : List ℕ) : ∀ (n p : ℕ), trR (a::st) (List.replicate n 0) p = rowsTo a p n
  | 0, _ => rfl
  | n+1, p => by rw [List.replicate_succ,trR,rowsTo_tr a st n,rowsTo]; rfl

theorem rowsTo_length (a : ℕ) : ∀ (n p : ℕ), (rowsTo a p n).length = n
  | 0, _ => rfl
  | n+1, p => by rw [rowsTo,List.length_cons,rowsTo_length a n]

theorem rowsTo_last (a : ℕ) : ∀ (n p : ℕ), rowsTo a p (n+1) = rowsTo a p n ++ [nodeRow a (p+n)]
  | 0, _ => rfl
  | n+1, p => by
    rw [rowsTo,rowsTo_last a n (p+1),rowsTo,List.cons_append,show p+1+n = p+(n+1) by omega]

/-- The tower over `ω^(v+1)`. -/
def rpO (v : ℕ) : ℕ → ONote
  | 0 => .oadd (ONote.ofNat (v+1)) 1 0
  | n+1 => .oadd (rpO v n) 1 0

theorem rpO_nf (v : ℕ) : ∀ n, (rpO v n).NF
  | 0 => .oadd (inferInstanceAs (ONote.NF (ONote.ofNat (v+1)))) 1 ONote.NFBelow.zero
  | n+1 => .oadd (rpO_nf v n) 1 ONote.NFBelow.zero

def rpN (n v : ℕ) : NONote := ⟨rpO v n,rpO_nf v n⟩

theorem rpN_repr (v : ℕ) : ∀ n, (rpN n v).repr = twr n ((ω:O)^((v+1 : ℕ):O))
  | 0 => by
    change ONote.repr (.oadd (ONote.ofNat (v+1)) 1 0) = (ω:O)^((v+1 : ℕ):O)
    simp [ONote.repr]
  | n+1 => by
    have h : (rpO v n).repr = twr n ((ω:O)^((v+1 : ℕ):O)) := rpN_repr v n
    change ONote.repr (.oadd (rpO v n) 1 0) = twr n ((ω:O)^((ω:O)^((v+1 : ℕ):O)))
    rw [twr_pow,← h]
    simp [ONote.repr]

theorem rpN_ne (n v : ℕ) : rpN n v ≠ 0 := fun h => by
  have q := congrArg (fun x : NONote => x.1) h
  cases n <;> exact absurd q (by simp [rpN,rpO])

/-- `v+1` rows to the cut. -/
theorem Moves.cuts (n v : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) :
    ∃ h : O → O, Moves (fr (n+1) L b.1.1) h ∧
      Moves (fun j => fr (n+1) L b.1.1 j ++ rowsTo (ct (n+1) L j) (j+(fr (n+1) L b.1.1 j).length) (v+1))
        (powF h (rpN n v).repr) ∧ ∀ c, InL (n+1) L b c → ∀ r, c.1.2 r ≤ h r := by
  have last : (0::List.replicate v 0).getLastD 1 = 0 := by
    rw [← List.replicate_succ,List.getLastD_eq_getLast?,List.getLast?_replicate]; simp
  obtain ⟨h,a,p,q⟩ := Moves.rep n L b cl (List.replicate v 0)
    (fun t m => by rw [List.eq_of_mem_replicate m]; exact Nat.zero_le _) last
  rw [show 1+zeros (List.replicate v 0) = v+1 by rw [zeros,List.count_replicate_self]; omega] at p
  refine ⟨h,a,?_,q⟩
  rw [rpN_repr]
  refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
  rw [← List.replicate_succ,opens,rowsTo_tr]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
