import LogicUnity.CrossRepo.RoadCrossRootSameOrder

/-!
# CROSS-ROOT: a last row to an enclosing start

A word with a cut inside `n+1` closed starts, any posts, `v+1` rows to the cut, then one row to the enclosing
start number `t` (`t = 0` is the cut, `t = n+1` the outermost start). `Moves.back` gives the exact action,
`back_between` its place: above the word without the last row, below one more row to the cut.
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
/-- The exponent after a last row to the start number `t`; `y` is the exponent of the rows to the cut. -/
noncomputable def bkO : ℕ → ℕ → O → O
  | n, 0, y => twr n (y*ω)
  | 0, _+1, y => y+1
  | n+1, t+1, y => bkO n t ((ω:O)^y)

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

/-- Exact bounds at the cut give the exact value after a row to any enclosing start. -/
theorem back_value (ma : ∀ j, Monotone (a j)) : ∀ {t N : ℕ} {F : Sem (N+2)} {y : O}, t ≤ N+1 →
    (∀ j, j ≤ N → ∀ r, a j r ≤ h r) → ω ≤ y → RL h a N F y → RU h N F y →
    dnF a (N+1) (rt (N+1) t F) = powF h (bkO N t y)
  | 0, N, F, y, _, ah, l, p, q => by
    have w : ω ≤ y*ω := l.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)
    funext r
    rw [bkO]
    exact le_antisymm (dn_upp' m i ma ah (q.star m i) r) (dn_low m i w (p.star m i) r)
  | t+1, 0, F, y, lt, ah, l, p, q => by
    obtain rfl : t = 0 := by omega
    have e : F (a 0) = powF h y := by
      funext r
      have u := (q 0 (a 0) (ma 0) (fun r => by rw [powF_zero]; exact ah 0 le_rfl r)).2 r
      rw [zero_add] at u
      exact le_antisymm u (p.2 r)
    change limS (F (a 0)) = _
    rw [e,bkO]
    funext r
    rw [powF_succ m i]
    rfl
  | t+1, N+1, F, y, lt, ah, l, p, q => by
    obtain ⟨_,y',l',b⟩ := p
    have w : ω ≤ y' := by
      by_contra c
      obtain ⟨n,rfl⟩ := lt_omega0.mp (not_le.mp c)
      have : (1:O)+(n:O) < ω := by exact_mod_cast natCast_lt_omega0 (1+n)
      exact absurd (l.trans l') (not_le.mpr this)
    rw [Ordinal.one_add_of_omega0_le w] at l'
    have u := q _ 1 le_rfl (RU.alone m i (ma (N+1)) (ah (N+1) le_rfl))
    rw [one_mul] at u
    exact back_value (t:=t) (N:=N) (F:=F (upw (N+1) (a (N+1)))) (y:=(ω:O)^y) ma (by omega)
      (fun j s => ah j (s.trans (Nat.le_succ N))) (l.trans (right_le_opow y one_lt_omega0))
      (b.mono m i (opow_le_opow_right omega0_pos l')) u
end

theorem twr_le (n : ℕ) {x y : O} (h : x ≤ y) : twr n x ≤ twr n y := by
  rcases h.lt_or_eq with h|rfl
  · exact (twr_mono n h).le
  · exact le_rfl

theorem bkO_gt : ∀ (t n : ℕ) (y : O), 0 < y → t ≤ n+1 → twr n y < bkO n t y
  | 0, n, y, h, _ => by rw [bkO]; exact twr_mono n (lt_mul_of_one_lt_right h one_lt_omega0)
  | _+1, 0, y, _, _ => by rw [bkO,twr]; exact lt_add_of_pos_right y zero_lt_one
  | t+1, n+1, y, _, l => by
    rw [bkO,twr]; exact bkO_gt t n _ (opow_pos _ omega0_pos) (by omega)

/-- Below one more row to the cut. -/
theorem bkO_lt : ∀ (t n : ℕ) (y : O), 1 < y → bkO n (t+1) y < twr n (y*ω)
  | _, 0, y, h => by
    rw [bkO,twr]
    have two : y+1 < y*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left y).mpr h
    exact two.trans_le (mul_le_mul_right (natCast_lt_omega0 2).le y)
  | 0, n+1, y, h => by
    rw [bkO,bkO,twr,← opow_succ]
    refine twr_mono n ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)
    have two : y+1 < y*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left y).mpr h
    exact two.trans_le (mul_le_mul_right (natCast_lt_omega0 2).le y)
  | t+1, n+1, y, h => by
    rw [bkO,twr]
    refine (bkO_lt t n _ (one_lt_opow.mpr ⟨one_lt_omega0,(zero_lt_one.trans h).ne'⟩)).trans_le ?_
    refine twr_le n ?_
    rw [← opow_succ]
    refine opow_le_opow_right omega0_pos ?_
    have two : y+1 < y*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left y).mpr h
    exact (two.trans_le (mul_le_mul_right (natCast_lt_omega0 2).le y)).le

/-- Exact bounds after `v+1` rows to the cut. -/
theorem same_exact {I : ℕ → List Itm} {a : ℕ → O → O} (na : ∀ j, Nice (a j)) (g : Mw) (N : ℕ) (cl : ∀ t, t ≤ N → none ∈ I t)
    (l : List Post) (lt : ∀ t, .inl t ∈ l → t ≤ N+1) (v : ℕ) :
    let F := poF (N+1) l (zq I (N+1) (upw (N+1) g.1.2))
    let h := dnF a (N+1) F
    Nice h ∧ (∀ i, i < N+1 → ∀ r, a i r ≤ h r) ∧
      RL h a N (seqF (N+1) (0::List.replicate v 0) F) ((ω:O)^((zp l+v+1 : ℕ):O)) ∧
      RU h N (seqF (N+1) (0::List.replicate v 0) F) ((ω:O)^((zp l+v+1 : ℕ):O)) := by
  intro F h
  have s0 : ∀ c, (SD c (N+1) (zq I (N+1) (upw (N+1) g.1.2))).1 := fun c =>
    (keep_zq I _ _ (sd_upw g.nice _)).1
  have sF : ∀ c, (SD c (N+1) F).1 := fun c => (keep_posts _ l _ (s0 c)).1
  have gh : ∀ r, g.1.2 r ≤ h r := (dn_above na (sF g.1.2)).2.1
    ((keep_posts _ l _ (s0 _)).2 ((keep_zq I _ _ (sd_upw g.nice _)).2 (above_upw g.nice _)))
  have ah : ∀ i, i < N+1 → ∀ r, a i r ≤ h r := fun i q => (dn_above na (sF (a i))).2.2 i q rfl
  have ih : ∀ i, i < N+1 → ∀ c : Mw, some c ∈ I i → ∀ r, c.1.2 r ≤ h r := fun i q c e =>
    (dn_above na (sF c.1.2)).2.1 ((keep_posts _ l _ (s0 _)).2 (above_zq c q e (sd_upw g.nice _)))
  have ph : ∀ c : Mw, .inr c ∈ l → ∀ r, c.1.2 r ≤ h r := fun c e =>
    (dn_above na (sF c.1.2)).2.1 (above_posts c _ e (s0 _))
  have nh := (dn_above na (sF id)).1
  have m : Monotone h := nh.mono
  have i : ∀ r, r ≤ h r := nh.le
  have w : RW h a N F := RW.of (fun j => (na j).le) (PW.posts m i lt (PW.zq m i I (PW.alone g.2.le)))
    fun _ => le_rfl
  have q := RQ.posts (a:=a) m i (l:=l) (n:=0) lt (F:=zq I (N+1) (upw (N+1) g.1.2)) (by
    rw [Nat.cast_zero,opow_zero]; exact (RP.start m i I g.2.le cl).toQ)
  have p := RQ.close m i w q
  have rl : ∀ t ∈ List.replicate v 0, t ≤ N+1 := fun t e => by
    rw [List.eq_of_mem_replicate e]; exact Nat.zero_le _
  have low := seq_low m i (List.replicate v 0) (n:=0+zp l+1) (a:=a) rl (F:=limS F) (by
    rw [Nat.cast_succ (0+zp l),opow_add,opow_one]; exact p)
  have up0 := RU.few m i I (fun t e => ih t (Nat.lt_succ_of_le e)) (RU.alone m i g.2.mono gh (j:=N))
  obtain ⟨c1,up1⟩ := RU.posts m i (l:=l) (n:=0) (c:=cq I (N+1)) lt ph (by
    rw [Nat.cast_zero,opow_zero,one_mul,Nat.add_comm,Nat.cast_add,Nat.cast_one]; exact up0)
  have last : (0::List.replicate v 0).getLastD 1 = 0 := by
    rw [← List.replicate_succ,List.getLastD_eq_getLast?,List.getLast?_replicate]; simp
  have rl' : ∀ t ∈ 0::List.replicate v 0, t ≤ N+1 := fun t e =>
    (List.mem_cons.mp e).elim (fun e => e ▸ Nat.zero_le _) (rl t)
  obtain ⟨c',e,upp⟩ := seq_upp m i (0::List.replicate v 0) rl' up1
  obtain rfl := e last
  have z1 : zeros (List.replicate v 0) = v := by rw [zeros,List.count_replicate_self]
  rw [Nat.zero_add,Nat.zero_add,Nat.cast_one,mul_one,show zp l+zeros (0::List.replicate v 0) = zp l+v+1 by
    rw [zeros,List.count_cons_self,← zeros,z1]; omega] at upp
  rw [z1,show 0+zp l+1+v = zp l+v+1 by omega] at low
  exact ⟨nh,ah,low,upp⟩

/-- **A last row to an enclosing start.** -/
theorem Moves.back (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) (v t : ℕ) (ht : t ≤ n+1) {S T : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length))
    (hT : ∀ j, T j = S j ++ rowsTo (ct (n+1) L j) (j+(S j).length) (v+1)) :
    ∃ h : O → O, Moves S h ∧ Moves T (powF h (rpN n (zp l+v)).repr) ∧
      Moves (fun j => T j ++ [nodeRow ((opens n L j).getD t 0) (j+(T j).length)])
        (powF h (bkO n t ((ω:O)^((zp l+v+1 : ℕ):O)))) := by
  have na : ∀ i, Nice (L i).1.1.2 := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (L i).1.1.2 := fun i => (L i).1.2
  have B := Mv.posts lt (Mv.outer (fun i => (L i).2) (Mv.word b.2 (n+1)))
  have cl' : ∀ t, t ≤ n → none ∈ (L t).2 := fun t q => cl t (Nat.lt_succ_of_le q)
  obtain ⟨val,_⟩ := same_value (I:=fun i => (L i).2) na b n cl' l lt v
  obtain ⟨nh,ah,low,upp⟩ := same_exact (I:=fun i => (L i).2) na b n cl' l lt v
  have rl' : ∀ t ∈ 0::List.replicate v 0, t ≤ n+1 := fun t e => by
    rw [← List.replicate_succ] at e; rw [List.eq_of_mem_replicate e]; exact Nat.zero_le _
  have e : ∀ j, S j = wdsS (fun i => (L i).1.1.1) n j ++ poP l
      (addQ (fun i => (L i).2) (n+1) (wordP b.1.1)) (flA (fun i => (L i).1.1.1) n j).reverse
        (ct (n+1) L j) := fun j => by
    have e : fr (n+1) L b.1.1 j = wdsS (fun i => (L i).1.1.1) n j ++
        addQ (fun i => (L i).2) (n+1) (wordP b.1.1) (flA (fun i => (L i).1.1.1) n j).reverse
          (ct (n+1) L j) := fr_flat b.1.1 n L j
    rw [hS,poP_rows,e,opens,List.append_assoc,List.length_append]
    congr 3
    rw [ct_st,stA]; omega
  have e2 : ∀ j, T j = wdsS (fun i => (L i).1.1.1) n j ++ seqP (0::List.replicate v 0) (poP l
      (addQ (fun i => (L i).2) (n+1) (wordP b.1.1))) (flA (fun i => (L i).1.1.1) n j).reverse
        (ct (n+1) L j) := fun j => by
    rw [hT,seqP_rows,← List.replicate_succ,rowsTo_tr,← List.append_assoc,← e]
    congr 2
    rw [e,List.length_append,ct_st,stA]; omega
  have big : ω ≤ (ω:O)^((zp l+v+1 : ℕ):O) := by
    have p := opow_le_opow_right omega0_pos (show (1:O) ≤ ((zp l+v+1 : ℕ):O) by
      exact_mod_cast Nat.le_add_left 1 _)
    rwa [opow_one] at p
  refine ⟨dnF (fun i => (L i).1.1.2) (n+1)
    (poF (n+1) l (zq (fun i => (L i).2) (n+1) (upw (n+1) b.1.2))),?_,?_,?_⟩
  · refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) (dnP_mv mw B)
    rw [dnP_flat,← ct_st,e]
  · have p := dnP_mv mw (Mv.seq rl' B)
    rw [val] at p
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
    rw [dnP_flat,← ct_st,e2]
  · have p := dnP_mv mw (Mv.rowTo ht (Mv.seq rl' B))
    rw [back_value nh.mono nh.le (fun j => (na j).mono) ht (fun j q => ah j (Nat.lt_succ_of_le q)) big low upp] at p
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
    rw [dnP_flat,← ct_st,rowP,← List.append_assoc,← e2]
    congr 3
    rw [e2,List.length_append,ct_st,stA]; omega

/-- **Its place**: above the word without the last row and, for `t ≥ 1`, below one more row to the cut. -/
theorem back_between (n t m : ℕ) (ht : t ≤ n) :
    (rpN n m).repr < bkO n (t+1) ((ω:O)^((m+1 : ℕ):O)) ∧
      bkO n (t+1) ((ω:O)^((m+1 : ℕ):O)) < (rpN n (m+1)).repr := by
  rw [rpN_repr,rpN_repr]
  refine ⟨bkO_gt _ n _ (opow_pos _ omega0_pos) (by omega),?_⟩
  have p := bkO_lt t n ((ω:O)^((m+1 : ℕ):O)) (one_lt_opow.mpr ⟨one_lt_omega0,by exact_mod_cast Nat.succ_ne_zero m⟩)
  rwa [show (ω:O)^((m+1+1 : ℕ):O) = (ω:O)^((m+1 : ℕ):O)*ω by rw [Nat.cast_succ (m+1),opow_add,opow_one]]

/-- With `t = 0` the last row goes to the cut. -/
theorem back_cut (n m : ℕ) : bkO n 0 ((ω:O)^((m+1 : ℕ):O)) = (rpN n (m+1)).repr := by
  rw [bkO,rpN_repr,Nat.cast_succ (m+1),opow_add,opow_one]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
