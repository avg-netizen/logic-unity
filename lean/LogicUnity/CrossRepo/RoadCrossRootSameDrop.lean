import LogicUnity.CrossRepo.RoadCrossRootSameEx

/-!
# CROSS-ROOT: dropping a word between two rows to one cut

`drop_word`: the word can be dropped exactly if its amount is below the amount of the whole without it.
`drop_cap`: a closing between the rows can always be dropped.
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
section
variable {x y b e : O}

theorem lt_pow_bound (y0 : 0 < y) (e0 : 0 < e) (h : b < y*(ω:O)^((ω:O)^e)) :
    ∃ q, q < (ω:O)^e ∧ b ≤ y*(ω:O)^q := by
  have l : Order.IsSuccLimit ((ω:O)^e) := isSuccLimit_opow_left isSuccLimit_omega0 e0.ne'
  have d : b/y < (ω:O)^((ω:O)^e) := (lt_mul_iff_div_lt y0.ne').mp h
  obtain ⟨q,hq,le⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero l).mp d
  exact ⟨q,hq,((lt_mul_iff_div_lt y0.ne').mpr le).le⟩

/-- An extra summand before a power is lost exactly if it is below the whole. -/
theorem drop_iff (y0 : 0 < y) (e0 : 0 < e) :
    (y+b)*(ω:O)^((ω:O)^e) = y*(ω:O)^((ω:O)^e) ↔ b < y*(ω:O)^((ω:O)^e) := by
  have p : 0 < (ω:O)^((ω:O)^e) := opow_pos _ omega0_pos
  have one : (1:O) < (ω:O)^((ω:O)^e) :=
    one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩
  constructor
  · intro h
    rw [← h]
    exact le_add_self.trans_lt (lt_mul_of_one_lt_right (add_pos_of_pos_of_nonneg y0 zero_le) one)
  · intro h
    refine le_antisymm ?_ (mul_le_mul_left le_self_add _)
    obtain ⟨q,hq,l⟩ := lt_pow_bound y0 e0 h
    have s : y+b ≤ y*(ω:O)^(q+1) := by
      have a : y ≤ y*(ω:O)^q := le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
      refine (add_le_add a l).trans ?_
      rw [← Ordinal.mul_two,opow_add,opow_one,← mul_assoc]
      exact mul_le_mul_right (natCast_lt_omega0 2).le _
    refine (mul_le_mul_left s _).trans ?_
    have hq1 : q+1 < (ω:O)^e := (isSuccLimit_opow_left isSuccLimit_omega0 e0.ne').succ_lt hq
    rw [mul_assoc,← opow_add,add_of_omega0_opow_le hq1 le_rfl]
end

theorem twr_mono : ∀ (n : ℕ) {x y : O}, x < y → twr n x < twr n y
  | 0, _, _, h => h
  | n+1, _, _, h => twr_mono n ((opow_lt_opow_iff_right one_lt_omega0).mpr h)

theorem twr_pos : ∀ (n : ℕ) {x : O}, 0 < x → 0 < twr n x
  | 0, _, h => h
  | n+1, _, _ => twr_pos n (opow_pos _ omega0_pos)

theorem rpN_form (n v : ℕ) : ∃ e : O, 0 < e ∧ (rpN n v).repr = (ω:O)^e :=
  ⟨twr n ((v+1 : ℕ):O),twr_pos n (by exact_mod_cast Nat.succ_pos v),by rw [rpN_repr,twr_pow]⟩

theorem rpN_lt (n : ℕ) {u v : ℕ} (h : u < v) : (rpN n u).repr < (rpN n v).repr := by
  rw [rpN_repr,rpN_repr]
  exact twr_mono n ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.succ_lt_succ h))

/-- Earlier rows to the cut are absorbed by the later ones. -/
theorem rows_absorb (x : O) (n : ℕ) {u v : ℕ} (h : u < v) :
    x*(ω:O)^(rpN n u).repr*(ω:O)^(rpN n v).repr = x*(ω:O)^(rpN n v).repr := by
  obtain ⟨e,_,he⟩ := rpN_form n v
  have l := rpN_lt n h
  rw [mul_assoc,← opow_add]
  rw [he] at l ⊢
  rw [add_of_omega0_opow_le l le_rfl]

section
variable {s t : Sp} {w a : Wd} {p : List Dir} {D : Desc} {k k' : SKey} {c d : Cnf} {m : ℕ × ℕ} {u v : ℕ}

theorem mk_inc_same (hm : w.dS p = some m) (hk : s.key = some k') (hc : w.inc D k' = some c)
    (ne : c.isEmpty ≠ true) : (Wd.mk s w p u).inc D k' = some (cnfMulPow c (rpN m.1 (m.2+u))) := by
  rw [mk_amount hm hk hc ne,absorbS_same (s.jumps hk).1]

/-- The word `a` between `u+1` and `v+1` rows to one cut. -/
theorem drop_word (ok : D.Ok) (hm : w.dS p = some m) (hk : s.key = some k') (hc : w.inc D k' = some c)
    (ne : c.isEmpty ≠ true) (ha : a.inc D k' = some d) :
    (Wd.mk s (.cat (.mk s w p u) a) [.l,.s] v).inc D k' = (Wd.mk s w p (u+v+1)).inc D k' ↔
      cnfVal εF d < cnfVal εF c*(ω:O)^(rpN m.1 (m.2+(u+v+1))).repr := by
  obtain ⟨g,j⟩ := s.jumps hk
  have gc := (Wd.spec w ok g j le_rfl D.rank_eps hc).good
  have ga := (Wd.spec a ok g j le_rfl D.rank_eps ha).good
  have gu := gc.mul (rpN m.1 (m.2+u))
  have vu := (cnfMulPow_spec gc.sorted (rpN m.1 (m.2+u))).2
  have x0 := val_pos_ne ne
  have y0 : 0 < cnfVal εF c*(ω:O)^(rpN m.1 (m.2+u)).repr := mul_pos x0 (opow_pos _ omega0_pos)
  have iw : (Wd.cat (.mk s w p u) a).inc D k' = some (cnfAdd (cnfMulPow c (rpN m.1 (m.2+u))) d) := by
    rw [Wd.inc,mk_inc_same hm hk hc ne,Option.bind_some,ha]; rfl
  have nw : (cnfAdd (cnfMulPow c (rpN m.1 (m.2+u))) d).isEmpty ≠ true := fun e => by
    have h := gu.val_add ga
    rw [List.isEmpty_iff.mp e,vu] at h
    have h : (0:O) = _ := h
    exact absurd h (add_pos_of_pos_of_nonneg y0 zero_le).ne
  have dw : (Wd.cat (.mk s w p u) a).dS [.l,.s] = some (m.1,m.2+u+1) := by rw [Wd.dS,Wd.dS,hm]; rfl
  rw [mk_inc_same dw hk iw nw,mk_inc_same hm hk hc ne,show m.2+u+1+v = m.2+(u+v+1) by omega]
  have sm := gu.add ga
  have lt : m.2+u < m.2+(u+v+1) := by omega
  obtain ⟨e,e0,he⟩ := rpN_form m.1 (m.2+(u+v+1))
  have ab := rows_absorb (cnfVal εF c) m.1 lt
  have key := drop_iff (b:=cnfVal εF d) y0 e0
  rw [← he,ab] at key
  rw [← key]
  have v1 : cnfVal εF (cnfMulPow (cnfAdd (cnfMulPow c (rpN m.1 (m.2+u))) d) (rpN m.1 (m.2+(u+v+1)))) =
      (cnfVal εF c*(ω:O)^(rpN m.1 (m.2+u)).repr+cnfVal εF d)*(ω:O)^(rpN m.1 (m.2+(u+v+1))).repr := by
    rw [(cnfMulPow_spec sm.sorted _).2,gu.val_add ga,vu]
  have v2 := (cnfMulPow_spec gc.sorted (rpN m.1 (m.2+(u+v+1)))).2
  constructor
  · intro h
    have h := congrArg (cnfVal εF) (Option.some.inj h)
    rwa [v1,v2] at h
  · intro h
    exact congrArg some (good_unique (sm.mul _) (gc.mul _) (by rw [v1,v2]; exact h))

/-- A closing of the whole between `u+1` and `v+1` rows to one cut never counts. -/
theorem drop_cap (ok : D.Ok) (hm : w.dS p = some m) (hk : s.key = some k') (hc : w.inc D k' = some c)
    (ne : c.isEmpty ≠ true) :
    (Wd.mk s (.cap s (.mk s w p u)) [.c,.s] v).inc D k' = (Wd.mk s w p (u+v+1)).inc D k' := by
  obtain ⟨g,j⟩ := s.jumps hk
  have gc := (Wd.spec w ok g j le_rfl D.rank_eps hc).good
  have gu := gc.mul (rpN m.1 (m.2+u))
  have vu := (cnfMulPow_spec gc.sorted (rpN m.1 (m.2+u))).2
  have x0 := val_pos_ne ne
  have y0 : 0 < cnfVal εF c*(ω:O)^(rpN m.1 (m.2+u)).repr := mul_pos x0 (opow_pos _ omega0_pos)
  have nn : ∀ {c : Cnf}, 0 < cnfVal εF c → c.isEmpty ≠ true := fun {c} h e => by
    rw [List.isEmpty_iff.mp e] at h; exact absurd h (lt_irrefl (0:O))
  have g1 := gu.mul nOne
  have v1 := (cnfMulPow_spec gu.sorted nOne).2
  have iw : (Wd.cap s (.mk s w p u)).inc D k' = some (cnfMulPow (cnfMulPow c (rpN m.1 (m.2+u))) nOne) := by
    rw [Wd.inc,hk,Option.bind_some,mk_inc_same hm hk hc ne,Option.bind_some,if_neg (nn (by rw [vu]; exact y0)),
      absorbS_same g]
  have dw : (Wd.cap s (.mk s w p u)).dS [.c,.s] = some (m.1,m.2+u+1) :=
    Wd.dS_cap.mpr (.inr (by rw [Wd.dS,hm]; rfl))
  rw [mk_inc_same dw hk iw (nn (by rw [v1,vu]; exact mul_pos y0 (opow_pos _ omega0_pos))),
    mk_inc_same hm hk hc ne,show m.2+u+1+v = m.2+(u+v+1) by omega]
  refine congrArg some (good_unique (g1.mul _) (gc.mul _) ?_)
  obtain ⟨e,e0,he⟩ := rpN_form m.1 (m.2+(u+v+1))
  rw [(cnfMulPow_spec g1.sorted _).2,v1,vu,(cnfMulPow_spec gc.sorted _).2,
    ← rows_absorb (cnfVal εF c) m.1 (show m.2+u < m.2+(u+v+1) by omega),mul_assoc _ ((ω:O)^nOne.repr),← opow_add]
  congr 2
  rw [he]
  refine add_of_omega0_opow_le ?_ le_rfl
  have o : nOne.repr = (1:O) := nOne_repr
  rw [o]
  exact one_lt_opow.mpr ⟨one_lt_omega0,e0.ne'⟩
end

/-- The word over any base: same description, hence same place in the order. -/
theorem drop_row {B : Tr} {s : Sp} {w e : Wd} {p q : List Dir} {u v : ℕ} {o : Op}
    (h : ∀ D k, B.desc = some D → s.key = some k → (Wd.mk s w p u).inc D k = (Wd.mk s e q v).inc D k) :
    (Tr.row o B s (.mk s w p u)).desc = (Tr.row o B s (.mk s e q v)).desc := by
  rw [Tr.desc,Tr.desc]
  cases hB : B.desc with
  | none => rfl
  | some D =>
    cases hk : s.key with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      rw [h D k hB hk]
      rfl

/-- No amount, no marked word. -/
theorem mk_none {s : Sp} {w : Wd} {p : List Dir} {v : ℕ} {D : Desc} {k k' : SKey} (hk : s.key = some k')
    (h : ∀ c, w.inc D k' = some c → c.isEmpty = true) : (Wd.mk s w p v).inc D k = none := by
  rw [Wd.inc]
  cases w.dS p with
  | none => rfl
  | some m =>
    rw [Option.bind_some,hk,Option.bind_some]
    cases hc : w.inc D k' with
    | none => rfl
    | some c => rw [Option.bind_some,if_pos (h c hc)]

/-- **Closings between rows to one cut**: the same description over every base. -/
theorem drop_cap_row {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {u v : ℕ} {o : Op}
    (h : (w.dS p).isSome = true) :
    (Tr.row o B s (.mk s (.cap s (.mk s w p u)) [.c,.s] v)).desc =
      (Tr.row o B s (.mk s w p (u+v+1))).desc := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  refine drop_row fun D k hB hk => ?_
  by_cases q : ∃ c, w.inc D k = some c ∧ c.isEmpty ≠ true
  · obtain ⟨c,hc,ne⟩ := q
    exact drop_cap (Tr.reads B hB).ok hm hk hc ne
  · have q : ∀ c, w.inc D k = some c → c.isEmpty = true := fun c hc => by
      by_contra e; exact q ⟨c,hc,e⟩
    rw [mk_none hk q,mk_none hk]
    intro c hc
    rw [Wd.inc,hk,Option.bind_some,mk_none hk q] at hc
    cases hc

/-- **A word between rows to one cut**: the same description, if its amount is below the whole without it. -/
theorem drop_word_row {B : Tr} {s : Sp} {w a : Wd} {p : List Dir} {u v : ℕ} {o : Op} {m : ℕ × ℕ}
    (hm : w.dS p = some m) (h : ∀ D k, B.desc = some D → s.key = some k → ∃ c d, w.inc D k = some c ∧
      c.isEmpty ≠ true ∧ a.inc D k = some d ∧
        cnfVal εF d < cnfVal εF c*(ω:O)^(rpN m.1 (m.2+(u+v+1))).repr) :
    (Tr.row o B s (.mk s (.cat (.mk s w p u) a) [.l,.s] v)).desc =
      (Tr.row o B s (.mk s w p (u+v+1))).desc :=
  drop_row fun D k hB hk => by
    obtain ⟨c,d,hc,ne,ha,l⟩ := h D k hB hk
    exact (drop_word (Tr.reads B hB).ok hm hk hc ne ha).mpr l

/-- Between two rows to a cut stands a word with a deeper row of its own. -/
def keepT : Tr := .row .opn sd ins1 (.mk ins1 (.cat sameW (.mk ins1 betW [.c,.r,.l,.c] 0)) [.l,.s] 0)
/-- This word cannot be dropped. -/
theorem keep_lt : keepT.desc.isSome = true ∧
    ((repT 1).desc.bind fun D => keepT.desc.map (cmpG D)) = some .lt := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
