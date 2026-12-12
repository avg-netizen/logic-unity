import LogicUnity.CrossRepo.IntersectionScale

/-! A-R50's finite long partners in the original additive first row. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {a b t c : O} {R : Rows}

private theorem bMono : StrictMono B :=
  (isNormal_opow one_lt_omega0).strictMono.comp (isNormal_opow one_lt_omega0).strictMono

private theorem long_lower (hR : presents (· ≤ 1) true R)
    (pt : 0 < t) (tb : t < b) (edge : R 1 b (b+t)) : B t ≤ b := by
  have step := closure_le pt.ne' (reach_closure hR le_rfl _ _ edge tb.le)
    ((Order.one_le_iff_pos.mpr pt).trans_lt tb)
  rwa [one_mul] at step

private theorem long_step (at' : a<t)
    (sm : t < nextEpsLevel hQ a 0) : t < B t ∧
    ∀ x : O, Q 1 (B t) x ↔ B t ≤ x ∧ x ≤ B t + t := by
  let u : O := ω^t
  have E := nextEpsLevel_isLeast hQ a 0
  have tu : t<u := lt_of_le_of_ne (right_le_opow t one_lt_omega0)
    (fun h => sm.not_ge (E.2 ⟨h.symm,at'⟩))
  have uv : u < (ω:O)^u := (isNormal_opow one_lt_omega0).strictMono tu
  have tr : trailingPower u=t := by
    simpa only [Nat.cast_one,mul_one] using trailingPower_of_pure_term t (n:=1) Nat.one_pos
  refine ⟨tu.trans uv,fun x => ?_⟩
  change Q 1 ((ω:O)^u) x ↔ _
  rw [nonEpsilon_rowOne_exact_terminal hQ (opow_pos t omega0_pos) uv.ne',tr]
  rfl

private theorem mul_above (ap : 0 < a) (k : ℕ) : a < a * ((k+2 : ℕ) : O) := by
  simpa only [mul_one] using (isNormal_mul_right ap).strictMono
    (show (1:O) < ((k+2:ℕ):O) by exact_mod_cast (show 1 < k+2 by omega))

private theorem mul_small (a : O) (k : ℕ) : a*(k:O) < nextEpsLevel hQ a 0 := by
  have E := (nextEpsLevel_isLeast hQ a 0).1
  have p : IsPrincipal (·+·) (nextEpsLevel hQ a 0) := E.1 ▸ isPrincipal_add_omega0_opow _
  exact p.mul_natCast_lt E.2 k

/-- For k+2 copies of a, the canonical partner is a^(a^(k+1)). -/
theorem longPartner_power (ea : (ω:O)^a=a) (k : ℕ) :
    B (a*((k+2:ℕ):O)) = a ^ (a ^ ((k+1:ℕ):O)) := by
  unfold B
  rw [opow_mul,ea,show ((k+2:ℕ):O) = 1 + ((k+1:ℕ):O) by
    exact_mod_cast (show k+2 = 1+(k+1) by omega), opow_one_add,opow_mul,ea]

/-- Both arcs to the long endpoint, with a positive base. -/
def LongPartner (R : Rows) (k : ℕ) (a b : O) : Prop :=
  0 < a ∧ a < b ∧ R 1 a (b + a*((k+2:ℕ):O)) ∧ R 1 b (b + a*((k+2:ℕ):O))

theorem longPartner_bound (hR : presents (· ≤ 1) true R) {k : ℕ}
    (h : LongPartner R k a b) :
    (ω:O)^a = a ∧ B (a*((k+2:ℕ):O)) ≤ b ∧ R 1 a (B (a*((k+2:ℕ):O))) := by
  obtain ⟨ap,ab,ha,hb⟩ := h
  have at' := mul_above ap k
  have pt := ap.trans at'
  have tb := (principal_of_reach hR le_rfl hb (lt_add_of_pos_right _ pt)).mul_natCast_lt ab (k+2)
  have low := long_lower hR pt tb hb
  have ea := (rowOne_double_iff hR ap).mp
    (rowOne_between hR le_rfl le_self_add (add_le_add ab.le at'.le) ha)
  exact ⟨ea,low,rowOne_between hR le_rfl
    (at'.trans (long_step at' (mul_small a _)).1).le (low.trans le_self_add) ha⟩

theorem longPartner_iff (hR : presents (· ≤ 1) true R) (k : ℕ) :
    (∃ b, LongPartner R k a b) ↔ (ω:O)^a = a ∧ R 1 a (B (a*((k+2:ℕ):O))) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨(longPartner_bound hR h).1,(longPartner_bound hR h).2.2⟩
  · rintro ⟨ea,r⟩
    have ap := epsilon_pos ea
    have at' := mul_above ap k
    obtain ⟨tb,cap⟩ := long_step at' (mul_small a _)
    have hit := (presents_unique hQ hR _ 1 (.inr le_rfl) _).mp
      ((cap _).mpr ⟨le_self_add,le_rfl⟩)
    exact ⟨_,ap,at'.trans tb,rowOne_transitive hR le_rfl r hit,hit⟩

private noncomputable def offset (a : O) : ℕ → O
  | 0 => a+1
  | n+1 => a*((n+2:ℕ):O)

private theorem offset_above (ap : 0 < a) (n : ℕ) : a < offset a n := by
  cases n with
  | zero => exact lt_add_one _
  | succ n => exact mul_above ap n

private theorem offset_strict (ea : (ω:O)^a=a) : StrictMono (offset a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    simp only [offset,Nat.zero_add,Nat.cast_ofNat]
    rw [←one_add_one_eq_two,mul_add_one,mul_one]
    exact add_lt_add_right (one_lt_omega0.trans (omega_lt_of_epsilon ea)) _
  | succ n =>
    exact (isNormal_mul_right (epsilon_pos ea)).strictMono
      (show ((n+2:ℕ):O) < ((n+1+2:ℕ):O) by exact_mod_cast (show n+2 < n+1+2 by omega))

private theorem offset_small (a : O) (n : ℕ) : offset a n < nextEpsLevel hQ a 0 := by
  cases n with
  | zero =>
    have E := (nextEpsLevel_isLeast hQ a 0).1
    exact (epsilon_is_limit E.1).add_one_lt E.2
  | succ n => exact mul_small a _

private theorem offset_below (ea : (ω:O)^a=a) (n : ℕ) : offset a n < bandTower a 1 := by
  have ab := ((offset_above (epsilon_pos ea) 0).trans
    (long_step (offset_above (epsilon_pos ea) 0) (offset_small a 0)).1)
  cases n with
  | zero => exact (long_step (offset_above (epsilon_pos ea) 0) (offset_small a 0)).1
  | succ n => exact (isPrincipal_add_omega0_opow _).mul_natCast_lt ab _

/-- Any target beyond the endpoint contains the entire finite test. -/
private theorem reflect_endpoint (ea : (ω:O)^a=a) (n : ℕ) {d : O}
    (ad : a < d) (sm : d < nextEpsLevel hQ a 0) (lt : B d+d < c) (hit : Q 1 a c) :
    ∃ x y : O, x<a ∧ (ω:O)^x=x ∧ Q 1 x (B y) ∧
      (d = offset a n → y = offset x n) ∧ (a+d=d → x+y=y) := by
  let b := B d
  have ap := epsilon_pos ea
  have db : d < b := (long_step ad sm).1
  have ab := ad.trans db
  have bt : b < c := le_self_add.trans_lt lt
  have at' := ab.trans bt
  have one := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have pr : IsPrincipal (·+·) b := isPrincipal_add_omega0_opow _
  let F := (Finset.range (n+2)).image (fun j : ℕ => a*(j:O))
  let S : Finset O := {0,1,a,a+a,a+1,d,b,b+d} ∪ F
  have bound (x : O) (hx : x ∈ S) : x < c := by
    simp only [S,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|hx
    · exact ap.trans at'
    · exact one.trans at'
    · exact at'
    · exact (pr ab ab).trans bt
    · exact (pr ab (one.trans ab)).trans bt
    · exact db.trans bt
    · exact bt
    · exact lt
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact (pr.mul_natCast_lt ab j).trans bt
  obtain ⟨g,small,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hQ le_rfl _ _).mp hit).2 S bound
  have ma : a ∈ S := by simp [S]
  have md : d ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have me : b+d ∈ S := by simp [S]
  have mz : 0 ∈ S := by simp [S]
  have mono {x y : O} (mx : x ∈ S) (my : y ∈ S) (xy : x<y) : g x < g y :=
    lt_of_not_ge (fun h=>xy.not_ge ((ord y my x mx).mpr h))
  have gp := (fix 0 mz ap).symm.trans_lt (mono mz ma ap)
  have m2 : a+a ∈ S := by simp [S]
  have dbl := (row 1 le_rfl _ ma _ m2).mp ((rowOne_double_iff hQ ap).mpr ea)
  rw [←(add rfl _ ma _ ma _ m2).mp rfl] at dbl
  have eg := (rowOne_double_iff hQ gp).mp dbl
  have copied : g (offset a n) = offset (g a) n := by
    have pm (j : ℕ) (hj : j ≤ n+1) : a*(j:O) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
    have transfer (j : ℕ) (hj : j ≤ n+1) : g (a*(j:O)) = g a * (j:O) := by
      induction j with
      | zero => simpa using fix 0 mz ap
      | succ j ih =>
        have h := (add rfl _ (pm j (by omega)) _ ma _ (pm (j+1) hj)).mp
          (by rw [Nat.cast_succ,mul_add_one])
        rw [ih (by omega)] at h
        exact h.symm.trans (by rw [Nat.cast_succ,mul_add_one])
    have tt (m : ℕ) (le : m ≤ n) : g (offset a m) = offset (g a) m := by
      cases m with
      | zero =>
        have m1 : 1 ∈ S := by simp [S]
        have h := (add rfl _ ma _ m1 _ (show a+1 ∈ S by simp [S])).mp rfl
        rw [fix 1 m1 one] at h
        exact h.symm
      | succ m => exact transfer (m+2) (by omega)
    exact tt n le_rfl
  have edge := (row 1 le_rfl _ mb _ me).mp
    (((long_step ad sm).2 _).mpr ⟨le_self_add,le_rfl⟩)
  rw [←(add rfl _ mb _ md _ me).mp rfl] at edge
  have low := long_lower hQ (gp.trans (mono ma md ad)) (mono md mb db) edge
  have r := (row 1 le_rfl _ ma _ mb).mp (rowOne_between hQ le_rfl ab.le bt.le hit)
  have ag : g a ≤ B (g d) := (mono ma md ad).le.trans
    ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  exact ⟨_,_,small a ma,eg,rowOne_between hQ le_rfl ag low r,
    fun h => (congrArg g h).trans copied,(add rfl _ ma _ md _ md).mp⟩

private theorem reflect_long (ea : (ω:O)^a=a) (n : ℕ) {d : O}
    (ad : a < d) (sm : d < nextEpsLevel hQ a 0) (lt : d < t) (hit : Q 1 a (B t)) :
    ∃ x y : O, x<a ∧ (ω:O)^x=x ∧ Q 1 x (B y) ∧
      (d = offset a n → y = offset x n) ∧ (a+d=d → x+y=y) := by
  have db := (long_step ad sm).1
  have bt := bMono lt
  exact reflect_endpoint ea n ad sm ((isPrincipal_add_omega0_opow _) bt (db.trans bt)) hit

private theorem reflect_offset (ea : (ω:O)^a=a) (n : ℕ)
    (lt : offset a n < t) (hit : Q 1 a (B t)) :
    ∃ x : O, x<a ∧ (ω:O)^x=x ∧ Q 1 x (B (offset x n)) := by
  obtain ⟨x,y,l,e,h,eq,_⟩ := reflect_long ea n
    (offset_above (epsilon_pos ea) n) (offset_small a n) lt hit
  exact ⟨x,l,e,by rwa [←eq rfl]⟩

private theorem offset_least (n : ℕ) :
    ∃ y, IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (B (offset x n))} y := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  obtain ⟨x,_,ex,hx⟩ := reflect_offset e n (offset_below e n) h
  obtain ⟨y,hy,H⟩ := wellFounded_lt.has_min
    {x : O | (ω:O)^x=x ∧ Q 1 x (B (offset x n))} ⟨x,ex,hx⟩
  exact ⟨y,hy,fun z hz=>not_lt.mp (H z hz)⟩

/-- Index zero is the small Veblen cut. Index k+1 uses k+2 copies of the base. -/
noncomputable def longMinimum (n : ℕ) : O := (offset_least n).choose

private theorem offset_spec (n : ℕ) :
    IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (B (offset x n))} (longMinimum n) :=
  (offset_least n).choose_spec

theorem longMinimum_zero : longMinimum 0 = smallVeblenOrdinal :=
  ((offset_spec 0).unique (towerMinimum_least 1)).trans towerMinimum_one

theorem longMinimum_strictMono : StrictMono longMinimum := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨e,h⟩ := (offset_spec (n+1)).1
  obtain ⟨x,l,ex,hx⟩ := reflect_offset e n (offset_strict e (Nat.lt_succ_self n)) h
  exact ((offset_spec n).2 ⟨ex,hx⟩).trans_lt l

theorem longMinimum_bounds (n : ℕ) :
    smallVeblenOrdinal < longMinimum (n+1) ∧ longMinimum (n+1) < towerMinimum 2 ∧
    towerMinimum 2 < (⨆ k : ℕ, towerMinimum k) ∧
    (⨆ k : ℕ, towerMinimum k) < epsilonIntersectionMin := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  obtain ⟨x,l,ex,hx⟩ := reflect_offset e (n+1) (offset_below e (n+1)) h
  rw [←longMinimum_zero]
  exact ⟨longMinimum_strictMono (Nat.succ_pos _),((offset_spec _).2 ⟨ex,hx⟩).trans_lt l,
    (towerMinimum_strictMono (Nat.lt_succ_self 2)).trans_le (Ordinal.le_iSup towerMinimum 3),
    towerMinimum_sup_lt_intersection⟩

theorem longMinimum_least (hR : presents (· ≤ 1) true R) (k : ℕ) :
    IsLeast {a : O | ∃ b, LongPartner R k a b} (longMinimum (k+1)) := by
  have eq : {a : O | ∃ b, LongPartner R k a b} =
      {x : O | (ω:O)^x=x ∧ Q 1 x (B (offset x (k+1)))} := by
    ext x
    simp only [Set.mem_setOf_eq,longPartner_iff hR,presents_unique_fun hR hQ 1 (.inr le_rfl),offset]
  rw [eq]
  exact offset_spec _

/-- Componentwise least realization, and the exact outgoing row of the partner. -/
theorem longMinimum_realization (hR : presents (· ≤ 1) true R) (k : ℕ) :
    let x := longMinimum (k+1)
    let y := x ^ (x ^ ((k+1:ℕ):O))
    let d := x * ((k+2:ℕ):O)
    LongPartner R k x y ∧ (∀ z, R 1 y z ↔ y ≤ z ∧ z ≤ y+d) ∧
    ∀ a b, LongPartner R k a b → x ≤ a ∧ y ≤ b ∧ y+d ≤ b+a*((k+2:ℕ):O) := by
  intro x y d
  obtain ⟨e,r⟩ := (offset_spec (k+1)).1
  have eq : B d = y := longPartner_power e k
  have ap := epsilon_pos e
  have ad : x<d := mul_above ap k
  obtain ⟨db,cap⟩ := long_step ad (mul_small x _)
  have hit : Q 1 x (B d) := r
  have reach := (cap _).mpr ⟨le_self_add,le_rfl⟩
  refine ⟨?_,?_,?_⟩
  · unfold LongPartner
    rw [←eq,presents_unique_fun hR hQ 1 (.inr le_rfl)]
    exact ⟨ap,ad.trans db,rowOne_transitive hQ le_rfl hit reach,reach⟩
  · rw [←eq,presents_unique_fun hR hQ 1 (.inr le_rfl)]
    exact cap
  · intro a b h
    have xa := (longMinimum_least hR k).2 (show ∃ b, LongPartner R k a b from ⟨b,h⟩)
    have dd : d ≤ a*((k+2:ℕ):O) := mul_le_mul_left xa _
    have yb := eq.ge.trans ((bMono.monotone dd).trans (longPartner_bound hR h).2.1)
    exact ⟨xa,yb,add_le_add yb dd⟩

/-- The k=2 diagram is equivalent to the big Veblen reach criterion. -/
theorem longPartner_two_iff (hR : presents (· ≤ 1) true R) :
    (∃ b, LongPartner R 0 a b) ↔ 1 < a ∧ R 1 a (a ^ a) := by
  rw [longPartner_iff hR]
  have eq (e : (ω:O)^a=a) : B (a*((0+2:ℕ):O)) = a^a := by
    simpa only [Nat.zero_add,Nat.cast_one,opow_one] using longPartner_power e 0
  constructor
  · rintro ⟨e,r⟩
    exact ⟨one_lt_omega0.trans (omega_lt_of_epsilon e),by rwa [←eq e]⟩
  · rintro ⟨ha,h⟩
    have two : (2:O) ≤ a := by simpa only [Order.succ_eq_add_one,one_add_one_eq_two] using
      (Order.succ_le_iff.mpr ha)
    have le : a+a ≤ a^a := by
      calc
        a+a = a*2 := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
        _ ≤ a*a := mul_le_mul_right two _
        _ = a^(2:O) := by rw [←one_add_one_eq_two,opow_add_one,opow_one]
        _ ≤ a^a := opow_le_opow_right (zero_lt_one.trans ha) two
    have ea := (rowOne_double_iff hR (zero_lt_one.trans ha)).mp
      (rowOne_between hR le_rfl le_self_add le h)
    exact ⟨ea,by rwa [eq ea]⟩

theorem bigVeblen_reach_least (hR : presents (· ≤ 1) true R) :
    IsLeast {x : O | 1 < x ∧ R 1 x (x ^ x)} (longMinimum 1) := by
  simpa only [longPartner_two_iff hR] using longMinimum_least hR 0

/-- One absorption equality in a finite copy bounds the entire ladder at once. -/
theorem longMinimum_sup_lt_tower_two : (⨆ n : ℕ, longMinimum n) < towerMinimum 2 := by
  let a := towerMinimum 2
  have ea : (ω:O)^a=a := (towerMinimum_least 2).1.1
  have ap := epsilon_pos ea
  have ad : a < a*ω := by
    simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
  have E := nextEpsLevel_isLeast hQ a 0
  have sm : a*ω < nextEpsLevel hQ a 0 := by
    rw [epsilon_mul_omega_as_power ea]
    exact ((isNormal_opow one_lt_omega0).strictMono
      ((epsilon_is_limit E.1.1).add_one_lt E.1.2)).trans_eq E.1.1
  have lt : a*ω < bandTower a 1 := by
    change a*ω < (ω:O)^((ω:O)^(a+1))
    rw [←epsilon_mul_omega_as_power ea]
    exact lt_of_le_of_ne (right_le_opow _ one_lt_omega0)
      (fun h => sm.not_ge (E.2 ⟨h.symm,ad⟩))
  obtain ⟨x,y,l,ex,h,_,absorb⟩ := reflect_long ea 0 ad sm lt (towerMinimum_least 2).1.2
  have abs := absorb (by simpa only [mul_add,mul_one] using congrArg (a * ·) (show (1:O)+ω=ω from one_add_omega0))
  have below (k : ℕ) : x*(k:O) ≤ y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k+1:ℕ):O) = 1+(k:O) by exact_mod_cast Nat.add_comm k 1,mul_add,mul_one]
      exact (add_le_add le_rfl ih).trans_eq abs
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) l
  intro n
  have le : offset x n ≤ y :=
    (offset_strict ex (Nat.lt_succ_self n)).le.trans (below (n+2))
  have ax := offset_above (epsilon_pos ex) n
  exact (offset_spec n).2 ⟨ex,rowOne_between hQ le_rfl
    (ax.trans (long_step ax (offset_small _ n)).1).le (bMono.monotone le) h⟩

/-- The *base* also stops exactly at the endpoint. Both caps persist
in arbitrary higher presentations admitting zero and one. -/
theorem longMinimum_exact_caps {A : ℕ → Prop} (hR : presents A true R)
    (h0 : A 0) (h1 : A 1) (k : ℕ) :
    let x := longMinimum (k+1)
    let y := x ^ (x ^ ((k+1:ℕ):O))
    let c := y + x*((k+2:ℕ):O)
    c < epsilonIntersectionMin ∧ RowOneExactCap R x c ∧ RowOneExactCap R y c := by
  intro x y c
  have e : (ω:O)^x=x := (offset_spec (k+1)).1.1
  let d := x*((k+2:ℕ):O)
  have shape : B d=y := longPartner_power e k
  have ad := mul_above (epsilon_pos e) k
  have N := (nextEpsLevel_isLeast hQ x 0).1
  have sm : d < nextEpsLevel hQ x 0 := mul_small x _
  have pow (z : O) (hz : z < nextEpsLevel hQ x 0) : (ω:O)^z < nextEpsLevel hQ x 0 :=
    ((isNormal_opow one_lt_omega0).strictMono hz).trans_eq N.1
  have S : y < nextEpsLevel hQ x 0 := shape ▸ pow _ (pow _ sm)
  have below : c < nextEpsLevel hQ x 0 :=
    (show IsPrincipal (·+·) (nextEpsLevel hQ x 0) from N.1 ▸ isPrincipal_add_omega0_opow _) S sm
  have T := longMinimum_bounds k
  have xm : x < epsilonIntersectionMin := T.2.1.trans (T.2.2.1.trans T.2.2.2)
  have cm := below.trans_le ((nextEpsLevel_isLeast hQ x 0).2
    ⟨(iv6_intersection_min hQ le_rfl).choose_spec.1 0,xm⟩)
  have copy (z : O) (hz : z≤epsilonIntersectionMin) (u : O) : R 1 u z ↔ Q 1 u z :=
    iv6_epsilon_conservation hR h0 h1 hQ ((iv6_exact_remaining _).mpr rfl)
      ((hz.trans (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1.2.le).trans (le_succ _)) u
  have L : LongPartner Q k x y := (longMinimum_realization hQ k).1
  have xc := (copy _ cm.le x).mpr L.2.2.1
  have yc := (copy _ cm.le y).mpr L.2.2.2
  have ac := presented_row_le hR h1 xc
  have upper (z : O) (hz : R 1 x z) : z ≤ c := by
    by_contra! cz
    have next := (copy _ (succ_le_iff.mpr cm) x).mp
      (rowOne_between hR h1 (ac.trans (le_succ _)) (succ_le_iff.mpr cz) hz)
    have lt : B d + d < succ c := by rw [shape]; exact lt_succ _
    obtain ⟨u,v,ux,eu,h,eq,_⟩ := reflect_endpoint e (k+1) ad sm lt next
    rw [eq rfl] at h
    exact ux.not_ge ((offset_spec (k+1)).2 ⟨eu,h⟩)
  refine ⟨cm,⟨ac,fun z h=>⟨upper z,fun l=>rowOne_between hR h1 h l xc⟩⟩,
    le_self_add,fun z h=>⟨fun edge=>upper z ?_,fun l=>rowOne_between hR h1 h l yc⟩⟩
  exact rowOne_transitive hR h1 (rowOne_between hR h1 L.2.1.le le_self_add xc) edge

end LogicUnity.CrossRepo
