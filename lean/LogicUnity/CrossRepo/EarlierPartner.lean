import LogicUnity.CrossRepo.LongPartner
import Mathlib.Data.Fin.VecNotation

/-! The exact reflection staircase with a fixed earlier epsilon
parameter, in the original additive row-one presentation. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {a b t c : O} {R : Rows}

private theorem offset_partner_lower (hR : presents (· ≤ 1) true R)
    (pt : 0 < t) (tb : t < b) (edge : R 1 b (b+t)) : B t ≤ b := by
  have step := closure_le pt.ne' (reach_closure hR le_rfl _ _ edge tb.le)
    ((Order.one_le_iff_pos.mpr pt).trans_lt tb)
  rwa [one_mul] at step

private theorem offset_partner_cap (at' : a<t)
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

/-! Fixed earlier epsilon parameters for the first-long staircase. -/

/-- Both arcs with an earlier epsilon parameter held constant, instead
of the diagonal finite multiplier of `LongPartner`. -/
def EarlierPartner (R : Rows) (r a b : O) : Prop :=
  r < a ∧ a < b ∧ R 1 a (b+(a+r)) ∧ R 1 b (b+(a+r))

private theorem earlier_offset {r : O} (er : (ω:O)^r=r) (ra : r<a) :
    a < a+r ∧ a+r < nextEpsLevel hQ a 0 := by
  have N := (nextEpsLevel_isLeast hQ a 0).1
  have P : IsPrincipal (·+·) (nextEpsLevel hQ a 0) :=
    N.1 ▸ isPrincipal_add_omega0_opow _
  exact ⟨lt_add_of_pos_right _ (epsilon_pos er),P N.2 (ra.trans N.2)⟩

/-- For epsilon a and r the principal partner is literally a^r. -/
theorem earlierPartner_power {r : O} (ea : (ω:O)^a=a) (er : (ω:O)^r=r) :
    B (a+r) = a^r := by
  unfold B
  calc
    (ω:O)^((ω:O)^(a+r)) = (ω:O)^((ω:O)^a * (ω:O)^r) := by rw [opow_add]
    _ = (ω:O)^(a*r) := by rw [ea,er]
    _ = a^r := by rw [opow_mul,ea]

theorem earlierPartner_bound {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (h : EarlierPartner R r a b) :
    (ω:O)^a = a ∧ a^r ≤ b ∧ R 1 a (a^r) := by
  obtain ⟨ra,ab,arc,par⟩ := h
  have off := earlier_offset er ra
  have ap := (epsilon_pos er).trans ra
  have pp := ap.trans off.1
  have bP := principal_of_reach hR le_rfl par (lt_add_of_pos_right _ pp)
  have low := offset_partner_lower hR pp (bP ab (ra.trans ab)) par
  have ea := (rowOne_double_iff hR ap).mp
    (rowOne_between hR le_rfl le_self_add (add_le_add ab.le off.1.le) arc)
  rw [earlierPartner_power ea er] at low
  have next := (offset_partner_cap off.1 off.2).1
  rw [earlierPartner_power ea er] at next
  exact ⟨ea,low,rowOne_between hR le_rfl (off.1.trans next).le (low.trans le_self_add) arc⟩

theorem earlierPartner_realize {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (ra : r<a) (ea : (ω:O)^a=a) (hit : R 1 a (a^r)) :
    EarlierPartner R r a (a^r) ∧ RowOneExactCap R (a^r) (a^r+(a+r)) := by
  have off := earlier_offset er ra
  obtain ⟨lt,cap⟩ := offset_partner_cap off.1 off.2
  rw [earlierPartner_power ea er] at lt cap
  have upper : ∀ x, R 1 (a^r) x ↔ a^r ≤ x ∧ x ≤ a^r+(a+r) := by
    intro x
    rw [presents_unique_fun hR hQ 1 (.inr le_rfl)]
    exact cap x
  have endpoint := (upper _).2 ⟨le_self_add,le_rfl⟩
  exact ⟨⟨ra,off.1.trans lt,rowOne_transitive hR le_rfl hit endpoint,endpoint⟩,
    le_self_add,fun x h => (upper x).trans (and_iff_right h)⟩

theorem earlierPartner_iff {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (ra : r<a) :
    (∃ b, EarlierPartner R r a b) ↔ (ω:O)^a = a ∧ R 1 a (a^r) :=
  ⟨fun ⟨_,h⟩ => ⟨(earlierPartner_bound hR er h).1,(earlierPartner_bound hR er h).2.2⟩,
   fun ⟨ea,h⟩ => ⟨_,(earlierPartner_realize hR er ra ea h).1⟩⟩

private def earlierDiagram : Matrix :=
  .conj (.neg (.le 0 4)) (.conj (.neg (.le 2 0))
    (.conj (.add 0 4 1) (.conj (.add 2 1 3) (.conj (.row 1 0 3) (.row 1 2 3)))))

/-- If the base reaches beyond a complete earlier-parameter diagram,
the smaller copy can be required to keep r fixed. -/
theorem earlierPartner_pull {r : O} (hR : presents (·≤1) true R)
    (p : EarlierPartner R r a b) (lt : b+(a+r) < c) (hit : R 1 a c) :
    ∃ x<a, ∃ y, EarlierPartner R r x y := by
  let t : Fin 4 → O := ![a,a+r,b,b+(a+r)]
  have below (i : Fin 4) : t i < c := by
    fin_cases i
    · exact p.2.1.trans_le le_self_add |>.trans lt
    · exact le_add_self.trans_lt lt
    · exact le_self_add.trans_lt lt
    · exact lt
  have holds : earlierDiagram.eval R (·≤1) true (env 4 t (fun _ => r)) := by
    have ⟨ra,ab,hitA,hitB⟩ := p
    simp [earlierDiagram,Matrix.eval,env,t,not_le,ra,ab,hitA,hitB]
  obtain ⟨w,hw,h⟩ := pull hR le_rfl hit 4 1 earlierDiagram (by simp [earlierDiagram,Matrix.inScope])
    (fun _ => r) (fun _ _ => p.1) t below holds
  have eval : r < w 0 ∧ w 0 < w 2 ∧ w 0+r=w 1 ∧
      w 2+w 1=w 3 ∧ R 1 (w 0) (w 3) ∧ R 1 (w 2) (w 3) := by
    simpa [earlierDiagram,Matrix.eval,env,not_le] using h
  obtain ⟨ra,ab,add1,add2,e,f⟩ := eval
  exact ⟨w 0,hw 0,w 2,ra,ab,by rwa [add1,add2],by rwa [add1,add2]⟩

/-- At a least base, both exact caps and the componentwise least
partner follow in the original presentation. This does not assume
an ordinal notation theorem for the least base. -/
theorem earlierPartner_least_caps {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (least : IsLeast {a : O | ∃ b, EarlierPartner R r a b} a) :
    let b := a^r
    let c := b+(a+r)
    EarlierPartner R r a b ∧ RowOneExactCap R a c ∧ RowOneExactCap R b c ∧
    ∀ x y, EarlierPartner R r x y → a ≤ x ∧ b ≤ y ∧ c ≤ y+(x+r) := by
  intro b c
  obtain ⟨v,p⟩ := least.1
  obtain ⟨ea,_,strong⟩ := earlierPartner_bound hR er p
  obtain ⟨q,cap⟩ := earlierPartner_realize hR er p.1 ea strong
  have baseUpper (z : O) (e : R 1 a z) : z ≤ c := by
    by_contra! lt
    obtain ⟨x,bx,y,other⟩ := earlierPartner_pull hR q lt e
    exact bx.not_ge (least.2 ⟨y,other⟩)
  refine ⟨q,⟨q.2.1.le.trans le_self_add,fun z lo =>
    ⟨baseUpper z,fun hz => rowOne_between hR le_rfl lo hz q.2.2.1⟩⟩,cap,?_⟩
  intro x y v
  have lo := least.2 ⟨y,v⟩
  have low := (opow_le_opow_left r lo).trans (earlierPartner_bound hR er v).2.1
  exact ⟨lo,low,add_le_add low (add_le_add lo le_rfl)⟩

/-- One reach at a larger exponent forces a smaller diagram with
the earlier epsilon parameter still fixed. -/
theorem earlierPartner_reflect_exponent {r w : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (ea : (ω:O)^a=a) (rw' : r<w) (wa : w≤a)
    (hit : R 1 a (a^w)) :
    ∃ x<a, ∃ y, EarlierPartner R r x y := by
  have ra := rw'.trans_le wa
  have ap' := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have tb : a+r < a^r := ((offset_partner_cap (earlier_offset er ra).1
      (earlier_offset er ra).2).1).trans_eq (earlierPartner_power ea er)
  have reach : R 1 a (a^r) :=
    rowOne_between hR le_rfl ((earlier_offset er ra).1.trans tb).le
      (opow_le_opow_right (zero_lt_one.trans ap') rw'.le) hit
  obtain ⟨q,_⟩ := earlierPartner_realize hR er ra ea reach
  have ha : (2:O) ≤ a := ((natCast_lt_omega0 2).trans (omega_lt_of_epsilon ea)).le
  have bound : a^r+(a+r) < a^w := by
    calc
      a^r+(a+r) < a^r+a^r := (add_lt_add_iff_left _).2 tb
      _ = a^r*(2:O) := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
      _ ≤ a^r*a := mul_le_mul_right ha _
      _ = a^(r+1) := (opow_add_one a r).symm
      _ ≤ a^w := opow_le_opow_right (zero_lt_one.trans ap') (Order.add_one_le_of_lt rw')
  exact earlierPartner_pull hR q bound hit

/-- A fixed earlier epsilon parameter already has a witness strictly
below Big Veblen. Reflect below the diagonal with exponent L(1). -/
theorem earlierPartner_below_first_long {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (lo : r < longMinimum 1) :
    ∃ x < longMinimum 1, ∃ y, EarlierPartner R r x y := by
  have top := (bigVeblen_reach_least hR).1
  have ea : (ω:O)^(longMinimum 1)=longMinimum 1 :=
    ((longPartner_iff hR 0).1 (longMinimum_least hR 0).1).1
  exact earlierPartner_reflect_exponent hR er ea lo le_rfl top.2

theorem earlierPartner_has_least {r : O} (hR : presents (·≤1) true R)
    (er : (ω:O)^r=r) (lo : r < longMinimum 1) :
    ∃ a, IsLeast {x : O | ∃ b, EarlierPartner R r x b} a ∧
      r < a ∧ a < longMinimum 1 ∧ (ω:O)^a=a := by
  obtain ⟨x,hx,y,p⟩ := earlierPartner_below_first_long hR er lo
  obtain ⟨a,⟨b,q⟩,h⟩ := wellFounded_lt.has_min
    {x : O | ∃ b, EarlierPartner R r x b} ⟨x,y,p⟩
  have ax : a≤x := not_lt.mp (h x ⟨y,p⟩)
  exact ⟨a,⟨⟨b,q⟩,fun z hz => not_lt.mp (h z hz)⟩,q.1,
    ax.trans_lt hx,(earlierPartner_bound hR er q).1⟩

/-- A strictly increasing staircase of least earlier-parameter
diagrams is available natively below L(1). Its external value
and cofinality can be compared to a source notation separately. -/
abbrev BelowLongEpsilon := {r : O // (ω:O)^r=r ∧ r < longMinimum 1}

noncomputable def earlierNext (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) : BelowLongEpsilon :=
  let h := earlierPartner_has_least hR r.2.1 r.2.2
  ⟨h.choose,h.choose_spec.2.2.2,h.choose_spec.2.2.1⟩

theorem earlierNext_spec (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) :
    (r : O) < (earlierNext R hR r : O) ∧
      IsLeast {x : O | ∃ b, EarlierPartner R r x b} (earlierNext R hR r : O) :=
  let h := earlierPartner_has_least hR r.2.1 r.2.2
  ⟨h.choose_spec.2.1,h.choose_spec.1⟩

theorem earlierNext_strict (R : Rows) (hR : presents (·≤1) true R)
    {r w : BelowLongEpsilon} (lt : (r:O)<w) :
    (earlierNext R hR r : O) < (earlierNext R hR w : O) := by
  let a := earlierNext R hR w
  have h := earlierNext_spec R hR w
  obtain ⟨y,p⟩ := h.2.1
  have hit := (earlierPartner_bound hR w.2.1 p).2.2
  obtain ⟨c,lt,d,q⟩ := earlierPartner_reflect_exponent hR r.2.1 a.2.1 lt h.1.le hit
  exact ((earlierNext_spec R hR r).2.2 ⟨d,q⟩).trans_lt lt

noncomputable def epsilonStart : BelowLongEpsilon := by
  have lo : ε_ 0 ≤ longMinimum 0 := by
    rw [longMinimum_zero]
    exact epsilon_zero_le_of_omega0_opow_le (smallVeblen_least_original_omega_power hQ).1.1.le
  exact ⟨ε_ 0,omega0_opow_epsilon _,
    lo.trans_lt (longMinimum_strictMono (by decide : (0:ℕ)<1))⟩

noncomputable def earlierStaircase (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) : ℕ → BelowLongEpsilon
  | 0 => r
  | n+1 => earlierNext R hR (earlierStaircase R hR r n)

theorem earlierStaircase_strict (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) :
    StrictMono (fun n => (earlierStaircase R hR r n : O)) :=
  strictMono_nat_of_lt_succ (fun _ => (earlierNext_spec R hR _).1)

theorem earlierStaircase_caps (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) (n : ℕ) :
    let p : O := earlierStaircase R hR r n
    let a : O := earlierStaircase R hR r (n+1)
    let b := a^p
    let c := b+(a+p)
    EarlierPartner R p a b ∧ RowOneExactCap R a c ∧ RowOneExactCap R b c := by
  intro p a b c
  have H := earlierPartner_least_caps hR (earlierStaircase R hR r n).2.1
    (earlierNext_spec R hR (earlierStaircase R hR r n)).2
  exact ⟨H.1,H.2.1,H.2.2.1⟩

/-- The entire canonical diagram fits below every epsilon point
strictly above its base. -/
theorem earlierPartner_endpoint_small {r e : O}
    (er : (ω:O)^r=r) (ea : (ω:O)^a=a) (ee : (ω:O)^e=e)
    (ra : r<a) (ae : a<e) : a^r+(a+r)<e := by
  have P : IsPrincipal (·+·) e := ee ▸ isPrincipal_add_omega0_opow _
  have d : a+r<e := P ae (ra.trans ae)
  have pow (x : O) (h : x<e) : (ω:O)^x<e :=
    ((isNormal_opow one_lt_omega0).strictMono h).trans_eq ee
  have b : a^r<e := (earlierPartner_power ea er) ▸ pow _ (pow _ d)
  exact P b d

/-- Consecutive diagrams occupy disjoint ordinal intervals. -/
theorem earlierStaircase_endpoint_next (R : Rows) (hR : presents (·≤1) true R)
    (r : BelowLongEpsilon) (n : ℕ) :
    let p : O := earlierStaircase R hR r n
    let a : O := earlierStaircase R hR r (n+1)
    let e : O := earlierStaircase R hR r (n+2)
    a^p+(a+p)<e := by
  intro p a e
  have s := earlierStaircase_strict R hR r
  exact earlierPartner_endpoint_small (earlierStaircase R hR r n).2.1
    (earlierStaircase R hR r (n+1)).2.1 (earlierStaircase R hR r (n+2)).2.1
    (s (Nat.lt_succ_self n)) (s (Nat.lt_succ_self (n+1)))

/-- A capped first-row reach strictly below the first unbounded
source retains its exact cap when higher additive rows are present. -/
theorem rowOne_cap_conservation_below_core {A : ℕ → Prop}
    (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (inside : c < epsilonIntersectionMin)
    (cap : RowOneExactCap (canon (·≤1) true) a c) :
    RowOneExactCap R a c := by
  have agree (z : O) (hz : z≤epsilonIntersectionMin) : R 1 a z ↔ Q 1 a z :=
    iv6_epsilon_conservation hR h0 h1 hQ ((iv6_exact_remaining _).mpr rfl)
      ((hz.trans (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1.2.le).trans (le_succ _)) a
  refine ⟨cap.1,fun z lo => ⟨?_,fun le => (agree z (le.trans inside.le)).2 ((cap.2 z lo).2 le)⟩⟩
  intro h
  by_contra! bad
  have q := (agree (Order.succ c) (succ_le_iff.mpr inside)).1
    (rowOne_between hR h1 (cap.1.trans (le_succ _)) (Order.succ_le_of_lt bad) h)
  exact (Order.lt_succ c).not_ge ((cap.2 _ (cap.1.trans (le_succ _))).1 q)

/-- Every native staircase diagram and its two exact caps are
unchanged in any additive presentation containing rows zero and one. -/
theorem earlierStaircase_caps_higher {A : ℕ → Prop}
    (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (r : BelowLongEpsilon) (n : ℕ) :
    let p : O := earlierStaircase (canon (·≤1) true) hQ r n
    let a : O := earlierStaircase (canon (·≤1) true) hQ r (n+1)
    let b := a^p
    let c := b+(a+p)
    c < epsilonIntersectionMin ∧ EarlierPartner R p a b ∧
      RowOneExactCap R a c ∧ RowOneExactCap R b c := by
  intro p a b c
  obtain ⟨q,ac,bc⟩ := earlierStaircase_caps Q hQ r n
  have ap := (earlierStaircase Q hQ r (n+1)).2
  have ep := (earlierStaircase Q hQ r n).2.1
  have am : a < epsilonIntersectionMin := ap.2.trans
    ((longMinimum_bounds 0).2.1.trans
      ((longMinimum_bounds 0).2.2.1.trans (longMinimum_bounds 0).2.2.2))
  let e := nextEpsLevel hQ a 0
  have E := (nextEpsLevel_isLeast hQ a 0).1
  have q' : a+p < e := (earlier_offset ep q.1).2
  have pow (x : O) (h : x<e) : (ω:O)^x < e :=
    ((isNormal_opow one_lt_omega0).strictMono h).trans_eq E.1
  have eq : B (a+p) = b := earlierPartner_power ap.1 ep
  have hb : b < e := eq ▸ pow _ (pow _ q')
  have ee : (ω:O)^e=e := E.1
  have em : e ≤ epsilonIntersectionMin :=
    (nextEpsLevel_isLeast hQ a 0).2 ⟨(iv6_intersection_min hQ le_rfl).choose_spec.1 0,am⟩
  have cut : c < epsilonIntersectionMin :=
    ((show IsPrincipal (·+·) e from ee ▸ isPrincipal_add_omega0_opow _) hb q').trans_le em
  have ar := rowOne_cap_conservation_below_core hR h0 h1 cut ac
  have br := rowOne_cap_conservation_below_core hR h0 h1 cut bc
  exact ⟨cut,⟨q.1,q.2.1,(ar.2 _ ar.1).2 le_rfl,(br.2 _ br.1).2 le_rfl⟩,ar,br⟩

end LogicUnity.CrossRepo
