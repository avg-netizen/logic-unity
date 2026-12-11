import LogicUnity.CrossRepo.OriginalGammaOrdinalOffsets

/-! The complete one-partner family: finite leading square coefficient
and an ordinal source multiplier within that square block. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

def squareWeightTop (k : ℕ) (u a : O) : O := (a*a)*(k:O)+a*u
def squareWeightTail (k : ℕ) (u a r : O) : O := squareWeightTop k u a+r

private theorem weightSquareLt {a : O} (ae : (ω : O)^a=a) : a < a*a := by
  simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ae)).strictMono
    (one_lt_omega0.trans (omega_lt_of_epsilon ae))

private theorem weightBaseLe (a : O) {k : ℕ} (hk : 1 ≤ k) : a*a ≤ (a*a)*(k:O) := by
  simpa only [mul_one] using mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast hk) (a*a)

private theorem weightOnePlusLe (a : O) {k : ℕ} (hk : 2 ≤ k) (aa : a ≤ a*a) :
    a*a+a ≤ (a*a)*(k:O) := by
  calc
    a*a+a ≤ a*a+a*a := add_le_add_right aa _
    _ = (a*a)*((2:ℕ):O) := by
      rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
    _ ≤ (a*a)*(k:O) := mul_le_mul_right (by exact_mod_cast hk) _

private theorem weightTopLow {a : O} (ae : (ω : O)^a=a) {k : ℕ} (hk : 2 ≤ k) (u : O) :
    a ≤ squareWeightTop k u a :=
  (weightSquareLt ae).le.trans ((weightBaseLe a (by omega)).trans le_self_add)

private theorem weightTailLow {a : O} (ae : (ω : O)^a=a) {k : ℕ} (hk : 2 ≤ k) (u r : O) :
    a ≤ squareWeightTail k u a r :=
  (weightTopLow ae hk u).trans le_self_add

private theorem weightBelowSquare {a u r : O} (ae : (ω : O)^a=a) (ua : u < a) (ra : r < a) :
    a*u+r < a*a := by
  have h := (isNormal_add_right (a*u)).strictMono ra
  rw [← mul_add_one] at h
  exact h.trans_le ((isNormal_mul_right (epsilon_pos ae)).monotone
    (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ua))

private theorem weightEps {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq g
  rw [← veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0 : O)

private theorem scaled_tail_term (u : O) :
    ∃ T : O → BandTerm, ∀ {a r : O}, (ω : O)^a=a → u < a → r < a →
      (T r).Valid a ∧ (T r).val a = a*u+r := by
  by_cases uz : u=0
  · subst u
    exact ⟨BandTerm.old,fun _ _ h => ⟨h,by simp [BandTerm.val]⟩⟩
  · obtain ⟨T,_,yes⟩ := internal_mul_tail_term u (pos_of_ne_zero uz)
    exact ⟨T,yes⟩

private theorem weightedTerm (k : ℕ) (hk : 2 ≤ k) (u : O) :
    ∃ T : O → BandTerm, (∀ r, (T r).IsNew) ∧ ∀ {a r : O},
     (ω : O)^a=a → u < a → r < a → (T r).Valid a ∧ (T r).val a=squareWeightTail k u a r := by
  obtain ⟨U,valid⟩ := scaled_tail_term u
  let T (r : O) := BandTerm.node (.node .root 2 (.old 0)) k (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  have ap := epsilon_pos ea
  have two : a*((2:ℕ):O)=a+a := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
  have tw : (BandTerm.node .root 2 (.old 0)).val a=a+a := by
    simp only [BandTerm.val,ea,add_zero,two]
  have head : (BandTerm.node .root 2 (.old 0)).Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < 2 ∧ 0 < ω^a ∧ a < (BandTerm.node .root 2 (.old 0)).val a
    rw [tw,ea]
    exact ⟨trivial,ap,le_rfl,by decide,ap,lt_add_of_pos_right a ap⟩
  obtain ⟨urt,ure⟩ := valid ea ua ra
  have ex : (ω : O)^((BandTerm.node .root 2 (.old 0)).val a)=a*a := by rw [tw,opow_add,ea]
  have val : (T r).val a=squareWeightTail k u a r := by
    change ω^((BandTerm.node .root 2 (.old 0)).val a)*(k:O)+(U r).val a=_
    rw [ex,ure,squareWeightTail,squareWeightTop,add_assoc]
  refine ⟨⟨head,urt,(le_self_add : a ≤ a+a).trans_eq tw.symm,by omega,?_,?_⟩,val⟩
  · rw [ure,ex]
    exact weightBelowSquare ea ua ra
  · rw [val]
    exact (weightSquareLt ea).trans_le
      ((weightBaseLe a (by omega)).trans (le_self_add.trans le_self_add))

private theorem arbitrary_scale_trace (hR : presents (· ≤ 1) true R)
    {a u : O} (ea : (ω : O)^a=a) (ua : u < a) :
    ∃ S : Finset O, a*u∈S ∧ (∀ x∈S,x ≤ a*u+scaleTail u) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x < a → f x=x) →
        (ω : O)^f a=f a → u < f a → f a*u ≤ f (a*u) := by
  by_cases z : u=0
  · subst u
    refine ⟨{0},by simp,?_,?_⟩
    · intro x hx
      simpa [Finset.mem_singleton.mp hx] using (zero_le : 0 ≤ a*0+scaleTail 0)
    · intro f _ _ _ _
      simpa using (zero_le : (0:O)≤f 0)
  · obtain ⟨S,_,h1,h2,h3⟩ := finite_internal_scale_trace hR ea u (pos_of_ne_zero z) ua
    exact ⟨S,h1,h2,h3⟩

/-- Reflecting a weighted square preserves every finite square partial
sum and forces the old ordinal source multiplier separately. -/
theorem weighted_tail_succ_reflect (hR : presents (· ≤ 1) true R) {k : ℕ}
    (hk : 2 ≤ k) {u a r : O} (ea : (ω : O)^a=a) (ua : u < a) (ra : r < a)
    (reach : R 1 a (squareWeightTail k u a (r+1))) :
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ u < d ∧ r < d ∧ (ω : O)^d=d ∧
      R 1 d (squareWeightTail k u d r) := by
  classical
  intro p pa
  obtain ⟨S,uS,cap,force⟩ := arbitrary_scale_trace hR ea ua
  let b := a*a
  let v := b+a
  let B (j : ℕ) := b*(j:O)
  let w := B k+a*u
  let t := squareWeightTail k u a r
  let T : Finset O := (Finset.range (k+1)).image B
  let F : Finset O := (({0,p,a,b,v,w,u,r,t} : Finset O) ∪ S) ∪ T
  have ab : a < b := weightSquareLt ea
  have bb : b ≤ B k := weightBaseLe a (by omega)
  have bw : B k ≤ w := le_self_add
  have wt : w ≤ t := le_self_add
  have vw : v ≤ w := (weightOnePlusLe a hk ab.le).trans bw
  have step : squareWeightTail k u a (r+1)=Order.succ t := by
    simp only [squareWeightTail,t,Order.succ_eq_add_one,add_assoc]
  have bound (x : O) (hx : x∈F) : x < squareWeightTail k u a (r+1) := by
    rw [step]
    apply (Order.lt_succ_iff).mpr
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact zero_le
        · exact pa.le.trans (ab.le.trans (bb.trans (bw.trans wt)))
        · exact ab.le.trans (bb.trans (bw.trans wt))
        · exact bb.trans (bw.trans wt)
        · exact vw.trans wt
        · exact wt
        · exact ua.le.trans (ab.le.trans (bb.trans (bw.trans wt)))
        · exact ra.le.trans (ab.le.trans (bb.trans (bw.trans wt)))
        · rfl
      · exact (cap _ hx).trans ((weightBelowSquare ea ua ((scaleTail_le u).trans_lt ua)).le.trans
          (bb.trans (bw.trans wt)))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have jk : (j:O)≤(k:O) := by exact_mod_cast (show j ≤ k by have := Finset.mem_range.mp hj; omega)
      exact (mul_le_mul_right jk b).trans (bw.trans wt)
  obtain ⟨f,hf,fix,ord,row,add⟩ :=
    ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
  have fz : (0:O)∈F := by simp [F]
  have fa : a∈F := by simp [F]
  have fb : b∈F := by simp [F]
  have fv : v∈F := by simp [F]
  have fw : w∈F := by simp [F]
  have fp : p∈F := by simp [F]
  have fU : u∈F := by simp [F]
  have fr : r∈F := by simp [F]
  have ft : t∈F := by simp [F]
  have inc {x : O} (hx : x∈S) : x∈F := Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have inB {j : ℕ} (hj : j ≤ k) : B j∈F :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
    lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
  have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
  have ud : u < f a := (fix u fU ua) ▸ lt fU fa ua
  have rd : r < f a := (fix r fr ra) ▸ lt fr fa ra
  have da : f a < a := hf a fa
  have fbgt : f a < f b := lt fa fb ab
  have inputB : R 1 b v := ((epsilon_square_target_cap hR ea).2 v le_self_add).mpr le_rfl
  have dB : R 1 (f a) (f b) :=
    (row 1 le_rfl a fa b fb).mp (rowOne_between hR le_rfl ab.le (bound b fb).le reach)
  have endB : R 1 (f b) (f b+f a) := by
    have eq := (add rfl b fb a fa v fv).mp rfl
    rw [eq]
    exact (row 1 le_rfl b fb v fv).mp inputB
  have together := rowOne_transitive hR le_rfl dB endB
  have dg := (presented_gamma_gadget_iff hR).mp ⟨zero_le.trans_lt pd,f b,fbgt,together,endB⟩
  have de := weightEps dg
  have sq := (presented_gamma_gadget_least_partner hR dg).2 ⟨fbgt,together,endB⟩
  have copy : AddCopy R 1 S f := by
    refine ⟨fun _ hx _ hy h => lt (inc hx) (inc hy) h,?_ ,?_ ,?_⟩
    · intro x hx
      constructor
      · intro eq
        subst x
        exact fix 0 fz (epsilon_pos ea)
      · intro eq
        by_contra! hx0
        have z := lt fz (inc hx) (pos_of_ne_zero hx0)
        rw [fix 0 fz (epsilon_pos ea),eq] at z
        exact (lt_irrefl 0) z
    · exact fun x hx y hy z hz h => (add rfl x (inc hx) y (inc hy) z (inc hz)).mp h
    · exact fun j hj x hx y hy h => (row j hj x (inc hx) y (inc hy)).mp h
  have scale := force f copy (fun x hx xa => fix x (inc hx) xa) de ud
  have sumB (j : ℕ) (hj : j ≤ k) : f (B j)=f b*(j:O) := by
    induction j with
    | zero => simp [B,fix 0 fz (epsilon_pos ea)]
    | succ j ih =>
      have eq : B j+b=B (j+1) := by simp [B,Nat.cast_succ,mul_add,mul_one,add_assoc]
      rw [← (add rfl _ (inB (by omega)) b fb _ (inB hj)).mp eq,ih (by omega)]
      simp [Nat.cast_succ,mul_add,mul_one]
  have eW := (add rfl (B k) (inB le_rfl) (a*u) (inc uS) w fw).mp rfl
  have eT := (add rfl w fw r fr t ft).mp rfl
  rw [eW.symm,sumB k le_rfl,fix r fr ra] at eT
  have lower : squareWeightTail k u (f a) r ≤ f t := by
    rw [← eT,squareWeightTail,squareWeightTop]
    exact add_le_add_left (add_le_add (mul_le_mul_left sq _) scale) _
  have reachT : R 1 (f a) (f t) := (row 1 le_rfl a fa t ft).mp
    (rowOne_between hR le_rfl (weightTailLow ea hk u r) (bound t ft).le reach)
  exact ⟨f a,pd,da,ud,rd,de,rowOne_between hR le_rfl (weightTailLow de hk u r) lower reachT⟩

theorem weighted_tail_succ_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k) {u a r : O}
    (ea : (ω : O)^a=a) (ua : u < a) (ra : r < a) :
    R 1 a (squareWeightTail k u a (r+1)) ↔
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ u < d ∧ r < d ∧ (ω : O)^d=d ∧ R 1 d (squareWeightTail k u d r) := by
  refine ⟨weighted_tail_succ_reflect hR hk ea ua ra,?_⟩
  intro cof
  obtain ⟨T,new,agree⟩ := weightedTerm k hk u
  obtain ⟨tv,trans⟩ := agree ea ua ra
  have H := rowOne_succ_of_cofinal_bandTerms hR ea tv (new r) (by
    intro p hp
    obtain ⟨d,pd,da,ud,rd,de,h⟩ := cof p hp
    obtain ⟨dV,dEq⟩ := agree de ud rd
    exact ⟨d,da,pd,de,dV,dEq.symm ▸ h⟩)
  rw [trans,Order.succ_eq_add_one] at H
  simpa [squareWeightTail,add_assoc] using H

private theorem weight_restrict_to_top (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k) {u a r : O}
    (ea : (ω : O)^a=a) (reach : R 1 a (squareWeightTail k u a r)) :
    R 1 a (squareWeightTop k u a) :=
  rowOne_between hR le_rfl (weightTopLow ea hk u) le_self_add reach

/-- Any normal index map that enumerates a fixed series endpoint also
calibrates its entire short ordinal tail. -/
theorem weighted_tail_iff_index_of_normal (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k) {u : O}
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → u < a → (R 1 a (squareWeightTop k u a) ↔ a∈Set.range f)) :
    ∀ r i : O, u < f i → r < f i →
      (R 1 (f i) (squareWeightTail k u (f i) r) ↔
        (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i ua ra
    let a : O := f i
    have ea := eps i
    have ap := epsilon_pos ea
    have base : R 1 a (squareWeightTop k u a) := (eligible ea ua).mpr ⟨i,rfl⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · simpa [squareWeightTail] using base
    · have qa : q < a := (Order.lt_succ q).trans ra
      rw [Order.succ_eq_add_one q,weighted_tail_succ_iff hR hk ea ua qa]
      constructor
      · intro cof
        have ip : 0 < i := by
          apply pos_of_ne_zero
          intro iz
          obtain ⟨d,_,da,ud,_,de,dr⟩ := cof 0 ap
          obtain ⟨j,hj⟩ := (eligible de ud).mp (weight_restrict_to_top hR hk de dr)
          exact (not_lt_of_ge (hf.monotone (show 0 ≤ j from zero_le))) (iz ▸ (hj ▸ da))
        have cm : CofinalMultiples ((ω:O)^q) i := by
          intro j ji
          obtain ⟨d,dj,da,ud,qd,de,dr⟩ := cof (f j) (hf.strictMono ji)
          obtain ⟨k,hk⟩ := (eligible de ud).mp (weight_restrict_to_top hR hk de dr)
          have jk : j < k := hf.strictMono.lt_iff_lt.mp (hk ▸ dj)
          have ki : k < i := hf.strictMono.lt_iff_lt.mp (hk ▸ da)
          obtain ⟨w,hw⟩ := ((ih q (Order.lt_succ _) k (hk ▸ ud) (hk ▸ qd)).mp (hk ▸ dr)).1
          exact ⟨w,hw ▸ jk,hw ▸ ki⟩
        refine ⟨?_,fun _ => ip⟩
        rw [← Order.succ_eq_add_one,opow_succ]
        exact (cofinalMultiples_iff (opow_pos _ omega0_pos) ip).mp cm
      · rintro ⟨dv,ip⟩ p pa
        have ip' := ip (by rw [← Order.succ_eq_add_one]; exact zero_le.trans_lt (Order.lt_succ _))
        have cm : CofinalMultiples ((ω:O)^q) i :=
          (cofinalMultiples_iff (opow_pos _ omega0_pos) ip').mpr
            (by simpa only [← Order.succ_eq_add_one,opow_succ] using dv)
        have il := limit_of_cofinal_above ip' (fun x xi => by
          obtain ⟨w,xw,wi⟩ := cm x xi
          exact ⟨_,wi,xw⟩)
        obtain ⟨x,xi,px⟩ := (hf.lt_iff_exists_lt il).mp (max_lt (max_lt pa qa) ua)
        obtain ⟨w,xw,wi⟩ := cm x xi
        let j := (ω:O)^q*w
        have gd : max (max p q) u < f j := px.trans (hf.strictMono xw)
        have uj := (le_max_right (max p q) u).trans_lt gd
        have qj := ((le_max_right p q).trans (le_max_left (max p q) u)).trans_lt gd
        have reach := (ih q (Order.lt_succ _) j uj qj).mpr ⟨⟨w,rfl⟩,fun _=>zero_le.trans_lt xw⟩
        exact ⟨f j,((le_max_left p q).trans (le_max_left (max p q) u)).trans_lt gd,hf.strictMono wi,uj,qj,eps j,reach⟩
    · let S := squareWeightTop k u a
      have low : a ≤ S := weightTopLow ea hk u
      constructor
      · intro reach
        have below {q : O} (qr : q < r) : R 1 a (squareWeightTail k u a q) :=
          rowOne_between hR le_rfl (weightTailLow ea hk u q)
            ((isNormal_add_right S).monotone qr.le) reach
        have one := Ordinal.one_lt_of_isSuccLimit lim
        have ip := ((ih 1 one i ua (one.trans ra)).mp (below one)).2 zero_lt_one
        exact ⟨(limit_power_dvd lim).mpr
          (fun q qr _ => ((ih q qr i ua (qr.trans ra)).mp (below qr)).1),fun _ => ip⟩
      · rintro ⟨dv,ip⟩
        change R 1 a (S+r)
        apply rowOne_right_at_limit hR le_rfl (low.trans_lt (lt_add_of_pos_right S lim.bot_lt))
          (fun _ h => (isSuccLimit_add S lim).isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bR
        by_cases bS : b < S
        · exact rowOne_between hR le_rfl ab bS.le base
        · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt bS)
          have qr : b-S < r := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ bR)
          have rr := (ih (b-S) qr i ua (qr.trans ra)).mpr
            ⟨(power_dvd_power qr.le).trans dv,fun _ => ip lim.bot_lt⟩
          exact eq ▸ rr

/-- At the next whole source offset the normal index map is forced to
fix the source. This is the uniform step that advances the family. -/
theorem square_weight_next_iff_fixed (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k) {u : O}
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → u < a → (R 1 a (squareWeightTop k u a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ua : u < a) :
    R 1 a (squareWeightTop k (u+1) a) ↔ f a=a := by
  rw [show squareWeightTop k (u+1) a=squareWeightTail k u a a by
    simp [squareWeightTop,squareWeightTail,mul_add,mul_one,add_assoc]]
  have ap := epsilon_pos ea
  have al := epsilon_is_limit ea
  let S := squareWeightTop k u a
  have lo : a ≤ S := weightTopLow ea hk u
  constructor
  · intro reach
    obtain ⟨i,ie⟩ := (eligible ea ua).mp (weight_restrict_to_top hR hk ea reach)
    have tail (r : O) (ra : r < a) : (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) := by
      apply (weighted_tail_iff_index_of_normal hR hk f hf eps eligible r i (ie ▸ ua) (ie ▸ ra)).mp
      rw [ie]
      exact rowOne_between hR le_rfl (weightTailLow ea hk u r)
        ((isNormal_add_right S).monotone ra.le) reach
    have ip := (tail 1 (Ordinal.one_lt_of_isSuccLimit al)).2 zero_lt_one
    have div := (limit_power_dvd al).mpr (fun r ra _=> (tail r ra).1)
    have ai : a ≤ i := Ordinal.le_of_dvd ip.ne' (ea ▸ div)
    have ia : i ≤ a := ie ▸ hf.strictMono.le_apply
    exact (le_antisymm ai ia).symm ▸ ie
  · intro fix
    change R 1 a (S+a)
    apply rowOne_right_at_limit hR le_rfl (lo.trans_lt (lt_add_of_pos_right S ap))
      (fun _ h => (isSuccLimit_add S al).isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b hb hB
    by_cases early : b < S
    · exact rowOne_between hR le_rfl hb early.le ((eligible ea ua).mpr ⟨a,fix⟩)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt early)
      have ra : b-S < a := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ hB)
      have dv : (ω : O)^(b-S) ∣ a := (power_dvd_power ra.le).trans ⟨1,by simpa using ea.symm⟩
      have h := (weighted_tail_iff_index_of_normal hR hk f hf eps eligible (b-S) a
        (fix.symm ▸ ua) (fix.symm ▸ ra)).mpr ⟨dv,fun _=>ap⟩
      rw [fix] at h
      exact eq ▸ h

noncomputable def squareWeightStage (k : ℕ) (u : O) : O → O :=
  veblenWith (scale k) (1+u)

private theorem squareWeightStage_normal (k : ℕ) (u : O) : IsNormal (squareWeightStage k u) :=
  isNormal_veblenWith (calibrates k).normal _

private theorem squareWeightStage_eps (k : ℕ) (u i : O) :
    (ω : O)^(squareWeightStage k u i)=squareWeightStage k u i := by
  apply (calibrates k).epsilon
  have h := veblenWith_veblenWith_of_lt (calibrates k).normal
    (show (0:O)<1+u from zero_lt_one.trans_le le_self_add) i
  rwa [veblenWith_zero] at h

private theorem one_add_le_right_succ (u : O) : 1+u ≤ u+1 := by
  by_cases h : u < ω
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le
  · rw [one_add_of_omega0_le (le_of_not_gt h)]
    exact le_self_add

/-- Starting at a known square boundary, the relative Veblen hierarchy
calibrates the complete next square block. -/
theorem square_weight_phase_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k)
    (boundary : ∀ {a : O}, (ω : O)^a=a → (R 1 a ((a*a)*(k:O)) ↔ scale k a=a)) :
    ∀ (u a : O), (ω : O)^a=a → u ≤ a →
      (R 1 a (squareWeightTop k u a) ↔ a∈Set.range (squareWeightStage k u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · simpa only [squareWeightTop,mul_zero,add_zero,squareWeightStage,
        veblenWith_one (calibrates k).normal,mem_range_deriv (calibrates k).normal] using boundary ea
    · have qa := (Order.lt_succ q).trans_le ua
      rw [Order.succ_eq_add_one q,
        square_weight_next_iff_fixed hR hk (squareWeightStage k q)
          (squareWeightStage_normal k q) (squareWeightStage_eps k q)
          (fun {b} bE qb => ih q (Order.lt_succ q) b bE qb.le) ea qa]
      change veblenWith (scale k) (1+q) a=a ↔
        a∈Set.range (veblenWith (scale k) (1+(q+1)))
      rw [←add_assoc,veblenWith_add_one (calibrates k).normal,
        mem_range_deriv (isNormal_veblenWith (calibrates k).normal (1+q))]
    · have eU : 1+u=u := one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)
      have N := (isNormal_add_right ((a*a)*(k:O))).comp (isNormal_mul_right (epsilon_pos ea))
      have range_iff : (a∈Set.range (squareWeightStage k u)) ↔
          ∀ j < u, veblenWith (scale k) j a=a := by
        rw [squareWeightStage,eU,mem_range_veblenWith (calibrates k).normal lim.ne_bot]
      rw [range_iff]
      constructor
      · intro reach j ju
        have s := lim.isSuccPrelimit.succ_lt ju
        have rj := rowOne_between hR le_rfl (weightTopLow ea hk (Order.succ j))
          (N.monotone s.le) reach
        have rg := (ih (Order.succ j) s a ea (s.le.trans ua)).mp rj
        exact (mem_range_veblenWith (calibrates k).normal
          (zero_lt_one.trans_le (le_self_add : (1:O)≤1+Order.succ j)).ne').mp rg j
          ((Order.lt_succ j).trans_le le_add_self)
      · intro fix
        have limN : IsSuccLimit (squareWeightTop k u a) := N.map_isSuccLimit lim
        have strict : a < squareWeightTop k u a :=
          (weightSquareLt ea).trans_le ((weightBaseLe a (by omega)).trans le_self_add)
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h => limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (N.lt_iff_exists_lt lim).mp bu
        have qF : a∈Set.range (squareWeightStage k q) :=
          (mem_range_veblenWith (calibrates k).normal
            (zero_lt_one.trans_le (le_self_add : (1:O)≤1+q)).ne').mpr
            (fun j jq => fix j (jq.trans ((one_add_le_right_succ q).trans_lt
              (lim.isSuccPrelimit.succ_lt qu))))
        have rq := (ih q qu a ea (qu.le.trans ua)).mpr qF
        exact rowOne_between hR le_rfl ab bq.le rq

/-- A complete square block advances the finite leading coefficient
and exactly one diagonal scale. -/
theorem square_weight_boundary_next (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k)
    (boundary : ∀ {a : O}, (ω : O)^a=a → (R 1 a ((a*a)*(k:O)) ↔ scale k a=a))
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a ((a*a)*((k+1:ℕ):O)) ↔ scale (k+1) a=a := by
  have eq : (a*a)*((k+1:ℕ):O)=squareWeightTop k a a := by
    rw [Nat.cast_succ,mul_add,mul_one,squareWeightTop]
  have modl := square_weight_phase_iff hR hk boundary a a ea le_rfl
  have one : 1+a=a := one_add_of_omega0_le (omega_lt_of_epsilon ea).le
  rw [eq,modl,squareWeightStage,one]
  constructor
  · rintro ⟨i,hi⟩
    change veblenWith (scale k) a 0=a
    have lo := left_le_veblenWith (calibrates k).normal (calibrates k).positive a 0
    have hi' := ((isNormal_veblenWith (calibrates k).normal a).monotone
      (zero_le : 0 ≤ i)).trans_eq hi
    exact le_antisymm hi' lo
  · exact fun e => ⟨0,e⟩

theorem square_weight_boundary_iff (hR : presents (· ≤ 1) true R) :
    ∀ k : ℕ, 2 ≤ k → ∀ a : O, (ω : O)^a=a →
      (R 1 a ((a*a)*(k:O)) ↔ scale k a=a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk a ea
    by_cases ke : k=2
    · subst k; exact square_double_iff_scale_two hR ea
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      exact square_weight_boundary_next hR (by omega : 2 ≤ j)
        (fun {x} xe => ih j (Nat.lt_succ_self j) (by omega) x xe) ea

theorem square_weight_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k)
    {a u : O} (ea : (ω : O)^a=a) (ua : u ≤ a) :
    R 1 a (squareWeightTop k u a) ↔ a∈Set.range (squareWeightStage k u) :=
  square_weight_phase_iff hR hk (fun {b} eb => square_weight_boundary_iff hR k hk b eb) u a ea ua

theorem square_weight_tail_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (hk : 2 ≤ k)
    (u r i : O) (ui : u < squareWeightStage k u i) (ri : r < squareWeightStage k u i) :
    R 1 (squareWeightStage k u i) (squareWeightTail k u (squareWeightStage k u i) r) ↔
      (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) :=
  weighted_tail_iff_index_of_normal hR hk (squareWeightStage k u)
    (squareWeightStage_normal k u) (squareWeightStage_eps k u)
    (fun {a} ea ua => square_weight_iff hR hk ea ua.le) r i ui ri

noncomputable def onePartnerRank (m x : ℕ) : O → O :=
  veblenWith (scale (m+1)) (1+(x:O))

private theorem onePartnerRank_normal (m x : ℕ) : IsNormal (onePartnerRank m x) :=
  isNormal_veblenWith (calibrates (m+1)).normal _

private theorem onePartnerRank_epsilon (m x : ℕ) (i : O) :
    (ω : O)^(onePartnerRank m x i)=onePartnerRank m x i :=
  squareWeightStage_eps (m+1) (x:O) i

private theorem onePartnerTop_eq (a : O) (m x : ℕ) :
    nestedTop a (nestedPower a 0) m x =
      if m=0 then squareOrdinalTop (1+(x:O)) a
      else squareWeightTop (m+1) (x:O) a := by
  have sq : nestedPower a 0=a*a := by change a^((2:ℕ):O)=a*a; rw [opow_natCast,pow_two]
  rw [sq]
  cases m with
  | zero => simp [nestedTop,squareOrdinalTop]
  | succ m => simp only [nestedTop,squareWeightTop,if_neg (Nat.succ_ne_zero _)]

private theorem onePartner_top_iff (hR : presents (· ≤ 1) true R) (m x : ℕ) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a 0) m x) ↔ a∈Set.range (onePartnerRank m x) := by
  have wa := omega_lt_of_epsilon ea
  have xa : (x:O)<a := (natCast_lt_omega0 x).trans wa
  rw [onePartnerTop_eq]
  by_cases mz : m=0
  · subst m
    have h : (1:O)+(x:O)=((x+1:ℕ):O) := by exact_mod_cast Nat.add_comm 1 x
    have xa' : (1:O)+(x:O)<a := h.symm ▸ (natCast_lt_omega0 (x+1)).trans wa
    rw [if_pos (show (0:ℕ)=0 from rfl)]
    exact square_ordinal_multiplier_iff hR (1+(x:O))
      (zero_lt_one.trans_le le_self_add) a ea xa'.le
  · rw [if_neg mz]
    exact square_weight_iff hR (by omega : 2 ≤ m+1) ea xa.le

private theorem onePartnerBaseTopLe (a : O) (ea : (ω : O)^a=a) (m x : ℕ) :
    a*a+a ≤ nestedTop a (nestedPower a 0) m x := by
  rw [onePartnerTop_eq]
  by_cases z : m=0
  · rw [if_pos z,squareOrdinalTop]
    have H := mul_le_mul_right (le_self_add : (1:O) ≤ 1+(x:O)) a
    rw [mul_one] at H
    exact add_le_add_right H _
  · rw [if_neg z,squareWeightTop]
    exact (weightOnePlusLe a (by omega : 2 ≤ m+1) (weightSquareLt ea).le).trans le_self_add

/-- Every original positive-leading, one-partner signed gadget has
exactly the source range of its corresponding relative Veblen level. -/
theorem presented_all_one_partner_iff (hR : presents (· ≤ 1) true R) (m x : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 0 m x a b) ↔ a∈Set.range (onePartnerRank m x) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,reach⟩
    exact (onePartner_top_iff hR m x (weightEps g)).mp reach
  · rintro ⟨i,rfl⟩
    have ea := onePartnerRank_epsilon m x i
    have top := (onePartner_top_iff hR m x ea).mpr ⟨i,rfl⟩
    have b := rowOne_between hR le_rfl ((weightSquareLt ea).le.trans le_self_add)
      (onePartnerBaseTopLe _ ea m x) top
    exact ⟨mem_range_gamma.mp ((rowOne_square_plus_source_iff_gamma hR ea).mp b),top⟩

private theorem onePartner_shape (x : ℕ) :
    shapeOrd (List.replicate x 0) = (x:O) := by
  induction x with
  | zero => simp [shapeOrd]
  | succ x ih =>
    rw [List.replicate_succ,shapeOrd,Nat.cast_zero,opow_zero,ih]
    exact_mod_cast (Nat.add_comm 1 x)

/-- Complete rank/reflection calibration at depth zero: all choices
of the leading coefficient and finite number of ordinary offsets. -/
theorem original_all_one_partner_bridge (hR : presents (· ≤ 1) true R) (m x : ℕ) :
    let a := onePartnerRank m x 0
    HasRankRaw (pat5 (place5 (gadgetTermSucc (m+1) (List.replicate x 0)))) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 0 m x a b} a ∧
      IsLeast {b : O | ∃ v : Fin 1 → O, v 0=b ∧ SignedNestedGadgetAt (R 1) 0 m x a v} (a*a) := by
  dsimp only
  let a := onePartnerRank m x 0
  have no : ¬ IsSuccLimit (shapeOrd (List.replicate x 0)) := by
    rw [onePartner_shape]
    exact not_isSuccLimit_natCast (α := O) x
  have rank := bridge_gadget_succ (m+1) (List.replicate x 0) no
  rw [onePartner_shape] at rank
  obtain ⟨v,sign⟩ := (presented_all_one_partner_iff hR m x).mpr
    (show a∈Set.range (onePartnerRank m x) from ⟨0,rfl⟩)
  have canon := (presented_nested_signed_minimizer hR (by decide) (fun _ h=>h) sign.toNestedGadgetAt).1
  have sq : nestedPower a 0=a*a := by change a^((2:ℕ):O)=a*a; rw [opow_natCast,pow_two]
  refine ⟨rank,⟨⟨v,sign⟩,?_⟩,⟨⟨_,sq,canon⟩,?_⟩⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := (presented_all_one_partner_iff hR m x).mp hb
    exact (onePartnerRank_normal m x).monotone zero_le
  · rintro b ⟨v',rfl,sv⟩
    have lb := (presented_nested_normalization hR (by decide) sv.toNestedGadgetAt).2.1 (0 : Fin 1)
    change nestedPower a 0 ≤ v' 0 at lb
    rwa [sq] at lb

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.weighted_tail_succ_iff
#print axioms LogicUnity.CrossRepo.weighted_tail_iff_index_of_normal
#print axioms LogicUnity.CrossRepo.square_weight_next_iff_fixed

#print axioms LogicUnity.CrossRepo.square_weight_phase_iff
#print axioms LogicUnity.CrossRepo.square_weight_boundary_iff
#print axioms LogicUnity.CrossRepo.square_weight_tail_iff

#print axioms LogicUnity.CrossRepo.presented_all_one_partner_iff
#print axioms LogicUnity.CrossRepo.original_all_one_partner_bridge
