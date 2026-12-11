import LogicUnity.CrossRepo.NestedPowerCopy

/-! Source offsets above a finite weighted power. This module only
requires the lower boundary as input; it does not presume a raw rank
or that a copied partner is literally an ordinal power. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def nestedWeightTop (d k : ℕ) (u a : O) : O := nestedPower a d*(k:O)+a*u

private theorem nestedPower_pos {a : O} (ea : (ω : O)^a=a) (d : ℕ) :
    0 < nestedPower a d := opow_pos _ (epsilon_pos ea)

private theorem nestedPower_le_weight (a : O) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPower a d ≤ nestedPower a d*(k:O) := by
  simpa only [mul_one] using mul_le_mul_right
    (show (1:O)≤(k:O) by exact_mod_cast hk) (nestedPower a d)

theorem nestedWeightTop_lower {a : O} (ea : (ω : O)^a=a) (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (u : O) : a ≤ nestedWeightTop d k u a :=
  (epsilon_lt_nestedPower ea d).le.trans ((nestedPower_le_weight a d hk).trans le_self_add)

private theorem nested_end_le_weight {a : O} (ea : (ω : O)^a=a) (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) {u : O} (room : 1 < k ∨ 0 < u) :
    nestedPower a d+a ≤ nestedWeightTop d k u a := by
  rcases room with wide|pu
  · have two : (1:O)+1 ≤ (k:O) := by exact_mod_cast (show 1+1 ≤ k by omega)
    calc nestedPower a d+a ≤ nestedPower a d+nestedPower a d :=
          add_le_add_right (epsilon_lt_nestedPower ea d).le _
      _ = nestedPower a d*(1+1) := by rw [mul_add,mul_one]
      _ ≤ nestedPower a d*(k:O) := mul_le_mul_right two _
      _ ≤ nestedWeightTop d k u a := le_self_add
  · exact add_le_add (nestedPower_le_weight a d hk)
      (by simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr pu) a)

theorem source_tail_lt_nestedPower {a u r : O} (ea : (ω : O)^a=a)
    (ua : u < a) (ra : r < a) (d : ℕ) : a*u+r < nestedPower a d := by
  have h := (isNormal_add_right (a*u)).strictMono ra
  rw [←mul_add_one] at h
  have sq : a*a ≤ nestedPower a d := by
    rw [←pow_two,←opow_natCast]
    exact opow_le_opow_right (epsilon_pos ea) (by exact_mod_cast (show 2 ≤ d+2 by omega))
  exact h.trans_le (((isNormal_mul_right (epsilon_pos ea)).monotone
    (by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt ua)).trans sq)

theorem nested_source_trace (hR : presents (· ≤ 1) true R)
    {a u : O} (ea : (ω : O)^a=a) (ua:u < a) :
    ∃ S : Finset O, a*u∈S ∧ (∀ x∈S,x ≤ a*u+scaleTail u) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x < a → f x=x) →
        (ω : O)^f a=f a → u < f a → f a*u ≤ f (a*u) := by
  by_cases uz : u=0
  · subst u
    refine ⟨{0},by simp,?_,?_⟩
    · intro x hx
      simpa [Finset.mem_singleton.mp hx] using (zero_le : 0 ≤ a*0+scaleTail 0)
    · intro f _ _ _ _
      simpa using (zero_le : (0:O)≤f 0)
  · obtain ⟨S,_,hu,hb,hf⟩ := finite_internal_scale_trace hR ea u (pos_of_ne_zero uz) ua
    exact ⟨S,hu,hb,hf⟩

private theorem nested_scaled_tail_term (u : O) :
    ∃ T : O → BandTerm, ∀ {a r : O}, (ω : O)^a=a → u < a → r < a →
      (T r).Valid a ∧ (T r).val a = a*u+r := by
  by_cases uz : u=0
  · subst u
    exact ⟨BandTerm.old,fun _ _ h => ⟨h,by simp [BandTerm.val]⟩⟩
  · obtain ⟨T,_,yes⟩ := internal_mul_tail_term u (pos_of_ne_zero uz)
    exact ⟨T,yes⟩

private theorem nested_weight_term (d k : ℕ) (hk : 1 ≤ k) (u : O) :
    ∃ T : O → BandTerm, (∀ r, (T r).IsNew) ∧ ∀ {a r : O},
     (ω : O)^a=a → u < a → r < a →
      (T r).Valid a ∧ (T r).val a=nestedWeightTop d k u a+r := by
  obtain ⟨U,valid⟩ := nested_scaled_tail_term u
  let P := BandTerm.node .root (d+2) (.old 0)
  let T (r : O) := BandTerm.node P k (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  have ap := epsilon_pos ea
  have big : a < a*((d+2:ℕ):O) := by
    simpa only [mul_one] using (isNormal_mul_right ap).strictMono
      (show (1:O) < ((d+2:ℕ):O) by exact_mod_cast (show 1 < d+2 by omega))
  have pval : P.val a=a*((d+2:ℕ):O) := by simp [P,BandTerm.val,ea]
  have head : P.Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < d+2 ∧ 0 < ω^a ∧ a < P.val a
    rw [ea,pval]
    exact ⟨trivial,ap,le_rfl,by omega,ap,big⟩
  obtain ⟨urt,ure⟩ := valid ea ua ra
  have ex : (ω : O)^(P.val a)=nestedPower a d := by rw [pval,opow_mul,ea,nestedPower]
  have val : (T r).val a=nestedWeightTop d k u a+r := by
    change ω^(P.val a)*(k:O)+(U r).val a=_
    rw [ex,ure,nestedWeightTop,add_assoc]
  refine ⟨⟨head,urt,big.le.trans_eq pval.symm,by omega,?_,?_⟩,val⟩
  · rw [ure,ex]
    exact source_tail_lt_nestedPower ea ua ra d
  · rw [val]
    exact (epsilon_lt_nestedPower ea d).trans_le
      ((nestedPower_le_weight a d hk).trans (le_self_add.trans le_self_add))

/-- The next short step is equivalent to cofinally many lower copies.
Every partner marker fits when there are at least two leading blocks,
or when the first block has a positive source offset. -/
theorem nested_weight_succ_iff (hR : presents (· ≤ 1) true R) (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) {u a r : O} (room : 1 < k ∨ 0 < u)
    (ea : (ω : O)^a=a) (ua : u < a) (ra : r < a) :
    R 1 a (nestedWeightTop d k u a+(r+1)) ↔
    ∀ p < a, ∃ e, p < e ∧ e < a ∧ u < e ∧ r < e ∧ (ω : O)^e=e ∧
      R 1 e (nestedWeightTop d k u e+r) := by
  classical
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := nested_source_trace hR ea ua
    let b := nestedPower a d
    let B (j : ℕ) := b*(j:O)
    let w := B k+a*u
    let t := w+r
    let W : Finset O := (Finset.range (k+1)).image B
    let F : Finset O := ((({0,p,a,r,u,w,t} : Finset O) ∪ S) ∪ W) ∪ nestedCopyMarkers a d
    have bb : b ≤ B k := nestedPower_le_weight a d hk
    have bw : B k ≤ w := le_self_add
    have wt : w ≤ t := le_self_add
    have lo := nestedWeightTop_lower ea d hk u
    have endW : b+a ≤ w := nested_end_le_weight ea d hk room
    have step : nestedWeightTop d k u a+(r+1)=Order.succ t := by
      simp only [nestedWeightTop,Order.succ_eq_add_one,t,w,B,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x < nestedWeightTop d k u a+(r+1) := by
      rw [step]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
            rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact zero_le
            · exact pa.le.trans (lo.trans wt)
            · exact lo.trans wt
            · exact ra.le.trans (lo.trans wt)
            · exact ua.le.trans (lo.trans wt)
            · exact wt
            · rfl
          · exact (cap _ hx).trans ((source_tail_lt_nestedPower ea ua
              ((scaleTail_le u).trans_lt ua) d).le.trans (bb.trans (bw.trans wt)))
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
          have jk : (j:O)≤(k:O) := by exact_mod_cast (show j ≤ k by have := Finset.mem_range.mp hj; omega)
          exact (mul_le_mul_right jk b).trans (bw.trans wt)
      · exact (nestedCopyMarkers_le ea hx).trans (endW.trans wt)
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fw : w∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have fu : u∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have incS {x : O} (hx : x∈S) : x∈F :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incM : nestedCopyMarkers a d ⊆ F := fun _ hx => Finset.mem_union_right _ hx
    have inB {j : ℕ} (hj : j ≤ k) : B j∈F :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩))
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
      lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
    have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
    have ud : u < f a := (fix u fu ua) ▸ lt fu fa ua
    have rd : r < f a := (fix r fr ra) ▸ lt fr fa ra
    have cp : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h => lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! hn
          have hl := lt f0 hx (pos_of_ne_zero hn)
          rw [fix 0 f0 (epsilon_pos ea),eq] at hl
          exact (lt_irrefl _ hl)
      · exact fun X hx Y hy Z hz h => (add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h => (row j hj X hx Y hy).mp h
    have lowEnd : a ≤ b+a := (epsilon_lt_nestedPower ea d).le.trans le_self_add
    have rt : R 1 a (t+1) := by
      rwa [←Order.succ_eq_add_one,←step]
    have orig := rowOne_between hR le_rfl lowEnd (endW.trans (wt.trans
      (le_self_add : t≤t+1))) rt
    obtain ⟨de,powers⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt pd) incM cp orig
    have fB : nestedPower (f a) d ≤ f b := powers d le_rfl
    have sums (j : ℕ) (jk : j ≤ k) : nestedPower (f a) d*(j:O) ≤ f (B j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have prev := ih (by omega)
        have E : B j+b=B (j+1) := by simp only [B,Nat.cast_succ,mul_add,mul_one]
        have K := cp.add _ (inB (show j≤k by omega)) _ (incM (nestedPower_mem_markers (a:=a) (le_refl d)))
          _ (inB jk) E
        rw [Nat.cast_succ,mul_add,mul_one,←K]
        exact add_le_add prev fB
    have tail := force f (cp.restrict (fun _ => incS)) (fun x hx => fix x (incS hx)) de ud
    have eW := cp.add _ (inB le_rfl) _ (incS uS) _ fw (show B k+a*u=w from rfl)
    have eT := cp.add _ fw _ fr _ ft (show w+r=t from rfl)
    have target : nestedWeightTop d k u (f a)+r ≤ f t := by
      rw [←eT,←eW,fix r fr ra,nestedWeightTop]
      exact add_le_add_left (add_le_add (sums k le_rfl) tail) _
    have reachT := cp.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (lo.trans wt) (bound t ft).le reach)
    exact ⟨f a,pd,hf a fa,ud,rd,de,rowOne_between hR le_rfl
      ((nestedWeightTop_lower de d hk u).trans le_self_add) target reachT⟩
  · intro cof
    obtain ⟨T,new,agree⟩ := nested_weight_term d k hk u
    obtain ⟨tV,tE⟩ := agree ea ua ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new r) (by
      intro p hp
      obtain ⟨e,pe,ea',ue,re,ee,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := agree ee ue re
      exact ⟨e,ea',pe,ee,dV,dE ▸ reach⟩)
    rw [tE,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.nested_weight_succ_iff
