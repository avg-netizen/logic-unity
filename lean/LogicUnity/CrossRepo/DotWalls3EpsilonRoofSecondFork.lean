import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTwoBandCompress
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω
namespace LongBase
theorem Q_second_rowTwo (B:LongBase R n L H) : R 2 Q (Q+L+L) := by
  refine (B.base.hR.2 2 (by decide) B.base.hn _ _).2 ⟨le_self_add.trans le_self_add, ?_⟩
  intro blocks len N p hp v hv
  have one := ((B.base.hR.2 1 (by decide) B.base.n1 _ _).1 (B.Q_after_reach L le_rfl)).2
  obtain ⟨k1, k2, rfl⟩ | short : (∃ k1 k2, blocks = [k1, k2]) ∨ blocks.length ≤ 1 := by
    match blocks, len with
    | [], _ => exact Or.inr (by simp)
    | [_], _ => exact Or.inr le_rfl
    | [a, b], _ => exact Or.inl ⟨a, b, rfl⟩
  swap
  · exact one blocks short N p hp v hv
  have hp' : p.inScope (k2 + (k1 + N)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp
  have vtop : ∀ i < N, v i < Q + L+L := fun i hi => (hv i hi).trans_le (le_self_add.trans le_self_add)
  rw [sigma_two, sigma_two]
  constructor
  · rintro ⟨x, xM, hx⟩
    refine ⟨x, fun t => (xM t).trans_le (le_self_add.trans le_self_add), ?_⟩
    have par : ∀ i < k1 + N, push k1 x v i < Q := fun i hi => by
      by_cases h : i < k1
      · rw [push_lt_N _ _ h]; exact xM _
      · rw [push_ge_N _ _ (by omega)]; exact hv _ (by omega)
    have t := one [k2] le_rfl (k1 + N) p (by simpa using hp') (push k1 x v) par
    simp only [sigma] at t
    by_contra! no
    obtain ⟨y, yb, ny⟩ := no
    obtain ⟨y', yb', ny'⟩ := t.2 ⟨y, yb, ny⟩
    exact ny' (hx y' yb')
  · rintro ⟨x, xb, hx⟩
    -- a multiple of `L` above all parameters and all small points of the witness
    let V : Finset O := (Finset.univ.image x ∪ (Finset.range N).image v)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ t ∈ V, t < Q → t < P * (k : O) := by
      induction V using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a X _ hi =>
        obtain ⟨k, hk⟩ := hi
        by_cases ha : a < Q
        · obtain ⟨j, hj⟩ := lt_mul_nat ha
          refine ⟨max j k, fun x hx lx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hj.trans_le (mul_le_mul_right (by exact_mod_cast le_max_left j k) P)
          · exact (hk x hx lx).trans_le (mul_le_mul_right (by exact_mod_cast le_max_right j k) P)
        · refine ⟨k, fun x hx lx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact absurd lx ha
          · exact hk x hx lx
    have xV : ∀ i, x i ∈ V := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have vV : ∀ i < N, v i ∈ V := fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    set A : O := P * (k : O)+L*ω with hA
    have kA : P * (k : O) ≤ A := le_self_add
    have zQ:0<Q:=B.pos.trans (by simpa using B.period_lt 1)
    have AM : A < Q := by simpa [hA] using B.anchor1_lt k (b:=0) (by exact zQ.trans_le le_add_self)
    have below : ∀ t ∈ V, t < Q → t < A := fun t ht h => (hk t ht h).trans_le kA
    let x' : Fin k1 → O := fun i => carry (Q) A id (x i)
    have xoff : ∀ i, Q ≤ x i → x i - Q < L+L ∧ x i = Q + (x i - Q) := fun i h => by
      have e := Ordinal.add_sub_cancel_of_le h
      exact ⟨(add_lt_add_iff_left (Q)).1 (by rw [e,←add_assoc];exact xb i), e.symm⟩
    refine ⟨x', fun i => ?_, fun y yM => ?_⟩
    · rcases lt_or_ge (x i) (Q) with h | h
      · show carry _ _ _ _ < _
        rw [carry_low h]; exact h
      · show carry _ _ _ _ < _
        obtain ⟨q, e⟩ := xoff i h
        rw [e, carry_high]; exact B.anchor1_lt k (q.trans_le ((add_le_add_iff_left L).2 (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))))
    -- carry the point `y` below `Q` up
    let S : Finset O := insert 0 ((Finset.univ.image y ∪ Finset.univ.image x').image fun t => t - (A+L))
    have SM : ∀ a ∈ S, a < Q := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact B.base.pos.trans (B.base.L_lt_top.trans_le (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
        refine (Ordinal.sub_le_self _ _).trans_lt ?_
        rcases Finset.mem_union.1 ht with ht | ht
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht; exact yM i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
          show carry _ _ _ _ < _
          rcases lt_or_ge (x i) (Q) with h | h
          · rw [carry_low h]; exact h
          · obtain ⟨q, e⟩ := xoff i h
            rw [e, carry_high]; exact B.anchor1_lt k (q.trans_le ((add_le_add_iff_left L).2 (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))))
    obtain ⟨g, gi, gX, gY⟩ := (rows1_iff_isoReflects B.base.hR B.base.n1 ((rowsN_laws1 B.base.hR B.base.n1).le B.one)).1 B.one
      (S.filter (· < L)) (S.filter (L ≤ ·)) (fun a h => (Finset.mem_filter.1 h).2)
      (fun a h => ⟨(Finset.mem_filter.1 h).2, (SM a (Finset.mem_filter.1 h).1).trans_le B.long⟩)
    have SU : S.filter (· < L) ∪ S.filter (L ≤ ·) = S := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases lt_or_ge a L with l | l
        · exact Or.inl ⟨h, l⟩
        · exact Or.inr ⟨h, l⟩
    rw [SU] at gi
    have S0 : (0 : O) ∈ S := Finset.mem_insert_self _ _
    have gfix : ∀ a ∈ S, a < L → g a = a := fun a h l => gX a (Finset.mem_filter.2 ⟨h, l⟩)
    have gL : ∀ a ∈ S, g a < L := fun a h => by
      rcases lt_or_ge a L with l | l
      · rw [gfix a h l]; exact l
      · exact gY a (Finset.mem_filter.2 ⟨h, l⟩)
    let U : Finset O := Finset.univ.image y ∪ Finset.univ.image x' ∪ (Finset.range N).image v
    let F : O → O := carry A Q (mapTail L g)
    have UM : ∀ t∈U,A+L≤t→t-(A+L)∈S:=by
      intro t ht h
      rcases Finset.mem_union.1 ht with ht|ht
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 ht
        have hi:=Finset.mem_range.1 hi
        exact absurd h ((below _ (vV i hi) (hv i hi)).trans_le le_self_add).not_ge
    have afterBound:∀ t∈U,A≤t→mapTail L g (t-A)<L+L:=by
      intro t ht high
      apply mapTail_bound
      intro r eq
      have et:=Ordinal.add_sub_cancel_of_le high
      have et':t=A+L+r:=by rw [←et,eq,←add_assoc]
      have mem:=UM t ht (et'.symm ▸ le_self_add)
      have rr:t-(A+L)=r:=by rw [et',Ordinal.add_sub_cancel]
      exact gL r (rr ▸ mem)
    have topBound:Q+L+L≤H:=B.greatest _ (rowsN_trans B.base.hR le_rfl B.base.n1
      ((rowsN_laws1 B.base.hR B.base.n1).between B.one
        (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos))) B.long)
      (B.Q_after_reach L le_rfl))
    have H' : TwoBand R n L Q L:=B.Q_twoBand le_rfl (fun b bd=>B.Q_after_reach b bd.le)
    have Ubound:∀ z∈U,z<H:=by
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · rcases Finset.mem_union.mp hz with hz|hz
        · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
          exact (yM i).trans_le B.long
        · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
          show carry Q A id (x i)<H
          rcases lt_or_ge (x i) Q with low|high
          · rw [carry_low low];exact low.trans_le B.long
          · obtain ⟨q,e⟩:=xoff i high
            rw [e,carry_high]
            exact (B.anchor1_lt k (q.trans_le ((add_le_add_iff_left L).2 (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))))).trans_le B.long
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
        exact (hv i (Finset.mem_range.mp hi)).trans_le B.long
    have Fbound:∀ z∈U,F z≤H:=by
      intro z hz
      show carry A Q (mapTail L g) z≤H
      rcases lt_or_ge z A with low|high
      · rw [carry_low low];exact low.le.trans (AM.le.trans B.long)
      · have e:=Ordinal.add_sub_cancel_of_le high
        conv_lhs=>rw [←e,carry_high]
        exact ((add_lt_add_iff_left Q).2 (afterBound z hz high)).le.trans (by simpa only [←add_assoc] using topBound)
    have iso : IsIsoOnN R n U F := iso_of_pairs B.base.hR fun t ht t' ht' tt =>
      carry_two_pair B.base.hR B.base.hn B.base.m (B.anchor1_profile k) B.Q_profile
        (B.anchor1_twoBand k) H' S0 (gfix 0 S0 B.base.pos) gL gi tt
        (fun h=>h.trans AM) (UM t ht) (UM t' ht')
        (by
          have hQ:t'<Q:=by
            rcases Finset.mem_union.mp ht' with h|h
            · rcases Finset.mem_union.mp h with h|h
              · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact yM i
              · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
                show carry Q A id (x i)<Q
                rcases lt_or_ge (x i) Q with low|high
                · rw [carry_low low];exact low
                · obtain ⟨q,e⟩:=xoff i high
                  rw [e,carry_high];exact B.anchor1_lt k (q.trans_le ((add_le_add_iff_left L).2 (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))))
            · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h;exact hv i (Finset.mem_range.mp hi)
          exact hQ.trans_le le_add_self)
        (Ubound _ ht').le (Fbound _ ht')
    have Fx : ∀ i, F (x' i) = x i := by
      intro i
      show carry A Q (mapTail L g) (carry Q A id (x i)) = x i
      rcases lt_or_ge (x i) Q with h|h
      · rw [carry_low h,carry_low (below _ (xV i) h)]
      · obtain ⟨q,e⟩:=xoff i h
        have xprime:x' i=A+(x i-Q):=by
          show carry Q A id (x i)=_
          conv_lhs=>rw [e,carry_high]
          rfl
        have fixed:mapTail L g (x i-Q)=x i-Q:=by
          apply mapTail_fix
          intro t eq
          have tl:t<L:=(add_lt_add_iff_left L).1 (eq ▸ q)
          have ee:x' i=A+L+t:=by rw [xprime,eq,←add_assoc]
          have member:x' i∈U:=Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          have pm:=UM _ member (ee.symm ▸ le_self_add)
          have rr:x' i-(A+L)=t:=by rw [ee,Ordinal.add_sub_cancel]
          exact gfix t (rr ▸ pm) tl
        conv_lhs=>rw [e,carry_high,carry_high,id,fixed]
        exact e.symm
    have Fv : ∀ i < N, F (v i) = v i := fun i hi => carry_low (below _ (vV i hi) (hv i hi))
    have Fy : ∀ i, F (y i) < Q+L+L := by
      intro i
      show carry A Q (mapTail L g) (y i) < _
      rcases lt_or_ge (y i) A with h|h
      · rw [carry_low h];exact (h.trans AM).trans_le (le_self_add.trans le_self_add)
      · have member:y i∈U:=Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have e:=Ordinal.add_sub_cancel_of_le h
        conv_lhs=>rw [←e,carry_high]
        exact ((add_lt_add_iff_left Q).2 (afterBound _ member h)).trans_eq (add_assoc Q L L).symm
    have mem : ∀ i < k2 + (k1 + N), push k2 y (push k1 x' v) i ∈ U := by
      intro i hi
      by_cases h : i < k2
      · rw [push_lt_N _ _ h]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · rw [push_ge_N _ _ (by omega)]
        by_cases h' : i - k2 < k1
        · rw [push_lt_N _ _ h']
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · rw [push_ge_N _ _ (by omega)]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
    have eq : ∀ i < k2 + (k1 + N), F (push k2 y (push k1 x' v) i) = push k2 (fun t => F (y t)) (push k1 x v) i := by
      intro i hi
      by_cases h : i < k2
      · rw [push_lt_N _ _ h, push_lt_N _ _ h]
      · rw [push_ge_N y _ (by omega), push_ge_N (fun t => F (y t)) _ (by omega)]
        by_cases h' : i - k2 < k1
        · rw [push_lt_N x' _ h', push_lt_N x _ h', Fx]
        · rw [push_ge_N x' _ (by omega), push_ge_N x _ (by omega), Fv _ (by omega)]
    refine (eval_congrN B.base.hR p _ _ _ hp' (sameType_of_iso iso mem)).2 ?_
    exact (RnGeneralWallShiftKappa.eval_congrN_eq B.base.hR p hp' eq).2 (hx _ Fy)

#print axioms Q_second_rowTwo
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
