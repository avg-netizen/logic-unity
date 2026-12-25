import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAnchor
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω

theorem carry_pair_profile (hR:presents (·≤n) false R) (hn:2≤n)
    {A A' c c':O} (P1:CrossProfile R n A H) (P2:CrossProfile R n A' H)
    (B:Blk R n A c) (D:Blk R n A' c')
    {g:O→O} {U:Finset O} (S0:0∈U) (g0:g 0=0) (gc:∀ a∈U,g a < c')
    (gi:IsIsoOnN R n U g) {x y:O} (xy:x < y)
    (low:x < A→x < A')
    (hx:A≤x→∃ a∈U,x=A+a)
    (hy:A≤y→∃ a∈U,a < c∧y=A+a)
    (yh:y≤H) (fh:carry A A' g y≤H) :
    carry A A' g x < carry A A' g y∧∀ j,1≤j→j≤n→
      (R j (carry A A' g x) (carry A A' g y)↔R j x y) := by
  rcases lt_or_ge y A with h'|h'
  · rw [carry_low (xy.trans h'),carry_low h'];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
  obtain ⟨b,bU,bc,rfl⟩:=hy h'
  rcases lt_or_ge x A with h|h
  · rw [carry_low h,carry_high]
    refine ⟨(low h).trans_le le_self_add,fun j j1 jn=>?_⟩
    have fh':A'+g b≤H:=by simpa only [carry_high] using fh
    exact CrossProfile.all hR hn (H':=H) P2 P1 (low h) h le_self_add le_self_add fh' yh j1 jn
  obtain ⟨a,aU,rfl⟩:=hx h
  rw [carry_high,carry_high]
  have ab:a < b:=(add_lt_add_iff_left _).1 xy
  have gg:g a < g b:=gi.1 aU bU ab
  refine ⟨(add_lt_add_iff_left _).2 gg,fun j j1 jn=>?_⟩
  rcases eq_zero_or_pos a with rfl|ap
  · rw [g0] at gg ⊢
    rw [add_zero,add_zero]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (D.one _ gg (gc _ bU)) (B.one _ ab bc)
    · exact iff_of_false (fun t=>D.two _ gg (gc _ bU) (rowsN_mono hR (by decide) (by omega) jn t))
        (fun t=>B.two _ ab bc (rowsN_mono hR (by decide) (by omega) jn t))
  · have ga:0 < g a:=by have k:=gi.1 S0 aU ap;rwa [g0] at k
    rw [D.shift _ _ ga gg.le (gc _ bU) j j1 jn,B.shift _ _ ap ab.le bc j j1 jn]
    exact gi.2 _ aU _ bU j j1 jn

namespace LongBase
theorem periodic_add_lt (B:LongBase R n L H) (m:ℕ) {a:O} (al:a < Q):
    P*(m:O)+a < Q:=by
  obtain ⟨k,hk⟩:=lt_mul_nat al
  have p: P*(m:O)+a < P*(m:O)+P*(k:O):=(add_lt_add_iff_left _).2 hk
  rw [←mul_add,←Nat.cast_add] at p
  exact p.trans (B.period_lt _)

theorem anchor0_offset_lt (B:LongBase R n L H) (m:ℕ) {a:O} (al:a < Q):
    P*(m:O)+L+a < Q:=by
  have lt:P*(m:O)+L < P*((m+1:ℕ):O):=by
    rw [mul_succ_right]
    exact (add_lt_add_iff_left _).2 (B.base.L_lt_top.trans_le le_self_add)
  exact (add_le_add lt.le le_rfl).trans_lt (B.periodic_add_lt (m+1) al)

theorem anchor0_blk (B:LongBase R n L H) (m:ℕ):Blk R n (P*(m:O)+L) Q:=by
  refine ⟨fun a b ap ab _ j j1 jn=>B.anchor0_shift m ap ab j1 jn,fun b bp bQ=>?_,fun b bp _=>B.anchor0_no_two m bp⟩
  exact (rowsN_laws1 B.base.hR B.base.n1).between (B.anchor0_reach m) le_self_add ((B.anchor0_offset_lt m bQ).le.trans B.long)

theorem Q_block_reach (B:LongBase R n L H):∀ d≤L,R 1 Q (Q+d):=by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih=>
    intro dL
    have Hblk:Blk R n Q d:=⟨fun a b ap ab bd j j1 jn=>shift_second B ap ab (bd.le.trans dL) j1 jn,
      fun b _ bd=>ih b bd (bd.le.trans dL),fun b bp bd=>no_short_second B b bp (bd.trans_le dL)⟩
    apply (rows1_iff_isoReflects B.base.hR B.base.n1 le_self_add).mpr
    intro X Y xQ yQ
    have allX:∃ m:ℕ,∀ x∈X,x < P*(m:O):=by
      induction X using Finset.induction_on with
      | empty=>exact ⟨0,by simp⟩
      | @insert a X _ ih=>
        obtain ⟨m,hm⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
        obtain ⟨k,hk⟩:=lt_mul_nat (xQ a (Finset.mem_insert_self _ _))
        refine ⟨max m k,fun t ht=>?_⟩
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hk.trans_le (mul_le_mul_right (by exact_mod_cast le_max_right m k) P)
        · exact (hm t ht).trans_le (mul_le_mul_right (by exact_mod_cast le_max_left m k) P)
    obtain ⟨m,hm⟩:=allX
    let A:=P*(m:O)+L
    have zQ:0 < Q:=B.pos.trans (by simpa using B.period_lt 1)
    have AQ:A < Q:=by simpa [A] using B.anchor0_offset_lt m zQ
    let U:=insert 0 (Y.image fun y=>y-Q)
    have uQ:∀ a∈U,a < Q:=by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact zQ
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ha
      have t:y-Q < d:=(add_lt_add_iff_left _).1 (by rw [Ordinal.add_sub_cancel_of_le (yQ y hy).1];exact (yQ y hy).2)
      exact t.trans_le dL |>.trans (B.base.L_lt_top.trans_le (le_self_add.trans (Ordinal.le_mul_left P omega0_pos)))
    have gid:IsIsoOnN R n U id:=⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _ _=>Iff.rfl⟩
    let f:=carry Q A id
    have fx:∀ x∈X,f x=x:=fun x hx=>carry_low (xQ x hx)
    have yf:∀ y∈Y,f y=A+(y-Q):=by
      intro y hy
      have e:=Ordinal.add_sub_cancel_of_le (yQ y hy).1
      change carry Q A id y=A+(y-Q)
      conv_lhs=>rw [←e,carry_high]
      rfl
    have fQ:∀ y∈Y,f y < Q:=by
      intro y hy;rw [yf y hy]
      exact B.anchor0_offset_lt m (uQ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)))
    have yh:∀ t∈X∪Y,t≤H:=by
      intro t ht
      rcases Finset.mem_union.mp ht with hx|hy
      · exact (xQ t hx).le.trans B.long
      · have eq:=Ordinal.add_sub_cancel_of_le (yQ t hy).1
        have od:t-Q < d:=(add_lt_add_iff_left _).1 (by rw [eq];exact (yQ t hy).2)
        have r:=ih (t-Q) od (od.le.trans dL)
        rw [eq] at r
        exact B.greatest t (rowsN_trans B.base.hR le_rfl B.base.n1
          ((rowsN_laws1 B.base.hR B.base.n1).between B.one
            (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos))) B.long) r)
    have fh:∀ t∈X∪Y,f t≤H:=by
      intro t ht;rcases Finset.mem_union.mp ht with hx|hy
      · rw [fx t hx];exact (xQ t hx).le.trans B.long
      · exact (fQ t hy).le.trans B.long
    have upperSite:∀ t∈X∪Y,Q≤t→∃ a∈U,a < d∧t=Q+a:=by
      intro t ht h
      rcases Finset.mem_union.mp ht with hx|hy
      · exact False.elim ((xQ t hx).not_ge h)
      have eq:=Ordinal.add_sub_cancel_of_le h
      exact ⟨t-Q,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy),
        (add_lt_add_iff_left _).1 (by rw [eq];exact (yQ t hy).2),eq.symm⟩
    refine ⟨f,iso_of_pairs B.base.hR ?_,fx,fQ⟩
    intro x hx y hy xy
    apply carry_pair_profile B.base.hR B.base.hn B.Q_profile (B.anchor0_profile m)
      Hblk (B.anchor0_blk m) (Finset.mem_insert_self _ _) rfl uQ gid xy ?_ ?_ (upperSite y hy) (yh y hy) (fh y hy)
    · intro low
      rcases Finset.mem_union.mp hx with hx|hy
      · exact (hm _ hx).trans_le le_self_add
      · exact False.elim (low.not_ge (yQ _ hy).1)
    · intro high
      obtain ⟨a,au,_,e⟩:=upperSite x hx high
      exact ⟨a,au,e⟩

#print axioms LongBase.anchor0_blk
#print axioms LongBase.Q_block_reach
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
