import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiInduction
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n r k:ℕ} {L H Q:O}

/-- A signed Sigma-two sentence: a universally reaching root
with k distinct proper second-row targets below Q. -/
def UniversalForkBelow (R:Rows) (k:ℕ) (Q:O):Prop:=
  ∃ x:Fin (k+1)→O,(∀ i,x i<Q)∧StrictMono x∧
    (∀ i:Fin (k+1), (0 : Fin (k+1)) < i →R 2 (x 0) (x i))∧
    ∀ z<Q,x 0≤z→R 1 (x 0) z

theorem universalFork_transfer (hR:presents (·≤n) false R) (hn:2≤n)
    {q t:O} (qp:0<q) (tp:0<t) (rel:R 2 q t):
    UniversalForkBelow R k q↔UniversalForkBelow R k t:=by
  let Test:(ℕ→O)→Prop:=fun v=>
    (∀ i j:Fin (k+1),i<j→v (i.val+1)<v (j.val+1))∧
    (∀ i:Fin (k+1), (0 : Fin (k+1)) < i →R 2 (v 1) (v (i.val+1)))∧
    (v 1≤v 0→R 1 (v 1) (v 0))
  obtain ⟨χ,scope,eval⟩:=definableN (rows:=R) (level:=n) (N:=k+1+1) (by omega) Set.univ Test (by
    intro u _ v _ s
    have lt:∀ i<k+1+1,∀ j<k+1+1,(u i<u j↔v i<v j):=fun i hi j hj=>by
      rw [←not_le,←not_le,(s j hj i hi).1]
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun i=>forall_congr' fun j=>imp_congr_right fun _=>lt _ (by omega) _ (by omega)
    · exact forall_congr' fun i=>imp_congr_right fun _=>(s 1 (by omega) (i.val+1) (by omega)).2 2 (by omega) hn
    · exact imp_congr ((s 1 (by omega) 0 (by omega)).1) ((s 1 (by omega) 0 (by omega)).2 1 (by omega) (by omega)))
  have key:=((hR.2 2 (by decide) hn _ _).1 rel).2 [k+1,1] le_rfl 0 χ
    (by simpa [Nat.add_comm,Nat.add_left_comm,Matrix.inScope] using scope)
    (fun _=>0) (fun i hi=>absurd hi (Nat.not_lt_zero i))
  rw [sigma_two,sigma_two] at key
  have ev:∀ (x:Fin (k+1)→O) (z:Fin 1→O),
      χ.eval R (·≤n) false (push 1 z (push (k+1) x fun _=>0))↔
        StrictMono x∧(∀ i:Fin (k+1), (0 : Fin (k+1)) < i →R 2 (x 0) (x i))∧(x 0≤z 0→R 1 (x 0) (z 0)):=by
    intro x z
    have ei:∀ i:Fin (k+1),push 1 z (push (k+1) x fun _=>0) (i.val+1)=x i:=by
      intro i
      rw [push_ge_N _ _ (by omega),show i.val+1-1=i.val from by omega,push_lt_N _ _ i.2]
    have e1:push 1 z (push (k+1) x fun _=>0) 1=x 0:=ei 0
    have e0:push 1 z (push (k+1) x fun _=>0) 0=z 0:=by rw [push_lt_N _ _ Nat.one_pos];rfl
    exact (eval _ trivial).trans (by simp only [Test,ei,e1,e0,StrictMono])
  have equiv (a:O) (ap:0<a):
      (∃ x:Fin (k+1)→O,(∀ i,x i<a)∧∀ z:Fin 1→O,(∀ i,z i<a)→
        χ.eval R (·≤n) false (push 1 z (push (k+1) x fun _=>0)))↔UniversalForkBelow R k a:=by
    constructor
    · rintro ⟨x,xb,h⟩
      obtain ⟨mono,targets,_⟩:=(ev x (fun _=>0)).mp (h (fun _=>0) (fun _=>ap))
      exact ⟨x,xb,mono,targets,fun z zb hz=>((ev x (fun _=>z)).mp (h (fun _=>z) (fun _=>zb))).2.2 hz⟩
    · rintro ⟨x,xb,mono,targets,reach⟩
      exact ⟨x,xb,fun z zb=>(ev _ _).2 ⟨mono,targets,reach _ (zb 0)⟩⟩
  exact (equiv q qp).symm.trans (key.trans (equiv t tp))

namespace MultiBuilder
theorem no_extra_target (B:MultiBuilder R n L H Q r) (no:¬UniversalForkBelow R (r+1) Q)
    {t:O} (ht:Q+L*((r+1:ℕ):O)<t):¬R 2 Q t:=by
  intro T
  apply no
  apply (universalFork_transfer B.base.hR B.base.hn B.pos (B.pos.trans (le_self_add.trans_lt ht)) T).mpr
  refine ⟨fun i=>Q+L*(i.val:O),?_,?_,?_,?_⟩
  · intro i
    exact ((add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast (show i.val≤r+1 by omega)) L)).trans_lt ht
  · intro i j ij
    exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.base.pos).2 (by exact_mod_cast (show i.val<j.val from ij)))
  · intro i ip
    simpa using B.all_targets i.val (by exact ip) (by omega)
  · intro z zt hz
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at hz ⊢
    apply (rowsN_laws1 B.base.hR B.base.n1).between
      (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T)
    · simpa using hz
    · exact zt.le

theorem global_cut (B:MultiBuilder R n L H Q r) (no:¬UniversalForkBelow R (r+1) Q) (γ:O):
    NoRow2Across R (Q+L*((r+1:ℕ):O)) γ:=by
  intro u hu y uy ye rel
  by_cases eq:u=Q
  · subst u;exact B.no_extra_target no uy rel
  · exact B.closed_cut (B.frame_all (r+1) le_rfl) eq hu uy rel

theorem global_shift (B:MultiBuilder R n L H Q r) (no:¬UniversalForkBelow R (r+1) Q)
    {a b:O} (ab:a≤b) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (Q+L*((r+1:ℕ):O)+a) (Q+L*((r+1:ℕ):O)+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have F:=B.frame_all (r+1) le_rfl
    have no':¬R j (Q+L*((r+1:ℕ):O)+0) (Q+L*((r+1:ℕ):O)+b):=fun T=>F.stop _ (by omega) le_rfl
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ bp)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no' no0
  exact mainStructuralLemmaN B.base.hR B.base.hn b (B.global_cut no b) a b ap ab le_rfl j j1 jn

#print axioms universalFork_transfer
#print axioms no_extra_target
#print axioms global_cut
#print axioms global_shift
end MultiBuilder
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
