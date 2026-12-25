import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostcapShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L:O}

/-- Below L·ω no row-two source reaches all of its remaining
tail in row one. This is a Σ₂ obstruction, so it forbids a
second proper row-two target of L·ω anywhere, not just
within the next L points after the cap. -/
theorem no_universal_two_below (B:Base R n L) {x y:O} (xy:x<y) (yL:y<L*ω)
    (T:R 2 x y) : ∃ z<L*ω,x≤z∧¬R 1 x z := by
  rcases lt_or_ge x L with low|high
  · exact ⟨L,B.L_lt_top,low.le,B.m x low⟩
  obtain ⟨site,fit,eq⟩:=Site.site_of_point B high ((xy.trans yL).le.trans le_self_add)
  cases site with
  | finite m a =>
    change a<L at fit
    let A:=L*((m+1:ℕ):O)
    let H:=L*((m+2:ℕ):O)
    change A+a=x at eq
    have xH:x<H:=eq ▸ Site.fin_upper m fit
    rcases eq_zero_or_pos a with rfl|a0
    · exfalso
      have xA:x=A:=by simpa using eq.symm
      have yH:y<H:=by by_contra! no;exact B.cut (m+2) x xH y no T
      obtain ⟨b,eb⟩:=exists_add_of_le (xA ▸ xy.le)
      have bp:0<b:=by simpa [xA,eb] using xy
      have bl:b<L:=(add_lt_add_iff_left A).1 (by rw [←mul_succ_right L (m+1),←eb];exact yH)
      have t:R 2 A (A+b):=by rw [←eb,←xA];exact T
      exact (by omega:¬(2:ℕ)=1) ((Base.finite_block_root_type B m bp (bl.trans B.L_lt_top) (by decide) B.hn).mp t)
    · refine ⟨H,B.mul_lt (m+2),xH.le,fun r=>?_⟩
      exact a0.ne' ((Base.finite_block_next_type B m fit le_rfl B.n1).mp (eq.symm ▸ r)).1
  | tail a=>exact False.elim ((xy.trans yL).not_ge (eq ▸ (le_self_add: L*ω≤L*ω+a)))
  | cap=>exact False.elim ((xy.trans yL).not_ge (eq ▸ (le_self_add: L*ω≤L*ω+L)))

def universalPairMatrix : Matrix :=
  .conj (.neg (.le 2 1)) (.conj (.row 2 1 2) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0)))))

theorem universalPair_eval (B:Base R n L) (x:Fin 2→O) (z:Fin 1→O) :
    universalPairMatrix.eval R (·≤n) false (push 1 z (push 2 x (fun _=>0))) ↔
      x 0<x 1∧R 2 (x 0) (x 1)∧(x 0≤z 0→R 1 (x 0) (z 0)) := by
  simp [universalPairMatrix,Matrix.eval,push,not_le,B.hn,B.n1]

theorem no_second_top_target (B:Base R n L) {t:O} (ct:L*ω+L<t) :
    ¬ R 2 (L*ω) t := by
  intro T
  have scope:universalPairMatrix.inScope ([2,1].sum+0):=by simp [universalPairMatrix,Matrix.inScope]
  have tr:=((B.hR.2 2 (by decide) B.hn _ _).1 T).2 [2,1] (by simp) 0 universalPairMatrix scope
    (fun _=>0) (fun _ h=>False.elim (Nat.not_lt_zero _ h))
  rw [sigma_two,sigma_two] at tr
  have up:∃ x:Fin 2→O,(∀ i,x i<t)∧∀ z:Fin 1→O,(∀ i,z i<t)→
      universalPairMatrix.eval R (·≤n) false (push 1 z (push 2 x (fun _=>0))):=by
    refine ⟨![L*ω,L*ω+L],?_,?_⟩
    · intro i
      fin_cases i <;> first | exact (lt_add_of_pos_right _ B.pos).trans ct | exact ct
    · intro z hz
      apply (universalPair_eval B _ z).mpr
      refine ⟨lt_add_of_pos_right _ B.pos,B.rowTwo_top,fun h=>?_⟩
      exact (rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn T) h (hz 0).le
  obtain ⟨x,xL,univ⟩:=tr.mpr up
  have ex: x 0<x 1∧R 2 (x 0) (x 1)∧(x 0≤(0:O)→R 1 (x 0) 0):=
    (universalPair_eval B x (fun _=>0)).mp (univ (fun _=>0) (fun _=>B.pos.trans B.L_lt_top))
  have e: x 0<x 1∧R 2 (x 0) (x 1):=⟨ex.1,ex.2.1⟩
  obtain ⟨z,zL,xz,no⟩:=no_universal_two_below B e.1 (xL 1) e.2
  exact no (((universalPair_eval B x (fun _=>z)).mp (univ (fun _=>z) (fun _=>zL))).2.2 xz)

theorem no_rowTwo_across_cap_global (B:Base R n L) (γ:O):NoRow2Across R (L*ω+L) γ:=by
  intro u hu y uy ye r
  rcases lt_trichotomy u (L*ω) with l|eq|high
  · exact B.cut_top u l y (le_self_add.trans uy.le) r
  · subst u;exact no_second_top_target B uy r
  rcases hu.lt_or_eq with l|eq
  · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    have a0:0<a:=by simpa using high
    have aL:a<L:=(add_lt_add_iff_left _).1 l
    exact Base.after_root_cap_type B a0 aL le_rfl B.n1
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) l.le uy.le)
  · subst u
    exact cap_no_successor B
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) le_self_add (Order.add_one_le_of_lt uy))

theorem global_postcap_shift (B:Base R n L) {a b:O} (ab:a≤b)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (L*ω+L+a) (L*ω+L+b) ↔ R j a b := by
  rcases eq_zero_or_pos a with rfl|a0
  · rcases eq_zero_or_pos b with rfl|b0
    · exact iff_of_true (rowsN_refl B.hR jn _) (rowsN_refl B.hR jn _)
    have no:¬R j (L*ω+L+0) (L*ω+L+b):=fun T=>cap_no_successor B
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ b0)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.hR (j:=j) (by omega) jn b0 T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.hR B.hn b (no_rowTwo_across_cap_global B b) a b a0 ab le_rfl j j1 jn

#print axioms no_universal_two_below
#print axioms no_second_top_target
#print axioms global_postcap_shift
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
