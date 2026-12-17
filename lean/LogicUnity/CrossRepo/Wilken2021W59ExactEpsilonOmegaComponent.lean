import LogicUnity.CrossRepo.Wilken2021W58NativeExtraSuccessor
import LogicUnity.CrossRepo.RnFiniteDiagramCap

namespace LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent
open Ordinal Order OriginalProblems.Patterns
open scoped Classical Ordinal
open LogicUnity.CrossRepo.RnSerialCalibration (P not_rows1_succ rows2_rows1)
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness
open LogicUnity.CrossRepo.RnRootsEps (eps_mul_succ' translate P_eq')
open LogicUnity.CrossRepo.RnTopPointUnconditional (IsoBelow e_le_P)
open LogicUnity.CrossRepo.RnFiniteDiagramCap
open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof
open LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange (bigE)
open LogicUnity.CrossRepo.Wilken2021W58NativeExtraSuccessor

noncomputable section

variable {R : Rows}
private abbrev E : Ord := bigE
private abbrev T : Ord := LogicUnity.CrossRepo.RnTopPoint.e

theorem triangle_not_below_base (hR : presents (· ≤ 2) false R)
    {u v w : Ord} (uv : u< v) (vw : v< w) (uE : u< E) (h2 : R 2 u v) (h1 : R 1 u w) : False := by
  have r := rows1_between' hR (uv.le.trans le_self_add) (Order.add_one_le_of_lt vw) h1
  have hh := LogicUnity.CrossRepo.RnSigmaOmegaOmega.epsilon_omega_pow_le_source hR
    (m := 1) le_rfl uv h2 (by simpa only [Nat.cast_one] using r)
  exact uE.not_ge (by simpa using hh)

private theorem triangle_not_base_block (hR : presents (· ≤ 2) false R)
    {b c d : Ord} (b0 : 0< b) (bc : b< c) (cd : c< d) (dE : d< E)
    (h2 : R 2 (E+b) (E+c)) (h1 : R 1 (E+b) (E+d)) : False := by
  let H := blockData_eps_omega hR
  by_cases lo : P+1≤ b
  · have tr (x : Ord) (hx : x< E) (be : b≤ x) {k : ℕ} (hk : k=1 ∨ k=2) :
        R k (E+b) (E+x) ↔ R k b x := by
      refine translate hR H.ow H.ap H.one_lt H.gtP lo be (fun z hz hzx => ?_) hk
      have eq := Ordinal.add_sub_cancel_of_le hz
      rw [← eq] at hzx ⊢
      exact H.reach _ (((add_lt_add_iff_left _).1 hzx).trans hx)
    exact triangle_not_below_base hR bc cd (bc.trans (cd.trans dE))
      ((tr c (cd.trans dE) bc.le (.inr rfl)).1 h2)
      ((tr d dE (bc.trans cd).le (.inl rfl)).1 h1)
  · have bp : b≤ P := Order.lt_add_one_iff.1 (lt_of_not_ge lo)
    have small : d< P+1 := by
      by_contra! bP
      have no := LogicUnity.CrossRepo.RnAnFamily.interior_of_iso hR H.ow (H.isoE hR) b0
        (by rwa [← P_eq'])
      apply no
      rw [add_assoc E,← P_eq',add_assoc E P]
      exact rows1_between' hR ((add_le_add_iff_left _).2 (bp.trans le_self_add))
        ((add_le_add_iff_left _).2 bP) h1
    have a := H.isoE hR b c bc.le (by rw [← P_eq']; exact cd.trans small)
    have f := H.isoE hR b d (bc.trans cd).le (by rwa [← P_eq'])
    exact triangle_not_below_base hR ((add_lt_add_iff_left _).2 bc) ((add_lt_add_iff_left _).2 cd)
      (H.ap (e_le_P.trans_lt H.gtP) (bp.trans_lt H.gtP)) (a.2.1 h2) (f.1.1 h1)

theorem triangle_not_below_anchor (hR : presents (· ≤ 2) false R)
    {u v w : Ord} (uv : u< v) (vw : v< w) (wX : w< X E)
    (h2 : R 2 u v) (h1 : R 1 u w) : False := by
  let H := blockData_eps_omega hR
  have uX := uv.trans (vw.trans wX)
  obtain ⟨k,kh⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt H.pos.ne').1 uX)
  have eq := Ordinal.div_add_mod u E
  rw [kh] at eq
  let b := u%E
  have bE : b< E := Ordinal.mod_lt _ H.pos.ne'
  have eb : E*(k:Ord)+b=u := eq
  by_cases k0 : k=0
  · subst k
    simp only [Nat.cast_zero,mul_zero,zero_add] at eb
    exact triangle_not_below_base hR uv vw (eb ▸ bE) h2 h1
  have k1 : 1≤ k := by omega
  by_cases b0 : b=0
  · have root : E*(k:Ord)=u := by simpa [b0] using eb
    rw [← root] at uv h2 h1
    rcases (Order.add_one_le_of_lt uv).lt_or_eq with h|h
    · exact H.rootSource hR k1 h (fun z hz hz' =>
        rows1_between' hR hz (hz'.trans vw).le h1) h2
    · have ns : ∀ t : Ord, t+1≠E*(k:Ord) := by
        intro t e
        have q := (H.blocks hR k k1).2 1 H.one_lt
        rw [← e] at q
        exact not_rows1_succ hR (lt_add_one _) q
      rw [← h] at h2
      exact LogicUnity.CrossRepo.RnAnFamily.not_rows2_succ_target hR ns h2
  have bpos := pos_iff_ne_zero.2 b0
  have wBound : w< E*((k+1:ℕ):Ord) := by
    by_contra! wc
    have ux : u≤ E*((k+1:ℕ):Ord) := by
      rw [← eb,eps_mul_succ']
      exact (add_le_add_iff_left _).2 bE.le
    exact H.inside_block hR k k1 b bpos bE (by
      rw [eb]
      exact rows1_between' hR ux wc h1)
  have ul : E*(k:Ord)≤ u := by rw [← eb]; exact le_self_add
  let c := v-E*(k:Ord)
  let d := w-E*(k:Ord)
  have ec : E*(k:Ord)+c=v := Ordinal.add_sub_cancel_of_le (ul.trans uv.le)
  have ed : E*(k:Ord)+d=w := Ordinal.add_sub_cancel_of_le (ul.trans (uv.trans vw).le)
  have bc : b< c := by rwa [← add_lt_add_iff_left (E*(k:Ord)),eb,ec]
  have cd : c< d := by rwa [← add_lt_add_iff_left (E*(k:Ord)),ec,ed]
  have dE : d< E := by rwa [← add_lt_add_iff_left (E*(k:Ord)),ed,← eps_mul_succ']
  have lev : E < ε_ (ω ^ ((2:ℕ):Ord)) := (Ordinal.le_mul_left _ omega0_pos).trans_lt H.lev
  have A : IsoBelow R (E*(k:Ord)) E E :=
    blockIso_lt hR H.hm H.lim ((H.mul_nat_lt_omega k).trans H.lev) lev
      (H.blocks hR k k1).2 H.reach
  have hI2 := A b c bc.le (cd.trans dE)
  have hI1 := A b d (bc.trans cd).le dE
  rw [eb,ec] at hI2
  rw [eb,ed] at hI1
  exact triangle_not_base_block hR bpos bc cd dE (hI2.2.1 h2) (hI1.1.1 h1)

def triangle : Matrix :=
  .conj (.neg (.le 1 0)) (.conj (.neg (.le 2 1)) (.conj (.row 2 0 1) (.row 1 0 2)))

private theorem triangle_scope : triangle.inScope 3 := by simp [triangle,Matrix.inScope]

private theorem triangle_realized (R : Rows) {q : Ord} :
    RealizedBelow R (· ≤ 2) false 3 triangle (fun _ => 0) q ↔
      ∃ u v w, w< q ∧ u< v ∧ v< w ∧ R 2 u v ∧ R 1 u w := by
  constructor
  · rintro ⟨v,h,hh⟩
    refine ⟨v 0,v 1,v 2,h 2,?_⟩
    simpa [triangle,Matrix.eval,assign] using hh
  · rintro ⟨u,v,w,ww,uv,vw,h2,h1⟩
    refine ⟨![u,v,w],?_,?_⟩
    · intro i
      fin_cases i
      · exact uv.trans (vw.trans ww)
      · exact vw.trans ww
      · exact ww
    · simpa [triangle,Matrix.eval,assign] using And.intro uv (And.intro vw (And.intro h2 h1))

theorem triangle_at_next (hR : presents (· ≤ 2) false R) :
    RealizedBelow R (· ≤ 2) false 3 triangle (fun _ => 0) (Y E+1+1) := by
  apply triangle_realized R |>.2
  refine ⟨X E,Y E,Y E+1,lt_add_one _,?_,lt_add_one _,?_,native_extra_successor hR⟩
  · simp [Y]
  · simpa [mul_add_one] using pair_eps_omega hR

theorem native_no_next_successor (hR : presents (· ≤ 2) false R) {u : Ord} (hu : u≤ X E) :
    ¬ R 1 u (Y E+1+1) := by
  intro h
  have z := (finite_diagram_iff hR one_pos (by decide : (1:ℕ)≤2) h 3 0 triangle
    (by simpa using triangle_scope) (fun _ => 0) (fun _ e => (Nat.not_lt_zero _ e).elim)).2
    (triangle_at_next hR)
  obtain ⟨a,b,c,w,uv,vw,h2,h1⟩ := (triangle_realized R).1 z
  exact triangle_not_below_anchor hR uv vw (w.trans_le hu) h2 h1

theorem exact_last_reaches (hR : presents (· ≤ 2) false R) :
    (∀ z, R 1 E z ↔ E≤ z ∧ z≤ Y E+1) ∧
    (∀ z, R 1 (X E) z ↔ X E≤ z ∧ z≤ Y E+1) := by
  have up (u z : Ord) (hu : u≤ X E) (h : R 1 u z) : z≤ Y E+1 := by
    by_contra! g
    exact native_no_next_successor hR hu (rows1_between' hR
      (hu.trans (le_self_add.trans (le_self_add.trans le_self_add))) (Order.add_one_le_of_lt g) h)
  have E1 : E≤ X E := Ordinal.le_mul_left _ omega0_pos
  have hE : R 1 E (X E) := by
    simpa using (blockData_eps_omega hR).chain_omega hR (j := 1) le_rfl
  refine ⟨?_,?_⟩
  · intro z
    exact ⟨fun h => ⟨LogicUnity.CrossRepo.RnSerialCalibration.rows_le hR (by decide) h,up _ _ E1 h⟩,
      fun h => rows1_between' hR h.1 h.2 (rows1_trans' hR hE (native_extra_successor hR))⟩
  · intro z
    exact ⟨fun h => ⟨LogicUnity.CrossRepo.RnSerialCalibration.rows_le hR (by decide) h,up _ _ le_rfl h⟩,
      fun h => rows1_between' hR h.1 h.2 (native_extra_successor hR)⟩

end
end LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent

open LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent
#print axioms triangle_not_below_base
#print axioms triangle_not_below_anchor
#print axioms triangle_at_next
#print axioms native_no_next_successor
#print axioms exact_last_reaches
