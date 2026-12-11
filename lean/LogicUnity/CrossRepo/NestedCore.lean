import LogicUnity.CrossRepo.NestedOperation
import LogicUnity.CrossRepo.HigherNestedBridge
import Proofs.N61.AdditiveAnchors

/-! Finite positive certificates for membership in the signed additive
core. The whole top must be built using partial sums. An arbitrary copy
sees those sums, but need not preserve ordinal exponentiation. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {n : ℕ}

/-- Extending a sample by the partial sums of a finite multiple. -/
private theorem append_multiple {S : Finset O} (cl : AddClosed (S : Set O))
    {a b : O} (ha : a∈S) (hb : b∈S) (k : ℕ) :
    ∃ T : Finset O, S ⊆ T ∧ AddClosed (T : Set O) ∧ a+b*(k:O)∈T ∧
      ∀ g, AddCopy R n T g →
        g (a+b*(k:O)) = g a + g b * (k:O) ∧
        ((∀ z∈S, z≤g z) → ∀ z∈T, z≤g z) := by
  induction k with
  | zero => exact ⟨S,Finset.Subset.refl _,cl,by simpa,fun g _ => ⟨by simp,id⟩⟩
  | succ k ih =>
    obtain ⟨T,inc,C,K,H⟩ := ih
    let t := a+b*(k:O)
    have M : t∈T := K
    simp only [Nat.cast_succ,mul_add_one,←add_assoc]
    refine ⟨insert (t+b) T,fun _ h=>Finset.mem_insert_of_mem (inc h),
      addClosed_insert_sum C M (inc hb),Finset.mem_insert_self _ _,?_⟩
    intro g cp
    obtain ⟨eq,force⟩ := H g (cp.restrict (fun _ h=>Finset.mem_insert_of_mem h))
    have E := cp.add t (Finset.mem_insert_of_mem M) b (Finset.mem_insert_of_mem (inc hb))
      (t+b) (Finset.mem_insert_self _ _) rfl
    refine ⟨E.symm.trans (congrArg (· + g b) eq),?_⟩
    intro old z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (add_le_add (force old t M) (old b hb)).trans_eq E
    · exact force old z hz

private theorem append_top {S : Finset O} (cl : AddClosed (S : Set O))
    {a b : O} (ha : a∈S) (hb : b∈S) (m x : ℕ) :
    ∃ T : Finset O, S ⊆ T ∧ AddClosed (T : Set O) ∧ nestedTop a b m x∈T ∧
      ∀ g, AddCopy R n T g →
        g (nestedTop a b m x) = nestedTop (g a) (g b) m x ∧
        ((∀ z∈S, z≤g z) → ∀ z∈T, z≤g z) := by
  cases m with
  | zero =>
    simpa only [nestedTop,Nat.cast_add,Nat.cast_one] using
      append_multiple (R:=R) (n:=n) cl hb ha (1+x)
  | succ m =>
    have e (v : O) : v + v * ((m+1:ℕ):O) = v * ((m+2:ℕ):O) := by
      nth_rw 1 [←mul_one v]
      rw [←mul_add,←Nat.cast_one,←Nat.cast_add,show 1+(m+1)=m+2 by omega]
    obtain ⟨T,st,ct,bt,H⟩ := append_multiple (R:=R) (n:=n) cl hb hb (m+1)
    simp only [e] at bt H
    obtain ⟨U,tu,cu,au,G⟩ := append_multiple (R:=R) (n:=n) ct bt (st ha) x
    refine ⟨U,st.trans tu,cu,au,?_⟩
    intro g cp
    obtain ⟨E,F⟩ := H g (cp.restrict tu)
    obtain ⟨E',F'⟩ := G g cp
    exact ⟨E'.trans (congrArg (· + g a * (x:O)) E),F' ∘ F⟩

private theorem markers_closed {a : O} (ea : (ω:O)^a=a) (d : ℕ) :
    AddClosed ((insert a (nestedCopyMarkers a d) : Finset O) : Set O) := by
  have ap : IsPrincipal (·+·) a := ea ▸ isPrincipal_add_omega0_opow _
  intro z hz hd
  obtain ⟨u,v,uz,vz,eq⟩ := hd
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact False.elim ((ap uz vz).ne eq)
  rcases Finset.mem_union.mp hz with hp|he
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have P : IsPrincipal (·+·) (nestedPower a i) :=
      nestedPower_as_pure ea i ▸ isPrincipal_add_omega0_opow _
    exact False.elim ((P uz vz).ne eq)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨nestedPower a i,Finset.mem_insert_of_mem (nestedPower_mem_markers
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),a,Finset.mem_insert_self _ _,?_,?_,rfl⟩
    · exact lt_add_of_pos_right _ (epsilon_pos ea)
    · exact (epsilon_lt_nestedPower ea i).trans_le le_self_add

/-- One finite additively closed sample forces all partners, the
least base, and the full top simultaneously in every additive order. -/
theorem nested_core_certificate (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d m x : ℕ) :
    let a := finiteNestedRank d m x 0
    ∃ T : Finset O, a∈T ∧ nestedCopyMarkers a d ⊆ T ∧
      nestedTop a (nestedPower a d) m x∈T ∧ Forces R n T := by
  let a := finiteNestedRank d m x 0
  have G := (higher_signed_nested_bridge hR (Nat.zero_le _) hn d m x).2.2.1
  have hg := presented_nested_gamma hR hn G.toNestedGadgetAt
  have ea : (ω:O)^a=a := by
    rw [←veblen_zero_apply]
    change veblen a 0 = a at hg
    simpa only [hg] using veblen_veblen_of_lt (show 0<a from G.positive) (0:O)
  let S := insert a (nestedCopyMarkers a d)
  have ma : a∈S := Finset.mem_insert_self _ _
  have ms : nestedCopyMarkers a d ⊆ S := fun _ h => Finset.mem_insert_of_mem h
  obtain ⟨T,inc,C,top,H⟩ := append_top (R:=R) (n:=n) (markers_closed ea d)
    ma (ms (nestedPower_mem_markers le_rfl)) m x
  refine ⟨T,inc ma,ms.trans inc,top,C,?_⟩
  intro g cp
  have ga : 0<g a := pos_of_ne_zero (fun h=>G.positive.ne ((cp.zero a (inc ma)).mpr h).symm)
  have pow {i : ℕ} (hi : i≤d) := inc (ms (nestedPower_mem_markers (a:=a) hi))
  have ep {i : ℕ} (hi : i≤d) := inc (ms (nestedEnd_mem_markers (a:=a) hi))
  have sum {i : ℕ} (hi : i≤d) : g (nestedPower a i)+g a=g (nestedPower a i+a) :=
    cp.add _ (pow hi) _ (inc ma) _ (ep hi) rfl
  have le (i : Fin (d+1)) : i.val≤d := Nat.le_of_lt_succ i.isLt
  have copy : NestedGadgetAt (R 1) d m x (g a) (fun i=>g (nestedPower a i)) := by
    refine ⟨ga,fun i=>cp.mono (inc ma) (pow (le i)) (G.above i),?_,?_,?_⟩
    · intro i j ij
      rw [sum (le i)]
      exact cp.mono (ep (le i)) (pow (le j)) (G.separated i j ij)
    · intro i
      rw [sum (le i)]
      exact cp.row 1 hn _ (pow (le i)) _ (ep (le i)) (G.partner i)
    · change R 1 (g a) (nestedTop (g a) (g (nestedPower a d)) m x)
      rw [←(H g cp).1]
      exact cp.row 1 hn _ (inc ma) _ top G.top
  have base : a≤g a := higher_nested_positive_bound hR (Nat.zero_le _) hn copy
  have high (i : ℕ) (hi : i≤d) : nestedPower a i ≤ g (nestedPower a i) :=
    (opow_le_opow_left _ base).trans (presented_nested_partner_bounds hR hn copy ⟨i,Nat.lt_succ_of_le hi⟩)
  apply (H g cp).2
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact base
  rcases Finset.mem_union.mp hz with hp|he
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact high i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (add_le_add (high i h) base).trans_eq (sum h)

/-- Actual signed-core membership, including the Qi rank, not just
a statement about concordant row predicates. -/
theorem ii6_nested_core (d m x : ℕ) :
    let a := finiteNestedRank d m x 0
    HasRankRaw (gadgetLevelRows d (m+1) x) a ∧ a∈canonicalCore 2 true ∧
    (∀ i≤d, nestedPower a i∈canonicalCore 2 true ∧ nestedPower a i+a∈canonicalCore 2 true) ∧
    nestedTop a (nestedPower a d) m x∈canonicalCore 2 true := by
  have hR := presents_canon (· ≤ 2) true
  obtain ⟨T,base,markers,top,F⟩ := nested_core_certificate hR (by decide) d m x
  have mem (z : O) (hz : z∈T) : z∈canonicalCore 2 true := anchor_mem_signed_core ⟨T,hz,F⟩
  exact ⟨(higher_signed_nested_bridge hR (by decide) (by decide) d m x).1,mem _ base,
    fun _ hi=>⟨mem _ (markers (nestedPower_mem_markers hi)),mem _ (markers (nestedEnd_mem_markers hi))⟩,
    mem _ top⟩

/-! The last open marker of a literal fundamental step requires an
omega tail. The single equation w+c=c forces c to be at least w·ω
even in a copy which preserves only the positive addition graph. -/
private theorem absorbs_bound {w c : O} (h : w+c=c) : w*ω ≤ c := by
  rw [←iSup_mul_natCast]
  apply Ordinal.iSup_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_add_one_comm, mul_add, mul_one]
    exact (add_le_add le_rfl ih).trans_eq h

private noncomputable abbrev block (a : O) (r : ℕ) := a^((r+1:ℕ):O)
private noncomputable abbrev limitTop (a : O) (d k r : ℕ) :=
  nestedPower a d * (k:O) + block a r * ω

private theorem block_le (a : O) (r : ℕ) (ap : 0<a) : a ≤ block a r := by
  simpa only [opow_one] using opow_le_opow_right ap
    (show (1:O) ≤ ((r+1:ℕ):O) by exact_mod_cast (show 1 ≤ r+1 by omega))

private theorem span_limit_top {a : O} (ea : (ω:O)^a=a) {d k r : ℕ}
    (wide : 0<k ∨ r=d+1) :
    nestedPower a d + a ≤ limitTop a d k r := by
  have ww : block a r + block a r ≤ block a r * ω := by
    have W := mul_le_mul_right (show ((2:ℕ):O) ≤ ω from (natCast_lt_omega0 2).le) (block a r)
    simpa only [show ((2:ℕ):O)=1+1 by norm_num,mul_add,mul_one] using W
  have aw := block_le a r (epsilon_pos ea)
  rcases wide with pos|rfl
  · have B := mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast pos) (nestedPower a d)
    rw [mul_one] at B
    exact add_le_add B (aw.trans (le_self_add.trans ww))
  · exact (add_le_add (le_refl _) aw).trans (ww.trans le_add_self)

private theorem limit_top_small {a e : O} (ee : (ω:O)^e=e) (ae : a<e)
    (d k r : ℕ) : limitTop a d k r < e := by
  have P := epsilon_mul_principal ee
  have one := one_lt_omega0.trans (omega_lt_of_epsilon ee)
  have H (i : ℕ) : a^i < e := by
    induction i with
    | zero => rwa [pow_zero]
    | succ i ih => rw [pow_succ]; exact P ih ae
  have add : IsPrincipal (·+·) e := ee ▸ isPrincipal_add_omega0_opow _
  unfold limitTop block nestedPower
  rw [opow_natCast,opow_natCast]
  exact add (P (H _) ((natCast_lt_omega0 k).trans (omega_lt_of_epsilon ee)))
    (P (H _) (omega_lt_of_epsilon ee))

private theorem block_marked {a : O} {d r : ℕ} (hr : r≤d+1)
    {S : Finset O} (ma : a∈S) (ms : nestedCopyMarkers a d ⊆ S) :
    block a r∈S := by
  cases r with
  | zero => simpa [block] using ma
  | succ r => exact ms (nestedPower_mem_markers (Nat.le_of_succ_le_succ hr))

private theorem limit_min_bound (hS : presents (· ≤ 1) true R)
    {d k r : ℕ} (wide : 0<k ∨ r=d+1) {a : O}
    (least : IsLeast {z : O | (ω:O)^z=z ∧ R 1 z (limitTop z d k r)} a) :
    a ≤ epsilonIntersectionMin := by
  obtain ⟨μ,M⟩ := iv6_intersection_min hS le_rfl
  have E := (iv6_exact_remaining μ).mp ⟨R,hS,M⟩
  rw [←E]
  obtain ⟨em,b,nb,hit⟩ := M.1 1
  exact least.2 ⟨em,rowOne_between hS le_rfl
    (le_add_self.trans (span_limit_top em wide)) (limit_top_small nb.1.1 nb.1.2 d k r).le hit⟩

private theorem limit_min_positive {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    (hR : presents (· ≤ n) true R) (hn : 1≤n)
    {d k r : ℕ} {a z : O}
    (least : IsLeast {t : O | (ω:O)^t=t ∧ Q 1 t (limitTop t d k r)} a)
    (bound : a ≤ epsilonIntersectionMin)
    (ez : (ω:O)^z=z) (hit : R 1 z (limitTop z d k r)) : a ≤ z := by
  by_cases sm : z ≤ epsilonIntersectionMin
  · have E := (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1
    have H := (limit_top_small E.1 (sm.trans_lt E.2) d k r).le.trans (Order.le_succ _)
    exact least.2 ⟨ez,(iv6_epsilon_conservation hR (Nat.zero_le _) hn hQ
      ((iv6_exact_remaining _).mpr rfl) H z).mp hit⟩
  · exact bound.trans (le_of_not_ge sm)

/-- A closed support for a finite number of highest blocks followed by
one omega limit of any marked block (including the base). -/
private theorem limit_core {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    (hR : presents (· ≤ n) true R) (hn : 1≤n)
    {d k r : ℕ} (hr : r≤d+1) (wide : 0<k ∨ r=d+1) {a : O}
    (least : IsLeast {z : O | (ω:O)^z=z ∧ Q 1 z (limitTop z d k r)} a) :
    Anchor R n a := by
  have ea := least.1.1
  have bound := limit_min_bound hQ wide least
  have E := (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1
  have full : R 1 a (limitTop a d k r) :=
    (iv6_epsilon_conservation hR (Nat.zero_le _) hn hQ ((iv6_exact_remaining _).mpr rfl)
      ((limit_top_small E.1 (bound.trans_lt E.2) d k r).le.trans (Order.le_succ _)) a).mpr least.1.2
  have span : Q 1 a (nestedPower a d+a) :=
    rowOne_between hQ le_rfl le_add_self (span_limit_top ea wide) least.1.2
  have pos := epsilon_pos ea
  have sq : a*a ≤ nestedPower a d := by
    have h := opow_le_opow_right pos
      (show ((2:ℕ):O)≤((d+2:ℕ):O) by exact_mod_cast (show 2≤d+2 by omega))
    simpa only [nestedPower,opow_natCast,pow_two] using h
  have gamma := mem_range_gamma.mp ((rowOne_square_iff_gamma hQ ea).mp
    (rowOne_between hQ le_rfl (by
      simpa only [nestedPower,opow_natCast,Nat.zero_add,pow_two] using (epsilon_lt_nestedPower ea 0).le)
      (sq.trans le_self_add) span))
  have mem : a ∈ Set.range (finiteNestedRank d 0 0) := by
    apply (original_all_signed_nested_iff hQ d 0 0).mp
    exact (presented_signed_nested_realization_iff hQ le_rfl (fun _ h=>h)).mpr
      ⟨gamma,by simpa [nestedTop] using span⟩
  have G := higher_canonical_nested hR (Nat.zero_le _) hn bound d 0 0 mem
  let w := block a r
  let c := w*ω
  have pr : IsPrincipal (·+·) c := by
    have pp : (ω:O)^(a*((r+1:ℕ):O)+1)=c := by
      rw [opow_add_one,opow_mul,ea]
    exact pp ▸ isPrincipal_add_omega0_opow _
  have z0 : IsPrincipal (·+·) (0:O) := fun _ _ h _ => (not_lt_of_ge zero_le h).elim
  let S := insert c (insert 0 (insert a (nestedCopyMarkers a d)))
  have cl : AddClosed (S:Set O) := addClosed_insert_principal
    (addClosed_insert_principal (markers_closed ea d) z0) pr
  have cs : c∈S := Finset.mem_insert_self _ _
  have zs : 0∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have inc : insert a (nestedCopyMarkers a d) ⊆ S :=
    fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have ma := inc (Finset.mem_insert_self _ _)
  have ms : nestedCopyMarkers a d ⊆ S := fun _ h=>inc (Finset.mem_insert_of_mem h)
  have mb := ms (nestedPower_mem_markers (a:=a) (le_refl d))
  obtain ⟨T,st,ct,bt,H⟩ := append_multiple (R:=R) (n:=n) cl zs mb k
  simp only [zero_add] at bt H
  let b := nestedPower a d*(k:O)
  let U := insert (b+c) T
  have tu : T⊆U := fun _ h=>Finset.mem_insert_of_mem h
  have su := st.trans tu
  have top : b+c∈U := Finset.mem_insert_self _ _
  refine ⟨U,su ma,addClosed_insert_sum ct bt (st cs),?_⟩
  intro g cp
  have ga : 0<g a := pos_of_ne_zero (fun h=>pos.ne ((cp.zero a (su ma)).mpr h).symm)
  have pow {i : ℕ} (hi : i≤d) := su (ms (nestedPower_mem_markers (a:=a) hi))
  have ep {i : ℕ} (hi : i≤d) := su (ms (nestedEnd_mem_markers (a:=a) hi))
  have sum {i : ℕ} (hi : i≤d) : g (nestedPower a i)+g a=g (nestedPower a i+a) :=
    cp.add _ (pow hi) _ (su ma) _ (ep hi) rfl
  have le (i : Fin (d+1)) : i.val≤d := Nat.le_of_lt_succ i.isLt
  have copy : NestedGadgetAt (R 1) d 0 0 (g a) (fun i=>g (nestedPower a i)) := by
    refine ⟨ga,fun i=>cp.mono (su ma) (pow (le i)) (G.above i),?_,?_,?_⟩
    · intro i j ij
      rw [sum (le i)]
      exact cp.mono (ep (le i)) (pow (le j)) (G.separated i j ij)
    · intro i
      rw [sum (le i)]
      exact cp.row 1 hn _ (pow (le i)) _ (ep (le i)) (G.partner i)
    · change R 1 (g a) (nestedTop (g a) (g (nestedPower a d)) 0 0)
      simp only [nestedTop,Nat.cast_zero,add_zero,mul_one,sum (le_refl d)]
      exact cp.row 1 hn _ (su ma) _ (ep le_rfl) (by simpa [nestedTop] using G.top)
  obtain ⟨gg,low,_⟩ := presented_nested_normalization hR hn copy
  have eg : (ω:O)^(g a)=g a := by
    rw [←veblen_zero_apply]
    simpa only [gg] using veblen_veblen_of_lt ga (0:O)
  have gw : block (g a) r ≤ g w := by
    unfold w
    cases r with
    | zero => simp [block]
    | succ r => exact low ⟨r,Nat.lt_of_succ_le hr⟩
  have wc : w+c=c := by
    change w+w*ω=w*ω
    nth_rw 1 [←mul_one w]
    rw [←mul_add,one_add_omega0]
  have gc := absorbs_bound (cp.add w (su (block_marked hr ma ms)) c (su cs) c (su cs) wc)
  have gz := (cp.zero 0 (su zs)).mp rfl
  obtain ⟨eq,force⟩ := H g (cp.restrict tu)
  rw [gz,zero_add] at eq
  have add := cp.add b (tu bt) c (su cs) (b+c) top rfl
  have large : limitTop (g a) d k r ≤ g (b+c) :=
    (add_le_add ((mul_le_mul_left (low (Fin.last d)) (k:O)).trans_eq eq.symm)
      ((mul_le_mul_left gw ω).trans gc)).trans_eq add
  have base := limit_min_positive hQ hR hn least bound eg
    (rowOne_between hR hn (le_add_self.trans (span_limit_top eg wide)) large
      (cp.row 1 hn a (su ma) _ top full))
  have high (i : ℕ) (hi : i≤d) : nestedPower a i ≤ g (nestedPower a i) :=
    (opow_le_opow_left _ base).trans (low ⟨i,Nat.lt_succ_of_le hi⟩)
  have lower : ∀ z∈T,z≤g z := by
    apply force
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (mul_le_mul_left ((opow_le_opow_left _ base).trans gw) ω).trans gc
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact zero_le
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact base
    rcases Finset.mem_union.mp hz with hp|he
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact high i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (add_le_add (high i h) base).trans_eq (sum h)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact (add_le_add (lower _ bt) (lower _ (st cs))).trans_eq add
  · exact lower z hz

open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4

/-- For the first limit coefficient, the signed II-6 core contains
both the parent rank and every positive literal child rank. -/
theorem ii6_nested_fundamental_core (d : ℕ) :
    let p := B (d+2) (action 0) 0
    HasRankRaw (openRowsD d [1]) p ∧ p∈canonicalCore 2 true ∧
    (⨆ m : ℕ, openMarkerValue d (2^(m+1))) = p ∧
    ∀ m : ℕ, ∃ child, Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child (openMarkerValue d (2^(m+1))) ∧
      openMarkerValue d (2^(m+1)) ∈ canonicalCore 2 true := by
  have hQ := presents_canon (· ≤ 1) true
  have hR := presents_canon (· ≤ 2) true
  obtain ⟨rank,least,sup,_⟩ := original_nested_fundamental_sup hQ d
  refine ⟨rank,anchor_mem_signed_core ?_,sup,?_⟩
  · apply limit_core hQ hR (by decide) (d:=d) (k:=0) (r:=d+1) le_rfl (Or.inr rfl)
    simpa only [limitTop,nestedCoefficientSources,block,nestedPower,Nat.cast_zero,mul_zero,zero_add] using least
  · intro m
    obtain ⟨step,childRank,minimum⟩ := original_nested_fundamental_exact hQ d m
    refine ⟨_,step,childRank,anchor_mem_signed_core ?_⟩
    have big : 2 ≤ 2^(m+1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n:=m)
      omega
    exact limit_core hQ hR (by decide) (d:=d) (k:=2^(m+1)-1) (r:=d)
      (Nat.le_succ d) (Or.inl (by omega)) minimum


/-- Below the small Veblen ordinal the literal fundamental children
alone give a cofinal subset of the actual signed II-6 core. This
statement asserts neither initiality nor membership of the supremum. -/
theorem ii6_child_ranks_cofinal {α : O} (hα : α < smallVeblenOrdinal) :
    ∃ d m : ℕ, ∃ child β, Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child β ∧ β ∈ canonicalCore 2 true ∧ α < β ∧ β < smallVeblenOrdinal := by
  let P (d : ℕ) := B (d+2) (action 0) 0
  have eq : smallVeblenOrdinal = ⨆ d : ℕ, P d := by
    rw [←candidate_eq_smallVeblenOrdinal]
    simpa only [P,P_eq_Lv] using candidate_eq_iSup_Lv
  have large : ∃ d, α < P d := by
    by_contra! no
    exact hα.not_ge (eq.trans_le (Ordinal.iSup_le no))
  obtain ⟨d,ad⟩ := large
  obtain ⟨_,_,sup,children⟩ := ii6_nested_fundamental_core d
  have above : ∃ m : ℕ, α < openMarkerValue d (2^(m+1)) := by
    by_contra! no
    exact ad.not_ge (sup.symm.trans_le (Ordinal.iSup_le no))
  obtain ⟨m,am⟩ := above
  obtain ⟨q,E,rank,core⟩ := children m
  have strict : P d < P (d+1) :=
    strict_B (calibrates 0).expansive 0 (show d+2 < d+1+2 by omega)
  have small : P (d+1) ≤ smallVeblenOrdinal := eq.symm ▸ Ordinal.le_iSup P (d+1)
  exact ⟨d,m,q,_,E,rank,core,am,
    ((Ordinal.le_iSup (fun j : ℕ=>openMarkerValue d (2^(j+1))) m).trans_eq sup).trans_lt
      (strict.trans_le small)⟩

end LogicUnity.CrossRepo
