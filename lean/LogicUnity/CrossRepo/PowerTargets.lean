import LogicUnity.CrossRepo.NestedOperation
import LogicUnity.CrossRepo.HigherNestedBridge
import Proofs.N61.AdditiveAnchors

/-! A finite forcing theorem for reflection targets generated from
marked powers, anchored constants, addition and right multiplication by
omega. Only the outermost target needs a reach test. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {n : ℕ}

theorem nested_markers_closed {a : O} (ea : (ω:O)^a=a) (d : ℕ) :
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

/-- A grammar indexed by the highest marked power. A constant may come
with its own finite forcing certificate, independently of the base. -/
inductive PowerTarget (d : ℕ) : (O → O) → Prop where
  | base : PowerTarget d id
  | const {c : O} (small : c ≤ epsilonIntersectionMin)
      (cert : ∀ (R : Rows) (n : ℕ), presents (· ≤ n) true R → 1 ≤ n → Anchor R n c) :
      PowerTarget d (fun _ => c)
  | power {i : ℕ} (hi : i ≤ d) : PowerTarget d (fun a => nestedPower a i)
  | add {f g} (hf : PowerTarget d f) (hg : PowerTarget d g) :
      PowerTarget d (fun a => f a + g a)
  | limit {f} (hf : PowerTarget d f) : PowerTarget d (fun a => f a * ω)

namespace PowerTarget
variable {d : ℕ} {f : O → O}

theorem finite (hf : PowerTarget d f) (k : ℕ) : PowerTarget d (fun a => f a * (k:O)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    exact .const zero_le (fun R n _ _ => anchor_zero R n)
  | succ k ih =>
    simp only [Nat.cast_succ,mul_add_one]
    exact ih.add hf

theorem omegaPow (hf : PowerTarget d f) (k : ℕ) : PowerTarget d (fun a => f a * ω^(k:O)) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,opow_zero,mul_one] using hf
  | succ k ih =>
    simp only [Nat.cast_succ,opow_add_one,← mul_assoc]
    exact ih.limit

theorem shape (hf : PowerTarget d f) (es : List ℕ) :
    PowerTarget d (fun a => f a * shapeOrd es) := by
  induction es with
  | nil => simpa only [shapeOrd,Nat.cast_zero] using hf.finite 0
  | cons e es ih =>
    simp only [shapeOrd,mul_add]
    exact (hf.omegaPow e).add ih

theorem small (hf : PowerTarget d f) {a e : O} (ee : (ω:O)^e=e)
    (me : epsilonIntersectionMin < e) (ae : a<e) : f a < e := by
  induction hf with
  | base => exact ae
  | const h _ => exact h.trans_lt me
  | power hi =>
    have p (i : ℕ) : a^i < e := by
      induction i with
      | zero => rw [pow_zero]; exact one_lt_omega0.trans (omega_lt_of_epsilon ee)
      | succ i ih => rw [pow_succ]; exact epsilon_mul_principal ee ih ae
    simp only [nestedPower,opow_natCast]
    exact p _
  | add _ _ ih jh =>
    have P : IsPrincipal (·+·) e := ee ▸ isPrincipal_add_omega0_opow _
    exact P ih jh
  | limit _ ih => exact epsilon_mul_principal ee ih (omega_lt_of_epsilon ee)

private theorem omega_principal (w : O) : IsPrincipal (·+·) (w * ω) := by
  apply isPrincipal_add_iff_add_left_eq_self.mpr
  intro x hx
  obtain ⟨i,hi,xi⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hx
  exact le_antisymm ((add_le_add xi.le le_rfl).trans_eq
    ((mul_add w i ω).symm.trans (congrArg (w * ·)
      (isPrincipal_add_iff_add_left_eq_self.mp isPrincipal_add_omega0 i hi)))) le_add_self

/-- The limit operation also acts on already forced coordinates. -/
theorem anchor_limit {a : O} (ha : Anchor R n a) : Anchor R n (a*ω) := by
  obtain ⟨S,ma,F⟩ := ha
  have top := Finset.mem_insert_self (a*ω) S
  refine ⟨insert (a*ω) S,top,forces_insert F (addClosed_insert_principal F.1 (omega_principal a)) ?_⟩
  intro g cp old
  apply (mul_le_mul_left (old _ ma) ω).trans
  exact add_eq_right_iff_mul_omega0_le.mp (cp.add _ (Finset.mem_insert_of_mem ma) _ top _ top
    (add_eq_right_iff_mul_omega0_le.mpr le_rfl))

/-- A copy of the enlarged sample bounds the value recomputed at the
copied base. Once the original sample cannot decrease, neither can the
added coordinates. The two implications have different hypotheses. -/
theorem extend (hf : PowerTarget d f) (hR : presents (· ≤ n) true R) (hn : 1≤n)
    {a : O} {S : Finset O} (cl : AddClosed (S:Set O))
    (ma : a∈S) (ms : nestedCopyMarkers a d ⊆ S) :
    ∃ T : Finset O, S ⊆ T ∧ AddClosed (T:Set O) ∧ f a∈T ∧
      ∀ g, AddCopy R n T g →
        ((∀ i≤d, nestedPower (g a) i ≤ g (nestedPower a i)) → f (g a) ≤ g (f a)) ∧
        ((∀ z∈S, z≤g z) → ∀ z∈T, z≤g z) := by
  induction hf generalizing S with
  | base => exact ⟨S,Finset.Subset.refl _,cl,ma,fun _ _=>⟨fun _=>le_rfl,id⟩⟩
  | power hi =>
    exact ⟨S,Finset.Subset.refl _,cl,ms (nestedPower_mem_markers hi),
      fun _ _=>⟨fun h=>h _ hi,id⟩⟩
  | @const c _ cert =>
    obtain ⟨U,cu,C⟩ := cert R n hR hn
    have us : U ⊆ S∪U := fun _ h => Finset.mem_union_right _ h
    refine ⟨S∪U,fun _ h=>Finset.mem_union_left _ h,addClosed_union cl C.1,us cu,?_⟩
    intro g cp
    have F := C.2 g (cp.restrict us)
    refine ⟨fun _=>F c cu,fun old z hz=>?_⟩
    exact (Finset.mem_union.mp hz).elim (old z) (F z)
  | @add f h _ _ ih jh =>
    obtain ⟨T,st,ct,ft,H⟩ := ih cl ma ms
    obtain ⟨U,tu,cu,hu,J⟩ := jh ct (st ma) (ms.trans st)
    let V := insert (f a + h a) U
    have uv : U ⊆ V := fun _ h=>Finset.mem_insert_of_mem h
    refine ⟨V,(st.trans tu).trans uv,addClosed_insert_sum cu (tu ft) hu,Finset.mem_insert_self _ _,?_⟩
    intro g cp
    obtain ⟨L,F⟩ := H g (cp.restrict (tu.trans uv))
    obtain ⟨M,G⟩ := J g (cp.restrict uv)
    have E := cp.add _ (uv (tu ft)) _ (uv hu) _ (Finset.mem_insert_self _ _) rfl
    refine ⟨fun h=> (add_le_add (L h) (M h)).trans_eq E,fun old z hz=>?_⟩
    have K := G (F old)
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (add_le_add (K _ (tu ft)) (K _ hu)).trans_eq E
    · exact K z hz
  | @limit f _ ih =>
    obtain ⟨T,st,ct,ft,H⟩ := ih cl ma ms
    let c := f a * ω
    have tu : T ⊆ insert c T := fun _ h=>Finset.mem_insert_of_mem h
    have cu := Finset.mem_insert_self c T
    refine ⟨insert c T,st.trans tu,addClosed_insert_principal ct (omega_principal _),cu,?_⟩
    intro g cp
    obtain ⟨L,F⟩ := H g (cp.restrict tu)
    have bound : g (f a) * ω ≤ g c := add_eq_right_iff_mul_omega0_le.mp
      (cp.add _ (tu ft) _ cu _ cu (add_eq_right_iff_mul_omega0_le.mpr le_rfl))
    refine ⟨fun h=> (mul_le_mul_left (L h) ω).trans bound,fun old z hz=>?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (mul_le_mul_left (F old _ ft) ω).trans bound
    · exact F old z hz


/-- A target is wide enough if its reach contains all marked partner tests. -/
def Wide (d : ℕ) (f : O → O) : Prop :=
  ∀ a : O, (ω:O)^a=a → nestedPower a d + a ≤ f a

def sources (Q : Rows) (f : O → O) : Set O :=
  {a : O | (ω:O)^a=a ∧ Q 1 a (f a)}

/-- Existence in the original presentation is automatic for this grammar. -/
theorem intersection_mem (hf : PowerTarget d f) (wide : Wide d f)
    (hQ : presents (· ≤ 1) true R) : epsilonIntersectionMin ∈ sources R f := by
  obtain ⟨μ,M⟩ := iv6_intersection_min hQ le_rfl
  have E := (iv6_exact_remaining μ).mp ⟨R,hQ,M⟩
  obtain ⟨em,b,nb,hit⟩ := M.1 1
  subst μ
  exact ⟨em,rowOne_between hQ le_rfl (le_add_self.trans (wide _ em))
    (hf.small nb.1.1 nb.1.2 nb.1.2).le hit⟩

/-- Simultaneous rows do not alter the minimum, even for competitors
whose target is beyond the initial region of agreement. -/
theorem transfer (hf : PowerTarget d f) (wide : Wide d f)
    {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    (hR : presents (· ≤ n) true R) (hn : 1≤n)
    {a : O} (least : IsLeast (sources Q f) a) : IsLeast (sources R f) a := by
  have bound := least.2 (hf.intersection_mem wide hQ)
  have agree (z : O) (hz : z ≤ epsilonIntersectionMin) : R 1 z (f z) ↔ Q 1 z (f z) := by
    have E := (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1
    exact iv6_epsilon_conservation hR (Nat.zero_le _) hn hQ
      ((iv6_exact_remaining _).mpr rfl)
      ((hf.small E.1 E.2 (hz.trans_lt E.2)).le.trans (Order.le_succ _)) z
  refine ⟨⟨least.1.1,(agree _ bound).mpr least.1.2⟩,?_⟩
  intro z hz
  by_cases sm : z ≤ epsilonIntersectionMin
  · exact least.2 ⟨hz.1,(agree z sm).mp hz.2⟩
  · exact bound.trans (le_of_not_ge sm)

/-- One finite support forces the minimum, every marked power and
endpoint, and the entire generated target at the minimum. -/
theorem certificate (hf : PowerTarget d f) (wide : Wide d f)
    {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    (hR : presents (· ≤ n) true R) (hn : 1≤n)
    {a : O} (least : IsLeast (sources Q f) a) :
    ∃ T : Finset O, a∈T ∧ nestedCopyMarkers a d ⊆ T ∧ f a∈T ∧ Forces R n T := by
  have ea := least.1.1
  have bound := least.2 (hf.intersection_mem wide hQ)
  have leastR := hf.transfer wide hQ hR hn least
  have span : Q 1 a (nestedPower a d+a) :=
    rowOne_between hQ le_rfl le_add_self (wide a ea) least.1.2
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

  let S := insert a (nestedCopyMarkers a d)
  have ma : a∈S := Finset.mem_insert_self _ _
  have ms : nestedCopyMarkers a d ⊆ S := fun _ h => Finset.mem_insert_of_mem h
  obtain ⟨T,su,ct,top,H⟩ := hf.extend hR hn (nested_markers_closed ea d) ma ms
  refine ⟨T,su ma,ms.trans su,top,ct,?_⟩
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

  obtain ⟨L,F⟩ := H g cp
  have large := L (fun i hi => low ⟨i,Nat.lt_succ_of_le hi⟩)
  have base : a ≤ g a := leastR.2 ⟨eg,
    rowOne_between hR hn (le_add_self.trans (wide _ eg)) large
      (cp.row 1 hn a (su ma) _ top leastR.1.2)⟩
  have high (i : ℕ) (hi : i≤d) : nestedPower a i ≤ g (nestedPower a i) :=
    (opow_le_opow_left _ base).trans (presented_nested_partner_bounds hR hn copy ⟨i,Nat.lt_succ_of_le hi⟩)
  apply F
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact base
  rcases Finset.mem_union.mp hz with hp|he
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact high i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (add_le_add (high i h) base).trans_eq (sum h)


theorem core (hf : PowerTarget d f) (wide : Wide d f)
    {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {a : O} (least : IsLeast (sources Q f) a) (hn : 1≤n) :
    a ∈ canonicalCore n true ∧ f a ∈ canonicalCore n true ∧
    ∀ z∈nestedCopyMarkers a d, z ∈ canonicalCore n true := by
  obtain ⟨T,ma,ms,mt,F⟩ := hf.certificate wide hQ (presents_canon _ _) hn least
  have mem (z : O) (hz : z∈T) : z∈canonicalCore n true := anchor_mem_signed_core ⟨T,hz,F⟩
  exact ⟨mem _ ma,mem _ mt,fun z hz=>mem z (ms hz)⟩

theorem exists_core (hf : PowerTarget d f) (wide : Wide d f)
    {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    ∃ a, IsLeast (sources Q f) a ∧ ∀ n : ℕ, 1≤n →
      a ∈ canonicalCore n true ∧ f a ∈ canonicalCore n true ∧
      ∀ z∈nestedCopyMarkers a d, z ∈ canonicalCore n true := by
  obtain ⟨a,ha,hm⟩ := wellFounded_lt.has_min (sources Q f) ⟨_,hf.intersection_mem wide hQ⟩
  have least : IsLeast (sources Q f) a := ⟨ha,fun z hz => not_lt.mp (hm z hz)⟩
  exact ⟨a,least,fun _ hn => hf.core wide hQ least hn⟩

end PowerTarget
end LogicUnity.CrossRepo
