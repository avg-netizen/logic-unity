import LogicUnity.CrossRepo.AppMixedSuffix

/-! Finite action-composition approximation in an embedding algebra on
ℕ. This supplies actual application words; it does not assume a global
composition operation. See Dougherty–Jech, Proposition 8.4, for the
original approximation mechanism. -/
namespace LogicUnity.CrossRepo.AppSourceSupply

open LogicUnity.TrackA LaverFBridge AppMixedSuffix RawBLPWellFormed

variable (E : EmbeddingAlgebra ℕ)

theorem le_act (g : E.A) (i : ℕ) : i ≤ E.act g i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h : E.act g i < E.act g (i+1) := E.act_strictMono g (Nat.lt_succ_self i)
    omega

theorem lt_act_of_crit_le (g : E.A) {i : ℕ} (h : E.crit g ≤ i) : i < E.act g i := by
  have d := (E.act_strictMono g).add_le_nat (i-E.crit g) (E.crit g)
  rw [Nat.sub_add_cancel h] at d
  have move := E.crit_lt g
  omega

def pair (a b : E.A) : ℕ → E.A × E.A
  | 0 => (a,b)
  | n+1 =>
    let (p,q) := pair a b n
    let r := E.app p q
    (E.app r p,r)

theorem pair_comp (a b : E.A) (n i : ℕ) :
    E.act (pair E a b n).1 (E.act (pair E a b n).2 i) = E.act a (E.act b i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change E.act (E.app (E.app (pair E a b n).1 (pair E a b n).2) (pair E a b n).1)
      (E.act (E.app (pair E a b n).1 (pair E a b n).2) i) = _
    rw [E.act_app]
    -- The adjacent composite is preserved at every input.
    simpa only [E.act_app] using (show _ = E.act a (E.act b i) from ih)

theorem pair_growth {a b : E.A} (hab : E.crit b < E.crit a) :
    ∀ n, E.crit (pair E a b n).2 = E.crit b ∧
      E.crit b < E.crit (pair E a b n).1 ∧ n ≤ E.crit (pair E a b n).1
  | 0 => ⟨rfl,hab,Nat.zero_le _⟩
  | n+1 => by
    obtain ⟨lo,lt,ge⟩ := pair_growth hab n
    let p := (pair E a b n).1
    let q := (pair E a b n).2
    let r := E.app p q
    have cr : E.crit r = E.crit b := by
      change E.crit (E.app p q)=_
      rw [E.crit_app]
      change E.crit q = _ at lo
      rw [lo]
      exact E.crit_fix p _ lt
    have grow : E.crit p < E.crit (E.app r p) := by
      rw [E.crit_app]
      apply lt_act_of_crit_le
      exact cr.symm ▸ lt.le
    exact ⟨cr,lt.trans grow,by change n+1≤E.crit (E.app r p); change n≤E.crit p at ge; omega⟩

theorem approximate_ordered {a b : E.A} (hab : E.crit b < E.crit a) (B : ℕ) :
    ∃ w : E.A, ∀ i≤B, E.act w i = E.act a (E.act b i) := by
  let n := E.act a (E.act b B)+1
  let p := (pair E a b n).1
  let q := (pair E a b n).2
  have ge : n ≤ E.crit p := (pair_growth E hab n).2.2
  refine ⟨q,?_⟩
  intro i hi
  have comp := pair_comp E a b n i
  change E.act p (E.act q i) = E.act a (E.act b i) at comp
  have cap := (E.act_strictMono a).monotone ((E.act_strictMono b).monotone hi)
  have out : E.act q i < E.crit p := by
    have ge' := le_act E p (E.act q i)
    rw [comp] at ge'
    dsimp [n] at ge
    omega
  rw [E.crit_fix p _ out] at comp
  exact comp

/-- Approximate any two words as a composite on all inputs up to B. -/
theorem approximate_comp (a b : E.A) (B : ℕ) :
    ∃ w : E.A, ∀ i≤B, E.act w i = E.act a (E.act b i) := by
  by_cases h : E.crit b < E.crit a
  · exact approximate_ordered E h B
  · let a' := E.app a b
    have ha' : E.crit a < E.crit a' := by
      change E.crit a < E.crit (E.app a b)
      rw [E.crit_app]
      exact (not_lt.mp h).trans_lt (lt_act_of_crit_le E a (not_lt.mp h))
    obtain ⟨w,hw⟩ := approximate_ordered E ha' B
    exact ⟨w,fun i hi => (hw i hi).trans (E.act_app a b i)⟩

theorem approximate_power (g : E.A) (B : ℕ) :
    ∀ n, ∃ w : E.A, ∀ i≤B, E.act w i = (E.act g)^[n+1] i
  | 0 => ⟨g,by simp⟩
  | n+1 => by
    obtain ⟨q,hq⟩ := approximate_power g B n
    obtain ⟨w,hw⟩ := approximate_comp E g q B
    refine ⟨w,fun i hi => ?_⟩
    rw [hw i hi,hq i hi]
    exact (Function.iterate_succ_apply' (E.act g) (n+1) i).symm

theorem power_fixes_below (g : E.A) {i : ℕ} (h : i<E.crit g) :
    ∀ n, (E.act g)^[n] i=i
  | 0 => rfl
  | n+1 => by rw [Function.iterate_succ_apply',power_fixes_below g h n,E.crit_fix g i h]

theorem power_on_orbit (g : E.A) (k : ℕ) :
    ∀ n, (E.act g)^[n] (kappa E g k) = kappa E g (k+n)
  | 0 => rfl
  | n+1 => by rw [Function.iterate_succ_apply',power_on_orbit g k n]; rfl

theorem approximate_power_crit {g w : E.A} {n B : ℕ} (hb : E.crit g≤B)
    (h : ∀ i≤B, E.act w i = (E.act g)^[n+1] i) : E.crit w=E.crit g := by
  apply le_antisymm
  · by_contra! lt
    have f := E.crit_fix w _ lt
    rw [h _ hb] at f
    change (E.act g)^[n+1] (kappa E g 0)=kappa E g 0 at f
    rw [power_on_orbit] at f
    exact (ne_of_gt (kappa_strictMono E g (show 0<0+(n+1) by omega))) f
  · by_contra! lt
    have move := E.crit_lt w
    rw [h _ (lt.le.trans hb),power_fixes_below E g lt] at move
    exact (lt_irrefl _ move)

theorem tail_orbit {g : E.A} (k : ℕ) :
    ∀ d, E.act (uWord E g k) (kappa E g (k+d)) = kappa E g (k+d+1) := by
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    have e : k+1+d=k+d+1 := by omega
    rw [e]
    change E.act (E.app g (uWord E g k)) (E.act g (kappa E g (k+d))) =
      kappa E g (k+d+1+1)
    rw [E.act_app,ih]
    rfl

theorem orbit_shift (g : E.A) (p j : ℕ) :
    E.act (uWord E g p) (kappa E g j) =
      kappa E g (if j<p then j else j+1) := by
  by_cases h : j<p
  · rw [if_pos h]
    exact E.crit_fix _ _ ((crit_uWord E g p).symm ▸ kappa_strictMono E g h)
  · rw [if_neg h]
    have e : p+(j-p)=j := by omega
    simpa only [e] using tail_orbit E (g:=g) p (j-p)

theorem transport_tail (g : E.A) {pre : List ℕ} (p n d : ℕ)
    (pr : ∀ j∈pre, j<p) {l : ℕ} {w : E.A}
    (row : RowActs E w ((pre++List.range' p n).map (kappa E g)) l) :
    ∃ w', RowActs E w' ((pre++List.range' (p+d) n).map (kappa E g)) l := by
  induction d with
  | zero => exact ⟨w,row⟩
  | succ d ih =>
    obtain ⟨q,hq⟩ := ih
    have q' := rowActs_app E hq (uWord E g p)
    have pref : (pre.map (kappa E g)).map (E.act (uWord E g p)) = pre.map (kappa E g) := by
      rw [List.map_map]
      exact List.map_congr_left (fun j hj => by simp [orbit_shift,pr j hj])
    have rng : ((List.range' (p+d) n).map (kappa E g)).map (E.act (uWord E g p)) =
        (List.range' (p+(d+1)) n).map (kappa E g) := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp only [List.getElem_map,List.getElem_range']
        have hh : ¬ p+d+1*j < p := by omega
        rw [orbit_shift,if_neg hh]
        congr 1
        omega
    refine ⟨E.app (uWord E g p) q,?_⟩
    rw [List.map_append,List.map_append,pref,rng] at q'
    simpa only [List.map_append] using q'

theorem reposition_row (g : E.A) (xs : List ℕ) :
    ∀ {pre : List ℕ} {p l : ℕ} {w : E.A},
      xs.Pairwise (· < ·) → (∀ j∈pre, j<p) → (∀ j∈xs, p≤j) →
      RowActs E w ((pre++List.range' p xs.length).map (kappa E g)) l →
      ∃ q, RowActs E q ((pre++xs).map (kappa E g)) l := by
  induction xs with
  | nil =>
    intro pre p l w _ _ _ row
    exact ⟨w,row⟩
  | cons a xs ih =>
    intro pre p l w order pr xsLo row
    have pa := xsLo a (by simp)
    obtain ⟨q,rq⟩ := transport_tail E g p (xs.length+1) (a-p) pr row
    have ap : p+(a-p)=a := by omega
    rw [ap,List.range'_succ] at rq
    have r' : RowActs E q (((pre++[a])++List.range' (a+1) xs.length).map (kappa E g)) l := by
      simpa [List.append_assoc] using rq
    obtain ⟨z,hz⟩ := ih (pre := pre++[a]) (p:=a+1)
      (List.pairwise_cons.mp order).2
      (by
        intro j hj
        rcases List.mem_append.mp hj with old | new
        · exact (pr j old).trans_le (by omega)
        · simp at new; omega)
      (fun j hj => (List.pairwise_cons.mp order).1 j hj) r'
    exact ⟨z,by simpa [List.append_assoc] using hz⟩

theorem canonical_row (g : E.A) {len l : ℕ} (h : 0<l) (nonempty : 0<len) :
    ∃ w, RowActs E w ((List.range' 0 len).map (kappa E g)) l := by
  let B := kappa E g len
  obtain ⟨w,hw⟩ := approximate_power E g B (l-1)
  have hl : l-1+1=l := by omega
  rw [hl] at hw
  have cr := approximate_power_crit E (g:=g) (n:=l-1)
    (kappa_strictMono E g |>.monotone (Nat.zero_le len)) (by simpa only [hl] using hw)
  refine ⟨w,⟨by simp [nonempty],?_⟩,?_⟩
  · rw [List.getElem_map,List.getElem_range']
    change E.crit w = E.crit g
    exact cr
  · intro i hi
    simp only [List.length_map,List.length_range'] at hi
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
    rw [hw _ ((kappa_strictMono E g).monotone (by omega)),power_on_orbit]

theorem realized_subsequence (g : E.A) {xs : List ℕ} {l : ℕ}
    (lpos : 0<l) (nz : 0<xs.length) (ord : xs.Pairwise (· < ·)) :
    ∃ w, RowActs E w (xs.map (kappa E g)) l := by
  obtain ⟨q,h⟩ := canonical_row E g lpos nz
  exact reposition_row E g xs (pre := []) (p:=0) ord (by simp) (by simp) h

def sourceIndex (m j : ℕ) : ℕ := if j<2 then j else m+j-1

def chart (g : E.A) (m j : ℕ) : ℕ := kappa E g (sourceIndex m j)

theorem sourceIndex_mono {m : ℕ} (h : 0<m) : StrictMono (sourceIndex m) := by
  intro x y xy
  change x<y at xy
  unfold sourceIndex
  split_ifs <;> omega

theorem source_lined (g : E.A) {m : ℕ} (hm : 0<m) :
    LinedC E (chart E g m 0) m (chart E g m 1) (chart E g m 2) := by
  have e : m+2-1=m+1 := by omega
  simpa [chart,sourceIndex,e] using kappa_lined E g m

theorem rows_of_member {θ : ℕ → ℕ} {P : Raw.Pat}
    (each : ∀ r∈P, ∃ w : E.A, RowActs E w (r.1.map θ) r.2) :
    ∃ ws, Rows E θ P ws := by
  induction P with
  | nil => exact ⟨[],.nil⟩
  | cons a P ih =>
    obtain ⟨w,hw⟩ := each a (by simp)
    obtain ⟨ws,hs⟩ := ih (fun r hr=>each r (by simp [hr]))
    exact ⟨w::ws,.cons hw hs⟩

/-- Each valid tape gets one coherent chart and all its row words together
with the required positive finite lining. The chart depends on the input. -/
theorem realize_valid (g : E.A) {P : Raw.Pat} (v : Valid P) {m : ℕ} (hm : 0<m) :
    ∃ ws, Rows E (chart E g m) P ws ∧ StrictMono (chart E g m) ∧
      LinedC E (chart E g m 0) m (chart E g m 1) (chart E g m 2) ∧
      chart E g m (P.length+1)=kappa E g (m+P.length) := by
  have h : ∀ r∈P,∃ w : E.A, RowActs E w (r.1.map (chart E g m)) r.2 := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have row := v.rows i hi
    obtain ⟨w,hw⟩ := realized_subsequence E g (xs := P[i].1.map (sourceIndex m)) row.step_pos
      (by simp; have := row.nontrivial; omega)
      (List.pairwise_map.mpr (row.increasing.imp fun h => sourceIndex_mono hm h))
    refine ⟨w,?_⟩
    change RowActs E w (P[i].1.map (fun x => kappa E g (sourceIndex m x))) P[i].2
    simpa only [List.map_map,Function.comp_def] using hw
  obtain ⟨ws,H⟩ := rows_of_member E h
  have len := v.base_len
  refine ⟨ws,H,(kappa_strictMono E g).comp (sourceIndex_mono hm),source_lined E g hm,?_⟩
  have e : m+(P.length+1)-1=m+P.length := by omega
  simp [chart,sourceIndex,show ¬ P.length+1<2 by omega,e]

end LogicUnity.CrossRepo.AppSourceSupply

#print axioms LogicUnity.CrossRepo.AppSourceSupply.approximate_comp
#print axioms LogicUnity.CrossRepo.AppSourceSupply.approximate_power_crit

#print axioms LogicUnity.CrossRepo.AppSourceSupply.orbit_shift
#print axioms LogicUnity.CrossRepo.AppSourceSupply.realized_subsequence

#print axioms LogicUnity.CrossRepo.AppSourceSupply.realize_valid
