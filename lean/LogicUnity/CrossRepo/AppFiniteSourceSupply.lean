import LogicUnity.CrossRepo.AppFiniteCriticalAction
import LogicUnity.CrossRepo.AppSourceSupply

namespace LogicUnity.CrossRepo.AppFiniteSourceSupply

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction

theorem top_identity {N : ℕ} {a : LTerm} (h : sigN N a = N) {i : ℕ} (hi : i ≤ N) :
    actN N a i = i := by
  rcases hi.lt_or_eq with lt|rfl
  · exact actN_fix (h.symm ▸ lt)
  · exact actN_cap i a

theorem moves_active {N i : ℕ} {a : LTerm} (h : sigN N a ≤ i) (hi : i < N) :
    i < actN N a i := by
  induction h with
  | refl => exact actN_moves hi
  | @step m h ih =>
    have hp := ih ((Nat.lt_succ_self _).trans hi)
    by_cases sat : actN N a m = N
    · have cap := actN_mono N a (Nat.le_succ m)
      rw [sat] at cap
      exact hi.trans_le cap
    · have active := lt_of_le_of_ne (sigN_le N _) sat
      have step := step_strict_before_cap active
      change m+1 < actN N a (m+1)
      omega

/-- The Dougherty–Jech alternating pair, made entirely of actual
application words. -/
def alternating (a b : LTerm) : ℕ → LTerm × LTerm
  | 0 => (a,b)
  | n+1 =>
    let (p,q) := alternating a b n
    let r := LTerm.dot p q
    (LTerm.dot r p,r)

theorem alternating_composite (N : ℕ) (a b : LTerm) (n i : ℕ) :
    actN N (alternating a b n).1 (actN N (alternating a b n).2 i) =
      actN N a (actN N b i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change actN N (.dot (.dot (alternating a b n).1 (alternating a b n).2) (alternating a b n).1)
      (actN N (.dot (alternating a b n).1 (alternating a b n).2) i) = _
    rw [actN_app,actN_app,ih]

theorem alternating_growth {N : ℕ} {a b : LTerm} (h : sigN N b < sigN N a) :
    ∀ n, sigN N (alternating a b n).2 = sigN N b ∧
      sigN N b < sigN N (alternating a b n).1 ∧ min n N ≤ sigN N (alternating a b n).1 := by
  intro n
  induction n with
  | zero => exact ⟨rfl,h,by simp⟩
  | succ n ih =>
    let p := (alternating a b n).1
    let q := (alternating a b n).2
    let r := LTerm.dot p q
    obtain ⟨hQ,hP,hBound⟩ := ih
    change sigN N q = _ at hQ
    change sigN N b < sigN N p at hP
    change min n N ≤ sigN N p at hBound
    have hR : sigN N r = sigN N b := by
      change sigN N (.dot p q) = _
      rw [sigN_app,hQ,actN_fix hP]
    change sigN N r = _ ∧ _ < sigN N (.dot r p) ∧ _ ≤ sigN N (.dot r p)
    rw [show sigN N (.dot r p) = actN N r (sigN N p) from sigN_app N r p]
    refine ⟨hR,?_⟩
    by_cases htop : sigN N p = N
    · rw [htop,actN_cap]
      exact ⟨by omega,min_le_right ..⟩
    · have strict := moves_active (a:=r) (hR.symm ▸ hP.le) (lt_of_le_of_ne (sigN_le N p) htop)
      refine ⟨hP.trans strict,?_⟩
      apply min_le_iff.2
      have nb : n ≤ sigN N p := by
        rcases (min_le_iff.1 hBound) with h₁|h₁
        · exact h₁
        · exact (htop ((sigN_le N p).antisymm h₁)).elim
      exact Or.inl ((Nat.succ_le_of_lt (nb.trans_lt strict)))

/-- A clipped action composite is an exact action of a single word,
on the entire observable carrier. No limit algebra or Total F. -/
theorem exact_composite_ordered {N : ℕ} {a b : LTerm} (h : sigN N b < sigN N a) :
    ∃ w : LTerm, ∀ i ≤ N, actN N w i = actN N a (actN N b i) := by
  obtain ⟨_,_,ge⟩ := alternating_growth h N
  have ep : sigN N (alternating a b N).1 = N :=
    (sigN_le N _).antisymm (by simpa using ge)
  refine ⟨(alternating a b N).2,fun i _ => ?_⟩
  rw [←alternating_composite N a b N i]
  exact (top_identity ep (sigN_le N _)).symm

theorem exact_composite (N : ℕ) (a b : LTerm) :
    ∃ w : LTerm, ∀ i ≤ N, actN N w i = actN N a (actN N b i) := by
  by_cases ha : sigN N a = N
  · exact ⟨b,fun i _ => (top_identity ha (sigN_le N _)).symm⟩
  · by_cases h : sigN N b < sigN N a
    · exact exact_composite_ordered h
    · have h' : sigN N a < sigN N (.dot a b) := by
        rw [sigN_app]
        by_cases hb : sigN N b = N
        · rw [hb,actN_cap]; exact lt_of_le_of_ne (sigN_le N _) ha
        · exact (not_lt.1 h).trans_lt
            (moves_active (not_lt.1 h) (lt_of_le_of_ne (sigN_le N _) hb))
      obtain ⟨w,hw⟩ := exact_composite_ordered h'
      exact ⟨w,fun i hi => (hw i hi).trans (actN_app N a b i)⟩

abbrev rail (N i : ℕ) := sigN N (uL i)

theorem rail_power (N i n : ℕ) : (actN N LTerm.gen)^[n] (rail N i) = rail N (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; exact (uL_finite_succ N _).symm

theorem exact_power (N : ℕ) (a : LTerm) : ∀ n, ∃ w : LTerm,
    ∀ i ≤ N, actN N w i = (actN N a)^[n+1] i
  | 0 => ⟨a,by simp⟩
  | n+1 => by
    obtain ⟨v,hv⟩ := exact_power N a n
    obtain ⟨w,hw⟩ := exact_composite N a v
    exact ⟨w,fun i hi => by rw [hw i hi,hv i hi]; exact (Function.iterate_succ_apply' _ _ _).symm⟩

theorem tail_rail (N p : ℕ) : ∀ d,
    actN N (uL p) (rail N (p+d)) = rail N (p+d+1) := by
  induction p with
  | zero => intro d; exact (uL_finite_succ N _).symm
  | succ p ih =>
    intro d
    rw [show p+1+d = p+d+1 by omega]
    change actN N (.dot LTerm.gen (uL p)) (rail N (p+d+1)) = _
    change actN N (.dot LTerm.gen (uL p)) (sigN N (uL (p+d+1))) = sigN N (uL (p+d+1+1))
    rw [uL_finite_succ,actN_app,ih,←uL_finite_succ]

theorem shift_rail {N L : ℕ} (h : evalL N (uL L) ≠ 2^N) {p j : ℕ} (pL : p ≤ L) :
    actN N (uL p) (rail N j) = rail N (if j < p then j else j+1) := by
  by_cases lt : j < p
  · rw [if_pos lt]
    exact actN_fix ((finite_generator_rail h).2 _ _ lt pL)
  · rw [if_neg lt]
    have eq : p+(j-p) = j := Nat.add_sub_of_le (not_lt.1 lt)
    simpa only [eq] using tail_rail N p (j-p)

def Row (N : ℕ) (w : LTerm) (xs : List ℕ) (step : ℕ) : Prop :=
  (∃ h : 0 < xs.length, sigN N w = xs[0]) ∧
    ∀ i (h : i+step < xs.length), actN N w (xs[i]'(by omega)) = xs[i+step]

theorem Row.transport {N : ℕ} {w : LTerm} {xs : List ℕ} {l : ℕ}
    (row : Row N w xs l) (g : LTerm) :
    Row N (.dot g w) (xs.map (actN N g)) l := by
  obtain ⟨⟨h0,hc⟩,walk⟩ := row
  refine ⟨⟨by simpa using h0,?_⟩,?_⟩
  · simp [sigN_app,hc]
  · intro i hi
    simp only [List.getElem_map]
    rw [actN_app,walk i (by simpa using hi)]

theorem contiguous {N L n l : ℕ} (h : evalL N (uL L) ≠ 2^N)
    (nz : 0<n) (lp : 0<l) (lL : l ≤ L) :
    ∃ w, Row N w ((List.range' 0 n).map (rail N)) l := by
  obtain ⟨w,hw⟩ := exact_power N LTerm.gen (l-1)
  have le : l-1+1=l := by omega
  rw [le] at hw
  have act (i : ℕ) : actN N w (rail N i) = rail N (i+l) := by
    rw [hw _ (sigN_le N _),rail_power]
  have crit : sigN N w = rail N 0 := by
    have lt := (finite_generator_rail h).2 0 l lp lL
    have same := act 0
    rw [Nat.zero_add] at same
    apply le_antisymm
    · apply le_of_not_gt
      intro gt
      exact lt.ne' (same.symm.trans (actN_fix gt))
    · apply le_of_not_gt
      intro gt
      have nzN : sigN N w < N := gt.trans_le (sigN_le N _)
      have mov := actN_moves (a := w) nzN
      have fixg (s : ℕ) : (actN N LTerm.gen)^[s] (sigN N w) = sigN N w := by
        induction s with
        | zero => rfl
        | succ s ih => rw [Function.iterate_succ_apply',ih,actN_fix (a:=LTerm.gen) gt]
      rw [hw _ (sigN_le N _),fixg] at mov
      exact (lt_irrefl _) mov
  refine ⟨w,⟨by simpa using nz,?_⟩,?_⟩
  · simp [crit]
  · intro i hi
    simpa using act i

theorem move_tail {N L : ℕ} (h : evalL N (uL L) ≠ 2^N) {pre : List ℕ} (p n d : ℕ)
    (pL : p ≤ L) (pr : ∀ j∈pre, j<p) {l : ℕ} {w : LTerm}
    (row : Row N w ((pre++List.range' p n).map (rail N)) l) :
    ∃ w', Row N w' ((pre++List.range' (p+d) n).map (rail N)) l := by
  induction d with
  | zero => exact ⟨w,row⟩
  | succ d ih =>
    obtain ⟨q,hq⟩ := ih
    have q' := hq.transport (uL p)
    have pref : (pre.map (rail N)).map (actN N (uL p)) = pre.map (rail N) := by
      rw [List.map_map]
      exact List.map_congr_left (fun j hj => by simp [shift_rail h pL,pr j hj])
    have rng : ((List.range' (p+d) n).map (rail N)).map (actN N (uL p)) =
        (List.range' (p+(d+1)) n).map (rail N) := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp only [List.getElem_map,List.getElem_range']
        have hh : ¬ p+d+1*j < p := by omega
        rw [shift_rail h pL,if_neg hh]
        congr 1
        omega
    refine ⟨.dot (uL p) q,?_⟩
    rw [List.map_append,List.map_append,pref,rng] at q'
    simpa only [List.map_append] using q'

theorem reposition {N L : ℕ} (h : evalL N (uL L) ≠ 2^N) (xs : List ℕ) :
    ∀ {pre : List ℕ} {p l : ℕ} {w : LTerm}, xs.Pairwise (· < ·) →
      (∀ j∈pre, j<p) → (∀ j∈xs, p≤j ∧ j≤L) →
      Row N w ((pre++List.range' p xs.length).map (rail N)) l →
      ∃ q, Row N q ((pre++xs).map (rail N)) l := by
  induction xs with
  | nil =>
    intro pre p l w _ _ _ row
    exact ⟨w,row⟩
  | cons a xs ih =>
    intro pre p l w order pr xsLo row
    obtain ⟨pa,aL⟩ := xsLo a (by simp)
    obtain ⟨q,rq⟩ := move_tail h p (xs.length+1) (a-p) (pa.trans aL) pr row
    have ap : p+(a-p)=a := by omega
    rw [ap,List.range'_succ] at rq
    have r' : Row N q (((pre++[a])++List.range' (a+1) xs.length).map (rail N)) l := by
      simpa [List.append_assoc] using rq
    have hxx := List.pairwise_cons.mp order
    obtain ⟨z,hz⟩ := ih (pre := pre++[a]) (p:=a+1) hxx.2
      (by
        intro j hj
        rcases List.mem_append.mp hj with old | new
        · exact (pr j old).trans_le (by omega)
        · simp at new; omega)
      (fun j hj => ⟨hxx.1 j hj,(xsLo j (by simp [hj])).2⟩) r'
    exact ⟨z,by simpa [List.append_assoc] using hz⟩

theorem realize_indices {N L l : ℕ} (h : evalL N (uL L) ≠ 2^N)
    (xs : List ℕ) (hMax : ∀ j∈xs, j ≤ L) 
    (lp : 0<l) (lL : l ≤ L) (nz : 0<xs.length) (ord : xs.Pairwise (· < ·)) :
    ∃ w, Row N w (xs.map (rail N)) l := by
  obtain ⟨w,row⟩ := contiguous h nz lp lL
  exact reposition h xs (pre:=[]) (p:=0) ord (by simp) (fun j hj => ⟨Nat.zero_le _,hMax j hj⟩) row

open LogicUnity.TrackA.Raw RawBLPWellFormed

def wit : ℕ → LTerm
  | 0 => LTerm.gen
  | n+1 => .dot (uL 1) (wit n)

theorem wit_spec {N L : ℕ} (h : evalL N (uL L) ≠ 2^N) (one : 1 ≤ L) :
    ∀ n, sigN N (wit n) = rail N 0 ∧
      actN N (wit n) (rail N 0) = rail N (n+1) ∧
      actN N (wit n) (rail N (n+1)) = rail N (n+2) := by
  have fix : actN N (uL 1) (rail N 0) = rail N 0 := by
    simpa using shift_rail h (p:=1) (j:=0) one
  have tail (i : ℕ) (hi : 1 ≤ i) : actN N (uL 1) (rail N i) = rail N (i+1) := by
    simpa [not_lt.2 hi] using shift_rail h (p:=1) (j:=i) one
  intro n
  induction n with
  | zero => exact ⟨rfl,(uL_finite_succ N 0).symm,(uL_finite_succ N 1).symm⟩
  | succ n ih =>
    obtain ⟨hc,h₁,h₂⟩ := ih
    refine ⟨by rw [wit,sigN_app,hc,fix],?_,?_⟩
    · rw [wit,←fix,actN_app,h₁,tail _ (by omega)]
    · rw [wit,←tail (n+1) (by omega),actN_app,h₂,tail _ (by omega)]

def Lined (N c : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,x,y => c<x ∧ x=y
  | m+1,x,y => ∃ t, Lined N c m x t ∧
      ∃ w, sigN N w = c ∧ actN N w c = t ∧ actN N w t = y

theorem finite_lined {N L : ℕ} (h : evalL N (uL L) ≠ 2^N) (one : 1 ≤ L) :
    ∀ m, Lined N (rail N 0) m (rail N 1) (rail N (m+1))
  | 0 => ⟨(finite_generator_rail h).2 0 1 (by decide) one,rfl⟩
  | m+1 => ⟨rail N (m+1),finite_lined h one m,wit m,wit_spec h one m⟩

theorem row_address {i : ℕ} {r : Raw.Row × ℕ} (h : RowAt i r) {j : ℕ} (hj : j∈r.1) :
    j ≤ i+1 := by
  obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp hj
  have hn' : r.1.length-1 < r.1.length := by have := h.nontrivial; omega
  have last := h.next
  unfold fromEnd at last
  rw [List.getD_eq_getElem _ _ hn'] at last
  have ord := List.pairwise_iff_getElem.mp h.increasing
  rcases lt_or_eq_of_le (show n ≤ r.1.length-1 by omega) with lt|same
  · exact (eq ▸ (ord n _ hn hn' lt)).le.trans last.le
  · subst n
    exact (eq.symm.trans last).le

theorem length_le_of_bounded {s : List ℕ} {L : ℕ}
    (h : s.Pairwise (·<·)) (ub : ∀ i∈s,i≤L) : s.length ≤ L+1 := by
  let f (i : Fin s.length) : Fin (L+1) := ⟨s[i],Nat.lt_succ_of_le (ub _ (List.getElem_mem _))⟩
  have hf : StrictMono f := fun i j lt =>
    List.pairwise_iff_getElem.mp h i.val j.val i.isLt j.isLt lt
  exact (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective)

theorem source_chart {P : Pat} (v : Valid P) {m N : ℕ} (hm : 0<m)
    (sep : evalL N (uL (m+P.length)) ≠ 2^N) :
    let theta := fun j => rail N (AppSourceSupply.sourceIndex m j)
    (∀ i j, i < j → j ≤ P.length+1 → theta i < theta j) ∧
    (∀ j ≤ P.length+1, theta j < N) ∧
    (∀ r ∈ P, ∃ w, Row N w (r.1.map theta) r.2) ∧
    Lined N (theta 0) m (theta 1) (theta 2) ∧
    theta (P.length+1) = rail N (m+P.length) := by
  let L := m+P.length
  let ix := AppSourceSupply.sourceIndex m
  have hmono := AppSourceSupply.sourceIndex_mono hm
  have len := v.base_len
  have top : ix (P.length+1) = L := by
    simp [ix,L,AppSourceSupply.sourceIndex,show ¬ P.length+1<2 by omega]
  have hi (j) (hj : j ≤ P.length+1) : ix j ≤ L := top ▸ hmono.monotone hj
  have hrail := finite_generator_rail sep
  refine ⟨fun i j ij jL => hrail.2 _ _ (hmono ij) (hi j jL),
    fun j jL => hrail.1 _ (hi j jL),?_,?_,congrArg (rail N) top⟩
  · intro r hr
    obtain ⟨i,hiP,rfl⟩ := List.mem_iff_getElem.mp hr
    have row := v.rows i hiP
    let xs := P[i].1.map ix
    have ub : ∀ j∈xs,j≤L := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.1 hj
      exact hi _ ((row_address row hk).trans (by omega))
    have ord : xs.Pairwise (· < ·) := List.pairwise_map.mpr (row.increasing.imp fun h => hmono h)
    have lL : P[i].2 ≤ L := by
      have hs := row.step_fits
      have hl := length_le_of_bounded ord ub
      simp only [xs,List.length_map] at hl
      omega
    have nz : 0<xs.length := by
      have := row.nontrivial
      simp only [xs,List.length_map]
      omega
    obtain ⟨w,hw⟩ := realize_indices sep xs ub row.step_pos lL nz ord
    exact ⟨w,by simpa [xs,List.map_map,Function.comp_def] using hw⟩
  · have one : 1≤L := by omega
    have e : m+2-1=m+1 := by omega
    simpa [AppSourceSupply.sourceIndex,e] using finite_lined sep one m

end LogicUnity.CrossRepo.AppFiniteSourceSupply

#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.alternating_growth
#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.exact_composite
#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.tail_rail
#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.realize_indices
#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.wit_spec
#print axioms LogicUnity.CrossRepo.AppFiniteSourceSupply.source_chart

