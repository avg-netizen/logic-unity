import LogicUnity.CrossRepo.DotCompilerFiniteEpsAtoms
import LogicUnity.CrossRepo.DotCompilerRowTwoEpsilon

/-! Compile the finite Pat L diagrams directly. A proper row-two edge
out of the first point together with the spanning row-one edge forces
an epsilon index. This makes the known Pat index bracket exact. -/
namespace LogicUnity.CrossRepo.DotCompilerEpsCnfIndex

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnCodedMinima RnCanonicalValueLimit RnKappaIndex
open RnSerialCalibration RnKappaRecursion RnCarlsonRecurrence RnSigmaOmegaOmega
open UnitNotationCompilerPowOmega DotCompilerSerialAll
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private theorem value_spec {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← codeValue_eq_canonical hR hc]
  exact codeValue_valueIs hR hc

theorem side_edge_epsilon {c k : ℕ} (hc : pattern 2 c) (hk : k < size c) (hp : 0 < k)
    (he : rel c 2 0 k) (hspan : rel c 1 0 (size c-1)) :
    (ω : O)^valueIndex (asValue c hc) = valueIndex (asValue c hc) := by
  let α := valueIndex (asValue c hc)
  let H := canonicalValue 2 c
  let κ := kappaVal rows α
  have ai : α < canonicalAnswer 2 := valueIndex_lt_answer _
  have eH : lhVal α = H := lhVal_valueIndex _
  have km : Min1 (rows 1) κ := (kappaVal_spec hR ai).1
  obtain ⟨⟨f,hf,ht⟩,hmin⟩ := value_spec hc
  let z : Fin (size c) := ⟨0,hc.1⟩
  let j : Fin (size c) := ⟨size c-1,by omega⟩
  have jt : f j = H := by
    apply le_antisymm (ht.2 ⟨j,rfl⟩)
    obtain ⟨i,hi⟩ := ht.1
    rw [←hi]
    exact hf.1.monotone (show i.val ≤ j.val by change i.val ≤ size c-1; have := i.isLt; omega)
  let t : Fin (size c) := ⟨k,hk⟩
  have zt : f z < f t := hf.1 (show z < t from hp)
  have zj : f z < H := zt.trans_le (ht.2 ⟨t,rfl⟩)
  have e2 : rows 2 (f z) (f t) := hf.2 2 le_rfl z t he
  have e1 : rows 1 (f z) H := jt ▸ hf.2 1 (by decide) z j hspan
  have kRoot : κ = root (rows 1) H := (kappaVal_eq_root_lhVal rows ai).trans (congrArg _ eH)
  have f0 : κ < f z := by
    have h : κ ≤ f z := kRoot ▸ root_le_of e1
    refine lt_of_le_of_ne h ?_
    intro eq
    exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide) km
      (eq.symm ▸ zt) (eq.symm ▸ e2)
  have l (i : Fin (size c)) : κ < f i := f0.trans_le (hf.1.monotone (Nat.zero_le _))
  have ap : 0 < α := by
    by_contra! no
    have az := le_antisymm no (zero_le (a:=α))
    have H0 : H=0 := eH.symm.trans (az ▸ lhVal_zero)
    have zz : f z < 0 := H0 ▸ zj
    exact not_lt_zero zz
  by_contra bad
  change (ω : O)^α ≠ α at bad
  obtain ⟨γ,β,az,bα⟩ := exists_add_opow_last α ap
  have ltβα : β < α := by
    have le := (right_le_opow β one_lt_omega0).trans bα
    refine lt_of_le_of_ne le ?_
    intro eq
    rw [eq] at bα
    exact bad (le_antisymm bα (right_le_opow _ one_lt_omega0))
  have hH : H = κ + lhVal β := by
    have eq := lhVal_add_opow hR (az ▸ ai)
    rw [←az] at eq
    exact eH.symm.trans eq
  let v (i : Fin (size c)) := f i - κ
  have sum (i : Fin (size c)) : κ + v i = f i := Ordinal.add_sub_cancel_of_le (l i).le
  have pv (i : Fin (size c)) : 0 < v i := by
    by_contra! no
    have zz := le_antisymm no (zero_le (a:=v i))
    exact (l i).not_ge (by rw [←sum i,zz,add_zero])
  have sm : StrictMono v := by
    intro i j he
    apply (add_lt_add_iff_left κ).1
    rw [sum,sum]
    exact hf.1 he
  have vc : covers rows 2 c v := by
    refine ⟨sm,?_⟩
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact sm.monotone (show i ≤ j from e)
    have edge := hf.2 k hk i j e
    have ij := presented_row_le hR hk edge
    rw [←sum i,←sum j] at edge ij
    have mono := (add_le_add_iff_left κ).1 ij
    have iso := min1_shift_iff hR km (pv i) mono
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · exact iso.1.1 edge
    · exact iso.2.1 edge
  have vt : v j = lhVal β := by
    apply (add_right_inj κ).1
    rw [sum,jt,hH]
  have vtop : IsGreatest (Set.range v) (lhVal β) := by
    refine ⟨⟨j,vt⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [←vt]
    exact sm.monotone (show i.val ≤ j.val by change i.val ≤ size c-1; have := i.isLt; omega)
  have lB := hmin ⟨v,vc,vtop⟩
  exact (lhVal_strictMono ltβα ai).not_ge (eH.trans_le lB)

def layer (c m : ℕ) : ℕ :=
  encodeMatrix 2 (size c+m+2) (fun k i j =>
    decide (i=j ∨ (i=0 ∧ (k=1 ∨ j=size c+1))) ||
      (decide (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c) && rawRowBit c k (i-1) (j-1)))

theorem layer_size (c m : ℕ) : size (layer c m) = size c+m+2 := size_encodeMatrix _ _ _

theorem layer_rel {c m k i j : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c+m+2) (hj : j < size c+m+2) :
    rel (layer c m) k i j ↔ i=j ∨ (i=0 ∧ (k=1 ∨ j=size c+1)) ∨
      (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c k (i-1) (j-1)) := by
  rw [layer,rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,rawRowBit_spec _ _ _ _ (by omega : k ≠ 0)]
  tauto

private theorem layer_order {c m k i j : ℕ} (hc : pattern 2 c) (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c+m+2) (hj : j < size c+m+2) (h : rel (layer c m) k i j) : i ≤ j := by
  rcases (layer_rel hp hk hi hj).1 h with rfl | ⟨rfl,_⟩ | ⟨ip,it,jp,jt,e⟩
  · exact le_rfl
  · exact Nat.zero_le _
  · have := pattern_rel_le hc k hk (by omega : i-1 < size c) (by omega : j-1<size c) e
    omega

theorem layer_pattern {c : ℕ} (hc : pattern 2 c) (m : ℕ) : pattern 2 (layer c m) := by
  refine ⟨by rw [layer_size]; omega,?_⟩
  intro k hk x hx y hy z hz
  rw [layer_size] at hx hy hz
  have kp : 1 ≤ k+1 := by omega
  have kl : k+1 ≤ 2 := by omega
  have lo {a b : ℕ} (ha : a<size c+m+2) (hb : b<size c+m+2)
      (h : rel (layer c m) k a b) : a ≤ b := by
    by_cases k0 : k=0
    · simpa only [k0,rel,if_true] using h
    · exact layer_order hc (by omega) (by omega) ha hb h
  have unroll {a b : ℕ} (ha : a<size c+m+2) (hb : b<size c+m+2)
      (ap : 0<a) (atop : a≤size c) (bp : 0<b) (btop : b≤size c)
      (h : rel (layer c m) k a b) : rel c k (a-1) (b-1) := by
    by_cases k0 : k=0
    · have e := lo ha hb h
      simpa only [k0,rel,if_true] using Nat.sub_le_sub_right e 1
    · rcases (layer_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) ha hb).1 h with rfl | ⟨rfl,_⟩ | ⟨_,_,_,_,e⟩
      · have ee := (hc.2 (k-1) (by omega) (a-1) (by omega) (a-1) (by omega) (a-1) (by omega)).1
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ee
      · omega
      · exact e
  refine ⟨(layer_rel kp kl hx hx).2 (Or.inl rfl),?_ ,?_ ,?_⟩
  · intro r
    by_cases h0 : k=0
    · simpa only [h0,rel,if_true] using layer_order hc kp kl hx hy r
    · rcases (layer_rel kp kl hx hy).1 r with rfl | ⟨rfl,h⟩ | ⟨xp,xt,yp,yt,h⟩
      · exact (layer_rel (by omega) (by omega) hx hx).2 (Or.inl rfl)
      · exact (layer_rel (by omega) (by omega) hx hy).2 (Or.inr (Or.inl ⟨rfl,Or.inl (by omega)⟩))
      · exact (layer_rel (by omega) (by omega) hx hy).2 (Or.inr (Or.inr
          ⟨xp,xt,yp,yt,(hc.2 k hk (x-1) (by omega) (y-1) (by omega) (y-1) (by omega)).2.1 h⟩))
  · intro h h'
    rcases (layer_rel kp kl hx hy).1 h with rfl | ⟨rfl,a⟩ | ⟨xp,xt,yp,yt,r⟩
    · exact h'
    · rcases a with k1 | ye
      · exact (layer_rel kp kl hx hz).2 (Or.inr (Or.inl ⟨rfl,Or.inl k1⟩))
      · rcases (layer_rel kp kl hy hz).1 h' with rfl | ⟨e,_⟩ | ⟨_,yt,_,_,_⟩
        · exact h
        · omega
        · omega
    · rcases (layer_rel kp kl hy hz).1 h' with rfl | ⟨e,_⟩ | ⟨_,_,zp,zt,t⟩
      · exact h
      · omega
      · exact (layer_rel kp kl hx hz).2 (Or.inr (Or.inr
          ⟨xp,xt,zp,zt,(hc.2 k hk (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.1 r t⟩))
  · intro a b h
    have xy := lo hx hy a
    have yz := lo hy hz b
    rcases (layer_rel kp kl hx hz).1 h with e | ⟨x0,hh⟩ | ⟨xp,xt,zp,zt,r⟩
    · have eq : x=y := by omega
      subst y
      exact (layer_rel kp kl hx hx).2 (Or.inl rfl)
    · rcases hh with k1 | ze
      · exact (layer_rel kp kl hx hy).2 (Or.inr (Or.inl ⟨x0,Or.inl k1⟩))
      · by_cases k0 : k=0
        · exact (layer_rel kp kl hx hy).2 (Or.inr (Or.inl ⟨x0,Or.inl (by omega)⟩))
        · rcases (layer_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hy hz).1 b with yz | ⟨y0,_⟩ | ⟨_,_,_,zt,_⟩
          · exact (layer_rel kp kl hx hy).2 (Or.inr (Or.inl ⟨x0,Or.inr (yz.trans ze)⟩))
          · exact (layer_rel kp kl hx hy).2 (Or.inl (x0.trans y0.symm))
          · omega
    · have yp : 0 < y := xp.trans_le xy
      have yt : y ≤ size c := yz.trans zt
      exact (layer_rel kp kl hx hy).2 (Or.inr (Or.inr ⟨xp,xt,yp,yt,
        (hc.2 k hk (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.2
          (unroll hx hy xp xt yp yt a) (unroll hy hz yp yt zp zt b) r⟩))

def layerFirst (c m : ℕ) : Fin (size (layer c m)) := ⟨0,by rw [layer_size];omega⟩
def layerPairEnd (c m : ℕ) : Fin (size (layer c m)) := ⟨size c+1,by rw [layer_size];omega⟩
def layerLast (c m : ℕ) : Fin (size (layer c m)) := ⟨size c+m+1,by rw [layer_size];omega⟩
def intoLayer (c m : ℕ) (i : Fin (size c)) : Fin (size (layer c m)) :=
  ⟨i.val+1,by have h := i.isLt; rw [layer_size];omega⟩

theorem layer_span (c m : ℕ) :
    rel (layer c m) 1 (layerFirst c m) (layerLast c m) :=
  (layer_rel (by decide) (by decide) (by omega : 0 < size c+m+2)
    (by omega : size c+m+1 < size c+m+2)).2 (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))

theorem layer_pair (c m : ℕ) :
    rel (layer c m) 2 (layerFirst c m) (layerPairEnd c m) :=
  (layer_rel (by decide) le_rfl (by omega : 0 < size c+m+2)
    (by omega : size c+1 < size c+m+2)).2 (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩))

private theorem layer_inner_cover {c m : ℕ} {f : Fin (size (layer c m)) → O}
    (hf : covers rows 2 (layer c m) f) : covers rows 2 c (f ∘ intoLayer c m) := by
  refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
  intro k hk i j r
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from r) 1)
  · have hi := i.isLt
    have hj := j.isLt
    exact hf.2 k hk (intoLayer c m i) (intoLayer c m j)
      ((layer_rel hp hk (by omega : i.val+1 < size c+m+2) (by omega : j.val+1 < size c+m+2)).2
        (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by simpa only [Nat.add_sub_cancel] using r⟩)))

private theorem layer_gap {c m : ℕ} {f : Fin (size (layer c m)) → O}
    (hf : covers rows 2 (layer c m) f) : f (layerPairEnd c m)+(m : O) ≤ f (layerLast c m) := by
  let q (n : ℕ) (h : n ≤ m) : Fin (size (layer c m)) := ⟨size c+1+n,by rw [layer_size];omega⟩
  have g : ∀ n (h:n≤m), f (layerPairEnd c m)+(n : O) ≤ f (q n h) := by
    intro n
    induction n with
    | zero => intro h; simp [q,layerPairEnd]
    | succ n ih =>
      intro h
      have h' : n ≤ m := by omega
      have lt : q n h' < q (n+1) h := by change size c+1+n < size c+1+(n+1);omega
      exact (show f (layerPairEnd c m)+((n+1 : ℕ):O) ≤ f (q (n+1) h) by
        rw [Nat.cast_add,Nat.cast_one,←add_assoc]
        exact Order.add_one_le_of_lt ((ih h').trans_lt (hf.1 lt)))
  have eq : q m le_rfl = layerLast c m := Fin.ext (by change size c+1+m=size c+m+1;omega)
  exact eq ▸ g m le_rfl

private theorem layer_cover {c m : ℕ} {a b e : O} {g : Fin (size c) → O}
    (hg : covers rows 2 c g) (ha : ∀ i, a < g i) (hb : ∀ i, g i < b)
    (ab : a < b) (r : rows 2 a b) (re : rows 1 a e) (room : b+(m : O) ≤ e) :
    ∃ f : Fin (size (layer c m)) → O, covers rows 2 (layer c m) f ∧
      f (layerFirst c m)=a ∧ f (layerLast c m)≤e := by
  let f (i : Fin (size (layer c m))) : O :=
    if z : i.val=0 then a else if h : i.val≤size c then
      g ⟨i.val-1, by omega⟩ else b+((i.val-(size c+1) : ℕ):O)
  have f0 : f (layerFirst c m) = a := rfl
  have fn : f (layerLast c m) = b+(m : O) := by
    have h0 : size c+m+1 ≠ 0 := by omega
    have hs : ¬ size c+m+1≤size c := by omega
    have hsub : size c+m+1-(size c+1)=m := by omega
    simp only [f,layerLast,dif_neg h0,dif_neg hs,hsub]
  have mono : StrictMono f := by
    intro i j hh
    have ij : i.val<j.val := hh
    have j0 : j.val≠0 := by omega
    by_cases i0 : i.val=0
    · by_cases js : j.val≤size c
      · simpa only [f,dif_pos i0,dif_neg j0,dif_pos js] using ha ⟨j.val-1,by omega⟩
      · simpa only [f,dif_pos i0,dif_neg j0,dif_neg js] using ab.trans_le
          (show b≤b+((j.val-(size c+1) : ℕ):O) from le_self_add)
    · by_cases is : i.val≤size c
      · by_cases js : j.val≤size c
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
          exact hg.1 (show i.val-1 < j.val-1 by omega)
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_neg js]
          exact (hb _).trans_le le_self_add
      · have js : ¬ j.val≤size c := by omega
        simp only [f,dif_neg i0,dif_neg j0,dif_neg is,dif_neg js]
        apply (add_lt_add_iff_left b).2
        exact_mod_cast (show i.val-(size c+1) < j.val-(size c+1) by omega)
  refine ⟨f,⟨mono,?_⟩,f0,fn ▸ room⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i≤j from h)
  have hi : i.val < size c+m+2 := by simpa only [layer_size] using i.isLt
  have hj : j.val < size c+m+2 := by simpa only [layer_size] using j.isLt
  rcases (layer_rel kp hk hi hj).1 h with ei | ⟨i0, k1 | je⟩ | ⟨ip,is,jp,js,grel⟩
  · obtain rfl : i=j := Fin.ext ei
    exact row_reflexive hR kp hk _
  · subst k
    have jl : j ≤ layerLast c m := by change j.val ≤ size c+m+1;omega
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia]
    have lo : a≤ f j := by
      rw [←f0]
      exact mono.monotone (Nat.zero_le _)
    exact (laws hR).between re lo ((mono.monotone jl).trans (fn ▸ room))
  · have ja : f j=b := by
      have j0 : j.val≠0 := by omega
      have js : ¬ size c+1≤size c := by omega
      simp only [f,dif_neg j0,je,dif_neg js,Nat.sub_self,Nat.cast_zero,add_zero]
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia,ja]
    exact presented_row_down hR hk le_rfl hk r
  · have i0 : i.val≠0 := by omega
    have j0 : j.val≠0 := by omega
    simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
    exact hg.2 k hk _ _ grel

def patCode : List ℕ → ℕ
  | [] => DotCompilerFiniteEpsAtoms.atomCode 0
  | m::L => layer (patCode L) m

theorem pat_pattern : ∀ L, pattern 2 (patCode L)
  | [] => DotCompilerFiniteEpsAtoms.atom_pattern 0
  | m::L => layer_pattern (pat_pattern L) m

def left (L : List ℕ) : Fin (size (patCode L)) := ⟨0,(pat_pattern L).1⟩

def right (L : List ℕ) : Fin (size (patCode L)) :=
  ⟨size (patCode L)-1, Nat.sub_lt (pat_pattern L).1 Nat.one_pos⟩

private theorem left_layer (m : ℕ) (L : List ℕ) :
    left (m::L) = layerFirst (patCode L) m := rfl

private theorem right_layer (m : ℕ) (L : List ℕ) :
    right (m::L) = layerLast (patCode L) m := by
  apply Fin.ext
  change size (layer (patCode L) m)-1 = size (patCode L)+m+1
  rw [layer_size]
  omega

private theorem bounds_of_ends {L : List ℕ} {f : Fin (size (patCode L)) → O}
    (hf : covers rows 2 (patCode L) f) (i : Fin (size (patCode L))) :
    f (left L) ≤ f i ∧ f i ≤ f (right L) :=
  ⟨hf.1.monotone (Nat.zero_le _),hf.1.monotone (show i.val ≤ size (patCode L)-1 by have := i.isLt;omega)⟩

theorem cover_imp_pat : ∀ (L : List ℕ) (f : Fin (size (patCode L)) → O),
    covers rows 2 (patCode L) f → Pat rows L (f (left L)) (f (right L)) := by
  intro L
  induction L with
  | nil =>
    intro f hf
    have n := DotCompilerFiniteEpsAtoms.cover_nest 0 f hf
    have rt : right [] = DotCompilerFiniteEpsAtoms.last 0 := by
      apply Fin.ext
      change size (DotCompilerFiniteEpsAtoms.atomCode 0)-1 = DotCompilerFiniteEpsAtoms.len 0-1
      rw [DotCompilerFiniteEpsAtoms.atom_size]
    rw [rt]
    exact ⟨⟨_,⟨n.lt,n.two⟩,le_rfl⟩,rows2_rows1 hR n.two⟩
  | cons m L ih =>
    intro f hf
    let g := f ∘ intoLayer (patCode L) m
    have gc : covers rows 2 (patCode L) g := layer_inner_cover hf
    have hP := ih g gc
    rw [left_layer,right_layer]
    change (∃ b, ((∃ e', (∃ c', f (layerFirst _ _) < c' ∧ Pat rows L c' e') ∧
        e' < b) ∧ rows 2 (f (layerFirst _ _)) b) ∧ b+(m : O) ≤ f (layerLast _ _)) ∧ _
    refine ⟨⟨f (layerPairEnd (patCode L) m),⟨⟨g (right L),⟨g (left L),?_ ,hP⟩,?_⟩,?_⟩,layer_gap hf⟩,?_⟩
    · exact hf.1 (show (0 : ℕ) < (left L).val+1 by omega)
    · have hi := (right L).isLt
      exact hf.1 (show (right L).val+1 < size (patCode L)+1 by omega)
    · exact hf.2 2 le_rfl _ _ (layer_pair _ _)
    · exact hf.2 1 (by decide) _ _ (layer_span _ _)

theorem pat_has_cover : ∀ (L : List ℕ) {a e : O}, Pat rows L a e →
    ∃ f : Fin (size (patCode L)) → O, covers rows 2 (patCode L) f ∧
      f (left L)=a ∧ f (right L)≤e := by
  intro L
  induction L with
  | nil =>
    intro a e h
    obtain ⟨⟨b,⟨ab,r⟩,be⟩,_⟩ := h
    have h0 : RnDepthTwo.Pr rows 0 a b := ⟨ab,r⟩
    obtain ⟨f,hf,fl,fr⟩ := DotCompilerFiniteEpsAtoms.realizes_nest 0 h0
    have rt : right [] = DotCompilerFiniteEpsAtoms.last 0 := by
      apply Fin.ext
      change size (DotCompilerFiniteEpsAtoms.atomCode 0)-1 = DotCompilerFiniteEpsAtoms.len 0-1
      rw [DotCompilerFiniteEpsAtoms.atom_size]
    exact ⟨f,hf,fl,(congrArg f rt).trans_le (fr.trans_le be)⟩
  | cons m L ih =>
    intro a e h
    obtain ⟨⟨b,⟨⟨d,⟨c,ac,hp⟩,db⟩,rab⟩,room⟩,rae⟩ := h
    obtain ⟨g,hg,g0,gN⟩ := ih hp
    have hA (i) : a<g i := ac.trans_le (g0 ▸ (bounds_of_ends hg i).1)
    have hB (i) : g i<b := ((bounds_of_ends hg i).2.trans gN).trans_lt db
    obtain ⟨f,hf,fl,fr⟩ := layer_cover hg hA hB (ac.trans (hp.lt.trans db)) rab rae room
    exact ⟨f,hf,(congrArg f (left_layer m L)).trans fl,
      (congrArg f (right_layer m L)).trans_le fr⟩

theorem pattern_index_is_epsilon (L : List ℕ) :
    (ω : O)^valueIndex (asValue (patCode L) (pat_pattern L)) =
      valueIndex (asValue (patCode L) (pat_pattern L)) := by
  cases L with
  | nil =>
    change (ω : O)^valueIndex
      (asValue (DotCompilerFiniteEpsAtoms.atomCode 0) (DotCompilerFiniteEpsAtoms.atom_pattern 0)) =
      valueIndex (asValue (DotCompilerFiniteEpsAtoms.atomCode 0) (DotCompilerFiniteEpsAtoms.atom_pattern 0))
    rw [DotCompilerFiniteEpsAtoms.atom_index]
    exact omega0_opow_epsilon _
  | cons m L =>
    apply side_edge_epsilon (k:=size (patCode L)+1) (pat_pattern (m::L))
    · change size (patCode L)+1 < size (layer (patCode L) m)
      rw [layer_size];omega
    · omega
    · exact layer_pair (patCode L) m
    · change rel (layer (patCode L) m) 1 0 (size (layer (patCode L) m)-1)
      rw [layer_size]
      rw [show size (patCode L)+m+2-1=size (patCode L)+m+1 by omega]
      exact layer_span (patCode L) m

theorem pattern_index (L : List ℕ) (hL : idx L < (ω : O)^ω) :
    valueIndex (asValue (patCode L) (pat_pattern L)) = ε_ (idx L) := by
  let c := patCode L
  let H := canonicalValue 2 c
  let v := asValue c (pat_pattern L)
  let A := valueIndex v
  have hc := pat_pattern L
  have Hcore : H < Alexander313.Carlson.coreBound :=
    canonical_lt_coreBound v
  obtain ⟨⟨f,hf,ht⟩,hmin⟩ := value_spec hc
  have hP := cover_imp_pat L f hf
  have f0 := ht.2 ⟨left L,rfl⟩
  have cap : RnIndexOmegaOmega.idxBelow H ≤ A :=
    RnIndexOmegaOmega.idxBelow_le_of fun w hw =>
      Order.succ_le_of_lt ((valueIndex_lt_iff w v).2 hw)
  have le : ε_ (idx L) ≤ A := (RnIndexOmegaOmega.epsilon_le_idxBelow hR
    (f0.trans_lt Hcore) hP).trans ((RnIndexOmegaOmega.idxBelow_mono f0).trans cap)
  obtain ⟨a,e,_,eB,hpe⟩ := (RnSigmaExactUnconditional.epsData_all hR _ hL).pat L rfl
  obtain ⟨g,hg,_,gE⟩ := pat_has_cover L hpe
  have gt : IsGreatest (Set.range g) (g (right L)) := by
    exact ⟨⟨_,rfl⟩,by rintro _ ⟨i,rfl⟩; exact (bounds_of_ends hg i).2⟩
  have up : A < ε_ (idx L+1) :=
    ((RnIndexCalibration.valueIndex_le_val v).trans ((hmin ⟨g,hg,gt⟩).trans gE)).trans_lt eB
  obtain ⟨q,qeq⟩ := epsilon_in_range (pattern_index_is_epsilon L)
  change ε_ q = A at qeq
  change A = ε_ (idx L)
  rw [←qeq] at le up ⊢
  have lo := (veblen_right_strictMono 1).le_iff_le.1 le
  have hi := (veblen_right_strictMono 1).lt_iff_lt.1 up
  have eq := le_antisymm (by simpa only [←Order.succ_eq_add_one,Order.lt_succ_iff] using hi) lo
  rw [eq]

open EffectiveSelfIndexedEpsilon DotCompilerEpsilonAlphabet

def readNat : Code → ℕ
  | .node .zero n .zero => n
  | _ => 0

theorem readNat_spec {t : Code} (hg : t.Good) (h : eval t < ω) :
    (readNat t : O) = eval t := by
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 h
  have eq : t = DotCompilerFiniteEpsAtoms.natSyntax n :=
    (semantic_lt_and_eq t _ hg (DotCompilerFiniteEpsAtoms.natSyntax_good n)).2.1
      (hn.trans (DotCompilerFiniteEpsAtoms.natSyntax_eval n).symm)
  rw [eq, DotCompilerFiniteEpsAtoms.natSyntax_eval]
  unfold DotCompilerFiniteEpsAtoms.natSyntax
  split <;> simp_all [readNat]

def readCnf : Code → List ℕ
  | .zero => []
  | .eps _ => []
  | .node e n r => readCnf r ++ List.replicate n (readNat e)

theorem readCnf_spec : ∀ t : Code, t.Good → eval t < (ω : O)^ω →
    idx (readCnf t) = eval t := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | eps i _ =>
    intro _ h
    have h2 : (ω : O)^ω < ε_ 0 := by
      have o : (ω : O) < ε_ 0 := omega0_lt_epsilon 0
      exact ((isNormal_opow one_lt_omega0).strictMono o).trans_eq (omega0_opow_epsilon _)
    have lo : ε_ 0 ≤ eval (.eps i) :=
      (veblen_right_strictMono 1).monotone (zero_le (a:=eval i))
    exact (h2.not_ge (lo.trans h.le)).elim
  | node e n r ie ir =>
    intro hG ht
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpow : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    have eh : eval e < ω := (opow_lt_opow_iff_right one_lt_omega0).1 (hpow.trans_lt ht)
    have rh : eval r < (ω : O)^ω := le_add_self.trans_lt ht
    rw [readCnf, RnSigmaExactUnconditional.idx_append, ir hr rh]
    have eq := RnSigmaOmegaOmega.idx_rep (readNat e) [] n
    simp only [List.append_nil,idx,zero_add] at eq
    rw [eq,readNat_spec he eh]
    rfl

def cnfAlphabet (i : Code) : ℕ := patCode (readCnf i)

theorem cnf_atom {i : Code} (hg : i.Good) (h : eval i < (ω : O)^ω) :
    ∃ hi : pattern 2 (cnfAlphabet i),
      valueIndex (asValue (cnfAlphabet i) hi) = eval (.eps i) := by
  have e := readCnf_spec i hg h
  have hr : idx (readCnf i) < (ω : O)^ω := e.symm ▸ h
  exact ⟨pat_pattern _, (pattern_index _ hr).trans (by rw [e,eval])⟩

theorem alphabet_below_epsPowOmega : ∀ t : Code, t.Good → eval t < ε_ (ω^ω) →
    HasAlphabet cnfAlphabet t := by
  intro t
  induction t with
  | zero => exact fun _ _ => trivial
  | eps i _ =>
    intro hg h
    exact cnf_atom hg ((veblen_right_strictMono 1).lt_iff_lt.1 h)
  | node e n r ie ir =>
    intro hG hlt
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpow : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    exact ⟨ie he ((Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt
      (hpow.trans_lt hlt)), ir hr (le_add_self.trans_lt hlt)⟩

theorem compile_below_epsPowOmega {t : Code} (hg : t.Good) (hlt : eval t < ε_ (ω^ω)) :
    ∃ h : pattern 2 (compile cnfAlphabet t),
      valueIndex (asValue (compile cnfAlphabet t) h) = eval t :=
  compile_correct cnfAlphabet t hg (alphabet_below_epsPowOmega t hg hlt)
    (hlt.trans RnIndexOmegaOmega.epsilon_omega_omega_lt_canonicalAnswer)

theorem covers_below_epsPowOmega {x : O} (hx : x < ε_ (ω^ω)) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ h : pattern 2 (compile cnfAlphabet t),
        valueIndex (asValue (compile cnfAlphabet t) h) = x := by
  have seg : ε_ ((ω : O)^ω) < segmentTop := by
    have w : (ω : O)^ω < segmentTop := by
      obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
      exact ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon a)).trans_eq
        ((omega0_opow_epsilon a).trans ea)
    exact ((isNormal_veblen 1).strictMono w).trans_eq top_epsilon_fixed
  obtain ⟨t,hg,e⟩ := represent_below_top x (hx.trans seg)
  exact ⟨t,hg,e,e ▸ compile_below_epsPowOmega hg (e.symm ▸ hx)⟩

#print axioms side_edge_epsilon
#print axioms layer_pattern
#print axioms layer_cover
#print axioms cover_imp_pat
#print axioms pat_has_cover
#print axioms pattern_index
#print axioms readCnf_spec
#print axioms compile_below_epsPowOmega
#print axioms covers_below_epsPowOmega
end LogicUnity.CrossRepo.DotCompilerEpsCnfIndex
