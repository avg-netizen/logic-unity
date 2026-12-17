import LogicUnity.CrossRepo.DotCompilerOmegaEndpoint

/-! A payload-bearing Sω jumps an exact positive epsilon atom by ω^ω,
provided the resulting index stays below the first two-target threshold. -/
namespace LogicUnity.CrossRepo.DotCompilerOmegaPowerJump

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnRootsEps RnCodedMinima RnGeneralCoreHierarchy
open RnSerialCalibration RnTopPointUnconditional
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse DotCompilerEpsilonSuccessor DotCompilerNextBand
open DotCompilerNextPair DotCompilerOmegaLimit DotCompilerFiniteStrip DotCompilerFiniteLevel
open DotCompilerOmegaEndpoint EffectiveSelfIndexedEpsilon
open scoped Ordinal
set_option maxRecDepth 2400
private abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

def skyLayer (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c+2+2) fun k i j =>
    rawRowBit (layer c 2) k i j || decide (k=1 ∧ i=size c+2 ∧ j=size c+3)

theorem sky_size (c : ℕ) : size (skyLayer c) = size c+2+2 :=
  size_encodeMatrix _ _ _

theorem sky_rel {c k i j : ℕ} (hp : 1≤k) (hk : k≤2)
    (hi : i<size c+2+2) (hj : j<size c+2+2) :
    rel (skyLayer c) k i j ↔ rel (layer c 2) k i j ∨ (k=1 ∧ i=size c+2 ∧ j=size c+3) := by
  rw [skyLayer,rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true,rawRowBit_spec _ _ _ _ (by omega : k≠0),decide_eq_true_eq]

private theorem sky_order {c k i j : ℕ} (hc : pattern 2 c) (hk : k≤2)
    (hi : i<size c+2+2) (hj : j<size c+2+2) (r : rel (skyLayer c) k i j) : i≤j := by
  by_cases h : k=0
  · simpa only [h,rel,if_true] using r
  · rcases (sky_rel (by omega) hk hi hj).1 r with r | ⟨_,it,jt⟩
    · exact pattern_rel_le (layer_pattern hc 2) k hk
        (by simpa only [layer_size] using hi) (by simpa only [layer_size] using hj) r
    · omega

theorem sky_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (skyLayer c) := by
  let P := layer_pattern hc 2
  refine ⟨by rw [sky_size];omega,?_⟩
  intro k hk x hx y hy z hz
  rw [sky_size] at hx hy hz
  have x0 : x < size (layer c 2) := by simpa only [layer_size] using hx
  have y0 : y < size (layer c 2) := by simpa only [layer_size] using hy
  have z0 : z < size (layer c 2) := by simpa only [layer_size] using hz
  have kp : 1 ≤ k+1 := by omega
  have kq : k+1≤2 := by omega
  let law := P.2 k hk x x0 y y0 z z0
  refine ⟨(sky_rel kp kq hx hx).2 (Or.inl law.1),?_ ,?_ ,?_⟩
  · intro e
    by_cases hk0 : k=0
    · simpa only [hk0,rel,if_true] using sky_order hc kq hx hy e
    · have c2 := (sky_rel kp kq hx hy).1 e
      rcases c2 with p | ⟨h,_,_⟩
      · exact (sky_rel (by omega) (by omega) hx hy).2 (Or.inl (law.2.1 p))
      · omega
  · intro a b
    have A := (sky_rel kp kq hx hy).1 a
    have B := (sky_rel kp kq hy hz).1 b
    rcases A with a' | ⟨ka,xa,ya⟩ <;> rcases B with b' | ⟨kb,yb,zb⟩
    · exact (sky_rel kp kq hx hz).2 (Or.inl (law.2.2.1 a' b'))
    · have e := (layer_rel kp kq hx hy).1 a'
      rcases e with e | ⟨e,_⟩ | ⟨_,_,_,yt,_⟩
      · exact (sky_rel kp kq hx hz).2 (Or.inr ⟨kb,e.trans yb,zb⟩)
      · exact (sky_rel kp kq hx hz).2 (Or.inl
          ((layer_rel kp kq hx hz).2 (Or.inr (Or.inl ⟨e,Or.inl kb⟩))))
      · omega
    · have ord := sky_order hc kq hy hz b
      have eq : y=z := by omega
      exact eq ▸ a
    · omega
  · intro a b g
    have xy := sky_order hc (by omega) hx hy a
    have yz := sky_order hc (by omega) hy hz b
    rcases (sky_rel kp kq hx hz).1 g with g' | ⟨kg,xg,zg⟩
    · by_cases hk0 : k=0
      · subst k
        exact (sky_rel kp kq hx hy).2 (Or.inl (law.2.2.2 (show rel (layer c 2) 0 x y from xy)
          (show rel (layer c 2) 0 y z from yz) g'))
      · have aa := (sky_rel (by omega : 1≤k) (by omega : k≤2) hx hy).1 a
        have bb := (sky_rel (by omega : 1≤k) (by omega : k≤2) hy hz).1 b
        rcases aa with aa | ⟨_,xa,ya⟩ <;> rcases bb with bb | ⟨_,yb,zb⟩
        · exact (sky_rel kp kq hx hy).2 (Or.inl (law.2.2.2 aa bb g'))
        · rcases (layer_rel kp kq hx hz).1 g' with eq | ⟨_,k1 | eq⟩ | ⟨_,_,_,zt,_⟩
          · omega
          · omega
          · omega
          · omega
        · rcases (layer_rel kp kq hx hz).1 g' with eq | ⟨x0,k1 | eq⟩ | ⟨_,xi,_,zt,_⟩
          · omega
          · omega
          · omega
          · omega
        · omega
    · have eq : y=x ∨ y=z := by omega
      rcases eq with rfl | rfl
      · exact (sky_rel kp kq hx hx).2 (Or.inl law.1)
      · exact g

private noncomputable abbrev E (β : O) : O := ε_ (β+(ω : O)^ω)

theorem pow_cofinal (β : O) {z : O} (hz : z<E β) (j : ℕ) :
    ∃ k≥j, z < ε_ (β+levelPow k) ∧ ε_ (β+levelPow k)<E β := by
  let F (a : O) := ε_ (β+(ω : O)^a)
  have norm : Order.IsNormal F := (isNormal_veblen 1).comp
    ((isNormal_add_right β).comp (isNormal_opow one_lt_omega0))
  obtain ⟨a,ha,ha'⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).1
    (show z<F ω from hz)
  obtain ⟨n,hn⟩ := lt_omega0.1 ha
  let k := max j n
  have le : a ≤ (k:O) := hn.symm ▸ (by exact_mod_cast le_max_right j n)
  refine ⟨k,le_max_left _ _,?_ ,?_⟩
  · rw [levelPow_eq]; exact ha'.trans_le (norm.monotone le)
  · rw [levelPow_eq]; exact norm.strictMono (natCast_lt_omega0 _)

theorem pow_cofinalReach {c : ℕ} {β : O} (S : ExactAtom c β) (j : ℕ) :
    CofinalReach rows (E β) j := by
  intro z hz
  obtain ⟨k,hk,hl,hr⟩ := pow_cofinal β hz j
  let T := uniform_finite_level k S
  refine ⟨_,hl,hr,T.data,T.avoid,?_⟩
  have ht := T.tail
  rw [mul_add_one] at ht
  exact RnUpperWitness.rows1_between' hR (le_self_add.trans le_self_add)
    ((add_le_add_iff_left _).2 (by exact_mod_cast hk)) ht

theorem pow_cofinalData {c : ℕ} {β : O} (S : ExactAtom c β) :
    CofinalPairData rows (E β) := by
  intro z hz
  obtain ⟨e,he,he',D,A,_⟩ := pow_cofinalReach S 0 z hz
  exact ⟨e,he,he',D,A⟩

theorem powData {c : ℕ} {β : O} (S : ExactAtom c β) : Data rows (E β) :=
  data_of_cofinal hR (Ordinal.epsilon_pos _) (RnSigmaExactUnconditional.eps_ap _) (pow_cofinalData S)

theorem powAvoid {c : ℕ} {β : O} (S : ExactAtom c β) : AvoidSupply rows (E β) :=
  avoid_of_cofinal (pow_cofinalData S)

theorem powPair {c : ℕ} {β : O} (S : ExactAtom c β) :
    rows 2 (E β*ω) (E β*(ω+1)) := by
  rw [mul_add_one]
  exact pair_of_cover_supply hR (powData S) (powAvoid S)

private theorem powReach {c : ℕ} {β : O} (S : ExactAtom c β) (j : ℕ) :
    rows 1 (E β*ω) (E β*ω+E β+(j:O)) := by
  rw [←mul_add_one]
  exact finiteStrip_all hR (powData S) (powAvoid S) (RnSigmaExactUnconditional.eps_mul_principal _)
    (RnSigmaOmegaOmega.add_one_lt_epsilon (omega0_lt_epsilon _)) j (fun j _ => pow_cofinalReach S j)

private theorem noFork {c : ℕ} {β : O} (S : ExactAtom c β) (hβ : β+(ω : O)^ω<segmentTop) :
    ∀ z, E β*ω<z → rows 2 (E β*ω) z → z=E β*ω+E β := by
  have eT : E β < segmentTop :=
    ((veblen_right_strictMono 1) hβ).trans_eq top_epsilon_fixed
  have hw : (ω : O) < segmentTop := by
    obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
    exact ea ▸ omega0_lt_epsilon a
  have prod : IsPrincipal (·*·) segmentTop :=
    top_epsilon_fixed ▸ RnSigmaExactUnconditional.eps_mul_principal segmentTop
  have xT : E β*ω < segmentTop := prod eT hw
  have hab : E β*ω < E β*ω+E β := lt_add_pos _ (Ordinal.epsilon_pos _)
  have hp := powPair S
  rw [mul_add_one] at hp
  intro z hz h2
  rcases lt_trichotomy z (E β*ω+E β) with h | h | h
  · exact False.elim (xT.not_ge
      (RnPhiTwoZero.veblen_two_zero_le_fork_source hR hz h h2 hp))
  · exact h
  · exact False.elim (xT.not_ge
      (RnPhiTwoZero.veblen_two_zero_le_fork_source hR hab h hp h2))

theorem powReachOmega {c : ℕ} {β : O} (S : ExactAtom c β) (hβ : β+(ω : O)^ω<segmentTop) :
    rows 1 (E β*ω) (E β*(ω+1)+ω+1) := by
  rw [mul_add_one]
  exact reach_omega_succ hR (powData S) (powAvoid S) (noFork S hβ) (powReach S)

theorem powTailOmega {c : ℕ} {β : O} (S : ExactAtom c β) (hβ : β+(ω : O)^ω<segmentTop) :
    rows 1 (E β*(ω+1)+ω) (E β*(ω+1)+ω+1) := by
  rw [mul_add_one]
  exact native_omega_successor hR (powData S) (powAvoid S) (noFork S hβ) (powReach S)

#print axioms sky_pattern
#print axioms powReachOmega
#print axioms powTailOmega
private theorem outer_cover {c m : ℕ} {a b e : O} {g : Fin (size c) → O}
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


private def skyInner (c : ℕ) (i : Fin (size c)) : Fin (size (skyLayer c)) :=
  ⟨i.val+1,by have h := i.isLt;rw [sky_size];omega⟩

private theorem sky_inner {c : ℕ} {f : Fin (size (skyLayer c)) → O}
    (hf : covers rows 2 (skyLayer c) f) : covers rows 2 c (f ∘ skyInner c) := by
  refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
  intro k hk i j r
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hf.1.monotone (Nat.add_le_add_right (show i.val≤j.val from r) 1)
  have hi := i.isLt
  have hj := j.isLt
  exact hf.2 k hk _ _
    ((sky_rel hp hk (by omega : i.val+1<size c+2+2) (by omega : j.val+1<size c+2+2)).2
      (Or.inl ((layer_rel hp hk (by omega) (by omega)).2
        (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,
          by simpa only [Nat.add_sub_cancel] using r⟩)))))

private def skyRoot (c : ℕ) : Fin (size (skyLayer c)) := ⟨0,by rw [sky_size];omega⟩
private def skyPair (c : ℕ) : Fin (size (skyLayer c)) := ⟨size c+1,by rw [sky_size];omega⟩
private def skyTail (c : ℕ) : Fin (size (skyLayer c)) := ⟨size c+2,by rw [sky_size];omega⟩
private def skyLast (c : ℕ) : Fin (size (skyLayer c)) := ⟨size c+3,by rw [sky_size];omega⟩

private theorem sky_cover {c : ℕ} {a b d e : O} {g : Fin (size c) → O}
    (hg : covers rows 2 c g) (ha : ∀ i, a<g i) (hb : ∀ i, g i<b)
    (ab : a<b) (bd : b<d) (de : d<e) (r2 : rows 2 a b) (r1 : rows 1 a e) (tail : rows 1 d e) :
    ∃ f : Fin (size (skyLayer c)) → O, covers rows 2 (skyLayer c) f ∧
      f (skyLast c) = e := by
  let f (i : Fin (size (skyLayer c))) : O :=
    if h : i.val=0 then a else if h' : i.val≤size c then
      g ⟨i.val-1,by omega⟩ else if i.val=size c+1 then b else if i.val=size c+2 then d else e
  have f0 : f (skyRoot c)=a := rfl
  have fn : f (skyLast c)=e := by
    simp only [f,skyLast,dif_neg (by omega : size c+3≠0),dif_neg (by omega : ¬size c+3≤size c),
      if_neg (by omega : size c+3≠size c+1),if_neg (by omega : size c+3≠size c+2)]
  have tailVal (t : Fin (size (skyLayer c))) (ht : size c<t.val) : b≤f t := by
    simp only [f,dif_neg (by omega : t.val≠0),dif_neg (not_le_of_gt ht)]
    split_ifs <;> first | exact le_rfl | exact bd.le | exact (bd.trans de).le
  have mono : StrictMono f := by
    intro i j h
    have ij : i.val<j.val := h
    have j0 : j.val≠0 := by omega
    by_cases i0 : i.val=0
    · by_cases js : j.val≤size c
      · simpa only [f,dif_pos i0,dif_neg j0,dif_pos js] using ha ⟨j.val-1,by omega⟩
      · have lo := tailVal j (lt_of_not_ge js)
        simpa only [f,dif_pos i0] using ab.trans_le lo
    · by_cases is : i.val≤size c
      · by_cases js : j.val≤size c
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
          exact hg.1 (show i.val-1<j.val-1 by omega)
        · have lo := tailVal j (lt_of_not_ge js)
          rw [show f i = g ⟨i.val-1,by omega⟩ by simp only [f,dif_neg i0,dif_pos is]]
          exact (hb _).trans_le lo
      · have js : ¬j.val≤size c := by omega
        have jlt : j.val<size c+2+2 := by simpa only [sky_size] using j.isLt
        simp only [f,dif_neg i0,dif_neg j0,dif_neg is,dif_neg js]
        split_ifs <;> try omega
        all_goals first | exact bd | exact de | exact bd.trans de
  refine ⟨f,⟨mono,?_⟩,fn⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i≤j from h)
  have hi : i.val<size c+2+2 := by simpa only [sky_size] using i.isLt
  have hj : j.val<size c+2+2 := by simpa only [sky_size] using j.isLt
  rcases (sky_rel kp hk hi hj).1 h with old | ⟨hk1,ii,jj⟩
  · rcases (layer_rel kp hk hi hj).1 old with ei | ⟨i0,k1 | je⟩ | ⟨ip,is,jp,js,G⟩
    · obtain rfl : i=j := Fin.ext ei
      exact row_reflexive hR kp hk _
    · subst k
      have eql : f i=a := by simp only [f,dif_pos i0]
      have hmax : j≤skyLast c := by change j.val≤size c+3;omega
      rw [eql]
      exact (laws hR).between r1 (f0 ▸ mono.monotone (Nat.zero_le _))
        ((mono.monotone hmax).trans_eq fn)
    · have eqi : f i=a := by simp only [f,dif_pos i0]
      have eqj : f j=b := by
        simp only [f,dif_neg (by omega : j.val≠0),dif_neg (by omega : ¬j.val≤size c),
          if_pos je]
      rw [eqi,eqj]
      exact presented_row_down hR hk le_rfl hk r2
    · simp only [f,dif_neg (by omega : i.val≠0),dif_neg (by omega : j.val≠0),
        dif_pos is,dif_pos js]
      exact hg.2 k hk _ _ G
  · subst k
    have eqi : f i=d := by
      simp only [f,dif_neg (by omega : i.val≠0),dif_neg (by omega : ¬i.val≤size c),
        if_neg (by omega : i.val≠size c+1),if_pos ii]
    have eqj : f j=e := by
      simp only [f,dif_neg (by omega : j.val≠0),dif_neg (by omega : ¬j.val≤size c),
        if_neg (by omega : j.val≠size c+1),if_neg (by omega : j.val≠size c+2)]
    exact eqi.symm ▸ eqj.symm ▸ tail

theorem sky_top_upper {c : ℕ} {β : O} (S : ExactAtom c β) (hb : β+(ω : O)^ω<segmentTop) :
    canonicalValue 2 (skyLayer c) ≤ E β*(ω+1)+ω+1 := by
  obtain ⟨⟨f,hf,hpos,hTop⟩,_⟩ := positiveTop_of_zeroEdge S.good S.positive
  have cap : ∀ i, f i ≤ canonicalValue 2 c := fun i => hTop.2 ⟨i,rfl⟩
  have ht : canonicalValue 2 c < E β := S.cap.trans_le
    ((veblen_right_strictMono 1).monotone ((add_le_add_iff_left _).2
      ((one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0)).le)))
  have inner := (powData S).cover_in_finite hR hf hpos (by decide : 1≤1) cap
  simp only [Nat.cast_one,mul_one] at inner
  obtain ⟨g,hg,hgb⟩ := aboveCover_shift hR
    (by simpa only [Nat.cast_one,mul_one] using (powData S).iso (powAvoid S) hR (by decide : 1≤1))
    ht inner
  have hG (i) : g i < E β*(ω+1) := (hgb i).2.trans_lt (by
    rw [mul_add_one]; exact (add_lt_add_iff_left _).2 ht)
  have ab : E β*ω < E β*(ω+1) := by
    rw [mul_add_one];exact lt_add_of_pos_right _ (powData S).pos
  obtain ⟨w,hw,eq⟩ := sky_cover hg (fun i => (hgb i).1) hG ab
    (lt_add_pos _ omega0_pos) (lt_add_one _) (powPair S) (powReachOmega S hb) (powTailOmega S hb)
  have H : IsGreatest (Set.range w) (w (skyLast c)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    have j : i.val<size c+2+2 := by simpa only [sky_size] using i.isLt
    exact hw.1.monotone (show i.val≤size c+3 by omega)
  have val := codeValue_valueIs hR (sky_pattern S.good)
  rw [codeValue_eq_canonical hR (sky_pattern S.good)] at val
  exact (val.2 ⟨w,hw,H⟩).trans_eq eq

theorem sky_index_lower {c : ℕ} {β : O} (S : ExactAtom c β) :
    E β ≤ valueIndex (asValue (skyLayer c) (sky_pattern S.good)) := by
  let p := sky_pattern S.good
  let v := asValue (skyLayer c) p
  have hv := codeValue_valueIs hR p
  rw [codeValue_eq_canonical hR p] at hv
  obtain ⟨⟨f,hf,hT⟩,_⟩ := hv
  let a := f (skyRoot c)
  let b := f (skyPair c)
  let d := f (skyTail c)
  let e := f (skyLast c)
  have ab : a<b := hf.1 (show 0<size c+1 by omega)
  have bd : b<d := hf.1 (show size c+1<size c+2 by omega)
  have de : d<e := hf.1 (show size c+2<size c+3 by omega)
  have r2 : rows 2 a b := hf.2 2 le_rfl _ _ (show rel (skyLayer c) 2 0 (size c+1) from
    (sky_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c 2)))
  have r1 : rows 1 a e := hf.2 1 (by decide) _ _ (show rel (skyLayer c) 1 0 (size c+3) from
    (sky_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c 2)))
  have rt : rows 1 d e := hf.2 1 (by decide) _ _ (show rel (skyLayer c) 1 (size c+2) (size c+3) from
    (sky_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inr ⟨rfl,rfl,rfl⟩))
  have lim := strict_row_source_isLimit hR one_pos (by decide) de rt
  have blt : ∀ k : ℕ, b+(k:O)<d := by
    intro k
    induction k with
    | zero => simpa only [Nat.cast_zero,add_zero] using bd
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc]
      simpa only [Order.succ_eq_add_one] using lim.succ_lt ih
  let g := f ∘ skyInner c
  have gc := sky_inner hf
  have lo (i : Fin (size c)) : a < g i := hf.1 (show (0:ℕ) < i.val+1 by omega)
  have up (i : Fin (size c)) : g i < b := by
    have il := i.isLt
    exact hf.1 (show i.val+1 < size c+1 by omega)
  have vals (k : ℕ) (hk : 0<k) : ε_ (β+levelPow k) ≤ valueIndex v := by
    let T := uniform_finite_level k S
    have hk0 : ¬k=0 := hk.ne'
    have eq : levelStep k c = layer c k := by rw [levelStep,payload,if_neg hk0]
    have hP : pattern 2 (layer c k) := layer_pattern S.good k
    have EI : valueIndex (asValue (layer c k) hP) = ε_ (β+levelPow k) := by
      have E' : asValue (levelStep k c) T.exactAtom.good = asValue (layer c k) hP :=
        Subtype.ext (congrArg (canonicalValue 2) eq)
      exact (congrArg valueIndex E').symm.trans T.exactAtom.index
    rw [←EI]
    have r : rows 1 a (b+(k:O)) := RnUpperWitness.rows1_between' hR
      (ab.le.trans le_self_add) ((blt k).le.trans de.le) r1
    obtain ⟨w,hw,_,hW⟩ := outer_cover (m:=k) gc lo up ab r2 r le_rfl
    have G : IsGreatest (Set.range w) (w (layerLast c k)) := by
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro _ ⟨i,rfl⟩
      have i' : i.val<size c+k+2 := by simpa only [layer_size] using i.isLt
      exact hw.1.monotone (show i.val≤size c+k+1 by omega)
    have spec := codeValue_valueIs hR hP
    rw [codeValue_eq_canonical hR hP] at spec
    apply (valueIndex_le_iff _ _).2
    exact (spec.2 ⟨w,hw,G⟩).trans
      (hW.trans (((blt k).le.trans de.le).trans (hT.2 ⟨_,rfl⟩)))
  apply le_of_forall_lt
  intro z hz
  obtain ⟨k,hk,hz',_⟩ := pow_cofinal β hz 1
  exact hz'.trans_le (vals k hk)

theorem sky_exact {c : ℕ} {β : O} (S : ExactAtom c β) (hb : β+(ω : O)^ω<segmentTop) :
    ExactAtom (skyLayer c) (β+(ω : O)^ω) := by
  let p := sky_pattern S.good
  let v := asValue (skyLayer c) p
  have fi : (ω : O)^valueIndex v = valueIndex v := by
    apply side_edge_epsilon (k:=size c+1) p
    · rw [sky_size];omega
    · omega
    · exact (sky_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c 2))
    · rw [sky_size,show size c+2+2-1=size c+2+1 by omega]
      exact (sky_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c 2))
  obtain ⟨q,hq⟩ := epsilon_in_range fi
  have lo : E β≤valueIndex v := sky_index_lower S
  have hp : IsPrincipal (·+·) (ε_ ((β+(ω : O)^ω)+1)) := RnSigmaExactUnconditional.eps_ap _
  have up : canonicalValue 2 (skyLayer c)<ε_ ((β+(ω : O)^ω)+1) := by
    apply (sky_top_upper S hb).trans_lt
    exact RnSigmaOmegaOmega.add_one_lt_epsilon
      (hp (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ _) (omega0_lt_epsilon _))
  have uh : valueIndex v<ε_ ((β+(ω : O)^ω)+1) :=
    (RnIndexCalibration.valueIndex_le_val v).trans_lt up
  rw [←hq] at lo uh
  have hlow := (veblen_right_strictMono 1).le_iff_le.1 lo
  have hhi := (veblen_right_strictMono 1).lt_iff_lt.1 uh
  have eq : q = β+(ω : O)^ω := le_antisymm (Order.lt_add_one_iff.1 hhi) hlow
  refine ⟨p,?_ ,hq.symm.trans (congrArg (veblen 1) eq),up⟩
  exact ⟨size c+1,by omega,by rw [sky_size];omega,
    (sky_rel (by decide) (by decide) (by omega) (by omega)).2
      (Or.inl ((layer_rel (by decide) (by decide) (by omega) (by omega)).2
        (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))))⟩

#print axioms sky_index_lower
#print axioms sky_exact

private theorem omega0_lt_top : (ω : O)<segmentTop := by
  obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
  exact ea ▸ omega0_lt_epsilon a

private theorem omegaPow_lt_top : (ω : O)^ω<segmentTop :=
  ((isNormal_opow one_lt_omega0).strictMono omega0_lt_top).trans_eq top_power_fixed

private theorem top_mul : IsPrincipal (·*·) segmentTop :=
  top_epsilon_fixed ▸ RnSigmaExactUnconditional.eps_mul_principal segmentTop

private noncomputable abbrev skyIndex : O := ((ω:O)^ω)*ω
noncomputable abbrev skyEnd : O := ε_ skyIndex

theorem skyEnd_lt_top : skyEnd < segmentTop :=
  ((veblen_right_strictMono 1) (top_mul omegaPow_lt_top omega0_lt_top)).trans_eq top_epsilon_fixed

def skyOrbit : ℕ → ℕ
  | 0 => edgeCode
  | n+1 => skyLayer (skyOrbit n)

theorem skyOrbit_exact (n : ℕ) : ExactAtom (skyOrbit n) (((ω:O)^ω)*((n+1:ℕ):O)) := by
  induction n with
  | zero => simpa only [skyOrbit,zero_add,Nat.cast_one,mul_one] using edge_exact
  | succ n ih =>
    have eq : ((ω:O)^ω)*((n+1:ℕ):O)+(ω:O)^ω = ((ω:O)^ω)*((n+1+1:ℕ):O) := by
      calc _ = ((ω:O)^ω)*(((n+1:ℕ):O)+1) := (mul_add_one _ _).symm
           _ = _ := by rw [← Nat.cast_succ]
    have h : ((ω:O)^ω)*((n+1:ℕ):O)+(ω:O)^ω < segmentTop := eq ▸
      top_mul omegaPow_lt_top ((natCast_lt_omega0 _).trans omega0_lt_top)
    exact eq ▸ sky_exact ih h

def blockHead : Code → ℕ
  | .node _ n _ => n-1
  | _ => 0

def skyAlphabet (i : Code) : ℕ :=
  if less i edgeIndexSyntax then cnfAlphabet i
  else atomList (skyOrbit (blockHead i)) (readCnf (suffixCode i))

theorem skyAtom {i : Code} (hi : i.Good) (h : eval i < skyIndex) :
    ∃ p : pattern 2 (skyAlphabet i), valueIndex (asValue (skyAlphabet i) p) = eval (.eps i) := by
  have cmp : less i edgeIndexSyntax = true ↔ eval i < (ω : O)^ω := by
    rw [(semantic_lt_and_eq i _ hi edgeIndexSyntax_good).1,edgeIndexSyntax_eval]
  by_cases h1 : eval i < (ω : O)^ω
  · simpa only [skyAlphabet,if_pos (cmp.2 h1)] using cnf_atom hi h1
  · let a : O := (ω : O)^ω
    let d : O := eval i % a
    have ap : 0<a := opow_pos _ omega0_pos
    have hd : d<a := Ordinal.mod_lt _ ap.ne'
    obtain ⟨n,hn⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt ap.ne').1 h)
    have eq : a*(n:O)+d=eval i := by
      have e := Ordinal.div_add_mod (eval i) a
      rwa [hn] at e
    have npos : 0<n := by
      by_contra! z
      have nz : n=0 := by omega
      rw [nz,Nat.cast_zero,mul_zero,zero_add] at eq
      exact h1 (eq ▸ hd)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
    obtain ⟨r,hr,er⟩ := represent_below_top d (hd.trans omegaPow_lt_top)
    let j : Code := .node DotCompilerFiniteEpsAtoms.omegaSyntax (k+1) r
    have jg : j.Good := by
      refine ⟨DotCompilerFiniteEpsAtoms.omegaSyntax_good,hr,by omega,?_ ,?_⟩
      · rwa [DotCompilerFiniteEpsAtoms.omegaSyntax_eval,er]
      · simp [DotCompilerFiniteEpsAtoms.omegaSyntax,Code.IsAtom]
    have ji : eval j = eval i := by
      simp only [j,eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval,er]
      exact eq
    have es : i=j := (semantic_lt_and_eq _ _ hi jg).2.1 ji.symm
    have nn : ¬ less i edgeIndexSyntax = true := fun q => h1 (cmp.1 q)
    have p : skyAlphabet i = atomList (skyOrbit k) (readCnf r) := by
      rw [skyAlphabet,if_neg nn,es]
      simp only [j,suffixCode,blockHead,Nat.add_sub_cancel]
    have ee := readCnf_spec r hr (er.symm ▸ hd)
    have R := atomList_exact (skyOrbit_exact k) (readCnf r)
    have P : pattern 2 (skyAlphabet i) := p.symm ▸ R.good
    refine ⟨P,?_⟩
    rw [show asValue (skyAlphabet i) P = asValue _ R.good from
      Subtype.ext (congrArg (canonicalValue 2) p),R.index,ee,er,eval]
    exact congrArg (veblen 1) eq

def compileSky : Code → ℕ := compile skyAlphabet

theorem compileSky_exact : ExactBelow compileSky skyEnd := by
  apply compile_from_atoms (skyEnd_lt_top.trans
    RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer).le
  intro i hi h
  exact skyAtom hi ((veblen_right_strictMono 1).lt_iff_lt.1 h)

theorem covers_skyEnd {x : O} (hx : x<skyEnd) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ hc : pattern 2 (compileSky t), valueIndex (asValue (compileSky t) hc) = x := by
  obtain ⟨t,hg,he⟩ := represent_below_top x (hx.trans skyEnd_lt_top)
  exact ⟨t,hg,he,he ▸ compileSky_exact t hg (he.symm ▸ hx)⟩

#print axioms skyOrbit_exact
#print axioms compileSky_exact
#print axioms covers_skyEnd
end LogicUnity.CrossRepo.DotCompilerOmegaPowerJump
