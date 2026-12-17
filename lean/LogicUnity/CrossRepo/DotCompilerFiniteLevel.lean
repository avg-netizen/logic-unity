import LogicUnity.CrossRepo.DotCompilerFiniteStrip

/-! A uniform finite-level native layer and its exact epsilon-index jump. -/
namespace LogicUnity.CrossRepo.DotCompilerFiniteLevel

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnCodedMinima RnGeneralCoreHierarchy
open RnCarlsonRecurrence RnSerialCalibration RnTopPointUnconditional RnRootsEps
open DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerSeedSupply DotCompilerNextPair DotCompilerEpsilonSuccessor
open DotCompilerOmegaLimit DotCompilerFiniteStrip DotCompilerNextBand
open scoped Ordinal
set_option maxRecDepth 2400
set_option maxHeartbeats 220000
private abbrev O := Ordinal.{0}
variable {rows : Rows} {E : O}


private abbrev nativeRows := RnWilken313.rows
private theorem nativeR : presents (· ≤ 2) false nativeRows := RnWilken313.presents_rows
private theorem inner_cover {c m : ℕ} {f : Fin (size (layer c m)) → O}
    (hf : covers nativeRows 2 (layer c m) f) : covers nativeRows 2 c (f ∘ intoLayer c m) := by
  refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
  intro k hk i j r
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from r) 1)
  · have hi := i.isLt
    have hj := j.isLt
    exact hf.2 k hk (intoLayer c m i) (intoLayer c m j)
      ((layer_rel hp hk (by omega : i.val+1 < size c+m+2) (by omega : j.val+1 < size c+m+2)).2
        (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by simpa only [Nat.add_sub_cancel] using r⟩)))

private theorem outer_cover {c m : ℕ} {a b e : O} {g : Fin (size c) → O}
    (hg : covers nativeRows 2 c g) (ha : ∀ i, a < g i) (hb : ∀ i, g i < b)
    (ab : a < b) (r : nativeRows 2 a b) (re : nativeRows 1 a e) (room : b+(m : O) ≤ e) :
    ∃ f : Fin (size (layer c m)) → O, covers nativeRows 2 (layer c m) f ∧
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
    exact row_reflexive nativeR kp hk _
  · subst k
    have jl : j ≤ layerLast c m := by change j.val ≤ size c+m+1;omega
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia]
    have lo : a≤ f j := by
      rw [←f0]
      exact mono.monotone (Nat.zero_le _)
    exact (laws nativeR).between re lo ((mono.monotone jl).trans (fn ▸ room))
  · have ja : f j=b := by
      have j0 : j.val≠0 := by omega
      have js : ¬ size c+1≤size c := by omega
      simp only [f,dif_neg j0,je,dif_neg js,Nat.sub_self,Nat.cast_zero,add_zero]
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia,ja]
    exact presented_row_down nativeR hk le_rfl hk r
  · have i0 : i.val≠0 := by omega
    have j0 : j.val≠0 := by omega
    simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
    exact hg.2 k hk _ _ grel


private theorem extend_inside {c : ℕ} {u z : O} (h : AboveCover nativeRows c u z) (huz : u<z+1) :
    AboveCover nativeRows (appendCode c) u (z+1) := by
  rw [append_eq]
  obtain ⟨f,hf,hb⟩ := h
  let g (i : Fin (size (addIsolatedTop 2 c))) : O :=
    if h : i.val<size c then f ⟨i.val,h⟩ else z+1
  have sm : StrictMono g := by
    intro i j hij
    have iv : i.val<j.val := hij
    by_cases ji : j.val<size c
    · have ii := iv.trans ji
      simpa only [g,dif_pos ii,dif_pos ji] using hf.1
        (show (⟨i.val,ii⟩:Fin (size c))<⟨j.val,ji⟩ from iv)
    · have ii : i.val<size c := by
        have jlt : j.val<size c+1 := by simpa only [addIsolatedTop_size] using j.isLt
        omega
      simpa only [g,dif_pos ii,dif_neg ji] using ((hb ⟨i.val,ii⟩).2.trans_lt (lt_add_one z))
  refine ⟨g,⟨sm,?_⟩,?_⟩
  · intro k hk i j r
    by_cases k0 : k=0
    · subst k; exact (nativeR.1 _ _).2 (sm.monotone (show i≤j from r))
    by_cases both : i.val<size c ∧ j.val<size c
    · have e := (addIsolatedTop_rel_lt (by omega : 1≤k) hk both.1 both.2).1 r
      simpa only [g,dif_pos both.1,dif_pos both.2] using hf.2 k hk ⟨i.val,both.1⟩ ⟨j.val,both.2⟩ e
    · have ii : i.val<size c+1 := by simpa only [addIsolatedTop_size] using i.isLt
      have ji : j.val<size c+1 := by simpa only [addIsolatedTop_size] using j.isLt
      obtain rfl : i=j := Fin.ext ((addIsolatedTop_rel_top (by omega : 1≤k) hk ii ji both).1 r)
      exact row_reflexive nativeR (by omega) hk _
  · intro i
    by_cases ii : i.val<size c
    · exact ⟨by simpa only [g,dif_pos ii] using (hb ⟨i.val,ii⟩).1,
        by simpa only [g,dif_pos ii] using ((hb ⟨i.val,ii⟩).2.trans le_self_add : f ⟨i.val,ii⟩≤z+1)⟩
    · simp only [g,dif_neg ii,huz,le_rfl,and_self]

private theorem code_top_le_of_above {c : ℕ} (hc : pattern 2 c) {u z : O}
    (h : AboveCover nativeRows c u z) : canonicalValue 2 c ≤ z := by
  obtain ⟨f,hf,hb⟩ := h
  let j : Fin (size c) := ⟨size c-1,Nat.sub_lt hc.1 Nat.one_pos⟩
  have hj : IsGreatest (Set.range f) (f j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hf.1.monotone (show i.val≤size c-1 by have := i.isLt;omega)
  have cv := codeValue_valueIs nativeR hc
  rw [codeValue_eq_canonical nativeR hc] at cv
  exact (cv.2 ⟨f,hf,hj⟩).trans (hb j).2


def payload (k c : ℕ) : ℕ := if k=0 then appendCode c else c
def levelStep (k c : ℕ) : ℕ := layer (payload k c) k

def orbit (k c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => levelStep k (orbit k c n)

def levelPow (k : ℕ) : O := (ω : O)^k
theorem levelPow_pos (k : ℕ) : 0 < levelPow k := pow_pos omega0_pos _

structure LevelAtom (c : ℕ) (β : O) (k : ℕ) : Prop where
  exactAtom : ExactAtom c β
  data : Data nativeRows (ε_ β)
  avoid : AvoidSupply nativeRows (ε_ β)
  tail : nativeRows 1 ((ε_ β)*ω) ((ε_ β)*(ω+1)+(k:O))

private theorem levelZero {c : ℕ} {β : O} (S : ExactAtom c β) :
    LevelAtom (levelStep 0 c) (β+levelPow 0) 0 := by
  rw [levelStep,payload,if_pos rfl,levelPow,pow_zero]
  let D := seedData S.toSeed (zero_lt_one.trans_le le_add_self)
  let A := seedAvoid S.toSeed
  refine ⟨S.succ,D,A,?_⟩
  simpa only [Nat.cast_zero,add_zero,mul_add_one] using (D.roots nativeR A).top_end nativeR

private theorem orbitExact {c k : ℕ} {β : O} (S : ExactAtom c β)
    (T : ∀ {d γ}, ExactAtom d γ → LevelAtom (levelStep k d) (γ+levelPow k) k) :
    ∀ n : ℕ, ExactAtom (orbit k c n) (β+levelPow k*(n:O)) := by
  intro n
  induction n with
  | zero => simpa only [orbit,Nat.cast_zero,mul_zero,add_zero] using S
  | succ n ih =>
    simpa only [orbit,Nat.cast_succ,mul_add_one,←add_assoc] using (T ih).exactAtom

private theorem orbitLevel {c k : ℕ} {β : O} (S : ExactAtom c β)
    (T : ∀ {d γ}, ExactAtom d γ → LevelAtom (levelStep k d) (γ+levelPow k) k) (n : ℕ) :
    LevelAtom (orbit k c (n+1)) (β+levelPow k*((n+1:ℕ):O)) k := by
  simpa only [orbit,Nat.cast_add,Nat.cast_one,mul_add_one,←add_assoc] using
    T (orbitExact S T n)

private theorem orbitCofinal {β z : O} {k : ℕ} (hz : z < ε_ (β+levelPow (k+1))) :
    ∃ n : ℕ, z < ε_ (β+levelPow k*((n+1:ℕ):O)) ∧
      ε_ (β+levelPow k*((n+1:ℕ):O)) < ε_ (β+levelPow (k+1)) := by
  let F (a : O) := ε_ (β+levelPow k*a)
  have norm : Order.IsNormal F :=
    (isNormal_veblen 1).comp ((isNormal_add_right β).comp (isNormal_mul_right (levelPow_pos k)))
  have e : F ω = ε_ (β+levelPow (k+1)) := by
    change ε_ (β+levelPow k*ω) = ε_ (β+levelPow (k+1))
    simp only [levelPow,pow_succ]
  obtain ⟨a,ha,hza⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).1 (e ▸ hz)
  obtain ⟨n,hn⟩ := lt_omega0.1 ha
  have h1 : a < ((n+1:ℕ):O) := by rw [hn,Nat.cast_add,Nat.cast_one]; exact lt_add_one _
  exact ⟨n,hza.trans (norm.strictMono h1),
    (norm.strictMono (natCast_lt_omega0 (n+1))).trans_eq e⟩

private theorem levelStep_cover {c k : ℕ} {a b : O}
    (ab : a<b) (h2 : nativeRows 2 a b)
    (h1 : nativeRows 1 a (b+((k+1:ℕ):O))) (hc : pattern 2 c)
    {z u : O} (hz : z<b) (f : AboveCover nativeRows c a z) (hu : u<a) :
    AboveCover nativeRows (levelStep k c) u (b+(k:O)) := by
  have q : b+(k:O) ≤ b+((k+1:ℕ):O) := by rw [Nat.cast_add,Nat.cast_one,←add_assoc]; exact le_self_add
  have hr : nativeRows 1 a (b+(k:O)) :=
    RnUpperWitness.rows1_between' nativeR (ab.le.trans le_self_add) q h1
  have inside : ∃ g : Fin (size (payload k c)) → O, covers nativeRows 2 (payload k c) g ∧
      ∀ i, a < g i ∧ g i < b := by
    by_cases hk : k=0
    · have hz1 : z+1<b := by
        rcases (Order.add_one_le_of_lt hz).lt_or_eq with h | h
        · exact h
        · exact False.elim (RnSigmaExactUnconditional.not_rows2_succ_right nativeR
            (h.symm ▸ ab) (h.symm ▸ h2))
      have az : a<z+1 := by
        obtain ⟨g,hg,hb⟩ := f
        have h : a<z := (hb ⟨0,hc.1⟩).1.trans_le (hb ⟨0,hc.1⟩).2
        exact h.trans (lt_add_one _)
      obtain ⟨g,hg,hb⟩ := extend_inside f az
      rw [payload,if_pos hk]
      exact ⟨g,hg,fun i => ⟨(hb i).1,(hb i).2.trans_lt hz1⟩⟩
    · obtain ⟨g,hg,hb⟩ := f
      rw [payload,if_neg hk]
      exact ⟨g,hg,fun i => ⟨(hb i).1,(hb i).2.trans_lt hz⟩⟩
  obtain ⟨g,hg,hb⟩ := inside
  obtain ⟨w,hw,w0,wT⟩ := outer_cover (m:=k) hg (fun i => (hb i).1)
    (fun i => (hb i).2) ab h2 hr le_rfl
  unfold levelStep
  refine ⟨w,hw,?_⟩
  intro i
  have hi : i.val<size (payload k c)+k+2 := by simpa only [layer_size] using i.isLt
  have alo : a≤w i := w0 ▸ hw.1.monotone (Nat.zero_le _)
  exact ⟨hu.trans_le alo,
    (hw.1.monotone (show i.val≤size (payload k c)+k+1 by omega)).trans wT⟩

private theorem levelIterates {c k : ℕ} {β a b : O} (S : ExactAtom c β)
    (T : ∀ {d γ}, ExactAtom d γ → LevelAtom (levelStep k d) (γ+levelPow k) k)
    (ab : a<b) (h2 : nativeRows 2 a b) (h1 : nativeRows 1 a (b+((k+1:ℕ):O)))
    (fit : ∃ y<b, AboveCover nativeRows c a y) :
    ∀ n, ∃ y<b, AboveCover nativeRows (orbit k c n) a y := by
  intro n
  induction n with
  | zero => exact fit
  | succ n ih =>
    obtain ⟨z,hz,hc⟩ := ih
    have l : b+(k:O)<b+((k+1:ℕ):O) := (add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self k)
    have rise : ∀ u<a, ∃ y<a, AboveCover nativeRows (levelStep k (orbit k c n)) u y := by
      intro u hu
      exact (aboveCover_ex nativeR _).reflect nativeR h1 hu ⟨_,l,
        levelStep_cover ab h2 h1 (orbitExact S T n).good hz hc hu⟩
    exact (aboveCover_ex nativeR _).lift nativeR h2 rise a ab

private theorem layerTop {E : O} {c m : ℕ} (D : Data nativeRows E) (A : AvoidSupply nativeRows E)
    (hc : pattern 2 c) (hz : HasZeroEdge c) (ht : canonicalValue 2 c<E)
    (tail : nativeRows 1 (E*ω) (E*(ω+1)+(m:O))) :
    canonicalValue 2 (layer c m) ≤ E*(ω+1)+(m:O) := by
  obtain ⟨⟨f,hf,hpos,hTop⟩,_⟩ := positiveTop_of_zeroEdge hc hz
  have cap : ∀ i, f i ≤ canonicalValue 2 c := fun i => hTop.2 ⟨i,rfl⟩
  have inner := D.cover_in_finite nativeR hf hpos (by decide : 1≤1) cap
  simp only [Nat.cast_one,mul_one] at inner
  obtain ⟨g,hg,hgb⟩ := aboveCover_shift nativeR
    (by simpa only [Nat.cast_one,mul_one] using D.iso A nativeR (by decide : 1≤1))
    ht inner
  have hG (i) : g i < E*(ω+1) := (hgb i).2.trans_lt (by
    rw [mul_add_one]; exact (add_lt_add_iff_left _).2 ht)
  have hab : E*ω < E*(ω+1) := by rw [mul_add_one];exact lt_add_of_pos_right _ D.pos
  have hp : nativeRows 2 (E*ω) (E*(ω+1)) := by
    rw [mul_add_one]; exact pair_of_cover_supply nativeR D A
  obtain ⟨w,hw,_,he⟩ := outer_cover (c:=c) (m:=m) hg (fun i => (hgb i).1) hG hab hp tail le_rfl
  have H : IsGreatest (Set.range w) (w (layerLast c m)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    have j : i.val < size c+m+2 := by simpa only [layer_size] using i.isLt
    exact hw.1.monotone (show i.val≤size c+m+1 by omega)
  have val := codeValue_valueIs nativeR (layer_pattern hc m)
  rw [codeValue_eq_canonical nativeR (layer_pattern hc m)] at val
  exact (val.2 ⟨w,hw,H⟩).trans he

private theorem layer_lower_level {c k : ℕ} {β : O} (S : ExactAtom c β)
    (T : ∀ {d γ}, ExactAtom d γ → LevelAtom (levelStep k d) (γ+levelPow k) k) :
    ε_ (β+levelPow (k+1)) ≤ valueIndex (asValue (layer c (k+1)) (layer_pattern S.good _)) := by
  let p := layer_pattern S.good (k+1)
  let v := asValue (layer c (k+1)) p
  have hv := codeValue_valueIs nativeR p
  rw [codeValue_eq_canonical nativeR p] at hv
  obtain ⟨⟨f,hf,hT⟩,_⟩ := hv
  let a := f (layerFirst c (k+1))
  let b := f (layerPairEnd c (k+1))
  have ab : a<b := hf.1 (show 0<size c+1 by omega)
  have r2 := hf.2 2 le_rfl _ _ (layer_pair c (k+1))
  have hgap : b+((k+1:ℕ):O) ≤ f (layerLast c (k+1)) := by
    let q (n : ℕ) (h : n ≤ k+1) : Fin (size (layer c (k+1))) :=
      ⟨size c+1+n,by rw [layer_size];omega⟩
    have g : ∀ n (h:n≤k+1), b+(n : O) ≤ f (q n h) := by
      intro n
      induction n with
      | zero => intro h; simp [b,q,layerPairEnd]
      | succ n ih =>
        intro h
        have h' : n≤k+1 := by omega
        have lt : q n h' < q (n+1) h := by change size c+1+n < size c+1+(n+1);omega
        exact (show b+((n+1 : ℕ):O) ≤ f (q (n+1) h) by
          rw [Nat.cast_add,Nat.cast_one,←add_assoc]
          exact Order.add_one_le_of_lt ((ih h').trans_lt (hf.1 lt)))
    have eq : q (k+1) le_rfl = layerLast c (k+1) := Fin.ext (by
      change size c+1+(k+1)=size c+(k+1)+1
      omega)
    exact eq ▸ g (k+1) le_rfl
  have h1 : nativeRows 1 a (b+((k+1:ℕ):O)) :=
    RnUpperWitness.rows1_between' nativeR (ab.le.trans le_self_add) hgap
      (hf.2 1 (by decide) _ _ (layer_span c (k+1)))
  have fit : ∃ z<b, AboveCover nativeRows c a z := by
    let j : Fin (size c) := ⟨size c-1,Nat.sub_lt S.good.1 Nat.one_pos⟩
    let g := f ∘ intoLayer c (k+1)
    have hg : covers nativeRows 2 c g := inner_cover hf
    have hJ := j.isLt
    refine ⟨g j,hf.1 (show j.val+1 < size c+1 by omega),g,hg,?_⟩
    intro i
    exact ⟨hf.1 (show 0 < i.val+1 by omega),hg.1.monotone
      (show i.val≤size c-1 by have := i.isLt;omega)⟩
  apply le_of_forall_lt
  intro z hz
  obtain ⟨n,hzn,_⟩ := orbitCofinal hz
  obtain ⟨u,hu,co⟩ := levelIterates S T ab r2 h1 fit (n+1)
  let Y := orbitExact S T (n+1)
  have l : (asValue (orbit k c (n+1)) Y.good).val ≤ v.val :=
    (code_top_le_of_above Y.good co).trans (hu.le.trans (hT.2 ⟨_,rfl⟩))
  have le := (valueIndex_le_iff _ _).2 l
  rw [Y.index] at le
  exact hzn.trans_le le

private theorem layerNext {c k : ℕ} {β : O} (S : ExactAtom c β)
    (T : ∀ {d γ}, ExactAtom d γ → LevelAtom (levelStep k d) (γ+levelPow k) k) :
    LevelAtom (levelStep (k+1) c) (β+levelPow (k+1)) (k+1) := by
  let γ := β+levelPow (k+1)
  let E : O := ε_ γ
  have cof : CofinalReach nativeRows E k := by
    intro z hz
    obtain ⟨n,hzn,hn⟩ := orbitCofinal hz
    let L := orbitLevel S T n
    exact ⟨_,hzn,hn,L.data,L.avoid,by simpa only [mul_add_one] using L.tail⟩
  have C : CofinalPairData nativeRows E := by
    intro d hd
    obtain ⟨e,he,hE,De,Ae,_⟩ := cof d hd
    exact ⟨e,he,hE,De,Ae⟩
  let D := data_of_cofinal nativeR (Ordinal.epsilon_pos γ) (RnSigmaExactUnconditional.eps_ap γ) C
  let A := avoid_of_cofinal C
  have tail : nativeRows 1 (E*ω) (E*(ω+1)+((k+1:ℕ):O)) := by
    apply finiteStrip_all nativeR D A (RnSigmaExactUnconditional.eps_mul_principal _)
      (RnSigmaOmegaOmega.add_one_lt_epsilon (omega0_lt_epsilon _))
    intro j hj d hd
    obtain ⟨e,he,heE,De,Ae,r⟩ := cof d hd
    exact ⟨e,he,heE,De,Ae,RnUpperWitness.rows1_between' nativeR
      (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2
        (show (j:O)≤(k:O) by exact_mod_cast (show j≤k by omega))) r⟩
  have ht : canonicalValue 2 c < E := by
    apply S.cap.trans_le
    exact (veblen_right_strictMono 1).monotone ((add_le_add_iff_left _).2
      (Order.one_le_iff_pos.2 (levelPow_pos _)))
  have hi := layer_lower_level S T
  have top := layerTop D A S.good S.positive ht tail
  let p := layer_pattern S.good (k+1)
  let v := asValue (layer c (k+1)) p
  have fi : (ω : O)^valueIndex v = valueIndex v := by
    apply side_edge_epsilon (k:=size c+1) p
    · rw [layer_size];omega
    · omega
    · exact layer_pair _ _
    · rw [layer_size,show size c+(k+1)+2-1=size c+(k+1)+1 by omega]
      exact layer_span _ _
  obtain ⟨q,hq⟩ := epsilon_in_range fi
  have bound : canonicalValue 2 (layer c (k+1)) < ε_ (γ+1) := by
    apply top.trans_lt
    apply RnUpperWitness.add_nat_lt
      (fun _ ho => RnSigmaOmegaOmega.add_one_lt_epsilon ho)
      (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ γ)
  have up : valueIndex v < ε_ (γ+1) := (RnIndexCalibration.valueIndex_le_val v).trans_lt bound
  have low : E ≤ valueIndex v := hi
  rw [←hq] at low up
  have loγ := (veblen_right_strictMono 1).le_iff_le.1 low
  have upγ := (veblen_right_strictMono 1).lt_iff_lt.1 up
  have hqγ : q=γ := le_antisymm (Order.lt_add_one_iff.1 upγ) loγ
  have exactI : valueIndex v=E := hq.symm.trans (congrArg (veblen 1) hqγ)
  unfold levelStep payload
  rw [if_neg (Nat.succ_ne_zero k)]
  refine ⟨⟨p,?_ ,exactI,bound⟩,D,A,tail⟩
  refine ⟨size c+1,by omega,by rw [layer_size];omega,?_⟩
  exact (layer_rel (by decide) (by decide) (by omega : 0<size c+(k+1)+2)
    (by omega : size c+1<size c+(k+1)+2)).2 (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))

theorem uniform_finite_level (k : ℕ) :
    ∀ {c β}, ExactAtom c β → LevelAtom (levelStep k c) (β+levelPow k) k := by
  induction k with
  | zero => exact fun S => levelZero S
  | succ k ih => exact fun S => layerNext S ih

theorem levelPow_eq (m : ℕ) : levelPow m = (ω : O)^(m:O) := by
  induction m with
  | zero => simp [levelPow]
  | succ m ih =>
    calc levelPow (m+1) = levelPow m * ω := pow_succ _ _
      _ = (ω : O)^((m+1 : ℕ):O) := by rw [ih,Nat.cast_succ,opow_add,opow_one]

def atomList (c : ℕ) : List ℕ → ℕ
  | [] => c
  | m::L => levelStep m (atomList c L)

theorem atomList_exact {c : ℕ} {β : O} (S : ExactAtom c β) : ∀ L,
    ExactAtom (atomList c L) (β+RnSigmaOmegaOmega.idx L)
  | [] => by simpa [atomList,RnSigmaOmegaOmega.idx] using S
  | m::L => by
    simpa only [atomList,RnSigmaOmegaOmega.idx,levelPow_eq,add_assoc] using
      (uniform_finite_level m (atomList_exact S L)).exactAtom

open EffectiveSelfIndexedEpsilon

private noncomputable abbrev blockIndex : O := (ω : O)^ω+(ω : O)^ω
noncomputable abbrev blockEnd : O := ε_ blockIndex

private theorem firstBlock_lt : (ω : O)^ω < segmentTop := by
  obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
  exact ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon a)).trans_eq
    ((omega0_opow_epsilon a).trans ea)

theorem blockEnd_lt_top : blockEnd < segmentTop := by
  have hp : IsPrincipal (·+·) segmentTop := top_power_fixed ▸ isPrincipal_add_omega0_opow _
  exact ((veblen_right_strictMono 1) (hp firstBlock_lt firstBlock_lt)).trans_eq top_epsilon_fixed

def suffixCode : Code → Code
  | .node _ _ r => r
  | _ => .zero

private theorem suffix_spec {i : Code} (hi : i.Good) (lo : (ω : O)^ω ≤ eval i)
    (h : eval i < blockIndex) :
    (suffixCode i).Good ∧ eval (suffixCode i) < (ω : O)^ω ∧
      eval i = (ω : O)^ω + eval (suffixCode i) := by
  let d : O := eval i-(ω : O)^ω
  have eq : (ω : O)^ω+d=eval i := Ordinal.add_sub_cancel_of_le lo
  have hd : d < (ω : O)^ω := (add_lt_add_iff_left _).1 (eq ▸ h)
  obtain ⟨r,hr,er⟩ := represent_below_top d (hd.trans firstBlock_lt)
  let j : Code := .node DotCompilerFiniteEpsAtoms.omegaSyntax 1 r
  have ji : eval j = eval i := by
    simp only [j,eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval,Nat.cast_one,mul_one,er,eq]
  have jg : j.Good := by
    refine ⟨DotCompilerFiniteEpsAtoms.omegaSyntax_good,hr,by decide,?_ ,?_⟩
    · rwa [DotCompilerFiniteEpsAtoms.omegaSyntax_eval,er]
    · simp [DotCompilerFiniteEpsAtoms.omegaSyntax,Code.IsAtom]
  have ee := (semantic_lt_and_eq _ _ hi jg).2.1 ji.symm
  have se : suffixCode i = r := by rw [ee];rfl
  rw [se]
  exact ⟨hr,er.symm ▸ hd,eq.symm.trans (congrArg ((ω : O)^ω+·) er.symm)⟩

def blockAlphabet (i : Code) : ℕ :=
  if less i edgeIndexSyntax then cnfAlphabet i else atomList edgeCode (readCnf (suffixCode i))

theorem blockAtom {i : Code} (hi : i.Good) (h : eval i < blockIndex) :
    ∃ p : pattern 2 (blockAlphabet i),
      valueIndex (asValue (blockAlphabet i) p) = eval (.eps i) := by
  have cmp : less i edgeIndexSyntax = true ↔ eval i < (ω : O)^ω := by
    rw [(semantic_lt_and_eq i _ hi edgeIndexSyntax_good).1,edgeIndexSyntax_eval]
  by_cases h1 : eval i < (ω : O)^ω
  · simpa only [blockAlphabet,if_pos (cmp.2 h1)] using cnf_atom hi h1
  · obtain ⟨hg,hl,eq⟩ := suffix_spec hi (le_of_not_gt h1) h
    have e := readCnf_spec (suffixCode i) hg hl
    have P := atomList_exact edge_exact (readCnf (suffixCode i))
    have nn : ¬ less i edgeIndexSyntax = true := fun q => h1 (cmp.1 q)
    have hc : blockAlphabet i = atomList edgeCode (readCnf (suffixCode i)) := if_neg nn
    have H : pattern 2 (blockAlphabet i) := hc.symm ▸ P.good
    refine ⟨H,?_⟩
    rw [show asValue (blockAlphabet i) H = asValue _ P.good from
      Subtype.ext (congrArg (canonicalValue 2) hc),P.index,e,eval,eq]

def compileBlock : Code → ℕ := compile blockAlphabet

theorem compileBlock_exact : ExactBelow compileBlock blockEnd := by
  apply compile_from_atoms (blockEnd_lt_top.trans
    RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer).le
  intro i hi h
  exact blockAtom hi ((veblen_right_strictMono 1).lt_iff_lt.1 h)

theorem covers_blockEnd {x : O} (hx : x < blockEnd) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ hc : pattern 2 (compileBlock t), valueIndex (asValue (compileBlock t) hc) = x := by
  obtain ⟨t,hg,he⟩ := represent_below_top x (hx.trans blockEnd_lt_top)
  exact ⟨t,hg,he,he ▸ compileBlock_exact t hg (he.symm ▸ hx)⟩

#print axioms orbitCofinal
#print axioms layer_lower_level
#print axioms uniform_finite_level
#print axioms compileBlock_exact
#print axioms covers_blockEnd
end LogicUnity.CrossRepo.DotCompilerFiniteLevel
