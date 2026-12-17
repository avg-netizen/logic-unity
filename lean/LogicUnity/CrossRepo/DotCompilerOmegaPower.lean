import LogicUnity.CrossRepo.DotCompilerSerialAll
import LogicUnity.CrossRepo.RnCarlsonRecurrence

/-! Preserving the second row inside the root wrapper lets Carlson's
second recurrence compute its least top, not just bound it. -/
namespace LogicUnity.CrossRepo.DotCompilerOmegaPower

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnCodedMinima RnCanonicalValueLimit RnKappaIndex
open UnitNotationCompilerPowOmega DotCompilerSerialAll RnKappaRecursion RnCarlsonRecurrence
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

def rootWrap (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c+1) fun k i j =>
    decide (i = j ∨ (k = 1 ∧ i = 0)) ||
      (decide (0 < i ∧ 0 < j) && rawRowBit c k (i-1) (j-1))

theorem wrap_size (c : ℕ) : size (rootWrap c) = size c+1 := size_encodeMatrix _ _ _

theorem wrap_rel {c k i j : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c+1) (hj : j < size c+1) :
    rel (rootWrap c) k i j ↔
      i = j ∨ (k = 1 ∧ i = 0) ∨ (0 < i ∧ 0 < j ∧ rel c k (i-1) (j-1)) := by
  rw [rootWrap,rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,rawRowBit_spec _ _ _ _ (by omega : k ≠ 0)]
  tauto

private theorem wrap_refl {c k i : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2) (hi : i < size c+1) :
    rel (rootWrap c) k i i := (wrap_rel hp hk hi hi).2 (Or.inl rfl)

private theorem wrap_order {c k i j : ℕ} (hc : pattern 2 c) (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c+1) (hj : j < size c+1) (r : rel (rootWrap c) k i j) : i ≤ j := by
  rcases (wrap_rel hp hk hi hj).1 r with rfl | ⟨_,rfl⟩ | ⟨ip,jp,e⟩
  · rfl
  · omega
  · have h := pattern_rel_le hc k hk (by omega : i-1<size c) (by omega : j-1<size c) e
    omega

theorem wrap_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (rootWrap c) := by
  refine ⟨by rw [wrap_size]; omega,?_⟩
  intro k hk x hx y hy z hz
  rw [wrap_size] at hx hy hz
  have kp : 1 ≤ k+1 := by omega
  have kl : k+1 ≤ 2 := by omega
  have before {a b : ℕ} (ha : a<size c+1) (hb : b<size c+1)
      (r : rel (rootWrap c) k a b) : a ≤ b := by
    by_cases h : k=0
    · simpa [h,rel] using r
    · exact wrap_order hc (by omega) (by omega) ha hb r
  have unroll {a b : ℕ} (ha : a<size c+1) (hb : b<size c+1) (ap : 0 < a) (bp : 0 < b)
      (r : rel (rootWrap c) k a b) : rel c k (a-1) (b-1) := by
    by_cases h : k=0
    · have e := before ha hb r
      simpa [h,rel] using Nat.sub_le_sub_right e 1
    · rcases (wrap_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) ha hb).1 r with rfl | ⟨_,rfl⟩ | ⟨_,_,e⟩
      · have e := (hc.2 (k-1) (by omega) (a-1) (by omega) (a-1) (by omega) (a-1) (by omega)).1
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at e
      · omega
      · exact e
  refine ⟨wrap_refl kp kl hx, ?_, ?_, ?_⟩
  · intro r
    by_cases h : k=0
    · simpa [h,rel] using wrap_order hc kp kl hx hy r
    · rcases (wrap_rel kp kl hx hy).1 r with rfl | ⟨e,_⟩ | ⟨xp,yp,e⟩
      · exact wrap_refl (by omega) (by omega) hx
      · omega
      · exact (wrap_rel (by omega) (by omega) hx hy).2 (Or.inr (Or.inr
          ⟨xp,yp,(hc.2 k hk (x-1) (by omega) (y-1) (by omega) (y-1) (by omega)).2.1 e⟩))
  · intro l m
    rcases (wrap_rel kp kl hx hy).1 l with rfl | ⟨e,rfl⟩ | ⟨xp,yp,r⟩
    · exact m
    · exact (wrap_rel kp kl hx hz).2 (Or.inr (Or.inl ⟨e,rfl⟩))
    · rcases (wrap_rel kp kl hy hz).1 m with rfl | ⟨_,rfl⟩ | ⟨_,zp,t⟩
      · exact l
      · omega
      · exact (wrap_rel kp kl hx hz).2 (Or.inr (Or.inr
          ⟨xp,zp,(hc.2 k hk (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.1 r t⟩))
  · intro a b e
    rcases (wrap_rel kp kl hx hz).1 e with e | e | ⟨xp,zp,r⟩
    · have eq : x=y := by have := before hx hy a; have := before hy hz b; omega
      rw [eq]
      exact wrap_refl kp kl hy
    · exact (wrap_rel kp kl hx hy).2 (Or.inr (Or.inl e))
    · have yp : 0 < y := xp.trans_le (before hx hy a)
      have rr := (hc.2 k hk (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.2
        (unroll hx hy xp yp a) (unroll hy hz yp zp b) r
      exact (wrap_rel kp kl hx hy).2 (Or.inr (Or.inr ⟨xp,yp,rr⟩))

private theorem value_spec {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← codeValue_eq_canonical hR hc]
  exact codeValue_valueIs hR hc

/-- Minimum among covers which leave room for a new root, i.e. whose
first coordinate (and therefore all coordinates) is positive. -/
def PositiveTop (c : ℕ) (a : O) : Prop :=
  (∃ w : Fin (size c) → O, covers rows 2 c w ∧ (∀ i, 0 < w i) ∧ IsGreatest (Set.range w) a) ∧
  ∀ w : Fin (size c) → O, covers rows 2 c w → (∀ i, 0 < w i) →
    ∀ t, IsGreatest (Set.range w) t → a ≤ t

theorem positiveTop_of_zeroEdge {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    PositiveTop c (canonicalValue 2 c) := by
  obtain ⟨j,hjp,hjs,e⟩ := hz
  have pos {w : Fin (size c) → O} (hw : covers rows 2 c w) : ∀ i, 0 < w i := by
    intro i
    let z : Fin (size c) := ⟨0,hc.1⟩
    have h0 : 0 < w z := by
      by_contra! hn
      have e0 := le_antisymm hn (zero_le (a:= w z))
      have hj := hw.1 (show z < ⟨j,hjs⟩ from hjp)
      have hr := hw.2 1 (by decide) z ⟨j,hjs⟩ e
      rw [e0] at hj hr
      exact Ordinal.omega0_pos.not_ge (omega0_le_of_rows1_lt hR hj
        (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0)) hr)
    exact h0.trans_le (hw.1.monotone (Nat.zero_le _))
  obtain ⟨⟨w,hw,ht⟩,hmin⟩ := value_spec hc
  exact ⟨⟨w, hw,pos hw,ht⟩,fun v hv _ t ht => hmin ⟨v,hv,ht⟩⟩

def rootIndex (c : ℕ) : Fin (size (rootWrap c)) :=
  ⟨0, by rw [wrap_size]; omega⟩

def embed (c : ℕ) (i : Fin (size c)) : Fin (size (rootWrap c)) :=
  ⟨i.val+1, by rw [wrap_size]; omega⟩

theorem embed_edge {c k : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2) (i j : Fin (size c))
    (e : rel c k i j) : rel (rootWrap c) k (embed c i) (embed c j) := by
  have hi : i.val+1 < size c+1 := by omega
  have hj : j.val+1 < size c+1 := by omega
  apply (wrap_rel hp hk hi hj).2
  exact Or.inr (Or.inr ⟨by omega,by omega,by simpa only [Nat.add_sub_cancel] using e⟩)

theorem root_edge (c : ℕ) (i : Fin (size c)) :
    rel (rootWrap c) 1 (rootIndex c) (embed c i) :=
  (wrap_rel (by decide) (by decide) (by omega : 0 < size c+1)
    (Nat.add_lt_add_right i.isLt 1)).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))

private theorem shift_cover {c : ℕ} {κ L : O} (hκ : Min1 (rows 1) κ)
    (hL : IsLh (rows 1) κ L) (w : Fin (size c) → O) (hw : covers rows 2 c w)
    (hp : ∀ i, 0 < w i) (hb : ∀ i, κ + w i ≤ L) :
    ∃ f : Fin (size (rootWrap c)) → O, covers rows 2 (rootWrap c) f ∧
      f (rootIndex c) = κ ∧ ∀ i, f (embed c i) = κ+w i := by
  let f (x : Fin (size (rootWrap c))) : O :=
    if h : x.val = 0 then κ
    else κ + w ⟨x.val-1, by have b : x.val < size c+1 := (by simpa only [wrap_size] using x.isLt); omega⟩
  have hf : StrictMono f := by
    intro x y h
    have hh : x.val < y.val := h
    have hn : y.val ≠ 0 := by omega
    by_cases hz : x.val = 0
    · simpa only [f,dif_pos hz,dif_neg hn] using lt_add_of_pos_right κ (hp ⟨y.val-1,by
        have b : y.val < size c+1 := (by simpa only [wrap_size] using y.isLt); omega⟩)
    · simp only [f,dif_neg hz,dif_neg hn]
      exact (add_lt_add_iff_left κ).2 (hw.1 (show x.val-1 < y.val-1 by omega))
  refine ⟨f,⟨hf,?_⟩,by simp only [f,rootIndex,dif_pos rfl],?_⟩
  · intro k hk x y e
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact hf.monotone (show x ≤ y from e)
    have hx : x.val < size c+1 := by simpa only [wrap_size] using x.isLt
    have hy : y.val < size c+1 := by simpa only [wrap_size] using y.isLt
    rcases (wrap_rel kp hk hx hy).1 e with he | ⟨rfl,hr⟩ | ⟨xp,yp,ex⟩
    · obtain rfl : x=y := Fin.ext he
      exact row_reflexive hR kp hk _
    · by_cases hy0 : y.val=0
      · obtain rfl : x=y := Fin.ext (hr.trans hy0.symm)
        exact row_reflexive hR (by decide) (by decide) _
      · simp only [f,dif_pos hr,dif_neg hy0]
        exact (laws hR).between hL.1 le_self_add (hb _)
    · let i : Fin (size c) := ⟨x.val-1,by omega⟩
      let j : Fin (size c) := ⟨y.val-1,by omega⟩
      have hx0 : x.val ≠ 0 := by omega
      have hy0 : y.val ≠ 0 := by omega
      have e' := hw.2 k hk i j ex
      have ij : w i ≤ w j := presented_row_le hR hk e'
      have iso := min1_shift_iff hR hκ (hp i) ij
      simp only [f,dif_neg hx0,dif_neg hy0]
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact iso.1.2 e'
      · exact iso.2.2 e'
  · intro i
    simp only [f,embed,dif_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]

private theorem lift_lower {c : ℕ} {κ L : O} (hκ : Min1 (rows 1) κ) (hL : IsLh (rows 1) κ L)
    (f : Fin (size (rootWrap c)) → O) (hf : covers rows 2 (rootWrap c) f)
    (hr : κ ≤ f (rootIndex c)) (hout : rows 1 κ (f (rootIndex c))) :
    ∃ w : Fin (size c) → O, covers rows 2 c w ∧ (∀ i, 0 < w i) ∧
      ∀ i, κ + w i = f (embed c i) ∧ f (embed c i) ≤ L := by
  let w (i : Fin (size c)) := f (embed c i)-κ
  have lt (i : Fin (size c)) : κ < f (embed c i) :=
    hr.trans_lt (hf.1 (show (0 : ℕ) < i.val+1 by omega))
  have eq (i : Fin (size c)) : κ+w i = f (embed c i) := Ordinal.add_sub_cancel_of_le (lt i).le
  have pos (i : Fin (size c)) : 0 < w i := by
    by_contra! h
    have zz := le_antisymm h (zero_le (a:= w i))
    exact (lt i).not_ge (by rw [←eq i,zz,add_zero])
  have sm : StrictMono w := by
    intro i j he
    apply (add_lt_add_iff_left κ).1
    rw [eq,eq]
    exact hf.1 (Nat.add_lt_add_right he 1)
  refine ⟨w,⟨sm,?_⟩,pos,fun i => ⟨eq i,?_⟩⟩
  · intro k hk i j he
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact sm.monotone (show i ≤ j from he)
    have fedge := hf.2 k hk (embed c i) (embed c j) (embed_edge hp hk i j he)
    have fxy := presented_row_le hR hk fedge
    rw [←eq i,←eq j] at fedge fxy
    have hwxy := (add_le_add_iff_left κ).1 fxy
    have iso := min1_shift_iff hR hκ (pos i) hwxy
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · exact iso.1.1 fedge
    · exact iso.2.1 fedge
  · exact hL.2 ((laws hR).trans hout (hf.2 1 (by decide) _ _ (root_edge c i)))

/-- If the shifted tail has least positive top lhVal β, the wrapper
has exact index ω^β. Only the target-index admission bound is needed. -/
theorem wrap_exact {c : ℕ} (hc : pattern 2 c) {β : O}
    (hβ : (ω : O)^β < canonicalAnswer 2)
    (hpos : PositiveTop c (lhVal β)) :
    canonicalValue 2 (rootWrap c) = lhVal ((ω : O)^β) := by
  let α : O := ω^β
  let κ := kappaVal rows α
  have hn : β < canonicalAnswer 2 :=
    (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_lt hβ
  have recEq : lhVal α = κ + lhVal β := secondRecurrence_lhVal hR β hβ
  have hk := kappaVal_spec hR hβ
  have hd := wrap_pattern hc
  obtain ⟨⟨w, hw, hp, ht⟩, hmin⟩ := hpos
  have hm (i : Fin (size c)) : κ + w i ≤ lhVal α :=
    (add_le_add_iff_left κ).2 (ht.2 ⟨_,rfl⟩) |>.trans_eq recEq.symm
  obtain ⟨y,hy,hroot,hinside⟩ := shift_cover hk.1 hk.2.1 w hw hp hm
  have htop : IsGreatest (Set.range y) (lhVal α) := by
    refine ⟨?_,?_⟩
    · obtain ⟨i,hi⟩ := ht.1
      exact ⟨embed c i, (hinside i).trans (by rw [hi,recEq])⟩
    · rintro _ ⟨i,rfl⟩
      by_cases hz : i.val=0
      · obtain rfl : i = rootIndex c := Fin.ext hz
        exact hroot ▸ kappaVal_le_lhVal hR hβ
      · have b : i.val < size c+1 := by simpa only [wrap_size] using i.isLt
        let j : Fin (size c) := ⟨i.val-1,by omega⟩
        have e : embed c j = i := Fin.ext (by change i.val-1+1=i.val; omega)
        rw [←e,hinside]
        exact hm j
  have upper := (value_spec hd).2 ⟨y,hy,htop⟩
  apply le_antisymm upper
  by_contra! below
  obtain ⟨⟨f,hf,htf⟩,_⟩ := value_spec hd
  let x := f (rootIndex c)
  have xCore : x < Alexander313.Carlson.coreBound :=
    (htf.2 ⟨_,rfl⟩).trans_lt (below.trans (lhVal_lt_coreBound hβ))
  obtain ⟨lam,hlam,hlx,hxl⟩ := exists_kappaIndex_component_of_lt_coreBound hR xCore
  let l := kappaVal rows lam
  have lk := kappaVal_spec hR hlam
  have lroot : rows 1 l x := (laws hR).between lk.2.1.1 hlx hxl
  obtain ⟨v,hv,hvp,hshift⟩ := lift_lower lk.1 lk.2.1 f hf hlx lroot
  let j : Fin (size c) := ⟨size c-1,by have := hc.1; omega⟩
  have vt : IsGreatest (Set.range v) (v j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hv.1.monotone (show i.val ≤ j.val by change i.val ≤ size c-1; have := i.isLt; omega)
  have leV : lhVal β ≤ v j := hmin v hv hvp _ vt
  have low : l + lhVal β ≤ f (embed c j) := ((add_le_add_iff_left l).2 leV).trans_eq (hshift j).1
  have hlΛ : lam < α := by
    by_contra! h
    have he : κ ≤ l := by
      rcases h.lt_or_eq with hs | he
      · exact (kappaVal_strictMono hR hs hlam).le
      · change kappaVal rows α ≤ kappaVal rows lam; rw [he]
    have hle : lhVal α ≤ f (embed c j) := (recEq.trans_le (add_le_add he le_rfl)).trans low
    exact below.not_ge (hle.trans (htf.2 ⟨_,rfl⟩))
  have nz : 0 < lam := by
    by_contra! h
    have e := le_antisymm h (zero_le (a:=lam))
    have bad := (hshift j).2
    rw [e,lhVal_zero] at bad
    exact (hvp j).not_ge ((le_add_self.trans_eq (hshift j).1).trans bad)
  obtain ⟨γ,δ,e,hδ⟩ := exists_add_opow_last lam nz
  have hbδ : δ < β := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (hδ.trans_lt hlΛ)
  have eq : lhVal lam = l + lhVal δ := by
    have he := lhVal_add_opow hR (e ▸ hlam)
    rwa [←e] at he
  have bad : l+lhVal β ≤ l+lhVal δ := by
    rw [←eq]
    exact low.trans (hshift j).2
  exact (lhVal_strictMono hbδ hn).not_ge ((add_le_add_iff_left l).1 bad)

theorem positiveTop_diagonal {n : ℕ} (hn : 0 < n) :
    PositiveTop (tailCode n) (n : O) := by
  let c := tailCode n
  have hs : size c = n := tailCode_size n
  let f (j : Fin (size c)) : O := ((j.val+1 : ℕ) : O)
  have fc : covers rows 2 c f := by
    refine ⟨?_,?_⟩
    · intro i j h
      change ((i.val+1 : ℕ) : O) < ((j.val+1 : ℕ) : O)
      exact_mod_cast (Nat.add_lt_add_right h 1)
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [hR.1]
      change ((i.val+1 : ℕ) : O) ≤ ((j.val+1 : ℕ) : O)
      exact_mod_cast (Nat.add_le_add_right (show i.val ≤ j.val from e) 1)
    · have eq := (tailCode_rel hp hk (hs ▸ i.isLt) (hs ▸ j.isLt)).1 e
      obtain rfl : i=j := Fin.ext eq
      exact row_reflexive hR hp hk _
  let z : Fin (size c) := ⟨n-1,by rw [hs]; omega⟩
  have fe : f z = (n : O) := by
    change (((n-1)+1 : ℕ) : O) = (n : O)
    rw [Nat.sub_add_cancel hn]
  refine ⟨⟨f,fc,fun i => by change (0 : O) < ((i.val+1 : ℕ) : O); exact_mod_cast (Nat.succ_pos i.val), ⟨⟨z,fe⟩,?_⟩⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    have hi : i.val < n := by simpa only [tailCode_size] using i.isLt
    have h : i.val + 1 ≤ n := by omega
    change ((i.val+1 : ℕ) : O) ≤ (n : O)
    exact_mod_cast h
  · intro v hv hp t ht
    have low : ∀ i : ℕ, ∀ hi : i < size c, ((i+1 : ℕ) : O) ≤ v ⟨i,hi⟩ := by
      intro i; induction i with
      | zero =>
        intro h
        simpa using (Order.add_one_le_of_lt (hp ⟨0,h⟩))
      | succ i ih =>
        intro h
        have h' : i < size c := (Nat.lt_succ_self i).trans h
        have l := (ih h').trans_lt (hv.1 (show (⟨i,h'⟩ : Fin (size c)) < ⟨i+1,h⟩ by exact Nat.lt_succ_self _))
        exact_mod_cast (Order.add_one_le_of_lt l)
    have l := low (n-1) z.isLt
    rw [Nat.sub_add_cancel hn] at l
    exact l.trans (ht.2 ⟨z,rfl⟩)

/-- Use a trimmed positive suffix for the infinite case; in the
finite case reserve exactly the required number of nonzero slots. -/
def omegaPowerCode (c : ℕ) : ℕ :=
  if h : (liveSources c).Nonempty then
    rootWrap (trim c ((liveSources c).min' h))
  else if size c = 1 then tailCode 2
  else rootWrap (tailCode (size c-1))

theorem omegaPower_correct {c : ℕ} (hc : pattern 2 c)
    (h : (ω : O)^(valueIndex (asValue c hc)) < canonicalAnswer 2) :
    pattern 2 (omegaPowerCode c) ∧
      canonicalValue 2 (omegaPowerCode c) = lhVal (ω^(valueIndex (asValue c hc))) := by
  unfold omegaPowerCode
  split
  · next hn =>
    let s := (liveSources c).min' hn
    have hm : s ∈ liveSources c := Finset.min'_mem _ hn
    have htrim := trim_pattern hc (mem_sources.1 hm).1
    refine ⟨wrap_pattern htrim, wrap_exact htrim h ?_⟩
    rw [lhVal_valueIndex]
    change PositiveTop (trim c s) (canonicalValue 2 c)
    rw [← trim_value hc hm (fun t ht => Finset.min'_le _ _ ht)]
    exact positiveTop_of_zeroEdge htrim (trim_hasZeroEdge hm)
  · next hn =>
    let n := size c-1
    have he : valueIndex (asValue c hc) = (n : O) := by
      have hn' : (n : O) < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0
        ((Ordinal.natCast_lt_omega0 n).le.trans (Ordinal.omega0_lt_epsilon 0).le)
      have eq : asValue c hc = ⟨lhVal (n : O),lhVal_mem hn'⟩ :=
        Subtype.ext (by
          change canonicalValue 2 c = lhVal (n : O)
          exact (diag_value hc hn).trans (lhVal_nat n).symm)
      rw [eq,valueIndex_lhVal hn']
    rw [he] at h ⊢
    split
    · next eq =>
      refine ⟨(tailCode_pureR1 (by decide)).1,?_⟩
      have n0 : n=0 := by simp [n,eq]
      rw [n0, Nat.cast_zero, opow_zero, lhVal_one, tailCode_canonicalValue (by decide : 0 < 2)]
      norm_num
    · next neq =>
      have hnpos : 0<n := by dsimp [n]; have := hc.1; omega
      have ht := (tailCode_pureR1 hnpos).1
      exact ⟨wrap_pattern ht, wrap_exact ht h (by rw [lhVal_nat]; exact positiveTop_diagonal hnpos)⟩

theorem omegaPower_index {c : ℕ} (hc : pattern 2 c)
    (h : (ω : O)^(valueIndex (asValue c hc)) < canonicalAnswer 2) :
    valueIndex (asValue (omegaPowerCode c) (omegaPower_correct hc h).1) =
      (ω : O)^(valueIndex (asValue c hc)) := by
  have e : asValue (omegaPowerCode c) (omegaPower_correct hc h).1 =
      ⟨lhVal (ω^(valueIndex (asValue c hc))),lhVal_mem h⟩ :=
    Subtype.ext (omegaPower_correct hc h).2
  rw [e,valueIndex_lhVal h]

#print axioms wrap_pattern
#print axioms positiveTop_of_zeroEdge
#print axioms wrap_exact
#print axioms positiveTop_diagonal
#print axioms omegaPower_index
end LogicUnity.CrossRepo.DotCompilerOmegaPower
