import LogicUnity.CrossRepo.RoadWeakBaseKpiAx
import LogicUnity.CrossRepo.RoadWeakBaseKpiThin

/-!
# WEAK BASE: the minimal bad sequence, in every model of Π¹₁-CA₀

* `Bad T E g`: g has its values in T and no pair i < j with (g i, g j) in E.
* **`leftmost`**: if a bad sequence exists in the model, there is a leftmost one: each bad sequence that agrees with it below n has at n at least its value. The only use of comprehension for ∀X θ is the set of the
  finite sequences that a bad sequence extends (`PiCA.one`).
* **`good_of`**: trees given by a label with finitely many values, leaves and three branches: every sequence of the model has a good pair.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Kpi
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open LogicUnity.CrossRepo.WeakBase RCA0

set_option autoImplicit false

def Bad (T E : Set 𝔐.N) (g : 𝔐.N → 𝔐.N) : Prop := (∀ i, g i ∈ T) ∧ ∀ i j, i < j → pair (g i) (g j) ∉ E

/-- s is a beginning of a bad sequence of the model. -/
def Ext (T E : Set 𝔐.N) (s : 𝔐.N) : Prop := ∃ X, ∃ f : IsFun X, Bad T E f.val ∧ ∀ i, i < len s → f.val i = ent s i

theorem ext_set (A : PiCA 𝔐) {T E : Set 𝔐.N} (hT : T ∈ 𝔐.sets) (hE : E ∈ 𝔐.sets) : {s | Ext T E s} ∈ 𝔐.sets := by
  let Q (s q : 𝔐.N) : Prop := q = pair (fst q) (snd q) ∧ fst q < len s ∧ snd q = ent s (fst q)
  have hQ : relSet Q ∈ 𝔐.sets := relSet_mem (by simp only [Q]; rdd)
  have e (s i y : 𝔐.N) : pair s (pair i y) ∈ relSet Q ↔ i < len s ∧ y = ent s i := by
    rw [mem_relSet]; simp only [Q, fst_pair, snd_pair, true_and]
  convert A.one hT hE hQ using 1
  ext s
  simp only [Set.mem_setOf_eq, Ext, Bad, e, and_assoc]
  exact exists_congr fun X => exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i y k => (h i k.1).trans k.2.symm, fun h i l => h i _ ⟨l, rfl⟩⟩

/-- **The leftmost bad sequence.** -/
theorem leftmost (A : PiCA 𝔐) {T E : Set 𝔐.N} (hT : T ∈ 𝔐.sets) (hE : E ∈ 𝔐.sets) (h : ∃ X, ∃ f : IsFun X, Bad T E f.val) :
    ∃ L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧ Bad T E L ∧
      ∀ n (g : 𝔐.N → 𝔐.N), Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) → Bad T E g → (∀ i, i < n → g i = L i) → L n ≤ g n := by
  have C := A.sigma
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ext T E (v 0) := (Sig0.mem (ext_set A hT hE) (.var 0)).of_iff fun _ => Iff.rfl
  have mk {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (b : Bad T E g) (n : 𝔐.N) : Ext T E (mkS n g) := by
    obtain ⟨X, f, e⟩ := fn_fun hg
    refine ⟨X, f, (funext e : f.val = g) ▸ b, fun i l => ?_⟩
    rw [(mkS_spec hg n).2.1] at l
    rw [e, (mkS_spec hg n).2.2 i l]
  let St (n s t : 𝔐.N) : Prop := Ext T E t ∧ len t = n + 1 ∧ ∀ i, i < n → ent t i = ent s i
  have hSt : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => St (v 0) (v 1) (v 2) := by simp only [St]; rdd [hS.ap1]
  let R (n s s' : 𝔐.N) : Prop := len s = n → St n s s' ∧ ∀ t, St n s t → ent s' n ≤ ent t n
  have hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2) :=
    (Fn.eqF (.len (.var 1)) (.var 0)).imp (hSt.and (all_sig0 C (R := fun v t => St (v 0) (v 1) t → ent (v 2) (v 0) ≤ ent t (v 0)) (by rdd [hSt.ap3])))
  have step (n s : 𝔐.N) (hs : Ext T E s) : ∃ s', Ext T E s' ∧ R n s s' := by
    by_cases l : len s = n
    swap
    · exact ⟨s, hs, fun h => absurd h l⟩
    obtain ⟨X, f, b, e⟩ := id hs
    have m := mkS_spec (fun_fn f) (n + 1)
    have t0 : St n s (mkS (n + 1) f.val) := ⟨mk (fun_fn f) b _, m.2.1, fun i k => (m.2.2 i (k.trans (lt_succ_self n))).trans (e i (l ▸ k))⟩
    obtain ⟨y, ⟨t, ht, rfl⟩, k⟩ := sig_least (P := fun y => ∃ t, St n s t ∧ ent t n = y) (Sig1.mk (R := fun v t => St n s t ∧ ent t n = v 0) (by rdd [hSt.ap3])) ⟨_, t0, rfl⟩
    exact ⟨t, ht.1, fun _ => ⟨ht, fun t' h' => not_lt.mp fun c => k _ c ⟨t', h', rfl⟩⟩⟩
  obtain ⟨X, f, b⟩ := h
  obtain ⟨F, q, q0, h⟩ := rec_ex hR hS (mk (fun_fn f) b 0) step
  have hq := fun_fn q
  have len_q : ∀ n, len (q.val n) = n := by
    refine strong1 (by rdd [hq.app1]) fun n ih => ?_
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · rw [q0]; exact (mkS_spec (fun_fn f) 0).2.1
    · exact ((h m).2 (ih m (lt_succ_self m))).1.2.1
  have st (n) : St n (q.val n) (q.val (n + 1)) ∧ ∀ t, St n (q.val n) t → ent (q.val (n + 1)) n ≤ ent t n := (h n).2 (len_q n)
  let L (i : 𝔐.N) : 𝔐.N := ent (q.val (i + 1)) i
  have hL : Fn fun v : Fin 1 → 𝔐.N => L (v 0) := by simp only [L]; rdd [hq.app1]
  have stay : ∀ n i, i < n → ent (q.val n) i = L i := by
    refine strong2 (R := fun n i => i < n → ent (q.val n) i = L i) (by rdd [hq.app1, hL.app1]) fun n ih i l => ?_
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · exact absurd l (not_lt_zero i)
    rcases (lt_succ _ _).mp l with k | rfl
    · rw [(st m).1.2.2 i k]; exact ih m (lt_succ_self m) i k
    · rfl
  refine ⟨L, hL, ⟨fun i => ?_, fun i j l => ?_⟩, fun n g hg bg e => ?_⟩
  · obtain ⟨X, f, b, e⟩ := (st i).1.1
    have h : f.val i = L i := e i (by rw [len_q]; exact lt_succ_self i)
    exact h ▸ b.1 i
  · obtain ⟨X, f, b, e⟩ := (st j).1.1
    have := b.2 i j l
    rwa [e j (by rw [len_q]; exact lt_succ_self j), e i (by rw [len_q]; exact l.trans (lt_succ_self j)), stay (j + 1) i (l.trans (lt_succ_self j))] at this
  · have m := mkS_spec hg (n + 1)
    have := (st n).2 (mkS (n + 1) g) ⟨mk hg bg _, m.2.1, fun i k => by rw [m.2.2 i (k.trans (lt_succ_self n)), e i k, stay n i k]⟩
    rwa [m.2.2 n (lt_succ_self n)] at this

/-- **Kruskal's theorem for trees with finitely many labels and three branches**, in every model of Π¹₁-CA₀. `c`: the label, below `B`; `Nd`: the trees with branches; the others are leaves. -/
theorem good_of (A : PiCA 𝔐) {T : Set 𝔐.N} (hT : T ∈ 𝔐.sets) {E : 𝔐.N → 𝔐.N → Prop} (hE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => E (v 0) (v 1))
    (tr : ∀ s t r, s ∈ T → t ∈ T → r ∈ T → E s t → E t r → E s r) {c k₁ k₂ k₃ : 𝔐.N → 𝔐.N} (hc : Fn fun v : Fin 1 → 𝔐.N => c (v 0)) (h₁ : Fn fun v : Fin 1 → 𝔐.N => k₁ (v 0))
    (h₂ : Fn fun v : Fin 1 → 𝔐.N => k₂ (v 0)) (h₃ : Fn fun v : Fin 1 → 𝔐.N => k₃ (v 0)) {B : 𝔐.N} (lB : ∀ t, t ∈ T → c t < B) {Nd : 𝔐.N → Prop}
    (leaf : ∀ s t, s ∈ T → t ∈ T → c s = c t → ¬ Nd t → E s t)
    (kid : ∀ t, t ∈ T → Nd t → ∀ k ∈ [k₁, k₂, k₃], k t ∈ T ∧ k t < t ∧ ∀ s, s ∈ T → E s (k t) → E s t)
    (cong : ∀ s t, s ∈ T → t ∈ T → c s = c t → Nd s → Nd t → E (k₁ s) (k₁ t) → E (k₂ s) (k₂ t) → E (k₃ s) (k₃ t) → E s t) : GoodPairs T E := by
  have C := A.sigma
  have eE (x y : 𝔐.N) : pair x y ∈ relSet E ↔ E x y := mem_relSet
  by_contra H
  obtain ⟨X, f, dom, bad⟩ : ∃ X, ∃ f : IsFun X, (∀ n, f.val n ∈ T) ∧ ¬ ∃ i j, i < j ∧ E (f.val i) (f.val j) := by simpa only [GoodPairs, not_forall, exists_prop] using H
  obtain ⟨L, hL, ⟨LT, Lb⟩, least⟩ := leftmost A hT (relSet_mem hE) ⟨X, f, dom, fun i j l h => bad ⟨i, j, l, (eE _ _).mp h⟩⟩
  replace Lb (i j : 𝔐.N) (l : i < j) : ¬ E (L i) (L j) := fun h => Lb i j l ((eE _ _).mpr h)
  -- the branches of the trees of L have good pairs
  have branch {k : 𝔐.N → 𝔐.N} (hk : Fn fun v : Fin 1 → 𝔐.N => k (v 0)) (mk : k ∈ [k₁, k₂, k₃]) (κ : 𝔐.N → 𝔐.N) (r : Rise κ) (nd : ∀ i, Nd (L (κ i))) : ∃ i j, i < j ∧ E (k (L (κ i))) (k (L (κ j))) := by
    by_contra no
    have hκ := r.1
    have K (i : 𝔐.N) := kid _ (LT (κ i)) (nd i) k mk
    -- G i = L i below n = κ 0, then the branches; x − n is the least d with n + d ≥ x
    obtain ⟨S, s, hs⟩ : ∃ S, ∃ s : IsFun S, ∀ d, s.val (κ 0 + d) = d ∧ ∀ x, x < κ 0 → s.val x = 0 := by
      obtain ⟨s, hs⟩ := fun1 (R := fun x d => (x < κ 0 ∧ d = 0) ∨ x = κ 0 + d) (Sig0.sig1 (by rdd)) (fun x => by
        rcases lt_or_ge x (κ 0) with l | l
        · exact ⟨0, .inl ⟨l, rfl⟩⟩
        · obtain ⟨d, e⟩ := (le_iff _ _).mp l; exact ⟨d, .inr e⟩) (by
        rintro x y z (⟨l, rfl⟩ | rfl) (⟨l', rfl⟩ | e)
        · rfl
        · exact absurd l (by rw [e]; exact not_lt.mpr le_self_add)
        · exact absurd l' (not_lt.mpr le_self_add)
        · exact cancel _ _ _ e)
      refine ⟨_, s, fun d => ⟨?_, fun x l => ?_⟩⟩
      · rcases hs (κ 0 + d) with ⟨l, -⟩ | e
        · exact absurd l (not_lt.mpr le_self_add)
        · exact (cancel _ _ _ e).symm
      · rcases hs x with ⟨-, e⟩ | e
        · exact e
        · exact absurd l (by rw [e]; exact not_lt.mpr le_self_add)
    have hs' := fun_fn s
    classical
    let G (x : 𝔐.N) : 𝔐.N := if x < κ 0 then L x else k (L (κ (s.val x)))
    have hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0) := Fn.ite (Fn.ltF (.var 0) (.const _)) (hL.app1 (.var 0)) (hk.app1 (hL.app1 (hκ.app1 (hs'.app1 (.var 0)))))
    have G1 {x : 𝔐.N} (l : x < κ 0) : G x = L x := if_pos l
    have G2 (d : 𝔐.N) : G (κ 0 + d) = k (L (κ d)) := by simp only [G]; rw [if_neg (not_lt.mpr le_self_add), (hs d).1]
    have bG : Bad T (relSet E) G := by
      refine ⟨fun x => ?_, fun x y l => ?_⟩
      · rcases lt_or_ge x (κ 0) with l | l
        · rw [G1 l]; exact LT x
        · obtain ⟨d, rfl⟩ := (le_iff _ _).mp l; rw [G2]; exact (K d).1
      · rw [eE]
        rcases lt_or_ge y (κ 0) with ly | ly
        · rw [G1 ly, G1 (l.trans ly)]; exact Lb x y l
        obtain ⟨d, rfl⟩ := (le_iff _ _).mp ly
        rcases lt_or_ge x (κ 0) with lx | lx
        · rw [G1 lx, G2]
          intro h
          refine Lb x (κ d) (lx.trans_le ?_) ((K d).2.2 _ (LT x) h)
          rcases zero_or_succ d with rfl | ⟨e, rfl⟩
          · exact le_rfl
          · exact (r.2 _ _ (lt_of_le_of_lt zero_le (lt_succ_self e))).le
        · obtain ⟨e, rfl⟩ := (le_iff _ _).mp lx
          rw [G2, G2]
          exact fun h => no ⟨e, d, lt_of_add_lt_add_left l, h⟩
    have m := least (κ 0) G hG bG fun i l => G1 l
    have e : G (κ 0) = k (L (κ 0)) := by have := G2 0; rwa [_root_.add_zero] at this
    exact absurd (e ▸ m) (not_le.mpr (K 0).2.1)
  -- one label, no leaves
  obtain ⟨x, -, ub⟩ := often C (c := fun i => c (L i)) (hc.app1 hL) (B := B) fun i => lB _ (LT i)
  obtain ⟨i₀, -, e₀⟩ := ub 0
  let D (i : 𝔐.N) : Prop := i₀ < i ∧ c (L i) = x
  have hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0) := by simp only [D]; rdd [hc.app1, hL.app1]
  have uD : Unb D := fun b => by
    obtain ⟨a, l, e⟩ := ub (b + i₀)
    exact ⟨a, lt_of_le_of_lt le_self_add l, lt_of_le_of_lt le_add_self l, e⟩
  have nd {i : 𝔐.N} (h : D i) : Nd (L i) := by
    by_contra n
    exact Lb i₀ i h.1 (leaf _ _ (LT _) (LT _) (e₀.trans h.2.symm) n)
  -- thinning for two branches, a good pair for the third
  have thinner {k : 𝔐.N → 𝔐.N} (hk : Fn fun v : Fin 1 → 𝔐.N => k (v 0)) (mk : k ∈ [k₁, k₂, k₃]) {D' : 𝔐.N → Prop} (hD' : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D' (v 0)) (u : Unb D') (sub : ∀ a, D' a → D a) :=
    thin C hD' u (R := fun a b => E (k (L a)) (k (L b))) (by rdd [hE.ap2, hk.app1, hL.app1])
      (fun a b d ha hb hd => tr _ _ _ (kid _ (LT a) (nd (sub a ha)) k mk).1 (kid _ (LT b) (nd (sub b hb)) k mk).1 (kid _ (LT d) (nd (sub d hd)) k mk).1)
      fun κ r h => branch hk mk κ r fun i => nd (sub _ (h i))
  obtain ⟨D₁, s₁, u₁, d₁, r₁⟩ := thinner h₁ (by simp) hD uD fun _ => id
  obtain ⟨D₂, s₂, u₂, d₂, r₂⟩ := thinner h₂ (by simp) s₁ u₁ d₁
  obtain ⟨κ, r, hκ⟩ := rise s₂ u₂
  have w (i : 𝔐.N) : D (κ i) := d₁ _ (d₂ _ (hκ i))
  obtain ⟨i, j, l, e₃⟩ := branch h₃ (by simp) κ r fun i => nd (w i)
  exact Lb _ _ (r.2 _ _ l) (cong _ _ (LT _) (LT _) ((w i).2.trans (w j).2.symm) (nd (w i)) (nd (w j)) (r₁ _ _ (d₂ _ (hκ i)) (d₂ _ (hκ j)) (r.2 _ _ l)) (r₂ _ _ (hκ i) (hκ j) (r.2 _ _ l)) e₃)

end LogicUnity.CrossRepo.WeakBase.Kpi
