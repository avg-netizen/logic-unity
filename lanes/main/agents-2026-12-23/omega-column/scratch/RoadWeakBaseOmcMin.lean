import RoadWeakBaseOmcDat
import LogicUnity.CrossRepo.RoadWeakBaseHndPla
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd

/-!
# WEAK BASE: minimal elements for the level with the map ω·ξ are IΣ⁰₂

* `sum_wo`: ω + Y is a well-order if Y is.
* `MinAtM D L`: over ω + Y each nonempty set of the model that consists of copies of one closed tuple has a minimal element for the order place by place. `MinM 𝔐`: this for all well-orders Y.
* **`minM_iff`**: in every model of RCA₀, `MinM 𝔐 ↔ ISig2 𝔐`. `minM_fix`: for closed tuples with a standard number of members RCA₀ is enough.
* `rigid`: a closed tuple without an exponent in Y has only itself as a copy.

From IΣ⁰₂: copies for the level with ω·ξ are copies for the level without a map over the order ω + Y, so `minB_of_isig` applies.
To IΣ⁰₂: names over Y are names over ω + Y with all exponents in Y (`Lft`). There ω·ξ is the identity, so closed tuples without a map go to closed tuples with ω·ξ and copies to copies (`lft_closed`, `lft_cop`). So `MinAtM D L` gives `MinAtB D L 0`, and `isig_of_min0` applies.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Hnd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Minimal elements in all nonempty sets of copies**, over ω + Y. -/
def MinAtM (D L : Set 𝔐.N) : Prop := ∀ y, ClosedM D L y → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopM D L y c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS (FL L) (ent c p) (ent c' p)) → c' = c
variable (𝔐) in
/-- The same for all well-orders Y. -/
def MinM : Prop := ∀ D L : Set 𝔐.N, WO D L → MinAtM D L

/-- **ω + Y is a well-order.** -/
theorem sum_wo {D L : Set 𝔐.N} (w : WO D L) : WO (FD D) (FL L) where
  toLin := sum_lin w.toLin
  nd := by
    rintro ⟨F, f, hd, hl⟩
    have hf := val_fn f
    by_cases h : ∃ k n, f.val k = pair 0 n
    · obtain ⟨k, n, hk⟩ := h
      have key : ∀ m, f.val (k + m) = pair 0 (snd (f.val (k + m))) := by
        refine indF (P := fun m => f.val (k + m) = pair 0 (snd (f.val (k + m)))) (by rdd [hf.app1]) (by rw [RCA0.add_zero, hk, snd_pair]) fun m ih => ?_
        rcases fd_cases (hd (k + (m + 1))) with ⟨n', e⟩ | ⟨u, -, e⟩
        · rw [e, snd_pair]
        · have := hl (k + m)
          rw [_root_.add_assoc, e, ih] at this
          exact absurd this fl10
      refine wo_no (nat_wo (𝔐 := 𝔐)) (g := fun m => snd (f.val (k + m))) (by rdd [hf.app1]) (fun _ => Set.mem_univ _) fun m => ?_
      have := hl (k + m)
      rw [_root_.add_assoc, key m, key (m + 1), fl00] at this
      exact nlt.mpr this
    · have key (m : 𝔐.N) : ∃ u, u ∈ D ∧ f.val m = pair 1 u := (fd_cases (hd m)).resolve_left fun ⟨n, e⟩ => h ⟨m, n, e⟩
      refine wo_no w (g := fun m => snd (f.val m)) (by rdd [hf.app1]) (fun m => ?_) fun m => ?_
      · obtain ⟨u, hu, e⟩ := key m; simp only [e, snd_pair]; exact hu
      · obtain ⟨u, -, e⟩ := key m; obtain ⟨u', -, e'⟩ := key (m + 1)
        have := hl m
        rw [e, e', fl11] at this
        simp only [e, e', snd_pair]; exact this

/-! ### From IΣ⁰₂ -/

theorem minM_of_isig (H : ISig2 𝔐) : MinM 𝔐 := fun _ _ w y hy C hC ne sub => minB_of_isig H _ _ (sum_wo w) 0 pw_nil y hy.1 C hC ne fun c h => (sub c h).cop

/-- **For closed tuples with a standard number of members RCA₀ is enough.** -/
theorem minM_fix (n : ℕ) {D L : Set 𝔐.N} (w : WO D L) {y : 𝔐.N} (hy : ClosedM D L y) (hn : len y = (n : 𝔐.N)) {C : Set 𝔐.N} (hC : C ∈ 𝔐.sets) (ne : ∃ c, c ∈ C) (sub : ∀ c, c ∈ C → CopM D L y c) :
    ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS (FL L) (ent c p) (ent c' p)) → c' = c := minB_fix n (sum_wo w) pw_nil hy.1 hn hC ne fun c h => (sub c h).cop

/-! ### Names over Y as names over ω + Y -/

/-- z is the tuple y with the exponents (1, u) in place of u. -/
def Lft (y z : 𝔐.N) : Prop := IsSeq z ∧ len z = len y ∧ ∀ p, p < len y → SeqR (fun u v => v = pair 1 u) (ent y p) (ent z p)
theorem lft_PI (L : Set 𝔐.N) : PI L (FL L) fun u v => v = pair 1 u := by
  rintro u v u' v' rfl rfl; rw [fl11]; exact ⟨Iff.rfl, fun e => by rw [e], fun e => (pair_inj e).2⟩

/-- On names without a finite exponent ω·ξ is the identity. -/
theorem sh_one {a b : 𝔐.N} (ha : IsSeq a) (hb : IsSeq b) (h : ∀ k, k < len b → ∃ u, ent b k = pair 1 u) : ShR a b ↔ a = b := by
  constructor
  · rintro ⟨-, -, e, S⟩
    refine seq_ext ha hb e fun k hk => ?_
    obtain ⟨u, hu⟩ := h k (e ▸ hk)
    have := S k hk
    rw [hu] at this ⊢
    rcases this.cases with ⟨n, -, k⟩ | ⟨u', k, k'⟩
    · exact absurd k.symm ne_pair
    · rw [k, k']
  · rintro rfl
    exact ⟨ha, ha, rfl, fun k hk => by obtain ⟨u, hu⟩ := h k hk; rw [hu]; exact sf1.mpr rfl⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y z c z' : 𝔐.N}
theorem Lft.one (h : Lft y z) {p : 𝔐.N} (hp : p < len y) : ∀ k, k < len (ent z p) → ∃ u, ent (ent z p) k = pair 1 u := fun k hk => ⟨_, (h.2.2 p hp).2.2.2 k ((h.2.2 p hp).2.2.1 ▸ hk)⟩
theorem Lft.pw (h : Lft y z) (hy : ∀ p, p < len y → ent y p ∈ Pw D L) {p : 𝔐.N} (hp : p < len y) : ent z p ∈ Pw (FD D) (FL L) :=
  PI.pw (lft_PI L) (h.2.2 p hp) (hy p hp) fun i hi => by
    have hi := (h.2.2 p hp).2.2.1 ▸ hi
    rw [(h.2.2 p hp).2.2.2 i hi]; exact fd1 ((hy p hp).2.1 i hi)
theorem lft_ex (hy : ∀ p, p < len y → IsSeq (ent y p)) : ∃ z, Lft y z := by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 1 = pair 1 (v 0) := by bdd
  exact exists_seq (R := fun p x => SeqR (fun u v => v = pair 1 u) (ent y p) x) (by bdd [Fn0.seqR h, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨x, h1, h2, h3⟩ := seq_fn (g := fun i => pair 1 (ent (ent y p) i)) (by bdd [Fn0.ent]) (len (ent y p))
    exact ⟨x, hy p hp, h1, h2.symm, h3⟩
theorem lft_inj (h : Lft y z) (h' : Lft c z) (hy : IsSeq y) (hc : IsSeq c) : y = c :=
  seq_ext hy hc (h.2.1.symm.trans h'.2.1) fun p hp => (lft_PI (NLt 𝔐)).symm.eq (h.2.2 p hp).symm (h'.2.2 p (h.2.1.symm.trans h'.2.1 ▸ hp)).symm rfl
theorem lft_uniq (h : Lft y z) (h' : Lft y z') : z = z' :=
  seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun p hp => (lft_PI (NLt 𝔐)).eq (h.2.2 p (h.2.1 ▸ hp)) (h'.2.2 p (h.2.1 ▸ hp)) rfl

include l
/-- **Closed tuples without a map go to closed tuples for ω·ξ.** -/
theorem lft_closed (hy : ClosedB D L 0 y) (h : Lft y z) : ClosedM D L z := by
  have w (p : 𝔐.N) (hp : p < len y) := h.pw hy.tup.dom hp
  refine ⟨cls_two l (sum_lin l) (lft_PI L) h.1 h.2.1 h.2.2 w hy, fun x hx q hq S => ⟨q, hq, ?_⟩⟩
  exact ((sh_one hx.1 (w q (h.2.1 ▸ hq)).1 (h.one (h.2.1 ▸ hq))).mp S).symm
/-- **Copies go to copies.** -/
theorem lft_cop (hy : ClosedB D L 0 y) (hc : CopB D L 0 y c) (h : Lft y z) (h' : Lft c z') : CopM D L z z' := by
  have kc := copB_closed l pw_nil hy hc
  have cy : len c = len y := hc.tup.len
  have Z := lft_closed l hy h; have Z' := lft_closed l kc h'
  have w (p : 𝔐.N) (hp : p < len y) := h.pw hy.tup.dom hp
  have w' (p : 𝔐.N) (hp : p < len y) := h'.pw kc.tup.dom (cy.symm ▸ hp)
  obtain ⟨P, d⟩ := datB_ex l pw_nil hy.tup.dom
  have d' := (dat_iff d kc.tup).mpr hc
  have a := (dat_two (lft_PI L) h.2.1 h.2.2 hy.tup.dom w).mp d
  have a' := (dat_two (lft_PI L) h'.2.1 h'.2.2 kc.tup.dom fun p hp => w' p (cy ▸ hp)).mp d'
  have e : len z' = len z := h'.2.1.trans (cy.trans h.2.1.symm)
  refine ⟨(dat_iff a Z'.1.tup).mp a', fun p hp q hq => ?_, fun q hq => ?_⟩
  · have hp' := h.2.1 ▸ hp; have hq' := h.2.1 ▸ hq
    rw [sh_one (w p hp').1 (w q hq').1 (h.one hq'), sh_one (w' p hp').1 (w' q hq').1 (h'.one (cy.symm ▸ hq')), Z.1.tup.eq_iff (pw_lin (sum_lin l)) hp hq, Z'.1.tup.eq_iff (pw_lin (sum_lin l)) (e.symm ▸ hp) (e.symm ▸ hq)]
  · have hq' := h.2.1 ▸ hq
    exact iff_of_true ⟨_, w q hq', (sh_one (w q hq').1 (w q hq').1 (h.one hq')).mpr rfl⟩ ⟨_, w' q hq', (sh_one (w' q hq').1 (w' q hq').1 (h'.one (cy.symm ▸ hq'))).mpr rfl⟩

/-- **Minimal elements for ω·ξ over ω + Y give minimal elements over Y without a map.** -/
theorem min_down (H : MinAtM D L) : MinAtB D L 0 := by
  intro y hy C hC ⟨c₀, h₀⟩ sub
  let Gd (z : 𝔐.N) : Prop := IsSeq z ∧ ∀ p, p < len z → IsSeq (ent z p) ∧ ∀ i, i < len (ent z p) → ent (ent z p) i = pair 1 (snd (ent (ent z p) i))
  have hG : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd (v 0) := by simp only [Gd]; bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.snd]
  have hJ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 1 = pair 1 (v 0) := by bdd
  have gd {c z : 𝔐.N} (h : Lft c z) : Gd z := ⟨h.1, fun p hp => by
    have := h.2.2 p (h.2.1 ▸ hp)
    refine ⟨this.2.1, fun i hi => ?_⟩
    rw [this.2.2.2 i (this.2.2.1 ▸ hi), snd_pair]⟩
  -- the tuple below
  obtain ⟨d, hd, ds⟩ := fn_ch (R := fun z c => Gd z → IsSeq c ∧ Lft c z) (by unfold Lft; bdd [hG.app1, Fn0.seqR hJ, Fn0.isSeq, Fn0.len, Fn0.ent]) fun z => by
    by_cases g : Gd z
    · obtain ⟨c, h1, h2, h3⟩ := exists_seq (R := fun p x => SeqR (fun u v => v = pair 1 u) x (ent z p)) (by bdd [Fn0.seqR hJ, Fn0.ent]) (len z) fun p hp => by
        obtain ⟨x, k1, k2, k3⟩ := seq_fn (g := fun i => snd (ent (ent z p) i)) (by bdd [Fn0.snd, Fn0.ent]) (len (ent z p))
        exact ⟨x, k1, (g.2 p hp).1, k2, fun i hi => by rw [k3 i (k2 ▸ hi)]; exact (g.2 p hp).2 i (k2 ▸ hi)⟩
      exact ⟨c, fun _ => ⟨h1, g.1, h2.symm, fun p hp => h3 p (h2 ▸ hp)⟩⟩
    · exact ⟨0, fun k => absurd k g⟩
  have seq {c : 𝔐.N} (h : c ∈ C) := copB_closed l pw_nil hy (sub c h)
  have up {c : 𝔐.N} (h : c ∈ C) : ∃ z, Lft c z := lft_ex fun p hp => ((seq h).tup.dom p hp).1
  have mem {c z : 𝔐.N} (h : c ∈ C) (k : Lft c z) : Gd z ∧ d z ∈ C := by
    have := ds z (gd k)
    exact ⟨gd k, lft_inj k this.2 (seq h).tup.seq this.1 ▸ h⟩
  obtain ⟨y', hy'⟩ := lft_ex (y := y) fun p hp => (hy.tup.dom p hp).1
  obtain ⟨z₀, k₀⟩ := up h₀
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := H y' (lft_closed l hy hy') {z | Gd z ∧ d z ∈ C} (set0 (by rdd [hG.ap1, hd.app1, Fn.memF hC])) ⟨z₀, mem h₀ k₀⟩ fun z ⟨h1, h2⟩ => lft_cop l hy (sub _ h2) hy' (ds z h1).2
  refine ⟨d z, z2, fun c' h' le => ?_⟩
  obtain ⟨z', k'⟩ := up h'
  have k := (ds z z1).2
  have n : len (d z) = len y := (sub _ z2).tup.len
  have n' : len c' = len y := (sub _ h').tup.len
  have := z3 z' (mem h' k') fun p hp q => by
    have hp := hy'.2.1 ▸ hp
    exact le p hp ((lft_PI L).symm.lex (k.2.2 p (n.symm ▸ hp)).symm (k'.2.2 p (n'.symm ▸ hp)).symm q)
  subst this
  exact lft_inj k' k (seq h').tup.seq (ds _ z1).1
end

/-- **Minimal elements in sets of copies, for ξ ↦ ω·ξ over ω + Y, have exactly the strength of IΣ⁰₂**, in every model of RCA₀. -/
theorem minM_iff : MinM 𝔐 ↔ ISig2 𝔐 := ⟨fun H => isig_of_min0 fun D L w => min_down w.toLin (H D L w), minM_of_isig⟩

/-- **If no exponent of y is in Y, y has no other copy.** -/
theorem rigid {D L : Set 𝔐.N} (l : Lin D L) {y c : 𝔐.N} (hy : ClosedM D L y) (h : CopM D L y c) (f : ∀ p, p < len y → ∀ i, i < len (ent y p) → fst (ent (ent y p) i) = 0) : c = y := by
  obtain ⟨P, d⟩ := datM_ex l hy.1.tup.dom
  obtain ⟨hc, d'⟩ := (occ_copM l hy d).mpr h
  have e := h.cop.tup.len
  obtain ⟨-, r⟩ := same_dat l hy hc d d'
  refine seq_ext hc.1.tup.seq hy.1.tup.seq e fun p hp => ?_
  have hp := e ▸ hp
  obtain ⟨a1, a2, a3, a4⟩ := r p hp
  refine seq_ext a2 a1 a3.symm fun i hi => ?_
  have hi := a3 ▸ hi
  rcases (a4 i hi).cases with ⟨n, b, b'⟩ | ⟨u, v, b, -⟩
  · rw [b, b']
  · have := f p hp i hi
    rw [b, fst_pair] at this; exact absurd this.symm ne01

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.minM_iff
