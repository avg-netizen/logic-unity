import LogicUnity.CrossRepo.RoadWeakBaseOccSen

/-!
# WEAK BASE: comparison of least copies for patterns given as abstract data; the data on ℕ

`CmpB` (`RoadWeakBaseNamCmp`) compares patterns that are given by closed tuples of the same world. Here a pattern is given by its datum P, any number; that the pattern occurs is not presupposed.

* `LeaP D L B P c`: c is the least closed tuple with datum P, at each place. `leaP_iff`: for a closed y with datum P these are the least copies of y.
* `CmpP 𝔐`: for each well-order and each β one set decides, for all P, Q, p, q, whether P and Q have least copies c, c′ and c_p ≤ c′_q. **`cmpP_iff`: `CmpP 𝔐 ↔ ISig2 𝔐`**, in every model of RCA₀. **`cmpP_prv`**: as a sentence derivable in RCA₀.
* **`datB_true`**: on ℕ two closed tuples have the same datum iff they have the same number of members and their sets of values are isomorphic for `rep (β + ·)`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- c is the least closed tuple with datum P, at each place. -/
def LeaP (D L : Set 𝔐.N) (B P c : 𝔐.N) : Prop := (ClosedB D L B c ∧ DatB D L B P c) ∧ ∀ c', ClosedB D L B c' → DatB D L B P c' → ∀ p, p < len c → ¬ LexS L (ent c' p) (ent c p)

variable (𝔐) in
/-- **One set compares the least copies of all patterns, given by their data.** -/
def CmpP : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∃ F, F ∈ 𝔐.sets ∧ ∀ P Q p q, pair (pair P p) (pair Q q) ∈ F ↔
  ∃ c c', (LeaP D L B P c ∧ LeaP D L B Q c') ∧ (p < len c ∧ q < len c') ∧ ¬ LexS L (ent c' q) (ent c p)

theorem leaP_iff {D L : Set 𝔐.N} (l : Lin D L) {B P y c : 𝔐.N} (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (h : DatB D L B P y) : LeaP D L B P c ↔ LeastB D L B y c := by
  constructor
  · rintro ⟨a, b⟩
    have C := (occ_copy l hB hy h).mp a
    exact ⟨C, fun c' h' p hp => by have := (occ_copy l hB hy h).mpr h'; exact b c' this.1 this.2 p (C.tup.len.symm ▸ hp)⟩
  · rintro ⟨a, b⟩
    exact ⟨(occ_copy l hB hy h).mpr a, fun c' h1 h2 p hp => b c' ((occ_copy l hB hy h).mp ⟨h1, h2⟩) p (a.tup.len ▸ hp)⟩

theorem cmpP_of_isig (H : ISig2 𝔐) : CmpP 𝔐 := by
  intro D L w B hB
  have l := w.toLin
  obtain ⟨O, hO, o⟩ := occ_of_isig H D L w B hB
  obtain ⟨G, hG, g⟩ := cmp_of_isig H D L w B hB
  have lea := lea_of_bnd (bnd_of_isig H) D L w B hB
  obtain ⟨T, hT, dT⟩ := dat_sig l hB
  let S (P Q p q y y' : 𝔐.N) : Prop := ((ClsF D L B y ∧ T P y) ∧ (ClsF D L B y' ∧ T Q y')) ∧ (p < len y ∧ q < len y') ∧ ¬ pair (pair y' q) (pair y p) ∈ G
  have cl (P y : 𝔐.N) : (ClsF D L B y ∧ T P y) ↔ ClosedB D L B y ∧ DatB D L B P y :=
    ⟨fun ⟨a, b⟩ => ⟨(closed_iff l hB).mpr a, (dT y a.1.dom P).mpr b⟩, fun ⟨a, b⟩ => ⟨(closed_iff l hB).mp a, (dT y a.tup.dom P).mp b⟩⟩
  let Sp (P Q p q : 𝔐.N) : Prop := ∃ c c', (LeaP D L B P c ∧ LeaP D L B Q c') ∧ (p < len c ∧ q < len c') ∧ ¬ LexS L (ent c' q) (ent c p)
  -- the tuples that represent P and Q do not matter
  have key {P Q p q y y' : 𝔐.N} (h : ClosedB D L B y ∧ DatB D L B P y) (h' : ClosedB D L B y' ∧ DatB D L B Q y') : Sp P Q p q ↔ (p < len y ∧ q < len y') ∧ ¬ pair (pair y' q) (pair y p) ∈ G := by
    constructor
    · rintro ⟨c, c', ⟨a, a'⟩, ⟨b, b'⟩, e⟩
      have a := (leaP_iff l hB h.1 h.2).mp a; have a' := (leaP_iff l hB h'.1 h'.2).mp a'
      have b := a.1.tup.len ▸ b; have b' := a'.1.tup.len ▸ b'
      exact ⟨⟨b, b'⟩, fun k => e ((g y' y h'.1 h.1 c' c a' a q b' p b).mp k)⟩
    · rintro ⟨⟨b, b'⟩, e⟩
      obtain ⟨c, a⟩ := lea y h.1; obtain ⟨c', a'⟩ := lea y' h'.1
      exact ⟨c, c', ⟨(leaP_iff l hB h.1 h.2).mpr a, (leaP_iff l hB h'.1 h'.2).mpr a'⟩, ⟨a.1.tup.len.symm ▸ b, a'.1.tup.len.symm ▸ b'⟩, fun k => e ((g y' y h'.1 h.1 c' c a' a q b' p b).mpr k)⟩
  have s1 (P Q p q : 𝔐.N) : Sp P Q p q ↔ ∃ z, S P Q p q (fst z) (snd z) := by
    constructor
    · intro h
      obtain ⟨c, c', ⟨a, a'⟩, -⟩ := id h
      exact ⟨pair c c', by simp only [S, fst_pair, snd_pair]; exact ⟨⟨(cl _ _).mpr a.1, (cl _ _).mpr a'.1⟩, (key a.1 a'.1).mp h⟩⟩
    · rintro ⟨z, ⟨a, a'⟩, b⟩; exact (key ((cl _ _).mp a) ((cl _ _).mp a')).mpr b
  have s2 (P Q p q : 𝔐.N) : Sp P Q p q ↔ ∀ z, (P ∈ O ∧ Q ∈ O) ∧ ((ClsF D L B (fst z) ∧ T P (fst z)) ∧ (ClsF D L B (snd z) ∧ T Q (snd z)) → (p < len (fst z) ∧ q < len (snd z)) ∧ ¬ pair (pair (snd z) q) (pair (fst z) p) ∈ G) := by
    constructor
    · intro h z
      obtain ⟨c, c', ⟨a, a'⟩, -⟩ := id h
      exact ⟨⟨(o P).mpr ⟨c, a.1⟩, (o Q).mpr ⟨c', a'.1⟩⟩, fun ⟨b, b'⟩ => (key ((cl _ _).mp b) ((cl _ _).mp b')).mp h⟩
    · intro h
      obtain ⟨⟨h1, h2⟩, -⟩ := h 0
      obtain ⟨y, a⟩ := (o P).mp h1; obtain ⟨y', a'⟩ := (o Q).mp h2
      have := (h (pair y y')).2
      simp only [fst_pair, snd_pair] at this
      exact (key a a').mpr (this ⟨(cl _ _).mpr a, (cl _ _).mpr a'⟩)
  refine ⟨{w | Sp (fst (fst w)) (fst (snd w)) (snd (fst w)) (snd (snd w))}, comprehension _ ?_ ?_, fun P Q p q => ?_⟩
  · exact (Sig1.mk (R := fun v z => S (fst (fst (v 0))) (fst (snd (v 0))) (snd (fst (v 0))) (snd (snd (v 0))) (fst z) (snd z)) (by simp only [S]; bdd [clsF_sig l B, hT.app2, Fn0.memF hG, Fn0.len, Fn0.fst, Fn0.snd])).of_iff fun v => s1 _ _ _ _
  · exact (Pi1.mk (R := fun v z => (fst (fst (v 0)) ∈ O ∧ fst (snd (v 0)) ∈ O) ∧ ((ClsF D L B (fst z) ∧ T (fst (fst (v 0))) (fst z)) ∧ (ClsF D L B (snd z) ∧ T (fst (snd (v 0))) (snd z)) →
      (snd (fst (v 0)) < len (fst z) ∧ snd (snd (v 0)) < len (snd z)) ∧ ¬ pair (pair (snd z) (snd (snd (v 0)))) (pair (fst z) (snd (fst (v 0)))) ∈ G))
      (by bdd [clsF_sig l B, hT.app2, Fn0.memF hG, Fn0.memF hO, Fn0.len, Fn0.fst, Fn0.snd])).of_iff fun v => s2 _ _ _ _
  · simp only [Set.mem_setOf_eq, fst_pair, snd_pair]; rfl

theorem cmpB_of_cmpP (H : CmpP 𝔐) : CmpB 𝔐 := by
  intro D L w B hB
  have l := w.toLin
  obtain ⟨F, hF, f⟩ := H D L w B hB
  obtain ⟨T, hT, dT⟩ := dat_sig l hB
  let A (y y' z : 𝔐.N) : Prop := T (fst z) y ∧ T (snd z) y'
  let N (p q z : 𝔐.N) : Prop := ¬ pair (pair (snd z) q) (pair (fst z) p) ∈ F
  have hA : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2) := by simp only [A]; bdd [hT.app2, Fn0.fst, Fn0.snd]
  have hN : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => N (v 0) (v 1) (v 2) := by simp only [N]; bdd [Fn0.memF hF, Fn0.fst, Fn0.snd]
  have ex {y y' : 𝔐.N} (h : ClsF D L B y) (h' : ClsF D L B y') : ∃ z, A y y' z ∧ (DatB D L B (fst z) y ∧ DatB D L B (snd z) y') ∧ ∀ z', A y y' z' → fst z' = fst z ∧ snd z' = snd z := by
    obtain ⟨P, hP⟩ := datB_ex l hB h.1.dom; obtain ⟨Q, hQ⟩ := datB_ex l hB h'.1.dom
    refine ⟨pair P Q, ?_⟩
    simp only [A, fst_pair, snd_pair]
    exact ⟨⟨(dT _ h.1.dom _).mp hP, (dT _ h'.1.dom _).mp hQ⟩, ⟨hP, hQ⟩, fun z' ⟨a, b⟩ => ⟨datB_uniq ((dT _ h.1.dom _).mpr a) hP, datB_uniq ((dT _ h'.1.dom _).mpr b) hQ⟩⟩
  let G : Set 𝔐.N := {w | (ClsF D L B (fst (fst w)) ∧ ClsF D L B (fst (snd w))) ∧ ∃ z, A (fst (fst w)) (fst (snd w)) z ∧ N (snd (fst w)) (snd (snd w)) z}
  refine ⟨G, comprehension _ ?_ ?_, fun y y' hy hy' c c' hc hc' p hp q hq => ?_⟩
  · exact (Sig1.mk (R := fun v z => (ClsF D L B (fst (fst (v 0))) ∧ ClsF D L B (fst (snd (v 0)))) ∧ (A (fst (fst (v 0))) (fst (snd (v 0))) z ∧ N (snd (fst (v 0))) (snd (snd (v 0))) z))
      (by bdd [clsF_sig l B, hA.app3, hN.app3, Fn0.fst, Fn0.snd])).of_iff fun v => exists_and_left.symm
  · refine (Pi1.mk (R := fun v z => (ClsF D L B (fst (fst (v 0))) ∧ ClsF D L B (fst (snd (v 0)))) ∧ (A (fst (fst (v 0))) (fst (snd (v 0))) z → N (snd (fst (v 0))) (snd (snd (v 0))) z))
      (by bdd [clsF_sig l B, hA.app3, hN.app3, Fn0.fst, Fn0.snd])).of_iff fun v => ⟨?_, fun h => ?_⟩
    · rintro ⟨h, z, a, b⟩ z'
      refine ⟨h, fun a' => ?_⟩
      obtain ⟨z0, -, -, u⟩ := ex h.1 h.2
      simp only [N] at b ⊢
      rw [(u z' a').1, (u z' a').2, ← (u z a).1, ← (u z a).2]; exact b
    · obtain ⟨h1, -⟩ := h 0
      obtain ⟨z, a, -⟩ := ex h1.1 h1.2
      exact ⟨h1, z, a, (h z).2 a⟩
  · have k := (closed_iff l hB).mp hy; have k' := (closed_iff l hB).mp hy'
    obtain ⟨z, a, ⟨b, b'⟩, u⟩ := ex k k'
    have e : pair (pair y p) (pair y' q) ∈ G ↔ N p q z := by
      simp only [G, Set.mem_setOf_eq, fst_pair, snd_pair]
      refine ⟨?_, fun h => ⟨⟨k, k'⟩, z, a, h⟩⟩
      rintro ⟨-, z', a', h⟩
      simp only [N] at h ⊢
      rw [(u z' a').1, (u z' a').2] at h; exact h
    refine e.trans ((not_congr (f _ _ _ _)).trans ⟨fun h => ?_, ?_⟩)
    · by_contra n
      exact h ⟨c', c, ⟨(leaP_iff l hB hy' b').mpr hc', (leaP_iff l hB hy b).mpr hc⟩, ⟨hc'.1.tup.len.symm ▸ hq, hc.1.tup.len.symm ▸ hp⟩, n⟩
    · rintro h ⟨d', d, ⟨m', m⟩, -, n⟩
      have m := (leaP_iff l hB hy b).mp m; have m' := (leaP_iff l hB hy' b').mp m'
      -- least copies are least at each place, so they agree
      have same {y c d r : 𝔐.N} (hy : ClosedB D L B y) (hc : LeastB D L B y c) (hd : LeastB D L B y d) (hr : r < len y) : ent c r = ent d r := by
        have t := (pw_lin l).tot _ _ (hc.1.tup.dom r hr) (hd.1.tup.dom r hr)
        rcases t with t | t | t
        · exact absurd (lexL.mp t) (hd.2 c hc.1 r hr)
        · exact t
        · exact absurd (lexL.mp t) (hc.2 d hd.1 r hr)
      rw [same hy m hc hp, same hy' m' hc' hq] at n
      exact n h

/-- **For ξ ↦ β + ξ, all well-orders and all β together: one set compares the least copies of all patterns given as data iff IΣ⁰₂ holds**, in every model of RCA₀. -/
theorem cmpP_iff : CmpP 𝔐 ↔ ISig2 𝔐 := ⟨fun H => isig_of_cmp (cmpB_of_cmpP H), cmpP_of_isig⟩
end

/-! ### On ℕ -/

/-- **On ℕ the datum is the isomorphism type** of the set of values for `rep (β + ·)`. -/
theorem datB_true {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Std.Rk D L φ κ) {B y c P Q : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L)
    (hy : ClosedB (𝔐 := standard) D L B y) (hc : ClosedB (𝔐 := standard) D L B c) (hP : DatB (𝔐 := standard) D L B P y) (hQ : DatB (𝔐 := standard) D L B Q c) :
    P = Q ↔ len (𝔐 := standard) c = len (𝔐 := standard) y ∧ MainBenchMrp.IsoS (fun x => Std.ev φ B + x) (Std.vs φ κ y) (Std.vs φ κ c) := by
  constructor
  · rintro rfl
    have C := (dat_iff hP hc.tup).mp hQ
    have e : len (𝔐 := standard) c = len (𝔐 := standard) y := C.tup.len
    exact ⟨e, (Std.copB_true l R hB hy hc e).mp C⟩
  · rintro ⟨e, i⟩
    exact datB_uniq (𝔐 := standard) ((dat_iff hP hc.tup).mpr ((Std.copB_true l R hB hy hc e).mpr i)) hQ

end LogicUnity.CrossRepo.WeakBase

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-- c is the least closed tuple with datum P. -/
def fLeaP {n k : ℕ} (D L : Cl k) (B P c : XTm n) : Fml XTm n k :=
  (fClosedB D L B c ⋏ fDat D L B P c) ⋏ .all (fClosedB D L (up B) v0 ⟹ fDat D L (up B) (up P) v0 ⟹ .ball (.fst (up c)) ∼(fLexS L (xent v1 v0) (xent (up2 c) v0)))
theorem sat_leaP {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L : Cl k} {A S : Set 𝔐.N} (hD : Is V D A) (h : Is V L S) (B P c : XTm n) (v : Fin n → 𝔐.N) :
    Sat (fLeaP D L B P c) v V ↔ LeaP A S (ev B v) (ev P v) (ev c v) := by
  simp only [fLeaP, sat_and, sat_all, sat_imp, sat_not, sat_ball, sat_closedB hD h, sat_dat hD h, sat_lexS h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
/-- "For all D, L with L a well-order on D and all names B there is a set F such that for all P, Q, p, q: ((P, p), (Q, q)) ∈ F iff P and Q have least closed tuples c and c', p and q are places of them, and c_p ≤ c'_q." -/
def cmpPX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .exS (.all (.all (.all (.all (xpair (xpair v3 v1) (xpair v2 v0) ε X0 ⟺
  .ex (.ex ((fLeaP (vCl X2) (vCl X1) (up2 v4) v5 v1 ⋏ fLeaP (vCl X2) (vCl X1) (up2 v4) v4 v0) ⋏ (v3 ≺ .fst v1 ⋏ v2 ≺ .fst v0) ⋏ ∼(fLexS (vCl X1) (xent v0 v2) (xent v1 v3))))))))))))
def cmpPSent : Sentence := tr cmpPX
theorem tru_cmpP {𝔐 : Model.{u}} [RCA0 𝔐] : Tru 𝔐 cmpPSent ↔ CmpP 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [cmpPX, sat_allS, sat_exS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_not, sat_lt, sat_mem, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_leaP (is_v _) (is_v _), sat_lexS (is_v _), ev_pair, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, v5_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB; obtain ⟨F, hF, h⟩ := H _ _ w B hB; exact ⟨⟨F, hF⟩, h⟩
/-- **RCA₀ proves: IΣ⁰₂ iff, for ξ ↦ β + ξ with every β, over every well-order one set compares the least copies of all patterns given as data.** -/
theorem cmpP_prv : Prv RCA (isigSent ⟺ cmpPSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_isig.trans (cmpP_iff.symm.trans tru_cmpP.symm))

end LogicUnity.CrossRepo.WeakBase.Syn
