import LogicUnity.CrossRepo.RoadWeakBaseGtsHilSen
import LogicUnity.CrossRepo.RoadWeakBaseGtsStd
/-! Second reading of gentzen-sets: the main theorem in the reader's own words. A derivation is here a finite SEQUENCE of formulas, as in a textbook, not a tree code. -/
namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0
set_option autoImplicit false
universe u
section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- closed-off formulas (no open places), formulas A(x), formulas F(X), terms -/
abbrev Fo0 (A : 𝔐.N) := Hf 0 0 A
abbrev Fo1 (A : 𝔐.N) := Hf 1 0 A
abbrev FoX (A : 𝔐.N) := Hf 0 1 A
abbrev Te (t : 𝔐.N) := Tm 0 t
/-- A(t); F(Y) -/
noncomputable abbrev at' (A t : 𝔐.N) : 𝔐.N := ins false t 0 A
noncomputable abbrev atX (F a : 𝔐.N) : 𝔐.N := ins true (fX a) 0 F

/-- The axioms, written by the reader; no numbers of axioms, no dummy data. A(Sx) is described by its instances, not by `nxt`. -/
inductive Axm : 𝔐.N → Prop
  | k {A B} : Fo0 A → Fo0 B → Axm (Im A (Im B A))
  | s {A B C} : Fo0 A → Fo0 B → Fo0 C → Axm (Im (Im A B) (Im (Im A (Im B C)) (Im A C)))
  | dn {A} : Fo0 A → Axm (Im (Nt (Nt A)) A)
  | all {A t} : Fo1 A → Te t → Axm (Im (Al A) (at' A t))
  | ind {A} : Fo1 A → Axm (Im (at' A (cst 0)) (Im (Al (Im A (nxt 0 A))) (Al A)))
  | sinj {s t} : Te s → Te t → Axm (Im (Eq' (Sc s) (Sc t)) (Eq' s t))
  | snz {s} : Te s → Axm (Nt (Eq' (Sc s) (cst 0)))
  | eq {r s t} : Te r → Te s → Te t → Axm (Im (Eq' r s) (Im (Eq' r t) (Eq' s t)))
  | eqS {s t} : Te s → Te t → Axm (Im (Eq' s t) (Eq' (Sc s) (Sc t)))
  | ad0 {s} : Te s → Axm (Eq' (Ad s (cst 0)) s)
  | adS {s t} : Te s → Te t → Axm (Eq' (Ad s (Sc t)) (Sc (Ad s t)))
  | mu0 {s} : Te s → Axm (Eq' (Mu s (cst 0)) (cst 0))
  | muS {s t} : Te s → Te t → Axm (Eq' (Mu s (Sc t)) (Ad (Mu s t) s))
  | allX {F} (a : 𝔐.N) : FoX F → Axm (Im (As F) (atX F a))
  | eqX {s t} (a : 𝔐.N) : Te s → Te t → Axm (Im (Eq' s t) (Im (El s (fX a)) (El t (fX a))))
  | comp {A} : Fo1 A → sh A = 0 → Axm (Nt (As (Nt (Al (Eqv (El (bv 0) (bX 0)) A)))))

/-- **Every axiom of the reader's list has a node of `HDer`.** So none is missing there. -/
theorem axm_hder {X : 𝔐.N} (h : Axm X) : ∃ d, HDer d ∧ fml d = X := by
  have z := tm_zero (𝔐 := 𝔐) (k := 0)
  cases h with
  | k a b => exact ⟨_, (hder_k1a (c := 0)).1.mpr ⟨a, b⟩, hder_k1a.2⟩
  | s a b c => exact ⟨_, hder_k1b.1.mpr ⟨a, b, c⟩, hder_k1b.2⟩
  | dn a => exact ⟨_, (hder_k8 (b := 0) (c := 0)).1.mpr a, hder_k8.2⟩
  | all a t => exact ⟨_, (hder_k10 (c := 0)).1.mpr ⟨a, t⟩, hder_k10.2⟩
  | ind a => exact ⟨_, (hder_k13 (b := 0) (c := 0)).1.mpr a, hder_k13.2⟩
  | sinj s t => exact ⟨_, hder_k14.1.mpr ⟨s, t, z⟩, hder_k14.2⟩
  | snz s => exact ⟨_, hder_k15.1.mpr ⟨s, z, z⟩, hder_k15.2⟩
  | eq r s t => exact ⟨_, hder_k16.1.mpr ⟨r, s, t⟩, hder_k16.2⟩
  | eqS s t => exact ⟨_, hder_k17.1.mpr ⟨s, t, z⟩, hder_k17.2⟩
  | ad0 s => exact ⟨_, hder_k18.1.mpr ⟨s, z, z⟩, hder_k18.2⟩
  | adS s t => exact ⟨_, hder_k19.1.mpr ⟨s, t, z⟩, hder_k19.2⟩
  | mu0 s => exact ⟨_, hder_k20.1.mpr ⟨s, z, z⟩, hder_k20.2⟩
  | muS s t => exact ⟨_, hder_k21.1.mpr ⟨s, t, z⟩, hder_k21.2⟩
  | allX a f => exact ⟨_, (hder_xall (c := 0)).1.mpr f, hder_xall.2⟩
  | eqX a s t => exact ⟨_, hder_xeq.1.mpr ⟨s, t, vb_fX⟩, hder_xeq.2⟩
  | comp a h => exact ⟨_, (hder_comp (b := 0) (c := 0)).1.mpr ⟨a, h⟩, hder_comp.2⟩

/-- `Good f i`: the i-th formula is an axiom or comes from earlier ones by modus ponens or one of the two generalizations. -/
def Good (f : 𝔐.N → 𝔐.N) (i : 𝔐.N) : Prop :=
  Axm (f i) ∨ (∃ j k, j < i ∧ k < i ∧ f k = Im (f j) (f i)) ∨
  (∃ j C A a, j < i ∧ Fo0 C ∧ Fo1 A ∧ ¬ Oc (fv a) C ∧ ¬ Oc (fv a) A ∧ f j = Im C (at' A (fv a)) ∧ f i = Im C (Al A)) ∨
  (∃ j C F a, j < i ∧ Fo0 C ∧ FoX F ∧ ¬ Oc (fX a) C ∧ ¬ Oc (fX a) F ∧ f j = Im C (atX F a) ∧ f i = Im C (As F))

/-- **A sequence of the model gives a tree of the model.** The length n may be a non-standard number. -/
theorem seq_hder {f : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) {n : 𝔐.N} (h : ∀ i, i ≤ n → Good f i) : ∃ d, HDer d ∧ fml d = f n := by
  refine Gtz.Hil.ex_ind (R := fun i _ d => HDer d ∧ fml d = f i) (by gdd [sig_hder.ap1, fn_fml.app1, hf.app1]) n (fun i ih k l => ?_) n 0 (by rw [zero_add])
  have ih : ∀ j, j < i → ∃ d, HDer d ∧ fml d = f j := fun j q => ih j q k ((add_le_add_right q.le k).trans l)
  rcases h i (le_add_self.trans l) with a | ⟨j, m, hj, hm, e⟩ | ⟨j, C, A, a, hj, c, g, o, o', e, e'⟩ | ⟨j, C, F, a, hj, c, g, o, o', e, e'⟩
  · exact axm_hder a
  · obtain ⟨d, hd, x⟩ := ih j hj
    obtain ⟨d', hd', y⟩ := ih m hm
    have w := hder_hf hd'
    rw [y, e, hf_im] at w
    exact ⟨hMp (f j) (f i) d d', hder_mp.mpr ⟨w.1, w.2, ⟨hd, x⟩, hd', y.trans e⟩, fml_mp⟩
  · obtain ⟨d, hd, x⟩ := ih j hj
    exact ⟨hGen C A a d, hder_gen.mpr ⟨c, g, ⟨o, o'⟩, hd, x.trans e⟩, fml_gen.trans e'.symm⟩
  · obtain ⟨d, hd, x⟩ := ih j hj
    exact ⟨hGnX C F a d, hder_gnx.mpr ⟨c, g, ⟨o, o'⟩, hd, x.trans e⟩, fml_gnx.trans e'.symm⟩

/-! What the codes do: A(Sx) is right below both kinds of quantifiers and at every instance; variables of the two sorts do not touch. -/
example (A c : 𝔐.N) : at' (nxt 0 A) c = at' A (Sc c) := ins_nxt A 0
example (t : 𝔐.N) : at' (As (Al (Im (El (bv 1) (bX 0)) (Eq' (bv 0) (bv 1))))) t = As (Al (Im (El t (bX 0)) (Eq' (bv 0) t))) := by
  have o : (0 : 𝔐.N) ≠ 1 := by simpa using (lt_succ_self (0 : 𝔐.N)).ne
  simp [ins_bv, o]
example (a : 𝔐.N) : atX (As (Al (Im (El (bv 0) (bX 1)) (El (bv 0) (bX 0))))) a = As (Al (Im (El (bv 0) (fX a)) (El (bv 0) (bX 0)))) := by
  have o : (0 : 𝔐.N) ≠ 1 := by simpa using (lt_succ_self (0 : 𝔐.N)).ne
  simp [ins_bX, o]
/-- "No quantifier over sets" is exactly the usual condition, sign by sign. -/
example (s t X A B F : 𝔐.N) : sh (Fa : 𝔐.N) = 0 ∧ sh (Eq' s t) = 0 ∧ sh (El t X) = 0 ∧ (sh (Im A B) = 0 ↔ sh A = 0 ∧ sh B = 0) ∧ (sh (Al F) = 0 ↔ sh F = 0) ∧ sh (As F) ≠ 0 :=
  ⟨sh_Ne _ _, sh_Eq _ _, sh_El _ _, sh_im, sh_hal, sh_has⟩
/-- "The variable occurs", sign by sign. -/
example (a b s t X A B F : 𝔐.N) : (Oc (fv a) (fv b : 𝔐.N) ↔ a = b) ∧ (Oc (fX a) (fX b : 𝔐.N) ↔ a = b) ∧ ¬ Oc (fv a) (fX b : 𝔐.N) ∧ ¬ Oc (fX a) (fv b : 𝔐.N) ∧
    (Oc a (El t X) ↔ Oc a t ∨ Oc a X) ∧ (Oc a (Im A B) ↔ Oc a A ∨ Oc a B) ∧ (Oc a (Al F) ↔ Oc a F) ∧ (Oc a (As F) ↔ Oc a F) :=
  ⟨by simp [eq_comm], by simp [eq_comm], by simp, by simp, oc_El, oc_Or, oc_Al, oc_As⟩
/-- Parameters of both sorts: x ∈ Y → x = y may be used in comprehension; ∀X x ∈ X may not, but in induction it may. -/
example (y Y : 𝔐.N) : Axm (cax (Im (El (bv 0) (fX Y)) (Eq' (bv 0) (fv y)))) := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  exact .comp (hf_im.mpr ⟨hf_el.mpr ⟨tm_bv.mpr o, vb_fX⟩, hf_eq.mpr ⟨tm_bv.mpr o, tm_fv⟩⟩) (sh_im.mpr ⟨sh_El _ _, sh_Eq _ _⟩)
example : Fo1 (As (El (bv 0) (bX 0)) : 𝔐.N) := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  exact hf_as.mpr (hf_el.mpr ⟨tm_bv.mpr o, vb_bX.mpr (by simpa using o)⟩)
/-- s = s is not an axiom, but is derived: from s + 0 = s twice. -/
theorem refl_hder {s : 𝔐.N} (hs : Te s) : ∃ d, HDer d ∧ fml d = Eq' s s := by
  have h0 : Te (Ad s (cst 0)) := tm_Ad.mpr ⟨hs, tm_zero⟩
  have e0 : Hf 0 0 (Eq' (Ad s (cst 0)) s) := hf_eq.mpr ⟨h0, hs⟩
  have es : Hf 0 0 (Eq' s s) := hf_eq.mpr ⟨hs, hs⟩
  obtain ⟨d, hd, x⟩ := axm_hder (Axm.ad0 hs)
  obtain ⟨e, he, y⟩ := axm_hder (Axm.eq h0 hs hs)
  exact ⟨_, hder_mp.mpr ⟨e0, es, ⟨hd, x⟩, hder_mp.mpr ⟨e0, hf_im.mpr ⟨e0, es⟩, ⟨hd, x⟩, he, y⟩, fml_mp⟩, fml_mp⟩
end

/-- **The main theorem in the reader's words, from `nd_u2_prv`**: in a model of RCA₀ in which no sequence of canonical codes descends, no finite sequence (s, n) of formulas, given by a code s of the model,
in which each formula is an axiom or comes from earlier ones, ends in ⊥. -/
theorem own (𝔐 : Model.{0}) [RCA0 𝔐] (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ s n : 𝔐.N, (∀ i, i ≤ n → Good (ent s) i) ∧ ent s n = Fa := by
  rintro ⟨s, n, h, e⟩
  obtain ⟨d, hd, x⟩ := seq_hder (f := ent s) (by gdd) h
  have t : Syn.Tru 𝔐 (ndSent ⟹ u2Sent) := prv_iff.{0}.mp nd_u2_prv 𝔐 (rca_iff.mpr ‹_›)
  exact (tru_u2Sent 𝔐).mp (sat_imp.mp t ((tru_ndSent 𝔐).mpr w)) ⟨d, hd, x.trans e⟩
/-- The same for S, from `nd_s_prv`: every derivation has a formula in its end sequent. -/
theorem ownS (𝔐 : Model.{0}) [RCA0 𝔐] (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) (d : 𝔐.N) (h : Der d) : ∃ X, Mem X (need d) := by
  by_contra c
  have t : Syn.Tru 𝔐 (ndSent ⟹ sSent) := prv_iff.{0}.mp nd_s_prv 𝔐 (rca_iff.mpr ‹_›)
  exact (tru_sSent 𝔐).mp (sat_imp.mp t ((tru_ndSent 𝔐).mpr w)) ⟨d, h, nil_iff.mpr fun X m => c ⟨X, m⟩⟩
#print axioms own
#print axioms ownS
#print axioms refl_hder
#print axioms Std.hder_true
#print axioms Std.u2Sent_nat
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
