import LogicUnity.CrossRepo.RoadWeakBaseGtzHilFm

/-!
# WEAK BASE: A, ¬A for every formula code of PAT, inside every model of RCA₀

* **`ex_ind`**: induction for "for all k with k + x ≤ C there is e with R x k e", R bounded. It is Σ⁰₁ induction with Σ⁰₁ collection (`bounding`).
* `opn q k A`: free variables for all open places from k on at once; the place i gets the variable q − (i − k). `ins_opn`: the variable q + 1 put into `opn q (k+1) A` at k gives `opn (q+1) k A`. So the instances of a subformula come from the subformula itself, and an induction on codes works although an instance may have a larger code than ∀xA.
* **`idn_fm`**: PAT derives A, ¬A for every A with `Fm 0 A`, nonstandard ones included. `fo_fm`: so the rules of `RoadWeakBaseGtzStdPa` for → apply to every formula code.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Induction for "there is e"**, with a parameter k below a bound. -/
theorem ex_ind {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (C : 𝔐.N)
    (s : ∀ x, (∀ y, y < x → ∀ k, k + y ≤ C → ∃ e, R y k e) → ∀ k, k + x ≤ C → ∃ e, R x k e) (x k : 𝔐.N) (l : k + x ≤ C) : ∃ e, R x k e := by
  have key : ∀ n, ∃ B, ∀ x, x < n → ∀ k, k < C + 1 → ∃ e, e < B ∧ (k + x ≤ C → R x k e) := by
    refine RCA0.induction (fun n => ∃ B, ∀ x, x < n → ∀ k, k < C + 1 → ∃ e, e < B ∧ (k + x ≤ C → R x k e)) (Sig1.mk (R := fun v B => ∀ x, x < v 0 → ∀ k, k < C + 1 → ∃ e, e < B ∧ (k + x ≤ C → R x k e)) (by gdd [h.ap3])) ⟨0, fun x l => absurd l (RCA0.not_lt_zero x)⟩ ?_
    rintro n ⟨B, hB⟩
    obtain ⟨B', hB'⟩ := bounding (R := fun k e => k + n ≤ C → R n k e) (Sig0.sig1 (by gdd [h.ap3])) (C + 1) fun k _ => by
      by_cases l : k + n ≤ C
      · obtain ⟨e, r⟩ := s n (fun y ly k lk => by
          obtain ⟨e, -, r⟩ := hB y ly k ((lt_succ _ _).mpr (lt_or_eq_of_le (le_self_add.trans lk)))
          exact ⟨e, r lk⟩) k l
        exact ⟨e, fun _ => r⟩
      · exact ⟨0, fun l' => absurd l' l⟩
    refine ⟨B + B', fun x lx k lk => ?_⟩
    rcases (lt_succ _ _).mp lx with lx | rfl
    · obtain ⟨e, l, r⟩ := hB x lx k lk
      exact ⟨e, l.trans_le le_self_add, r⟩
    · obtain ⟨e, l, r⟩ := hB' k lk
      exact ⟨e, l.trans_le le_add_self, r⟩
  obtain ⟨B, hB⟩ := key (x + 1)
  obtain ⟨e, -, r⟩ := hB x (lt_succ_self x) k ((lt_succ _ _).mpr (lt_or_eq_of_le (le_self_add.trans l)))
  exact ⟨e, r l⟩

/-! ### All open places at once -/

section
variable {i j d q : 𝔐.N}
theorem succ_le {x y : 𝔐.N} (h : x < y) : x + 1 ≤ y := by
  obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h; rw [show x + d + 1 = x + 1 + d by ring]; exact le_self_add
theorem mns_of (i d : 𝔐.N) : mns (i + d) i = d := add_left_cancel (mns_add (𝔐 := 𝔐) (i := i) (j := i + d) le_self_add)
theorem mns_le (j i : 𝔐.N) : mns j i ≤ j := by
  rcases le_or_gt i j with h | h
  · exact le_add_self.trans_eq (mns_add h)
  · rw [mns_lt h]; exact zero_le
theorem mns_succ (q d : 𝔐.N) : mns (q + 1) (d + 1) = mns q d := by
  rcases le_or_gt d q with h | h
  · obtain ⟨e, rfl⟩ := (le_iff _ _).mp h
    rw [mns_of, show d + e + 1 = d + 1 + e by ring, mns_of]
  · rw [mns_lt h, mns_lt (add_lt_add_left h 1)]
end

open Classical in
noncomputable def opnG (q k x : 𝔐.N) : 𝔐.N := if hd x = L 2 ∧ k ≤ p1 x then fv (mns q (mns (p1 x) k)) else x
theorem fn_opnG : Fn fun v : Fin 3 → 𝔐.N => opnG (v 0) (v 1) (v 2) := by unfold opnG; gdd [fn_mns.app2]
/-- **Free variables for all open places from k on**: q − (i − k) for the place i. -/
noncomputable def opn (q k x : 𝔐.N) : 𝔐.N := sbR fn_opnG fn_ndN q k x
theorem fn_opn : Fn fun v : Fin 3 → 𝔐.N => opn (v 0) (v 1) (v 2) := fn_sbR (hG := fn_opnG) (hM := fn_ndN)
section
variable {q k K n A B F s t c : 𝔐.N}
@[simp] theorem opn_cst : opn q k (cst n) = cst n := by rw [opn, sb_cst, opnG, if_neg (by simp)]
@[simp] theorem opn_fv : opn q k (fv n) = fv n := by rw [opn, sb_fv, opnG, if_neg (by simp)]
theorem opn_up (h : k ≤ n) : opn q k (bv n) = fv (mns q (mns n k)) := by rw [opn, sb_bv, opnG, if_pos (by simpa using h), p1_nd]
theorem opn_low (h : n < k) : opn q k (bv n) = bv n := by rw [opn, sb_bv, opnG, if_neg (by simpa using h)]
@[simp] theorem opn_Sc : opn q k (Sc A) = Sc (opn q k A) := sb_Sc
@[simp] theorem opn_Ad : opn q k (Ad A B) = Ad (opn q k A) (opn q k B) := sb_Ad
@[simp] theorem opn_Mu : opn q k (Mu A B) = Mu (opn q k A) (opn q k B) := sb_Mu
@[simp] theorem opn_Eq : opn q k (Eq' A B) = Eq' (opn q k A) (opn q k B) := sb_Eq
@[simp] theorem opn_Ne : opn q k (Ne' A B) = Ne' (opn q k A) (opn q k B) := sb_Ne
@[simp] theorem opn_An : opn q k (An A B) = An (opn q k A) (opn q k B) := sb_An
@[simp] theorem opn_Or : opn q k (Or' A B) = Or' (opn q k A) (opn q k B) := sb_Or
@[simp] theorem opn_Al : opn q k (Al F) = Al (opn q (k + 1) F) := sb_Al
@[simp] theorem opn_Ex : opn q k (Ex' F) = Ex' (opn q (k + 1) F) := sb_Ex

theorem opnT_id (h : Tm K t) (l : K ≤ k) : opn q k t = t :=
  tm_ind (R := fun t => opn q k t = t) (by gdd [fn_opn.app3]) (by simp) (by simp) (fun i h => opn_low (h.trans_le l)) (fun _ a => by simp [a]) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
/-- Without open places nothing changes. -/
theorem opn_id (h : Fm K A) (l : K ≤ k) : opn q k A = A :=
  fm_ind (R := fun A K k => K ≤ k → opn q k A = A) (by gdd [fn_opn.app3]) (fun _ _ _ _ a b l => by simp [opnT_id a l, opnT_id b l]) (fun _ _ _ _ a b l => by simp [opnT_id a l, opnT_id b l])
    (fun _ _ _ _ _ _ a b l => by simp [a l, b l]) (fun _ _ _ _ _ _ a b l => by simp [a l, b l]) (fun _ _ _ _ a l => by simp [a (add_le_add_left l 1)]) (fun _ _ _ _ a l => by simp [a (add_le_add_left l 1)]) h k l
theorem tm_opn (h : Tm K t) : Tm k (opn q k t) :=
  tm_ind (R := fun t => Tm k (opn q k t)) (by gdd [fn_opn.app3, sig_tm.ap2]) (by simp) (by simp) (fun i _ => by
      rcases lt_or_ge i k with l | l
      · rw [opn_low l]; exact tm_bv.mpr l
      · rw [opn_up l]; exact tm_fv) (fun _ a => by simp [a]) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
theorem fm_opn (h : Fm K A) (k : 𝔐.N) : Fm k (opn q k A) :=
  fm_ind (R := fun A _ k => Fm k (opn q k A)) (by gdd [fn_opn.app3, sig_fm.ap2]) (fun _ _ _ _ a b => by simp [tm_opn a, tm_opn b]) (fun _ _ _ _ a b => by simp [tm_opn a, tm_opn b])
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h k
theorem insT_opn (h : Tm K t) : ins (fv (q + 1)) k (opn q (k + 1) t) = opn (q + 1) k t :=
  tm_ind (R := fun t => ins (fv (q + 1)) k (opn q (k + 1) t) = opn (q + 1) k t) (by gdd [fn_opn.app3, fn_ins.app3]) (by simp) (by simp) (fun i _ => by
      rcases lt_trichotomy i k with l | rfl | l
      · rw [opn_low (l.trans (lt_succ_self k)), opn_low l, ins_bv_other _ _ _ l.ne]
      · have e : mns i i = 0 := by have := mns_of i 0; rwa [_root_.add_zero] at this
        have e' : mns (q + 1) 0 = q + 1 := by have := mns_of 0 (q + 1); rwa [zero_add] at this
        rw [opn_low (lt_succ_self i), ins_bv_same, opn_up le_rfl, e, e']
      · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
        rw [opn_up (by rw [show k + d + 1 = k + 1 + d by ring]; exact le_self_add), opn_up l.le, ins_fv, show mns (k + d + 1) (k + 1) = d by rw [show k + d + 1 = k + 1 + d by ring, mns_of],
          show mns (k + d + 1) k = d + 1 by rw [show k + d + 1 = k + (d + 1) by ring, mns_of], mns_succ]) (fun _ a => by simp [a]) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
/-- **One more place.** -/
theorem ins_opn (h : Fm K A) (k : 𝔐.N) : ins (fv (q + 1)) k (opn q (k + 1) A) = opn (q + 1) k A :=
  fm_ind (R := fun A _ k => ins (fv (q + 1)) k (opn q (k + 1) A) = opn (q + 1) k A) (by gdd [fn_opn.app3, fn_ins.app3]) (fun _ _ _ _ a b => by simp [insT_opn a, insT_opn b]) (fun _ _ _ _ a b => by simp [insT_opn a, insT_opn b])
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h k
theorem fst_lt (j : ℕ) (x y : 𝔐.N) : x < nd j x y := by have := p1_lt (nd_ne j x y); rwa [p1_nd] at this
theorem snd_lt (j : ℕ) (x y : 𝔐.N) : y < nd j x y := by have := p2_lt (nd_ne j x y); rwa [p2_nd] at this
theorem ocT_opn (h : Tm K t) : t ≤ q → ¬ Oc (q + 1) (opn q k t) :=
  tm_ind (R := fun t => t ≤ q → ¬ Oc (q + 1) (opn q k t)) (by gdd [fn_opn.app3, sig_oc.ap2]) (by simp) (fun a l => by
      rw [opn_fv, oc_fv]; rintro rfl; exact (((fst_lt 1 _ _).trans_le l).trans (lt_succ_self q)).false) (fun i _ _ => by
      rcases lt_or_ge i k with l | l
      · rw [opn_low l]; simp
      · rw [opn_up l, oc_fv]; exact fun e => ((mns_le q _).trans_lt (lt_succ_self q)).ne e) (fun _ a l => by simpa using a ((fst_lt _ _ _).le.trans l))
    (fun _ _ a b l => by simp [a ((fst_lt _ _ _).le.trans l), b ((snd_lt _ _ _).le.trans l)]) (fun _ _ a b l => by simp [a ((fst_lt _ _ _).le.trans l), b ((snd_lt _ _ _).le.trans l)]) h
/-- The variable q + 1 is new. -/
theorem oc_opn (h : Fm K A) (k : 𝔐.N) : A ≤ q → ¬ Oc (q + 1) (opn q k A) :=
  fm_ind (R := fun A _ k => A ≤ q → ¬ Oc (q + 1) (opn q k A)) (by gdd [fn_opn.app3, sig_oc.ap2]) (fun _ _ _ _ a b l => by simp [ocT_opn a ((fst_lt _ _ _).le.trans l), ocT_opn b ((snd_lt _ _ _).le.trans l)])
    (fun _ _ _ _ a b l => by simp [ocT_opn a ((fst_lt _ _ _).le.trans l), ocT_opn b ((snd_lt _ _ _).le.trans l)]) (fun _ _ _ _ _ _ a b l => by simp [a ((fst_lt _ _ _).le.trans l), b ((snd_lt _ _ _).le.trans l)])
    (fun _ _ _ _ _ _ a b l => by simp [a ((fst_lt _ _ _).le.trans l), b ((snd_lt _ _ _).le.trans l)]) (fun _ _ _ _ a l => by simpa using a ((fst_lt _ _ _).le.trans l)) (fun _ _ _ _ a l => by simpa using a ((fst_lt _ _ _).le.trans l)) h k
theorem fm_ins0 (hc : Tm 0 c) (h : Fm 1 A) : Fm 0 (ins c 0 A) := fm_ins hc (by rwa [zero_add])
end

/-! ### A, ¬A -/

section
variable {A B F a s t : 𝔐.N}
theorem idn_neg (h : Dv {A, ng A}) (f : Fm 0 A) : Dv {ng A, ng (ng A)} := by rw [ng_ng f]; exact h.mono (by intro X; simp; tauto)
theorem idn_or (h : Dv {A, ng A}) (k : Dv {B, ng B}) (f : Fm 0 A) (g : Fm 0 B) : Dv {Or' A B, ng (Or' A B)} := by
  rw [ng_Or]
  refine Dv.or (Γ := {_}) ?_ (fm_Or.mpr ⟨f, g⟩)
  exact (Dv.and (Γ := {A, B}) (h.mono (by intro X; simp; tauto)) (k.mono (by intro X; simp; tauto)) (fm_An.mpr ⟨fm_ng f, fm_ng g⟩)).mono (by intro X; simp; tauto)
theorem idn_al (h : Dv {ins (fv a) 0 F, ng (ins (fv a) 0 F)}) (f : Fm 1 F) (o : ¬ Oc a F) : Dv {Al F, ng (Al F)} := by
  rw [ng_Al]
  have E := Dv.exi (A := ng F) (t := fv a) (Γ := {ins (fv a) 0 F}) (by rw [ins_ng f]; exact h.mono (by intro X; simp; tauto)) (fm_Ex.mpr (by rw [zero_add]; exact fm_ng f)) tm_fv
  exact Dv.all (Γ := {Ex' (ng F)}) (E.mono (by intro X; simp; tauto)) (fm_Al.mpr (by rwa [zero_add])) o fun X hX => by rw [Set.mem_singleton_iff.mp hX, oc_Ex, oc_ng f]; exact o
theorem dv_iff {A B : 𝔐.N} : Dv {A, B} ↔ ∃ e, Der e ∧ ∀ X, X < need e → Mem X (need e) → X = A ∨ X = B :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h X _ m => h X m, fun h X m => h X (mem_lt m) m⟩
/-- **PAT derives A, ¬A for every formula code A.** -/
theorem idn_fm (h : Fm 0 A) : Dv {A, ng A} := by
  let C := A + A
  let R : 𝔐.N → 𝔐.N → 𝔐.N → Prop := fun x q e => (∃ K, K < C + 1 ∧ K + x ≤ C ∧ Fm K x) → x ≤ q → Der e ∧ ∀ X, X < need e → Mem X (need e) → X = opn q 0 x ∨ X = ng (opn q 0 x)
  suffices S : ∀ x, (∀ y, y < x → ∀ k, k + y ≤ C → ∃ e, R y k e) → ∀ k, k + x ≤ C → ∃ e, R x k e by
    obtain ⟨e, r⟩ := ex_ind (R := R) (by simp only [R]; gdd [sig_fm.ap2, sig_der.ap1, fn_need.app1, sig_mem.ap2, fn_opn.app3, fn_ng.app1]) C S A A le_rfl
    have := dv_iff.mpr ⟨e, r ⟨0, (lt_succ _ _).mpr (lt_or_eq_of_le zero_le), by rw [zero_add]; exact le_self_add, h⟩ le_rfl⟩
    rwa [opn_id h le_rfl] at this
  intro x ih q lq
  by_cases H : (∃ K, K < C + 1 ∧ K + x ≤ C ∧ Fm K x) ∧ x ≤ q
  swap
  · exact ⟨0, fun a b => absurd ⟨a, b⟩ H⟩
  obtain ⟨⟨K, -, lK, f⟩, xq⟩ := H
  suffices D : Dv {opn q 0 x, ng (opn q 0 x)} by
    obtain ⟨e, r⟩ := dv_iff.mp D
    exact ⟨e, fun _ _ => r⟩
  have ih : ∀ y, y < x → ∀ q', q' + y ≤ C → ∀ K', K' + y ≤ C → Fm K' y → y ≤ q' → Dv {opn q' 0 y, ng (opn q' 0 y)} := fun y l q' lq' K' lK' f' l' => by
    obtain ⟨e, r⟩ := ih y l q' lq'
    exact dv_iff.mpr ⟨e, r ⟨K', (lt_succ _ _).mpr (lt_or_eq_of_le (le_self_add.trans lK')), lK', f'⟩ l'⟩
  have x0 : x ≠ 0 := by rintro rfl; have := fm_iff.mp f; simp [eq_comm (a := (0 : 𝔐.N))] at this
  have l1 := p1_lt x0
  have l2 := p2_lt x0
  have i1 : Fm K (p1 x) → Dv {opn q 0 (p1 x), ng (opn q 0 (p1 x))} := fun f => ih _ l1 q ((add_le_add_right l1.le q).trans lq) K ((add_le_add_right l1.le K).trans lK) f (l1.le.trans xq)
  have i2 : Fm K (p2 x) → Dv {opn q 0 (p2 x), ng (opn q 0 (p2 x))} := fun f => ih _ l2 q ((add_le_add_right l2.le q).trans lq) K ((add_le_add_right l2.le K).trans lK) f (l2.le.trans xq)
  have s1 : ∀ n : 𝔐.N, n + 1 + p1 x ≤ n + x := fun n => by rw [add_assoc, add_comm 1]; exact add_le_add_right (succ_le l1) n
  have i3 : Fm (K+1) (p1 x) → Dv {ins (fv (q+1)) 0 (opn q (0+1) (p1 x)), ng (ins (fv (q+1)) 0 (opn q (0+1) (p1 x)))} := fun f => by
    rw [ins_opn f]; exact ih _ l1 (q+1) ((s1 q).trans lq) (K+1) ((s1 K).trans lK) f ((l1.le.trans xq).trans (lt_succ_self q).le)
  have at0 : ∀ s t : 𝔐.N, Tm 0 s → Tm 0 t → Dv {Eq' s t, ng (Eq' s t)} := fun s t hs ht => by
    rw [ng_Eq]; exact Dv.ax (u := cst 0) (v := cst 0) 0 (.inl rfl) hs ht tm_zero tm_zero fun X m => by simpa [axl] using m
  rcases fm_iff.mp f with ⟨e | e, h, k⟩ | ⟨e | e, h, k⟩ | ⟨e | e, h⟩
  · rw [e, opn_Eq]; exact at0 _ _ (tm_opn h) (tm_opn k)
  · rw [e, opn_Ne]; have := idn_neg (at0 _ _ (tm_opn (q := q) h) (tm_opn (q := q) k)) (by simp [tm_opn h, tm_opn k]); rwa [ng_Eq] at this
  · have f1 := fm_opn (q := q) h 0
    have f2 := fm_opn (q := q) k 0
    have := idn_neg (idn_or (idn_neg (i1 h) f1) (idn_neg (i2 k) f2) (fm_ng f1) (fm_ng f2)) (fm_Or.mpr ⟨fm_ng f1, fm_ng f2⟩)
    rw [ng_Or, ng_ng f1, ng_ng f2] at this
    rwa [e, opn_An]
  · rw [e, opn_Or]; exact idn_or (i1 h) (i2 k) (fm_opn h 0) (fm_opn k 0)
  · have f1 := fm_opn (q := q) h (0+1)
    have o := oc_opn (q := q) h (0+1) (l1.le.trans xq)
    rw [e, opn_Al]; exact idn_al (i3 h) (by rwa [zero_add] at f1 ⊢) o
  · have f1 := fm_opn (q := q) h (0+1)
    have o := oc_opn (q := q) h (0+1) (l1.le.trans xq)
    have f0 := fm_ins (tm_fv (a := q+1)) f1
    have := idn_neg (idn_al (a := q+1) (F := ng (opn q (0+1) (p1 x))) (by rw [ins_ng f1]; exact idn_neg (i3 h) f0) (by have := fm_ng f1; rwa [zero_add] at this ⊢) (by rwa [oc_ng f1])) (fm_Al.mpr (fm_ng f1))
    rw [ng_Al, ng_ng f1] at this
    rwa [e, opn_Ex]
/-- What the rules of `RoadWeakBaseGtzStdPa` for → need holds for every formula code. -/
theorem fo_fm (h : Fm 0 A) : Fo A := ⟨h, fm_ng h, ng_ng h, idn_fm h⟩
end
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
