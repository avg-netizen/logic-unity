import LogicUnity.CrossRepo.RoadWeakBaseCvbCov

/-!
# WEAK BASE, the case of Kruskal's theorem, part 1: small signatures, and trees of sources as terms of a small signature, in every model of RCA₀

Terms over one constant c, g (one place), h and k (two places), f (three places) are written as trees of Σ in which c = `atom 2` stands in the places that are not used: g x = b₃(c,c,x), h x y = b₀(x,y,c), k x y = b₁(x,y,c), f x y z = b₂(x,y,z).

* `Cx A P t`: t is such a term, its symbols have their numbers in A (h 0, k 1, f 2, g 3), and the second place of each k satisfies P. `Lab`: only c, h, k. **`Nt`**: all symbols, but the second place of k contains only c, h, k. `Fu`: all symbols, all terms.
* `D`: a map from trees of sources to terms, `K`: the same for exponents, with values in `Lab` (`K_lab`), and their clauses. That they make no false embeddings is in part 2.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ktc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The symbols -/

def cc : 𝔐.N := atom (1 + 1)
def gg (x : 𝔐.N) : 𝔐.N := node (1 + 1 + 1) cc cc x
def hh (x y : 𝔐.N) : 𝔐.N := node 0 x y cc
def kk (x y : 𝔐.N) : 𝔐.N := node 1 x y cc
def ff (x y z : 𝔐.N) : 𝔐.N := node (1 + 1) x y z

/-! ### The embedding -/

section
variable {j x y z s t : 𝔐.N}
theorem emb_shape (h : Emb s t) : (∃ i, t = atom i) ∨ ∃ j x y z, t = node j x y z := by
  rcases emb_iff.mp h with h | h
  · exact .inl ⟨_, h.1⟩
  · exact .inr ⟨_, _, _, _, h.1⟩
/-- What contains a node contains its three branches. -/
theorem emb_sub (h : Emb (node j x y z) t) : Emb x t ∧ Emb y t ∧ Emb z t := by
  refine strong1 (R := fun t => Emb (node j x y z) t → Emb x t ∧ Emb y t ∧ Emb z t) (by rdd [sig_emb.ap2]) (fun t ih h => ?_) t h
  rcases emb_shape h with ⟨i, rfl⟩ | ⟨j', a, b, c, rfl⟩
  · exact absurd (emb_atom.mp h) (node_ne_atom _ _ _ _ _)
  · obtain ⟨la, lb, lc⟩ := lt_node j' a b c
    simp only [emb_node]
    rcases emb_node.mp h with h | h | h | ⟨x', y', z', e, k1, k2, k3⟩
    · have := ih _ la h; tauto
    · have := ih _ lb h; tauto
    · have := ih _ lc h; tauto
    · obtain ⟨-, rfl, rfl, rfl⟩ := node_inj.mp e; tauto
theorem not_atom {i : 𝔐.N} : ¬ Emb (node j x y z) (atom i) := fun h => node_ne_atom _ _ _ _ _ (emb_atom.mp h)
/-- An embedding of a node in a node goes into a branch, or it keeps the symbol and goes branch by branch. -/
theorem emb_nn {j' x' y' z' : 𝔐.N} : Emb (node j x y z) (node j' x' y' z') ↔ (Emb (node j x y z) x' ∨ Emb (node j x y z) y' ∨ Emb (node j x y z) z') ∨ (j = j' ∧ Emb x x' ∧ Emb y y' ∧ Emb z z') := by
  rw [emb_node]
  constructor
  · rintro (h | h | h | ⟨a, b, c, e, k⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := node_inj.mp e; exact .inr ⟨rfl, k⟩
  · rintro ((h | h | h) | ⟨rfl, k⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨_, _, _, rfl, k⟩))
theorem emb_in {j' x' y' z' : 𝔐.N} (h : Emb s x' ∨ Emb s y' ∨ Emb s z') : Emb s (node j' x' y' z') := emb_node.mpr (by tauto)
end

/-! ### Terms -/

/-- The unused places hold c, and the second place of k satisfies P. -/
def Shp (P : 𝔐.N → Prop) (t : 𝔐.N) : Prop :=
  (lb t = 0 ∧ t3 t = cc) ∨ (lb t = 1 ∧ t3 t = cc ∧ P (t2 t)) ∨ lb t = 1 + 1 ∨ (lb t = 1 + 1 + 1 ∧ t1 t = cc ∧ t2 t = cc)

theorem sig_shp {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shp P (v 0) := by unfold Shp cc; tdd [hP.ap1]

open Classical in
theorem cx_ex (A P : 𝔐.N → Prop) : ∃ T : 𝔐.N → Prop, (Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A (v 0)) → (Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) → (Sig0 𝔐 fun v : Fin 1 → 𝔐.N => T (v 0)) ∧
    ∀ t, T t ↔ t = cc ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A (lb t) ∧ Shp P t ∧ T (t1 t) ∧ T (t2 t) ∧ T (t3 t)) := by
  by_cases hA : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A (v 0)
  swap; · exact ⟨fun _ => True, fun h => absurd h hA⟩
  by_cases hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)
  swap; · exact ⟨fun _ => True, fun _ h => absurd h hP⟩
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A (lb t) ∧ Shp P t ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1) then 1 else 0)
    (by tdd [hA.ap1, (sig_shp hP).ap1])
  refine ⟨fun t => F t = 1, fun _ _ => ⟨by rdd [hF.app1], fun t => ?_⟩⟩
  obtain ⟨s, h, val⟩ := e t
  beta_reduce
  have key : F t = 1 ↔ t = cc ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A (lb t) ∧ Shp P t ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1) := by
    conv_lhs => rw [h]
    split_ifs with c
    · exact iff_of_true rfl c
    · exact iff_of_false (fun h => one_ne h.symm) c
  rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : t ≠ 0 := by rw [h]; exact node_ne _ _ _ _
  rw [val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)]
/-- **t is a term whose symbols have their numbers in A, and the second place of each k satisfies P.** -/
def Cx (A P : 𝔐.N → Prop) (t : 𝔐.N) : Prop := (cx_ex A P).choose t

section
variable {A P : 𝔐.N → Prop} (hA : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A (v 0)) (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0))
include hA hP
theorem sig_cx : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cx A P (v 0) := ((cx_ex A P).choose_spec hA hP).1
theorem cx_iff {t : 𝔐.N} : Cx A P t ↔ t = cc ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A (lb t) ∧ Shp P t ∧ Cx A P (t1 t) ∧ Cx A P (t2 t) ∧ Cx A P (t3 t)) := ((cx_ex A P).choose_spec hA hP).2 t
theorem cx_cc : Cx A P cc := (cx_iff hA hP).mpr (.inl rfl)
theorem cx_node {j x y z : 𝔐.N} : Cx A P (node j x y z) ↔ A j ∧ Shp P (node j x y z) ∧ Cx A P x ∧ Cx A P y ∧ Cx A P z := by
  rw [cx_iff hA hP]; simp [cc]
theorem cx_hh {x y : 𝔐.N} : Cx A P (hh x y) ↔ A 0 ∧ Cx A P x ∧ Cx A P y := by
  rw [hh, cx_node hA hP]; simp [Shp, cx_cc hA hP]
theorem cx_kk {x y : 𝔐.N} : Cx A P (kk x y) ↔ A 1 ∧ P y ∧ Cx A P x ∧ Cx A P y := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  rw [kk, cx_node hA hP]; simp only [Shp, lb_node, t1_node, t2_node, t3_node, n1.symm, n4, n5, cx_cc hA hP]; tauto
theorem cx_ff {x y z : 𝔐.N} : Cx A P (ff x y z) ↔ A (1 + 1) ∧ Cx A P x ∧ Cx A P y ∧ Cx A P z := by
  rw [ff, cx_node hA hP]; simp only [Shp, lb_node]; tauto
theorem cx_gg {x : 𝔐.N} : Cx A P (gg x) ↔ A (1 + 1 + 1) ∧ Cx A P x := by
  rw [gg, cx_node hA hP]; simp only [Shp, lb_node, t1_node, t2_node, cx_cc hA hP]; tauto
/-- **The five forms of a term.** -/
theorem cx_cases {t : 𝔐.N} (h : Cx A P t) : t = cc ∨ (∃ x y, t = hh x y ∧ Cx A P x ∧ Cx A P y) ∨ (∃ x y, t = kk x y ∧ P y ∧ Cx A P x ∧ Cx A P y) ∨
    (∃ x y z, t = ff x y z ∧ Cx A P x ∧ Cx A P y ∧ Cx A P z) ∨ ∃ x, t = gg x ∧ Cx A P x := by
  rcases (cx_iff hA hP).mp h with h | ⟨e, -, (⟨a, b⟩ | ⟨a, b, c⟩ | a | ⟨a, b, c⟩), k1, k2, k3⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, _, by rwa [a, b] at e, k1, k2⟩)
  · exact .inr (.inr (.inl ⟨_, _, by rwa [a, b] at e, c, k1, k2⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, by rwa [a] at e, k1, k2, k3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, by rwa [a, b, c] at e, k3⟩)))
/-- Fewer symbols, or a stronger condition on the second place of k. -/
theorem cx_mono {A' P' : 𝔐.N → Prop} (hA' : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A' (v 0)) (hP' : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P' (v 0)) (a : ∀ j, A j → A' j) (p : ∀ y, P y → P' y) {t : 𝔐.N} (h : Cx A P t) : Cx A' P' t := by
  refine strong1 (R := fun t => Cx A P t → Cx A' P' t) (by rdd [(sig_cx hA hP).ap1, (sig_cx hA' hP').ap1]) (fun t ih h => ?_) t h
  rcases (cx_iff hA hP).mp h with h | ⟨e, u, v, k1, k2, k3⟩
  · rw [h]; exact cx_cc hA' hP'
  · have h0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    refine (cx_iff hA' hP').mpr (.inr ⟨e, a _ u, ?_, ih _ (t1_lt h0) k1, ih _ (t2_lt h0) k2, ih _ (t3_lt h0) k3⟩)
    unfold Shp at v ⊢; have := p (t2 t); tauto
/-- The constant is embedded in each term. -/
theorem c_emb {t : 𝔐.N} (h : Cx A P t) : Emb cc t := by
  refine strong1 (R := fun t => Cx A P t → Emb cc t) (by unfold cc; tdd [(sig_cx hA hP).ap1, sig_emb.ap2]) (fun t ih h => ?_) t h
  rcases (cx_iff hA hP).mp h with h | ⟨e, -, -, k1, -, -⟩
  · rw [h]; exact emb_atom.mpr rfl
  · have h0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]; exact emb_in (.inl (ih _ (t1_lt h0) k1))
end

/-! ### The classes -/

def All (_ : 𝔐.N) : Prop := True
theorem sig_all : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => All (v 0) := (Fn.eqF (𝔐 := 𝔐) (.const 0) (.const 0)).of_iff fun _ => by simp [All]
def Low (j : 𝔐.N) : Prop := j = 0 ∨ j = 1
theorem sig_low : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Low (v 0) := by unfold Low; rdd
/-- **Labels**: the terms over c, h, k. -/
def Lab (t : 𝔐.N) : Prop := Cx Low All t
theorem sig_lab : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Lab (v 0) := sig_cx sig_low sig_all
/-- **The terms over c, g, h, k, f in which the second place of k contains neither g nor f.** -/
def Nt (t : 𝔐.N) : Prop := Cx All Lab t
theorem sig_nt : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nt (v 0) := sig_cx sig_all sig_lab
/-- **All terms over c, g, h, k, f.** -/
def Fu (t : 𝔐.N) : Prop := Cx All All t
theorem sig_fu : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fu (v 0) := sig_cx sig_all sig_all

section
variable {x y z t : 𝔐.N}
theorem lab_cc : Lab (cc : 𝔐.N) := cx_cc sig_low sig_all
theorem lab_hh : Lab (hh x y) ↔ Lab x ∧ Lab y := (cx_hh sig_low sig_all).trans (and_iff_right (.inl rfl))
theorem lab_kk : Lab (kk x y) ↔ Lab x ∧ Lab y := (cx_kk sig_low sig_all).trans ⟨fun h => h.2.2, fun h => ⟨.inr rfl, trivial, h⟩⟩
theorem lab_cases (h : Lab t) : t = cc ∨ (∃ x y, t = hh x y ∧ Lab x ∧ Lab y) ∨ ∃ x y, t = kk x y ∧ Lab x ∧ Lab y := by
  obtain ⟨-, n2, n3, n4, n5, -⟩ := lab_ne (𝔐 := 𝔐)
  rcases cx_cases sig_low sig_all h with h | h | ⟨x, y, e, -, k⟩ | ⟨x, y, z, rfl, -⟩ | ⟨x, rfl, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨x, y, e, k⟩)
  · rcases ((cx_ff sig_low sig_all).mp h).1 with h | h
    · exact absurd h.symm n2
    · exact absurd h.symm n4
  · rcases ((cx_gg sig_low sig_all).mp h).1 with h | h
    · exact absurd h.symm n3
    · exact absurd h.symm n5
theorem nt_cc : Nt (cc : 𝔐.N) := cx_cc sig_all sig_lab
/-- Labels are terms of the class. -/
theorem lab_nt (h : Lab t) : Nt t := by
  refine strong1 (R := fun t => Lab t → Nt t) (by rdd [sig_lab.ap1, sig_nt.ap1]) (fun t ih h => ?_) t h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · exact nt_cc
  · exact (cx_hh sig_all sig_lab).mpr ⟨trivial, ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b⟩
  · exact (cx_kk sig_all sig_lab).mpr ⟨trivial, b, ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b⟩
theorem nt_hh : Nt (hh x y) ↔ Nt x ∧ Nt y := (cx_hh sig_all sig_lab).trans (and_iff_right trivial)
theorem nt_kk : Nt (kk x y) ↔ Nt x ∧ Lab y := (cx_kk sig_all sig_lab).trans ⟨fun h => ⟨h.2.2.1, h.2.1⟩, fun h => ⟨trivial, h.2, h.1, lab_nt h.2⟩⟩
theorem nt_ff : Nt (ff x y z) ↔ Nt x ∧ Nt y ∧ Nt z := (cx_ff sig_all sig_lab).trans (and_iff_right trivial)
theorem nt_gg : Nt (gg x) ↔ Nt x := (cx_gg sig_all sig_lab).trans (and_iff_right trivial)
/-- The five forms. -/
theorem nt_cases (h : Nt t) : t = cc ∨ (∃ x y, t = hh x y ∧ Nt x ∧ Nt y) ∨ (∃ x y, t = kk x y ∧ Nt x ∧ Lab y) ∨ (∃ x y z, t = ff x y z ∧ Nt x ∧ Nt y ∧ Nt z) ∨ ∃ x, t = gg x ∧ Nt x := by
  rcases cx_cases sig_all sig_lab h with h | h | ⟨x, y, e, l, a, -⟩ | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨x, y, e, a, l⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
theorem nt_fu (h : Nt t) : Fu t := cx_mono sig_all sig_lab sig_all sig_all (fun _ h => h) (fun _ _ => trivial) h
end

/-! ### Trees of sources as terms -/

open Classical in
theorem K_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = atom 1 then kk cc cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (F (t1 t)) (F (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (F (t1 t)) (F (t2 t)) else hh cc cc := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = atom 1 then kk cc cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (ent s (t1 t)) (ent s (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (ent s (t1 t)) (ent s (t2 t)) else hh cc cc) (by unfold hh kk cc; tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with a b c
  · rfl
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · rfl
/-- The label of an exponent: a₁ ↦ k(c,c), a₀ ↦ h(c,c), b₀ ↦ h, b₁ ↦ k. -/
noncomputable def K (t : 𝔐.N) : 𝔐.N := K_ex.choose t
theorem fn_K : Fn fun v : Fin 1 → 𝔐.N => K (v 0) := K_ex.choose_spec.1
open Classical in
theorem D_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = atom 0 then gg cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (F (t1 t)) (F (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (F (t1 t)) (K (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then ff (F (t1 t)) (F (t2 t)) (F (t3 t)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then gg (F (t3 t)) else ff cc cc cc := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = atom 0 then gg cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (ent s (t1 t)) (ent s (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (ent s (t1 t)) (K (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then ff (ent s (t1 t)) (ent s (t2 t)) (ent s (t3 t)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then gg (ent s (t3 t)) else ff cc cc cc) (by unfold hh kk gg ff cc; tdd [fn_K.app1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  have key {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : ent s (t1 t) = F (t1 t) ∧ ent s (t2 t) = F (t2 t) ∧ ent s (t3 t) = F (t3 t) := by
    have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    exact ⟨val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)⟩
  split_ifs with a b c d e
  · rfl
  · rw [(key b).1, (key b).2.1]
  · rw [(key c).1]
  · rw [(key d).1, (key d).2.1, (key d).2.2]
  · rw [(key e).2.2]
  · rfl
/-- **The term of a tree**: a₂ ↦ f(c,c,c), a₀ ↦ g(c), b₀ ↦ h, b₁ ↦ k with the label of the exponent, b₂ ↦ f, b₃ ↦ g. -/
noncomputable def D (t : 𝔐.N) : 𝔐.N := D_ex.choose t
theorem fn_D : Fn fun v : Fin 1 → 𝔐.N => D (v 0) := D_ex.choose_spec.1

section
variable {x y z t e : 𝔐.N}
theorem K_def (t : 𝔐.N) : open Classical in K t = if t = atom 1 then kk cc cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (K (t1 t)) (K (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (K (t1 t)) (K (t2 t)) else hh cc cc := K_ex.choose_spec.2 t
theorem K_a1 : K (atom 1 : 𝔐.N) = kk cc cc := by rw [K_def, if_pos rfl]
theorem K_a0 : K (atom 0 : 𝔐.N) = hh cc cc := by
  rw [K_def, if_neg fun h => one_ne (atom_inj.mp h).symm, if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _)]
theorem K_n0 : K (node 0 x y z) = hh (K x) (K y) := by
  rw [K_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_pos rfl]
theorem K_n1 : K (node 1 x y z) = kk (K x) (K y) := by
  rw [K_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_neg fun h => one_ne (node_inj.mp h).1, if_pos rfl]
theorem D_def (t : 𝔐.N) : open Classical in D t = if t = atom 0 then gg cc else if t = node 0 (t1 t) (t2 t) (t3 t) then hh (D (t1 t)) (D (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kk (D (t1 t)) (K (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then ff (D (t1 t)) (D (t2 t)) (D (t3 t)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then gg (D (t3 t)) else ff cc cc cc := D_ex.choose_spec.2 t
theorem D_a0 : D (atom 0 : 𝔐.N) = gg cc := by rw [D_def, if_pos rfl]
theorem D_a2 : D (atom (1 + 1) : 𝔐.N) = ff cc cc cc := by
  rw [D_def, if_neg fun h => two_ne.1 (atom_inj.mp h), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _)]
theorem D_n0 : D (node 0 x y z) = hh (D x) (D y) := by
  rw [D_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_pos rfl]
theorem D_n1 : D (node 1 x y z) = kk (D x) (K y) := by
  rw [D_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_neg fun h => one_ne (node_inj.mp h).1, if_pos rfl]
theorem D_n2 : D (node (1 + 1) x y z) = ff (D x) (D y) (D z) := by
  rw [D_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_neg fun h => two_ne.2 (node_inj.mp h).1, if_pos rfl]
theorem D_n3 : D (node (1 + 1 + 1) x y z) = gg (D z) := by
  rw [D_def, if_neg (node_ne_atom _ _ _ _ _), t1_node, t2_node, t3_node, if_neg fun h => three_ne.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.2 (node_inj.mp h).1, if_pos rfl]

/-- The label of an exponent is a label. -/
theorem K_lab (h : Ex e) : Lab (K e) := by
  refine strong1 (R := fun e => Ex e → Lab (K e)) (by rdd [sig_ex.ap1, sig_lab.ap1, fn_K.app1]) (fun e ih h => ?_) e h
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, k⟩ | ⟨a, b, rfl, k⟩
  · rw [K_a0]; exact lab_hh.mpr ⟨lab_cc, lab_cc⟩
  · rw [K_a1]; exact lab_kk.mpr ⟨lab_cc, lab_cc⟩
  · rw [K_n0]; exact lab_hh.mpr ⟨ih _ (lt_node _ _ _ _).1 k.1, ih _ (lt_node _ _ _ _).2.1 k.2⟩
  · rw [K_n1]; exact lab_kk.mpr ⟨ih _ (lt_node _ _ _ _).1 k.1, ih _ (lt_node _ _ _ _).2.1 k.2.1⟩

end

end LogicUnity.CrossRepo.WeakBase.Ktc
