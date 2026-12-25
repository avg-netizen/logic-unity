import LogicUnity.CrossRepo.RoadWeakBaseMaxTyDef
import LogicUnity.CrossRepo.RoadWeakBaseLadOrdType
import LogicUnity.CrossRepo.RoadWeakBaseKtUpSen
import LogicUnity.CrossRepo.RoadWeakBaseFuUpSen
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseKswSen
import LogicUnity.CrossRepo.RoadWeakBaseMTypePhi
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndFin

/-!
# WEAK BASE, maximal order types, part 2: trees and terms

On ℕ. `phi a b c x` is φ(a,b,c,x). `row`, `rowC`: from a system with an order type (`Lad.Onto`), names with values in it, and a map of the system that reflects the order, to the maximal order type.
* **`kt_max`**: the trees over Σ (`Four`, with `Four.Emb`) have the maximal order type φ(4,0,0,3).
* **`fu_max`**: the terms over c, g, h, k, f (`KTm`, with `KTm.Le`) have the maximal order type φ(1,2,1,0).
* **`fo_max`**: those without k: φ(1,1,1,0). **`sw_max`**: the same with an embedding that may exchange the two places of h (`HTm`, `HTm.Le`).
That these relations have no bad sequence is part of the proofs.
-/

namespace LogicUnity.CrossRepo.WeakBase.MaxTy
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0 Ktc Uni
open LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo.WeakBase.Std.Mt (K Q A A_eps A_pos)
open LogicUnity.CrossRepo.PointerCover.Stack (Four)
open scoped Ordinal

set_option autoImplicit false

theorem pre {X Y : Type} {r : Y → Y → Prop} (h : IsPreorder Y r) (f : X → Y) : IsPreorder X fun a b => r (f a) (f b) where
  refl _ := h.refl _
  trans _ _ _ p q := h.trans _ _ _ p q

/-- **A row of the ladder.** G u x: x is an image of u. -/
theorem row {P : Q → Prop} {μ : K} {f : Q → K} (o : Onto P μ f) (e : ω ^ μ = μ) {X : Type} {r : X → X → Prop} [IsPreorder X r]
    (N : Q → Prop) (In : Q → X → Prop) (V : Q → Q) (hV : ∀ W, N W → P (V W))
    (top : ∀ t, (∀ x, r t x) ∨ ∃ W, N W ∧ ∀ x, ¬ r t x → In W x)
    (step : ∀ W t, N W → In W t → (∀ x, r t x) ∨ ∃ W', N W' ∧ cE (V W') (V W) = .lt ∧ ∀ x, In W x → ¬ r t x → In W' x)
    (G : Q → X → Prop) (ex : ∀ u, P u → ∃ x, G u x) (hG : ∀ u v x y, P u → P v → G u x → G v y → r x y → cE u v ≠ .gt) : MaxType r μ := by
  have hμ : 1 < μ := one_lt_eps e
  let S : Names r μ :=
    { N := {W // N W}
      In := fun W x => In W.1 x
      val := fun W => 1 + f (V W.1)
      pos := fun W => lt_of_lt_of_le zero_lt_one le_self_add
      lt := fun W => eps_add e hμ ((o.2.2 _).mpr ⟨_, hV _ W.2, rfl⟩)
      top := fun t => (top t).imp id fun ⟨W, n, k⟩ => ⟨⟨W, n⟩, k⟩
      step := fun W t m => (step W.1 t W.2 m).imp id fun ⟨W', n, l, k⟩ => ⟨⟨W', n⟩, (add_lt_add_iff_left 1).mpr ((o.1 _ _ (hV _ n) (hV _ W.2)).mp l), k⟩ }
  choose u hu eu using fun a : Set.Iio μ => (o.2.2 a.1).mp a.2
  choose x hx using fun a => ex (u a) (hu a)
  refine maxType S (zero_lt_one.trans hμ) x fun a b h => ?_
  have := hG _ _ _ _ (hu a) (hu b) (hx a) (hx b) h
  by_contra l
  rw [not_le] at l
  refine this ?_
  have l : f (u b) < f (u a) := by rw [eu, eu]; exact l
  rw [cE_swap, (o.1 _ _ (hu b) (hu a)).mpr l]; rfl
/-- The same with codes for the members of X. -/
theorem rowC {P : Q → Prop} {μ : K} {f : Q → K} (o : Onto P μ f) (e : ω ^ μ = μ) {X : Type} {r : X → X → Prop} [IsPreorder X r]
    {D : Q → Prop} {E : Q → Q → Prop} (φ : X → Q) (hD : ∀ x, D (φ x)) (sur : ∀ t, D t → ∃ x, φ x = t) (hr : ∀ x y, r x y ↔ E (φ x) (φ y))
    (N : Q → Prop) (In : Q → Q → Prop) (V : Q → Q) (hV : ∀ W, N W → P (V W))
    (top : ∀ t, D t → (∀ x, D x → E t x) ∨ ∃ W, N W ∧ ∀ x, D x → ¬ E t x → In W x)
    (step : ∀ W t, N W → D t → In W t → (∀ x, D x → E t x) ∨ ∃ W', N W' ∧ cE (V W') (V W) = .lt ∧ ∀ x, D x → In W x → ¬ E t x → In W' x)
    (I : Q → Q) (ID : ∀ u, P u → D (I u)) (hI : ∀ u v, P u → P v → E (I u) (I v) → cE u v ≠ .gt) : MaxType r μ :=
  row o e N (fun W x => In W (φ x)) V hV
    (fun t => (top _ (hD t)).imp (fun k x => (hr _ _).mpr (k _ (hD x))) fun ⟨W, n, k⟩ => ⟨W, n, fun x c => k _ (hD x) fun h => c ((hr _ _).mpr h)⟩)
    (fun W t n m => (step W _ n (hD t) m).imp (fun k x => (hr _ _).mpr (k _ (hD x))) fun ⟨W', n', l, k⟩ => ⟨W', n', l, fun x a c => k _ (hD x) a fun h => c ((hr _ _).mpr h)⟩)
    (fun u x => φ x = I u) (fun u h => sur _ (ID u h)) fun u v x y hu hv a b h => hI u v hu hv (by rw [← a, ← b]; exact (hr _ _).mp h)

/-! ### The trees over Σ -/

theorem phi_eps {a b c : K} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) (x : K) : ω ^ phi a b c x = phi a b c x := A_eps h x
instance : IsPreorder Four Four.Emb where
  refl := Four.Emb.refl
  trans _ _ _ h k := h.trans k
/-- **The maximal order type of the trees over Σ is φ(4,0,0,3).** -/
theorem kt_max : MaxType Four.Emb (phi 4 0 0 3) := by
  obtain ⟨f, o⟩ := kp_rank
  exact rowC o (phi_eps (by simp) _) (D := Tr sig4 sig4) (E := Emb) cd cd_tr cd_onto (fun _ _ => emb_std.symm)
    Wob.Ktu.Nm (fun W x => Wob.Ktu.Q x W ≠ 0) Wob.Ktu.V (fun W _ => (Wob.Ktu.kp_V W).2)
    (fun t ht => .inr ⟨_, Wob.Ktu.nm_topT ht, fun x hx c => Wob.Ktu.quo_memT ht hx (Wob.Ktu.mem_topT ht) (Wob.Ktu.mem_topT hx) c⟩)
    (fun W t n ht m => .inr ⟨_, (Wob.Ktu.V_quoT ht m n).2, (Wob.Ktu.V_quoT ht m n).1, fun x hx a c => Wob.Ktu.quo_memT ht hx m a c⟩)
    Ktp.Ik (fun u h => (Ktp.tr_Ik' u).1 h) fun _ _ hu hv h => Ktp.Ik_refl hu hv h

/-! ### The terms -/

theorem le_refl' (t : KTm) : KTm.Le t t := by
  induction t with
  | c => exact .c
  | g _ a => exact .g a
  | h _ _ a b => exact .h a b
  | k _ _ a b => exact .k a b
  | f _ _ _ a b d => exact .f a b d
instance : IsPreorder KTm KTm.Le where
  refl := le_refl'
  trans _ _ _ h k := le_std.mp (NxE.Clo.emb_trans _ _ _ (le_std.mpr h) (le_std.mpr k))
theorem fu_cod (s : KTm) : Fu s.cod := by
  induction s with
  | c => exact fu_iff.mpr (.inl rfl)
  | g _ a => exact fu_iff.mpr (.inr (.inr (.inr (.inr ⟨_, rfl, a⟩))))
  | h _ _ a b => exact fu_iff.mpr (.inr (.inl ⟨_, _, rfl, a, b⟩))
  | k _ _ a b => exact fu_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, a, b⟩)))
  | f _ _ _ a b d => exact fu_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, a, b, d⟩))))
theorem fu_onto (t : Q) (h : Fu t) : ∃ s : KTm, s.cod = t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases fu_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, d⟩ | ⟨x, rfl, a⟩
    · exact ⟨.c, rfl⟩
    · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.h s r, rfl⟩
    · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.k s r, rfl⟩
    · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; obtain ⟨w, rfl⟩ := ih z (lt_node _ _ _ _).2.2 d; exact ⟨.f s r w, rfl⟩
    · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).2.2 a; exact ⟨.g s, rfl⟩
/-- **The maximal order type of all terms over c, g, h, k, f is φ(1,2,1,0).** -/
theorem fu_max : MaxType KTm.Le (phi 1 2 1 0) := by
  obtain ⟨f, o⟩ := ft_rank
  refine rowC o (phi_eps (by simp) _) (D := Fu) (E := Emb) KTm.cod fu_cod fu_onto (fun _ _ => le_std.symm)
    Wob.Ff.Nm (fun W x => Wob.Q x W ≠ 0) Wob.Ff.V (fun W _ => (Wob.Ff.ft_V W).2) (fun t ht => ?_) (fun W t n ht m => ?_)
    Fto.Qf (fun u h => (Fto.fu_Qf' u).1 h) fun _ _ hu hv h => Fto.Qf_refl hu hv h
  all_goals by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_all sig_all hx
  · exact .inr ⟨_, Wob.Ff.nm_top5 ht c, fun x hx k => (Wob.Ff.quo_mem5 ht hx (Wob.Ff.mem_top5 ht) (Wob.Ff.mem_top5 hx) k).2⟩
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_all sig_all hx
  · exact .inr ⟨_, (Wob.Ff.V_quo5 ht c m n).2, (Wob.Ff.V_quo5 ht c m n).1, fun x hx a k => (Wob.Ff.quo_mem5 ht hx m a k).2⟩

/-- k does not occur. -/
def NoK' : KTm → Prop
  | .c => True
  | .g x => NoK' x
  | .h x y => NoK' x ∧ NoK' y
  | .k _ _ => False
  | .f x y z => NoK' x ∧ NoK' y ∧ NoK' z
theorem fo_cod (s : KTm) (h : NoK' s) : Fou s.cod := by
  induction s with
  | c => exact fo_iff.mpr (.inl rfl)
  | g _ a => exact fo_iff.mpr (.inr (.inl ⟨_, rfl, a h⟩))
  | h _ _ a b => exact fo_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, a h.1, b h.2⟩)))
  | k _ _ _ _ => exact h.elim
  | f _ _ _ a b d => exact fo_iff.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, a h.1, b h.2.1, d h.2.2⟩)))
theorem fo_onto (t : Q) (h : Fou t) : ∃ s : {s : KTm // NoK' s}, s.1.cod = t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, d⟩
    · exact ⟨⟨.c, trivial⟩, rfl⟩
    · obtain ⟨⟨s, p⟩, rfl⟩ := ih x (lt_node _ _ _ _).2.2 a; exact ⟨⟨.g s, p⟩, rfl⟩
    · obtain ⟨⟨s, p⟩, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨⟨r, q⟩, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨⟨.h s r, p, q⟩, rfl⟩
    · obtain ⟨⟨s, p⟩, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨⟨r, q⟩, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; obtain ⟨⟨w, o⟩, rfl⟩ := ih z (lt_node _ _ _ _).2.2 d; exact ⟨⟨.f s r w, p, q, o⟩, rfl⟩
instance leSub (P : KTm → Prop) : IsPreorder {s : KTm // P s} fun a b => KTm.Le a.1 b.1 := pre inferInstance Subtype.val
theorem mo_onto : ∃ f, Onto Swo.Mo (phi 1 1 1 0) f := Std.Mt.mo_rank
theorem fo_top (t : Q) (ht : Fou t) : (∀ x, Fou x → Emb t x) ∨ ∃ W, Wob.Fo.Nm W ∧ ∀ x, Fou x → ¬ Emb t x → Wob.Q x W ≠ 0 := by
  by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_noK sig_all hx
  · exact .inr ⟨_, Wob.Fo.nm_top4 ht c, fun x hx k => (Swo.quo_mem4 ht hx (Swo.mem_top4 ht) (Swo.mem_top4 hx) k).2⟩
theorem fo_step (W t : Q) (n : Wob.Fo.Nm W) (ht : Fou t) (m : Wob.Q t W ≠ 0) : (∀ x, Fou x → Emb t x) ∨ ∃ W', Wob.Fo.Nm W' ∧ cE (Wob.Fo.V W') (Wob.Fo.V W) = .lt ∧ ∀ x, Fou x → Wob.Q x W ≠ 0 → ¬ Emb t x → Wob.Q x W' ≠ 0 := by
  by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_noK sig_all hx
  · exact .inr ⟨_, (Wob.Fo.V_quo4 ht c m n).2, (Wob.Fo.V_quo4 ht c m n).1, fun x hx a k => (Swo.quo_mem4 ht hx m a k).2⟩
/-- **The maximal order type of the terms over c, g, h, f is φ(1,1,1,0).** -/
theorem fo_max : MaxType (fun a b : {s : KTm // NoK' s} => KTm.Le a.1 b.1) (phi 1 1 1 0) := by
  obtain ⟨f, o⟩ := mo_onto
  exact rowC o (phi_eps (by simp) _) (D := Fou) (E := Emb) (fun s => s.1.cod) (fun s => fo_cod _ s.2) fo_onto (fun _ _ => le_std.symm)
    Wob.Fo.Nm (fun W x => Wob.Q x W ≠ 0) Wob.Fo.V (fun W _ => (Wob.Fo.mo_V W).2) fo_top fo_step
    Swo.QM (fun u _ => Swo.fou_QM u) fun _ _ hu hv h => Swo.QM_refl hu hv (Ksw.emb_exm h)

theorem hle_refl (t : HTm) : HTm.Le t t := by
  induction t with
  | c => exact .c
  | g _ a => exact .g a
  | h _ _ a b => exact .h a b
  | f _ _ _ a b d => exact .f a b d
theorem hle_trans {s t u : HTm} (h : HTm.Le s t) (k : HTm.Le t u) : HTm.Le s u := by
  induction k generalizing s with
  | c => exact h
  | g _ a => cases h with
    | g x => exact .g (a x)
    | g1 x => exact .g1 (a x)
  | h _ _ a b => cases h with
    | h x y => exact .h (a x) (b y)
    | hs x y => exact .hs (b x) (a y)
    | h1 x => exact .h1 (a x)
    | h2 x => exact .h2 (b x)
  | hs _ _ a b => cases h with
    | h x y => exact .hs (a x) (b y)
    | hs x y => exact .h (b x) (a y)
    | h1 x => exact .h2 (a x)
    | h2 x => exact .h1 (b x)
  | f _ _ _ a b d => cases h with
    | f x y z => exact .f (a x) (b y) (d z)
    | f1 x => exact .f1 (a x)
    | f2 x => exact .f2 (b x)
    | f3 x => exact .f3 (d x)
  | g1 _ a => exact .g1 (a h)
  | h1 _ a => exact .h1 (a h)
  | h2 _ a => exact .h2 (a h)
  | f1 _ a => exact .f1 (a h)
  | f2 _ a => exact .f2 (a h)
  | f3 _ a => exact .f3 (a h)
instance : IsPreorder HTm HTm.Le where
  refl := hle_refl
  trans _ _ _ := hle_trans
/-- **The same terms, where the embedding may exchange the two places of h: the same maximal order type.** -/
theorem sw_max : MaxType HTm.Le (phi 1 1 1 0) := by
  obtain ⟨f, o⟩ := mo_onto
  exact rowC o (phi_eps (by simp) _) (D := Fou) (E := Ksw.Exm) HTm.cod (fun s => (fou_std _).mpr ⟨s, rfl⟩) (fun t h => (fou_std t).mp h) (fun _ _ => exm_std.symm)
    Wob.Fo.Nm (fun W x => Wob.Q x W ≠ 0) Wob.Fo.V (fun W _ => (Wob.Fo.mo_V W).2)
    (fun t ht => (fo_top t ht).imp (fun k x hx => Ksw.emb_exm (k x hx)) fun ⟨W, n, k⟩ => ⟨W, n, fun x hx c => k x hx fun h => c (Ksw.emb_exm h)⟩)
    (fun W t n ht m => (fo_step W t n ht m).imp (fun k x hx => Ksw.emb_exm (k x hx)) fun ⟨W', n', l, k⟩ => ⟨W', n', l, fun x hx a c => k x hx a fun h => c (Ksw.emb_exm h)⟩)
    Swo.QM (fun u _ => Swo.fou_QM u) fun _ _ hu hv h => Swo.QM_refl hu hv h

end LogicUnity.CrossRepo.WeakBase.MaxTy
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.kt_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.fu_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.fo_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.sw_max
