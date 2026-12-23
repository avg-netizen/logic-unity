import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame

/-!
# Truth of names by one formula for all levels

`ustep`: the step of the recursion of `CoitLevStep` is given by one formula at all closed limits d of closed ordinals.
`Ready N d D eo`: D is closed, all values of the recursion for D have numbers below d, and eo is the code for "is an ordinal".
This is given by one formula (`uni_ready`); it implies that the names below D denote the elements of level D (`Ready.levels`), and for
an ample E such d exist (`exists_ready`). `TR`: truth of a code, given by one formula (`uni_tr`, `Ready.tr`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev Def cls)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Subst
variable {ι : Type w} {N : ι → Set (Set Ordinal.{u})} {d : ι → Ordinal.{u}} {n : ℕ}

theorem Ut.exN : ∀ {k : ℕ} {R : ∀ ξ, (Fin (n+k) → Iio (d ξ)) → Prop}, Ut N d (n+k) R →
    Ut N d n fun ξ v => ∃ x : Fin k → Iio (d ξ), R ξ (Fin.append v x)
  | 0, R, h => by
    refine h.congr fun ξ v => ?_
    have e (x : Fin 0 → Iio (d ξ)) : Fin.append v x = v := by
      rw [Subsingleton.elim x Fin.elim0]; exact Fin.append_elim0 v
    exact ⟨fun ⟨x, hx⟩ => e x ▸ hx, fun hv => ⟨Fin.elim0, by rw [e]; exact hv⟩⟩
  | k+1, R, h => by
    have h' : Ut N d (n+k) fun ξ v => ∃ y : Iio (d ξ), R ξ (Fin.snoc v y) :=
      Ut.ex (n := n+k) (Q := fun ξ v y => R ξ (Fin.snoc v y))
        (h.congr fun ξ v => iff_of_eq (congrArg (R ξ) (Fin.snoc_init_self (n := n+k) v)))
    refine (Ut.exN h').congr fun ξ v => ?_
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, x (Fin.last k), ?_⟩
      rw [← append_last, Fin.snoc_init_self]; exact hx
    · rintro ⟨x, y, hx⟩
      exact ⟨Fin.snoc x y, by rw [append_last]; exact hx⟩

/-- Substitution of any number of functions. -/
theorem Ut.sub {k : ℕ} {R : ι → (Fin k → Ordinal.{u}) → Prop} (hR : Ut N d k fun ξ v => R ξ fun i => (v i).1)
    {F : Fin k → ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u}} (hF : ∀ i, UFn N d n (F i)) :
    Ut N d n fun ξ v => R ξ fun i => F i ξ v := by
  have h1 : Ut N d (n+k) fun ξ v => (∀ i, (v (Fin.natAdd n i)).1 = F i ξ fun j => v (Fin.castAdd k j)) ∧
      R ξ fun i => (v (Fin.natAdd n i)).1 := by
    refine (Ut.allFin fun i => ?_).and (hR.rename (Fin.natAdd n))
    refine ((hF i).2.rename (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i))).congr fun ξ v => ?_
    have e : Fin.init (v ∘ (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i) : Fin (n+1) → Fin (n+k))) = fun j => v (Fin.castAdd k j) := by
      funext j; simp [Fin.init]
    rw [e]; simp
  refine (Ut.exN h1).congr fun ξ v => ?_
  simp only [Fin.append_left, Fin.append_right]
  constructor
  · exact fun h => ⟨fun i => ⟨F i ξ v, (hF i).1 ξ v⟩, fun i => rfl, h⟩
  · rintro ⟨x, e, h⟩
    rwa [show (fun i => (x i).1) = fun i => F i ξ v from funext e] at h

end Subst

/-! ### The step -/

section Step

theorem hd' (ξ : Fam LimC.{u}) : Closed ξ.1.2 := ξ.2.1

/-- "The set of ordinals in the set with the name a is in N", for the truth values coded by T A. -/
theorem uords : Uni LimC.{u} 4 fun N _ v => OrdN (v 0) (v 1) (tri (T N (v 2))) (v 3) ∈ N := by
  have : Uni LimC.{u} 4 fun N d v => ∃ b, b < d ∧ T N b ∈ N ∧ ∀ o, o < d → (o ∈ T N b ↔
      o < v 0 ∧ o < pi1 (v 3) ∧ In1 (tri (T N (v 2))) (v 3) (nm (v 1) o)) := by
    unfold Uni In1 tri nm
    ufn hd'
  refine this.congr fun ξ v => ?_
  obtain ⟨⟨N, d⟩, hd⟩ := ξ
  obtain ⟨c, c1, c2, c3⟩ := hd.2 _ (max_lt (max_lt (v 0).2 (v 1).2) (max_lt (v 2).2 (v 3).2))
  obtain ⟨c', c4, c5, c6⟩ := hd.2 _ c2
  have m1 : (v 0).1 < c := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt c1
  have m5 : (v 1).1 < c := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt c1
  have m2 : (v 2).1 < c := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt c1
  have m3 : (v 3).1 < c := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt c1
  have m4 : (0 : Ordinal.{u}) < c := c3.zero
  have Q : Dt N c 1 fun w => (w 0).1 < (v 0).1 ∧ (w 0).1 < pi1 (v 3).1 ∧
      In1 (tri (T N (v 2).1)) (v 3).1 (nm (v 1).1 (w 0).1) := by
    unfold In1 tri nm
    dfn c3
  obtain ⟨b, b1, b2⟩ := Dt.num c3 c6 c4 (Q := fun o => o < (v 0).1 ∧ o < pi1 (v 3).1 ∧
      In1 (tri (T N (v 2).1)) (v 3).1 (nm (v 1).1 o)) Q
  have b3 : T N b = OrdN (v 0).1 (v 1).1 (tri (T N (v 2).1)) (v 3).1 := by
    rw [b2]; ext o
    exact ⟨fun k => k.2, fun k => ⟨k.1.trans m1, k⟩⟩
  constructor
  · intro k
    exact ⟨b, b1.trans c5, by rw [b3]; exact k, fun o _ => by rw [b3]; exact Iff.rfl⟩
  · rintro ⟨b', hb', k1, k2⟩
    have : T N b' = OrdN (v 0).1 (v 1).1 (tri (T N (v 2).1)) (v 3).1 := T_ext (b1.trans c5) hb' b3.symm fun q hq => k2 q hq
    rwa [this] at k1

/-- **The step is given by one formula.** The variables are D, eo, x, A, w. -/
theorem ustep : Uni LimC.{u} 5 fun N _ v => v 4 ∈ step N (v 0) (v 1) (v 2) (T N (v 3)) := by
  have main : Uni LimC.{u} 5 fun N _ v => Clause N (v 0) (v 1) (tri (T N (v 3))) (pi1 (v 2)) (pi2 (v 2)) (v 4) := by
    have o : Ut (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) 5 fun ξ v =>
        OrdN (v 0).1 (v 1).1 (tri (T ξ.1.1 (v 3).1)) (pi2 (v 4).1) ∈ ξ.1.1 := by
      refine (Ut.sub (R := fun (ξ : Fam LimC) v => OrdN (v 0) (v 1) (tri (T ξ.1.1 (v 2))) (v 3) ∈ ξ.1.1) uords
        (F := ![fun _ v => (v 0).1, fun _ v => (v 1).1, fun _ v => (v 3).1, fun _ v => pi2 (v 4).1]) ?_).congr fun ξ v => Iff.rfl
      intro i
      match i with
      | 0 => exact .proj 0 fun _ _ => rfl
      | 1 => exact .proj 1 fun _ _ => rfl
      | 2 => exact .proj 3 fun _ _ => rfl
      | 3 => exact .pi2 (lims hd') (.proj 4 fun _ _ => rfl)
    unfold Uni Clause OnlyN MemN EqN MemC In1 tri nm at *
    ufn hd'
  exact main

/-- T z codes the values of the recursion before x. -/
def Cd (N : Set (Set Ordinal.{u})) (d D eo x z : Ordinal.{u}) : Prop := Ap N D (step N D eo) d x z

theorem uni_cd : Uni LimC.{u} 4 fun N d v => Cd N d (v 0) (v 1) (v 2) (v 3) := by
  have st {n : ℕ} {f0 f1 f2 f3 f4 : ∀ ξ : Fam LimC, (Fin n → Iio ξ.1.2) → Ordinal.{u}}
      (h0 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f0) (h1 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f1)
      (h2 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f2) (h3 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f3)
      (h4 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f4) :
      Ut (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n fun ξ v => f4 ξ v ∈ step ξ.1.1 (f0 ξ v) (f1 ξ v) (f2 ξ v) (T ξ.1.1 (f3 ξ v)) :=
    (Ut.sub (R := fun (ξ : Fam LimC) v => v 4 ∈ step ξ.1.1 (v 0) (v 1) (v 2) (T ξ.1.1 (v 3))) ustep
      (F := ![f0, f1, f2, f3, f4]) fun i => match i with
        | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4).congr fun ξ v => Iff.rfl
  unfold Uni Cd Ap Bef
  ufn hd'
  apply st <;> exact UFn.proj _ fun _ _ => rfl

theorem ucd {n : ℕ} {f0 f1 f2 f3 : ∀ ξ : Fam LimC, (Fin n → Iio ξ.1.2) → Ordinal.{u}}
    (h0 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f0) (h1 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f1)
    (h2 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f2) (h3 : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f3) :
    Ut (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n fun ξ v => Cd ξ.1.1 ξ.1.2 (f0 ξ v) (f1 ξ v) (f2 ξ v) (f3 ξ v) :=
  (Ut.sub (R := fun (ξ : Fam LimC) v => Cd ξ.1.1 ξ.1.2 (v 0) (v 1) (v 2) (v 3)) uni_cd
    (F := ![f0, f1, f2, f3]) fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3).congr fun ξ v => Iff.rfl

end Step

/-! ### The hypothesis on d, D and eo -/

/-- Truth of the code e at w over the names below level b. -/
def TR (N : Set (Set Ordinal.{u})) (d D eo b e w : Ordinal.{u}) : Prop :=
  ∃ z, z < d ∧ Cd N d D eo (pr (b+1) 0) z ∧ pr (pr b e) w ∈ T N z

/-- The set with the name a is an ordinal, expressed with names below level b. -/
def IsO (D : Ordinal.{u}) (Rl : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop) (b a : Ordinal.{u}) : Prop :=
  (∀ x, x < D → ∀ y, y < D → pi1 x < b → pi1 y < b → MemN D Rl y x → MemN D Rl x a → MemN D Rl y a) ∧
    ∀ x, x < D → ∀ y, y < D → ∀ z, z < D → pi1 x < b → pi1 y < b → pi1 z < b → MemN D Rl x y → MemN D Rl y z →
      MemN D Rl z a → MemN D Rl x z

/-- **All that is needed of d, D and eo.** -/
def Ready (N : Set (Set Ordinal.{u})) (d D eo : Ordinal.{u}) : Prop :=
  (Closed D ∧ eo < D) ∧ (∀ x, x < D → ∃ z, z < d ∧ Cd N d D eo x z) ∧
    ∀ b, b < D → ∃ z, z < d ∧ Cd N d D eo (pr (b+1) 0) z ∧ ∀ a, a < D → pi1 a < b →
      (tri (T N z) b eo (pr 0 a) ↔ IsO D (tri (T N z)) b a)

theorem usucc {n : ℕ} {f : ∀ ξ : Fam LimC, (Fin n → Iio ξ.1.2) → Ordinal.{u}}
    (h : UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n f) :
    UFn (fun ξ : Fam LimC => ξ.1.1) (fun ξ => ξ.1.2) n fun ξ v => f ξ v + 1 := UFn.succ (lims hd') h

theorem uni_ready : Uni LimC.{u} 2 fun N d v => Ready N d (v 0) (v 1) := by
  unfold Uni Ready IsO MemN EqN MemC In1 tri
  ufn hd'
  · apply ucd <;> exact UFn.proj _ fun _ _ => rfl
  · apply ucd <;> ufn hd'
    exact usucc (.proj _ fun _ _ => rfl)

theorem uni_tr : Uni LimC.{u} 5 fun N d v => TR N d (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold Uni TR
  ufn hd'
  apply ucd <;> ufn hd'
  exact usucc (.proj _ fun _ _ => rfl)

section Levels
variable {N : Set (Set Ordinal.{u})} {d D eo : Ordinal.{u}}

theorem Ready.closed (G : Ready N d D eo) : Closed D := G.1.1

/-- The numbers of the values. -/
theorem Ready.num (G : Ready N d D eo) : ∀ x, x < D → ∃ z < d, T N z = Upto D (step N D eo) x := by
  intro x
  induction x using bef_wf.induction with
  | h x ih =>
    intro hx
    obtain ⟨z, hz, k⟩ := G.2.1 x hx
    exact ⟨z, hz, (ap_iff hz fun y hy l => ih y l hy).mp k⟩

theorem Ready.cd (G : Ready N d D eo) {x z : Ordinal.{u}} (hz : z < d) : Cd N d D eo x z ↔ T N z = Upto D (step N D eo) x :=
  ap_iff hz fun y hy _ => G.num y hy

theorem Ready.next (G : Ready N d D eo) {b : Ordinal.{u}} (hb : b < D) : pr (b+1) 0 < D :=
  G.closed.pr (by simpa using G.closed.nat hb 1) G.closed.zero

/-- `TR` is truth. -/
theorem Ready.tr (G : Ready N d D eo) {b e w : Ordinal.{u}} (hb : b < D) (he : e < D) : TR N d D eo b e w ↔ Tru N D eo b e w := by
  have key := tri_upto (N := N) (eo := eo) (w := w) (e' := 0) G.closed hb he (.inl (lt_add_of_pos_right b one_pos))
  constructor
  · rintro ⟨z, hz, c, t⟩
    rw [G.cd hz] at c
    rw [c] at t
    exact key.mp t
  · intro t
    obtain ⟨z, hz, c⟩ := G.num _ (G.next hb)
    exact ⟨z, hz, (G.cd hz).mpr c, by rw [c]; exact key.mpr t⟩

theorem isO_iff (hc : Closed D) {b : Ordinal.{u}} (L : Lvl N D eo b) (a : Nm D b) :
    IsO D (tri (Upto D (step N D eo) (pr (b+1) 0))) b a ↔ (nam N D eo a).IsOrdinal := by
  have l := lt_add_of_pos_right b one_pos
  have m (x y : Nm D b) : MemN D (tri (Upto D (step N D eo) (pr (b+1) 0))) x y ↔ nam N D eo x ∈ nam N D eo y :=
    (memN_congr hc x.2.1 y.2.1 (x.2.2.trans l) (y.2.2.trans l)).trans (L.mem x y)
  have t := Rel.lev_transitive (V := cls N) b
  have onto' {x : ZFSet.{u}} {y : Nm D b} (h : x ∈ nam N D eo y) : ∃ x' : Nm D b, nam N D eo x' = x := by
    obtain ⟨c, h1, h2, -, e⟩ := mem_nam.mp h
    exact ⟨⟨c, h1, h2.trans y.2.2⟩, e⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx y hy => ?_, fun {x y z} hx hy hz => ?_⟩
    · obtain ⟨x, rfl⟩ := onto' hx
      obtain ⟨y, rfl⟩ := onto' hy
      exact (m y a).mp (h1 x x.2.1 y y.2.1 x.2.2 y.2.2 ((m y x).mpr hy) ((m x a).mpr hx))
    · obtain ⟨z, rfl⟩ := onto' hz
      obtain ⟨y, rfl⟩ := onto' hy
      obtain ⟨x, rfl⟩ := onto' hx
      exact (m x z).mp (h2 x x.2.1 y y.2.1 z z.2.1 x.2.2 y.2.2 z.2.2 ((m x y).mpr hx) ((m y z).mpr hy) ((m z a).mpr hz))
  · intro o
    refine ⟨fun x hx y hy hxb hyb h1 h2 => ?_, fun x hx y hy z hz hxb hyb hzb h1 h2 h3 => ?_⟩
    · exact (m ⟨y, hy, hyb⟩ a).mpr (o.isTransitive _ ((m ⟨x, hx, hxb⟩ a).mp h2) ((m ⟨y, hy, hyb⟩ ⟨x, hx, hxb⟩).mp h1))
    · exact (m ⟨x, hx, hxb⟩ ⟨z, hz, hzb⟩).mpr (o.mem_trans' ((m ⟨x, hx, hxb⟩ ⟨y, hy, hyb⟩).mp h1)
        ((m ⟨y, hy, hyb⟩ ⟨z, hz, hzb⟩).mp h2) ((m ⟨z, hz, hzb⟩ a).mp h3))

theorem tru_eo (hc : Closed D) (he : eo < D) {b : Ordinal.{u}} (hb : b < D) (w : Ordinal.{u}) :
    tri (Upto D (step N D eo) (pr (b+1) 0)) b eo w ↔ Tru N D eo b eo w :=
  tri_upto hc hb he (.inl (lt_add_of_pos_right b one_pos))

theorem Ready.isEo (G : Ready N d D eo) : Eo N D eo := by
  intro b L a
  obtain ⟨z, hz, c, k⟩ := G.2.2 b L.lt
  rw [G.cd hz] at c
  rw [c] at k
  rw [← isO_iff G.closed L (a 0), ← k (a 0) (a 0).2.1 (a 0).2.2, tru_eo G.closed G.1.2 L.lt]
  exact Iff.rfl

/-- **The names are right**, at all levels below D. -/
theorem Ready.levels (G : Ready N d D eo) : ∀ b < D, Lvl N D eo b := all_levels G.closed G.1.2 G.isEo

/-- **There are such d**, for an ample E. -/
theorem exists_ready {E : Ordinal.{u}} (hE : Ample E) {a : Ordinal.{u}} (ha : a < E) :
    ∃ D eo d, a < D ∧ D < d ∧ d < E ∧ LimC d ∧ Ready N d D eo := by
  obtain ⟨D, h1, h2, hc⟩ := hE.lt_closed ha
  obtain ⟨s, R⟩ := hE D h2
  obtain ⟨eo, he, hEo⟩ := exists_eo (N := N) hc
  have L := all_levels hc he hEo
  have top := R.lim (D*D) le_rfl
  have num (x) (hx : x < D) : ∃ z < s (D*D), T N z = Upto D (step N D eo) x := by
    obtain ⟨z, hz, e⟩ := truth_num (N := N) hc he R hx
    refine ⟨z, hz.trans_le ?_, e⟩
    rcases (rk_bd hc hx 1).lt_or_eq with l | l
    · rw [Nat.cast_one] at l; exact (R.mono _ _ l le_rfl).le
    · rw [Nat.cast_one] at l; rw [l]
  have cd {x z : Ordinal.{u}} (hz : z < s (D*D)) : Cd N (s (D*D)) D eo x z ↔ T N z = Upto D (step N D eo) x :=
    ap_iff hz fun y hy _ => num y hy
  refine ⟨D, eo, s (D*D), h1, R.lo _ le_rfl, R.hi _ le_rfl, top, ⟨hc, he⟩, fun x hx => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hz, e⟩ := num x hx
    exact ⟨z, hz, (cd hz).mpr e⟩
  · obtain ⟨z, hz, e⟩ := num (pr (b+1) 0) (hc.pr (by simpa using hc.nat hb 1) hc.zero)
    refine ⟨z, hz, (cd hz).mpr e, fun a ha hab => ?_⟩
    rw [e, isO_iff hc (L b hb) ⟨a, ha, hab⟩, tru_eo hc he hb]
    exact hEo b (L b hb) fun _ => ⟨a, ha, hab⟩

end Levels
end LogicUnity.CrossRepo.MainCoitPart
