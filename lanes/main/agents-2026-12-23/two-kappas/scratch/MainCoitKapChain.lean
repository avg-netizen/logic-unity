import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapRec

/-!
# Well-foundedness is absolute for L_δ[V]

δ is a regular cardinal (in the universe).

`inner_chain`: **if a relation E ∈ L_δ[V] is not well-founded, then L_δ[V] contains a descending sequence y₀, y₁, … for it**, as a set of pairs (n, y_n).

Proof: the ranks of E on its field B are given by a bounded recursion of a length below δ, since δ is regular and |B| < δ. So the set S of the elements of B without a rank is in L_δ[V]. It is
not empty, and each element of S has an E-smaller one in S. A second recursion, of length ω, takes the first such element in the canonical enumeration of a level.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- η is a stage at which z has a rank. (P₁ = E, P₂ = B.) -/
def RkS (S : Str.{v}) (E B _P g η z : S.M) : Prop := ∀ y, S.E y B → S.Vl E y z → ∃ η', S.E η' η ∧ S.Vl g η' y

theorem bd_rk : Bd.{v} 6 fun S x => RkS S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  Bd.all ⟨1, fun _ _ => rfl⟩ ((bd_vl ⟨0, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩).imp (Bd.ex ⟨4, fun _ _ => rfl⟩ (bd_vl ⟨3, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩)))

theorem rk_local {V : Set ZFSet.{u}} {E B P : ZFSet.{u}} : Local RkS E B P V := by
  intro η z g g' k h y hy e
  obtain ⟨η', h1, h2⟩ := h y hy e
  obtain ⟨η', l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ η.toZFSet η' from h1)
  exact ⟨_, h1, vlZ.mpr ((k η' l y).mp (vlZ.mp h2))⟩

/-- z may be the next one: it is in T, and E-smaller than the value at the last number below η. -/
def CdS (S : Str.{v}) (T E g η z : S.M) : Prop := S.E z T ∧ ∀ m, S.E m η → (∀ k, S.E k η → k = m ∨ S.E k m) → S.Al g fun m' y => m' = m → S.Vl E z y

/-- z is the first candidate in the enumeration G. -/
def NtS (S : Str.{v}) (T E G g η z : S.M) : Prop := S.So G fun a w => w = z ∧ CdS S T E g η w ∧ S.Al G fun a' w' => S.E a' a → ¬ CdS S T E g η w'

theorem bd_cd {n : ℕ} {f₀ f₁ f₂ f₃ f₄ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) :
    Bd n fun S x => CdS S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) := by
  have b : Bd.{v} 5 fun S x => CdS S (x 0) (x 1) (x 2) (x 3) (x 4) :=
    (Bd.mem ⟨4, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).and (Bd.all ⟨3, fun _ _ => rfl⟩ (Bd.imp (Bd.all ⟨3, fun _ _ => rfl⟩ ((Bd.eq ⟨6, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩).or
      (Bd.mem ⟨6, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩))) (bd_al (T := fun S x m' y => m' = x 5 → S.Vl (x 1) (x 4) y) ⟨2, fun _ _ => rfl⟩
        ((Bd.eq ⟨8, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩).imp (bd_vl ⟨1, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩)))))
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)

theorem bd_nt : Bd.{v} 6 fun S x => NtS S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  refine bd_so (T := fun S x a w => w = x 5 ∧ CdS S (x 0) (x 1) (x 3) (x 4) w ∧ S.Al (x 2) fun a' w' => S.E a' a → ¬ CdS S (x 0) (x 1) (x 3) (x 4) w') ⟨2, fun _ _ => rfl⟩
    ((Bd.eq ⟨9, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩).and ((bd_cd ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩).and ?_))
  exact bd_al (T := fun S x a' w' => S.E a' (x 8) → ¬ CdS S (x 0) (x 1) (x 3) (x 4) w') ⟨2, fun _ _ => rfl⟩
    ((Bd.mem ⟨12, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩).imp (bd_cd ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨13, fun _ _ => rfl⟩).not)

theorem cd_local {V : Set ZFSet.{u}} {T E : ZFSet.{u}} {η : Ordinal.{u}} {g g' : ZFSet.{u}} (k : ∀ η' < η, ∀ w, ZFSet.pair η'.toZFSet w ∈ g ↔ ZFSet.pair η'.toZFSet w ∈ g')
    (z : ZFSet.{u}) (h : CdS (ZV V) T E g η.toZFSet z) : CdS (ZV V) T E g' η.toZFSet z := by
  refine ⟨h.1, fun m hm h1 => Str.al_iff.mpr ?_⟩
  rintro m' y h2 rfl
  obtain ⟨η', l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ η.toZFSet m' from hm)
  exact Str.al_iff.mp (h.2 _ hm h1) _ _ (vlZ.mpr ((k η' l y).mpr (vlZ.mp h2))) rfl

theorem nt_local {V : Set ZFSet.{u}} {T E G : ZFSet.{u}} : Local NtS T E G V := by
  intro η z g g' k h
  obtain ⟨a, w, h1, rfl, h2, h3⟩ := Str.so_iff.mp h
  exact Str.so_iff.mpr ⟨a, w, h1, rfl, cd_local k w h2, Str.al_iff.mpr fun a' w' h4 l h5 =>
    Str.al_iff.mp h3 a' w' h4 l (cd_local (fun a b c => (k a b c).symm) w' h5)⟩

section Chain
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet)
variable {μ : Cardinal.{u}} (r : μ.IsRegular) (tA : typeLT A = μ.ord)

/-- A descending sequence of E, given by the set g. -/
def Desc (E g : ZFSet.{u}) (y : ℕ → ZFSet.{u}) : Prop := (∀ n, ZFSet.pair (y (n+1)) (y n) ∈ E) ∧ ∀ z, z ∈ g ↔ ∃ n : ℕ, z = ZFSet.pair (n : Ordinal.{u}).toZFSet (y n)

include hE hV r tA in
/-- **A relation in L_δ[V] that is not well-founded has a descending sequence in L_δ[V].** -/
theorem inner_chain (h : ℵ₀ < μ) {E : ZFSet.{u}} (hEE : E ∈ Lev V (typeLT A)) (nw : ¬ WellFounded fun y z : ZFSet.{u} => ZFSet.pair y z ∈ E) :
    ∃ g ∈ Lev V (typeLT A), ∃ y, Desc E g y := by
  -- a level with the field of E, and its enumeration
  obtain ⟨d₀, _, -, -, h1, -⟩ := lev_set hE ![E] (Fin.forall_fin_one.mpr hEE) c
  obtain ⟨t, d, o, d0, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE d₀
  obtain ⟨G, hG, kG⟩ := g.graph hV hE
  let nm (a : Ordinal.{u}) := nam (lift c (low (place c) V)) (place d) (place o) a
  have nm_iff (y : ZFSet.{u}) : y ∈ Lev V (place d) ↔ ∃ a < place d, nm a = y := g.lev hV
  have td := lev_transitive (V := V) (place d)
  have Ed : E ∈ Lev V (place d) := lev_mono (place_lt.mpr d0).le (h1 0)
  have fld {y z : ZFSet.{u}} (h : ZFSet.pair y z ∈ E) : y ∈ Lev V (place d) ∧ z ∈ Lev V (place d) := by
    have m := td _ Ed _ h
    refine ⟨?_, right_mem td m⟩
    have m1 : ({y} : ZFSet.{u}) ∈ Lev V (place d) := td _ m _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
    exact td _ m1 _ (ZFSet.mem_singleton.mpr rfl)
  obtain ⟨B, hB, kB⟩ : ∃ B ∈ Lev V (typeLT A), ∀ z, z ∈ B ↔ z ∈ Lev V (place d) := by
    obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := place d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
    exact ⟨B, lev_mono (Order.succ_le_of_lt (typein_lt_type _ d)) hB, fun z => (kB z).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩
  -- ranks
  have rec1 := fun x : A => rec_mem (c := c) hE r tA (B := B) bd_rk (rk_local (V := V) (E := E) (B := B) (P := B)) hEE hB hB hB x
  choose g₁ hg₁ kg₁ using rec1
  let W : Set ZFSet.{u} := {z | ∃ x, ∃ y : A, y < x ∧ ZFSet.pair (place y).toZFSet z ∈ g₁ x}
  have wst {x y : A} (l : y < x) (z : ZFSet.{u}) : ZFSet.pair (place y).toZFSet z ∈ g₁ x ↔ z ∈ B ∧ ∀ w ∈ B, ZFSet.pair w z ∈ E → ∃ y' < y, ZFSet.pair (place y').toZFSet w ∈ g₁ x := by
    rw [(kg₁ x).pair]
    constructor
    · rintro ⟨-, b, q⟩
      refine ⟨b, fun w hw e => ?_⟩
      obtain ⟨η, k1, k2⟩ := q w hw (vlZ.mpr e)
      obtain ⟨η, k, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ (place y).toZFSet η from k1)
      obtain ⟨y', rfl⟩ := place_onto (k.trans (typein_lt_type _ y))
      exact ⟨y', place_lt.mp k, vlZ.mp k2⟩
    · rintro ⟨b, q⟩
      refine ⟨place_lt.mpr l, b, fun w hw e => ?_⟩
      obtain ⟨y', k, k2⟩ := q w hw (vlZ.mp e)
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr k), vlZ.mpr k2⟩
  have same {x x' y : A} (l : y < x) (l' : y < x') (z : ZFSet.{u}) : ZFSet.pair (place y).toZFSet z ∈ g₁ x ↔ ZFSet.pair (place y).toZFSet z ∈ g₁ x' :=
    (kg₁ x).unique rk_local (kg₁ x') _ (place_lt.mpr l) (place_lt.mpr l') z
  have ls : Order.IsSuccLimit (typeLT A) := tA ▸ isSuccLimit_ord r.aleph0_le
  have up (x : A) : ∃ x', x < x' := by
    obtain ⟨x', e⟩ := place_onto (ls.succ_lt (typein_lt_type _ x))
    exact ⟨x', place_lt.mp ((Order.lt_succ _).trans_eq e.symm)⟩
  -- an element with all smaller ones in W is in W; and W has a common bound
  have bound (X : Set ZFSet.{u}) (hX : ∀ z ∈ X, z ∈ B ∧ z ∈ W) : ∃ x : A, ∀ z ∈ X, ∃ y < x, ∀ x' > y, ZFSet.pair (place y).toZFSet z ∈ g₁ x' := by
    classical
    have ex (a : Iio d) : ∃ y : A, nm (place a.1) ∈ X → ∀ x' > y, ZFSet.pair (place y).toZFSet (nm (place a.1)) ∈ g₁ x' := by
      by_cases ha : nm (place a.1) ∈ X
      · obtain ⟨x, y, l, k⟩ := (hX _ ha).2
        exact ⟨y, fun _ x' l' => (same l l' _).mp k⟩
      · exact ⟨c, fun k => absurd k ha⟩
    choose y hy using ex
    have sm : #(Iio d) < μ := by rw [card_place]; exact lt_ord.mp ((typein_lt_type _ d).trans_eq tA)
    have lt : (⨆ a, place (y a)) < typeLT A := by
      rw [tA]; exact Ordinal.iSup_lt_of_lt_cof (by rw [r.cof_ord]; exact sm) fun a => (typein_lt_type _ (y a)).trans_eq tA
    obtain ⟨x, hx⟩ := place_onto lt
    obtain ⟨x', l⟩ := up x
    refine ⟨x', fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (nm_iff z).mp ((kB z).mp (hX z hz).1)
    obtain ⟨a, rfl⟩ := place_onto (ha.trans (typein_lt_type _ d))
    refine ⟨y ⟨a, place_lt.mp ha⟩, lt_of_le_of_lt (not_lt.mp fun k => ?_) l, hy ⟨a, place_lt.mp ha⟩ hz⟩
    exact absurd ((Ordinal.le_iSup (fun a => place (y a)) ⟨a, place_lt.mp ha⟩).trans_eq hx.symm) (not_le.mpr (place_lt.mpr k))
  have clo (z : ZFSet.{u}) (hz : z ∈ B) (k : ∀ w ∈ B, ZFSet.pair w z ∈ E → w ∈ W) : z ∈ W := by
    obtain ⟨x, hx⟩ := bound {w | w ∈ B ∧ ZFSet.pair w z ∈ E} fun w hw => ⟨hw.1, k w hw.1 hw.2⟩
    obtain ⟨x', l⟩ := up x
    exact ⟨x', x, l, (wst l z).mpr ⟨hz, fun w hw e => by
      obtain ⟨y, h1, h2⟩ := hx w ⟨hw, e⟩
      exact ⟨y, h1, h2 _ (h1.trans l)⟩⟩⟩
  -- the elements without a rank
  obtain ⟨x₀, hx₀⟩ := bound {z | z ∈ B ∧ z ∈ W} fun z hz => hz
  have bT : Bd.{u+1} 3 fun S x => ¬ ∃ η, S.E η (x 1) ∧ S.Vl (x 0) η (x 2) := (Bd.ex ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)).not
  obtain ⟨T, hT, kT⟩ := sep_lev (c := c) hE ![g₁ x₀, (place x₀).toZFSet] (Fin.forall_fin_two.mpr ⟨hg₁ x₀, (ord_mem _ _).mpr (typein_lt_type _ x₀)⟩) hB bT
  have kT (z : ZFSet.{u}) : z ∈ T ↔ z ∈ B ∧ z ∉ W := by
    refine (kT z).trans (and_congr_right fun hz => not_congr ⟨?_, fun hw => ?_⟩)
    · rintro ⟨η, k1, k2⟩
      obtain ⟨η, k, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ (place x₀).toZFSet η from k1)
      obtain ⟨y', rfl⟩ := place_onto (k.trans (typein_lt_type _ x₀))
      exact ⟨x₀, y', place_lt.mp k, vlZ.mp k2⟩
    · obtain ⟨y, l, k⟩ := hx₀ z ⟨hz, hw⟩
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l), vlZ.mpr (k _ l)⟩
  have down (z : ZFSet.{u}) (hz : z ∈ T) : ∃ w ∈ T, ZFSet.pair w z ∈ E := by
    by_contra n; push Not at n
    exact ((kT z).mp hz).2 (clo z ((kT z).mp hz).1 fun w hw e => by_contra fun k => n w ((kT w).mpr ⟨hw, k⟩) e)
  have T0 : ∃ z, z ∈ T := by
    by_contra n; push Not at n
    refine nw ⟨fun z => ?_⟩
    have inW (z : ZFSet.{u}) (hz : z ∈ B) : z ∈ W := by_contra fun k => n z ((kT z).mpr ⟨hz, k⟩)
    have acc (y : A) : ∀ z x, y < x → ZFSet.pair (place y).toZFSet z ∈ g₁ x → Acc (fun y z : ZFSet.{u} => ZFSet.pair y z ∈ E) z := by
      induction y using WellFoundedLT.induction with
      | ind y ih =>
        intro z x l k
        refine ⟨_, fun w e => ?_⟩
        obtain ⟨y', l', k'⟩ := ((wst l z).mp k).2 w ((kB w).mpr (fld e).1) e
        exact ih y' l' w x (l'.trans l) k'
    refine ⟨_, fun w e => ?_⟩
    obtain ⟨x, y, l, k⟩ := inW w ((kB w).mpr (fld e).1)
    exact acc y w x l k
  -- the descending sequence
  have oA : ω < typeLT A := by rw [tA, ← ord_aleph0]; exact ord_lt_ord.mpr h
  obtain ⟨x₁, hx₁⟩ := place_onto oA
  obtain ⟨g₂, hg₂, kg₂⟩ := rec_mem (c := c) hE r tA (B := B) bd_nt (nt_local (V := V) (T := T) (E := E) (G := G)) hT hEE hG hB x₁
  rw [hx₁] at kg₂
  have first (n : ℕ) : NtS (ZV V) T E G g₂ (n : Ordinal.{u}).toZFSet = fun z => ∃ a < place d, nm a = z ∧ CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet (nm a) ∧
      ∀ a' < a, ¬ CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet (nm a') := by
    funext z
    refine propext (Str.so_iff.trans ⟨?_, ?_⟩)
    · rintro ⟨x, w, k1, rfl, k2, k3⟩
      obtain ⟨a, ha, e⟩ := (kG _).mp (vlZ.mp k1)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨a, ha, rfl, k2, fun a' l => Str.al_iff.mp k3 _ _ (vlZ.mpr ((kG _).mpr ⟨a', l.trans ha, rfl⟩)) (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)⟩
    · rintro ⟨a, ha, rfl, k2, k3⟩
      refine ⟨a.toZFSet, nm a, vlZ.mpr ((kG _).mpr ⟨a, ha, rfl⟩), rfl, k2, Str.al_iff.mpr fun x w k4 l => ?_⟩
      obtain ⟨a', ha', e⟩ := (kG _).mp (vlZ.mp k4)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
      exact k3 a' (Ordinal.toZFSet_mem_toZFSet_iff.mp l)
  have at_iff (n : ℕ) (z : ZFSet.{u}) : ZFSet.pair (n : Ordinal.{u}).toZFSet z ∈ g₂ ↔ z ∈ B ∧ NtS (ZV V) T E G g₂ (n : Ordinal.{u}).toZFSet z := by
    rw [kg₂.pair]; exact ⟨fun h => h.2, fun h => ⟨natCast_lt_omega0 n, h⟩⟩
  have uniq (n : ℕ) (z z' : ZFSet.{u}) (h1 : ZFSet.pair (n : Ordinal.{u}).toZFSet z ∈ g₂) (h2 : ZFSet.pair (n : Ordinal.{u}).toZFSet z' ∈ g₂) : z = z' := by
    have h1 := ((at_iff n z).mp h1).2
    have h2 := ((at_iff n z').mp h2).2
    rw [first] at h1 h2
    obtain ⟨a, -, rfl, k2, k3⟩ := h1
    obtain ⟨a', -, rfl, k2', k3'⟩ := h2
    rcases lt_trichotomy a a' with l | rfl | l
    · exact absurd k2 (k3' a l)
    · rfl
    · exact absurd k2' (k3 a' l)
  have exi (n : ℕ) (cd : ∃ z ∈ T, CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet z) : ∃ z ∈ T, ZFSet.pair (n : Ordinal.{u}).toZFSet z ∈ g₂ ∧ CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet z := by
    obtain ⟨z, hz, k⟩ := cd
    obtain ⟨a, ha, rfl⟩ := (nm_iff z).mp ((kB z).mp ((kT z).mp hz).1)
    obtain ⟨a₀, ⟨h1, h2⟩, h3⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {a | a < place d ∧ CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet (nm a)} ⟨a, ha, k⟩
    have h4 : nm a₀ ∈ T := h2.1
    refine ⟨nm a₀, h4, (at_iff n _).mpr ⟨((kT _).mp h4).1, ?_⟩, h2⟩
    rw [first]
    exact ⟨a₀, h1, rfl, h2, fun a' l k => h3 a' ⟨l.trans h1, k⟩ l⟩
  have cd0 : ∃ z ∈ T, CdS (ZV V) T E g₂ ((0 : ℕ) : Ordinal.{u}).toZFSet z := by
    obtain ⟨z, hz⟩ := T0
    refine ⟨z, hz, hz, fun m hm => ?_⟩
    have hm : @Membership.mem ZFSet.{u} ZFSet.{u} _ ((0 : ℕ) : Ordinal.{u}).toZFSet m := hm
    obtain ⟨o, l, -⟩ := Ordinal.mem_toZFSet_iff.mp hm
    exact absurd l (by simp)
  have lm (n : ℕ) : (ZV V).E (n : Ordinal.{u}).toZFSet ((n+1 : ℕ) : Ordinal.{u}).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self n)
  have mx (n : ℕ) (k : ZFSet.{u}) (hk : (ZV V).E k ((n+1 : ℕ) : Ordinal.{u}).toZFSet) : @Eq ZFSet.{u} k (n : Ordinal.{u}).toZFSet ∨ (ZV V).E k (n : Ordinal.{u}).toZFSet := by
    obtain ⟨o, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ _ k from hk)
    have : o ≤ n := by rw [Nat.cast_succ] at l; exact Order.lt_add_one_iff.mp l
    rcases this.eq_or_lt with rfl | l
    · exact .inl rfl
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have cdn (n : ℕ) (y : ZFSet.{u}) (hy : y ∈ T) (k : ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ g₂) : ∃ z ∈ T, CdS (ZV V) T E g₂ ((n+1 : ℕ) : Ordinal.{u}).toZFSet z := by
    obtain ⟨z, hz, e⟩ := down y hy
    refine ⟨z, hz, hz, fun m hm h1 => Str.al_iff.mpr ?_⟩
    rintro m' y' h2 rfl
    have em : @Eq ZFSet.{u} m' (n : Ordinal.{u}).toZFSet := by
      rcases mx n m' hm with e | l
      · exact e
      · rcases h1 _ (lm n) with e | l'
        · exact e.symm
        · exact absurd l' (ZFSet.mem_asymm l)
    have h2 := vlZ.mp h2
    rw [em] at h2
    rw [uniq n y' y h2 k]
    exact vlZ.mpr e
  have all (n : ℕ) : ∃ z ∈ T, ZFSet.pair (n : Ordinal.{u}).toZFSet z ∈ g₂ ∧ CdS (ZV V) T E g₂ (n : Ordinal.{u}).toZFSet z := by
    induction n with
    | zero => exact exi 0 cd0
    | succ n ih => obtain ⟨y, hy, k, -⟩ := ih; exact exi _ (cdn n y hy k)
  choose y y1 y2 y3 using all
  refine ⟨g₂, hg₂, y, fun n => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact vlZ.mp (Str.al_iff.mp ((y3 (n+1)).2 _ (lm n) (mx n)) _ _ (vlZ.mpr (y2 n)) rfl)
  · obtain ⟨η, l, w, -, e, -⟩ := (kg₂ z).mp hz
    obtain ⟨n, rfl⟩ := lt_omega0.mp l
    exact ⟨n, by rw [e, uniq n w (y n) (e ▸ hz) (y2 n)]⟩
  · rintro ⟨n, rfl⟩; exact y2 n

end Chain
end Stg
end LogicUnity.CrossRepo.MainCoitPart
