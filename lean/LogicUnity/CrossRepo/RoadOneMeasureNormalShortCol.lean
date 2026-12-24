import LogicUnity.CrossRepo.RoadOneMeasureInsideRec

/-!
# The collapse of a set of L[V] is in L[V]

`collapse_mem`: for X ∈ L_a[V], any V, a set of pairs (p, col p), p ∈ X, is in a level of L[V], where col p = {col q : q ∈ p ∩ X} (`mos` of the library). X need not be extensional.
The parts of the collapse are found by their property (`PC`), as in `rec_mem`; but no set that contains the values is given beforehand.

`collapse_img`, `collapse_big`: so {col p : p ∈ X} and {col p : p ∈ X, p ∈ V} are in a level of L[V].
-/

namespace LogicUnity.CrossRepo.PlainMeas.Inside
open Cardinal Ordinal Set
open MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale
open MainCoitPart.Stg (mos mem_mos mos_rank)
open Jh (p1 p2 p1_pair p2_pair)

set_option autoImplicit false

universe u

/-- The set X as a class. -/
def Cs (X : ZFSet.{u}) : Set ZFSet.{u} := {z | z ∈ X}

/-- g is a part of the collapse of X, on a part of X that contains q ∈ p ∩ X with p. -/
def PC (X g : ZFSet.{u}) : Prop := ∀ z ∈ g, ∃ p ∈ X, z = ZFSet.pair p (p2 z) ∧ (∀ w ∈ p2 z, ∃ q ∈ p, q ∈ X ∧ ZFSet.pair q w ∈ g) ∧ ∀ q ∈ p, q ∈ X → ∃ w ∈ p2 z, ZFSet.pair q w ∈ g

theorem PC.at {X g p w : ZFSet.{u}} (h : PC X g) (k : ZFSet.pair p w ∈ g) :
    p ∈ X ∧ (∀ w' ∈ w, ∃ q ∈ p, q ∈ X ∧ ZFSet.pair q w' ∈ g) ∧ ∀ q ∈ p, q ∈ X → ∃ w' ∈ w, ZFSet.pair q w' ∈ g := by
  obtain ⟨p', hp, e, k1, k2⟩ := h _ k
  rw [p2_pair] at e k1 k2
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp e
  exact ⟨hp, k1, k2⟩

theorem PC.sound {X g : ZFSet.{u}} (h : PC X g) (p : ZFSet.{u}) : ∀ w, ZFSet.pair p w ∈ g → w = mos (Cs X) p := by
  induction p using ZFSet.inductionOn with
  | _ p ih =>
    intro w k
    obtain ⟨-, k1, k2⟩ := h.at k
    ext z
    rw [mem_mos]
    constructor
    · intro hz
      obtain ⟨q, hq, hX, m⟩ := k1 z hz
      exact ⟨q, hq, hX, (ih q hq z m).symm⟩
    · rintro ⟨q, hq, hX, rfl⟩
      obtain ⟨w', hw, m⟩ := k2 q hq hX
      rw [← ih q hq w' m]; exact hw

theorem PC.dom {X g : ZFSet.{u}} (h : PC X g) {p w q : ZFSet.{u}} (k : ZFSet.pair p w ∈ g) (hq : q ∈ p) (hX : q ∈ X) : ZFSet.pair q (mos (Cs X) q) ∈ g := by
  obtain ⟨w', -, m⟩ := (h.at k).2.2 q hq hX
  rw [← h.sound q w' m]; exact m

/-- `bq` with pairs and their second parts. -/
macro "bqp" : tactic => `(tactic| repeat' (first
  | with_reducible refine Bq.and ?_ ?_
  | with_reducible refine bq_ex ?_ ?_
  | with_reducible refine bq_all ?_ ?_
  | with_reducible refine Bq.imp ?_ ?_
  | with_reducible refine bq_mem ?_ ?_
  | with_reducible refine bq_eq ?_ ?_
  | with_reducible refine bq_big ?_
  | exact BF.vr' ⟨_, fun _ => rfl⟩
  | with_reducible exact BF.cst (by assumption)
  | with_reducible refine BF.pair ?_ ?_
  | with_reducible refine BF.fst ?_
  | with_reducible refine BF.snd ?_))

theorem bq_pc {V : Set ZFSet.{u}} {δ : Ordinal.{u}} [LE : Fact (Order.IsSuccLimit δ)] {X : ZFSet.{u}} (hX : X ∈ Lev V δ) : Bq V δ 1 fun v => PC X (v 0) := by
  unfold PC
  bqp

/-- **The parts of the collapse are in L[V].** -/
theorem exists_pc {V : Set ZFSet.{u}} {a : Ordinal.{u}} {X : ZFSet.{u}} (hX : X ∈ Lev V a) (ρ : Ordinal.{u}) :
    ∃ g ∈ Lev V (a + ρ + ω), PC X g ∧ ∀ p ∈ X, (mos (Cs X) p).rank < ρ → ZFSet.pair p (mos (Cs X) p) ∈ g := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    have lim : Order.IsSuccLimit (a + ρ + ω) := isSuccLimit_add _ isSuccLimit_omega0
    haveI : Fact (Order.IsSuccLimit (a + ρ + ω)) := ⟨lim⟩
    have mX := lev_mono (le_self_add.trans le_self_add : a ≤ a + ρ + ω) hX
    rcases Ordinal.zero_or_succ_or_isSuccLimit ρ with rfl | ⟨ζ, rfl⟩ | lρ
    · exact ⟨∅, (BF.emp (k := 0)).into (v := Fin.elim0) fun i => i.elim0, fun z hz => absurd hz (ZFSet.notMem_empty _), fun p _ h => absurd h not_lt_zero⟩
    · have e : a + Order.succ ζ + ω = a + ζ + ω := by
        rw [Order.succ_eq_add_one, add_assoc, add_assoc, one_add_omega0, add_assoc]
      obtain ⟨g, hg, pc, cov⟩ := ih ζ (Order.lt_succ ζ)
      rw [← e] at hg
      let D : ZFSet.{u} := ZFSet.sep (fun p => ∀ q ∈ p, q ∈ X → ∃ z ∈ g, p1 z = q) X
      have mD : D ∈ Lev V (a + Order.succ ζ + ω) := set_mem (P := fun p => ∀ q ∈ p, q ∈ X → ∃ z ∈ g, p1 z = q) (by bqp) mX
      let v (p : ZFSet.{u}) : ZFSet.{u} := im p2 (ZFSet.sep (fun z => p1 z ∈ p) g)
      have mg' : im (fun p => ZFSet.pair p (v p)) D ∈ Lev V (a + Order.succ ζ + ω) :=
        (BF.im (k := 0) (h := fun _ p => ZFSet.pair p (v p)) (.cst mD) (.pair (.vr' ⟨0, fun _ => rfl⟩) (BF.im (h := fun _ z => p2 z) (BF.sep (Q := fun v z => p1 z ∈ v 0) (.cst hg) (by bqp)) (by bqp)))).into (v := Fin.elim0) fun i => i.elim0
      have inD {p q : ZFSet.{u}} (h : p ∈ D) (hq : q ∈ p) (hx : q ∈ X) : ZFSet.pair q (mos (Cs X) q) ∈ g := by
        obtain ⟨z, hz, e⟩ := (ZFSet.mem_sep.mp h).2 q hq hx
        obtain ⟨p', -, e', -⟩ := pc z hz
        rw [e', p1_pair] at e
        subst e
        rw [e'] at hz
        rw [← pc.sound _ _ hz]; exact hz
      have val {p : ZFSet.{u}} (h : p ∈ D) : v p = mos (Cs X) p := by
        ext w
        rw [mem_im, mem_mos]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hz, k⟩ := ZFSet.mem_sep.mp hz
          obtain ⟨q, hq, e', -⟩ := pc z hz
          rw [e', p1_pair] at k
          rw [e'] at hz
          exact ⟨q, k, hq, (pc.sound _ _ hz).symm⟩
        · rintro ⟨q, hq, hx, rfl⟩
          exact ⟨_, ZFSet.mem_sep.mpr ⟨inD h hq hx, by rw [p1_pair]; exact hq⟩, by rw [p2_pair]⟩
      have down {p q : ZFSet.{u}} (h : p ∈ D) (hq : q ∈ p) (hx : q ∈ X) : q ∈ D :=
        ZFSet.mem_sep.mpr ⟨hx, fun q' h1 h2 => ⟨_, pc.dom (inD h hq hx) h1 h2, p1_pair _ _⟩⟩
      have mem' {p : ZFSet.{u}} (h : p ∈ D) : ZFSet.pair p (mos (Cs X) p) ∈ im (fun p => ZFSet.pair p (v p)) D := mem_im.mpr ⟨p, h, by rw [val h]⟩
      refine ⟨_, mg', fun z hz => ?_, fun p hp h => mem' (ZFSet.mem_sep.mpr ⟨hp, fun q hq hx => ⟨_, cov q hx ?_, p1_pair _ _⟩⟩)⟩
      · obtain ⟨p, hp, rfl⟩ := mem_im.mp hz
        rw [p2_pair, val hp]
        refine ⟨p, (ZFSet.mem_sep.mp hp).1, rfl, fun w hw => ?_, fun q hq hx => ⟨_, mem_mos.mpr ⟨q, hq, hx, rfl⟩, mem' (down hp hq hx)⟩⟩
        obtain ⟨q, hq, hx, rfl⟩ := mem_mos.mp hw
        exact ⟨q, hq, hx, mem' (down hp hq hx)⟩
      · exact (ZFSet.rank_lt_of_mem (mem_mos.mpr ⟨q, hq, hx, rfl⟩)).trans_le (Order.lt_succ_iff.mp h)
    · have l1 : a + ρ < a + ρ + ω := lt_add_of_pos_right _ omega0_pos
      have mB : bx V (a + ρ) ∈ Lev V (a + ρ + ω) := lev_mono (lim.succ_lt l1).le (bx_mem V _)
      have hP : Bq V (a + ρ + ω) 1 fun v => ∃ g ∈ bx V (a + ρ), PC X g ∧ v 0 ∈ g := by
        unfold PC; bqp
      refine ⟨_, set_mem (P := fun z => ∃ g ∈ bx V (a + ρ), PC X g ∧ z ∈ g) hP mB, fun z hz => ?_, fun p hp h => ?_⟩
      · obtain ⟨-, g, hg, pc, hz⟩ := ZFSet.mem_sep.mp hz
        have up {y : ZFSet.{u}} (hy : y ∈ g) : y ∈ ZFSet.sep (fun z => ∃ g ∈ bx V (a + ρ), PC X g ∧ z ∈ g) (bx V (a + ρ)) :=
          ZFSet.mem_sep.mpr ⟨mem_bx.mpr (lev_transitive _ _ (mem_bx.mp hg) _ hy), g, hg, pc, hy⟩
        obtain ⟨p, hp, e, k1, k2⟩ := pc z hz
        refine ⟨p, hp, e, fun w hw => ?_, fun q hq hx => ?_⟩
        · obtain ⟨q, hq, hx, m⟩ := k1 w hw; exact ⟨q, hq, hx, up m⟩
        · obtain ⟨w, hw, m⟩ := k2 q hq hx; exact ⟨w, hw, up m⟩
      · have hs := lρ.succ_lt h
        obtain ⟨g, hg, pc, cov⟩ := ih _ hs
        have hg : g ∈ Lev V (a + ρ) := by
          refine lev_mono ?_ hg
          rw [add_assoc]
          exact (add_le_add_iff_left a).mpr (add_om hs lρ)
        have m := cov p hp (Order.lt_succ _)
        exact ZFSet.mem_sep.mpr ⟨mem_bx.mpr (lev_transitive _ _ hg _ m), g, mem_bx.mpr hg, pc, m⟩

/-- **The collapse of a set of L[V] is in L[V]**, as a set of pairs. -/
theorem collapse_mem {V : Set ZFSet.{u}} {a : Ordinal.{u}} {X : ZFSet.{u}} (hX : X ∈ Lev V a) :
    ∃ d, ∃ g ∈ Lev V d, ∀ z, z ∈ g ↔ ∃ p ∈ X, z = ZFSet.pair p (mos (Cs X) p) := by
  obtain ⟨g, hg, pc, cov⟩ := exists_pc hX X.rank
  refine ⟨_, g, hg, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨p, hp, e, -⟩ := pc z hz
    exact ⟨p, hp, by rw [← pc.sound p (p2 z) (e ▸ hz)]; exact e⟩
  · rintro ⟨p, hp, rfl⟩
    exact cov p hp ((mos_rank _ _).trans_lt (ZFSet.rank_lt_of_mem hp))

/-- **The image of the collapse, and the image of the part of V.** -/
theorem collapse_img {V : Set ZFSet.{u}} {a : Ordinal.{u}} {X : ZFSet.{u}} (hX : X ∈ Lev V a) :
    ∃ d, ∃ m ∈ Lev V d, ∃ v ∈ Lev V d, (∀ z, z ∈ m ↔ ∃ p ∈ X, z = mos (Cs X) p) ∧ ∀ z, z ∈ v ↔ ∃ p ∈ X, p ∈ V ∧ z = mos (Cs X) p := by
  obtain ⟨d, g, hg, kg⟩ := collapse_mem hX
  have lim : Order.IsSuccLimit (d + ω) := isSuccLimit_add _ isSuccLimit_omega0
  haveI : Fact (Order.IsSuccLimit (d + ω)) := ⟨lim⟩
  have hg := lev_mono (le_self_add : d ≤ d + ω) hg
  have mv : ZFSet.sep (fun z => p1 z ∈ V) g ∈ Lev V (d + ω) := set_mem (P := fun z => p1 z ∈ V) (by bqp) hg
  have mi {x : ZFSet.{u}} (hx : x ∈ Lev V (d + ω)) : im p2 x ∈ Lev V (d + ω) :=
    (BF.im (k := 0) (h := fun _ z => p2 z) (.cst hx) (by bqp)).into (v := Fin.elim0) fun i => i.elim0
  refine ⟨_, _, mi hg, _, mi mv, fun z => ?_, fun z => ?_⟩
  · rw [mem_im]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (kg y).mp hy
      exact ⟨p, hp, p2_pair _ _⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (kg _).mpr ⟨p, hp, rfl⟩, (p2_pair _ _).symm⟩
  · rw [mem_im]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy, k⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨p, hp, rfl⟩ := (kg y).mp hy
      rw [p1_pair] at k
      exact ⟨p, hp, k, p2_pair _ _⟩
    · rintro ⟨p, hp, k, rfl⟩
      exact ⟨_, ZFSet.mem_sep.mpr ⟨(kg _).mpr ⟨p, hp, rfl⟩, by rw [p1_pair]; exact k⟩, (p2_pair _ _).symm⟩

end LogicUnity.CrossRepo.PlainMeas.Inside

#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.collapse_mem
#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.collapse_img
