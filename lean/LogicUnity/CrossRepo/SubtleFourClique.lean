import LogicUnity.CrossRepo.ReflectionTernaryProfileCuts
import LogicUnity.CrossRepo.RnKunenCoiterationFodor

/-! The first overlap of canonical triples (G35(a)) below a Mahlo cardinal.

A four-point clique needs two consecutive edges `T x a c`, `T a b c` at one roof
(`four_clique_iff`).

* If `a` is a regular uncountable initial ordinal, some `x < a` has the global pair `(x, a)`
  (`long_pairs_at_regular`), so the incoming edge is available at every roof.
* If `a` samples the diagram with its global pairs (`PortInitial`), then `a` is a source with
  any later stable middle `b`, at the roof `b + 1` (`boundary_mark_of_portInitial`).

So `four_clique_of_regular_sampler`: one regular uncountable `a` with `PortInitial a` is
enough.  The sampled cuts are a club below any regular uncountable cardinal, so a weakly
Mahlo cardinal gives one (`four_clique_of_mahlo`).  In ZFC the two kinds of `a` are both
available, but not known to meet. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

open Cardinal Set Ordinal
open LogicUnity.CrossRepo.RnKunenCoiterationFodor (isClub_inter isSuccLimit_ord)

section General

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- An incoming global pair and the sampling property give a four-point clique. -/
theorem four_clique_of_port {x a b c : Ω} (port : LongPair x a) (samp : PortInitial a)
    (stable : StableRoof b) (ab : a < b) (bc : b < c) (succ : ∀ y < c, y ≤ b) :
    T x a b ∧ T x a c ∧ T x b c ∧ T a b c :=
  four_clique_iff.mpr ⟨port.2 c (ab.trans bc), boundary_mark_of_portInitial samp stable ab bc succ⟩

/-- Sampled cuts are closed under suprema. -/
theorem PortInitial.of_cofinal {a : Ω} (h : ∀ x < a, ∃ b ≤ a, x < b ∧ PortInitial b)
    (ne : ∃ x, x < a) : PortInitial a := by
  classical
  intro F K sub low
  have big : ∃ m < a, ∀ x ∈ K, x ≤ m := by
    rcases K.eq_empty_or_nonempty with rfl | hK
    · obtain ⟨x, hx⟩ := ne
      exact ⟨x, hx, by simp⟩
    · exact ⟨K.max' hK, low _ (K.max'_mem hK), fun x hx => K.le_max' x hx⟩
  obtain ⟨m, hm, le⟩ := big
  obtain ⟨b, ba, mb, pb⟩ := h m hm
  obtain ⟨f, lo, rest⟩ := pb F K sub fun x hx => (le x hx).trans_lt mb
  exact ⟨f, fun x hx => (lo x hx).trans_le ba, rest⟩

end General

private abbrev Pt (κ : Ordinal.{0}) := ↥(Set.Iio κ)

theorem four_clique_of_regular_sampler {κ : Ordinal.{0}} {a b c : Pt κ} {d : Cardinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀ < d) (aval : a.val = d.ord) (samp : PortInitial a)
    (stable : StableRoof b) (ab : a < b) (bc : b < c) (succ : ∀ y < c, y ≤ b) :
    ∃ x, x < a ∧ T x a b ∧ T x a c ∧ T x b c ∧ T a b c := by
  have pos : (⟨0, (bot_le : (0 : Ordinal) ≤ a.1).trans_lt a.2⟩ : Pt κ) < a := by
    change (0 : Ordinal) < a.val
    rw [aval]; exact Cardinal.ord_pos.mpr (aleph0_pos.trans unc)
  obtain ⟨x, -, xa, port⟩ := CleanTwoLeafZFC.long_pairs_at_regular reg unc aval pos
  exact ⟨x, xa, four_clique_of_port ⟨xa, port⟩ samp stable ab bc succ⟩

theorem succ_point {θ : Cardinal.{0}} (unc : ℵ₀ < θ) (b : Pt θ.ord) :
    ∃ c : Pt θ.ord, b < c ∧ ∀ y < c, y ≤ b :=
  ⟨⟨Order.succ b.1, (isSuccLimit_ord unc).succ_lt b.2⟩, Order.lt_succ b.1,
    fun y hy => show y.1 ≤ b.1 from Order.lt_succ_iff.mp (show y.1 < Order.succ b.1 from hy)⟩

/-- Sampled stable cuts are a club below every regular uncountable cardinal. -/
def Sampled {θ : Cardinal.{0}} (a : Pt θ.ord) : Prop := ProfileInitial (fun _ => False) a

theorem sampled_cofinal {θ : Cardinal.{0}} (reg : θ.IsRegular) (unc : ℵ₀ < θ) (q : Pt θ.ord) :
    ∃ a : Pt θ.ord, q < a ∧ Sampled a := by
  have unc' : ℵ₀ < Cardinal.lift.{1} θ := by simpa using unc
  obtain ⟨a, qa, h⟩ := profileInitial_cofinal_of_cut (b := θ.ord) (q := q.val) (fun _ => False)
    reg.lift unc'
    (by rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord])
    (fun o oh => by rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]; exact Cardinal.lt_ord.mp oh)
    q.prop
  exact ⟨a, qa, h⟩

/-- The cuts that are limits of sampled cuts are a club, and each has `PortInitial`. -/
theorem isClub_samplers {θ : Cardinal.{0}} (reg : θ.IsRegular) (unc : ℵ₀ < θ) :
    IsClub {a : Pt θ.ord | ∀ x < a, ∃ b ≤ a, x < b ∧ Sampled b} := by
  constructor
  · intro d hd ne dir m lub x xm
    obtain ⟨t, ht, xt⟩ := (lt_isLUB_iff lub).mp xm
    obtain ⟨b, bt, xb, hb⟩ := hd ht x xt
    exact ⟨b, bt.trans (lub.1 ht), xb, hb⟩
  · intro x
    obtain ⟨b, xb, hb⟩ := sampled_cofinal reg unc x
    exact ⟨b, fun y yb => ⟨b, le_rfl, yb, hb⟩, xb.le⟩

/-- **The first overlap below a weakly Mahlo cardinal.**  If every club below the regular
uncountable `θ` contains a regular uncountable cardinal, the canonical triples below `θ` contain
a four-point clique. -/
theorem four_clique_of_mahlo {θ : Cardinal.{0}} (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (mahlo : ∀ C : Set (Pt θ.ord), IsClub C →
      ∃ a ∈ C, ∃ d : Cardinal.{0}, d.IsRegular ∧ ℵ₀ < d ∧ a.val = d.ord) :
    ∃ x a b c : Pt θ.ord, T x a b ∧ T x a c ∧ T x b c ∧ T a b c := by
  obtain ⟨a, ha, d, dreg, dunc, aval⟩ := mahlo _ (isClub_samplers reg unc)
  have pos : ∃ x, x < a := by
    refine ⟨⟨0, (bot_le : (0 : Ordinal) ≤ a.1).trans_lt a.2⟩, ?_⟩
    change (0 : Ordinal) < a.val
    rw [aval]; exact Cardinal.ord_pos.mpr (aleph0_pos.trans dunc)
  have samp : PortInitial a := PortInitial.of_cofinal
    (fun x xa => by obtain ⟨b, h1, h2, h3⟩ := ha x xa; exact ⟨b, h1, h2, h3.port⟩) pos
  obtain ⟨b, ab, hb⟩ := sampled_cofinal reg unc a
  obtain ⟨c, bc, succ⟩ := succ_point unc b
  obtain ⟨x, -, h⟩ := four_clique_of_regular_sampler dreg dunc aval samp hb.stable ab bc succ
  exact ⟨x, a, b, c, h⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.four_clique_of_regular_sampler
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.four_clique_of_mahlo
