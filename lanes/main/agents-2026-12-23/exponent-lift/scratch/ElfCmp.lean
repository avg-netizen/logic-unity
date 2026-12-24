import ElfSuc
import LogicUnity.CrossRepo.RoadCrossRootMainBenchEnxCeil

/-!
# The step against the known levels

* `tight_first`: the exponents of a world are seen as the points that are `Tight` over the first point.
* `ord_emb`, `ord_sets`: **from order alone the step gives `mrp` with fixed first point**: the embeddings are those of `mrp` that keep 0, the closed sets are the closed sets of `mrp` that contain 0 and in
  which sizes are seen from 0.
* `suc_emb`, `suc_sets`, `suc_same`: **from successor and limit marks it gives `enx`**: the same embeddings, the same closed sets, and two sets have one pattern in `enx` iff they have one in the lift.
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (Scales Cl)
open LogicUnity.CrossRepo.MainBenchEnx (Mk ClN clN_iff EmbN GoodN CopyN from_leastN exists_copyN expN_copy pn_low Dn pn Wn sinj)
open LogicUnity.CrossRepo.MainMeasSum (pw_pos)
open Cal (ex ex_val)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-- **The exponents inside a world**: the points `Tight` over the first point are the points ω^ε, in the order of the exponents. -/
theorem tight_first {o p : Iio α} (ho : (o : Ordinal.{u}) = 0) : MainBenchMrp.Tight o p ↔ ∃ ε : Ordinal.{u}, (p : Ordinal.{u}) = ω ^ ε := by
  rw [MainBenchMrp.tight_iff]; simp only [ho, zero_add]

/-- The embeddings of the lift, for maps between worlds. -/
theorem lift_ex {γ : Ordinal.{u}} {C : Cal γ} (g : Iio α → Iio β) : (lift C).Emb (Iio α) (ex g) ↔ ∃ h, C.Emb {ε : Ordinal.{u} | ω ^ ε < α} h ∧ (∀ o : Iio α, (o : Ordinal.{u}) = 0 → (g o : Ordinal.{u}) = 0) ∧
    ∀ (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α), (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ h ε := by
  refine exists_congr fun h => and_congr_right fun _ => and_congr ⟨fun H o ho => ?_, fun H z => ?_⟩ ⟨fun H x ε k => ?_, fun H x ε k => ?_⟩
  · have := H (show (0 : Ordinal.{u}) < α from ho ▸ o.2)
    rwa [← ho, ex_val, ho] at this
  · exact (ex_val g ⟨0, z⟩).trans (H ⟨0, z⟩ rfl)
  · have := H x ε k
    rwa [ex_val g x, ex_val g ⟨x + ω ^ ε, k⟩] at this
  · have kx : x < α := le_self_add.trans_lt k
    exact (ex_val g ⟨x + ω ^ ε, k⟩).trans ((H ⟨x, kx⟩ ε k).trans (by rw [ex_val g ⟨x, kx⟩]))

/-- The closed sets of the lift, for sets of points of a world. -/
theorem lift_sets {γ : Ordinal.{u}} {C : Cal γ} {S : Set (Iio α)} (hS : S.Finite) (ne : S.Nonempty) : (lift C).Closed (Subtype.val '' S) ↔
    (∀ o : Iio α, (o : Ordinal.{u}) = 0 → o ∈ S) ∧ Cl S ∧ (∀ x ∈ S, ∀ z ∈ S, ∀ c : Ordinal.{u}, (z : Ordinal.{u}) = x + ω ^ c → ∀ p : Iio α, (p : Ordinal.{u}) = ω ^ c → p ∈ S) ∧
      C.Closed {ε | ∃ p ∈ S, (p : Ordinal.{u}) = ω ^ ε} := by
  have mem (z : Iio α) : (z : Ordinal.{u}) ∈ Subtype.val '' S ↔ z ∈ S := ⟨fun ⟨y, hy, e⟩ => Subtype.ext e ▸ hy, fun h => ⟨z, h, rfl⟩⟩
  obtain ⟨s, hs⟩ := ne
  have a : 0 < α := lt_of_le_of_lt zero_le s.2
  have nz : ¬ (Subtype.val '' S : Set Ordinal.{u}) = ∅ := (Set.Nonempty.image _ ⟨s, hs⟩).ne_empty
  rw [lift_closed, or_iff_right nz, and_iff_right (hS.image _), clA_val]
  refine and_congr ⟨fun h o ho => (mem o).mp (ho ▸ h), fun h => (mem ⟨0, a⟩).mpr (h _ rfl)⟩ (and_congr_right fun _ => and_congr ⟨fun H x hx z hz c e p ep => ?_, ?_⟩ Iff.rfl)
  · exact (mem p).mp (ep ▸ H x ((mem x).mpr hx) c (e ▸ (mem z).mpr hz))
  · rintro H _ ⟨x, hx, rfl⟩ ε ⟨z, hz, e⟩
    exact (mem ⟨ω ^ ε, lt_of_le_of_lt (e ▸ le_add_self) z.2⟩).mpr (H x hx z hz ε e _ rfl)

/-! ### From order alone -/

theorem ord_emb (g : Iio α → Iio β) : (lift ord).Emb (Iio α) (ex g) ↔ Scales g ∧ ∀ o : Iio α, (o : Ordinal.{u}) = 0 → (g o : Ordinal.{u}) = 0 :=
  (lift_ex g).trans ⟨fun ⟨h, a, b, c⟩ => ⟨⟨h, a, c⟩, b⟩, fun ⟨⟨h, a, c⟩, b⟩ => ⟨h, a, b, c⟩⟩

theorem ord_sets {S : Set (Iio α)} (hS : S.Finite) (ne : S.Nonempty) : (lift ord).Closed (Subtype.val '' S) ↔
    (∀ o : Iio α, (o : Ordinal.{u}) = 0 → o ∈ S) ∧ Cl S ∧ ∀ x ∈ S, ∀ z ∈ S, ∀ c : Ordinal.{u}, (z : Ordinal.{u}) = x + ω ^ c → ∀ p : Iio α, (p : Ordinal.{u}) = ω ^ c → p ∈ S := by
  rw [lift_sets hS ne]
  refine and_congr_right fun _ => and_congr_right fun _ => and_iff_left ((ord_closed _).mpr ?_)
  refine (hS.image fun p : Iio α => log ω (p : Ordinal.{u})).subset ?_
  rintro ε ⟨p, hp, e⟩
  exact ⟨p, hp, by beta_reduce; rw [e, log_opow one_lt_omega0]⟩

/-! ### From marks for successors and limits -/

theorem suc_emb (g : Iio α → Iio β) : (lift suc).Emb (Iio α) (ex g) ↔ EmbN g := by
  have one : (0 : Ordinal.{u}) ∈ {ε : Ordinal.{u} | ω ^ ε < α} ↔ 1 < α := by simp
  refine (lift_ex g).trans (exists_congr fun h => ?_)
  constructor
  · rintro ⟨⟨a, b, c, d⟩, z, s⟩; exact ⟨a, s, z, fun k => b (one.mpr k), c, d⟩
  · rintro ⟨a, s, z, b, c, d⟩; exact ⟨⟨a, fun k => b (one.mp k), c, d⟩, z, s⟩

theorem suc_sets {S : Set (Iio α)} (hS : S.Finite) (ne : S.Nonempty) : (lift suc).Closed (Subtype.val '' S) ↔ ClN S := by
  rw [lift_sets hS ne, clN_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => (suc_closed _).trans ?_
  have fin : {ε : Ordinal.{u} | ∃ p ∈ S, (p : Ordinal.{u}) = ω ^ ε}.Finite := by
    refine (hS.image fun p : Iio α => log ω (p : Ordinal.{u})).subset ?_
    rintro ε ⟨p, hp, e⟩
    exact ⟨p, hp, by beta_reduce; rw [e, log_opow one_lt_omega0]⟩
  rw [and_iff_right fin]
  constructor
  · rintro H δ p hp e y ey
    obtain ⟨q, hq, eq⟩ := H δ ⟨p, hp, e⟩
    exact (Subtype.ext (eq.trans ey.symm) : q = y) ▸ hq
  · rintro H δ ⟨p, hp, e⟩
    exact ⟨⟨ω ^ δ, lt_of_le_of_lt (pwle.mpr le_self_add) (e ▸ p.2)⟩, H δ p hp e _ rfl, rfl⟩

/-- **The patterns of `enx` and of the lift divide the closed sets in the same way.** -/
theorem suc_same {S : Set (Iio α)} {S' : Set (Iio β)} (ne : S.Nonempty) :
    (∃ (D : Dn) (c : Fin D.1.1 → Iio α) (c' : Fin D.1.1 → Iio β), GoodN D ∧ CopyN D c ∧ CopyN D c' ∧ Set.range c = S ∧ Set.range c' = S') ↔
    ∃ (p : (lift suc.{u}).Pat) (x x' : ℕ → Ordinal.{u}), (lift suc).Copy p x ∧ (lift suc).Copy p x' ∧ rng ((lift suc).size p) x = Subtype.val '' S ∧ rng ((lift suc).size p) x' = Subtype.val '' S' := by
  constructor
  · rintro ⟨D, c, c', G, hc, hc', rfl, rfl⟩
    let b : Fin D.1.1 → Iio Wn.{u} := fun i => ⟨pn D i, pn_low D i⟩
    have hb : CopyN D b := expN_copy G fun i => pn_low D i
    have nb : (Set.range b).Nonempty := ⟨_, ⟨0, G.2.1⟩, rfl⟩
    obtain ⟨p, y, hy, ey⟩ := (suc_sets (Set.finite_range b) nb).mpr hb.2.1
    have im {δ : Ordinal.{u}} {d : Fin D.1.1 → Iio δ} (hd : CopyN D d) : ∃ x, (lift suc.{u}).Copy p x ∧ rng ((lift suc).size p) x = Subtype.val '' Set.range d := by
      obtain ⟨γ, g, hg, k⟩ := from_leastN G hd
      have inW : ∀ i < (lift suc.{u}).size p, y i ∈ Iio Wn := fun i hi => by
        obtain ⟨z, -, e⟩ := ey.subset ⟨i, hi, rfl⟩; rw [← e]; exact z.2
      refine ⟨ex g ∘ y, (((lift suc).emb_iff (isLowerSet_Iio _)).mp ((suc_emb g).mpr hg)) p y hy inW, Set.ext fun z => ?_⟩
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨_, ⟨j, rfl⟩, e⟩ := ey.subset ⟨i, hi, rfl⟩
        refine ⟨d j, ⟨j, rfl⟩, ?_⟩
        rw [Function.comp, ← e, ex_val]; exact (k j).symm
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        obtain ⟨i, hi, e⟩ := ey.symm.subset ⟨b j, ⟨j, rfl⟩, rfl⟩
        exact ⟨i, hi, by rw [Function.comp, e, ex_val]; exact k j⟩
    obtain ⟨x, h1, h2⟩ := im hc
    obtain ⟨x', h1', h2'⟩ := im hc'
    exact ⟨p, x, x', h1, h1', h2, h2'⟩
  · rintro ⟨p, x, x', hx, hx', e, e'⟩
    -- the least copy, as a set of points of ω^(ω·ω)
    let B : Set (Iio Wn.{u}) := {z | (z : Ordinal.{u}) ∈ rng ((lift suc).size p) ((lift suc).low p)}
    have eB : Subtype.val '' B = rng ((lift suc).size p) ((lift suc).low p) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨_, (lift suc).low_lt p i hi⟩, ⟨i, hi, rfl⟩, rfl⟩
    have fB : B.Finite := (rng_fin _ _).preimage Subtype.val_injective.injOn
    have nB : B.Nonempty := by
      obtain ⟨s, hs⟩ := ne
      obtain ⟨i, hi, -⟩ := e.symm.subset ⟨s, hs, rfl⟩
      exact ⟨⟨_, (lift suc).low_lt p i hi⟩, i, hi, rfl⟩
    have cB : ClN B := (suc_sets fB nB).mp ⟨p, _, (lift suc).low_copy p, eB.symm⟩
    obtain ⟨D, b, G, hb, sub, mn⟩ := exists_copyN fB (pw_pos _ : (0 : Ordinal.{u}) < Wn)
    have rb : Set.range b = B := Set.Subset.antisymm (mn B cB subset_rfl) sub
    have im {δ : Ordinal.{u}} {T : Set (Iio δ)} {x : ℕ → Ordinal.{u}} (hx : (lift suc.{u}).Copy p x) (e : rng ((lift suc).size p) x = Subtype.val '' T) :
        ∃ d : Fin D.1.1 → Iio δ, CopyN D d ∧ Set.range d = T := by
      obtain ⟨g, hg, k⟩ := (lift suc).embed hx
      obtain ⟨M, hM⟩ := Ordinal.bddAbove_of_small (s := Set.range fun z : Iio Wn.{u} => g z)
      let G' : Iio Wn.{u} → Iio (Order.succ M) := fun z => ⟨g z, Order.lt_succ_of_le (hM ⟨z, rfl⟩)⟩
      have hG : EmbN G' := (suc_emb G').mp (by
        obtain ⟨h, a, z, s⟩ := hg
        refine (lift_ex G').mpr ⟨h, a, fun o ho => ?_, fun y ε H => s y ε H⟩
        change g o = 0
        rw [ho]; exact z (pw_pos _))
      have cG := MainBenchEnx.embN_copy hG G hb
      -- the values lie in δ
      have val (j : Fin D.1.1) : ∃ t ∈ T, (t : Ordinal.{u}) = g (b j) := by
        obtain ⟨i, hi, q⟩ : (b j : Ordinal.{u}) ∈ rng ((lift suc).size p) ((lift suc).low p) := rb.subset ⟨j, rfl⟩
        obtain ⟨t, ht, q'⟩ := e.subset ⟨i, hi, rfl⟩
        exact ⟨t, ht, by rw [q', ← k i hi, q]⟩
      choose d d1 d2 using val
      refine ⟨d, ?_, Set.Subset.antisymm (by rintro _ ⟨j, rfl⟩; exact d1 j) fun t ht => ?_⟩
      · obtain ⟨z, ε, H, r⟩ := (MainBenchEnx.copyN_iff G _).mp cG
        refine (MainBenchEnx.copyN_iff G _).mpr ⟨(d2 _).trans z, ε, fun i hi => ?_, r⟩
        rw [d2, d2]; exact H i hi
      · obtain ⟨i, hi, q⟩ := e.symm.subset ⟨t, ht, rfl⟩
        obtain ⟨j, hj⟩ := rb.symm.subset (show (⟨_, (lift suc).low_lt p i hi⟩ : Iio Wn.{u}) ∈ B from ⟨i, hi, rfl⟩)
        refine ⟨j, Subtype.ext ?_⟩
        rw [d2, hj, ← q]; exact k i hi
    obtain ⟨c, h1, h2⟩ := im hx e
    obtain ⟨c', h1', h2'⟩ := im hx' e'
    exact ⟨D, c, c', G, h1, h1', h2, h2'⟩

#print axioms ord_emb
#print axioms ord_sets
#print axioms suc_emb
#print axioms suc_sets
#print axioms suc_same

end LogicUnity.CrossRepo.MainBenchElf
