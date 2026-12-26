import LogicUnity.CrossRepo.RoadFoothillBaseRestSwap
import LogicUnity.CrossRepo.RoadFoothillBaseChain

/-!
# Rule N: a power reaches a point as soon as all finite sets below it have a covering

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.
Rule N is `p (x, y) = y + lN x` (`RoadFoothillBaseRest`).

* `reach_of_cover`: let `ζ > ε₀` be a limit and let `ω ^ ζ` reach all points before `u`. If each finite set of names up to a point `γ < u` has a map
  `F β κ` below `ω ^ ζ` that keeps in one direction what its powers reach, then `ω ^ ζ` reaches `u`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Rest

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Free
open RoadFoothillsPlaceMod (All eps_ne)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)
open Lower (low_ok bound least_cov)

variable {R : O → O → Prop}

theorem F_high {ζ b₀ : O} {B₀ B Q N A : Set O} {β κ : O → O} (D : Dt ζ b₀ B₀ B Q N) (g : Gd ζ b₀ B₀ B Q β κ) {y : O} (hy : Jt A b₀ B₀ B Q N y)
    (l : ω ^ ζ ≤ y) : ω ^ b₀ < F ζ β κ y := by
  cases hy with
  | low y a hy => exact absurd l (not_le.2 (hy.trans (pow_lt D.bz)))
  | val b r hb hr hy => rw [F_val (D.zB b hb) hy]; exact (low_lt g hb).trans_le le_self_add
  | cod b r hb hr hy => rw [F_cod (D.zB b (D.BB hb)) hy]; exact (low_lt g (D.BB hb)).trans (cod_ge _ _)

theorem F_below {ζ b₀ : O} {B₀ B Q N A : Set O} {β κ : O → O} (D : Dt ζ b₀ B₀ B Q N) (g : Gd ζ b₀ B₀ B Q β κ) (hβ : ∀ b ∈ B, β b < ζ) {y : O}
    (hy : Jt A b₀ B₀ B Q N y) : F ζ β κ y < ω ^ ζ := by
  cases hy with
  | low y a hy => rw [F_low (hy.trans (pow_lt D.bz))]; exact hy.trans (pow_lt D.bz)
  | val b r hb hr hy =>
    rw [F_val (D.zB b hb) hy]; exact (val_nx' (rem_bd D g hr.1 hb hy)).trans_le (pow_mono (Order.add_one_le_of_lt (hβ b hb)))
  | cod b r hb hr hy =>
    rw [F_cod (D.zB b (D.BB hb)) hy]; exact (cod_nx (rem_bd' D g hr.1 hb hy)).trans_le (pow_mono (Order.add_one_le_of_lt (hβ b (D.BB hb))))

/-- A power that is not next to a used block. -/
def Gen (B₀ B : Set O) (p : O) : Prop := ∃ a, a ∈ B ∧ (¬ ∃ a', a' ∈ B₀ ∧ a = a' + 1) ∧ p = ω ^ a

set_option maxHeartbeats 1000000 in
/-- **Coverings are enough.** -/
theorem reach_of_cover (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {ζ u : O} (hζ : ε₀ < ζ) (lim : ∀ a < ζ, a + 1 < ζ) (lu : ω ^ ζ < u)
    (first : ∀ x, ω ^ ζ ≤ x → x < u → R (ω ^ ζ) x)
    (H : ∀ γ, ω ^ ζ ≤ γ → γ < u → ∀ (b₀ : O) (B₀ B Q N A : Set O), Dt ζ b₀ B₀ B Q N → A.Finite → ζ ∈ B₀ → (∀ b ∈ B₀, ω ^ b ≤ γ) →
      (∀ b ∈ B, b ∈ B₀ ∨ ∃ a, a ∈ B₀ ∧ b = a + 1) →
      Jt A b₀ B₀ B Q N γ → ∃ β κ, Gd ζ b₀ B₀ B Q β κ ∧ (∀ b ∈ B, β b < ζ) ∧
        ∀ a ∈ B, (¬ ∃ a', a' ∈ B₀ ∧ a = a' + 1) → ∀ y, Jt A b₀ B₀ B Q N y → ω ^ a < y → y ≤ γ → R (ω ^ a) y → R (ω ^ β a) (F ζ β κ y)) :
    R (ω ^ ζ) u := by
  classical
  refine (h _ _).2 ⟨lu.le, fun T _ Z hZ => ?_⟩
  let E : Set O := insert (ω ^ ζ) (Set.range Z)
  have fE : E.Finite := (Set.finite_range Z).insert _
  obtain ⟨γ, γE, hγ⟩ := Set.exists_max_image E id fE ⟨_, .inl rfl⟩
  have hγ : ∀ x ∈ E, x ≤ γ := hγ
  have γu : γ < u := by
    rcases γE with rfl | ⟨i, rfl⟩
    exacts [lu, hZ i]
  have ζγ : ω ^ ζ ≤ γ := hγ _ (.inl rfl)
  have kγ := first γ ζγ γu
  have o0 : ∀ a : O, (0 : O) < ω ^ a := fun a => opow_pos _ omega0_pos
  have ζ0 : (0 : O) < ζ := zero_le.trans_lt hζ
  -- the names
  have nm : ∀ x : O, ∃ s, s ≤ x ∧ (x ≠ 0 → (s < ω ^ log ω x ∧ x = ω ^ log ω x + s) ∨ (s < ω ^ (log ω x + 1) ∧ x = ω ^ log ω x * 2 + s)) := fun x => by
    by_cases x0 : x = 0
    · exact ⟨0, zero_le, fun q => absurd x0 q⟩
    · obtain ⟨e, rfl, ⟨s, hs, e⟩ | ⟨s, hs, e⟩⟩ := dec2 x0
      · exact ⟨s, le_add_self.trans e.ge, fun _ => .inl ⟨hs, e⟩⟩
      · exact ⟨s, le_add_self.trans e.ge, fun _ => .inr ⟨hs, e⟩⟩
  choose lb lb1 lb2 using nm
  let Q₁ : Set O := (fun x => mu (lb x)) '' E
  have fQ₁ : Q₁.Finite := fE.image _
  let N₀ : Set O := insert 1 {n | n ∈ (fun x => lb x % ε₀) '' E ∧ n ≠ 0}
  have fN₀ : N₀.Finite := ((fE.image _).subset fun x hx => hx.1).insert _
  have ε1 : (1 : O) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon 0)
  obtain ⟨N, N1, N2, N3⟩ := Pins.pins fN₀.toFinset (fun n hn => by
    rcases fN₀.mem_toFinset.1 hn with rfl | ⟨⟨x, -, rfl⟩, n0⟩
    · exact ⟨zero_lt_one, ε1⟩
    · exact ⟨pos_iff_ne_zero.2 n0, rest_lt _⟩)
  let B₀ : Set O := insert ζ (log ω '' {x | (x ∈ E ∨ x ∈ Q₁) ∧ ω ^ ζ ≤ x})
  have f0 : B₀.Finite := (((fE.union fQ₁).subset fun x hx => hx.1).image _).insert _
  have zl : ∀ {x : O}, ω ^ ζ ≤ x → ζ ≤ log ω x := fun {x} l => (opow_le_iff_le_log one_lt_omega0 ((o0 ζ).trans_le l).ne').1 l
  have z0B : ∀ b ∈ B₀, ζ ≤ b := by
    rintro b (rfl | ⟨x, ⟨-, l⟩, rfl⟩)
    exacts [le_rfl, zl l]
  have Q₁γ : ∀ m ∈ Q₁, m ≤ γ := by
    rintro m ⟨x, hx, rfl⟩; exact ((mu_le _).trans (lb1 x)).trans (hγ x hx)
  have B₀γ : ∀ b ∈ B₀, ω ^ b ≤ γ := by
    rintro b (rfl | ⟨x, ⟨hx, l⟩, rfl⟩)
    · exact ζγ
    · exact (opow_log_le_self ω ((o0 ζ).trans_le l).ne').trans (hx.elim (hγ x) (Q₁γ x))
  -- the parameter
  obtain ⟨m, -, m2, m3⟩ := low_ok h kγ fE 0 (o0 ζ)
  have fS : (insert m {x | (x ∈ E ∨ x ∈ Q₁) ∧ x < ω ^ ζ}).Finite := ((fE.union fQ₁).subset fun x hx => hx.1).insert _
  obtain ⟨b₀, b1, b2, b3⟩ := bound fS (fun x => log ω x + 1) (fun x hx => by
    have xz : x < ω ^ ζ := by rcases hx with rfl | hx; exacts [m2, hx.2]
    refine lim _ ?_
    by_cases x0 : x = 0
    · subst x0; rw [log_zero_right]; exact ζ0
    · exact (lt_opow_iff_log_lt one_lt_omega0 x0).1 xz) ε₀ hζ
  have b4 : ∀ x ∈ insert m {x | (x ∈ E ∨ x ∈ Q₁) ∧ x < ω ^ ζ}, x < ω ^ b₀ := fun x hx => (lt_next x).trans_le (pow_mono (b3 x hx))
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt b2
  let B : Set O := B₀ ∪ (fun b => b + 1) '' B₀
  let Q : Set O := insert 0 (insert (ω ^ b₀) Q₁)
  let A : Set O := {x | x ∈ E ∧ x < ω ^ ζ}
  have fA : A.Finite := fE.subset fun x hx => hx.1
  have D : Dt ζ b₀ B₀ B Q N :=
    { eb := b1
      bz := b2
      fB := f0.union (f0.image _)
      fQ := (fQ₁.insert _).insert _
      fN := N.finite_toSet
      zB := by
        rintro b (hb | ⟨b, hb, rfl⟩)
        exacts [z0B b hb, (z0B b hb).trans (lt_add_one b).le]
      BB := Set.subset_union_left
      su := fun b hb => .inr ⟨b, hb, rfl⟩
      q0 := .inl rfl
      qb := .inr (.inl rfl)
      qm := by
        rintro m (rfl | rfl | ⟨x, -, rfl⟩)
        exacts [by simp, mult_pow b1, mu_mod _]
      ql := by
        rintro m (rfl | rfl | hm) l
        exacts [absurd (o0 ζ) (not_lt.2 l), absurd z0 (not_lt.2 l), .inr ⟨m, ⟨.inr hm, l⟩, rfl⟩]
      qz := by
        rintro m (rfl | rfl | hm) l
        exacts [zero_le, le_rfl, (b4 m (.inr ⟨.inr hm, l⟩)).le]
      n1 := by exact_mod_cast N1 (fN₀.mem_toFinset.2 (.inl rfl))
      nn := fun n hn => N2 n (by exact_mod_cast hn)
      np := fun n hn => N3 n (by exact_mod_cast hn) }
  have EJ : ∀ x ∈ E, Jt A b₀ B₀ B Q N x := fun x hx => by
    rcases lt_or_ge x (ω ^ ζ) with l | l
    · exact .low x ⟨hx, l⟩ (b4 x (.inr ⟨.inl hx, l⟩))
    · have hb : log ω x ∈ B₀ := .inr ⟨x, ⟨.inl hx, l⟩, rfl⟩
      have hr : Rs Q N (lb x) := by
        refine ⟨.inr (.inr ⟨x, hx, rfl⟩), ?_⟩
        by_cases q : lb x % ε₀ = 0
        · exact .inl q
        · exact .inr (by exact_mod_cast N1 (fN₀.mem_toFinset.2 (.inr ⟨⟨x, hx, rfl⟩, q⟩)))
      rcases lb2 x ((o0 ζ).trans_le l).ne' with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2]; exact .val _ _ (.inl hb) hr s1
      · rw [s2]; exact .cod _ _ hb hr s1
  obtain ⟨β, κ, g₀, βζ, cv⟩ := H γ ζγ γu b₀ B₀ B Q N A D fA (.inl rfl) B₀γ
    (fun b hb => hb.imp_right fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩) (EJ γ γE)
  let I : Set O := {x | Jt A b₀ B₀ B Q N x ∧ x ≤ γ}
  have fI : I.Finite := (Jt_fin fA f0 D.fB D.fQ D.fN).subset fun x hx => hx.1
  have hlt : ∀ x ∈ I, F ζ β κ x < ω ^ ζ := fun x hx => F_below D g₀ βζ hx.1
  -- the points that are no such powers
  have fr : ∀ β κ, Gd ζ b₀ B₀ B Q β κ → (∀ x ∈ I, F ζ β κ x ≤ γ) → ∀ p ∈ I, ¬ Gen B₀ B p → ∀ y ∈ I, (R p y ↔ R (F ζ β κ p) (F ζ β κ y)) := fun β κ g hle p hp gp y hy => by
    rcases lt_or_ge p (ω ^ ζ) with l | l
    · rw [F_low l]
      rcases lt_or_ge y (ω ^ ζ) with l' | l'
      · rw [F_low l']
      · have pE : p ∈ E := by
          rcases hp.1 with ⟨_, a, _⟩ | ⟨b, r, hb, _, _⟩ | ⟨b, r, hb, _, _⟩
          · exact a.1
          · exact absurd l (not_lt.2 ((pow_mono (D.zB b hb)).trans le_self_add))
          · exact absurd l (not_lt.2 ((pow_mono (D.zB b (D.BB hb))).trans (cod_ge _ _).le))
        exact (m3 p pE l).2 _ _ l' hy.2 ((b4 m (.inl rfl)).trans (F_high D g hy.1 l')) (hle y hy)
    · refine F_free h D g hp.1.pnt hy.1.pnt l fun b hb e => ?_
      by_contra c
      exact gp ⟨b, hb, fun ⟨a, ha, q⟩ => c ⟨a, ha, q⟩, e⟩
  have hle : ∀ x ∈ I, F ζ β κ x ≤ γ := fun x hx => (hlt x hx).le.trans ζγ
  have Fp : ∀ β κ, Gd ζ b₀ B₀ B Q β κ → ∀ b ∈ B, F ζ β κ (ω ^ b) = ω ^ β b := fun β κ g b hb => by
    have := F_val (β := β) (κ := κ) (D.zB b hb) (o0 b)
    have k0 : rem κ 0 = 0 := (rem_zero D g (by simp [mu]; exact D.q0)).1 rfl
    rwa [add_zero, k0, add_zero] at this
  have cov : ∀ x ∈ I, ∀ y ∈ I, R x y → R (F ζ β κ x) (F ζ β κ y) := fun x hx y hy k => by
    by_cases gx : Gen B₀ B x
    · obtain ⟨a, ha, na, rfl⟩ := gx
      rcases (le h k).eq_or_lt with e | l
      · rw [← e]; exact refl h _
      · rw [Fp β κ g₀ a ha]; exact cv a ha na y hy.1 l hy.2 k
    · exact (fr β κ g₀ hle x hx gx y hy).1 k
  let 𝓕 : Set (O → O) := {f | ∃ β κ, f = F ζ β κ ∧ Gd ζ b₀ B₀ B Q β κ ∧ ∀ x ∈ I, f x ≤ γ}
  obtain ⟨f, ⟨β', κ', rfl, g, -⟩, g3, g4⟩ := least_cov (R := R) (O := Set.univ) (fun x _ => refl h x) (fun _ _ => le h) (fun _ _ _ => trans h)
    (fun _ _ k y _ => h.mid k) fI (Set.subset_univ _) (Gen B₀ B) 𝓕 (fun _ _ _ _ => trivial)
    (by rintro f ⟨β, κ, rfl, g, -⟩ x hx y hy l; exact F_lt D g hx.1.pnt hy.1.pnt l)
    (by rintro f ⟨β, κ, rfl, g, hf⟩ p hp np y hy; exact fr β κ g hf p hp np y hy)
    (by
      rintro f ⟨β, κ, rfl, g, hf⟩ cov p hp u hu ⟨q, qB, nq, rfl⟩ pu first nu k
      obtain ⟨β', κ', g', e1, e2, e3, e4⟩ := swap h D g fA qB
        (fun x y hx hy xu yu => cov x ⟨hx, xu.le.trans hu.2⟩ y ⟨hy, yu.le.trans hu.2⟩) hu.1 pu (fun x hx l l' => first x ⟨hx, l'.le.trans hu.2⟩ l l') nu k
      refine ⟨_, ⟨β', κ', rfl, g', fun x hx => (e1 x hx.1).trans (hf x hx)⟩, fun x hx => e1 x hx.1, e2, ?_, ?_⟩
      · rintro x hx ⟨a, ha, na, rfl⟩ l
        exact e3 a ha na (l.imp_left (opow_lt_opow_iff_right one_lt_omega0).1)
      · rintro x hx ⟨a, ha, na, rfl⟩ l b hb l1 l2 kb
        exact e4 a ha ((opow_le_opow_iff_right one_lt_omega0).1 l) b hb.1 l1 l2 kb)
    _ ⟨β, κ, rfl, g₀, hle⟩ cov
  have m : ∀ i, Z i ∈ I := fun i => ⟨EJ _ (.inr ⟨i, rfl⟩), hγ _ (.inr ⟨i, rfl⟩)⟩
  exact ⟨fun i => F ζ β' κ' (Z i), ⟨fun i j => (F_iff D g (m i).1.pnt (m j).1.pnt).1, fun i j k => F_P D g (m i).1.pnt (m j).1.pnt (m k).1.pnt,
    fun i j => g4 _ (m i) _ (m j)⟩, fun i => (g3 _ (m i)).trans_lt (hlt _ (m i)), fun i l => F_low l⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Rest
