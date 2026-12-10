import LogicUnity.Lanes.AstraA3.Domination

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators

namespace Domination

def SmallOp (g : Op) := ∃ (n : ℕ) (b : O), Small b ∧ Rel b g (G n)
def SmallTrans (T : Transformer) := ∃ (n : ℕ) (b : O), Small b ∧ Over b T (B n)

theorem SmallOp.apply {g : Op} (h : SmallOp g) {s : O} (hs : Small s) : Small (g s) := by
  obtain ⟨n,b,hb,hr⟩ := h
  exact ((hs.max hb).apply_G n).down (hr (le_max_left ..) (le_max_right ..))

theorem small_base : SmallOp (action 0) :=
  ⟨0,0,sm_zero,fun _ _ hxy _ => (base_rel 0 hxy zero_le).trans (raises_B 0 _ (calibrates 0).expansive _).le⟩

theorem small_delta : SmallTrans Delta := ⟨0,0,sm_zero,B_over 0⟩

theorem small_hier {g : Op} (hg : SmallOp g) {k : O} (hk : Small k) :
    SmallOp (Hier g (ω^k)) := by
  obtain ⟨n,b,hb,hr⟩ := hg
  refine ⟨n+1,max b k,hb.max hk,?_⟩
  intro x y hxy hy
  have hby := (le_max_left b k).trans hy
  have hky := (le_max_right b k).trans hy
  have rel := (rel_hier hr (G_exp n) (ω^k)) hxy hby
  have idx := Hier_idx_mono (G_exp n) y (opow_le_opow_right omega0_pos hky)
  exact (rel.trans idx).trans (((strict_B (G_exp n) y).monotone (Nat.zero_le n)).trans (second_le n y))

theorem small_copy {T : Transformer} (ht : SmallTrans T) {k : O} (hk : Small k) :
    SmallTrans (fun g s => it T (ω^(k+ω^s)) g s) := by
  obtain ⟨n,b,hb,hr⟩ := ht
  refine ⟨n+1,max b (k+1),hb.max (hk.add sm_one),?_⟩
  intro c g h hc r he x y hxy hcy
  have hbc := (le_max_left b (k+1)).trans hc
  have hky := (le_max_right b (k+1)).trans (hc.trans hcy)
  have hp : k < ω^y := ((lt_add_one k).trans_le hky).trans_le (right_le_opow y one_lt_omega0)
  have hsum : k+ω^x ≤ ω^y :=
    (add_le_add_right (opow_le_opow_right omega0_pos hxy) k).trans_eq (add_of_omega0_opow_le hp le_rfl)
  exact ((rel_it hr (raises_B n) hbc r he _) hxy hcy).trans
    ((it_strict (raises_B n) he y).monotone (opow_le_opow_right omega0_pos hsum))

theorem small_act {T : Transformer} (ht : SmallTrans T) {v : O} (hv : Small v) {g : Op} (hg : SmallOp g) :
    SmallOp (it T (ω^v) g) := by
  obtain ⟨n,b,hb,hr⟩ := ht
  obtain ⟨m,c,hc,hr'⟩ := hg
  let k := max n m
  let q := max (max b c) (v+1)
  have bn : b ≤ q := (le_max_left b c).trans (le_max_left ..)
  have cn : c ≤ q := (le_max_right b c).trans (le_max_left ..)
  have vn : v+1 ≤ q := le_max_right ..
  have nk : n ≤ k := le_max_left ..
  have mk : m ≤ k := le_max_right ..
  have rel : Rel q g (G k) := fun _ _ h1 h2 => (hr' h1 (cn.trans h2)).trans (G_level mk _)
  have comparison : Over b T (B k) := by
    intro floor g h hfloor r he x y hxy hy
    exact (hr hfloor r he hxy hy).trans ((strict_B he _).monotone nk)
  refine ⟨k+1,q,(hb.max hc).max (hv.add sm_one),?_⟩
  intro x y hxy hqy
  have z := rel_it comparison (raises_B k) bn rel (G_exp k) (ω^v) hxy hqy
  have one : it (B k) 1 (action 0) = G k := iter_one ..
  rw [← one,iter_add (raises_B k) (calibrates 0).expansive] at z
  have hp : ω^v < ω^(v+1) := (isNormal_opow one_lt_omega0).strictMono (lt_add_one v)
  have h1 : 1 < ω^(v+1) := one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one v).ne_bot⟩
  have idx := ((isPrincipal_add_omega0_opow _) h1 hp).le.trans
    (opow_le_opow_right omega0_pos ((vn.trans hqy).trans (right_le_opow y one_lt_omega0)))
  exact z.trans ((it_strict (raises_B k) (calibrates 0).expansive y).monotone idx)

theorem bounds (t : Term z) : Small t.eval.val ∧ SmallOp t.eval.op ∧ SmallTrans t.eval.stem := by
  induction t with
  | nil => exact ⟨sm_zero,small_base,small_delta⟩
  | node i k hi hk => exact ⟨hi.1.add hk.1.pow,small_hier hi.2.1 hk.1,hi.2.2⟩
  | unit i l hi hl => exact ⟨hl.2.1.apply hi.1,hi.2⟩
  | mark l b hl hb => exact ⟨sm_zero,small_act hb.2.2 hb.1 hl.2.1,small_delta⟩
  | copy b hb => exact ⟨sm_zero,small_base,small_copy hb.2.2 hb.1⟩

end Domination

theorem Term.below_candidate (t : Roots) : t.eval.val < candidate :=
  (Domination.small_iff _).1 (Domination.bounds t).1

/-- M and E stay inside the typed grammar, so its range is an initial segment.
The proof descends to a smaller approximant whose rank is still high enough. -/
theorem Term.realize_below (t : Roots) (a : O) (ha : a ≤ t.eval.val) :
    ∃ u : Roots, u.eval.val = a := by
  suffices H : ∀ v : O, ∀ n : ℕ, ∀ x : Roots, x.eval.val = v → x.delay 0 = n → a ≤ v →
      ∃ u : Roots, u.eval.val = a from H _ _ t rfl rfl ha
  have hp : Term.Plain .roots := by simp [Plain]
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ihv =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hv hd hav
      rcases hav.lt_or_eq with alt | rfl
      · rcases classify .nil x with rfl | ⟨i,rfl⟩ | ⟨u,h⟩ | ⟨f,h⟩
        · change (0 : O) = v at hv; exact (not_lt_bot (hv ▸ alt)).elim
        · rw [node_leaf_val] at hv
          exact ihv _ (hv ▸ lt_add_one _) _ i rfl rfl (Order.lt_add_one_iff.1 (hv ▸ alt))
        · have eq := h.agree.1 hp
          have hd' := h.decreases; change u.delay 0+1 = x.delay 0 at hd'
          exact ihn _ (by omega) u (eq.symm.trans hv) rfl alt.le
        · have conv := h.converges.1 hp
          obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 ((conv.2.trans hv).symm ▸ alt)
          exact ihv _ (hv ▸ conv.1 (m+1)) _ _ rfl rfl hm.le
      · exact ⟨x,hv⟩

/-- Exactly the ordinals strictly below the rank of Q′. -/
theorem local_raw_range (a : O) : (∃ t : Roots, HasRankRaw t.rows a) ↔ a < candidate := by
  refine ⟨fun ⟨t,h⟩ => ((t.rank_iff a).1 h) ▸ t.below_candidate,?_⟩
  intro h
  obtain ⟨d,hd⟩ := Ordinal.lt_iSup_iff.1 h
  have eq : (flatTerm d).eval.val = predicted d :=
    hasRankRaw_unique (flatTerm d).rank (flat_rows d ▸ raw_flat d)
  obtain ⟨u,hu⟩ := (flatTerm d).realize_below a (eq ▸ hd.le)
  exact ⟨u,hu ▸ u.rank⟩

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.Domination.bounds
#print axioms LogicUnity.Lanes.AstraA3.local_raw_range
