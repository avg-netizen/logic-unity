import RoadWeakBaseClrMin

/-!
# WEAK BASE: the copy with given seeds, in every model of RCA₀

Let D be a closed pattern, e the list of its seed places (`SdL D m e`), and t an increasing m-tuple of elements of a linear order (D', L).

* **`seed_least`**: among the copies of D along (D', L) with the seeds t, in this order, there is a least one. No well-order is needed, since the seeds are given. This is more than `closed_of_ax`, which gives some copy with these seeds.
* `can_seed`: in the canonical copy along ω the seed place number i has the seed i.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- c is a copy of D with the seeds t at the places e. -/
def SdC (D' L : Set 𝔐.N) (D m e t c : 𝔐.N) : Prop := CopD D' L D c ∧ ∀ i, i < m → SeedAt (ent t i) (ent c (ent e i))

theorem can_seed {D x m e : 𝔐.N} (A : AxD D) (hx : Can D x) (he : SdL D m e) : ∀ i, i < m → SeedAt i (ent x (ent e i)) := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := names_lin l
  have pl (i) (hi : i < m) : ent e i < fst D ∧ Sdp (datR D) (ent e i) := (he.iff _).mp ⟨i, hi, rfl⟩
  refine strongF (P := fun i => i < m → SeedAt i (ent x (ent e i))) (by bdd [Fn0.seedAt, Fn0.ent]) fun i ih hi => ?_
  obtain ⟨p1, p2⟩ := pl i hi
  obtain ⟨s, -, hs⟩ := hx.1.seed l p1 p2 (A.2.one _ p1)
  rcases lt_trichotomy i s with c | rfl | c
  · -- i is a seed too, at an earlier place
    obtain ⟨q, hq, h⟩ := hx.2.1 _ p1 s hs.lt hs i c
    obtain ⟨j, hj, e'⟩ := (he.iff q).mpr ⟨hq, hx.1.sdp hq h (A.2.one q hq)⟩
    have lt : q < ent e i := (hx.1.1.lt_iff o hq p1).mp ((seedAt_lt h hs).mpr (nlt.mpr c))
    have ji : j < i := (he.1.lt_iff l hj hi).mp (nlt.mpr (e' ▸ lt))
    have := ih j ji hj; rw [e'] at this
    exact absurd ji ((this.uniq h) ▸ RCA0.irrefl _)
  · exact hs
  · have hs' := ih s c (c.trans hi)
    have := (he.1.lt_iff l (c.trans hi) hi).mpr c
    have := (hx.1.1.lt_iff o (pl s (c.trans hi)).1 p1).mpr (nlt.mp this)
    exact absurd (nlt.mp ((seedAt_lt hs' hs).mp this)) (RCA0.irrefl _)

/-- **For given seeds there is a least copy with these seeds**, along every linear order. -/
theorem seed_least {D' L : Set 𝔐.N} (l : Lin D' L) {D m e t : 𝔐.N} (A : AxD D) (he : SdL D m e) (T : Tup D' L m t) :
    ∃ c, SdC D' L D m e t c ∧ ∀ c', SdC D' L D m e t c' → ∀ p, p < fst D → ¬ Less (NmL L) (ent c' p) (ent c p) := by
  have l₀ := nlt_lin (𝔐 := 𝔐)
  obtain ⟨x, hx⟩ := can_ex A
  have hP := copD_closed l₀ A hx.1
  have xl := hx.1.1.len
  have cs := can_seed A hx he
  -- a seed s of x is below m and stands at the place e s
  have at' {p s : 𝔐.N} (hp : p < fst D) (h : SeedAt s (ent x p)) : s < m ∧ ent e s = p := by
    obtain ⟨j, hj, e'⟩ := (he.iff p).mpr ⟨hp, hx.1.sdp hp h (A.2.one p hp)⟩
    have := cs j hj; rw [e'] at this
    obtain rfl := this.uniq h
    exact ⟨hj, e'⟩
  obtain ⟨z, hz, R⟩ := ren_copy l₀ l hP (S := EnR t m) (M := fun i j => i = j) (by unfold EnR; bdd [Fn0.ent]) (by bdd) (enR_PI l T) (fun i i' j j' a b => by subst a; subst b; exact ⟨Iff.rfl, Iff.rfl⟩) (fun j j' i i' a b => by subst a; subst b; exact ⟨Iff.rfl, Iff.rfl⟩)
    (fun p s hp h => ⟨_, (at' (xl ▸ hp) h).1, rfl⟩) (by rintro s x ⟨h, rfl⟩; exact T.dom s h) fun p j _ _ => ⟨j, rfl⟩
  have hc : CopD D' L D z := (copD_iff hx.1).mpr hz
  have pl (i) (hi : i < m) : ent e i < fst D := ((he.iff _).mp ⟨i, hi, rfl⟩).1
  refine ⟨z, ⟨hc, fun i hi => ?_⟩, fun c' ⟨h1, h2⟩ p hp => ?_⟩
  · obtain ⟨s', h, -, e'⟩ := (R _ (xl.symm ▸ pl i hi)).seed (cs i hi); exact e' ▸ h
  · refine ren_le (S := EnR t m) (M := fun i j => i = j) (S' := SR x c') (M' := MR x c') ?_ ?_ (R p (xl.symm ▸ hp)) (copy_ren l₀ l hP ((copD_iff hx.1).mp h1) p (xl.symm ▸ hp))
    · rintro s u v ⟨hs, rfl⟩ ⟨q, hq, b, b'⟩
      obtain ⟨-, e'⟩ := at' (xl ▸ hq) b
      have := h2 s hs; rw [e'] at this
      rw [this.uniq b']; exact l.irr _ (b'.uniq this ▸ T.dom s hs)
    · rintro j u v rfl ⟨q, hq, b, b'⟩
      exact low_mark l A hx h1 j q (xl ▸ hq) b v b'.lt b'

end LogicUnity.CrossRepo.WeakBase.Clr

#print axioms LogicUnity.CrossRepo.WeakBase.Clr.seed_least
