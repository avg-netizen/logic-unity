import LogicUnity.CrossRepo.RealizeQiSource

/-!
# The gaps that force an action off the critical orbit

Keep track of what the row compiler does on the whole orbit, including
the points it was never asked to move. Repeating the same insertion uₚ
opens a whole interval at once.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} {j : E.A}
  {xs pre : Row} {p q i l : ℕ} {a : E.A}

local notation "κ" => kappa E j

def Hit (E : EmbeddingAlgebra α) (j a : E.A) (i : ℕ) :=
  E.act a (kappa E j i) ∈ Set.range (kappa E j)

def Visible (pre : Row) (p i : ℕ) := p ≤ i ∨ i ∈ pre ∨ ∀ x ∈ pre, i < x

/-- The final disjunction tracks the last old pin, or the moving
critical point if we have not processed any pins yet. -/
structure Tracks (E : EmbeddingAlgebra α) (j a : E.A) (l p : ℕ) (pre : Row) : Prop where
  positive : 0 < l
  below : ∀ x ∈ pre, x < p
  hit : ∀ i, Hit E j a i ↔ Visible pre p i
  tail : ∀ i, p ≤ i → E.act a (kappa E j i) = kappa E j (i+l)
  boundary : (pre = [] ∧ E.crit a = kappa E j p) ∨
    ∃ x ∈ pre, E.act a (kappa E j x) = kappa E j (p+l-1)

theorem before {z : α} : E.act (uWord E j p) z ∈ Set.range κ ↔ z ∈ Set.range κ := by
  constructor
  · rintro ⟨i,e⟩
    rcases lt_trichotomy i p with m|rfl|m
    · refine ⟨i,(E.act_strictMono (uWord E j p)).injective ?_⟩
      rw [orbit_shift,if_pos m,e]
    · have c : E.crit (uWord E j i) = E.act (uWord E j i) z := (crit_uWord E j i).trans e
      rcases lt_or_ge z (E.crit (uWord E j i)) with l|l
      · exact (l.ne (c.trans (E.crit_fix _ _ l)).symm).elim
      exact ((E.crit_lt _).trans_le ((E.act_strictMono _).monotone l) |>.ne c).elim
    · refine ⟨i-1,(E.act_strictMono (uWord E j p)).injective ?_⟩
      rw [orbit_shift,if_neg (by omega : ¬i-1 < p),Nat.sub_add_cancel (by omega),e]
  · rintro ⟨n,rfl⟩
    exact ⟨_,(orbit_shift j p n).symm⟩

theorem off {z : α} {n : ℕ} (b : κ n < z) (c : z < κ (n+1)) : z ∉ Set.range κ := by
  rintro ⟨i,rfl⟩
  have h := (kappa_strictMono E j).lt_iff_lt.mp b
  have g := (kappa_strictMono E j).lt_iff_lt.mp c
  omega

namespace Tracks

theorem start (C : ComposeLaws E) (j : E.A) (z : 0 < l) :
    Tracks E j (eval C j (power (l-1))) l 0 [] := by
  rw [eval_power]
  refine ⟨z,by simp,fun i => ?_,fun i _ => ?_,.inl ⟨rfl,C.power_crit _ _⟩⟩
  · exact iff_of_true ⟨_,(C.power_on_kappa j _ _).symm⟩ (.inl (Nat.zero_le _))
  rw [C.power_on_kappa,show i+(l-1)+1 = i+l by omega]

theorem advance (h : Tracks E j a l q pre) (b : ∀ x ∈ pre, x < p) (u : p ≤ q) :
    Tracks E j (E.app (uWord E j p) a) l (q+1) pre := by
  have z := h.positive
  have tail (i : ℕ) (t : q+1 ≤ i) : E.act (E.app (uWord E j p) a) (κ i) = κ (i+l) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have e : E.act (uWord E j p) (κ n) = κ (n+1) := by rw [orbit_shift,if_neg (by omega)]
    rw [←e,E.act_app,h.tail _ (by omega),orbit_shift,if_neg (by omega)]
    congr 1
    omega
  have prior (i) (t : i < p) :
      E.act (E.app (uWord E j p) a) (κ i) = E.act (uWord E j p) (E.act a (κ i)) := by
    rw [←E.act_app,orbit_shift,if_pos t]
  have low (i) (t : i < p) : Hit E j (E.app (uWord E j p) a) i ↔ Visible pre (q+1) i := by
    rw [Hit,prior _ t,before]
    exact (h.hit i).trans (by simp [Visible,show ¬q ≤ i by omega,show ¬q+1 ≤ i by omega])
  refine ⟨z,fun x hx => (b _ hx).trans_le (by omega),?_,tail,?_⟩
  · intro i
    rcases lt_or_ge i p with t|t
    · exact low _ t
    rcases le_or_gt (q+1) i with m|m
    · exact iff_of_true ⟨_,(tail i m).symm⟩ (.inl m)
    rcases h.boundary with ⟨rfl,e⟩|⟨x,hx,e⟩
    · have c : E.crit (E.app (uWord E j p) a) = κ (q+1) := by
        rw [E.crit_app,e,orbit_shift,if_neg u.not_gt]
      exact iff_of_true ⟨i,(E.crit_fix _ _ (by rw [c]; exact kappa_strictMono E j m)).symm⟩
        (.inr (.inr (by simp)))
    · have v := (b x hx).trans_le t
      have w := E.act_strictMono (E.app (uWord E j p) a) (kappa_strictMono E j v)
      rw [prior x (b x hx),e,orbit_shift,if_neg (by omega : ¬q+l-1 < p),
        Nat.sub_add_cancel (by omega)] at w
      have w' := E.act_strictMono (E.app (uWord E j p) a) (kappa_strictMono E j m)
      rw [tail _ le_rfl,show q+1+l = q+l+1 by omega] at w'
      refine iff_of_false (off w w') ?_
      rintro (g|g|g)
      · exact m.not_ge g
      · exact t.not_gt (b _ g)
      · exact v.not_gt (g x hx)
  · rcases h.boundary with ⟨rfl,e⟩|⟨x,hx,e⟩
    · exact .inl ⟨rfl,by rw [E.crit_app,e,orbit_shift,if_neg u.not_gt]⟩
    · refine .inr ⟨x,hx,?_⟩
      rw [prior x (b x hx),e,orbit_shift,if_neg (by omega : ¬q+l-1 < p)]
      congr 1
      omega

end Tracks

end LogicUnity.CrossRepo.RealizeOrbitRows

#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.before
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.off
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.Tracks.start
#print axioms LogicUnity.CrossRepo.RealizeOrbitRows.Tracks.advance
