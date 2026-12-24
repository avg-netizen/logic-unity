import LogicUnity.CrossRepo.RoadWeakBaseRetFix
import LogicUnity.CrossRepo.RoadWeakBaseOmrIso
import LogicUnity.CrossRepo.RoadWeakBaseRefDep

/-!
# WEAK BASE: ξ ↦ β + ξ: the finite list depends on β, already over the well-order ω

`Ref.no_common`: for one β there is no common list for two well-orders. Here the well-order is ω, and there are two β.

* `pt_hull`: the least closed set around the point β = ω^b is {0, β}. `pt_typ`: so the type of the point β is the same for all b.
* **`no_common_base`**: for β = 1 and β′ = ω there is a set Θ of types of one point for which no list serves both: Θ = {type of the point β, type of the point 1 over β′}. Over β = 1 each point that is not 0 is a value of ξ ↦ β + ξ, so the second type has no point, and β is minimal. Over β′ = ω it is not, because 1 is below.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea Reb Ref LogicUnity.CrossRepo.WeakBase.Omr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The name ω^b. -/
def Pow1 (b B : 𝔐.N) : Prop := IsSeq B ∧ (len B = 1 ∧ ent B 0 = b)
theorem Pow1.pw {b B : 𝔐.N} (h : Pow1 b B) : B ∈ Pw Set.univ (NLt 𝔐) := ⟨h.1, fun _ _ => trivial, fun i hi j hj => by obtain rfl := lt_one (h.2.1 ▸ hi); exact absurd hj (not_lt_zero j)⟩

/-- **The least closed set around β = ω^b is {0, β}.** -/
theorem pt_hull {b B s : 𝔐.N} (h : Pow1 b B) (hs : len s = 1 ∧ ent s 0 = B) : ∃ y, HullB Set.univ (NLt 𝔐) B s y ∧ (len y = 1 + 1 ∧ ent y 0 = 0 ∧ ent y 1 = B) := by
  have l := nlt_lin (𝔐 := 𝔐)
  have hB := h.pw
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  have l1 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  have l0 : (0 : 𝔐.N) < 1 + 1 := one.trans l1
  have lt : LexS (NLt 𝔐) 0 B := ⟨0, h.2.1 ▸ one, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inl len_zero.symm⟩
  obtain ⟨y, y1, y2, y3⟩ := exists_seq (R := fun i x => (i = 0 ∧ x = 0) ∨ (i = 1 ∧ x = B)) (by bdd) (1 + 1) fun i hi => by
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact ⟨0, .inl ⟨lt_one q, rfl⟩⟩
    · exact ⟨B, .inr ⟨rfl, rfl⟩⟩
  have e0 : ent y 0 = 0 := ((y3 0 l0).resolve_right fun q => one.ne q.1).2
  have e1 : ent y 1 = B := ((y3 1 l1).resolve_left fun q => one.ne' q.1).2
  have two {i : 𝔐.N} (hi : i < len y) : i = 0 ∨ i = 1 := ((lt_succ _ _).mp (y2 ▸ hi)).imp lt_one id
  have T : Tup (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐)) (len y) y := by
    refine ⟨y1, rfl, fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases two hi with rfl | rfl
      · rw [e0]; exact pw_nil
      · rw [e1]; exact hB
    · rcases two hi with rfl | rfl
      · exact absurd hj (not_lt_zero j)
      · obtain rfl := lt_one hj; rw [e0, e1]; exact lexL.mpr lt
  have C : ClosedB Set.univ (NLt 𝔐) B y := by
    refine (closed_iff l hB).mpr ⟨T, ⟨0, y2 ▸ l0, by rw [e0]; exact len_zero⟩, fun p hp k hk => ?_, fun q hq a => ?_⟩
    · rcases (_root_.zero_le (a := k)).eq_or_lt with z | z
      · exact ⟨0, y2 ▸ l0, by rw [e0, ← z]; exact len_zero, fun i hi => absurd (z ▸ hi) (not_lt_zero i)⟩
      · rcases two hp with rfl | rfl
        · rw [e0, len_zero, zero_add] at hk; exact absurd (lt_one hk) z.ne'
        · rw [e1, h.2.1] at hk
          have : k = 1 := ((lt_succ _ _).mp hk).resolve_left fun q => z.ne' (lt_one q)
          exact ⟨1, y2 ▸ l1, by rw [e1, h.2.1, this], fun i _ => rfl⟩
    · rcases two hq with rfl | rfl
      · rw [e0] at a; exact absurd lt a
      · exact ⟨0, y2 ▸ l0, by rw [e0, e1]; exact .inl ⟨len_zero, rfl⟩⟩
  refine ⟨y, ⟨⟨C, fun i hi => ?_⟩, fun y' c' h' p hp => ?_⟩, y2, e0, e1⟩
  · obtain rfl := lt_one (hs.1 ▸ hi); exact ⟨1, y2 ▸ l1, by rw [e1, hs.2]⟩
  · rcases two hp with rfl | rfl
    · obtain ⟨q, hq, z⟩ := c'.zero
      exact ⟨q, hq, by rw [e0]; exact eq_nil (c'.tup.dom q hq).1 z⟩
    · obtain ⟨q, hq, z⟩ := h' 0 (hs.1 ▸ one)
      exact ⟨q, hq, by rw [z, e1, hs.2]⟩

/-- **The type of the point β is the same for all β = ω^b.** -/
theorem pt_typ {b B s b' B' s' t : 𝔐.N} (h : Pow1 b B) (hs : len s = 1 ∧ ent s 0 = B) (h' : Pow1 b' B') (hs' : len s' = 1 ∧ ent s' 0 = B') (k : TypB Set.univ (NLt 𝔐) B s t) : TypB Set.univ (NLt 𝔐) B' s' t := by
  have l := nlt_lin (𝔐 := 𝔐)
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  obtain ⟨y, y1, y2, y3, y4⟩ := pt_hull h hs
  obtain ⟨c, c1, c2, c3, c4⟩ := pt_hull h' hs'
  obtain ⟨y₁, k1, k2, k3, k4, k5, k6⟩ := k
  obtain rfl := hullB_uniq l k1 y1
  have ec : len c = len y₁ := c2.trans y2.symm
  have two {i : 𝔐.N} (hi : i < len y₁) : i = 0 ∨ i = 1 := ((lt_succ _ _).mp (y2 ▸ hi)).imp lt_one id
  -- b goes to b′
  have P : PI (NLt 𝔐) (NLt 𝔐) fun u v => u = b ∧ v = b' := by
    rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨iff_of_false (l.irr _ trivial) (l.irr _ trivial), iff_of_true rfl rfl⟩
  have SB : SeqR (fun u v => u = b ∧ v = b') B B' := ⟨h.1, h'.1, h.2.1.trans h'.2.1.symm, fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); exact ⟨h.2.2, h'.2.2⟩⟩
  have S {i : 𝔐.N} (hi : i < len y₁) : SeqR (fun u v => u = b ∧ v = b') (ent y₁ i) (ent c i) := by
    rcases two hi with rfl | rfl
    · rw [y3, c3]; exact ⟨isSeq_zero, isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
    · rw [y4, c4]; exact SB
  have w {i : 𝔐.N} (hi : i < len y₁) := k1.1.1.tup.dom i hi
  have w' {i : 𝔐.N} (hi : i < len y₁) := c1.1.1.tup.dom i (ec.symm ▸ hi)
  have va {q : 𝔐.N} (hq : q < len y₁) : ValR Set.univ (NLt 𝔐) B (ent y₁ q) ↔ ValR Set.univ (NLt 𝔐) B' (ent c q) := by
    refine (val_iff l h.pw (w hq)).trans (Iff.trans (not_congr ⟨P.lex (S hq) SB, P.symm.lex (S hq).symm SB.symm⟩) (val_iff l h'.pw (w' hq)).symm)
  have M : Sam Set.univ (NLt 𝔐) B Set.univ (NLt 𝔐) B' y₁ c :=
    ⟨ec, fun p hp => by rw [(S hp).2.2.1],
      fun p hp p' hp' q hq q' hq' _ _ => ⟨eas_two P (S hp) (S hp') (S hq) (S hq') (w' hp') (w' hq'), eas_two P.symm (S hp).symm (S hp').symm (S hq).symm (S hq').symm (w hp') (w hq')⟩,
      fun p hp q hq _ => ⟨tig_two P (S hp) (S hq) (w' hq), tig_two P.symm (S hp).symm (S hq).symm (w hq)⟩,
      fun p hp q hq => add_PI P SB (S hp) (S hq), fun q hq => va hq⟩
  refine ⟨c, c1, k2, (dat_sam k3).mpr M, k4, k5.trans (hs.1.trans hs'.1.symm), fun i hi => ?_⟩
  obtain rfl := lt_one (hs'.1 ▸ hi)
  obtain ⟨a1, a2⟩ := k6 0 (hs.1 ▸ one)
  refine ⟨ec.symm ▸ a1, ?_⟩
  have : ent (snd t) 0 = 1 := by
    refine (two a1).resolve_left fun e => ?_
    rw [e, y3, hs.2] at a2
    have := h.2.1; rw [← a2, len_zero] at this; exact one.ne this
  rw [this, c4, hs'.2]

/-- **There is no common list for all β**, not even over the well-order ω, for one point and for two β of the form ω^b: β = 1 and β′ = ω. -/
theorem no_common_base : ∃ (B B' : 𝔐.N) (Θ : Set 𝔐.N), ((B ∈ Pw Set.univ (NLt 𝔐) ∧ len B = 1) ∧ B' ∈ Pw Set.univ (NLt 𝔐) ∧ len B' = 1) ∧ Θ ∈ 𝔐.sets ∧ ¬ ∃ T, Srv Set.univ (NLt 𝔐) B 1 Θ T ∧ Srv Set.univ (NLt 𝔐) B' 1 Θ T := by
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  have l := nlt_lin (𝔐 := 𝔐)
  have o := pw_lin l
  obtain ⟨B, h⟩ : ∃ B : 𝔐.N, Pow1 0 B := one_term 0
  obtain ⟨B', h'⟩ : ∃ B : 𝔐.N, Pow1 1 B := one_term 1
  obtain ⟨s, s1, s2⟩ := one_term B; obtain ⟨s', s1', s2'⟩ := one_term B'
  have hs : Pts Set.univ (NLt 𝔐) 1 s := ⟨s1, s2.1, fun i hi => by obtain rfl := lt_one hi; rw [s2.2]; exact h.pw⟩
  have hs' : Pts Set.univ (NLt 𝔐) 1 s' := ⟨s1', s2'.1, fun i hi => by obtain rfl := lt_one hi; rw [s2'.2]; exact h'.pw⟩
  obtain ⟨t, ht⟩ := typB_ex l h.pw hs
  have ht' := pt_typ h s2 h' s2' ht
  -- the point 1 over β′ = ω
  obtain ⟨u, hu⟩ := typB_ex l h'.pw hs
  have lt : LexS (NLt 𝔐) B B' := (lexS_one h.2.1 h'.2.1).mpr (by rw [h.2.2, h'.2.2]; exact nlt.mpr one)
  -- over β = 1 there is no point of this type
  have no {q : 𝔐.N} (hq : Pts Set.univ (NLt 𝔐) 1 q) : ¬ TypB Set.univ (NLt 𝔐) B q u := fun k => by
    obtain ⟨y, y1, -, y2, -, -, y3⟩ := hu; obtain ⟨c, c1, -, c2, -, -, c3⟩ := k
    have M := (dat_sam y2).mp c2
    obtain ⟨a1, a2⟩ := y3 0 (s2.1 ▸ one); obtain ⟨b1, b2⟩ := c3 0 (hq.2.1 ▸ one)
    have z : ¬ len (ent c (ent (snd u) 0)) = 0 := fun e => by
      have := (M.zero _ a1).mpr e
      rw [a2, s2.2, h.2.1] at this; exact one.ne' this
    have v : ¬ ValR Set.univ (NLt 𝔐) B (ent c (ent (snd u) 0)) := fun e => by
      have := (M.val _ a1).mpr e
      rw [a2, s2.2] at this; exact (val_iff l h'.pw h.pw).mp this lt
    refine v ((val_iff l h.pw (c1.1.1.tup.dom _ b1)).mpr fun q => ?_)
    obtain ⟨k, k1, k2, -, k4⟩ := q
    obtain rfl := lt_one (h.2.1 ▸ k1)
    rcases k4 with e | ⟨-, e⟩
    · exact z e.symm
    · rw [h.2.2] at e; exact not_lt_zero _ (nlt.mp e)
  -- a point of the type of β is β
  have only {q : 𝔐.N} (hq : Pts Set.univ (NLt 𝔐) 1 q) (k : TypB Set.univ (NLt 𝔐) B q t) : q = s := by
    obtain ⟨-, -, -, -, a⟩ := typ_rel l h.pw hs hq ht k
    exact seq_ext hq.1 s1 (hq.2.1.trans s2.1.symm) fun i hi => by
      obtain rfl := lt_one (hq.2.1 ▸ hi); rw [a 0 one s2.2, s2.2]
  refine ⟨B, B', {y | y = t ∨ y = u}, ⟨⟨h.pw, h.2.1⟩, h'.pw, h'.2.1⟩, set0 (by bdd), fun ⟨T, ⟨_, S2, _⟩, _, S2', _⟩ => ?_⟩
  obtain ⟨a, ha, k⟩ := (S2 s).mp ⟨⟨hs, t, .inl rfl, ht⟩, fun q hq ⟨v, hv, h⟩ _ => by
    rcases hv with rfl | rfl
    · exact only hq h
    · exact absurd h (no hq)⟩
  have et := typB_uniq l k.1.2 ht
  have M := (S2' s').mpr ⟨a, ha, ⟨hs', et ▸ ht'⟩, fun q hq k => by
    rw [et] at k
    obtain ⟨-, -, -, -, a⟩ := typ_rel l h'.pw hs' hq ht' k
    have : q = s' := seq_ext hq.1 s1' (hq.2.1.trans s2'.1.symm) fun i hi => by
      obtain rfl := lt_one (hq.2.1 ▸ hi); rw [a 0 one s2'.2, s2'.2]
    rw [this]; exact abv_refl l hs'⟩
  have e := M.2 s hs ⟨u, .inr rfl, hu⟩ fun i hi q => by
    obtain rfl := lt_one hi
    rw [s2.2, s2'.2] at q; exact o.asymm h.pw h'.pw (lexL.mpr lt) (lexL.mpr q)
  have : B = B' := by rw [← s2.2, e, s2'.2]
  rw [this] at lt; exact o.irr _ h'.pw (lexL.mpr lt)

end LogicUnity.CrossRepo.WeakBase.Ret
