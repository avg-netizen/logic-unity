import Mathlib.Data.Set.Function
import LogicUnity.TrackA.PairReconstruction

/-!
# Two-point filling at one dependent normal-tree step

Normality provides separated sections, and regularity supplies a club on
which filling earlier coordinates stays below the prescribed last entry.
The theorem checks that these are sufficient even when the next measure
depends on the whole front.
-/

namespace LogicUnity.TrackA.NormalTreeFilling

variable {J A L : Type*}

def PairTrace (S : Set (J → A)) (D : Set J) (v : J → A) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∃ x ∈ S, x i = v i ∧ x j = v j

def Filled (S : Set (J → A)) (D : Set J) (v : J → A) : Prop :=
  ∃ x ∈ S, Set.EqOn x v D

theorem enlarge_trace (S : Set (J → A)) (D K : Set J) (v x₀ : J → A)
    (hx₀ : x₀ ∈ S) (htrace : PairTrace S D v)
    (hcross : ∀ i ∈ D, ∃ x ∈ S, x i = v i ∧ Set.EqOn x x₀ K) :
    ∃ w : J → A, Set.EqOn w v D ∧ Set.EqOn w x₀ K ∧
      PairTrace S (D ∪ K) w := by
  classical
  let w (i : J) := if i ∈ D then v i else x₀ i
  have hd : Set.EqOn w v D := fun _ hi => if_pos hi
  have hk : Set.EqOn w x₀ K := by
    intro i hi
    by_cases hid : i ∈ D
    · obtain ⟨x, _, hx, hxk⟩ := hcross i hid
      exact (hd hid).trans (hx.symm.trans (hxk hi))
    · exact if_neg hid
  refine ⟨w, hd, hk, ?_⟩
  intro i hi j hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · obtain ⟨x, hx, hxi, hxj⟩ := htrace i hi j hj
    exact ⟨x, hx, hxi.trans (hd hi).symm, hxj.trans (hd hj).symm⟩
  · obtain ⟨x, hx, hxi, hxk⟩ := hcross i hi
    exact ⟨x, hx, hxi.trans (hd hi).symm, (hxk hj).trans (hk hj).symm⟩
  · obtain ⟨x, hx, hxj, hxk⟩ := hcross j hj
    exact ⟨x, hx, (hxk hi).trans (hk hi).symm, hxj.trans (hd hj).symm⟩
  · exact ⟨x₀, hx₀, (hk hi).symm, (hk hj).symm⟩

variable [Preorder A]

def front (u : Option J → A) (i : J) : A := u (some i)

/-- The last-coordinate section is keyed by the front label. -/
def chart (S : Set (J → A)) (tag : (J → A) → L)
    (sectionOK : L → A → Prop) (cut : A → Prop) : Set (Option J → A) :=
  {u | front u ∈ S ∧ sectionOK (tag (front u)) (u none) ∧
    (∀ i, front u i < u none) ∧ cut (u none)}

theorem project_trace (S : Set (J → A)) (tag : (J → A) → L)
    (sectionOK : L → A → Prop) (cut : A → Prop)
    (D : Set (Option J)) (v : Option J → A)
    (ht : PairTrace (chart S tag sectionOK cut) D v) :
    PairTrace S {i | some i ∈ D} (front v) := by
  intro i hi j hj
  obtain ⟨x, hx, hxi, hxj⟩ := ht (some i) hi (some j) hj
  exact ⟨front x, hx.1, hxi, hxj⟩

theorem extend_trace_one_level
    (P S : Set (J → A)) (tag : (J → A) → L) (K : Set J)
    (sectionOK : L → A → Prop) (cut : A → Prop)
    (hsub : S ⊆ P)
    (htag : ∀ x ∈ P, ∀ y ∈ P, tag x = tag y ↔ Set.EqOn x y K)
    (hsep : ∀ {l l' z}, sectionOK l z → sectionOK l' z → l = l')
    (htail : ∀ x ∈ P, ∃ z, sectionOK (tag x) z ∧ ∀ i, x i < z)
    (hfill : ∀ D v, PairTrace S D v → Filled P D v)
    (hbounded : ∀ z, cut z → ∀ D (v : J → A), PairTrace S D v →
      (∀ i ∈ D, v i < z) → ∃ x ∈ P, Set.EqOn x v D ∧ ∀ i, x i < z)
    (D : Set (Option J)) (v : Option J → A)
    (ht : PairTrace (chart S tag sectionOK cut) D v) :
    Filled (chart P tag sectionOK (fun _ => True)) D v := by
  classical
  let D₀ : Set J := {i | some i ∈ D}
  have hprefix : PairTrace S D₀ (front v) := project_trace S tag sectionOK cut D v ht
  by_cases hlast : none ∈ D
  · obtain ⟨u₀, hu₀, hu₀last, _⟩ := ht none hlast none hlast
    have hcut : cut (v none) := hu₀last ▸ hu₀.2.2.2
    have hcross (i : J) (hi : i ∈ D₀) :
        ∃ x ∈ S, x i = front v i ∧ Set.EqOn x (front u₀) K := by
      obtain ⟨u, hu, hui, hul⟩ := ht (some i) hi none hlast
      have hlabel := hsep (hul ▸ hu.2.1) (hu₀last ▸ hu₀.2.1)
      exact ⟨front u, hu.1, hui, (htag _ (hsub hu.1) _ (hsub hu₀.1)).mp hlabel⟩
    obtain ⟨w, hwD, hwK, hw⟩ := enlarge_trace S D₀ K (front v) (front u₀) hu₀.1 hprefix hcross
    have hwlt : ∀ i ∈ D₀ ∪ K, w i < v none := by
      intro i hi
      rcases hi with hi | hi
      · obtain ⟨u, hu, hui, hul⟩ := ht (some i) hi none hlast
        simpa only [hwD hi, front, hui, hul] using hu.2.2.1 i
      · simpa only [hwK hi, hu₀last] using hu₀.2.2.1 i
    obtain ⟨x, hx, hxw, hxlt⟩ := hbounded _ hcut _ _ hw hwlt
    have hlabel : tag x = tag (front u₀) :=
      (htag _ hx _ (hsub hu₀.1)).mpr (fun _ hi => (hxw (Or.inr hi)).trans (hwK hi))
    let u : Option J → A := fun i => i.elim (v none) x
    have hsection : sectionOK (tag x) (v none) := hlabel ▸ hu₀last ▸ hu₀.2.1
    refine ⟨u, ⟨hx, hsection, hxlt, trivial⟩, ?_⟩
    intro i hi
    cases i with
    | none => rfl
    | some i => exact (hxw (Or.inl hi)).trans (hwD hi)
  · obtain ⟨x, hx, hxv⟩ := hfill D₀ (front v) hprefix
    obtain ⟨z, hz, hxlt⟩ := htail x hx
    let u : Option J → A := fun i => i.elim z x
    refine ⟨u, ⟨hx, hz, hxlt, trivial⟩, ?_⟩
    intro i hi
    cases i with
    | none => exact (hlast hi).elim
    | some i => exact hxv hi

omit [Preorder A] in
/-- Canonized output supports reduce reconstruction to two-point filling. -/
theorem output_of_pair_trace {I B : Type*} [Nontrivial I] [Nonempty A]
    (P S : Set (J → A)) (hsub : S ⊆ P) (f : I → (J → A) → B)
    (support : I → Set J)
    (hcanon : PairReconstruction.Canonical P f support)
    (hfill : ∀ D v, PairTrace S D v → Filled P D v)
    (y : I → B)
    (hp : ∀ i j, i ≠ j → ∃ x ∈ S, f i x = y i ∧ f j x = y j) :
    ∃ x ∈ P, ∀ i, f i x = y i := by
  classical
  have hall (i j : I) : ∃ x ∈ S, f i x = y i ∧ f j x = y j := by
    by_cases hij : i = j
    · subst j
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨x, hx, hi, _⟩ := hp i j hj.symm
      exact ⟨x, hx, hi, hi⟩
    · exact hp i j hij
  choose w hw hwi hwj using hall
  let D : Set J := {p | ∃ i, p ∈ support i}
  let owner (p : J) (hp : p ∈ D) : I := Classical.choose hp
  have howner (p : J) (hp : p ∈ D) : p ∈ support (owner p hp) :=
    Classical.choose_spec hp
  let v (p : J) : A :=
    if hp : p ∈ D then w (owner p hp) (owner p hp) p else Classical.arbitrary A
  have hleft (p : J) (hp : p ∈ D) (j : I) : v p = w (owner p hp) j p := by
    rw [show v p = w (owner p hp) (owner p hp) p from dif_pos hp]
    exact (hcanon _ (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwi _ _).trans (hwi _ _).symm) (howner p hp)
  have hright (p : J) (hp : p ∈ D) (j : I) : v p = w j (owner p hp) p := by
    rw [show v p = w (owner p hp) (owner p hp) p from dif_pos hp]
    exact (hcanon _ (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwi _ _).trans (hwj _ _).symm) (howner p hp)
  obtain ⟨x, hx, hxv⟩ := hfill D v (fun p hp q hq =>
    ⟨w (owner p hp) (owner q hq), hw _ _,
      (hleft p hp _).symm, (hright q hq _).symm⟩)
  refine ⟨x, hx, fun i => ?_⟩
  suffices heq : Set.EqOn x (w i i) (support i) from
    ((hcanon i hx (hsub (hw i i))).mpr heq).trans (hwi i i)
  intro p hp
  have hpD : p ∈ D := ⟨i, hp⟩
  calc
    x p = v p := hxv hpD
    _ = w (owner p hpD) i p := hleft p hpD i
    _ = w i i p := (hcanon i (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwj _ _).trans (hwi _ _).symm) hp

end LogicUnity.TrackA.NormalTreeFilling
