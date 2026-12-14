import LogicUnity.CrossRepo.ReflectionCompletion

/-! Single-point interpolation is equivalent to the multi-point completion axiom.
The proof keeps the original top point and each even intermediate fact. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion

open ReflectionCertificates
open LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves RawAffineTransient

variable {Ω : Type*} [LinearOrder Ω]

/-- The point is strictly above the left list and below the right list. -/
def InGap (A B : List Ω) (t : Ω) : Prop :=
  (∀ x ∈ A, x < t) ∧ (∀ x ∈ B, t < x)

/-- Supply one ordered image when the two halves of an odd fact are extended.
A split presentation makes the invariant of the completion induction explicit. -/
def SingleInterp (S : Sys Ω) : Prop :=
  ∀ (A B : List Ω) (c t : Ω), A.length = B.length → 2 ≤ A.length →
    S.Fact (A ++ B ++ [c]) A.length → InGap A (B ++ [c]) t →
    ∃ y, InGap (A ++ B) [c] y ∧
      S.Fact (A ++ [t] ++ B ++ [y]) (A.length + 1) ∧
      S.Fact (A ++ [t] ++ B ++ [y] ++ [c]) (A.length + 1)

/-- Singleton supply only on the prefixes of a fixed request. The provider is
called on the current odd fact, with exactly the images already chosen. -/
def Along (S : Sys Ω) (A B : List Ω) (c : Ω) (us : List Ω) : Prop :=
  ∀ (pre : List Ω) (t : Ω) (post : List Ω), pre ++ t :: post = us →
    ∀ ys : List Ω, ys.length = pre.length →
    S.Fact (A ++ pre ++ B ++ ys ++ [c]) (A.length + pre.length) →
    InGap (A ++ pre) (B ++ ys ++ [c]) t →
    ∃ y, InGap (A ++ pre ++ B ++ ys) [c] y ∧
      S.Fact (A ++ pre ++ [t] ++ B ++ ys ++ [y]) (A.length + pre.length + 1) ∧
      S.Fact (A ++ pre ++ [t] ++ B ++ ys ++ [y] ++ [c]) (A.length + pre.length + 1)

theorem SingleInterp.along {S : Sys Ω} (J : SingleInterp S)
    (A B : List Ω) (c : Ω) (eq : A.length = B.length) (large : 2 ≤ A.length)
    (us : List Ω) : Along S A B c us := by
  intro pre t post _ ys len fact gap
  have eq' : (A ++ pre).length = (B ++ ys).length := by simp [eq, len]
  have large' : 2 ≤ (A ++ pre).length := by rw [List.length_append]; omega
  simpa [List.append_assoc] using J (A ++ pre) (B ++ ys) c t eq' large'
    (by simpa [List.append_assoc] using fact) (by simpa [List.append_assoc] using gap)

theorem Along.iterate {S : Sys Ω}
    (A B : List Ω) (c : Ω) (bnon : B ≠ [])
    (fact : S.Fact (A ++ B ++ [c]) A.length)
    (us : List Ω) (ord : us.Pairwise (· < ·))
    (bounds : ∀ u ∈ us, InGap A (B ++ [c]) u) (J : Along S A B c us) :
    ∃ ys : List Ω, ys.length = us.length ∧ ys.Pairwise (· < ·) ∧
      (∀ y ∈ ys, InGap (A ++ B) [c] y) ∧
      (∀ k, k < us.length →
        S.Fact (A ++ us.take (k + 1) ++ B ++ ys.take (k + 1)) (A.length + k + 1)) ∧
      S.Fact (A ++ us ++ B ++ ys ++ [c]) (A.length + us.length) := by
  induction us using List.reverseRecOn with
  | nil => exact ⟨[], rfl, .nil, by simp, by simp, by simpa using fact⟩
  | append_singleton us u ih =>
    have inc := List.pairwise_append.mp ord
    have Jpre : Along S A B c us := by
      intro pre t post seq ys len fact gp
      have ext : pre ++ t :: (post ++ [u]) = us ++ [u] := by
        simpa [List.append_assoc] using congrArg (· ++ [u]) seq
      exact J pre t (post ++ [u]) ext ys len fact gp
    obtain ⟨ys, len, sorted, ybounds, middle, final⟩ :=
      ih inc.1 (fun v hv => bounds v (List.mem_append_left _ hv)) Jpre
    have u0 := bounds u (by simp)
    have u1 : InGap (A ++ us) ((B ++ ys) ++ [c]) u := by
      constructor
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact u0.1 x hx
        · exact inc.2.2 _ hx _ (by simp)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact u0.2 x (by simp [hx])
          · -- The order of the two halves is guaranteed by the original gap:
            -- each previous image is above every point of B, which is nonempty.
            obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B bnon
            exact (u0.2 b (by simp [hb])).trans ((ybounds x hx).1 b (by simp [hb]))
        · exact u0.2 x (by simp [hx])
    obtain ⟨y, gap, stepFact, lastFact⟩ :=
      J us u [] rfl ys len final (by simpa [List.append_assoc] using u1)
    have oldNew : ∀ x ∈ ys, x < y := fun x hx => gap.1 x (by simp [hx])
    refine ⟨ys ++ [y], by simp [len], List.pairwise_append.mpr ⟨sorted, by simp, ?_⟩,
      ?_, ?_, ?_⟩
    · intro x hx z hz
      obtain rfl := List.mem_singleton.mp hz
      exact oldNew x hx
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ybounds z hz
      · obtain rfl := List.mem_singleton.mp hz
        refine ⟨fun x hx => gap.1 x ?_, gap.2⟩
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left ys (List.mem_append_left B (List.mem_append_left us h))
        · exact List.mem_append_left ys (List.mem_append_right (A ++ us) h)
    · intro k hk
      by_cases h : k < us.length
      · simpa [List.take_append_of_le_length (Nat.succ_le_of_lt h),
          List.take_append_of_le_length (l₂ := [y]) (show k + 1 ≤ ys.length by omega)]
          using middle k h
      · have e : k = us.length := by simp at hk; omega
        subst k
        have e₁ : (us ++ [u]).take (us.length + 1) = us ++ [u] := by
          apply List.take_of_length_le; simp
        have e₂ : (ys ++ [y]).take (us.length + 1) = ys ++ [y] := by
          apply List.take_of_length_le; simp [len]
        simpa [e₁, e₂, List.append_assoc] using stepFact
    · simpa [List.append_assoc, Nat.add_assoc] using lastFact

theorem ImageSys.singleInterp (S : ImageSys Ω) : SingleInterp S.toSys := by
  intro A B c t eq large fact gap
  let xs := A ++ B ++ [c]
  let l := A.length
  have take : xs.take l = A := by simp [xs, l, List.append_assoc]
  have drop : xs.drop l = B ++ [c] := by simp [xs, l, List.append_assoc]
  have tail : xs.drop (2 * l) = [c] := by
    rw [show 2 * l = (A ++ B).length by simp [l]; omega]
    simp [xs]
  have init : xs.dropLast = A ++ B := by simp [xs]
  obtain ⟨ys, len, _, bound, mid, fin⟩ := S.image xs l [t] fact
    (by simp [xs, l]; omega) large (by simp) (by simp)
    (by simpa [take, drop, InGap] using gap)
  cases ys with
  | nil => simp at len
  | cons y rest =>
    have er : rest = [] := by simpa using len
    subst rest
    refine ⟨y, ?_, ?_, ?_⟩
    · have h := bound y (by simp)
      simpa [init, tail, InGap] using h
    · simpa [take, drop, l] using mid 0 (by simp)
    · simpa [take, drop, tail, l] using fin

/-- The singleton supply scoped to one specific completion request. -/
def RequestInterp (S : Sys Ω) (xs : List Ω) (l : ℕ) (us : List Ω) : Prop :=
  ∀ hn : xs.drop l ≠ [],
    Along S (xs.take l) (xs.drop l).dropLast ((xs.drop l).getLast hn) us

theorem imageAt_of_request {S : Sys Ω} {xs : List Ω} {l : ℕ} {us : List Ω}
    (J : RequestInterp S xs l us) (f : S.Fact xs l) (len : xs.length = 2*l+1)
    (large : 2 ≤ l) (ord : us.Pairwise (· < ·))
    (bounds : ∀ u ∈ us, InGap (xs.take l) (xs.drop l) u) : ImageAt S xs l us := by
    let A := xs.take l
    let D := xs.drop l
    have dnon : D ≠ [] := by
      intro h
      have hl : D.length = l + 1 := by simp [D, len]; omega
      simp [h] at hl
    let B := D.dropLast
    let c := D.getLast dnon
    have ed : B ++ [c] = D := List.dropLast_concat_getLast dnon
    have ea : A.length = l := by simp [A, len]; omega
    have eb : B.length = l := by
      simp [B, D, len]
      omega
    have all : A ++ B ++ [c] = xs := by
      rw [List.append_assoc, ed]
      exact List.take_append_drop l xs
    have init : xs.dropLast = A ++ B := by rw [← all]; simp
    have tail : xs.drop (2 * l) = [c] := by
      rw [← all, show 2 * l = (A ++ B).length by simp [ea, eb]; omega]
      simp
    have bt : ∀ u ∈ us, InGap A (B ++ [c]) u := by
      rw [ed]
      exact bounds
    have ff : S.Fact (A ++ B ++ [c]) A.length := by rwa [all, ea]
    have bn : B ≠ [] := by
      intro e
      have bz : B.length = 0 := by simp [e]
      omega
    obtain ⟨ys, yl, yp, yb, ym, yf⟩ :=
      Along.iterate A B c bn ff us ord bt (J dnon)
    refine ⟨ys, yl, yp, ?_, ?_, ?_⟩
    · intro y hy
      simpa [init, tail, InGap] using yb y hy
    · intro k hk
      simpa [A, B, D, ea] using ym k hk
    · simpa [A, B, D, ea, tail] using yf

theorem SingleInterp.request {S : Sys Ω} (J : SingleInterp S) {xs : List Ω} {l : ℕ}
    (len : xs.length = 2 * l + 1) (large : 2 ≤ l) (us : List Ω) :
    RequestInterp S xs l us := by
  intro hn
  apply J.along
  · simp [len]
    omega
  · simp [len]; omega

def ImageSys.ofSingleInterp (S : Sys Ω) (J : SingleInterp S) : ImageSys Ω where
  toSys := S
  image _ _ us f len large _ ord bounds :=
    imageAt_of_request (J.request len large us) f len large ord bounds

/-- The weaker interface asks only for singletons along the actual nonempty
chain in the current certified input to `fullcomp`. -/
def ChainSingleInterp (S : Sys Ω) : Prop :=
  ∀ (P : Pat), Valid P → ∀ (k : ℕ) (idx : k < P.length), suitable P[k].1 = true →
    ∀ (θ : ℕ → Ω), Cert S P θ →
    let r := P[k]
    let us := ((inserted P (gapLo r) (gapHi r)).insertionSort (· ≤ ·)).map θ
    us ≠ [] → RequestInterp S (r.1.map θ) r.2 us

theorem ChainSingleInterp.chainImage {S : Sys Ω} (J : ChainSingleInterp S) : ChainImage S :=
  fun P v k idx su θ c fact len large ne ord bounds =>
    imageAt_of_request (J P v k idx su θ c ne) fact len large ord bounds

theorem ranked_of_chainSingleInterp [WellFoundedLT Ω] (S : Sys Ω) (J : ChainSingleInterp S)
    {P : Pat} {θ : ℕ → Ω} (v : Valid P) (c : Cert S P θ) : Ranked P :=
  ranked_of_chainCert S J.chainImage v c

/-- The all-pattern conditional rank theorem can be used with singleton interpolation. -/
theorem ranked_of_singleInterp [WellFoundedLT Ω] (S : Sys Ω) (J : SingleInterp S)
    {P : Pat} {θ : ℕ → Ω} (v : Valid P) (c : Cert S P θ) : Ranked P :=
  ranked_of_imageCert (ImageSys.ofSingleInterp S J) v c

end LogicUnity.CrossRepo.ReflectionCompletion

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.Along.iterate
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ImageSys.singleInterp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ImageSys.ofSingleInterp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ranked_of_singleInterp

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ranked_of_chainSingleInterp
