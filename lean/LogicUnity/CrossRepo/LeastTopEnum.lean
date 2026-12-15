import LogicUnity.CrossRepo.ReflectionCompletion

/-!
# Least-top enumeration for image certificates (lemma L3 of the moving sweep)

Draft: `tracks/A-reflection-algebra/notes/drafts/I1-LEAST-TOP-ENUM-draft.md`.

For a system of facts `S` over a well-order `Ω` with chain image supply (in particular any
`ImageSys`), the *least top* of a certified pattern `P` is

  `lt_S P = min {θ (P.length + 1) | Cert S P θ}`,

expressed here by the predicate `LeastTop S P x` (`IsLeast` of the set of tops).

* (a) `leastTop_step`: every raw call from a valid certified pattern lands on a certified
  pattern whose least top is strictly smaller.  Iterated: `leastTop_desc`.
* (b) `exists_desc_rank`: if `HasRankRaw P α` and `β < α`, some raw descendant of `P`
  (a `TransGen` of calls) has rank exactly `β`.  Hence, with
  `τ_S(ξ) = min {lt_S P | Valid P, HasRankRaw P ξ}` (predicate `TauAt`, equivalently
  `tauAt_iff`), `tau_strictMono`: τ_S is strictly increasing, and `attained_down`: the
  ranks where it is defined form an initial segment.
* Corollary `rank_le_top`: for any strictly monotone `ι : Ω → Ordinal`, the rank of a
  certified valid pattern is at most `ι` of the top of every certificate.  This is the
  ImageSys/ChainImage analogue of the clean `CleanRows.rank_lt_top` (non-strict form).
-/

namespace LogicUnity.CrossRepo.LeastTopEnum

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawMacroLeaves
open ReflectionCertificates ReflectionCompletion

variable {Ω : Type*} [LinearOrder Ω]

/-! ## Least tops -/

/-- The top points of the certificates of `P`. -/
def Tops (S : Sys Ω) (P : Pat) : Set Ω := {x | ∃ θ, Cert S P θ ∧ θ (P.length + 1) = x}

/-- `P` has a certificate in `S`. -/
def Certified (S : Sys Ω) (P : Pat) : Prop := ∃ θ, Cert S P θ

/-- `x` is the least top of a certificate of `P`: `x = lt_S P`. -/
def LeastTop (S : Sys Ω) (P : Pat) (x : Ω) : Prop := IsLeast (Tops S P) x

theorem leastTop_unique {S : Sys Ω} {P : Pat} {x y : Ω} (hx : LeastTop S P x)
    (hy : LeastTop S P y) : x = y :=
  IsLeast.unique hx hy

theorem exists_leastTop [WellFoundedLT Ω] {S : Sys Ω} {P : Pat} (h : Certified S P) :
    ∃ x, LeastTop S P x := by
  obtain ⟨θ, c⟩ := h
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min (Tops S P) ⟨_, θ, c, rfl⟩
  exact ⟨x, hx, fun y hy => not_lt.mp (hmin y hy)⟩

theorem leastTop_le {S : Sys Ω} {P : Pat} {x : Ω} (hx : LeastTop S P x) {θ : ℕ → Ω}
    (c : Cert S P θ) : x ≤ θ (P.length + 1) :=
  hx.2 ⟨θ, c, rfl⟩

/-! ## (a) Every raw call strictly lowers the least top -/

/-- **(a)** A raw call from a valid pattern with least top `x` lands on a certified pattern
whose least top is strictly below `x`. Repackages `cert_call_chain` (`cert_M`,
`cert_dropLast`, and the limit case of `acc_of_chainCert`). -/
theorem leastTop_step [WellFoundedLT Ω] (S : Sys Ω) (supply : ChainImage S) {P Q : Pat}
    {x : Ω} (v : Valid P) (hx : LeastTop S P x) (step : StepR rawStep Q P) :
    ∃ y, LeastTop S Q y ∧ y < x := by
  obtain ⟨θ, c, rfl⟩ := hx.1
  obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c step
  obtain ⟨y, hy⟩ := exists_leastTop ⟨θ', c'⟩
  exact ⟨y, hy, (leastTop_le hy c').trans_lt lt⟩

/-- **(a)** for image systems. -/
theorem leastTop_step_image [WellFoundedLT Ω] (S : ImageSys Ω) {P Q : Pat} {x : Ω}
    (v : Valid P) (hx : LeastTop S.toSys P x) (step : StepR rawStep Q P) :
    ∃ y, LeastTop S.toSys Q y ∧ y < x :=
  leastTop_step S.toSys S.chainImage v hx step

/-- Raw descendants: `Desc Q P` iff `Q` is reached from `P` by one or more raw calls. -/
def Desc (Q P : Pat) : Prop := Relation.TransGen (StepR rawStep) Q P

/-- Along any chain of raw calls, validity is kept and every certificate transfers to a
certificate with a strictly smaller top. -/
theorem desc_cert (S : Sys Ω) (supply : ChainImage S) {Q P : Pat} (d : Desc Q P) :
    Valid P → ∀ θ, Cert S P θ →
      Valid Q ∧ ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  induction d with
  | single st =>
    intro v θ c
    obtain ⟨m, hm⟩ := st
    exact ⟨raw_call_valid v hm, cert_call_chain S supply v c ⟨m, hm⟩⟩
  | tail _ st ih =>
    intro v θ c
    obtain ⟨m, hm⟩ := st
    obtain ⟨θ₁, c₁, lt₁⟩ := cert_call_chain S supply v c ⟨m, hm⟩
    obtain ⟨vq, θ₂, c₂, lt₂⟩ := ih (raw_call_valid v hm) θ₁ c₁
    exact ⟨vq, θ₂, c₂, lt₂.trans lt₁⟩

/-- **(a), iterated**: least tops strictly decrease along raw descent. -/
theorem leastTop_desc [WellFoundedLT Ω] (S : Sys Ω) (supply : ChainImage S) {P Q : Pat}
    {x : Ω} (v : Valid P) (hx : LeastTop S P x) (d : Desc Q P) :
    Valid Q ∧ ∃ y, LeastTop S Q y ∧ y < x := by
  obtain ⟨θ, c, rfl⟩ := hx.1
  obtain ⟨vq, θ', c', lt⟩ := desc_cert S supply d v θ c
  obtain ⟨y, hy⟩ := exists_leastTop ⟨θ', c'⟩
  exact ⟨vq, y, hy, (leastTop_le hy c').trans_lt lt⟩

/-! ## (b) Every smaller rank is the rank of a raw descendant -/

/-- **(b)** If `P` has rank `α`, every `β < α` is the rank of a raw descendant of `P`.
No validity or certificate is needed. -/
theorem exists_desc_rank {P : Pat} {α : Ordinal.{0}} (r : HasRankRaw P α) :
    ∀ β < α, ∃ Q, Desc Q P ∧ HasRankRaw Q β := by
  induction r with
  | zero _ =>
    intro β h
    simp at h
  | @del p a h _ ih =>
    intro β hβ
    have st : StepR rawStep p.dropLast p := ⟨0, by simp [rawStep, h]⟩
    obtain ⟨Q, d, rq⟩ := ih β hβ
    exact ⟨Q, d.tail st, rq⟩
  | @succ p a h hr ih =>
    intro β hβ
    have st : StepR rawStep p.dropLast p := ⟨0, by simp [rawStep, h]⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hβ) with lt | rfl
    · obtain ⟨Q, d, rq⟩ := ih β lt
      exact ⟨Q, d.tail st, rq⟩
    · exact ⟨p.dropLast, .single st, hr⟩
  | @lim p f q h child _ ih =>
    intro β hβ
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hβ
    have st : StepR rawStep (q m) p := ⟨m, by simpa [rawStep, h] using child m⟩
    obtain ⟨Q, d, rq⟩ := ih m β hm
    exact ⟨Q, d.tail st, rq⟩
  | @trans p q a h hm _ ih =>
    intro β hβ
    have st : StepR rawStep q p := ⟨0, by simp [rawStep, h, hm]⟩
    obtain ⟨Q, d, rq⟩ := ih β hβ
    exact ⟨Q, d.tail st, rq⟩

/-! ## The enumeration τ_S -/

/-- The certificate tops of valid patterns of rank `ξ`. -/
def RankTops (S : Sys Ω) (ξ : Ordinal.{0}) : Set Ω :=
  {y | ∃ P θ, Valid P ∧ HasRankRaw P ξ ∧ Cert S P θ ∧ θ (P.length + 1) = y}

/-- `x = τ_S(ξ)`: the least certificate top over valid patterns of rank `ξ`. -/
def TauAt (S : Sys Ω) (ξ : Ordinal.{0}) (x : Ω) : Prop := IsLeast (RankTops S ξ) x

/-- Rank `ξ` is attained by a certified valid pattern. -/
def Attained (S : Sys Ω) (ξ : Ordinal.{0}) : Prop := (RankTops S ξ).Nonempty

/-- `τ_S(ξ)` is the minimum of the least tops `lt_S P` over valid `P` of rank `ξ`,
as in the sweep's definition. -/
theorem tauAt_iff [WellFoundedLT Ω] (S : Sys Ω) (ξ : Ordinal.{0}) (x : Ω) :
    TauAt S ξ x ↔ IsLeast {y | ∃ P, Valid P ∧ HasRankRaw P ξ ∧ LeastTop S P y} x := by
  constructor
  · rintro ⟨⟨P, θ, v, r, c, rfl⟩, low⟩
    refine ⟨⟨P, v, r, ⟨θ, c, rfl⟩, ?_⟩, ?_⟩
    · rintro y ⟨θ', c', rfl⟩
      exact low ⟨P, θ', v, r, c', rfl⟩
    · rintro y ⟨Q, _, _, hy⟩
      obtain ⟨θ', c', rfl⟩ := hy.1
      exact low ⟨Q, θ', by assumption, by assumption, c', rfl⟩
  · rintro ⟨⟨P, v, r, hx⟩, low⟩
    obtain ⟨θ, c, rfl⟩ := hx.1
    refine ⟨⟨P, θ, v, r, c, rfl⟩, ?_⟩
    rintro y ⟨Q, θ', vq, rq, c', rfl⟩
    obtain ⟨z, hz⟩ := exists_leastTop (S := S) ⟨θ', c'⟩
    exact (low ⟨Q, vq, rq, hz⟩).trans (leastTop_le hz c')

theorem exists_tauAt [WellFoundedLT Ω] {S : Sys Ω} {ξ : Ordinal.{0}} (h : Attained S ξ) :
    ∃ x, TauAt S ξ x := by
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min (RankTops S ξ) h
  exact ⟨x, hx, fun y hy => not_lt.mp (hmin y hy)⟩

/-- Every certificate top at rank `η` lies strictly above some certificate top at each
smaller rank `ξ`. -/
theorem rankTops_below (S : Sys Ω) (supply : ChainImage S) {ξ η : Ordinal.{0}} (lt : ξ < η)
    {y : Ω} (hy : y ∈ RankTops S η) : ∃ x ∈ RankTops S ξ, x < y := by
  obtain ⟨P, θ, v, r, c, rfl⟩ := hy
  obtain ⟨Q, d, rq⟩ := exists_desc_rank r ξ lt
  obtain ⟨vq, θ', c', top⟩ := desc_cert S supply d v θ c
  exact ⟨_, ⟨Q, θ', vq, rq, c', rfl⟩, top⟩

/-- The attained ranks form an initial segment. -/
theorem attained_down (S : Sys Ω) (supply : ChainImage S) {ξ η : Ordinal.{0}} (lt : ξ < η)
    (h : Attained S η) : Attained S ξ := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, hx, _⟩ := rankTops_below S supply lt hy
  exact ⟨x, hx⟩

/-- **(b)** τ_S is strictly increasing on the attained ranks. -/
theorem tau_strictMono (S : Sys Ω) (supply : ChainImage S) {ξ η : Ordinal.{0}} {x y : Ω}
    (hx : TauAt S ξ x) (hy : TauAt S η y) (lt : ξ < η) : x < y := by
  obtain ⟨z, hz, zy⟩ := rankTops_below S supply lt hy.1
  exact (hx.2 hz).trans_lt zy

theorem tau_strictMono_image (S : ImageSys Ω) {ξ η : Ordinal.{0}} {x y : Ω}
    (hx : TauAt S.toSys ξ x) (hy : TauAt S.toSys η y) (lt : ξ < η) : x < y :=
  tau_strictMono S.toSys S.chainImage hx hy lt

/-! ## Certificate tops dominate rank -/

/-- For a strictly monotone `ι : Ω → Ordinal`, the rank of a certified valid pattern is at
most `ι` of the top of each of its certificates. -/
theorem rank_le_top (S : Sys Ω) (supply : ChainImage S) {ι : Ω → Ordinal.{0}}
    (mono : StrictMono ι) (α : Ordinal.{0}) :
    ∀ {P : Pat} {θ : ℕ → Ω}, Valid P → HasRankRaw P α → Cert S P θ →
      α ≤ ι (θ (P.length + 1)) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro P θ v r c
    apply le_of_forall_lt
    intro β hβ
    obtain ⟨Q, d, rq⟩ := exists_desc_rank r β hβ
    obtain ⟨vq, θ', c', top⟩ := desc_cert S supply d v θ c
    exact (ih β hβ vq rq c').trans_lt (mono top)

/-- Over the ordinals: τ_S(ξ) ≥ ξ, and the least top of a pattern is at least its rank. -/
theorem rank_le_leastTop (S : Sys Ordinal.{0}) (supply : ChainImage S) {P : Pat}
    {α x : Ordinal.{0}} (v : Valid P) (r : HasRankRaw P α) (hx : LeastTop S P x) : α ≤ x := by
  obtain ⟨θ, c, rfl⟩ := hx.1
  exact rank_le_top S supply strictMono_id α v r c

theorem le_tauAt (S : Sys Ordinal.{0}) (supply : ChainImage S) {ξ x : Ordinal.{0}}
    (hx : TauAt S ξ x) : ξ ≤ x := by
  obtain ⟨P, θ, v, r, c, rfl⟩ := hx.1
  exact rank_le_top S supply strictMono_id ξ v r c

end LogicUnity.CrossRepo.LeastTopEnum

#print axioms LogicUnity.CrossRepo.LeastTopEnum.leastTop_step
#print axioms LogicUnity.CrossRepo.LeastTopEnum.leastTop_desc
#print axioms LogicUnity.CrossRepo.LeastTopEnum.exists_desc_rank
#print axioms LogicUnity.CrossRepo.LeastTopEnum.tauAt_iff
#print axioms LogicUnity.CrossRepo.LeastTopEnum.attained_down
#print axioms LogicUnity.CrossRepo.LeastTopEnum.tau_strictMono
#print axioms LogicUnity.CrossRepo.LeastTopEnum.tau_strictMono_image
#print axioms LogicUnity.CrossRepo.LeastTopEnum.rank_le_top
#print axioms LogicUnity.CrossRepo.LeastTopEnum.le_tauAt
