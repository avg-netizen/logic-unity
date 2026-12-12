import LogicUnity.Lanes.AstraA6.FourResidue

/-! At the older owner a complete four-row packet has a different
return law from a four-row cap. It loses four active rows, except
when a gap branch switches to a pure request. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}
namespace EscapeSite

def Unpack (five : Bool) (s v : EscapeSite d n) : Prop :=
  ∃ (u z : EscapeSite d n) (j : ℕ), EntriesBounded u.pre ∧ s = u.backed five ∧
    s.BareExit z ∧ EntriesBounded v.pre ∧ u.Kept v ∧
    E (z.olderStemCut 0) (j+1) = some (v.fourCap five).pre

variable {s v t : EscapeSite d n} {five : Bool}

theorem Unpack.bound (e : Unpack five s v) : EntriesBounded v.pre := by
  obtain ⟨_,_,_,_,_,_,b,_⟩ := e
  exact b

theorem backed_iff_unpack (h : Backing five s) :
    anchors.Ranked s ↔
      ∀ v, Unpack five s v → (fourMode five).Ranked ((fourMode five).cap v) := by
  classical
  obtain ⟨u,b,rfl⟩ := h
  have B := (fourFrame five).archivePacket_bound u ⟨[],0⟩ b
  have norm (v : EscapeSite d n) :
      (∃ a, HasRankRaw (v.fourCap five).pre a) ↔
        (fourMode five).Ranked ((fourMode five).cap v) := by
    cases five
    · exact exists_congr fun _ => moves_rank_iff (v.four_pure_normalizes)
    · exact exists_congr fun _ => moves_rank_iff (v.four_shifted_five_normalizes)
  apply (anchor_continuation_rank_iff_bareExit _ B).trans
  constructor
  · rintro all v ⟨_,z,j,_,_,ex,_,_,e⟩
    obtain ⟨_,r⟩ := all z ex
    obtain ⟨a,_,rk⟩ := below_E j (z.olderStemCut_case 0) e r
    exact (norm v).mp ⟨a,rk⟩
  · intro all z ex
    have children (j : ℕ) : ∃ q a, E (z.olderStemCut 0) (j+1) = some q ∧ HasRankRaw q a := by
      obtain ⟨v,bv,keep,e⟩ := (fourFrame five).archivePacket_return u ⟨[],0⟩
        u.kept_copy b (.refl _) ex j
      change E _ _ = some (v.backed five).pre at e
      rw [backed_pre] at e
      obtain ⟨a,r⟩ := (norm v).mpr (all v ⟨u,z,j,b,rfl,ex,bv,keep,e⟩)
      exact ⟨_,a,e,r⟩
    choose q f H using children
    exact ⟨_,HasRankRaw.lim f q (z.olderStemCut_case 0) (fun j => (H j).1) (fun j => (H j).2)⟩

/-- All exits of the normalized cap, including the nonminimal
choices at the cap itself. -/
inductive AfterCap (five : Bool) (v : EscapeSite d n) : Bool → EscapeSite d n → Prop
  | gap (mode : five = true) : AfterCap five v true (gapThree.cap v)
  | returned {side : Bool} {t : EscapeSite d n}
      (h : (fourMode five).Outlet v.Kept v side t) : AfterCap five v side t

theorem afterCap_iff (five : Bool) (b : EntriesBounded v.pre) :
    (fourMode five).Ranked ((fourMode five).cap v) ↔
      ∀ side t, AfterCap five v side t → LeafRank side t := by
  rw [ranked_split,anchor_cap_iff_outlet _ v.kept_copy b (.refl _)]
  constructor
  · rintro ⟨sides,ends⟩ side t e
    cases e with
    | gap eq => subst five; exact sides
    | returned out => exact ends _ _ out
  · intro all
    refine ⟨?_,fun _ _ h => all _ _ (.returned h)⟩
    cases five
    · trivial
    · exact all _ _ (.gap rfl)

theorem AfterCap.side_case (e : AfterCap five v true t) (b : EntriesBounded v.pre) :
    five = true ∧ EntriesBounded t.pre := by
  cases e with
  | gap mode => exact ⟨mode,gapThree.push_bound _ b⟩
  | returned out =>
    obtain ⟨bt,h⟩ := out.leaf b v.kept_copy (.refl _)
    exact ⟨by cases five <;> first | rfl | contradiction,bt⟩

inductive BackStep : Bool × EscapeSite d n → Bool × EscapeSite d n → Prop
  | direct {five : Bool} {s v t : EscapeSite d n} (p : Unpack five s v)
      (e : AfterCap five v false t) : BackStep (five,t) (five,s)
  | switch {s v a t : EscapeSite d n} (p : Unpack true s v)
      (e : AfterCap true v true a) (j : ℕ)
      (tail : (a.beforeLastThree (2^(j+2)-4)).Stage false false t) :
      BackStep (false,t) (true,s)

theorem backStep_iff (h : Backing five s) :
    anchors.Ranked s ↔ ∀ y, BackStep y (five,s) → anchors.Ranked y.2 := by
  rw [backed_iff_unpack h]
  constructor
  · intro all y e
    cases e with
    | direct p e => exact (afterCap_iff _ p.bound).mp (all _ p) _ _ e
    | @switch s v a t p e j tail =>
      have r := (afterCap_iff _ p.bound).mp (all _ p) _ _ e
      have b := fourBound_of_bound (a.beforeLastThree_bounded (e.side_case p.bound).2 (2^(j+2)-4))
      exact (seven_iff_stage b false).mp ((side_iff_seven a).mp r j) _ _ tail
  · intro all v p
    apply (afterCap_iff _ p.bound).mpr
    rintro (_|_) a e
    · exact all _ (.direct p e)
    · obtain ⟨rfl,b⟩ := e.side_case p.bound
      apply (side_iff_seven a).mpr
      intro j
      apply (seven_iff_stage (fourBound_of_bound (a.beforeLastThree_bounded b _)) false).mpr
      rintro (_|_) t tail
      · exact all _ (.switch p e j tail)
      · exact False.elim (Bool.false_ne_true (tail.side_case
          (fourBound_of_bound (a.beforeLastThree_bounded b _))).1)

end EscapeSite
end LogicUnity.Lanes.AstraA6
