import LogicUnity.CrossRepo.RawLiteralReach
import Mathlib.SetTheory.Ordinal.Rank
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint
import LogicUnity.CrossRepo.BOFixedPoint

/-! Retain the paid successor steps of an actual raw run. Traversal to the
next paid step is recorded as a finite, decidably checkable transcript.
Neither same-rank limits nor long deterministic relays spend a turn. -/
namespace LogicUnity.CrossRepo.DotConeSuccessorTranscript
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach LogicUnity.Lanes.AstraA
open scoped Ordinal

abbrev O := Ordinal.{0}

def turn (p : Pat) (i : ℕ) : Option Pat :=
  (Encodable.decode (α := List ℕ) i).bind fun xs =>
    (walk rawStep p xs).bind fun q =>
      if Raw.case q = .successor then some q.dropLast else none

theorem turn_at {p q : Pat} {xs : List ℕ} (h : walk rawStep p xs = some q)
    (c : Raw.case q = .successor) :
    turn p (Encodable.encode xs) = some q.dropLast := by
  simp [turn,h,c]

theorem turn_spec {p q : Pat} {i : ℕ} (e : turn p i = some q) :
    ∃ xs t, walk rawStep p xs = some t ∧ Raw.case t = .successor ∧ q = t.dropLast := by
  unfold turn at e
  rcases Option.bind_eq_some_iff.mp e with ⟨xs,_,e⟩
  rcases Option.bind_eq_some_iff.mp e with ⟨t,ht,e⟩
  by_cases c : Raw.case t = .successor
  · exact ⟨xs,t,ht,c,by simpa [c,eq_comm] using e⟩
  · simp [c] at e

theorem call_rank_le {p q : Pat} {a : O} {i : ℕ}
    (r : HasRankRaw p a) (e : rawStep p i = some q) :
    ∃ b ≤ a, HasRankRaw q b := by
  cases r with
  | zero c => simp [rawStep,c] at e
  | del c h =>
    by_cases z : i = 0
    · have eq := Option.some.inj (by simpa only [rawStep,c,z,if_true] using e)
      exact ⟨_,le_rfl,eq ▸ h⟩
    · simp [rawStep,c,z] at e
  | succ c h =>
    by_cases z : i = 0
    · have eq := Option.some.inj (by simpa only [rawStep,c,z,if_true] using e)
      exact ⟨_,(lt_add_one _).le,eq ▸ h⟩
    · simp [rawStep,c,z] at e
  | trans c m h =>
    by_cases z : i = 0
    · have eq := Option.some.inj (by simpa only [rawStep,c,z,if_true,m] using e)
      exact ⟨_,le_rfl,eq ▸ h⟩
    · simp [rawStep,c,z] at e
  | lim f ts c e' r =>
    have h : E p (i+1) = some q := by simpa only [rawStep,c] using e
    have eq := Option.some.inj ((e' i).symm.trans h)
    exact ⟨f i,Ordinal.le_iSup _ _,eq ▸ r i⟩

theorem walk_rank_le {p q : Pat} {a : O} {xs : List ℕ}
    (r : HasRankRaw p a) (e : walk rawStep p xs = some q) :
    ∃ b ≤ a, HasRankRaw q b := by
  induction xs generalizing p a with
  | nil => exact ⟨a,le_rfl,(Option.some.inj e) ▸ r⟩
  | cons i xs ih =>
    rcases Option.bind_eq_some_iff.mp e with ⟨t,ht,rest⟩
    obtain ⟨b,hab,rb⟩ := call_rank_le r ht
    obtain ⟨d,hbd,rd⟩ := ih rb rest
    exact ⟨d,hbd.trans hab,rd⟩

theorem turn_rank_lt {p q : Pat} {a : O} {i : ℕ}
    (r : HasRankRaw p a) (e : turn p i = some q) :
    ∃ b < a, HasRankRaw q b := by
  obtain ⟨xs,t,ht,c,rfl⟩ := turn_spec e
  obtain ⟨b,le,h⟩ := walk_rank_le r ht
  cases h with
  | succ _ h => exact ⟨_,(lt_add_one _).trans_le le,h⟩
  | zero d | del d _ | trans d _ _ | lim _ _ d _ _ => rw [c] at d; cases d

/-- A genuinely localized inequality: only well-order labels of successor
transcripts from this root are needed. In between two paid turns, retain
the address and append to the unpaid prefix. -/
theorem rank_le_label {root : Pat} (label : List ℕ → O)
    (rise : ∀ s p q i, walk turn root s = some p → turn p i = some q →
      label (s++[i]) < label s)
    {p : Pat} {a : O} (r : HasRankRaw p a) :
    ∀ s q xs, walk turn root s = some q → walk rawStep q xs = some p → a ≤ label s := by
  induction r with
  | zero => exact fun _ _ _ _ _ => zero_le
  | @del p a c h ih =>
    intro s q xs sq xp
    apply ih s q (xs++[0]) sq
    simp [walk_append,xp,walk,rawStep,c]
  | @succ p a c h ih =>
    intro s q xs sq xp
    let i := Encodable.encode xs
    have e : turn q i = some p.dropLast := turn_at xp c
    have z : walk turn root (s++[i]) = some p.dropLast := by
      simp [walk_append,sq,e,walk]
    exact add_one_le_of_lt ((ih _ _ [] z rfl).trans_lt (rise s q _ i sq e))
  | @trans p p' a c m h ih =>
    intro s q xs sq xp
    apply ih s q (xs++[0]) sq
    simp [walk_append,xp,walk,rawStep,c,m]
  | @lim p f ts c e h ih =>
    intro s q xs sq xp
    refine Ordinal.iSup_le fun n => ih n s q (xs++[n]) sq ?_
    simp [walk_append,xp,walk,rawStep,c,e]


section Coding
variable {S : Type} (step : S → ℕ → Option S) (r : S → O)

noncomputable def cap (a : O) : O := ω^(a+1)
noncomputable def grain (a : O) : O := ω^a

theorem grain_pos (a : O) : 0 < grain a := opow_pos _ omega0_pos
theorem cap_pos (a : O) : 0 < cap a := opow_pos _ omega0_pos
theorem cap_eq (a : O) : cap a = grain a * ω := by
  simp [cap,grain,opow_add_one]

theorem cap_le_grain {a b : O} (lt : b < a) : cap b ≤ grain a :=
  opow_le_opow_right omega0_pos (add_one_le_of_lt lt)

def Address (p : S) := {xs : List ℕ // Live step p xs}
abbrev addressLT {p : S} (s t : Address step p) : Prop := KB s.val t.val

noncomputable def addressLabel : S → List ℕ → O
  | p, [] => cap (r p)
  | p, i::xs =>
    match step p i with
    | none => 0
    | some q => grain (r p) * (i : O) + addressLabel q xs

variable {Good : S → Prop}
  (desc : ∀ p q i, Good p → step p i = some q → Good q ∧ r q < r p)

include desc

theorem label_bounds {p : S} (g : Good p) :
    ∀ xs, Live step p xs →
      0 < addressLabel step r p xs ∧ addressLabel step r p xs ≤ cap (r p) := by
  intro xs
  induction xs generalizing p with
  | nil =>
    intro live
    exact ⟨cap_pos _,le_rfl⟩
  | cons i xs ih =>
    intro live
    cases e : step p i with
    | none => simp [Live,walk,e] at live
    | some q =>
      obtain ⟨gq,lt⟩ := desc p q i g e
      obtain ⟨hp,le⟩ := ih gq ((live_cons e).mp live)
      rw [addressLabel,e]
      refine ⟨hp.trans_le le_add_self,?_⟩
      calc
        _ ≤ grain (r p)*(i:O) + grain (r p) :=
          (isNormal_add_right _).monotone (le.trans (cap_le_grain lt))
        _ = grain (r p)*(i+1 : ℕ) := by rw [Nat.cast_succ,mul_add,mul_one]
        _ ≤ cap (r p) := by
          rw [cap_eq]
          exact (isNormal_mul_right (grain_pos _)).monotone (natCast_lt_omega0 _).le

theorem child_label_lt {p : S} (g : Good p) {i : ℕ} {xs : List ℕ}
    (live : Live step p (i::xs)) :
    addressLabel step r p (i::xs) < cap (r p) := by
  cases e : step p i with
  | none => simp [Live,walk,e] at live
  | some q =>
    obtain ⟨gq,lt⟩ := desc p q i g e
    obtain ⟨hp,le⟩ := label_bounds step r desc gq xs ((live_cons e).mp live)
    rw [addressLabel,e]
    calc
      _ ≤ grain (r p)*(i:O) + grain (r p) :=
        (isNormal_add_right _).monotone (le.trans (cap_le_grain lt))
      _ = grain (r p)*(i+1 : ℕ) := by rw [Nat.cast_succ,mul_add,mul_one]
      _ < cap (r p) := by
        rw [cap_eq]
        exact (isNormal_mul_right (grain_pos _)).strictMono (natCast_lt_omega0 _)

theorem label_strict {p : S} (g : Good p) {xs ys : List ℕ}
    (h : KB xs ys) (x : Live step p xs) (y : Live step p ys) :
    addressLabel step r p xs < addressLabel step r p ys := by
  induction h generalizing p with
  | beforeRoot i xs => exact child_label_lt step r desc g x
  | @earlier i j xs ys ij =>
    cases ei : step p i with
    | none => simp [Live,walk,ei] at x
    | some qi =>
      cases ej : step p j with
      | none => simp [Live,walk,ej] at y
      | some qj =>
        obtain ⟨gi,li⟩ := desc p qi i g ei
        obtain ⟨gj,lj⟩ := desc p qj j g ej
        obtain ⟨_,bi⟩ := label_bounds step r desc gi xs ((live_cons ei).mp x)
        obtain ⟨bj,_⟩ := label_bounds step r desc gj ys ((live_cons ej).mp y)
        rw [addressLabel,ei,addressLabel,ej]
        calc
          _ ≤ grain (r p)*(i:O) + grain (r p) :=
            (isNormal_add_right _).monotone (bi.trans (cap_le_grain li))
          _ = grain (r p)*(i+1 : ℕ) := by rw [Nat.cast_succ,mul_add,mul_one]
          _ ≤ grain (r p)*(j:O) :=
            (isNormal_mul_right (grain_pos _)).monotone (by exact_mod_cast ij)
          _ < grain (r p)*(j:O) + addressLabel step r qj ys :=
            by conv_lhs => rw [←add_zero (grain (r p)*(j:O))]
               exact (isNormal_add_right _).strictMono bj
  | @same i xs ys h ih =>
    cases e : step p i with
    | none => simp [Live,walk,e] at x
    | some q =>
      rw [addressLabel,e,addressLabel,e]
      exact (isNormal_add_right _).strictMono
        (ih (desc p q i g e).1 ((live_cons e).mp x) ((live_cons e).mp y))

theorem accessible {p : S} (g : Good p) : Acc (StepR step) p := by
  suffices ∀ a : O, ∀ p : S, Good p → r p = a → Acc (StepR step) p from
    this _ _ g rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro p g e
    refine .intro _ ?_
    rintro q ⟨i,m⟩
    obtain ⟨w,h⟩ := desc p q i g m
    exact ih (r q) (e ▸ h) q w rfl

theorem addressWellOrder {p : S} (g : Good p) : IsWellOrder (Address step p) (addressLT step) := by
  refine { wf := kb_wellFounded (accessible step r desc g), trichotomous := ?_ }
  intro x y hxy hyx
  rcases kb_trichotomy x.val y.val with h|h|h
  · exact (hxy h).elim
  · exact Subtype.ext h
  · exact (hyx h).elim

noncomputable def typeAt {p : S} (g : Good p) : O :=
  letI := addressWellOrder step r desc g
  Ordinal.type (addressLT (step:=step) (p:=p))

theorem type_le_cap_add_one {p : S} (g : Good p) :
    typeAt step r desc g ≤ cap (r p) + 1 := by
  letI := addressWellOrder step r desc g
  let f : Address step p → (cap (r p)+1).ToType := fun x =>
    Ordinal.ToType.mk ⟨addressLabel step r p x.val,
       (label_bounds step r desc g x.val x.property).2.trans_lt (lt_add_one _)⟩
  have h := (RelEmbedding.ofMonotone (r:=addressLT (step:=step) (p:=p))
      (s:=(· < ·)) f (fun x y h => Ordinal.ToType.mk.strictMono
        (label_strict step r desc g h x.property y.property))).ordinal_type_le
  simpa only [typeAt,Ordinal.type_toType] using h
end Coding


open DotBuchholzReference
open DotConeCompactRank

abbrev IsRanked (p : Pat) : Prop := ∃ a, HasRankRaw p a

noncomputable def rawValue (p : Pat) : O := by
  classical
  exact if t : ∃ a, HasRankRaw p a then Classical.choose t else 0

theorem rawValue_eq {p : Pat} {a : O} (r : HasRankRaw p a) :
    rawValue p = a := by
  have e : ∃ b,HasRankRaw p b := ⟨a,r⟩
  rw [rawValue,dif_pos e]
  exact hasRankRaw_unique (Classical.choose_spec e) r

theorem rawDescent (p q : Pat) (i : ℕ) (g : IsRanked p) (e : turn p i = some q) :
    IsRanked q ∧ rawValue q < rawValue p := by
  obtain ⟨a,r⟩ := g
  obtain ⟨b,lt,s⟩ := turn_rank_lt r e
  exact ⟨⟨b,s⟩,by rwa [rawValue_eq s,rawValue_eq r]⟩

noncomputable def turnType {p : Pat} (g : IsRanked p) : O := typeAt turn rawValue rawDescent g

theorem raw_rank_below_turnType {p : Pat} {a : O} (r : HasRankRaw p a) :
    a < turnType (p:=p) ⟨a,r⟩ := by
  letI := addressWellOrder turn rawValue rawDescent (p:=p) ⟨a,r⟩
  classical
  let label (s : List ℕ) : O :=
    if g : Live turn p s then Ordinal.typein (addressLT turn) ⟨s,g⟩ else 0
  have rise (s : List ℕ) (u v : Pat) (i : ℕ) (h : walk turn p s = some u)
      (e : turn u i = some v) : label (s++[i]) < label s := by
    have j : walk turn p (s++[i]) = some v := by simp [walk_append,h,e,walk]
    have a₀ : Live turn p s := by simp [Live,h]
    have a₁ : Live turn p (s++[i]) := by simp [Live,j]
    simp only [label,a₀,a₁,dif_pos,Ordinal.typein_lt_typein]
    exact kb_extension s i
  apply (rank_le_label label rise r [] p [] rfl rfl).trans_lt
  have live : Live turn p [] := by rfl
  simpa only [label,dif_pos live,turnType,typeAt] using
    (Ordinal.typein_lt_type (addressLT turn) (⟨[],live⟩ : Address turn p))

theorem turnType_upper {p : Pat} {a : O} (r : HasRankRaw p a) :
    turnType (p:=p) ⟨a,r⟩ ≤ cap a + 1 := by
  simpa only [turnType,rawValue_eq r] using
    (type_le_cap_add_one turn rawValue rawDescent (p:=p) ⟨a,r⟩)


theorem turnHeight_le {p : Pat} {a : O} (r : HasRankRaw p a)
    (h : Acc (StepR turn) p) : h.rank ≤ a := by
  induction h generalizing a with
  | intro p next ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun q => ?_
    obtain ⟨i,e⟩ := q.property
    obtain ⟨b,lt,s⟩ := turn_rank_lt r e
    exact succ_le_of_lt ((ih q.val q.property s).trans_lt lt)

theorem turnHeight_ge {p : Pat} {a : O} (r : HasRankRaw p a) :
    ∀ q xs, walk rawStep q xs = some p → ∀ h : Acc (StepR turn) q, a ≤ h.rank := by
  induction r with
  | zero => exact fun _ _ _ _ => zero_le
  | @del p a c h ih =>
    intro q xs xp acc
    apply ih q (xs++[0]) _ acc
    simp [walk_append,xp,walk,rawStep,c]
  | @succ p a c h ih =>
    intro q xs xp acc
    have e : StepR turn p.dropLast q := ⟨_,turn_at xp c⟩
    exact add_one_le_of_lt ((ih _ [] rfl (acc.inv e)).trans_lt (acc.rank_lt_of_rel e))
  | @trans p p' a c m h ih =>
    intro q xs xp acc
    apply ih q (xs++[0]) _ acc
    simp [walk_append,xp,walk,rawStep,c,m]
  | @lim p f ts c e h ih =>
    intro q xs xp acc
    refine Ordinal.iSup_le fun n => ih n q (xs++[n]) ?_ acc
    simp [walk_append,xp,walk,rawStep,c,e]

/-- The height of the compressed successor tree is not a relaxation:
it is exactly the original ordinal raw rank. -/
theorem turnHeight_exact {p : Pat} {a : O} (r : HasRankRaw p a)
    (h : Acc (StepR turn) p) : h.rank = a :=
  le_antisymm (turnHeight_le r h) (turnHeight_ge r _ [] rfl h)

def compactRaw (m : ℕ) : Pat := BOGainLimit.compact (2^(m+1))
noncomputable def H (m : ℕ) : O := height (fundamentalTree m)
theorem compactRaw_rank (m : ℕ) : HasRankRaw (compactRaw m) (mass (H m)) :=
  exact_compact _

noncomputable def transcriptType (m : ℕ) : O :=
  turnType ⟨_,compactRaw_rank m⟩

theorem transcript_sandwich (m : ℕ) :
    mass (H m) < transcriptType m ∧ transcriptType m ≤ cap (mass (H m)) + 1 :=
  ⟨raw_rank_below_turnType (compactRaw_rank m),turnType_upper (compactRaw_rank m)⟩


theorem transcript_cut_iff (m n : ℕ) :
    transcriptType m < index (level n) ↔ H m < index (level n) := by
  let L := index (level n)
  have fixed : ω^L = L := ConeBuchholzLower.E_index_level n
  have massFixed : mass L = L := by
    change ω^(ω^L) = L
    rw [fixed,fixed]
  have pos : 0 < L := by rw [←fixed]; exact opow_pos _ omega0_pos
  have limit : IsSuccLimit L := by
    rw [←fixed]
    exact isSuccLimit_opow_left isSuccLimit_omega0 pos.ne'
  change transcriptType m < L ↔ H m < L
  rw [←mass_normal.strictMono.lt_iff_lt (a:=H m) (b:=L),massFixed]
  constructor
  · exact fun h => (transcript_sandwich m).1.trans h
  · intro h
    have mid : mass (H m)+1 < L := by
      simpa only [succ_eq_add_one] using limit.succ_lt h
    have end' : cap (mass (H m)) < L := by
      rw [cap,←fixed]
      exact (isNormal_opow one_lt_omega0).strictMono mid
    exact (transcript_sandwich m).2.trans_lt (by
      simpa only [succ_eq_add_one] using limit.succ_lt end')

/-- No stronger assumption about raw limit children is needed. A bound for
each effective successor-transcript well-order in a finite Carlson level
is equivalent to CONE Up, even pointwise in the chosen level. -/
theorem cone_up_iff :
    (∀ m, ∃ n, H m < index (level n)) ↔
    (∀ m, ∃ n, transcriptType m < index (level n)) :=
  ⟨fun h m => let ⟨n,e⟩ := h m; ⟨n,(transcript_cut_iff m n).2 e⟩,
   fun h m => let ⟨n,e⟩ := h m; ⟨n,(transcript_cut_iff m n).1 e⟩⟩

#print axioms turn_at
#print axioms turn_rank_lt
#print axioms rank_le_label
#print axioms turnHeight_exact
#print axioms transcript_sandwich
#print axioms transcript_cut_iff
#print axioms cone_up_iff
end LogicUnity.CrossRepo.DotConeSuccessorTranscript

