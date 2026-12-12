import LogicUnity.Lanes.AstraA6.OwnerReset

/-! Exact power of a shift-invariant active suffix score at a full
owner reset. Only transitions between seven-row sources are compared. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
namespace EscapeSite
variable {d n : ℕ} {s t u v : EscapeSite d n} {x y : Bool}

theorem seven_active (s : EscapeSite d n) (x : Bool) :
    (s.seven x).activeRows = (fourMode x).front d s.v (s.v+4) := by
  let a := s.fourCap x
  have eq : a.v = s.v+4 := by cases x <;> rfl
  change ((fourMode x).cap a).activeRows = _
  rw [activeRows,cap_pre,cap_h,←a.size,Nat.add_sub_cancel,List.drop_left,a.size,eq]
  rw [show a.h = s.v from s.fourCap_h x]

/-- The three active rows include references to the previous owner.
Translate starting at that owner, four addresses below the current one. -/
theorem seven_translate (s t : EscapeSite d n) (x : Bool) (le : s.v ≤ t.v) :
    (t.seven x).activeRows =
      (s.seven x).activeRows.map (mapRow (sh s.v (t.v-s.v))) := by
  rw [seven_active,seven_active]
  have h := (fourMode x).front_shift_owner (s.fourCap x) (t.v-s.v)
  rw [fourCap_h,show (s.fourCap x).v = s.v+4 by cases x <;> rfl,
    show s.v+4+(t.v-s.v) = t.v+4 by omega,show s.v+(t.v-s.v) = t.v by omega] at h
  exact h.symm

/-- A score sees all active entries and tags. It ignores translation
of the local addresses when both sites have the same two-owner shape. -/
def LocalScore {α : Type*} (d n : ℕ) (f : Pat → α) : Prop :=
  ∀ s t : EscapeSite d n, ∀ x y : Bool, ∀ k : ℕ, t.v = s.v+k →
    (t.seven y).activeRows = (s.seven x).activeRows.map (mapRow (sh s.v k)) →
    f (s.seven x).activeRows = f (t.seven y).activeRows

theorem LocalScore.same {α : Type*} {f : Pat → α} (h : LocalScore d n f)
    (s t : EscapeSite d n) (x : Bool) :
    f (s.seven x).activeRows = f (t.seven x).activeRows := by
  rcases le_total s.v t.v with l|l
  · exact h s t x x _ (by omega : t.v = s.v+(t.v-s.v)) (seven_translate s t x l)
  exact (h t s x x _ (by omega : s.v = t.v+(s.v-t.v)) (seven_translate t s x l)).symm

def Resumes (d n : ℕ) (x y : Bool) : Prop :=
  ∃ s t : EscapeSite d n, s.FourBound ∧ t.FourBound ∧ Reset (t.seven y) (s.seven x)

def Scores {α : Type*} [Preorder α] (d n : ℕ) (f : Pat → α) : Prop :=
  LocalScore d n f ∧ ∀ s t : EscapeSite d n, ∀ x y, s.FourBound → t.FourBound →
    Reset (t.seven y) (s.seven x) → f (t.seven y).activeRows < f (s.seven x).activeRows

theorem Scores.orientation {α : Type*} [Preorder α] {f : Pat → α} (h : Scores d n f) :
    ∃ high : Bool, ∀ x y, Resumes d n x y → x = high ∧ y = !high := by
  by_cases any : ∃ x y, Resumes d n x y
  · obtain ⟨x,y,s,t,hs,ht,e⟩ := any
    have a := h.2 s t x y hs ht e
    rw [h.1.same t s y] at a
    refine ⟨x,?_⟩
    rintro i j ⟨u,v,hu,hv,r⟩
    have b := h.2 u v i j hu hv r
    rw [h.1.same u s i,h.1.same v s j] at b
    cases x <;> cases y <;> cases i <;> cases j <;>
      first | exact (lt_irrefl _ a).elim | exact (lt_irrefl _ b).elim |
        exact (a.not_ge b.le).elim | exact ⟨rfl,rfl⟩
  exact ⟨false,fun i j e => (any ⟨i,j,e⟩).elim⟩

def suffixMode (p : Pat) : Bool := decide ((p.map Prod.snd) = [3,1,2])

theorem suffixMode_seven (s : EscapeSite d n) (x : Bool) :
    suffixMode (s.seven x).activeRows = x := by
  rw [seven_active]
  cases x <;> rfl

theorem score_iff_orientation (d n : ℕ) :
    (∃ f : Pat → Ordinal.{0}, Scores d n f) ↔
    ∃ high : Bool, ∀ x y, Resumes d n x y → x = high ∧ y = !high := by
  refine ⟨fun ⟨_,h⟩ => h.orientation,?_⟩
  rintro ⟨high,h⟩
  refine ⟨fun p => if suffixMode p = high then 1 else 0,?_,?_⟩
  · intro s t x y k _ e
    rw [e]
    simp [suffixMode,List.map_map,Function.comp_def,mapRow]
  intro s t x y bs bt e
  obtain ⟨rfl,rfl⟩ := h x y ⟨s,t,bs,bt,e⟩
  simp only [suffixMode_seven]
  cases x <;> simp

/-- Three successive resets force two consecutive resumptions. No
translation-invariant score, even ordinal valued, can cover both. -/
theorem no_score_of_three (a : Reset t s) (b : Reset u t) (c : Reset v u) :
    ¬ ∃ f : Pat → Ordinal.{0}, Scores d n f := by
  intro h
  obtain ⟨high,H⟩ := (score_iff_orientation d n).mp h
  have src {s t : EscapeSite d n} (e : Reset t s) :
      ∃ p : EscapeSite d n, ∃ i, s = p.seven i ∧ p.FourBound := by
    obtain ⟨p,i,_,_,eq,_,bp,_⟩ := e
    exact ⟨p,i,eq,bp⟩
  obtain ⟨p,i,rfl,bp⟩ := src a
  obtain ⟨q,j,rfl,bq⟩ := src b
  obtain ⟨r,k,rfl,br⟩ := src c
  have A := H i j ⟨p,q,bp,bq,a⟩
  have B := H j k ⟨q,r,bq,br,b⟩
  have := B.1.symm.trans A.2
  cases high <;> contradiction

/-- Under the orientation test, only the first two resets can
contribute a new obligation. Stop at a site outside the source grammar. -/
def Outside (t : EscapeSite d n) : Prop :=
  ¬ ∃ u : EscapeSite d n, ∃ x, t = u.seven x ∧ u.FourBound

def EndReset (t s : EscapeSite d n) : Prop :=
  Outside t ∧ (Reset t s ∨ ∃ u, Reset t u ∧ Reset u s)

theorem endReset_iff (b : s.FourBound) (x : Bool)
    (score : ∃ f : Pat → Ordinal.{0}, Scores d n f) :
    anchors.Ranked (s.seven x) ↔ ∀ t, EndReset t (s.seven x) → anchors.Ranked t := by
  constructor
  · rintro hr _ ⟨_,h | ⟨_,a,b⟩⟩
    · exact h.forward hr
    · exact a.forward (b.forward hr)
  intro all
  apply (rank_iff_resets b x).mpr
  intro t a
  by_cases out : Outside t
  · exact all t ⟨out,Or.inl a⟩
  obtain ⟨v,y,rfl,hv⟩ := not_not.mp out
  apply (rank_iff_resets hv y).mpr
  intro u e
  by_cases stop : Outside u
  · exact all u ⟨stop,Or.inr ⟨_,e,a⟩⟩
  obtain ⟨w,z,rfl,hw⟩ := not_not.mp stop
  exact (rank_iff_resets hw z).mpr fun _ f => (no_score_of_three a e f score).elim

end EscapeSite
end LogicUnity.Lanes.AstraA6
