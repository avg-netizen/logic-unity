import LogicUnity.CrossRepo.RoadClosureICofinal
/-! Second reading of `RoadClosureICofinal`. Scratch, no module: `gap_iff_broken` and `eq_iff_heads_kept` in other words, derived from them. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadCofinal
open SubtleOmega ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open GeminiClosureIPosCoreLastCut RoadClosureIHead RoadClosureICofinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-- m keeps the truth value of the row (xs,l). -/
def Keeps (m : Ω → Ω) (xs : List Ω) (l : ℕ) : Prop := Fact xs l ↔ Fact (xs.map m) l
/-- m is increasing on F and keeps every row over F. -/
def Signed (F : Finset Ω) (m : Ω → Ω) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x < y → m x < m y) ∧ ∀ xs l, (∀ x ∈ xs, x ∈ F) → Keeps m xs l
/-- m leaves the points of F below s where they are and puts the others between t and s. -/
def Moves (s : Ω) (F : Finset Ω) (t : Ω) (m : Ω → Ω) : Prop :=
  (∀ x ∈ F, x < s → m x = x) ∧ ∀ x ∈ F, s ≤ x → t < m x ∧ m x < s
/-- F can be moved below s: signed, with the points below s fixed. -/
def Movable (s : Ω) (F : Finset Ω) : Prop := ∃ m, Signed F m ∧ (∀ x ∈ F, x < s → m x = x) ∧ ∀ x ∈ F, m x < s

/-- S = K in plain words. -/
theorem target : S = K ↔ ∀ F : Finset Ω, Movable S F :=
  (stageOneI_eq_leastCoreI_iff reg).trans (forall_congr' fun _ => exists_congr fun _ =>
    ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩)
theorem gap : S < K ↔ ∃ F : Finset Ω, ¬Movable S F := by
  rw [(stageOneI_le_leastCoreI reg).lt_iff_ne,ne_eq,target,not_forall]

theorem above_finite {F : Finset Ω} (h : ∀ x ∈ F, x < S) : ∃ t < S, ∀ x ∈ F, x ≤ t := by
  classical
  have n : (insert (botI reg) F).Nonempty := Finset.insert_nonempty _ _
  refine ⟨_,(Finset.max'_lt_iff _ n).mpr fun x i => ?_,fun x i => Finset.le_max' _ x (Finset.mem_insert_of_mem i)⟩
  rcases Finset.mem_insert.mp i with rfl | i
  · exact botI_lt_stageOneI reg
  · exact h x i

/-- One point t in place of a finite set, in both definitions. -/
theorem limit_iff : CutLimit S ↔ ∀ t < S, ∃ q, t < q ∧ q < S ∧ Cut q := by
  constructor
  · intro v t h
    obtain ⟨q,a,b,c⟩ := v {t} (by simpa)
    exact ⟨q,b t (by simp),a,c⟩
  · intro h F lo
    obtain ⟨t,a,b⟩ := above_finite reg lo
    obtain ⟨q,c,d,e⟩ := h t a
    exact ⟨q,d,fun x i => (b x i).trans_lt c,e⟩
/-- true with last point arbitrarily late below S -/
def LateTrue (ys : List Ω) (l : ℕ) : Prop := ∀ t < S, ∃ y, t < y ∧ y < S ∧ Fact (ys ++ [y]) l
theorem recurs_iff {ys : List Ω} {l : ℕ} : Recurs S ys l ↔ LateTrue reg ys l := by
  constructor
  · intro r t h
    obtain ⟨y,a,b,c⟩ := r.above h
    exact ⟨y,b,a,c⟩
  · intro h F lo
    obtain ⟨t,a,b⟩ := above_finite reg lo
    obtain ⟨y,c,d,e⟩ := h t a
    exact ⟨y,d,fun x i => (b x i).trans_lt c,e⟩

/-- **`gap_iff_broken` in other words.** Cuts arbitrarily late below S. Then some finite F cannot be moved below S iff some row is false with last point S and true with last point arbitrarily late below S. -/
theorem mine_gap (cof : ∀ t < S, ∃ q, t < q ∧ q < S ∧ Cut q) :
    (∃ F : Finset Ω, ¬Movable S F) ↔ ∃ ys l, ¬Fact (ys ++ [S]) l ∧ LateTrue reg ys l := by
  rw [← gap,gap_iff_broken reg ((limit_iff reg).mpr cof)]
  simp only [Broken,recurs_iff,and_comm]
/-- It gives the theorem back. -/
theorem back_gap (v : CutLimit S) : S < K ↔ ∃ ys l, Broken reg ys l := by
  rw [gap,mine_gap reg ((limit_iff reg).mp v)]
  simp only [Broken,recurs_iff,and_comm]

/-- With cuts cofinal below S, "arbitrarily late" is "at every late place". -/
theorem broken_all (v : CutLimit S) {ys : List Ω} {l : ℕ} : Broken reg ys l ↔
    ¬Fact (ys ++ [S]) l ∧ ∃ t < S, ∀ y, t < y → y < S → Fact (ys ++ [y]) l := by
  constructor
  · rintro ⟨r,n⟩
    obtain ⟨q,a,b,c⟩ := v ys.toFinset fun x i => r.below x (List.mem_toFinset.mp i)
    exact ⟨n,q,a,fun y h k => recurs_all reg c (fun x i => b x (List.mem_toFinset.mpr i)) r h.le k⟩
  · rintro ⟨n,t,a,h⟩
    refine ⟨(recurs_iff reg).mpr fun s b => ?_,n⟩
    obtain ⟨q,c,d,_⟩ := (limit_iff reg).mp v _ (max_lt a b)
    exact ⟨q,(le_max_right _ _).trans_lt c,d,h q ((le_max_left _ _).trans_lt c) d⟩
/-- Short rows are never broken: true rows there are only a matter of order. -/
theorem broken_len {ys : List Ω} {l : ℕ} (b : Broken reg ys l) : 0 < l ∧ l + 1 ≤ ys.length := by
  refine ⟨b.1.shape.2.1,?_⟩
  by_contra! h
  exact b.2 ((fact_iff_shape_of_len_lt (by simpa using h)).mpr b.1.shape)
/-- For S a positive core the other mixture does not occur: true at S gives true arbitrarily late below S. -/
theorem no_reverse (c : PosCoreI S) {ys : List Ω} {l : ℕ} (h : Fact (ys ++ [S]) l) : LateTrue reg ys l :=
  (recurs_iff reg).mp (recurs c h)
/-- For S a positive core, with or without cuts: a broken row with head p is the same as a request that escapes at p. -/
theorem escape_broken (c : PosCoreI S) {p : Ω} (h : p < S) : EscapeAt S p ↔ ∃ ys l, ys.head? = some p ∧ Broken reg ys l := by
  rw [escape_iff c h]
  unfold ClosedHead
  push Not
  exact ⟨fun ⟨ys,l,a,b,d⟩ => ⟨ys,l,a,b,d⟩,fun ⟨ys,l,a,b,d⟩ => ⟨ys,l,a,b,d⟩⟩

/-- The demand on m: rows with all points from S on, and rows whose first point is a positive core below S or has S as second next positive stage. -/
def Good (F : Finset Ω) (t : Ω) (m : Ω → Ω) : Prop :=
  Moves S F t m ∧ Signed (F.filter (S ≤ ·)) m ∧
    ∀ p xs l, (∀ x ∈ p :: xs, x ∈ F) → p < S → (PosCoreI p ∨ posNext (posNext p) = S) → Keeps m (p :: xs) l
theorem good_iff {F : Finset Ω} {t : Ω} : (∃ m, Good reg F t m) ↔ ∃ g, Late reg F t g ∧
    ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → (PosCoreI p ∨ posNext (posNext p) = S) →
      (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  constructor
  · rintro ⟨m,⟨fix,hi⟩,⟨o,k⟩,r⟩
    refine ⟨m,⟨⟨o,fun _ _ j => ((botI_le reg _).not_gt j).elim,k⟩,hi⟩,fun xs l p i e j c => ?_⟩
    have eq : xs.map (low reg m) = xs.map m := List.map_congr_left fun x h => by
      unfold low; split_ifs with u
      · exact (fix x (i x h) u).symm
      · rfl
    obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp e
    rw [eq]; exact r p w l i j c
  · rintro ⟨g,⟨⟨o,_,k⟩,hi⟩,r⟩
    have up {x : Ω} (h : S ≤ x) : low reg g x = g x := if_neg h.not_gt
    refine ⟨low reg g,⟨fun x _ j => if_pos j,fun x i j => by rw [up j]; exact hi x i j⟩,⟨fun x i y j h => ?_,fun xs l h => ?_⟩,
      fun p xs l i j c => r _ l p i rfl j c⟩
    · rw [up (Finset.mem_filter.mp i).2,up (Finset.mem_filter.mp j).2]; exact o x i y j h
    · unfold Keeps
      rw [List.map_congr_left fun x i => up (Finset.mem_filter.mp (h x i)).2]; exact k xs l h
/-- **`eq_iff_heads_kept` in other words.** S a positive core, nothing asked of cuts. -/
theorem mine_heads (c : PosCoreI S) : (∀ F : Finset Ω, Movable S F) ↔ ∀ F : Finset Ω, ∀ t < S, ∃ m, Good reg F t m :=
  (target reg).symm.trans ((eq_iff_heads_kept reg c).trans
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => (good_iff reg).symm))
theorem back_heads (c : PosCoreI S) : S = K ↔ ∀ F : Finset Ω, ∀ t < S, ∃ g, Late reg F t g ∧
    ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → (PosCoreI p ∨ posNext (posNext p) = S) →
      (Fact xs l ↔ Fact (xs.map (low reg g)) l) :=
  (target reg).trans ((mine_heads reg c).trans
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => good_iff reg))
/-- In class I (`stageJump` = S) the second kind of head does not occur, and the older form for all F comes out; no cuts needed. -/
theorem class_one (j : stageJump reg = S) : S = K ↔ ∀ F : Finset Ω, ∀ t < S, ∃ g, Late reg F t g ∧
    ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → PosCoreI p → (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  have two := (stageJump_eq_stageOneI_iff reg).mp j
  rw [eq_iff_heads_kept reg ((posCoreI_stageOneI_iff_forall_posNext_le reg).mpr fun z h => (two z h).le)]
  refine forall_congr' fun F => forall_congr' fun t => forall_congr' fun _ => exists_congr fun g => and_congr_right fun _ => ?_
  exact ⟨fun h xs l p a b d e => h xs l p a b d (.inl e),
    fun h xs l p a b d e => h xs l p a b d (e.resolve_right (two _ (two p d)).ne)⟩
/-- S = K with cuts cofinal: every late enough map is itself a signed map of all of F below S. -/
theorem all_late (v : CutLimit S) (e : S = K) (F : Finset Ω) : ∃ t < S, ∀ g, Late reg F t g → Signed F (low reg g) := by
  obtain ⟨t,a,h⟩ := (eq_iff_every_late_copy reg v).mp e F
  obtain ⟨s,b,k⟩ := changed_head reg (v.positive reg (signed_stage_cofinal reg)) F
  refine ⟨max s t,max_lt b a,fun g i => ?_⟩
  have j {r : Ω} (l : r ≤ max s t) : Late reg F r g := ⟨i.1,fun y m n => ⟨l.trans_lt (i.2 y m n).1,(i.2 y m n).2⟩⟩
  exact ⟨(k g (j (le_max_left _ _))).1,h g (j (le_max_right _ _))⟩

#print axioms mine_gap
#print axioms back_gap
#print axioms broken_all
#print axioms broken_len
#print axioms escape_broken
#print axioms mine_heads
#print axioms back_heads
#print axioms class_one
#print axioms all_late
end LogicUnity.CrossRepo.ReadCofinal

open Lean in
/-- Theorems from modules by Dot and Gemini that occur in the proofs themselves. -/
def used (own : Name) : CoreM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdx? own | throwError "no module"
  for n in env.header.moduleData[i.toNat]!.constNames do
    let some c := env.find? n | continue
    let some v := c.value? (allowOpaque := true) | continue
    let mut out : Array String := #[]
    for u in v.getUsedConstants do
      if let some j := env.getModuleIdxFor? u then
        let m := (env.header.moduleNames[j.toNat]!).getString!
        if m.startsWith "Dot" || m.startsWith "Gemini" then out := out.push s!"{u.getString!} ({m})"
    if out.size > 0 then IO.println s!"{n.getString!}: {out.toList}"
#eval used `LogicUnity.CrossRepo.RoadClosureICofinal
