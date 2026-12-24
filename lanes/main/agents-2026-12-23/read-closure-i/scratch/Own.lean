import LogicUnity.CrossRepo.RoadClosureIHead
/-! Second reading of `RoadClosureICore` and `RoadClosureIHead`. Scratch, no module: the exact form in other words, derived from it, and which hypothesis is used where. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadClosureI
open SubtleOmega ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreCofinalLift
open GeminiClosureIPosCoreLastCut RoadClosureICore RoadClosureIHead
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
/-- Class I in plain words: for every z < S one b < S has room for positive copies of all finite sets that fix the points below z. -/
def ClassOne : Prop := ∀ z < S, ∃ b < S, PosCovers z b

theorem classOne_iff : ClassOne reg ↔ stageJump reg = S := by
  rw [stageJump_eq_stageOneI_iff]
  have c {z : Ω} (h : z < S) := posNext_spec reg (countable_below reg h)
  exact ⟨fun h z i => let ⟨b,j,k⟩ := h z i; ((c i).2.2.1 b k).trans_lt j,fun h z i => ⟨_,h z i,(c i).2.1⟩⟩

/-- S = K in plain words. -/
theorem target : S = K ↔ ∀ F : Finset Ω, ∃ m, Signed F m ∧ (∀ x ∈ F, x < S → m x = x) ∧ ∀ x ∈ F, m x < S :=
  (stageOneI_eq_leastCoreI_iff reg).trans (forall_congr' fun _ => exists_congr fun _ =>
    ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩)

/-- The two demands on m: rows with all points from S on, and rows whose first point is a positive core below S. -/
def Good (F : Finset Ω) (t : Ω) (m : Ω → Ω) : Prop :=
  Moves S F t m ∧ Signed (F.filter (S ≤ ·)) m ∧
    ∀ p xs l, (∀ x ∈ p :: xs, x ∈ F) → p < S → PosCoreI p → Keeps m (p :: xs) l

theorem good_iff {F : Finset Ω} {t : Ω} : (∃ m, Good reg F t m) ↔ ∃ g, Late reg F t g ∧
    ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → PosCoreI p → (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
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

/-- **The exact form in other words**, from `eq_iff_core_heads_kept`. -/
theorem mine (one : ClassOne reg) {a : Ω} (s : LastCut a S) :
    (∀ F : Finset Ω, ∃ m, Signed F m ∧ (∀ x ∈ F, x < S → m x = x) ∧ ∀ x ∈ F, m x < S) ↔
    ∀ F : Finset Ω, (∀ y ∈ F, a ≤ y) → ∀ t < S, ∃ m, Good reg F t m :=
  (target reg).symm.trans ((eq_iff_core_heads_kept reg ((classOne_iff reg).mp one) s).trans
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => (good_iff reg).symm))

/-! ### Which hypothesis is used where -/

/-- From left to right neither class I nor a last cut is needed. -/
theorem right_free (e : S = K) (F : Finset Ω) {t : Ω} (ht : t < S) : ∃ m, Good reg F t m := by
  classical
  obtain ⟨m,⟨o,k⟩,fix,lo⟩ := (target reg).mp e (insert t F)
  have im {x : Ω} (i : x ∈ F) : x ∈ insert t F := Finset.mem_insert_of_mem i
  have tm := Finset.mem_insert_self t F
  exact ⟨m,⟨fun x i => fix x (im i),fun x i j => ⟨(fix t tm ht).symm.trans_lt (o t tm x (im i) (ht.trans_le j)),lo x (im i)⟩⟩,
    ⟨fun x i y j => o x (im (Finset.mem_filter.mp i).1) y (im (Finset.mem_filter.mp j).1),
      fun xs l h => k xs l fun x i => im (Finset.mem_filter.mp (h x i)).1⟩,fun p xs l i _ _ => k _ l fun x j => im (i x j)⟩

/-- From right to left, for one F: class I only. The last cut serves to restrict the sets F. -/
theorem left_one (one : ClassOne reg) {F : Finset Ω} (h : ∀ t < S, ∃ m, Good reg F t m) :
    ∃ f, Copy S F f ∧ ∀ x ∈ F, f x < S := by
  by_contra! no
  obtain ⟨t,u,v⟩ := core_head_changes reg ((classOne_iff reg).mp one) no
  obtain ⟨g,q,r⟩ := (good_iff reg).mp (h t u)
  obtain ⟨xs,l,p,z,c⟩ := v g q
  exact z.changed (r xs l p z.mem z.head z.below c)

/-- So with all finite sets F the last cut can be left out. -/
theorem no_cut (one : ClassOne reg) : S = K ↔ ∀ F : Finset Ω, ∀ t < S, ∃ m, Good reg F t m :=
  ⟨fun e F _ ht => right_free reg e F ht,fun h => (stageOneI_eq_leastCoreI_iff reg).mpr fun F => left_one reg one (h F)⟩

/-- `Late` hides nothing: such copies always exist. If F has no positive core below S, the right side holds for F. -/
theorem no_core {F : Finset Ω} (n : ∀ p ∈ F, p < S → ¬PosCoreI p) {t : Ω} (ht : t < S) : ∃ m, Good reg F t m := by
  obtain ⟨g,h⟩ := late_exists reg F ht
  exact (good_iff reg).mpr ⟨g,h,fun xs _ p i e j c => (n p (i p (List.mem_of_head? e)) j c).elim⟩

/-- The hypothesis of `gained_row` can be met exactly if S < K. -/
theorem gap_iff : (∃ F : Finset Ω, ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x) ↔ S < K := by
  refine ⟨fun ⟨_,n⟩ => gap_of_no_copy reg n,fun h => ?_⟩
  by_contra! n
  exact h.ne ((stageOneI_eq_leastCoreI_iff reg).mpr n)

/-- The clause "below `stageJump`" in `HeadBelow` says no more than "below S". -/
theorem below_jump {p : Ω} (c : PosCoreI p) : p < stageJump reg ↔ p < S :=
  ⟨fun h => h.trans_le (stageJump_le_stageOneI reg),fun h => posCoreI_lt_stageJump reg h c⟩

/-- The last cut is itself a positive core, so core heads in [a,S) are there. -/
theorem cut_core {a : Ω} (s : LastCut a S) : PosCoreI a := s.positive reg

#print axioms mine
#print axioms right_free
#print axioms left_one
#print axioms no_cut
#print axioms no_core
#print axioms gap_iff
end LogicUnity.CrossRepo.ReadClosureI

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
#eval used `LogicUnity.CrossRepo.RoadClosureICore
#eval used `LogicUnity.CrossRepo.RoadClosureIHead
