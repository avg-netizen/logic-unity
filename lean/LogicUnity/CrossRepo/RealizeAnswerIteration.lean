import LogicUnity.CrossRepo.RealizeQiCompletion

/-!
# Iterating the completed row

Translate the same chart at each stage. The next critical point is the
answer to the current request. The transition is the map that answered it.
These are maps of the full ultrapower, not inclusions of arity stages.
-/
namespace LogicUnity.CrossRepo.RealizeAnswerIteration

open RealizeSlotApplication RealizeSlotLimit RealizeQiCompletion
open SubtleOmega TriplesMeasureSeeds CompletionLos ImageMover AlgebraGappedShift

def offset (b : ℕ) (f : Slot) (i : ℕ) := if i < b then i else b + f (i-b)

theorem offset_at (b : ℕ) (f : Slot) (i : ℕ) : offset b f (b+i) = b + f i := by
  simp [offset]

theorem offset_mono {f : Slot} (h : StrictMono f) (b : ℕ) : StrictMono (offset b f) := by
  intro x y l
  by_cases e : x < b
  · simp only [offset]; split_ifs <;> omega
  have t := h (show x-b < y-b by omega)
  simp only [offset]; split_ifs <;> omega

theorem offset_app (b : ℕ) (f g : Slot) (c : ℕ) :
    app (offset b f) (offset b g) (b+c) = offset b (app f g c) := by
  funext i
  simp only [app,offset_at]
  simp only [offset,app]
  split_ifs <;> omega

theorem offset_intertwines {f g : Slot} {c : ℕ} (b : ℕ) (h : Intertwines f g c) :
    Intertwines (offset b f) (offset b g) (b+c) := by
  intro x
  rw [offset_app]
  by_cases l : x < b
  · simp [offset,l]
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
  simp only [offset_at,h y]

theorem r_formula (i : ℕ) : r i = if i < 8 then i+4 else i+6 := by
  rw [r_eq,twice,generator_profile.r]
  simp only [generator]
  split_ifs <;> omega

def move (n : ℕ) := offset (7*n) r

theorem move_crit (n : ℕ) : Critical (move n) (7*n) := by
  refine ⟨offset_mono r_crit.1 _,fun i l => if_pos l,?_⟩
  simp [move,offset,r_formula]

theorem move_bound (n i : ℕ) : move n i ≤ i + 6 := by
  simp only [move,offset,r_formula]; split_ifs <;> omega

theorem move_is_application (n : ℕ) :
    move n = app (offset (7*n) k) (offset (7*n) j) (7*n) ∧
    Intertwines (offset (7*n) k) (offset (7*n) j) (7*n) := by
  exact ⟨(offset_app (7*n) k j 0).symm,offset_intertwines (7*n) k_r⟩

/-- A slot travels at most six positions per step. The next critical
slot advances by seven, so this recursive computation always stops. -/
def settle (n i : ℕ) : ℕ :=
  if i < 7*n then i else settle (n+1) (move n i)
termination_by i+1 - 7*n
decreasing_by have := move_bound n i; omega

theorem settle_fix (n i : ℕ) (l : i < 7*n) : settle n i = i := by
  rw [settle,if_pos l]

theorem settle_step (n i : ℕ) : settle (n+1) (move n i) = settle n i := by
  by_cases l : i < 7*n
  · rw [(move_crit n).2.1 _ l,settle_fix n _ l,settle_fix _ _ (by omega)]
  · conv_rhs => rw [settle,if_neg l]

private theorem settle_lt (n i t : ℕ) (l : i < t) : settle n i < settle n t := by
  by_cases e : t < 7*n
  · rw [settle_fix _ _ (l.trans e), settle_fix _ _ e]
    exact l
  rw [← settle_step n i,← settle_step n t]
  exact settle_lt (n+1) _ _ ((move_crit n).1 l)
termination_by t+1 - 7*n
decreasing_by have := move_bound n t; omega

theorem settle_mono (n : ℕ) : StrictMono (settle n) := fun _ _ => settle_lt n _ _

/-- Below seven, even a compatible family of strictly increasing slot
maps into the natural numbers is impossible. -/
theorem no_small_stride (d : ℕ) (hd : d ≤ 6) (e : ℕ → Slot)
    (inc : ∀ n, StrictMono (e n))
    (compat : ∀ n i, e (n+1) (offset (d*n) r i) = e n i) : False := by
  have eq (n : ℕ) : e n (8+6*n) = e 0 8 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have l := Nat.mul_le_mul_right n hd
      have a : offset (d*n) r (8+6*n) = 8+6*(n+1) := by
        simp only [offset,r_formula]; split_ifs <;> omega
      rw [← a, compat, ih]
  let n := e 0 8
  have h : 8+6*n ≤ e n (8+6*n) := (inc n).id_le _
  rw [eq] at h
  change 8+6*n ≤ n at h
  omega

universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

def transition (n : ℕ) := shift U (move n) (move_crit n).1
def intoLimit (n : ℕ) := shift U (settle n) (settle_mono n)
def translate (n : ℕ) := shift U (7*n + ·) (show StrictMono (7*n + ·) from
  fun _ _ l => Nat.add_lt_add_left l _)

local notation "s" => seed (M:=U)

theorem square_limit (n : ℕ) (x : IterUlt U) :
    intoLimit U (n+1) (transition U n x) = intoLimit U n x := by
  unfold intoLimit transition
  rw [← shift_comp]
  have e : settle (n+1) ∘ move n = settle n := funext (settle_step n)
  congr 1

theorem square_answer (n : ℕ) (x : IterUlt U) :
    transition U n (translate U n x) = translate U n (Rmap U x) := by
  unfold transition translate Rmap
  rw [← shift_comp,← shift_comp]
  have e : move n ∘ (7*n + ·) = (7*n + ·) ∘ r := funext (offset_at (7*n) r)
  congr 1

theorem stable (n : ℕ) {x : IterUlt U} (l : x < s (7*n)) :
    transition U n x = x ∧ intoLimit U n x = x :=
  ⟨shift_fix_lt_seed U _ _ _ (move_crit n).2.1 l,
    shift_fix_lt_seed U _ _ _ (settle_fix n) l⟩

private theorem later {Y : Type v} (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (transition U n x) = F n x)
    (n m : ℕ) (le : n ≤ m) (x : IterUlt U) (hx : x < s (7*n)) : F m x = F n x := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m l ih =>
    have e := compat m x
    rw [(stable U m (hx.trans_le ((seed_strictMono U).monotone (by omega)))).1] at e
    exact e.trans ih

private theorem propagate {Y : Type v} (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (transition U n x) = F n x)
    (G : IterUlt U → Y) (e : ∀ n x, x < s (7*n) → G x = F n x)
    (n i : ℕ) (x : IterUlt U) (hx : x < s i) :
    G (intoLimit U n x) = F n x := by
  by_cases l : i ≤ 7*n
  · have low := hx.trans_le ((seed_strictMono U).monotone l)
    rw [(stable U n low).2]
    exact e n x low
  have lt : transition U n x < s (move n i) := by
    rw [← shift_seed U _ (move_crit n).1]
    exact shift_strictMono U _ _ hx
  rw [← square_limit,← compat n x]
  exact propagate F compat G e (n+1) (move n i) _ lt
termination_by i - 7*n
decreasing_by have := move_bound n i; omega

/-- Universal property of the sequential direct limit of the full
ultrapowers with the nonidentity answer maps as bonding maps. -/
theorem answer_limit {Y : Type v} (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (transition U n x) = F n x) :
    ∃! G : IterUlt U → Y, ∀ n x, G (intoLimit U n x) = F n x := by
  obtain ⟨G,e,_⟩ := direct_limit U (fun n x => F n x.val)
    (fun m n h x => later U F compat m n h x.val
      (lt_of_lt_of_le x.2 ((seed_strictMono U).monotone (by omega))))
  have fix : ∀ n x, x < s (7*n) → G x = F n x := by
    intro n x hx
    exact (e (7*n) ⟨x,hx⟩).trans (later U F compat n (7*n) (by omega) x hx)
  have all : ∀ n x, G (intoLimit U n x) = F n x := by
    intro n x
    obtain ⟨i,hi⟩ := exhaustive U x
    exact propagate U F compat G fix n i x hi
  refine ⟨G,all,?_⟩
  intro H h
  funext x
  obtain ⟨n,hn⟩ := exhaustive U x
  have l : x < s (7*n) := hn.trans_le ((seed_strictMono U).monotone (by omega))
  have eq := (h n x).trans (all n x).symm
  rwa [(stable U n l).2] at eq

variable [WellFoundedLT Ω]

theorem stage_mover (n : ℕ) : MoverI (transition U n) (s (7*n)) :=
  shift_moverI U _ _ (move_crit n).2.1 (move_crit n).2.2

/-- The actual answer is the next critical point. -/
theorem stage_answer (n : ℕ) :
    let A := translate U n
    let us := (request U).map A
    us ≠ [] ∧
    us.map (transition U n) = [s (7*(n+1))] ∧
    Completed U (A (s 8)) ((row U).map A) us (us.map (transition U n)) := by
  intro A us
  have e : us.map (transition U n) = ((request U).map (Rmap U)).map A := by
    dsimp only [us,A]
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => square_answer U n x
  rw [e]
  refine ⟨by simp [us,request],?_,?_⟩
  · rw [(inserted U).1]
    simp only [A,translate,List.map_cons,List.map_nil,shift_seed]
    rw [Nat.mul_succ]
  · have H := (shift_answer (show StrictMono (7*n + ·) from fun _ _ l => Nat.add_lt_add_left l _)
      (s 8) (row U) (request U) ((request U).map (Rmap U)) 2).mpr (actual_completion U).2.2
    unfold Completed
    simp only [us,List.length_map]
    exact H

theorem limit_facts (n : ℕ) (xs : List (IterUlt U)) (l : ℕ) :
    SubtleOmega.Fact (xs.map (intoLimit U n)) l ↔ SubtleOmega.Fact xs l :=
  fact_shift (settle_mono n) _ _


/-- The copy step is also a translated mover on every stage. -/
def copyAt (n : ℕ) := shift U (offset (7*n) copySlot) (offset_mono copy_critical.1 _)

omit [WellFoundedLT Ω] in
theorem stage_copy (n : ℕ) :
    let A := translate U n
    (([0,1,2,3,4].map (chart U 9)).map A).map (copyAt U n) =
      ([0,1,3,4,5].map (chart U 8)).map A := by
  intro A
  have e : copyAt U n ∘ A = A ∘ Copy U := by
    funext x
    dsimp only [Function.comp_apply,A,copyAt,translate,Copy]
    rw [← shift_comp,← shift_comp]
    have eq : offset (7*n) copySlot ∘ (7*n + ·) = (7*n + ·) ∘ copySlot :=
      funext (offset_at (7*n) copySlot)
    congr 1
  rw [← (copy_commutes U).2.1,List.map_map (f:=A),e,List.map_map (f:=Copy U)]

omit [WellFoundedLT Ω] in
theorem intoLimit_mono (n : ℕ) : StrictMono (intoLimit U n) :=
  shift_strictMono _ _ _

/-- Both the copy and the nonempty answer survive passage to the limit.
The two embeddings at n and n+1 need not agree on the same seed. -/
theorem limit_witness (n : ℕ) :
    let A := translate U n
    let L := intoLimit U n
    let xs := (row U).map A
    let us := (request U).map A
    let ys := us.map (transition U n)
    ((([0,1,2,3,4].map (chart U 9)).map A).map (copyAt U n)).map L = xs.map L ∧
    ReqAt (xs.map L) 2 (us.map L) ∧
    ys.map L = [L (s (7*(n+1)))] ∧
    Completed U (L (A (s 8))) (xs.map L) (us.map L) (ys.map L) ∧
    ys.map (intoLimit U (n+1)) = us.map L := by
  intro A L xs us ys
  have h := stage_answer U n
  have mono : StrictMono (L ∘ A) :=
    (intoLimit_mono U n).comp (shift_strictMono U _ _)
  have keep : Keeps (row U ++ request U) (L ∘ A) :=
    fun _ _ _ _ => mono.lt_iff_lt.symm
  refine ⟨congrArg (List.map L) (stage_copy U n),?_,?_,?_,?_⟩
  · dsimp only [xs,us]
    rw [List.map_map,List.map_map]
    exact (keep.reqAt (fun _ m => List.mem_append_left _ m)
      (fun _ m => List.mem_append_right _ m) 2).mpr (actual_completion U).2.1
  · exact congrArg (List.map L) h.2.1
  · unfold Completed
    rw [List.length_map]
    exact (shift_answer (settle_mono n) (A (s 8)) xs us ys 2).mpr h.2.2
  · dsimp only [ys]
    rw [List.map_map]
    exact List.map_congr_left fun x _ => square_limit U n x

omit [WellFoundedLT Ω] in
/-- Strides below six cannot even map the tower coherently into a
well-order by strictly monotone maps. At six the slot obstruction above
still applies, but this stronger conclusion is not asserted. -/
theorem descending_obstruction {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
    (d : ℕ) (hd : d < 6) (e : ℕ → IterUlt U → Y) (inc : ∀ n, StrictMono (e n))
    (compat : ∀ n x, e (n+1) (shift U (offset (d*n) r) (offset_mono r_crit.1 _) x) =
      e n x) : False := by
  let w (n : ℕ) := e n (s (8+d*n))
  have down (n : ℕ) : w (n+1) < w n := by
    dsimp only [w]
    rw [← compat n,shift_seed]
    apply inc
    apply seed_strictMono
    simp only [offset,r_formula,Nat.mul_succ]
    split_ifs <;> omega
  obtain ⟨n,hn⟩ := (wellFounded_lt (α:=Y)).has_min (Set.range w) ⟨w 0,0,rfl⟩
  obtain ⟨⟨m,rfl⟩,minimal⟩ := hn
  exact minimal _ ⟨m+1,rfl⟩ (down m)

end LogicUnity.CrossRepo.RealizeAnswerIteration

#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.offset_app
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.move_is_application
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.stage_mover
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.stage_answer
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.square_limit
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.answer_limit
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.limit_facts
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.limit_witness
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.no_small_stride
#print axioms LogicUnity.CrossRepo.RealizeAnswerIteration.descending_obstruction
