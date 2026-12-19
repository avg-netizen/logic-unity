import LogicUnity.CrossRepo.RealizeSlotLimit
import LogicUnity.CrossRepo.RawValidCallOrder

/-!
# A transient Qi step witnessed by application

Read the four-row input with a specified chart on a single normal measure.
The copy and the answer are separate shifts. The latter is obtained by
two applications of the least normalized generator, with doubled slots.
Positions 3 and 7 are the request and the new image, respectively.
-/

namespace LogicUnity.CrossRepo.RealizeQiCompletion

open LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeSlotApplication RealizeSlotLimit TriplesMeasureSeeds SubtleOmega
open ReflectionCertificates CompletionLos ReflectionCompletion ImageMover

def input : Pat := base ++ [([0,1,2,3,4],2),([2,3,4,5],1)]
def middle : Pat := base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2)]
def output : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3)]

theorem raw_step :
    Valid input ∧ «case» input = .M ∧ copied input = some middle ∧ Valid middle ∧
    fullcomp middle 4 = comp middle 4 [2] ∧ comp middle 4 [2] = output ∧
    M input = some output ∧ Valid output := by
  refine ⟨valid_iff_syntax.mpr ?_, rfl, rfl, valid_iff_syntax.mpr ?_,
    rfl,rfl,rfl,valid_iff_syntax.mpr ?_⟩ <;> decide

/-- The same first five slots, then the old top 9, copied top 8,
or a new slot 7 followed by the retained top 8. -/
def slots (top i : ℕ) := if i = 0 then 0 else if i ≤ 3 then i + 1 else
  if i = 4 then 6 else top + (i - 5)

theorem slots_mono {t : ℕ} (h : 7 ≤ t) : StrictMono (slots t) := by
  intro i j ij
  simp only [slots]; split_ifs <;> omega

def copySlot (i : ℕ) := if i < 3 then i else if i = 3 then 4 else i+2

theorem copy_critical : Critical copySlot 3 := by
  refine ⟨?_, fun _ h => if_pos h, by decide⟩
  intro i j ij
  simp only [copySlot]; split_ifs <;> omega

def j := twice generator
def k := app j j 0
def r := app k j 0
def q := app j r 0

theorem j_crit : Critical j 0 :=
  twice_critical (f:=generator) (c:=0) ⟨generator_profile.mono,by simp,by decide⟩
theorem k_crit : Critical k 2 := app_critical j_crit.1 j_crit
theorem r_crit : Critical r 0 := app_critical k_crit.1 j_crit
theorem q_crit : Critical q 2 := app_critical j_crit.1 r_crit

theorem k_eq : k = twice (K generator) := twice_app generator generator 0
theorem r_eq : r = twice (R generator) := by
  rw [r,k_eq]; exact twice_app (K generator) generator 0

theorem j_k : Intertwines j j 0 :=
  twice_intertwines generator_profile.intertwines.1
theorem k_r : Intertwines k j 0 := by
  rw [k_eq]; exact twice_intertwines generator_profile.intertwines.2.1
theorem j_q : Intertwines j r 0 := by
  rw [r_eq]; exact twice_intertwines generator_profile.intertwines.2.2.2.2.1

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

local notation "s" => seed (M := U)
local notation "Fct" => SubtleOmega.Fact

def chart (t : ℕ) := seed (M := U) ∘ slots t
def J := shift U j j_crit.1
def Kmap := shift U k k_crit.1
def Rmap := shift U r r_crit.1
def Qmap := shift U q q_crit.1
def Copy := shift U copySlot copy_critical.1

omit [WellFoundedLT Ω] in
theorem square (x : IterUlt U) :
    Kmap U (J U x) = J U (J U x) ∧
    Rmap U (Kmap U x) = Kmap U (J U x) ∧
    Qmap U (J U x) = J U (Rmap U x) :=
  ⟨(intertwines_iff U j_crit.1 j_crit).mp j_k x,
   (intertwines_iff U k_crit.1 j_crit).mp k_r x,
   (intertwines_iff U j_crit.1 r_crit).mp j_q x⟩

theorem movers :
    MoverI (J U) (s 0) ∧ MoverI (Kmap U) (s 2) ∧ MoverI (Rmap U) (s 0) ∧
    MoverI (Qmap U) (s 2) ∧ MoverI (Copy U) (s 3) :=
  ⟨AlgebraGappedShift.shift_moverI U _ _ j_crit.2.1 j_crit.2.2,
   app_mover U j_crit.1 j_crit,app_mover U k_crit.1 j_crit,app_mover U j_crit.1 r_crit,
   AlgebraGappedShift.shift_moverI U _ _ copy_critical.2.1 copy_critical.2.2⟩

private theorem chart_cert {p : Pat} (v : Valid p) {t : ℕ} (ht : 7 ≤ t) :
    Cert (imageSystem (IterUlt U)).toSys p (chart U t) := by
  have e : chart U t = shift U (slots t) (slots_mono ht) ∘ seed (M := U) := by
    funext i
    exact (shift_seed U _ _ i).symm
  rw [e]
  refine ⟨fun _ _ ij _ => shift_strictMono U _ _ (seed_strictMono U ij),?_⟩
  intro row hm
  rw [← List.map_map]
  exact (fact_shift (slots_mono ht) _ _).mpr ((seed_imageCert U v).rows row hm)

theorem certified :
    Cert (imageSystem (IterUlt U)).toSys input (chart U 9) ∧
    Cert (imageSystem (IterUlt U)).toSys middle (chart U 8) ∧
    Cert (imageSystem (IterUlt U)).toSys output (chart U 7) ∧
    chart U 7 (output.length + 1) = chart U 8 (middle.length + 1) ∧
    chart U 8 (middle.length + 1) < chart U 9 (input.length + 1) :=
  ⟨chart_cert U raw_step.1 (by decide),chart_cert U raw_step.2.2.2.1 (by decide),
    chart_cert U raw_step.2.2.2.2.2.2.2 (by decide),rfl,
    seed_strictMono U (show 8 < 9 by decide)⟩

omit [WellFoundedLT Ω] in
theorem copy_commutes :
    ap [0,1,2,3,4] [2,3,4,5] 1 = some [0,1,3,4,5] ∧
    ([0,1,2,3,4].map (chart U 9)).map (Copy U) = [0,1,3,4,5].map (chart U 8) ∧
    (∀ i ≤ 4, chart U 9 i = chart U 8 i) := by
  refine ⟨rfl,?_,?_⟩
  · simp only [Copy,chart,List.map_cons,List.map_nil,Function.comp_apply,shift_seed]
    rfl
  · intro i l
    simp only [chart,Function.comp_apply,slots]; split_ifs <;> first | rfl | omega

def row (U : NormalMeasure Ω) := [0,1,3,4,5].map (chart U 8)
def request (U : NormalMeasure Ω) := [chart U 8 2]

/-- The middle row is literally the graph of R on two inputs with roof R(R(0)). -/
theorem applied_row :
    row U = [s 0,s 2,Rmap U (s 0),Rmap U (s 2),Rmap U (Rmap U (s 0))] ∧
    Fct (row U) 2 := by
  constructor
  · simp only [Rmap,shift_seed]; rfl
  · exact (chart_cert U raw_step.2.2.2.1 (t:=8) (by decide)).rows
      ([0,1,3,4,5],2) (by decide)

omit [WellFoundedLT Ω] in
theorem inserted :
    (request U).map (Rmap U) = [s 7] ∧
    chart U 7 = compPts (chart U 8) 4 1 ((request U).map (Rmap U)) := by
  have e : (request U).map (Rmap U) = [s 7] := by
    simp only [request,chart,Rmap,List.map_cons,List.map_nil,Function.comp_apply,shift_seed]
    rfl
  refine ⟨e,?_⟩
  rw [e]
  funext i
  by_cases h : i ≤ 4
  · rw [compPts_low h]
    simp only [chart,Function.comp_apply,slots]; split_ifs <;> first | rfl | omega
  by_cases l : i ≤ 5
  · have : i = 5 := by omega
    subst i; rfl
  rw [compPts_high (by omega)]
  simp only [chart,Function.comp_apply,slots]
  congr 1
  split_ifs <;> omega

def Completed (z : IterUlt U) (xs us ys : List (IterUlt U)) :=
  Answer (BelowR Fct z) xs 2 us ys ∧ Fct (fList xs us ys 2) (2 + us.length)

theorem actual_completion :
    Suitable (row U) 2 ∧ ReqAt (row U) 2 (request U) ∧
    Completed U (s 8) (row U) (request U) ((request U).map (Rmap U)) := by
  rw [(inserted U).1]
  change Suitable [s 0,s 2,s 4,s 6,s 8] 2 ∧ ReqAt [s 0,s 2,s 4,s 6,s 8] 2 [s 3] ∧
    Completed U (s 8) [s 0,s 2,s 4,s 6,s 8] [s 3] [s 7]
  have lt (a b : ℕ) : s a < s b ↔ a < b := (seed_strictMono U).lt_iff_lt
  refine ⟨⟨rfl,le_rfl⟩,?_,⟨⟨rfl, List.pairwise_singleton _ _, ?_, ?_⟩,?_⟩⟩
  · simp [ReqAt,lt]
  · simp [lt]
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    refine ⟨seed_fact (M:=U) (L:=[0,2,3,4,6,7]) (l:=3) (by decide) (by decide) (by decide),?_⟩
    intro d hd
    change some (s 7) = some d at hd
    rw [← Option.some.inj hd]
    exact seed_strictMono U (by decide)
  · exact seed_fact (M:=U) (L:=[0,2,3,4,6,7,8]) (l:=3) (by decide) (by decide) (by decide)

/-- Application transports the actual answer, including its intermediate fact. -/
theorem transported_completion :
    Completed U (J U (s 8)) ((row U).map (J U)) ((request U).map (J U))
      (((request U).map (J U)).map (Qmap U)) :=
  (image_square U j_crit.1 r_crit j_q (s 8) (row U) (request U) 2).mpr
    (actual_completion U).2.2 |>.imp_right (by simp only [List.length_map]; exact id)

end LogicUnity.CrossRepo.RealizeQiCompletion

#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.raw_step
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.movers
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.square
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.certified
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.copy_commutes
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.applied_row
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.inserted
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.actual_completion
#print axioms LogicUnity.CrossRepo.RealizeQiCompletion.transported_completion
