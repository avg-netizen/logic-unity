import LogicUnity.CrossRepo.RealizeCompletionReplyBound
import LogicUnity.CrossRepo.RealizeCompletionJointOrbit
import LogicUnity.CrossRepo.RoadMixedLeastSeven
import LogicUnity.CrossRepo.DotWitnessReverseLeast

/-!
# The first completion and the first seven addresses of the Mixed seed

Every chart of the actual completion of middle is a legal beginning
of the seed, including charts with arbitrary initial addresses. On the
canonical stem the converse holds as well. This connects a real
completion with the synchronization problem at seed places six and
seven.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Middle

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple Least Project Pass pointwise_iff tower)
open RealizeQiCompletion (middle output)
open BOPath.Above.Product (stem)
open RoadMixedMinima (gain_rows C2)
local notation "seed" => BOGainLimit.gainLimit
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {xs ys : List ℕ} {H : Leveled} {a b c d e t p : ℕ}

private theorem pass_of_acts {f : (initial H).A} {k : ℕ} (r : RowActs (initial H) f xs k) :
    Pass xs k := by
  have h := allowed_change H (θ:=id) (xs,k)
  simp only [List.map_id] at h
  exact .inr (h.mpr ⟨_,r⟩)

theorem output_seed (H : Leveled) (h : Admitted output xs) : Project seed xs := by
  have len : xs.length = 7 := h.length
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨p,_|⟨x,ys⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  obtain ⟨ad,rep⟩ := (step.fiber H (xs:=[a,b,c,d,e,p]) (us:=[t]) rfl rfl).mp h
  obtain ⟨_,g,_,_,_,_,_,cg,gd,ge,gt⟩ := actual_words ad (List.prefix_refl _) rep
  change (initial H).crit g = d at cg
  change (initial H).act g d = e at gd
  change (initial H).act g e = t at ge
  change (initial H).act g t = p at gt
  have ord := h.sorted
  simp at ord
  refine ⟨by rw [RoadMixedMinima.gain_limit_shape];exact BOPath.Above.Product.factor_block.root.valid,
    by rw [gain_rows];simp, h.sorted,?_⟩
  intro r m
  rw [gain_rows] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (h.rows ([0,1,2],1) (by decide))
  · exact .inr (h.rows ([0,1,2,3],1) (by decide))
  · exact .inr (h.rows ([0,1,2,3,4],2) (by decide))
  · exact .inr (h.rows ([0,1,2,3,4,5],3) (by decide))
  · change Pass [d,e,t,p] 1
    refine pass_of_acts (f:=g) ⟨⟨by simp,cg⟩,fun i l => ?_⟩
    change i+1 < 4 at l
    have : i ≤ 2 := by omega
    interval_cases i
    · exact gd
    · exact ge
    · exact gt
  · change Pass [d,e,t,p] 2
    refine pass_of_acts (f:=(ops H).comp g g)
      ⟨⟨by simp,by rw [(ops H).crit_comp,min_self];exact cg⟩,fun i l => ?_⟩
    change i+2 < 4 at l
    have : i ≤ 1 := by omega
    interval_cases i
    · change (initial H).act _ d = t
      rw [(ops H).act_comp,gd,ge]
    · change (initial H).act _ e = p
      rw [(ops H).act_comp,ge,gt]
  · change Pass [t,p] 1
    obtain ⟨w,crit,act⟩ := jump H (by omega : t < p)
    refine pass_of_acts (f:=term (initial H) (root H) w) ⟨⟨by simp,crit⟩,fun i l => ?_⟩
    change i+1 < 2 at l
    obtain rfl : i = 0 := by omega
    exact act
  change Pass [a,b,c,p] 3
  obtain ⟨w,crit,act⟩ := jump H (by omega : a < p)
  refine pass_of_acts (f:=term (initial H) (root H) w) ⟨⟨by simp,crit⟩,fun i l => ?_⟩
  change i+3 < 4 at l
  obtain rfl : i = 0 := by omega
  exact act

theorem from_quad (H : Leveled) (ge : 256 ≤ e) (q : DyadicTests.Quad 4 e t p) :
    Admitted output [0,1,2,4,e,t,p] := by
  obtain ⟨g,pair,image,roof⟩ := q.lift H (by decide)
  have stemOK := RoadMixedMinima.stem_iff_triple.mpr
    (RoadStem256.triple_two_four.raise (by decide) (by decide) ge)
  have ep := pair.at_one.symm.trans_lt
    (((initial H).act_strictMono g (by decide : 1 < 4)).trans_eq roof)
  have r : Admitted middle [0,1,2,4,e,p] := by
    refine DyadicTests.admitted_snoc (r:=([0,1,3,4,5],2)) stemOK (step.valid.rows 3
      (by decide)) ep ?_
    have h := pass_of_acts (pair.row roof)
    exact h.resolve_left (by simp)
  have f : step.Feasible H [0,1,2,4,e,p] [t] := ⟨g,pair.row roof,congrArg (fun x => [x]) image⟩
  exact step.lift r f

theorem fixed_stem_iff (H : Leveled) :
    Admitted output [0,1,2,4,256,t,p] ↔ Project seed [0,1,2,4,256,t,p] := by
  refine ⟨output_seed H,fun h => from_quad H le_rfl ?_⟩
  exact (RoadMixedLeastSeven.quad_pass.mp (RoadMixedLeastSeven.seven_iff.mp h)).resolve_left (by simp)

theorem reply_seed (ad : Admitted middle xs) (r : step.Feasible H xs [t]) :
    Project seed (vector xs t) := by
  rw [← insert]
  exact output_seed H (step.lift ad r)

theorem output_lower (H : Leveled) (ad : Admitted output [a,b,c,d,e,t,p]) :
    a + 256 ≤ e ∧ a + 2^(2^2059) ≤ t ∧ a + tower (C2 16) ≤ p := by
  obtain ⟨ys,h,ws,rfl⟩ := (output_seed H ad).extend H
  have len : ([a,b,c,d,e,t,p]++ws).length = 10 := h.length
  rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨i,is⟩⟩⟩⟩ <;> simp at len
  obtain ⟨_,_,_,u,v,_⟩ := RoadMixedMinima.gain_columns h
  rw [show tower (C2 (2^1)) = 256 by decide] at u
  rw [show C2 (2^2) = 2059 by decide,tower] at v
  exact ⟨u,v,RoadMixedLeastSix.gain_seven h⟩

theorem reply_lower (ad : Admitted middle xs) (r : step.Feasible H xs [t]) :
    read xs 0 + 256 ≤ read xs 4 ∧ read xs 0 + 2^(2^2059) ≤ t ∧
      read xs 0 + tower (C2 16) ≤ read xs 5 := by
  have h := step.lift ad r
  rw [insert] at h
  exact output_lower H h

theorem seed_least_output (H : Leveled) (l : Least seed ys) :
    Least output (ys.take 7) := by
  obtain ⟨v,w,beg,_,_,q,_⟩ := RoadMixedLeastSeven.gain_seven_least H l
  have h : Admitted output (ys.take 7) := by
    rw [beg]
    exact (fixed_stem_iff H).mpr (RoadMixedLeastSeven.seven_iff.mpr q)
  refine ⟨h,fun x a => ?_⟩
  obtain ⟨z,g,pr⟩ := (output_seed H a).extend H
  have ord := (pointwise_iff (l.1.length.trans g.length.symm)).mp (l.2 z g)
  apply (pointwise_iff (h.length.trans a.length.symm)).mpr
  intro i hi
  have lx := hi.trans_eq (h.length.trans a.length.symm)
  rw [RealizeTapePointwise.read_prefix (List.take_prefix ..) hi,
    RealizeTapePointwise.read_prefix pr lx]
  exact ord _ (hi.trans_le (by rw [List.length_take];exact min_le_right ..))

theorem seed_least_input (H : Leveled) (l : Least seed ys) :
    Least middle (project middle 3 (ys.take 7)) :=
  DotWitnessReverseLeast.target_least_projects_least H step (seed_least_output H l)

theorem seed_front (H : Leveled) (l : Least seed ys) (m : xs ∈ front H middle) :
    project middle 3 (ys.take 7) = xs ∧
      (forward H middle 3 xs ∈ front H output ↔ chosen H middle 3 xs = [read ys 5]) := by
  have a := ((exact_front H).mp m).1
  have u := DotWitnessReverseLeast.least_is_only_front (seed_least_input H l) m
  obtain ⟨v,w,beg,_⟩ := RoadMixedLeastSeven.gain_seven_least H l
  have e : replies middle 3 (ys.take 7) = [read ys 5] := by
    rw [← RealizeTapePointwise.read_prefix (List.take_prefix 7 ys)
      (by rw [beg];simp : 5 < (ys.take 7).length),beg]
    rfl
  have out := seed_least_output H l
  refine ⟨u,?_⟩
  rw [step.forward_eq H a]
  constructor
  · intro f
    have eq := DotWitnessReverseLeast.least_is_only_front out f
    rw [eq,step.replies_splice _ (step.chosen_ok H a).len] at e
    exact e
  intro f
  rw [f, ← u, ←e,step.splice_split out.1.length]
  exact DotWitnessReverseLeast.least_in_front H out

end LogicUnity.CrossRepo.RealizeCompletion.Middle

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.output_seed
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.fixed_stem_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.reply_lower
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.seed_least_output
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.seed_front
