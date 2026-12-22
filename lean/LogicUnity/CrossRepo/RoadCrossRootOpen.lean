import LogicUnity.CrossRepo.RoadCrossRootSpare

/-!
# Opening axis, reader and feedback repetitions from a spare instruction
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}

abbrev scanAt (T : ℕ → Pat) (V : Pat) := Product.withReader (atBlock V) T
abbrev writeAtPair (T : ℕ → Pat) (V W : Pat) := inscribe (atBlock V) W T

theorem read_cap_prefix (V : Pat) (T : ℕ → Pat) (i : ℕ) :
    capStep (scanAt T V) i <+: Product.attach (extendBy V (atBlock V)) T i := by
  rw [scanAt,←extend_eq];exact extend_prefix _ _ _ _

theorem Spare.axis_to_scan (p : Spare E (movePosition T) U z) (g : Jumps T F) (v : Block V a)
    (d : InPlace U (initial V)) : Spare E (capStep (scanAt T V)) U z :=
  ⟨p.toBase,p.free.trans (frames_inplace g p.block p.eps p.len v d
    (.pre ((List.prefix_append_right_inj _).mpr (read_cap_prefix ..)) (.refl _)))⟩

theorem Spare.lower_position (p : Spare E (writeAtPair T X Y) U z) (g : Jumps T F)
    (h : Block X x) (v : Block V a) (d : InPlace X (initial V)) :
    Spare E (capStep (scanAt T V)) U z := by
  have fr := (unit.position.atOne g).step p.block p.eps p.len
  have t : InPlace (U++Product.attach (atBlock X) T (slot U))
      (U++Product.attach (atBlock (initial V)) T (slot U)) := by
    rw [pos_layer,pos_layer T U (initial V)]
    exact InPlace.layered fr d h
  refine ⟨p.toBase,p.free.trans (.pre ?_ (t.trans
    (double_inplace g p.block p.eps p.len v
      (.pre ((List.prefix_append_right_inj _).mpr (read_cap_prefix ..)) (.refl _)))))⟩
  unfold writeAtPair inscribe Product.attach writeAt Product.placed
  exact (List.prefix_append_right_inj _).mpr
    ((List.prefix_append_right_inj _).mpr (List.prefix_append ..))

theorem feedback_cap_prefix (T : ℕ → Pat) (V W : Pat) (i : ℕ) :
    upgrade T i <+: inscribe (atBlock V) W T i := by
  rw [upgrade_eq]
  unfold inscribe Product.attach writeAt Product.placed atBlock extendBy pairAt
  simp only [List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩

theorem to_feedback (g : Jumps T F) (h : Base U z) (v : Block V a) (w : Block W b) :
    InPlace (img T U V (initial W)) (U++upgrade (writeAtPair T V W) (slot U)) := by
  have fr := v.position.toFrames
  have hb := (linked_level v w g).step h.block h.eps h.len
  rw [inscribe_open] at hb
  have lp : 0 < (Product.placed (atBlock V (slot U)) W (slot (U ++ T (slot U)))).length := by
    rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (fr.pos _ _) _
  have lT : 0 < (U ++ T (slot U)).length := by
    rw [List.length_append];exact Nat.add_pos_left h.len _
  rw [img,inscribe_open,initial,placed_first _ _ _ (fr.pos _ _)]
  refine inplace_close hb lp lT 0 ?_
  rw [inscribe_iter fr g.toSegment h.len W (2^(0+1))]
  exact .pre ((List.prefix_append_right_inj _).mpr (feedback_cap_prefix _ V W _)) (.refl _)

theorem Spare.lower_coeff (p : Spare E (writeAtPair T V Y) U z) (g : Jumps T F)
    (v : Block V a) (h : Block Y y) (w : Block W b) (d : InPlace Y (initial W)) :
    Spare E (upgrade (writeAtPair T V W)) U z := by
  have t : InPlace (img T U V Y) (img T U V (initial W)) := by
    rw [img,img,inscribe_layer,inscribe_layer]
    exact InPlace.layered ((v.position.atOne g).step p.block p.eps p.len) d h
  exact ⟨p.toBase,p.free.trans (t.trans (to_feedback g p.toBase v w))⟩

theorem Spare.scan_to_feedback (p : Spare E (scanAt T V) U z) (g : Jumps T F) (v : Block V a)
    (w : Block W b) (d : InPlace U (initial W)) :
    Spare E (upgrade (writeAtPair T V W)) U z := by
  obtain ⟨up,mm,_⟩ := coeff_M g p.block p.eps p.len v
  refine ⟨p.toBase,p.free.trans ?_⟩
  rw [scanAt,reader_eq]
  refine .upper (W:=layer (slot (U++T (slot U))-3)
    (U++Product.attach (atBlock V) T (slot U)) U) up ?_ ?_
  · rw [as_layer,←List.append_assoc];exact mm
  refine (InPlace.layered ((v.position.atOne g).step p.block p.eps p.len) d p.block).trans ?_
  rw [←inscribe_layer]
  exact to_feedback g p.toBase v w

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.read_cap_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.axis_to_scan
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.lower_position
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.feedback_cap_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.to_feedback
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.lower_coeff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.scan_to_feedback
