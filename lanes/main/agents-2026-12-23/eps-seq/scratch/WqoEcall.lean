import LogicUnity.CrossRepo.RoadCrossRootOpsBlockCall
import LogicUnity.CrossRepo.RoadCrossRootUniqMixed

/-!
# CROSS-ROOT: the calls of a block under a layer, a letter, and the ε-jump

* `Later V g`: after copy steps the last row of `stem++V` is a limit row that points above the stem, and call `n` is a block of rank `g n`.
  `First V d`: it points at the stem, over a block of rank `d`.
* **`later_or_first`**: every block with rows is of one of these two kinds.
* **`Later.layer`**, `Later.mul`, `First.mul`: products and other layers.
* **`Later.letter`, `First.letter`**: a block `X` as a letter after a jump with the function `F`, over a block of rank `F a`. If the calls of `X` have the ranks `g n`, those of the tape have the ranks `F (a + g n)`;
  if the last row of `X` points at the stem over a block of rank `d`, they have the ranks `F (a + d·2^(n+1))`.
* **`eps_calls`**: the ε-jump after a block of rank `ε_a`: call `n` has the rank `tw (2^(n+1)+1) (ε_a·2)`, a tower of `2^(n+1)+1` powers of ω with `ε_a·2` on top. **`eps0_calls`**: at `ε₀` the top is 1.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {U V W X Y D : Pat} {a b c d x y z : O} {n m p q i pivot : ℕ} {f g : ℕ → O} {φ F : O → O} {T : ℕ → Pat}

/-- After copy steps the last row is a limit row that points above the stem, and call `n` is a block of rank `g n`. -/
def Later (V : Pat) (g : ℕ → O) : Prop :=
  ∃ D p, MP V (D++[nodeRow p ((stem++D).length+1)]) ∧ 4 ≤ p ∧ p < (stem++D).length+1 ∧
    ∀ n, ∃ X, E (stem++(D++[nodeRow p ((stem++D).length+1)])) (n+1) = some (stem++X) ∧ Block X (g n)

/-- After copy steps the last row points at the stem, over a block of rank `d`. -/
def First (V : Pat) (d : O) : Prop := ∃ D, MP V (D++[nodeRow 3 ((stem++D).length+1)]) ∧ Block D d

theorem LaterRow.later (h : LaterRow V f) : Later V (fun n => ω^f n) := h
theorem FirstRow.first (h : FirstRow V c) : First V (ω^c) := h

theorem Later.before (h : MP V W) (l : Later W g) : Later V g := by
  obtain ⟨D,p,m,r⟩ := l; exact ⟨D,p,h.trans m,r⟩
theorem First.before (h : MP V W) (l : First W d) : First V d := by
  obtain ⟨D,m,r⟩ := l; exact ⟨D,h.trans m,r⟩

theorem Later.congr (l : Later V g) (e : ∀ n, g n = f n) : Later V f := (funext e : g = f) ▸ l

/-- **The calls under a layer.** `law`: the rank of the layer over a block of rank `x` is `φ x`. -/
theorem Later.layer (l : Later V g) (u : Block U a) (k : Block V b) (law : ∀ ⦃X x⦄, Block X x → Block (layer pivot U X) (φ x)) :
    Later (layer pivot U V) (fun n => φ (g n)) := by
  obtain ⟨D,p,m,lo,fit,r⟩ := l
  have kN := m.block k
  obtain ⟨_,kD,_⟩ := kN.prefix
  have q := layer_node (pivot:=pivot) (U:=U) (D:=D) (p:=p) (by simp) (by omega)
  refine ⟨Product.layer pivot U D,jump pivot U.length p,q ▸ m.layer u k pivot,?_,?_,fun n => ?_⟩
  · rw [raised _ _ lo]; omega
  · rw [raised _ _ lo]; simp only [Product.layer,relabel,List.length_append,List.length_map] at fit ⊢; omega
  · obtain ⟨X,x,bX⟩ := r n
    obtain ⟨W,w,s,_⟩ := later_calls (pivot:=pivot) u kD.root.valid kD.linked lo fit (i:=(stem++D).length+1) (by simp) (n+1) _ x
    obtain rfl := List.append_cancel_left w
    exact ⟨Product.layer pivot U X,by rw [← q,as_layer,as_layer]; exact s,law bX⟩

theorem Later.mul (l : Later V g) (u : Block U x) (k : Block V b) : Later (product U V) (fun n => x*g n) := by
  rw [← layer_mul]
  exact l.layer u k fun X y h => by rw [layer_mul]; exact u.mul h

theorem First.mul (l : First V d) (u : Block U x) (k : Block V b) : First (product U V) (x*d) := by
  obtain ⟨D,m,r⟩ := l
  have q := layer_node (pivot:=0) (U:=U) (D:=D) (p:=3) (by simp) le_rfl
  refine ⟨Product.product U D,?_,u.mul r⟩
  have := m.layer u k 0
  rw [q] at this
  simpa only [layer_mul,jump,if_true,Nat.zero_min,Nat.min_eq_left (Nat.zero_le _),Nat.add_zero] using this

/-! ## Letters after a jump -/

/-- **A letter with the calls `g`.** -/
theorem Later.letter (l : Later X g) (s : Advances T F) (h : Block U (F a)) (pos : 0 < U.length) (k : Block X b) :
    Later (U++placed T X (slot U)) (fun n => F (a+g n)) := by
  rw [place_at]
  exact l.layer (φ:=fun x => F (a+x)) (s.step h pos) k fun Y y e => by rw [← place_at]; exact s.index e h pos

/-- The row that closes a word: its calls repeat the word. -/
theorem closed_calls (h : Block (U++V) b) (lu : 0 < U.length) (l : 0 < V.length) (r : ∀ n, Block (sequence U V (2^(n+1))) (g n)) :
    Later (closeAt U V) g := by
  refine ⟨U++V,slot U,?_,?_,?_,fun n => ⟨_,?_,r n⟩⟩
  · rw [show (stem++(U++V)).length+1 = slot (U++V) from rfl]; exact .refl _
  · have := slot_gt lu; omega
  · show slot U < slot (U++V); rw [slot_add]; omega
  · exact close_step h l (n+1)

/-- **A letter whose last row points at the stem**, over a block of rank `d`. -/
theorem First.letter (l : First X d) (s : Advances T F) (h : Block U (F a)) (pos : 0 < U.length) (k : Block X b) :
    Later (U++placed T X (slot U)) (fun n => F (a+d*((2^(n+1) : ℕ) : O))) := by
  obtain ⟨D,m,bD⟩ := l
  have w : Later (U++placed T (D++[nodeRow 3 (slot D)]) (slot U)) (fun n => F (a+d*((2^(n+1) : ℕ) : O))) := by
    rw [place_first s.toSegment pos]
    have seg := s.toSegment.placed D
    exact closed_calls (s.index bD h pos) pos (seg.pos (slot_gt pos)) fun n => seg.repeat_rank (s.index bD) h pos _
  have q := m.layer (s.step h pos) k (slot U-3)
  rw [← place_at,← place_at] at q
  exact w.before q

/-! ## Every block is of one of the two kinds -/

theorem mp_or (k : Block V b) (ne : V ≠ []) : (∃ W, Raw.case (stem++V) = .M ∧ Raw.M (stem++V) = some (stem++W)) ∨
    ∃ D p, V = D++[nodeRow p ((stem++D).length+1)] ∧ 3 ≤ p ∧ p < (stem++D).length+1 := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · exact absurd rfl ne
  have v := k.root.valid
  rw [← List.append_assoc] at v
  rcases Form.view (RawAffineTransient.rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · obtain ⟨c,_,_⟩ := upper_calls (pivot:=0) unit k z
    obtain ⟨Q,e,_⟩ := rank_m c k.rank
    obtain ⟨_,_,s⟩ := upper_calls (pivot:=0) unit k z
    obtain ⟨W,rfl,_⟩ := s _ e
    exact .inl ⟨W,c,e⟩
  · exact .inr ⟨D,p,rfl,lo,fit⟩

/-- **Every block with at least one row is of one of the two kinds.** -/
theorem later_or_first (k : Block V b) (ne : V ≠ []) : (∃ g, Later V g) ∨ ∃ d, First V d := by
  have acc := raw_calls_accessible k.rank
  generalize hP : stem++V = P at acc
  induction acc generalizing V b with
  | intro P _ ih =>
    subst hP
    rcases mp_or k ne with ⟨W,c,e⟩|⟨D,p,rfl,lo,fit⟩
    · have kW := (m_child (pivot:=0) unit k c e).1
      have st : MP V W := .step c e (.refl _)
      by_cases w : W = []
      · subst w
        have q := hasRankRaw_unique kW.rank unit.rank
        subst q
        refine absurd (k.large (List.length_pos_iff.mpr ne)) (lt_irrefl _)
      · rcases ih _ ⟨0,by simp [rawStep,c,e]⟩ kW w rfl with ⟨g,l⟩|⟨d,l⟩
        · exact .inl ⟨g,l.before st⟩
        · exact .inr ⟨d,l.before st⟩
    · obtain ⟨c,kD,_⟩ := k.prefix
      rcases lo.eq_or_lt with rfl|l
      · exact .inr ⟨c,D,.refl _,kD⟩
      · obtain ⟨z,_⟩ := node_tags (pivot:=0) (U:=[]) (D:=D) lo (i:=(stem++D).length+1) (by simp)
        obtain ⟨f,q,_,e,r⟩ := rank_lim z k.rank
        refine .inl ⟨f,D,p,.refl _,l,fit,fun n => ?_⟩
        obtain ⟨X,x,_,j⟩ := later_calls (pivot:=0) unit kD.root.valid kD.linked l fit (i:=(stem++D).length+1) (by simp) (n+1) _ (e n)
        have st : rawStep (stem++(D++[nodeRow p ((stem++D).length+1)])) n = some (stem++X) := by simp only [rawStep,z]; rw [← x]; exact e n
        exact ⟨X,by rw [← x]; exact e n,j,k.root.child st,x ▸ r n⟩

/-! ## The ε-jump -/

/-- `ω^ω^…^x` with `k` powers of ω. -/
noncomputable def tw : ℕ → O → O
  | 0, x => x
  | k+1, x => ω^tw k x

theorem tw_grow (h : x < ω^x) : ∀ k, tw k x < ω^tw k x
  | 0 => h
  | k+1 => (opow_lt_opow_iff_right one_lt_omega0).mpr (tw_grow h k)

/-- The step of the self-powers. -/
theorem self_tw (h : x < ω^x) (k : ℕ) : tw (k+2) x^tw (k+2) x = tw (k+3) x := by
  have t := tw_grow h k
  show ((ω:O)^((ω:O)^tw k x))^((ω:O)^((ω:O)^tw k x)) = ω^((ω:O)^((ω:O)^tw k x))
  rw [← opow_mul,← opow_add]
  congr 2
  exact Ordinal.add_of_omega0_opow_le t le_rfl

theorem height_tw (h : x < ω^x) (e : a^a = tw 2 x) : ∀ k, diagonalHeight a (k+1) = tw (k+2) x
  | 0 => by rw [diagonal_next]; exact e
  | k+1 => by rw [diagonal_next,height_tw h e k,self_tw h k]

theorem pow_pos_ex (n : ℕ) : ∃ k, 2^(n+1) = k+1 := ⟨2^(n+1)-1,by have := Nat.one_le_two_pow (n:=n+1); omega⟩

/-- The calls of the ε-jump over any block. -/
theorem advance_calls (h : Block U a) (pos : 0 < U.length) : Later (Product.advance U) (fun n => diagonalHeight a (2^(n+1))) :=
  closed_calls (h.diagonal_rank pos) pos (by simp) fun n => stubs h pos _

/-- **The ε-jump after a block of rank `ε_a`**: call `n` has the rank `ω^ω^…^(ε_a·2)` with `2^(n+1)+1` powers of ω. -/
theorem eps_calls (h : Block U (ε_ a)) (pos : 0 < U.length) : Later (U++epsStep (slot U)) (fun n => tw (2^(n+1)+1) (ε_ a*2)) := by
  rw [← advance_step]
  refine (advance_calls h pos).congr fun n => ?_
  obtain ⟨k,e⟩ := pow_pos_ex n
  rw [e]
  have ep : (ω:O)^ε_ a = ε_ a := omega0_opow_epsilon a
  have two : ε_ a*2 = ε_ a+ε_ a := by rw [← one_add_one_eq_two,mul_add,mul_one]
  refine height_tw ?_ ?_ k
  · rw [two,opow_add,ep,← two]
    exact (mul_lt_mul_iff_right₀ (epsilon_pos a)).mpr ((Ordinal.natCast_lt_omega0 2).trans (omega0_lt_epsilon a))
  · show _ = (ω:O)^((ω:O)^(ε_ a*2))
    rw [two,opow_add,ep]
    conv_lhs => rw [← ep]
    rw [← opow_mul,ep]

/-- **The ε-jump after the block of rank ω**: at `ε₀` call `n` has the rank `ω^ω^…^ω`, a tower of `2^(n+1)+1` numbers ω. -/
theorem eps0_calls : Later (Product.advance atomRows) (fun n => tw (2^(n+1)+1) 1) := by
  refine (advance_calls atom_block (by decide)).congr fun n => ?_
  obtain ⟨k,e⟩ := pow_pos_ex n
  rw [e]
  refine height_tw (by rw [opow_one]; exact one_lt_omega0) ?_ k
  show _ = (ω:O)^((ω:O)^(1:O))
  rw [opow_one]

/-! ## The calls of the tape -/

theorem mp_tie (h : MP V W) (c : Raw.case (stem++W) = .limit) : ∃ k, tie k (stem++V) = stem++W := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @step V W X cV e _ ih =>
    obtain ⟨k,h⟩ := ih c
    exact ⟨k+1,by rw [tie,show tie1 (stem++V) = stem++W by simp only [tie1,cV,e,Option.getD_some],h]⟩

/-- **The sequence along the tape**: entry `n` has the rank `g n`. -/
theorem Later.seq (l : Later V g) (r : Ranked (stem++V)) (n : ℕ) : HasRankRaw (seqT (stem++V) r n) (g n) := by
  obtain ⟨D,p,m,lo,fit,calls⟩ := l
  obtain ⟨X,e,b⟩ := calls n
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=(stem++D).length+1) (by omega) (by simp)).1
  change Raw.case (stem++(D++[nodeRow p ((stem++D).length+1)])) = .limit at c
  obtain ⟨k,t⟩ := mp_tie m c
  have s : stopT (stem++V) r = stem++(D++[nodeRow p ((stem++D).length+1)]) := by
    obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (stop_ex r) (m:=k) (by rw [t,c]; exact ⟨by decide,by decide⟩))
    rw [← t,q,tie_add,tie_still (Nat.find_spec (stop_ex r))]; rfl
  rw [seqT,s,callR_lim c (Q:=stem++X) (by simp only [rawStep,c]; exact e)]
  exact b.rank

/-- **The sequence of the names**, if the tape is in the cone of a chain root. -/
theorem Later.names {u : CNam} (l : Later V g) (k : Block V b) (w : ∃ m, Reaches (family epsStep m) (stem++V)) (e : u.ord = b) (n : ℕ) :
    (CNam.fs u n).ord = g n := by
  obtain ⟨D,p,m,lo,fit,calls⟩ := l
  obtain ⟨X,eX,bX⟩ := calls n
  obtain ⟨i,w⟩ := w
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=(stem++D).length+1) (by omega) (by simp)).1
  have r := CNam.fs_any (u:=u) (n:=n) ⟨i,w.trans m.reaches⟩ c (by rw [e]; exact (m.block k).rank) (by simp only [rawStep,c]; exact eX)
  exact hasRankRaw_unique r bX.rank

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.eps_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Later.seq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Later.names
