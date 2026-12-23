import LogicUnity.CrossRepo.RoadCrossRootBasesPower
import LogicUnity.CrossRepo.RoadCrossRootBasesExt
/-!
# Tables of epsilon numbers for `expR`, and what their closure contains

`atomTab L S T`: a given list `L`, then Dot's tapes for ε_a with a < ε₀, the self-position bases of the cone of
`T`, and the index runs of `S` over them whose next step is found in the cone.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open DotCrossRootGapScalar
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {S T : ℕ → Pat} {F G : O → O} {A A' : ℕ → Pat} {U : Pat} {x y : O} {i : CutAddr} {f n k : ℕ}

/-! ## Steps that begin with the epsilon step -/

def Opens (S : ℕ → Pat) : Prop := ∀ j, epsStep j <+: S j

theorem opens_eps : Opens epsStep := fun _ => List.prefix_refl _

theorem Opens.upgrade (h : Opens S) : Opens (Product.upgrade S) := fun j =>
  (h j).trans (by unfold Product.upgrade capStep feed; rw [List.append_assoc]; exact List.prefix_append ..)

theorem advance_step (U : Pat) : Product.advance U = U++epsStep (slot U) := by
  simp [Product.advance,closeAt,epsStep,slot_add,List.append_assoc]

theorem Opens.advance (h : Opens S) (U : Pat) : Product.advance U <+: U++S (slot U) := by
  rw [advance_step]; exact (List.prefix_append_right_inj U).mpr (h _)

/-- A nonempty prefix of a tape of the cone is in the cone. -/
theorem prefix_reach (g : Jumps T F) {V W : Pat} (p : V <+: W) (r : Reaches (family T n) (stem++W)) :
    Reaches (family T n) (stem++V) :=
  r.trans (reach_pre ((rootAt g n).1.reached r) ((List.prefix_append_right_inj stem).mpr p)
    (by rw [stem_len]; omega))

theorem eps_index (e : (ω:O)^x = x) : ∃ a, x = ε_ a := by
  obtain ⟨a,h⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr e
  exact ⟨a,((epsilon_eq_deriv _).trans h).symm⟩

/-! ## The tables -/

def noteAt : Te ℕ → NONote
  | .z => 0
  | .pw e r => PointerCover.Stack.pow (noteAt e)+noteAt r
  | .ep _ r => noteAt r

theorem noteAt_onto {x : O} (l : x < ε₀) : ∃ t, (noteAt t).repr = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl|nz
    · exact ⟨.z,rfl⟩
    have lo : (ω:O)^Ordinal.log ω x ≤ x := opow_log_le_self _ nz
    have ex : Ordinal.log ω x < x := by
      rcases ((right_le_opow _ one_lt_omega0).trans lo).lt_or_eq with h|h
      · exact h
      · refine absurd ?_ l.not_ge
        obtain ⟨a,e⟩ := eps_index (le_antisymm (by rwa [h] at lo) (right_le_opow x one_lt_omega0))
        rw [e]; exact base_step.normal.monotone zero_le
    obtain ⟨r,hr⟩ : ∃ r, ω^Ordinal.log ω x+r = x := ⟨x-ω^Ordinal.log ω x,Ordinal.add_sub_cancel_of_le lo⟩
    have rx : r < x := by
      refine lt_of_le_of_ne (hr ▸ le_add_self) fun q => ?_
      rw [q] at hr
      have w := (add_eq_right_iff_mul_omega0_le).mp hr
      rw [←opow_add_one] at w
      exact w.not_gt (lt_opow_succ_log_self one_lt_omega0 x)
    obtain ⟨s,hs⟩ := ih _ ex (ex.trans l)
    obtain ⟨t,ht⟩ := ih r rx (rx.trans l)
    exact ⟨.pw s t,by rw [noteAt,NONote.repr_add,PointerCover.Stack.repr_pow,hs,ht,hr]⟩

/-- The tapes of ε_a for all a < ε₀. -/
def noteTab (k : ℕ) : Pat := DotCrossRootGapCompile.tape (noteAt (trm k.unpair.1 k.unpair.2))

theorem noteTab_ok (g : Jumps T F) : AtomsOk T noteTab := fun k => by
  obtain ⟨a,b⟩ := DotCrossRootGapCompile.tape_spare (noteAt (trm k.unpair.1 k.unpair.2))
  exact ⟨_,0,a,reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) b)⟩

theorem noteTab_all (l : x < ε₀) : ∃ k, Block (noteTab k) (ε_ x) := by
  obtain ⟨t,rfl⟩ := noteAt_onto l
  obtain ⟨c,h⟩ := trm_onto t _ le_rfl
  refine ⟨Nat.pair t.sz c,?_⟩
  unfold noteTab
  rw [Nat.unpair_pair]
  dsimp only
  rw [h]
  exact (DotCrossRootGapCompile.tape_spare _).1

theorem posTab_ok (g : Jumps T F) (o : Opens T) : AtomsOk T (posBase T) := fun n => by
  obtain ⟨a,e⟩ := eps_index (zr_eps g n)
  refine ⟨a,0,e ▸ posBase_block g n,prefix_reach g ?_ (reached_of_inplace g n (.refl _))⟩
  rw [posBase_succ g n]
  refine (o.advance _).trans ((List.prefix_append_right_inj _).mpr ?_)
  unfold movePosition BOPath.Above.Product.attach
  rw [List.append_assoc]
  exact List.prefix_append ..

/-- An index run of `S` over a self-position base, if its step is found in the cone with budget `f`. -/
def runTab (S T : ℕ → Pat) (m : ℕ) : Pat :=
  let n := m.unpair.1.unpair.1
  let f := m.unpair.2
  match Encodable.decode (α:=Digits) m.unpair.1.unpair.2 with
  | none => rootZero
  | some ds =>
    if digitsOk T f ds = true ∧ (tapePair T f (emitDigits S (posBase T n) ds)
      (emitDigits S (posBase T n) ds++S (slot (emitDigits S (posBase T n) ds)))).isSome = true
    then emitDigits S (posBase T n) ds else rootZero

theorem zero_atom (g : Jumps T F) : ∃ e n, Block rootZero (ε_ e) ∧
    Reaches (family T n) (stem++Product.advance rootZero) := by
  obtain ⟨k,h⟩ := noteTab_all (x:=0) (epsilon_pos 0)
  have p := reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _))
    (DotCrossRootGapCompile.tape_spare (0:NONote)).2)
  exact ⟨0,0,rootZero_block,p⟩

theorem runTab_ok (g : Jumps T F) (k : Jumps S G) (o : Opens S) : AtomsOk T (runTab S T) := fun m => by
  unfold runTab
  dsimp only
  split
  · exact zero_atom g
  next ds _ =>
  split
  swap; · exact zero_atom g
  next c =>
  obtain ⟨d,c⟩ := c
  have ez := zr_eps g m.unpair.1.unpair.1
  obtain ⟨b,h,_⟩ := emit_value (fromBase_adv k ez) ds (U:=posBase T m.unpair.1.unpair.1) (a:=0)
    (by rw [fromBase,pre_zero]; exact posBase_block g _) (posBase_len T _) (digitsOk_blocks g d)
  obtain ⟨a,e⟩ := eps_index (pre_eps ez (fun _ => k.eps _) b : (ω:O)^fromBase G _ b = fromBase G _ b)
  obtain ⟨p,c⟩ := Option.isSome_iff_exists.mp c
  obtain ⟨_,_,c⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨j,c,_⟩ := Option.map_eq_some_iff.mp c
  exact ⟨a,_,e ▸ h,prefix_reach g (o.advance _) (cwalk_reach (rootAt g j.1).1
    (endpointE_sound g c).1)⟩

/-- The three tables behind a list of given blocks. -/
def atomTab (L : List Pat) (S T : ℕ → Pat) (k : ℕ) : Pat :=
  L.getD k (let m := k-L.length
    if m % 3 = 0 then noteTab (m/3) else if m % 3 = 1 then posBase T (m/3) else runTab S T (m/3))

def ListOk (T : ℕ → Pat) (L : List Pat) : Prop :=
  ∀ U ∈ L, ∃ e n, Block U (ε_ e) ∧ Reaches (family T n) (stem++Product.advance U)

theorem atomTab_ok (g : Jumps T F) (k : Jumps S G) (o : Opens S) (o' : Opens T) {L : List Pat}
    (h : ListOk T L) : AtomsOk T (atomTab L S T) := fun m => by
  unfold atomTab
  rcases lt_or_ge m L.length with l|l
  · rw [List.getD_eq_getElem _ _ l]; exact h _ (List.getElem_mem l)
  · rw [List.getD_eq_default _ _ l]
    dsimp only
    split_ifs
    exacts [noteTab_ok g _,posTab_ok g o' _,runTab_ok g k o _]

/-! ## The closure -/

theorem Cl.mono (h : ∀ k x, Block (A k) x → Cl A' x) (c : Cl A x) : Cl A' x := by
  induction c with
  | zero => exact .zero
  | atom b => exact h _ _ b
  | add _ _ p q => exact .add p q
  | exp _ p => exact .exp p

theorem tail_at (L : List Pat) (S T : ℕ → Pat) (k r : ℕ) (h : r < 3) : atomTab L S T (L.length+(3*k+r)) =
    if r = 0 then noteTab k else if r = 1 then posBase T k else runTab S T k := by
  unfold atomTab
  rw [List.getD_eq_default _ _ (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left,show (3*k+r)%3 = r by omega,show (3*k+r)/3 = k by omega]

theorem cl_list {L : List Pat} (m : U ∈ L) (h : Block U x) : Cl (atomTab L S T) x := by
  obtain ⟨k,l,rfl⟩ := List.getElem_of_mem m
  refine .atom (k:=k) ?_
  unfold atomTab
  rwa [List.getD_eq_getElem _ _ l]

theorem cl_note (L : List Pat) (l : x < ε₀) : Cl (atomTab L S T) (ε_ x) := by
  obtain ⟨k,h⟩ := noteTab_all l
  exact .atom (k:=L.length+(3*k+0)) (by rw [tail_at _ _ _ _ _ (by omega)]; exact h)

theorem cl_pos (g : Jumps T F) (L : List Pat) (n : ℕ) : Cl (atomTab L S T) (zr F n) :=
  .atom (k:=L.length+(3*n+1)) (by rw [tail_at _ _ _ _ _ (by omega)]; exact posBase_block g n)

/-- Every value of `S` that the standard table covers is in the closure. -/
theorem cl_run (g : Jumps T F) (k : Jumps S G) (L : List Pat) (c : Covers T G (stdTab S T) (G y)) :
    Cl (atomTab L S T) (G y) := by
  obtain ⟨n,f,p,e,q,d,lo,hi⟩ := c
  obtain ⟨ds,dc,q⟩ := Option.bind_eq_some_iff.mp q
  split at q
  swap; · cases q
  next o =>
  have ez := zr_eps g n.unpair.1
  obtain ⟨b,h,l⟩ := emit_value (fromBase_adv k ez) ds (U:=posBase T n.unpair.1) (a:=0)
    (by rw [fromBase,pre_zero]; exact posBase_block g _) (posBase_len T _) (digitsOk_blocks g o)
  have r := denotesE_unique d (tapePair_sound g k h (pre_eps ez (fun _ => k.eps _) b) l q).1
  have e' : e = G y := by
    refine lo.eq_or_lt.resolve_right fun w => ?_
    exact ((next_spec k.normal e).2 ⟨w,y,rfl⟩).not_gt hi
  rw [←e',r]
  refine .atom (k:=L.length+(3*Nat.pair n f+2)) ?_
  rw [tail_at _ _ _ _ _ (by omega),if_neg (by omega),if_neg (by omega)]
  unfold runTab
  rw [Nat.unpair_pair]
  dsimp only
  rw [dc]
  dsimp only
  rw [if_pos ⟨o,by rw [q]; rfl⟩]
  exact h

/-- **A set of ordinals that contains the exponents and remainders of its members, and whose epsilon numbers
are in the closure, is in the closure.** -/
theorem cl_below {P : O → Prop} (down : ∀ x, P x → x ≠ 0 → (ω:O)^x ≠ x →
      P (Ordinal.log ω x) ∧ P (x-ω^Ordinal.log ω x))
    (eps : ∀ x, P x → (ω:O)^x = x → Cl A x) : P x → Cl A x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro h
    rcases eq_or_ne x 0 with rfl|nz
    · exact .zero
    by_cases fx : (ω:O)^x = x
    · exact eps x h fx
    obtain ⟨u,v⟩ := down x h nz fx
    have lo : (ω:O)^Ordinal.log ω x ≤ x := opow_log_le_self _ nz
    have ex : Ordinal.log ω x < x := by
      rcases ((right_le_opow _ one_lt_omega0).trans lo).lt_or_eq with h|h
      · exact h
      · exact absurd (le_antisymm (by rwa [h] at lo) (right_le_opow x one_lt_omega0)) fx
    have hr := Ordinal.add_sub_cancel_of_le lo
    have rx : x-ω^Ordinal.log ω x < x := by
      refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun q => ?_
      rw [q] at hr
      have w := (add_eq_right_iff_mul_omega0_le).mp hr
      rw [←opow_add_one] at w
      exact w.not_gt (lt_opow_succ_log_self one_lt_omega0 x)
    rw [←hr]
    exact .add (.exp (ih _ ex u)) (ih _ rx v)

theorem cl_interval {b : O} (eps : ∀ x < b, (ω:O)^x = x → Cl A x) (l : x < b) : Cl A x :=
  cl_below (P:=fun x => x < b) (fun x h nz _ =>
    ⟨((right_le_opow _ one_lt_omega0).trans (opow_log_le_self _ nz)).trans_lt h,
      (Ordinal.sub_le_self _ _).trans_lt h⟩) eps l

/-- **Every ordinal below ε_(ε₀) is in the closure**, at every base. -/
theorem cl_low (L : List Pat) (l : x < ε_ (ε₀)) : Cl (atomTab L S T) x :=
  cl_interval (fun x h e => by
    obtain ⟨a,rfl⟩ := eps_index e
    exact cl_note L (base_step.normal.strictMono.lt_iff_lt.mp h)) l

/-- An epsilon number in the closure is the rank of a table entry. -/
theorem cl_eps (c : Cl A x) (e : (ω:O)^x = x) : ∃ k, Block (A k) x := by
  induction c with
  | zero => rw [opow_zero] at e; exact absurd e one_ne_zero
  | atom b => exact ⟨_,b⟩
  | @add x y _ _ p q =>
    have pr := isPrincipal_add_omega0_opow (x+y)
    rw [e] at pr
    rcases (le_add_self : y ≤ x+y).lt_or_eq with a|a
    · rcases (le_self_add : x ≤ x+y).lt_or_eq with b|b
      · exact absurd (pr b a) (lt_irrefl _)
      · rw [←b] at e ⊢; exact p e
    · rw [←a] at e ⊢; exact q e
  | @exp x _ p =>
    have w : (ω:O)^x = x := (opow_right_inj one_lt_omega0).mp e
    rw [w]; exact p w

/-- **When the program is total.** The closure contains every named ordinal exactly when every epsilon
number below the height is the rank of a table entry. -/
theorem cl_all_iff (F : O → O) : (∀ x < height F, Cl A x) ↔
    ∀ x < height F, (ω:O)^x = x → ∃ k, Block (A k) x :=
  ⟨fun h x l e => cl_eps (h x l) e,fun h _ l => cl_interval (fun _ l e => (h _ l e).elim fun _ b => .atom b) l⟩

/-- An element of the closure from ε₀ on lies above a table entry and below the next epsilon number. -/
theorem cl_floor (ok : AtomsOk T A) (c : Cl A x) (l : ε₀ ≤ x) :
    ∃ k a, Block (A k) (ε_ a) ∧ ε_ a ≤ x ∧ x < ε_ (a+1) := by
  obtain ⟨S,p⟩ := cl_finite ok c
  obtain ⟨L,r,s⟩ := list_exists ok S
  haveI : Fact (StrictMono (indAt ok L)) := ⟨indAt_mono ok r⟩
  obtain ⟨t,nt,rfl⟩ := p L s
  have w := Te.top_spec nt
  cases q : Te.top t with
  | none => rw [q] at w; exact absurd l (not_le.mpr w)
  | some m => rw [q] at w; exact ⟨L.get m,_,ind_block ok _,w.1,w.2⟩

/-- **The gap of the standard table.** Below `C` its closure is exactly the interval below ε_(ε₀). -/
theorem cl_gap (g : Jumps T F) (k : Jumps S G) (o : Opens S) (o' : Opens T) (hi : x < coreBound) :
    Cl (atomTab [] S T) x ↔ x < ε_ (ε₀) := by
  refine ⟨fun c => ?_,cl_low []⟩
  by_contra! lo
  obtain ⟨m,a,b,u,v⟩ := cl_floor (atomTab_ok g k o o' (L:=[]) (fun _ m => by cases m)) c
    ((base_step.normal.monotone zero_le).trans lo)
  have la : ε₀ ≤ a := Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp (lo.trans_lt v))
  have ha : ε_ a < coreBound := u.trans_lt hi
  have zero : ¬ Block rootZero (ε_ a) := fun h => by
    have e := hasRankRaw_unique h.rank rootZero_block.rank
    exact ((epsilon_pos 0).trans_le la).ne' (base_step.normal.strictMono.injective e)
  unfold atomTab at b
  rw [List.getD_eq_default _ _ (Nat.zero_le _)] at b
  dsimp only at b
  split_ifs at b
  · have e := hasRankRaw_unique b.rank (DotCrossRootGapCompile.tape_spare _).1.rank
    have e := base_step.normal.strictMono.injective e
    rw [e] at la
    exact la.not_gt (note_small _)
  · rw [hasRankRaw_unique b.rank (posBase_block g _).rank] at ha
    exact (zr_core g _).not_gt ha
  · unfold runTab at b
    dsimp only at b
    split at b
    · exact zero b
    next ds _ =>
    split at b
    swap; · exact zero b
    next c =>
    set n := ((m-([] : List Pat).length)/3).unpair.1.unpair.1
    obtain ⟨y,h,_⟩ := emit_value (fromBase_adv k (zr_eps g n)) ds (U:=posBase T n) (a:=0)
      (by rw [fromBase,pre_zero]; exact posBase_block g _) (posBase_len T _) (digitsOk_blocks g c.1)
    rw [hasRankRaw_unique b.rank h.rank] at ha
    have h0 : fromBase G (zr F n) 0 = zr F n := pre_zero _ _
    exact ((zr_core g n).trans (h0.symm.trans_le
      ((fromBase_adv k (zr_eps g n)).normal.monotone zero_le))).not_gt ha

/-- With ω^x and the comparison, the epsilon numbers among the names are decided: on the domain of `expR`. -/
theorem expR_eps (ok : AtomsOk T A) (g : Jumps T F) (d : denotesE T i x) {j : CutAddr}
    (h : expR T A f i = some j) : cmpE T j i = .eq ↔ (ω:O)^x = x :=
  (cmpE_spec g (opR_sound ok g d d h) d).eq_eq

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.atomTab_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_all_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.expR_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_floor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_gap
