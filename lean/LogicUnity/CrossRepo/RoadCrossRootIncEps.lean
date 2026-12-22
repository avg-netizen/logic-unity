import LogicUnity.CrossRepo.RoadCrossRootIncWord

/-!
# CROSS-ROOT: words in the epsilon step and the interior pointer as program clauses

The values `ε_ (α + δ)` are not values of Codex's expressions (the coefficient of a head is
at least the seed), so these clauses use a block instead of an expression: Codex's
`writeExpr` returns a block of the rank of any described tape, and `run_move` leaves a spare
inscribed step over it, which begins with the base step and its feedback row.

* `record_spare`, `feed_stage`, `written_fed`: the block of a described tape with the
  feedback row of the base step in place in the root of its stages.
* `atRoot_place`, `fed_named`: the index step of the base step over that block is named.
* `epsG`, `epsG_law`: closing rows over a word in the epsilon step, over the row part of any
  recognized Mixed tape. `innerG`, `innerG_law`: the smallest interior pointer over the same
  bases (letter of rank `ω^ω` found by Codex's small-code search). Both classes are decidable
  conditions on the tape.
* `reading_letter`, `epsC_law`, `innerC_law`: the same two shapes over the chain's reading
  bases, by a twin on the same base.
* `allCode10`, `all_law10`, `limitLaw_of_rest10`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

variable {T : ℕ → Pat} {F : O → O} {U V W X Y E : Pat} {i n : ℕ} {u v w : Expr} {s : Cnf}
variable {z : O} {r₁ r₂ : Result} {r₃ : Letters}

/-! ## The compiler's block keeps a spare step -/

/-- `record_hits` with the spare inscribed step that `run_move` returns. -/
theorem record_spare (g : Jumps T F) (u₁ : Recorded (ceilingRows T n) T F i r₁ (u.val F))
    (v₁ : Recorded (ceilingRows T n) T F i r₂ (v.val F))
    (s₁ : Written (ceilingRows T n) T F i r₃ (cnfVal F s))
    (p : Proper F i u v s) (l : i ≤ n) :
    ∃ out, Hits (record T i r₁ r₂ r₃) out ∧
      Spare (ceilingRows T n) (writeAtPair (lifted T i) r₁.1 r₂.1) out.1 (headVal F i u v s) := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  have t := head_data g i u v s
  have m := ((u₁.past.earlier t.1).merge (v₁.past.earlier p.coeff)).merge
    (s₁.past.earlier p.last)
  obtain ⟨U,z,k,o,c,d,a⟩ := choose_spec h g u₁.here v₁.here (root_spare g l)
    (u.val_ge_coreBound g) t.1 m
  have b := u₁.past.bounds g v₁.past s₁.past c a (v.val_pos g)
  have q := support g i
  obtain ⟨Y,r,y⟩ := run_move h q u₁.here v₁.here o s₁.cost b s₁.sz
    (strong.trans_le (v.val_ge_coreBound g)) p.coeff d
  exact ⟨(Y,_),k.next (r.next (ret_hits _)),y⟩

theorem step_inscribe (A : ℕ → ℕ → Pat) (W : Pat) (S : ℕ → Pat) (j : ℕ) :
    S j <+: inscribe A W S j := by
  unfold inscribe Product.attach
  exact List.prefix_append _ _

/-- The base step with its feedback row begins every inscribed step of every stage. -/
theorem feed_stage (T : ℕ → Pat) (V W : Pat) (j : ℕ) : ∀ i : ℕ,
    feed T j <+: inscribe (atBlock V) W (lifted T i) j
  | 0 => (feed_upgrade T j).trans (feedback_cap_prefix T V W j)
  | i+1 => by
    have a : feed T j <+: lifted T 1 j := by
      rw [show lifted T 1 = largeRows (lifted T 0) from lifted_succ T 0]
      exact ((feed_upgrade T j).trans (upgrade_move T j)).trans
        (by unfold largeRows capStep; exact List.prefix_append _ _)
    exact (a.trans (lifted_prefix (Nat.succ_le_succ (Nat.zero_le i)) j)).trans
      (step_inscribe _ _ _ _)

/-- **The block of a described tape, with the feedback row of the base step in place.** For
any tape that `describe` parses, Codex's `writeExpr` halts on a block of the same rank
containing the seed block, and the base step with its feedback row over that block is in
place in the root given by the stages of the description. -/
theorem written_fed (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some w) :
    ∃ r, Hits (writeExpr T w) r ∧ Block r.1 (w.val F) ∧ (ω:O)^(w.val F) = w.val F ∧
      factorRows <+: r.1 ∧
      InPlace (ceilingRows T (lastStage w)) (r.1 ++ feed T (slot r.1)) := by
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  have pw := described_printable g k
  cases w with
  | seed =>
    have sp := root_spare (T:=T) (F:=F) g (le_refl 0)
    refine ⟨(factorRows,[]),?_,sp.block,sp.eps,sp.factor,sp.free.trans (.pre ?_ (.refl _))⟩
    · rw [writeExpr]
      exact ret_hits _
    · refine (List.prefix_append_right_inj _).mpr ?_
      exact ((feed_upgrade T _).trans (upgrade_move T _)).trans
        (by unfold largeRows capStep; exact List.prefix_append _ _)
  | move i u v s =>
    obtain ⟨pr,cu,cv,cs,ss⟩ := cl
    obtain ⟨_,pu,pv,ps⟩ := pw
    have a : lastStage (.move i u v s) ≤ lastStage (.move i u v s) := le_rfl
    conv at a => lhs; rw [lastStage]
    simp only [max_le_iff] at a
    obtain ⟨A,h₁,g₁⟩ := (write_spec_aux g (lastStage (.move i u v s)) (u.wt+1)).1 i u
      (by omega) a.2.1 pu cu
    obtain ⟨B,h₂,g₂⟩ := (write_spec_aux g (lastStage (.move i u v s)) (v.wt+1)).1 i v
      (by omega) a.2.2.1 pv cv
    obtain ⟨C,h₃,g₃⟩ := (write_spec_aux g (lastStage (.move i u v s)) (cnfWt s+1)).2 i s
      (by omega) a.2.2.2 ps cs ss
    obtain ⟨out,R,y⟩ := record_spare g g₁ g₂ g₃ pr a.1
    refine ⟨out,?_,y.block,y.eps,y.factor,y.free.trans (.pre ?_ (.refl _))⟩
    · rw [writeExpr]
      exact h₁.next (h₂.next (h₃.next R))
    · exact (List.prefix_append_right_inj _).mpr (feed_stage T _ _ _ i)

/-! ## Naming an index step over such a block -/

/-- A tape with one more row in place in a root is named at that root, by Codex's search. -/
theorem atRoot_place (g : Jumps T F) {Z : Pat} {t : Row × ℕ}
    (d : InPlace (ceilingRows T n) (Z ++ [t])) :
    ∃ c, Hits (atRoot T n Z) c ∧ nameChild T (n,c) = some (stem ++ Z) := by
  have tb : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  obtain ⟨xs,w⟩ := reach_walk (d.reaches tb)
  have p : stem ++ Z <+: stem ++ (Z ++ [t]) :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨c,k⟩ := located_at g (n:=n) w (k:=(stem ++ Z).length) (by simp; omega) (by simp)
  rw [← List.prefix_iff_eq_take.mp p] at k
  have b : nameChild T (n,c) = some (stem ++ Z) := k
  obtain ⟨m,ij,e⟩ := search_halts (p:=fun p : ℕ × ℕ =>
    decide (nameChild T (n,p.1) = some (stem ++ Z))) (i:=(c,0)) (by simp [b])
  exact ⟨ij.1,⟨m,by simp [atRoot,thenDo,e,ret]⟩,of_decide_eq_true (search_some e)⟩

/-- **The index step of the base step over a block with the feedback row in place is named.**
The letter is any block that is in place in the block together with one more row. -/
theorem fed_named (g : Jumps T F) (hY : Block Y z) (eY : (ω:O)^z = z) (fY : factorRows <+: Y)
    (d : InPlace (ceilingRows T n) (Y ++ feed T (slot Y))) {t : Row × ℕ}
    (dX : InPlace Y (X ++ [t])) :
    ∃ c, Hits (atRoot T n (Y ++ Product.placed T X (slot Y))) c ∧
      nameChild T (n,c) = some (stem ++ (Y ++ Product.placed T X (slot Y))) := by
  have lY : 0 < Y.length := List.IsPrefix.length_le (front_of_factor fY)
  have d2 := d.trans (fed_inplace g hY eY lY dX)
  rw [place_at,layer_snoc,← place_at] at d2
  exact atRoot_place g d2
/-! ## Words in the epsilon step over any described base -/

theorem base_of_described (k : describe (epsStep 5) (stem ++ U) = some w) :
    Block U (w.val εF) ∧ (ω:O)^(w.val εF) = w.val εF ∧ 0 < U.length := by
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  obtain ⟨_,rz,_,_⟩ := describe_in epsilon_jump k
  obtain rfl := hasRankRaw_unique hU.rank rz
  exact ⟨hU,eU,lU⟩

/-- Write the block of the description, then name the index step with the letter
`omegaLetter h` over it. -/
def epsAt (T : ℕ → Pat) (w : Expr) (h : ℕ) : Trial ℕ :=
  (writeExpr T w).thenDo fun r =>
    atRoot T (lastStage w) (r.1 ++ Product.placed T (omegaLetter h) (slot r.1))

theorem epsAt_hits (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some w) (h : ℕ) :
    ∃ c Y, Hits (epsAt T w h) c ∧ Block Y (w.val F) ∧ (ω:O)^(w.val F) = w.val F ∧
      0 < Y.length ∧ nameChild T (lastStage w,c) =
        some (stem ++ (Y ++ Product.placed T (omegaLetter h) (slot Y))) := by
  obtain ⟨r,hr,hY,eY,fY,d⟩ := written_fed g k
  obtain ⟨c,hc,nm⟩ := fed_named g hY eY fY d (X:=omegaLetter h)
    (t:=nodeRow 3 (slot (omegaLetter h))) (.pre fY (omega_factor (h+1)))
  exact ⟨c,r.1,hr.next hc,hY,eY,List.IsPrefix.length_le (front_of_factor fY),nm⟩

section program

def tryE (P : Pat) (n : ℕ) (e : SegE Unit) : Option Address :=
  if P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      ((epsAt epsStep w e.ht).run n).map fun c => (lastStage w,c)
  else none

/-- **The program for closing rows over a word in the epsilon step, over any base that
`describe` parses.** -/
def epsG : LimitCode :=
  fun P n _ => firstSome (fun c => tryE P n (SegE.ofNat (fun _ => ()) c c)) n

end program

theorem tryE_sound {n : ℕ} {e : SegE Unit} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryE P n e = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold tryE at h
  by_cases c : P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c0,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',Y,hit,hY,eY,lY,nm⟩ := epsAt_hits g hw e.ht
  obtain rfl := trial_value hit hc
  obtain ⟨_,_,a,ra,da,_⟩ := nameChild_sound g nm
  obtain ⟨hU,eU,lU⟩ := base_of_described hw
  have r1 := (expr_twin g e hU eU lU).1.rank
  rw [← c] at r1
  have r2 := (expr_twin g e hY eY lY).2.rank
  rw [hasRankRaw_unique tg.2.1 r1,← hasRankRaw_unique ra r2]
  exact da

theorem epsG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : epsG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryE_sound tg hc

/-- **The class: a decidable condition on the tape.** A closing row over a word in the
epsilon step and its closings, over the row part of any recognized Mixed tape (any stage). -/
def EpsG (P : Pat) : Prop :=
  ∃ (U : Pat) (e : SegE Unit) (w : Expr),
    P = stem ++ closeAt U (e.den (fun _ => epsStep) (slot U)) ∧
    describe (epsStep 5) (stem ++ U) = some w

theorem epsG_solves {P : Pat} (K : EpsG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (epsG P n s).isSome = true := by
  obtain ⟨U,e,w,eP,k⟩ := K
  have g := epsilon_jump
  obtain ⟨c',_,⟨n₁,hit⟩,_⟩ := epsAt_hits g k e.ht
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  refine ⟨max n₁ (segCode e+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=segCode e) ?_ (by omega)
  rw [segCode_spec e _ le_rfl]
  unfold tryE
  rw [bU,if_pos eP,k]
  change (((epsAt epsStep w e.ht).run n).map fun c => (lastStage w,c)).isSome = true
  rw [(epsAt epsStep w e.ht).stays l1 hit]
  rfl

theorem epsG_law : LimitLawOn EpsG epsG :=
  ⟨fun _ _ tg _ _ _ _ _ h => epsG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := epsG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-! ## The smallest interior pointer over any described base -/

theorem eps_form {z : O} (h : (ω:O)^z = z) : ∃ α, ε_ α = z := by
  have m : z ∈ Set.range (veblen 1) := by
    refine (mem_range_veblen one_ne_zero).mpr fun b hb => ?_
    obtain rfl : b = 0 := Order.lt_one_iff.mp hb
    rw [veblen_zero]
    exact h
  exact m

/-- The ordinal notation `ω`. -/
def omegaNote : NONote := ⟨ONote.oadd 1 1 0,ONote.NF.oadd (by infer_instance) 1 ONote.NFBelow.zero⟩

theorem omegaNote_repr : omegaNote.repr = ω := by
  show ONote.repr (ONote.oadd 1 1 0) = ω
  simp [ONote.repr]

/-- The limit lane's smallest interior pointer over the base `U`. -/
def innerTape (U : Pat) : Pat :=
  stem ++ closeAt (U ++ [BOGainMultiplication.stub (slot U)]) [nodeRow (slot U) (slot U + 1)]

/-- Write the block of the description, find a letter of rank `ω^ω` by Codex's small-code
search, and name the index step with that letter. -/
def innerAt (T : ℕ → Pat) (w : Expr) : Trial ℕ :=
  (writeExpr T w).thenDo fun r =>
    (smallTrial omegaNote).thenDo fun X =>
      atRoot T (lastStage w) (r.1 ++ Product.placed T X (slot r.1))

theorem innerAt_hits (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some w) :
    ∃ c Y X, Hits (innerAt T w) c ∧ Block Y (w.val F) ∧ (ω:O)^(w.val F) = w.val F ∧
      0 < Y.length ∧ Block X ((ω:O)^(ω:O)) ∧
      nameChild T (lastStage w,c) = some (stem ++ (Y ++ Product.placed T X (slot Y))) := by
  obtain ⟨r,hr,hY,eY,fY,d⟩ := written_fed g k
  obtain ⟨fu,X,pk⟩ := pick_total omegaNote
  obtain ⟨bX,dX⟩ := pick_sound pk
  rw [omegaNote_repr] at bX
  obtain ⟨c,hc,nm⟩ := fed_named g hY eY fY d (X:=X) (t:=nodeRow 3 (slot X)) (.pre fY dX)
  have hx : Hits (smallTrial omegaNote) X := ⟨fu,pk⟩
  exact ⟨c,r.1,X,hr.next (hx.next hc),hY,eY,List.IsPrefix.length_le (front_of_factor fY),bX,nm⟩

section program

def tryN (P : Pat) (n : ℕ) : Option Address :=
  if P = innerTape (baseOf P).dropLast then
    (describe (epsStep 5) (stem ++ (baseOf P).dropLast)).bind fun w =>
      ((innerAt epsStep w).run n).map fun c => (lastStage w,c)
  else none

/-- **The program for the smallest interior pointer over any base that `describe` parses.** -/
def innerG : LimitCode := fun P n _ => tryN P n

end program

theorem inner_base (U : Pat) : (baseOf (innerTape U)).dropLast = U := by
  rw [innerTape,baseOf_close,List.dropLast_concat]

theorem innerG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : innerG P n s = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  change tryN P n = some i at h
  unfold tryN at h
  by_cases c : P = innerTape (baseOf P).dropLast
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c0,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',Y,X,hit,hY,eY,lY,bX,nm⟩ := innerAt_hits g hw
  obtain rfl := trial_value hit hc
  obtain ⟨_,_,a,ra,da,_⟩ := nameChild_sound g nm
  obtain ⟨hU,eU,lU⟩ := base_of_described hw
  obtain ⟨α,eα⟩ := eps_form eU
  rw [← eα] at hU hY
  have r1 := (inner_close hU lU).rank
  have r1' : HasRankRaw P (ε_ (α + (ω:O)^(ω:O))) := by
    rw [c]
    exact r1
  have r2 := (base_step.index bX hY lY).rank
  rw [hasRankRaw_unique tg.2.1 r1',← hasRankRaw_unique ra r2]
  exact da

/-- **The class.** The smallest interior pointer over the row part of any recognized Mixed
tape. -/
def InnerG (P : Pat) : Prop :=
  ∃ (U : Pat) (w : Expr), P = innerTape U ∧ describe (epsStep 5) (stem ++ U) = some w

theorem innerG_solves {P : Pat} (K : InnerG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (innerG P n s).isSome = true := by
  obtain ⟨U,w,rfl,k⟩ := K
  obtain ⟨c',_,_,⟨n₁,hit⟩,_⟩ := innerAt_hits epsilon_jump k
  refine ⟨n₁,fun n hn s' => ?_⟩
  change (tryN (innerTape U) n).isSome = true
  unfold tryN
  rw [inner_base,if_pos rfl,k]
  change (((innerAt epsStep w).run n).map fun c => (lastStage w,c)).isSome = true
  rw [(innerAt epsStep w).stays hn hit]
  rfl

theorem innerG_law : LimitLawOn InnerG innerG :=
  ⟨fun _ _ tg _ _ _ _ _ h => innerG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := innerG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-! ## The same two shapes over the chain's reading bases -/

theorem feed_reader (T : ℕ → Pat) (V : Pat) (j : ℕ) :
    feed T j <+: Product.withReader (atBlock V) T j := by
  rw [feed]
  unfold Product.withReader Product.attach atBlock extendBy pairAt
  simp only [List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩

/-- Over a reading base of the chain, the base step with any in-place letter is in place
below the next self-position base. -/
theorem reading_letter (g : Jumps T F) {a : O} {m k : ℕ} (hV : Block V a)
    (dV : InPlace (pb T m) (V ++ [nodeRow 3 (slot V)])) (dX : InPlace (seqB T V m k) X) :
    InPlace (pb T (m+1)) (seqB T V m k ++ Product.placed T X (slot (seqB T V m k))) := by
  have d := seqB_inplace g hV m dV k
  rw [seqB_succ g hV] at d
  exact (d.trans (.pre ((List.prefix_append_right_inj _).mpr (feed_reader T V _)) (.refl _))).trans
    (fed_inplace g (seqB_block g hV m k) (rB_eps g a m k) (seqB_len T V m k) dX)

def lvLe (p : Src) (m : ℕ) : Bool := p.lv4.any fun mp => decide (mp ≤ m)

theorem lvLe_spec {p : Src} {m : ℕ} (h : lvLe p m = true) : ∃ mp, p.lv4 = some mp ∧ mp ≤ m := by
  unfold lvLe at h
  cases e : p.lv4 with
  | none =>
    rw [e] at h
    cases h
  | some mp =>
    rw [e] at h
    exact ⟨mp,rfl,of_decide_eq_true h⟩

theorem lvLe_of {p : Src} {m mp : ℕ} (h : p.lv4 = some mp) (l : mp ≤ m) : lvLe p m = true := by
  unfold lvLe
  rw [h]
  simp [l]

section program

def epsCTry (P : Pat) (p : Src) (m k : ℕ) (e : SegE Unit) : Option Pat :=
  if lvLe p m = true ∧
      P = stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k))) then
    some (stem ++ (gBase p m k ++
      Product.placed epsStep (omegaLetter e.ht) (slot (gBase p m k))))
  else none

def epsCTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => epsCTry P (Src.ofNat c.unpair.1 c.unpair.1) c.unpair.2.unpair.1
    c.unpair.2.unpair.2.unpair.1
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2.unpair.2 c.unpair.2.unpair.2.unpair.2)) n

def innerCTry (P : Pat) (p : Src) (m k : ℕ) : Option Pat :=
  if lvLe p m = true ∧ P = innerTape (gBase p m k) then
    some (stem ++ (gBase p m k ++
      Product.placed epsStep [nodeRow 3 4,nodeRow 4 5] (slot (gBase p m k))))
  else none

def innerCTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => innerCTry P (Src.ofNat c.unpair.1 c.unpair.1) c.unpair.2.unpair.1
    c.unpair.2.unpair.2) n

end program

theorem gBase_data {p : Src} {m : ℕ} (h : lvLe p m = true) (k : ℕ) :
    ∃ z, Block (gBase p m k) z ∧ (ω:O)^z = z ∧ 0 < (gBase p m k).length ∧
      ∀ X, InPlace (gBase p m k) X → CompositeInput (stem ++ (gBase p m k ++
        Product.placed epsStep X (slot (gBase p m k)))) := by
  have g := epsilon_jump
  obtain ⟨mp,hp,le⟩ := lvLe_spec h
  obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g p mp hp
  have dV := pb_keep g le d
  exact ⟨_,seqB_block g hV m k,rB_eps g _ m k,seqB_len _ _ m k,fun X dX =>
    .old (Covered.path (reached_of_inplace g (m+1) (reading_letter g hV dV dX)))⟩

theorem epsCTry_spec {P Q : Pat} {p : Src} {m k : ℕ} {e : SegE Unit}
    (h : epsCTry P p m k e = some Q) :
    CompositeInput Q ∧ ∀ x, HasRankRaw P x → HasRankRaw Q x := by
  unfold epsCTry at h
  by_cases c : lvLe p m = true ∧
      P = stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lv,eP⟩ := c
  obtain rfl := Option.some.inj h
  obtain ⟨z,hB,eB,lB,cp⟩ := gBase_data lv k
  refine ⟨cp _ (omega_chain _ _ _ _ _),fun x rx => ?_⟩
  obtain ⟨c1,c2⟩ := expr_twin epsilon_jump e hB eB lB
  rw [eP] at rx
  rw [hasRankRaw_unique rx c1.rank]
  exact c2.rank

theorem innerCTry_spec {P Q : Pat} {p : Src} {m k : ℕ}
    (h : innerCTry P p m k = some Q) :
    CompositeInput Q ∧ ∀ x, HasRankRaw P x → HasRankRaw Q x := by
  unfold innerCTry at h
  by_cases c : lvLe p m = true ∧ P = innerTape (gBase p m k)
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lv,eP⟩ := c
  obtain rfl := Option.some.inj h
  obtain ⟨z,hB,eB,lB,cp⟩ := gBase_data lv k
  refine ⟨cp _ (.pre (factor_seqB _ _ _ _) omega_omega.1),fun x rx => ?_⟩
  obtain ⟨α,eα⟩ := eps_form eB
  rw [← eα] at hB
  rw [eP] at rx
  rw [hasRankRaw_unique rx (inner_close hB lB).rank]
  exact (base_step.index omega_omega.2 hB lB).rank

/-- Closing rows over a word in the epsilon step, over a reading base of the chain. -/
def EpsC (P : Pat) : Prop :=
  ∃ (p : Src) (mp m k : ℕ) (e : SegE Unit), p.lv4 = some mp ∧ mp ≤ m ∧
    P = stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k)))

/-- The smallest interior pointer over a reading base of the chain. -/
def InnerC (P : Pat) : Prop :=
  ∃ (p : Src) (mp m k : ℕ), p.lv4 = some mp ∧ mp ≤ m ∧ P = innerTape (gBase p m k)

theorem epsC_law : LimitLawOn EpsC (twinCode epsCTwin) := by
  refine (twin_law (tw:=epsCTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h).mono ?_
  · intro P n Q x h tg
    obtain ⟨c,hc⟩ := firstSome_some h
    exact (epsCTry_spec hc).2 x tg.2.1
  · rintro P ⟨p,mp,m,k,e,hp,le,rfl⟩
    let c := Nat.pair p.code (Nat.pair m (Nat.pair k (segCode e)))
    have hit : (epsCTwin (stem ++ closeAt (gBase p m k)
        (e.den (fun _ => epsStep) (slot (gBase p m k)))) (c+1)).isSome = true := by
      refine firstSome_hits (c:=c) ?_ (Nat.lt_succ_self c)
      simp only [c,Nat.unpair_pair]
      rw [Src.ofNat_code p _ le_rfl,segCode_spec e _ le_rfl]
      unfold epsCTry
      rw [if_pos ⟨lvLe_of hp le,rfl⟩]
      rfl
    obtain ⟨Q,hQ⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨c',hc'⟩ := firstSome_some hQ
    exact ⟨c+1,Q,hQ,(epsCTry_spec hc').1⟩

theorem innerC_law : LimitLawOn InnerC (twinCode innerCTwin) := by
  refine (twin_law (tw:=innerCTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h).mono ?_
  · intro P n Q x h tg
    obtain ⟨c,hc⟩ := firstSome_some h
    exact (innerCTry_spec hc).2 x tg.2.1
  · rintro P ⟨p,mp,m,k,hp,le,rfl⟩
    let c := Nat.pair p.code (Nat.pair m k)
    have hit : (innerCTwin (innerTape (gBase p m k)) (c+1)).isSome = true := by
      refine firstSome_hits (c:=c) ?_ (Nat.lt_succ_self c)
      simp only [c,Nat.unpair_pair]
      rw [Src.ofNat_code p _ le_rfl]
      unfold innerCTry
      rw [if_pos ⟨lvLe_of hp le,rfl⟩]
      rfl
    obtain ⟨Q,hQ⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨c',hc'⟩ := firstSome_some hQ
    exact ⟨c+1,Q,hQ,(innerCTry_spec hc').1⟩

/-! ## The combined program -/

def allCode10 : LimitCode :=
  orCode allCode9 (orCode epsG (orCode innerG (orCode (twinCode epsCTwin) (twinCode innerCTwin))))

def Covered10 (P : Pat) : Prop := Covered9 P ∨ EpsG P ∨ InnerG P ∨ EpsC P ∨ InnerC P

theorem all_law10 : LimitLawOn Covered10 allCode10 :=
  all_law9.or (epsG_law.or (innerG_law.or (epsC_law.or innerC_law)))

theorem limitLaw_of_rest10 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered10 P) f) :
    LimitLaw (orCode allCode10 f) := by
  refine limitLaw_iff.mpr ((all_law10.or h).mono fun P n => ?_)
  by_cases c : Covered10 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.record_spare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.written_fed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fed_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reading_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsC_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerC_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law10
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest10
