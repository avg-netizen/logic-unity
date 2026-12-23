import LogicUnity.CrossRepo.RoadCrossRootUniqNear
import LogicUnity.CrossRepo.RankWidthSeed
import LogicUnity.CrossRepo.RawValidExpansion
import LogicUnity.Lanes.AstraA8.Packets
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
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)

/-- The row that copies everything from row `h` on. -/
def againRow (h n : ℕ) : Row × ℕ := ([h,n+1,n+2],1)

theorem again_at {h n : ℕ} (l : h ≤ n) : RowAt (n+1) (againRow h n) := by
  refine ⟨?_,show 3 ≤ 3 by decide,rfl,rfl,.inl ⟨by simp [againRow],by simp [againRow]⟩⟩
  simp [againRow,Increasing,List.pairwise_cons]; omega

theorem optMap_total {α β : Type} (f : α → Option β) (g : α → β) : ∀ l : List α,
    (∀ x∈l, f x = some (g x)) → optMap f l = some (l.map g)
  | [], _ => rfl
  | x::l, h => by
    rw [optMap,h x (.head _),optMap_total f g l fun y m => h y (.tail _ m)]; rfl

theorem again_copy {H B : Pat} (v : Valid (H++B)) (hH : 2 ≤ H.length) (pos : 0 < B.length) :
    copied (H++B++[againRow (H.length+1) (H++B).length]) =
      some (H++B++liftAt (H.length+1) B.length B) := by
  have n : (H++B).length = H.length+B.length := List.length_append
  have c : cutLo (againRow (H.length+1) (H++B).length) = H.length+1 := rfl
  have d : cutHi (againRow (H.length+1) (H++B).length) = (H++B).length+1 := rfl
  have sp : spanRows (H++B) (againRow (H.length+1) (H++B).length) = B := by
    rw [spanRows,c,d,Nat.add_sub_cancel,List.drop_left,List.take_of_length_le (by omega)]
  rw [copied_concat (by omega)]
  change (if 3 < 1+2 ∨ H.length+1 < 1 then none else
    (optMap (remap (againRow (H.length+1) (H++B).length))
      (spanRows (H++B++[againRow (H.length+1) (H++B).length]) (againRow (H.length+1) (H++B).length))).map
      ((H++B++[againRow (H.length+1) (H++B).length]).dropLast++·)) = _
  rw [if_neg (by omega),span_snoc (by rw [c]; omega) (by rw [c,d]; omega) (by rw [d]),
    List.dropLast_concat,sp,
    optMap_total _ (mapRow (sh (H.length+1) B.length)) B]
  · rfl
  intro r m
  have bd : ∀ x∈r.1, x ≤ (H++B).length+1 := by
    intro x hx
    have := RawReplicaSweep.valid_suffix_bounds v rfl rfl r m x hx
    omega
  change (if 3 < 1+2 ∨ H.length+1 = 0 then none else
    optMap (apEntry (againRow (H.length+1) (H++B).length).1 1) r.1).map (fun t => (t,r.2)) = _
  rw [if_neg (by omega),optMap_total _ (sh (H.length+1) B.length) r.1]
  · rfl
  intro x hx
  have := bd x hx
  simp [againRow,apEntry,fromEnd,sh]
  split_ifs
  · exact ⟨by omega,rfl⟩
  · exact ⟨by omega,congrArg some (by omega)⟩

theorem again_rank {H B : Pat} {a : O} (v : Valid (H++B)) (s : Stable (H++B)) (hH : 2 ≤ H.length)
    (pos : 0 < B.length) (r : HasRankRaw (H++B++liftAt (H.length+1) B.length B) a) :
    Valid (H++B++[againRow (H.length+1) (H++B).length]) ∧
    Stable (H++B++[againRow (H.length+1) (H++B).length]) ∧
    HasRankRaw (H++B++[againRow (H.length+1) (H++B).length]) a := by
  have cp := again_copy v hH pos
  refine ⟨RawBLPWellFormed.valid_snoc v (again_at (by simp; omega)),stable_append_unsuitable s rfl,?_⟩
  refine .trans (short_case v (show 3 ≤ 4 by decide) (by rw [cp]; exact Option.some_ne_none _)) ?_ r
  exact stable_M (RawTransientClosure.valid_concat v v) (RawTransientClosure.stable_concat v s s) cp

theorem copies_add (a : ℕ) (B : Pat) (m : ℕ) : ∀ n, RawTransientClosure.copies a B (m+n) =
    RawTransientClosure.copies a B m++(RawTransientClosure.copies a B n).map (mapRow (sh a (B.length*m)))
  | 0 => by simp [RawTransientClosure.copies]
  | n+1 => by
    rw [← Nat.add_assoc,RawTransientClosure.copies,copies_add a B m n,RawTransientClosure.copies,
      List.map_append,List.append_assoc,List.map_map]
    congr 2
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,sh,Nat.mul_add]
    split_ifs <;> omega

theorem emit_append (T : ℕ → Pat) (es : Digits) : ∀ (ds : Digits) (U : Pat),
    emitDigits T U (ds++es) = emitDigits T (emitDigits T U ds) es
  | [], _ => rfl
  | _::ds, _ => emit_append T es ds _

/-- If the last coefficient of `f` is `2·m`, the last `m` copies can be replaced by one row. -/
theorem half_tape {f : NONote} (l : f.repr < (ω:O)^(ω:O)) {ds : Digits} {X : Pat} {m : ℕ} (hm : 0 < m)
    (e : Compose.Tm.epsDig f.1 = ds++[(X,2*m)]) :
    ∃ P : Pat, Valid P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ stem <+: P ∧
      P.length+m*(2+X.length) = stem.length+cD (.low f)+1 := by
  have b := Compose.Tm.pTape_block (Compose.Tm.nf_atom f)
    (by rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono l)
  rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at b
  have len := place_len l
  have w : Compose.Tm.pTape (.ep f .z) = epsilonBody (Compose.Tm.epsDig f.1) := atom_tape f
  rw [w,e,epsilonBody,emit_append] at b len
  generalize emitDigits epsStep rootZero ds = U at b len
  change Block (U++RawTransientClosure.copies (slot U) (Product.placed epsStep X (slot U)) (2*m)) _ at b
  change (U++RawTransientClosure.copies (slot U) (Product.placed epsStep X (slot U)) (2*m)).length = _ at len
  have wl : (Product.placed epsStep X (slot U)).length = 2+X.length := by
    rw [Product.placed,List.length_append,relabel_len]; rfl
  generalize Product.placed epsStep X (slot U) = W at b len wl
  rw [Nat.two_mul,copies_add] at b len
  have cl := RawTransientClosure.copies_len (slot U) W m
  rw [← cl] at b len
  generalize RawTransientClosure.copies (slot U) W m = B at b len cl
  have a : stem++(U++(B++B.map (mapRow (sh (slot U) B.length)))) =
      (stem++U)++B++liftAt ((stem++U).length+1) B.length B := by
    simp only [List.append_assoc]; rfl
  have r := b.rank
  have v := b.root.valid
  have s := b.root.stable
  rw [a] at r v s
  have hB : 0 < B.length := by rw [cl,wl]; positivity
  have pre : 2 ≤ ((stem++U)++B).length := by simp; omega
  have vP : Valid ((stem++U)++B) := v.prefix ((List.prefix_append base _).trans (by simp only [stem,List.append_assoc]; exact List.prefix_refl _)) (List.prefix_append ..)
  have sP : Stable ((stem++U)++B) := stable_prefix v s (List.prefix_append ..)
  obtain ⟨x,y,z⟩ := again_rank vP sP (by simp; omega) hB r
  refine ⟨_,x,y,z,⟨_,by simp only [List.append_assoc]; rfl⟩,?_⟩
  simp only [List.length_append,List.length_map,List.length_singleton] at len ⊢
  rw [cl,wl,Nat.mul_comm] at len ⊢
  omega

theorem nat_low (n : ℕ) : (n:O) < (ω:O)^(ω:O) :=
  (natCast_lt_omega0 n).trans_le (right_le_opow _ one_lt_omega0)

theorem nat_repr (n : ℕ) : (NONote.ofNat n).repr = (n:O) := by
  cases n with
  | zero => simp [NONote.repr,NONote.ofNat]
  | succ n => simp [NONote.repr,NONote.ofNat]

/-- At rank `ε_(2m)` there is a valid stable tape with `2m+7` rows; the class needs `4m+6`. -/
theorem half_nat {m : ℕ} (hm : 0 < m) :
    (∃ P : Pat, Valid P ∧ Stable P ∧ HasRankRaw P (ε_ ((2*m : ℕ):O)) ∧ stem <+: P ∧ P.length = 2*m+7) ∧
    (stem++tapeS (.low (NONote.ofNat (2*m)))).length = 4*m+6 := by
  obtain ⟨k,hk⟩ : ∃ k, 2*m = k+1 := ⟨2*m-1,by omega⟩
  have rp : (NONote.ofNat (2*m)).repr = ((2*m : ℕ):O) := nat_repr _
  have l : (NONote.ofNat (2*m)).repr < (ω:O)^(ω:O) := by
    rw [rp]
    exact nat_low _
  have dg : Compose.Tm.epsDig (NONote.ofNat (2*m)).1 = []++[(([]:Pat),2*m)] := by
    rw [hk]; rfl
  have c : cD (.low (NONote.ofNat (2*m))) = 3+4*m := by
    rw [cD,← dig_cost (NONote.ofNat (2*m)).2 l,dg]
    simp; omega
  constructor
  · obtain ⟨P,a,b,r,s,e⟩ := half_tape l hm dg
    refine ⟨P,a,b,by rwa [rp] at r,s,?_⟩
    rw [c] at e
    change P.length+m*(2+0) = 3+(3+4*m)+1 at e
    omega
  · rw [List.length_append,tapeS_len (D := .low _) (.inl l),c]
    change 3+(3+4*m) = _; omega

/-- A tape of rank `ε₀` with two rows after the stem; the class needs three. -/
theorem seed_shorter : Valid RankWidth.seed ∧ Stable RankWidth.seed ∧ HasRankRaw RankWidth.seed ε₀ ∧
    stem <+: RankWidth.seed ∧ RankWidth.seed.length = 5 ∧ (stem++tapeS (.low 0)).length = 6 :=
  ⟨RankWidth.seed_valid,RankWidth.seed_stable,RankWidth.seed_rank,List.prefix_append ..,rfl,by
    rw [List.length_append,tapeS_len (D := .low 0) (.inl (opow_pos _ omega0_pos))]; rfl⟩

/-- Against the length of `stem ++ tapeS (.low f)` the saving is not bounded. This is the least length in the class: `class_least` in `RoadCrossRootUniqGap`. -/
theorem gap_unbounded (n : ℕ) : ∃ (f : NONote) (P : Pat), f.repr < (ω:O)^(ω:O) ∧ Valid P ∧ Stable P ∧
    HasRankRaw P (ε_ f.repr) ∧ P.length+n ≤ (stem++tapeS (.low f)).length := by
  obtain ⟨⟨P,a,b,r,_,e⟩,q⟩ := half_nat (Nat.succ_pos n)
  have rp : (NONote.ofNat (2*(n+1))).repr = ((2*(n+1) : ℕ):O) := nat_repr _
  refine ⟨NONote.ofNat (2*(n+1)),P,?_,a,b,by rwa [rp],by rw [q,e]; omega⟩
  rw [rp]
  exact nat_low _

/-- A tape shorter than the class at a rank `ε_f`, `f < ω^ω`, lies in no cone of a chain. -/
theorem short_outside {T : ℕ → Pat} {F : O → O} (g : Jumps T F) {f : NONote} (l : f.repr < (ω:O)^(ω:O))
    {P : Pat} (r : HasRankRaw P (ε_ f.repr)) (s : P.length < (stem++tapeS (.low f)).length) (n : ℕ) :
    ¬ Reaches (family T n) P := fun u => (family_eps g l u r).not_gt s

theorem seed_outside {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (n : ℕ) :
    ¬ Reaches (family T n) RankWidth.seed := by
  obtain ⟨_,_,r,_,a,b⟩ := seed_shorter
  refine short_outside g (f := 0) (opow_pos _ omega0_pos) ?_ (by rw [a,b]; decide) n
  exact r
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
