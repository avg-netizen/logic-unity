import LogicUnity.CrossRepo.RoadCrossRootOpsGrowCount

/-!
# CROSS-ROOT: the numbers of names with `k` rows below `ε₀` and below `ε_(ω^ω)`

* **`count_e0`**: `countL K [1,…,K]` is the list of the numbers `numU ε₀ 2, …, numU ε₀ (K+2)`; the cells below `ε₀` are the towers `tt 0 < tt 1 < …`, with the weights `1, 2, …`.
* `cW_some`: the cell `(f,n)` has weight `3+n+Σ (i+2)·c_i` for `f = Σ ω^i·c_i < ω^ω`. **`count_ew`**: `countL K (wAll K)` is the list of the numbers `numU (ε_(ω^ω)) 2, …`.
* **`values_e0`**: `1, 1, 2, 4, 9, 19, 42, 90, 196, 421, 908, 1942, 4159, 8859, 18855` for `k = 2, …, 16`. **`values_ew`**: `1, 1, 2, 4, 10, 23, 56, 134, 326, 785, 1901, 4579, 11045, 26563, 63862`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open Tm Bags
variable {c x y θ : O} {n k i j d m K : ℕ} {l : List ℕ} {f g : NONote}

/-! ## Below `ε₀` -/

theorem pos_none (n : ℕ) : pos (none,n) < ε₀ := by
  have h := (cell_self (none,n))
  exact ((inCell_iff _).mp h).zone
theorem pos_some (f : NONote) (n : ℕ) : ε_ f.repr ≤ pos (some f,n) ∧ pos (some f,n) < ε_ (f.repr+1) := ((inCell_iff _).mp (cell_self (some f,n))).zone
theorem pos_mono (g : Option NONote) (h : n < m) : pos (g,n) < pos (g,m) := eT_mono g h

/-- **The number of names below `ε₀` by recursion.** -/
theorem count_e0 (q : n ≤ K) : (countL K ((List.range K).map (·+1))).getD n 0 = numU ε₀ (n+2) := by
  have e : (List.range K).map (·+1) = ((List.range K).map fun i => ((none,i) : Cell)).map cW := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [cW_eq]; show i+1 = 1+i; omega
  rw [e]
  refine countL_spec (base_step.normal.strictMono.monotone zero_le) (eps_fix 0) ?_ ?_ ?_ n q
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => pos_mono none h
  · intro c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact pos_none i
  · rintro ⟨g,i⟩ w l
    cases g with
    | none =>
      rw [cW_eq] at w
      have : (bot none).length = 1 := rfl
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    | some f => exact absurd ((base_step.normal.strictMono.monotone zero_le).trans (pos_some f i).1) (not_le.mpr l)

/-! ## The weights of the cells above an epsilon number -/

/-- `Σ (i+2)·c_i` for `Σ ω^i·c_i`. -/
def wI : ONote → ℕ
  | .zero => 0
  | .oadd e n a => n*((natOf e).getD 0+2)+wI a

theorem emit_rows (ds : Digits) (U : Pat) : (emitDigits epsStep U ds).length = U.length+(ds.map fun d => d.2*(d.1.length+2)).sum := by
  induction ds generalizing U with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨X,k⟩ := d
    rw [emitDigits,ih,Product.sequence,List.length_append,RawTransientClosure.copies_len,placed_length]
    simp only [List.map_cons,List.sum_cons]
    rw [show (epsStep (slot U)).length = 2 from rfl]; ring
theorem bot_len (f : NONote) : (bot (some f)).length = 3+wI f.1 := by
  have key : ∀ o : ONote, ((epsDig o).map fun d => d.2*(d.1.length+2)).sum = wI o := by
    intro o
    induction o with
    | zero => rfl
    | oadd e n a _ ih =>
      rw [epsDig,List.map_cons,List.sum_cons,ih,wI]
      simp only [finitePowerBlocks,RawTransientClosure.copies_len]
      rw [show atomRows.length = 1 from rfl,Nat.one_mul]
  rw [bot,epsilonBody,emit_rows,key]; rfl
theorem cW_some (f : NONote) (n : ℕ) : cW (some f,n) = 3+wI f.1+n := by rw [cW_eq,bot_len]

/-! ## The indices below `ω^ω` -/

theorem natOf_ofNat : ∀ i : ℕ, natOf (ONote.ofNat i) = some i
  | 0 => rfl
  | i+1 => rfl
theorem repr_inj' (e : f.repr = g.repr) : f = g := Subtype.ext (by haveI := f.2; haveI := g.2; exact ONote.repr_inj.mp e)

/-- Every index below `ω^(i+1)` is `ω^i·c+a`, with the weight `c·(i+2)+wI a`. -/
theorem index_split (h : f.repr < (ω:O)^((i+1 : ℕ):O)) : ∃ (c : ℕ) (a : NONote), a.repr < (ω:O)^(i:O) ∧ f.repr = ω^(i:O)*c+a.repr ∧ wI f.1 = c*(i+2)+wI a.1 := by
  obtain ⟨o,no⟩ := f
  cases o with
  | zero => exact ⟨0,⟨0,.zero⟩,opow_pos _ omega0_pos,by simp [NONote.repr],by simp [wI]⟩
  | oadd e n a =>
    have lo := ONote.omega0_le_oadd e n a
    have ei := (opow_lt_opow_iff_right one_lt_omega0).mp (lo.trans_lt h)
    obtain ⟨k,hk⟩ := natOf_total no.fst (ei.trans (natCast_lt_omega0 _))
    have ke := natOf_repr hk
    rw [ke] at ei
    have ki : k < i+1 := by exact_mod_cast ei
    rcases Nat.lt_or_ge k i with q|q
    · refine ⟨0,⟨_,no⟩,?_,by simp,by simp⟩
      exact (no.below_of_lt (b:=(i:O)) (by rw [ke]; exact_mod_cast q)).repr_lt
    · obtain rfl : k = i := by omega
      refine ⟨n,⟨a,no.snd⟩,?_,?_,?_⟩
      · rw [← ke]; exact no.snd'.repr_lt
      · show (ONote.oadd e n a).repr = _; rw [ONote.repr,ke]; rfl
      · rw [wI,hk]; rfl
/-- All these are indices. -/
theorem index_join (c : ℕ) {a : NONote} (h : a.repr < (ω:O)^(i:O)) : ∃ f : NONote, f.repr = ω^(i:O)*c+a.repr ∧ wI f.1 = c*(i+2)+wI a.1 := by
  rcases Nat.eq_zero_or_pos c with rfl|p
  · exact ⟨a,by simp,by simp⟩
  · have r : (ONote.ofNat i).repr = (i:O) := ONote.repr_ofNat i
    have nf : (ONote.oadd (ONote.ofNat i) ⟨c,p⟩ a.1).NF := ONote.NF.oadd (ONote.nf_ofNat i) _ (a.2.below_of_lt' (by rw [r]; exact h))
    refine ⟨⟨_,nf⟩,?_,?_⟩
    · show (ONote.oadd _ _ _).repr = _; rw [ONote.repr,r]; rfl
    · rw [wI,natOf_ofNat]; rfl

/-- The weights `≤ b` of the indices below `ω^i`, in the order of the indices. -/
def wts : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | i+1, b => (List.range (b/(i+2)+1)).flatMap fun c => (wts i (b-c*(i+2))).map (c*(i+2)+·)

/-- **The list of the indices with their weights.** -/
theorem wts_list : ∀ i b, ∃ fs : List NONote, fs.map (fun f => wI f.1) = wts i b ∧ fs.Pairwise (fun f g => f.repr < g.repr) ∧
    (∀ f ∈ fs, f.repr < (ω:O)^(i:O)) ∧ ∀ f : NONote, f.repr < (ω:O)^(i:O) → wI f.1 ≤ b → f ∈ fs
  | 0, b => by
    refine ⟨[⟨0,.zero⟩],rfl,List.pairwise_singleton _ _,?_,?_⟩
    · intro f h; rw [List.mem_singleton.mp h]; exact opow_pos _ omega0_pos
    · intro f h _
      rw [Nat.cast_zero,opow_zero,Order.lt_one_iff] at h
      exact List.mem_singleton.mpr (repr_inj' h)
  | i+1, b => by
    choose fs e s lo all using fun c => wts_list i (b-c*(i+2))
    -- the indices `ω^i·c+a`
    have J : ∀ (c : ℕ) (a : NONote), ∃ f : NONote, a.repr < (ω:O)^(i:O) → f.repr = ω^(i:O)*c+a.repr ∧ wI f.1 = c*(i+2)+wI a.1 := fun c a => by
      by_cases h : a.repr < (ω:O)^(i:O)
      · obtain ⟨f,p⟩ := index_join c h; exact ⟨f,fun _ => p⟩
      · exact ⟨a,fun q => absurd q h⟩
    choose F hF using J
    have lt_next : ∀ {c d : ℕ} {a a' : NONote}, c < d → a.repr < (ω:O)^(i:O) → (ω:O)^(i:O)*c+a.repr < ω^(i:O)*d+a'.repr := fun {c d a a'} l h => by
      have : (ω:O)^(i:O)*c+a.repr < ω^(i:O)*(c+1:ℕ) := by rw [Nat.cast_succ,mul_add,mul_one]; exact (add_lt_add_iff_left _).mpr h
      exact (this.trans_le (mul_le_mul_right (by exact_mod_cast l) _)).trans_le le_self_add
    refine ⟨(List.range (b/(i+2)+1)).flatMap fun c => (fs c).map (F c),?_,?_,?_,?_⟩
    · rw [wts,List.map_flatMap]
      refine List.flatMap_congr fun c _ => ?_
      rw [← e c,List.map_map,List.map_map]
      exact List.map_congr_left fun a m => (hF c a (lo c a m)).2
    · rw [List.pairwise_flatMap]
      refine ⟨fun c _ => ?_,List.pairwise_lt_range.imp fun {c d} l f p g q => ?_⟩
      · rw [List.pairwise_map]
        refine (s c).imp_of_mem fun {a a'} m m' l => ?_
        rw [(hF c a (lo c a m)).1,(hF c a' (lo c a' m')).1]; exact (add_lt_add_iff_left _).mpr l
      · obtain ⟨a,m,rfl⟩ := List.mem_map.mp p
        obtain ⟨a',m',rfl⟩ := List.mem_map.mp q
        rw [(hF c a (lo c a m)).1,(hF d a' (lo d a' m')).1]; exact lt_next l (lo c a m)
    · intro f h
      obtain ⟨c,_,m0⟩ := List.mem_flatMap.mp h
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp m0
      rw [(hF c a (lo c a m)).1,Nat.cast_succ,opow_add_one]
      have := lt_next (a':=⟨0,.zero⟩) (Nat.lt_succ_self c) (lo c a m)
      refine (this.trans_eq (add_zero _)).trans ?_
      exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
    · intro f h w
      obtain ⟨c,a,la,r,v⟩ := index_split h
      have cb : c*(i+2) ≤ b := by omega
      refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr cb)),List.mem_map.mpr ⟨a,all c a la (by omega),?_⟩⟩
      exact repr_inj' ((hF c a la).1.trans r.symm)

theorem wI_big : ∀ {o : ONote}, o.NF → o.repr < (ω:O)^(ω:O) → o.repr < (ω:O)^((wI o:ℕ):O)
  | .zero, _, _ => opow_pos _ omega0_pos
  | .oadd e n a, h, l => by
    have ei := (opow_lt_opow_iff_right one_lt_omega0).mp ((ONote.omega0_le_oadd e n a).trans_lt l)
    obtain ⟨k,hk⟩ := natOf_total h.fst ei
    refine (h.below_of_lt (b:=((wI (.oadd e n a):ℕ):O)) ?_).repr_lt
    rw [natOf_repr hk,wI,hk]
    have := Nat.mul_le_mul_right (k+2) n.pos
    show ((k:ℕ):O) < ((n*(k+2)+wI a:ℕ):O)
    exact_mod_cast (by omega : k < n*(k+2)+wI a)

/-- The weights `≤ K` of the cells below `ε_(ω^ω)`, in the order of the cells. -/
def wAll (K : ℕ) : List ℕ := (List.range K).map (·+1)++(if 3 ≤ K then (wts K (K-3)).flatMap fun w => (List.range (K-3-w+1)).map (3+w+·) else [])

/-- **The number of names below `ε_(ω^ω)` by recursion.** -/
theorem count_ew (q : n ≤ K) : (countL K (wAll K)).getD n 0 = numU powerLimit (n+2) := by
  obtain ⟨fs,e,s,lo,all⟩ := wts_list K (K-3)
  have low : ∀ f : NONote, f.repr < (ω:O)^(ω:O) → ∀ n, pos (some f,n) < powerLimit := fun f h n =>
    (pos_some f n).2.trans_le (base_step.normal.strictMono.monotone (Order.add_one_le_iff.mpr h))
  let cs : List Cell := (List.range K).map (fun i => ((none,i) : Cell))++(if 3 ≤ K then fs.flatMap fun f => (List.range (K-3-wI f.1+1)).map fun n => ((some f,n) : Cell) else [])
  have ecs : wAll K = cs.map cW := by
    rw [wAll,List.map_append]
    congr 1
    · rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]; rw [cW_eq]; show i+1 = 1+i; omega
    · split
      · rw [← e,List.map_flatMap,List.flatMap_map]
        refine List.flatMap_congr fun f _ => ?_
        rw [List.map_map]; exact List.map_congr_left fun i _ => (cW_some f i).symm
      · rfl
  have mem2 : ∀ {c : Cell}, c ∈ (if 3 ≤ K then fs.flatMap fun f => (List.range (K-3-wI f.1+1)).map fun n => ((some f,n) : Cell) else []) → ∃ f ∈ fs, ∃ n, c = (some f,n) := by
    intro c h
    split at h
    · obtain ⟨f,m,h⟩ := List.mem_flatMap.mp h
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
      exact ⟨f,m,n,rfl⟩
    · cases h
  have small : ∀ f ∈ fs, f.repr < (ω:O)^(ω:O) := fun f m => (lo f m).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 K))
  rw [ecs]
  refine countL_spec le_rfl (eps_fix _) ?_ ?_ ?_ n q
  · rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun h => pos_mono none h
    · split
      · rw [List.pairwise_flatMap]
        refine ⟨fun f _ => ?_,s.imp fun {f g} l a p b r => ?_⟩
        · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun h => pos_mono _ h
        · obtain ⟨n,_,rfl⟩ := List.mem_map.mp p
          obtain ⟨m,_,rfl⟩ := List.mem_map.mp r
          exact (pos_some f n).2.trans_le ((base_step.normal.strictMono.monotone (Order.add_one_le_iff.mpr l)).trans (pos_some g m).1)
      · exact List.Pairwise.nil
    · intro a p b r
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
      obtain ⟨f,_,n,rfl⟩ := mem2 r
      exact (pos_none i).trans_le ((base_step.normal.strictMono.monotone zero_le).trans (pos_some f n).1)
  · intro c h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (pos_none i).trans_le (base_step.normal.strictMono.monotone zero_le)
    · obtain ⟨f,m,n,rfl⟩ := mem2 h
      exact low f (small f m) n
  · rintro ⟨g,i⟩ w l
    refine List.mem_append.mpr ?_
    cases g with
    | none =>
      rw [cW_eq] at w
      have : (bot none).length = 1 := rfl
      exact .inl (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    | some f =>
      right
      rw [cW_some] at w
      have fl : f.repr < (ω:O)^(ω:O) := base_step.normal.strictMono.lt_iff_lt.mp ((pos_some f i).1.trans_lt l)
      have fk : f.repr < (ω:O)^(K:O) := (wI_big f.2 fl).trans_le (opow_le_opow_right omega0_pos (by exact_mod_cast (by omega : wI f.1 ≤ K)))
      rw [if_pos (by omega)]
      exact List.mem_flatMap.mpr ⟨f,all f fk (by omega),List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩

/-! ## Values -/

theorem list_e0 : countL 14 ((List.range 14).map (·+1)) = [1,1,2,4,9,19,42,90,196,421,908,1942,4159,8859,18855] := by decide +kernel
theorem list_ew : countL 14 (wAll 14) = [1,1,2,4,10,23,56,134,326,785,1901,4579,11045,26563,63862] := by decide +kernel
/-- **Below `ε₀`, for `k = 2, …, 16` rows.** -/
theorem values_e0 : (List.range 15).map (fun n => numU ε₀ (n+2)) = [1,1,2,4,9,19,42,90,196,421,908,1942,4159,8859,18855] := by
  rw [← list_e0]
  refine List.ext_getElem? fun i => ?_
  rcases Nat.lt_or_ge i 15 with h|h
  · rw [List.getElem?_map,List.getElem?_range h,Option.map_some,← count_e0 (K:=14) (by omega),List.getD_eq_getElem?_getD]
    have : i < (countL 14 ((List.range 14).map (·+1))).length := by rw [list_e0]; exact h
    rw [List.getElem?_eq_getElem this]; rfl
  · rw [List.getElem?_eq_none (by simpa using h),List.getElem?_eq_none (by rw [list_e0]; exact h)]
/-- **Below `ε_(ω^ω)`, for `k = 2, …, 16` rows.** -/
theorem values_ew : (List.range 15).map (fun n => numU powerLimit (n+2)) = [1,1,2,4,10,23,56,134,326,785,1901,4579,11045,26563,63862] := by
  rw [← list_ew]
  refine List.ext_getElem? fun i => ?_
  rcases Nat.lt_or_ge i 15 with h|h
  · rw [List.getElem?_map,List.getElem?_range h,Option.map_some,← count_ew (K:=14) (by omega),List.getD_eq_getElem?_getD]
    have : i < (countL 14 (wAll 14)).length := by rw [list_ew]; exact h
    rw [List.getElem?_eq_getElem this]; rfl
  · rw [List.getElem?_eq_none (by simpa using h),List.getElem?_eq_none (by rw [list_ew]; exact h)]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.values_e0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.values_ew
