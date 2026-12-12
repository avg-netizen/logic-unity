import LogicUnity.CrossRepo.ProtectedPointer

/-!
# A literal pointer which sees the earlier copies

The copied words extend the same earlier ordinary forest root, rather
than each contributing a constant rank to the previously closed pattern.
-/
namespace LogicUnity.CrossRepo.BackwardForestPointer

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.ProtectedPointer LogicUnity.CrossRepo.SmallPointer
open Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}

def join (x : F) : F → F
  | .nil => x
  | .snoc y z => .snoc (join x y) z

theorem join_assoc (x y z : F) : join (join x y) z = join x (join y z) := by
  induction z with
  | nil => rfl
  | snoc a b ih _ => simp only [join,ih]

theorem empty_join (x : F) : join .nil x = x := by
  induction x with
  | nil => rfl
  | snoc a b ih _ => simp only [join,ih]

theorem size_join (x y : F) : size (join x y) = size x + size y := by
  induction y with
  | nil => simp [join,size]
  | snoc a b ih _ => simp only [join,size,ih]; omega

theorem o_join (x y : F) : (join x y).o = x.o+y.o := by
  induction y with
  | nil => simp [join,F.o]
  | snoc a b ih _ => simp only [join,F.o,ih,add_assoc]

theorem enc_join (x y : F) (p i : ℕ) :
    enc (join x y) p i = enc x p i ++ enc y p (i+size x) := by
  induction y generalizing p i with
  | nil => simp [join,enc]
  | snoc a b ih _ =>
    simp only [join,enc,ih,size_join,List.append_assoc,←Nat.add_assoc]

def copies (x : F) : ℕ → F
  | 0 => .nil
  | n+1 => join (copies x n) x

theorem join_copies (w : F) (m n : ℕ) :
    join (copies w m) (copies w n) = copies w (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,←join_assoc,ih,Nat.add_succ,copies]

theorem o_copies (w : F) (n : ℕ) : (copies w n).o = w.o*n := by
  induction n with
  | zero => simp [copies,F.o]
  | succ n ih => simp only [copies,o_join,ih,Nat.cast_succ,mul_add_one]

theorem Estep_forest {U : Pat} {a p : ℕ} (hU : U.length+1=a)
    (hp : p<a) (ha : 3≤a) (w : F) :
    Estep a (U++enc w p a) = some (U++enc (join w w) p a) := by
  let B := enc w p a
  let d := size w
  have hb : B.length = d := length_enc _ _ _
  have n : (U++B).length = U.length+B.length := List.length_append
  have n1 : (U++B).length+1=a+d := by omega
  have n2 : (U++B).length+2=a+d+1 := by omega
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [a,(U++B).length+1,(U++B).length+2] 1).map (fun s => (s,r.2))) B
        = some (B.map (shRow a d)) := by
    rw [n1,n2]
    apply optMap_eq_map
    intro r hr
    rw [ap_shift (by omega) (fun y hy => enc_le (B:=a+d) (by omega) w p a
      (by omega) (by exact le_rfl) r hr y hy)]
    rfl
  change copied ((U++B)++[([a,(U++B).length+1,(U++B).length+2],1)]) = _
  rw [copied_snoc hU n (by omega) hmap]
  simp only [B,d,enc_shift ha _ _ _ le_rfl,sh,if_pos hp,enc_join,List.append_assoc]

theorem Eiter_forest {U : Pat} {a p : ℕ} (hU : U.length+1=a)
    (hp : p<a) (ha : 3≤a) (w : F) (m n : ℕ) :
    Eiter a m (U++enc (copies w n) p a) = some (U++enc (copies w (n*2^m)) p a) := by
  induction m generalizing n with
  | zero => simp [Eiter]
  | succ m ih =>
    simp only [Eiter,Estep_forest hU hp ha,Option.bind_some,join_copies]
    rw [ih]
    have e : (n+n)*2^m=n*2^(m+1) := by ring
    rw [e]

theorem original_forest_over (P : Pat) (hbase : base <+: P) (stable : Stable P)
    {β : O} (r : HasRankRaw P β) (w : F) :
    HasRankRaw (P++enc w 0 (P.length+1)) (β+w.o) := by
  have rr := Relative.of_forest P hbase.length_le (theorem_O w)
  have eq : sh (P.length+1) 0 = id := by funext x; simp [sh]
  have r₀ := rr.rank_frame hbase stable [] (by simpa using stable) (by simpa using r)
  have mid : mapRow id = id := by
    funext z
    obtain ⟨s,k⟩ := z
    simp [mapRow]
  simpa [LogicUnity.Lanes.AstraA6.GapCopy.frame,eq,mid] using r₀

/-- Rank and expansion of a suffix copied beneath one fixed older root.
The older root's existing children and the repeatable forest are arbitrary. -/
theorem backward_children_rank (P : Pat) (hbase : base <+: P)
    (stable : Stable P) {β : O} (r : HasRankRaw P β)
    (before oldKids w : F) :
    let h := P.length+1
    let parent := h+size before
    let a := parent+1+size oldKids
    let U := ((P++enc before 0 h)++[nodeRow 0 parent])++
      enc oldKids parent (parent+1)
    let Q := U++enc w parent a
    HasRankRaw (Q++[nodeRow a (Q.length+1)])
      (β+before.o+(ω : O)^(oldKids.o+w.o*ω)) := by
  let h := P.length+1
  let parent := h+size before
  let a := parent+1+size oldKids
  let U := ((P++enc before 0 h)++[nodeRow 0 parent])++enc oldKids parent (parent+1)
  let Q := U++enc w parent a
  have h3 : 3≤h := by
    have z := hbase.length_le
    change 2 ≤ P.length at z
    dsimp [h]; omega
  have eU : U.length+1=a := by
    simp only [U,List.length_append,List.length_singleton,length_enc,a,parent,h]
    omega
  have hpa : parent<a := by simp [a]; omega
  have ha3 : 3≤a := by dsimp [a,parent]; omega
  have w1 : copies w 1 = w := by exact empty_join w
  let sub (n : ℕ) := U++enc (copies w n) parent a
  have kids (n : ℕ) : sub n =
      P++enc (.snoc before (join oldKids (copies w n))) 0 h := by
    simp only [sub,U,enc,enc_join,List.append_assoc,List.singleton_append]
    rfl
  have er (m : ℕ) : E (Q++[nodeRow a (Q.length+1)]) (m+1) = some (sub (2^(m+1))) := by
    have ha : a ≠ 0 := by omega
    simp only [nodeRow,if_neg ha,E_concat]
    change Eiter a (m+1) (U++enc w parent a) = _
    have e := Eiter_forest eU hpa ha3 w (m+1) 1
    rw [w1,one_mul] at e
    exact e
  have c : Raw.case (Q++[nodeRow a (Q.length+1)]) = .limit := by
    have hp : base <+: Q := hbase.trans ((List.prefix_append ..).trans
      ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))))
    obtain ⟨R,hr⟩ := hp
    nth_rw 1 [←hr]
    rw [case_node,if_neg (by omega)]
  have rr (n : ℕ) : HasRankRaw (sub n) (β+before.o+(ω : O)^(oldKids.o+w.o*n)) := by
    rw [kids]
    simpa only [F.o,add_assoc,o_join,o_copies] using
      original_forest_over P hbase stable r (.snoc before (join oldKids (copies w n)))
  have mono : Monotone (fun (m : ℕ) => (β+before.o+(ω : O)^(oldKids.o+w.o*m))) := by
    intro i j hij
    have cast : (i : O) ≤ (j : O) := by exact_mod_cast hij
    exact add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl (mul_le_mul_right cast w.o)))
  have eSup : (⨆ m : ℕ, β+before.o+(ω : O)^(oldKids.o+w.o*(2^(m+1) : ℕ))) =
      β+before.o+(ω : O)^(oldKids.o+w.o*ω) := by
    rw [dyadic_sup _ mono,←Ordinal.add_iSup,
      ←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
      ←Ordinal.add_iSup,iSup_mul_natCast]
  change HasRankRaw (Q++[nodeRow a (Q.length+1)]) _
  rw [←eSup]
  exact .lim _ _ c er (fun m => rr (2^(m+1)))


theorem finite_copy_increment (β γ δ : O) (pos : 0 < δ) (n : ℕ) :
    (β+(ω : O)^(γ+δ*n))+(ω : O)^(γ+δ*(n+1 : ℕ)) =
      β+(ω : O)^(γ+δ*(n+1 : ℕ)) := by
  have ns : (n : O) < ((n+1 : ℕ) : O) := by exact_mod_cast Nat.lt_succ_self n
  have h : γ+δ*n < γ+δ*((n+1 : ℕ) : O) :=
    (add_lt_add_iff_left _).mpr (mul_lt_mul_of_pos_left ns pos)
  have hω := (isNormal_opow one_lt_omega0).strictMono h
  rw [add_assoc,(isPrincipal_add_omega0_opow _).add_eq_right hω]

private theorem forest_lt_epsilon (L : O) (fixed : (ω : O)^L=L) (w : F) : w.o < L := by
  have add : IsPrincipal (·+·) L := fixed ▸ isPrincipal_add_omega0_opow L
  induction w with
  | nil => rw [F.o]; exact opow_pos L omega0_pos |>.trans_eq fixed
  | snoc i c ih₁ ih₂ =>
    rw [F.o]
    exact add ih₁ (((isNormal_opow one_lt_omega0).strictMono ih₂).trans_eq fixed)

/-- Backward pointers do give increasing increments, but ordinary forest
children are below the required first long-partner scale. -/
theorem backward_value_below_long (β : O) (below : β < longMinimum 1) (before oldKids w : F) :
    β+before.o+(ω : O)^(oldKids.o+w.o*ω) < longMinimum 1 := by
  let L := longMinimum 1
  have pres : OriginalProblems.Patterns.presents (· ≤ 1) true (Proofs.N27.canon (· ≤ 1) true) :=
    Proofs.N27.presents_canon _ _
  have fixed : (ω : O)^L=L :=
    ((longPartner_iff pres 0).mp (longMinimum_least pres 0).1).1
  have add : IsPrincipal (·+·) L := fixed ▸ isPrincipal_add_omega0_opow L
  have tip := repeated_rank_below_long (forest_lt_epsilon L fixed oldKids)
    (forest_lt_epsilon L fixed w)
  exact add (add below (forest_lt_epsilon L fixed before))
    (((isNormal_opow one_lt_omega0).strictMono tip).trans_eq fixed)

/-- Two sibling rows are copied below the fixed older root at 3.
The closing node points to the first sibling, not the last. -/
theorem two_sibling_backward_control :
    HasRankRaw (base++[nodeRow 0 3,nodeRow 3 4,nodeRow 3 5,nodeRow 4 6])
      ((ω : O)^ω) := by
  let w : F := .snoc (.snoc .nil .nil) .nil
  have st : Stable base := stable_of_local (by simp [base,suitable])
  have r := backward_children_rank base List.prefix_rfl st (.zero rfl) .nil .nil w
  have ord : w.o = 2 := by simp [w,F.o,one_add_one_eq_two]
  rw [ord] at r
  have hmul : (2 : O)*ω=ω := by
    simpa using (natCast_mul_omega0 (n:=2) (by decide))
  simpa [F.o,hmul,w,enc,size,base] using r

end LogicUnity.CrossRepo.BackwardForestPointer
