import LogicUnity.CrossRepo.RoadCrossRootPlainMainTreesProof

/-! # From the trees of the library to those of `RoadCrossRootPlainMainTrees`: rows, amounts, ranks -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open Order (IsNormal)
open BOPath.Above.Product (epsilon_jump level epsStep)
open PointerCover.Stack PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {n i j : ℕ} {x y z p q v f : O} {D E : Gen.Desc} {k k' : SKey} {c d : Cnf} {o : Op}

/-! ## Translation of the syntax -/

def toD : Dir → Dir'
  | .l => .left
  | .r => .right
  | .c => .under
  | .s => .again

mutual
def toT : Tr → Tree
  | .leaf U _ => .leaf U
  | .src p => .leaf (Src.im4 epsStep p)
  | .stub U => .stub (toT U)
  | .row o U s w => .comp (toE o) (toT U) (toJ s) (toW w)
  | .big o U X s w => .over (toE o) (toT U) (toT X) (toJ s) (toW w)
def toJ : Sp → Jump
  | .eps => .eps
  | .ins n P Q => .ins n (toT P) (toT Q)
def toW : Wd → Word
  | .one s => .one (toJ s)
  | .put s X => .put (toJ s) (toT X)
  | .sm s X _ => .sm (toJ s) X
  | .cat a b => .cat (toW a) (toW b)
  | .cap s a => .cap (toJ s) (toW a)
  | .inn s a => .inn (toJ s) (toW a)
  | .ptr s a b => .ptr (toJ s) (toW a) (toW b)
  | .ovr s a X _ => .ovr (toJ s) (toW a) X
  | .nst s a b c => .nst (toJ s) (toW a) (toW b) (toW c)
  | .hi s w N => .hi (toJ s) (toW w) N
  | .mk s w p v => .mk (toJ s) (toW w) (p.map toD) v
end

theorem parts_to : ∀ w : Wd, (toW w).parts = w.wide+1
  | .cat a b => by rw [toW,Word.parts,parts_to b,Wd.wide]
  | .one _ | .put _ _ | .sm _ _ _ | .cap _ _ | .inn _ _ | .ptr _ _ _ | .ovr _ _ _ _ | .nst _ _ _ _ | .hi _ _ _ | .mk _ _ _ _ => by simp [toW,Word.parts,Wd.wide]

theorem new_to : ∀ (w : Wd) (p : List Dir) (b : Bool), (toW w).newStarts (p.map toD) b = w.dep p b
  | .cat a c, p, b => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.newStarts,Wd.dep]
    · exact new_to a p b
    · exact new_to c p false
  | .cap s a, p, b => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.newStarts,Wd.dep]
    rw [new_to a p true]
  | .one _, p, _ | .put _ _, p, _ | .sm _ _ _, p, _ | .inn _ _, p, _ | .ptr _ _ _, p, _ | .ovr _ _ _ _, p, _ | .nst _ _ _ _, p, _ | .hi _ _ _, p, _
  | .mk _ _ _ _, p, _ => by simp [toW,Word.newStarts,Wd.dep]

theorem data_to : ∀ (w : Wd) (p : List Dir), (toW w).cutData (p.map toD) = w.dS p
  | .cat a c, p => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cutData,Wd.dS]
    exact data_to a p
  | .cap s a, p => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cutData,Wd.dS]
    rw [new_to a p true,data_to a p]
    cases a.dep p true <;> rfl
  | .mk s a q v, p => by
    rcases p with _|⟨_|_|_|_,_|⟨_|_|_|_,p⟩⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cutData,Wd.dS]
    rw [data_to a q]
  | .one _, p | .put _ _, p | .sm _ _ _, p | .inn _ _, p | .ptr _ _ _, p | .ovr _ _ _ _, p | .nst _ _ _ _, p | .hi _ _ _, p => by simp [toW,Word.cutData,Wd.dS]

theorem shut_to (w : Wd) : (toW w).Shut ↔ w.shut = true := by cases w <;> simp [toW,Word.Shut,Wd.shut]

/-! ## Rows -/

/-- A word of the library and its translation have the same rows, starts of parts, cuts and parts, at every row number above 3. -/
structure SameRows (e : Wd) (w : Word) : Prop where
  rows : ∀ j > 3, w.rows j = e.den j
  starts : ∀ m, ∀ j > 3, w.starts m j = Plain.starts e m j
  cut : ∀ p : List Dir, ∀ j > 3, w.cut (p.map toD) j = e.mkpos p j
  has : ∀ X, w.Has X ↔ e.has X = true

theorem mkpos_ge : ∀ (e : Wd) (p : List Dir) (j : ℕ), j ≤ e.mkpos p j
  | .cat a b, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.mkpos]
    · omega
    · exact mkpos_ge a p j
    · exact (Nat.le_add_right _ _).trans (mkpos_ge b p _)
    all_goals exact le_rfl
  | .cap _ a, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.mkpos]
    all_goals first | exact le_rfl | exact mkpos_ge a p j
  | .mk _ a q _, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.mkpos]
    all_goals first | exact le_rfl | exact mkpos_ge a q j
  | .one _, p, j | .put _ _, p, j | .sm _ _ _, p, j | .inn _ _, p, j | .ptr _ _ _, p, j | .ovr _ _ _ _, p, j | .nst _ _ _ _, p, j | .hi _ _ _, p, j => by simp [Wd.mkpos]

theorem starts_one {w : Word} (h : ∀ a b, w ≠ .cat a b) (m j : ℕ) : w.starts m j = if m = 0 then [] else [j] := by
  cases m with
  | zero => cases w <;> simp [Word.starts]
  | succ m => cases w <;> first | exact absurd rfl (h _ _) | simp [Word.starts]
theorem starts_one' {w : Wd} (h : ∀ a b, w ≠ .cat a b) (m j : ℕ) : Plain.starts w m j = if m = 0 then [] else [j] := by
  cases m with
  | zero => cases w <;> simp [Plain.starts]
  | succ m => cases w <;> first | exact absurd rfl (h _ _) | simp [Plain.starts]

mutual
theorem rows_T : ∀ (t : Tr) {D : Gen.Desc}, t.desc = some D → (toT t).rows = t.rows
  | .leaf U n, D, _ => by rw [toT,Tree.rows,Tr.rows]
  | .src p, D, _ => by rw [toT,Tree.rows,Tr.rows]
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp h
    rw [toT,Tree.rows,rows_T U hE,rows_stub]
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [toT,Tree.rows,rows_T U hE,(rows_W w hc).rows _ (next_gt _),rows_row]
    cases o <;> simp [toE,Ending.rows]
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    have r := rows_row (o:=o) (s:=s) (w:=w) U
    rw [toT,Tree.rows,rows_T U hE,(rows_W w hc).rows _ (next_gt _),show (Tr.big o U X s w).rows = (Tr.row o U s w).rows by rw [Tr.rows,Tr.rows],r]
    cases o <;> simp [toE,Ending.rows]
theorem rows_J : ∀ (s : Sp) {k : SKey}, s.key = some k → (∀ j > 3, (toJ s).rows j = s.step j) ∧ ∀ X, (toJ s).Has X ↔ s.has X = true
  | .eps, k, _ => ⟨fun j h => by rw [toJ,Jump.rows,step_eps h],fun X => by simp [toJ,Jump.Has,Sp.has]⟩
  | .ins n P Q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A,hA,_⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨B,hB,_⟩ := Option.bind_eq_some_iff.mp hv
    have a := rows_T P hA
    have b := rows_T Q hB
    exact ⟨fun j h => by rw [toJ,Jump.rows,a,b,step_ins h],fun X => by simp [toJ,Jump.Has,Sp.has,a,b]⟩
theorem rows_W : ∀ (e : Wd) {D : Gen.Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → SameRows e (toW e)
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,a⟩ := rows_J s hk
    exact ⟨fun j h => by rw [toW,Word.rows,r j h,rows_one],fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,a]⟩
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A,hA,_⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨r,a⟩ := rows_J s hk
    have q := rows_T X hA
    exact ⟨fun j h => by rw [toW,Word.rows,r j h,q,rows_put h],fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun Y => by rw [toW,Word.Has,Wd.has,a,q]; simp⟩
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,a⟩ := rows_J s hk
    exact ⟨fun j h => by rw [toW,Word.rows,r j h,rows_sm h],fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,a]⟩
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    have ra := rows_W a hx
    have rb := rows_W b hy
    refine ⟨fun j h => ?_,fun m j h => ?_,fun p j h => ?_,fun X => ?_⟩
    · rw [toW,Word.rows,ra.rows j h,rb.rows _ (by omega),rows_cat]
    · cases m with
      | zero => simp [toW,Word.starts,Plain.starts]
      | succ m => rw [toW,Word.starts,Plain.starts,ra.rows j h,rb.starts m _ (by omega)]
    · rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
      · rw [ra.rows j h]
      · exact ra.cut p j h
      · rw [ra.rows j h]; exact rb.cut p _ (by omega)
    · rw [toW,Word.Has,Wd.has,ra.has,rb.has,Bool.or_eq_true]
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    refine ⟨fun j h => ?_,fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],fun p j h => ?_,fun X => by rw [toW,Word.Has,Wd.has,ra.has]⟩
    · rw [toW,Word.rows,ra.rows j h,rows_cap (by omega)]
    · rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
      exact ra.cut p j h
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    exact ⟨fun j h => by rw [toW,Word.rows,ra.rows j h,rows_inn (by omega)],fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,ra.has]⟩
  | .ptr s a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    have rb := rows_W b hy
    exact ⟨fun j h => by rw [toW,Word.rows,ra.rows j h,rb.rows _ (by omega),rows_ptr (by omega),rows_cat]; simp [Nat.add_assoc],
      fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,ra.has,rb.has,Bool.or_eq_true]⟩
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    exact ⟨fun j h => by rw [toW,Word.rows,ra.rows j h,rows_ovr h],fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,ra.has]⟩
  | .nst s a b d, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    have rb := rows_W b hy
    have rd := rows_W d hv
    exact ⟨fun j h => by
        rw [toW,Word.rows]
        rw [ra.rows j h,rb.rows _ (by omega),rd.rows _ (by omega),rows_nst (by omega)],
      fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,ra.has,rb.has,rd.has,Bool.or_eq_true,Bool.or_eq_true,or_assoc]⟩
  | .hi s a N, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    have l : N+2 ≤ a.wide := by
      by_contra n
      rw [if_pos (.inr n)] at h; cases h
    refine ⟨fun j h => ?_,fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],
      fun p j _ => by simp [toW,Word.cut,Wd.mkpos],fun X => by rw [toW,Word.Has,Wd.has,ra.has]⟩
    obtain ⟨q,e,r⟩ := rows_hi (s:=s) (show 0 < j by omega) l
    rw [toW,Word.rows]
    rw [ra.rows j h,ra.starts _ j h,r,e]
    simp
  | .mk s a p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    have ra := rows_W a hx
    refine ⟨fun j h => ?_,fun m j _ => by rw [toW,starts_one (by simp),starts_one' (by simp)],fun q j h => ?_,fun X => by rw [toW,Word.Has,Wd.has,ra.has]⟩
    · rw [toW,Word.rows,ra.rows j h,ra.cut p j h,rows_mk (by rw [hm]; rfl) ((show 0 < j by omega).trans_le (mkpos_ge a p j))]
    · rcases q with _|⟨_|_|_|_,q⟩ <;> simp only [toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
      exact ra.cut p j h
end

/-! ## Amounts and ranks -/

theorem absorb_good (gc : Good c) (h : absorbS D k k' c = some d) : Good d := by
  have : d = c ∨ d = [] := by
    cases k <;> cases k' <;> simp only [absorbS,absorb] at h
    · exact .inl (Option.some.inj h).symm
    · cases h
    · split at h
      · exact .inr (Option.some.inj h).symm
      · cases h
    · split at h
      · exact .inl (Option.some.inj h).symm
      · split at h
        · exact .inr (Option.some.inj h).symm
        · cases h
  rcases this with rfl|rfl
  exacts [gc,Good.nil]

theorem kd_fin (s : Sp) (g : KGoodS k) (h : s.key = some k') (f : (s.key.map (sameS k)).getD false = true) : k' = k := by
  rw [h] at f
  exact sameS_eq g (Sp.jumps s h).1 f

theorem nz_of (h : ¬ c.isEmpty = true) : cnfVal εF c ≠ 0 := fun e => h ((amount_empty c).mpr e)

theorem small_plain {X : Tape} {n : ℕ} {f : NONote} (h : smallG n X = some f) : Assembled X (ω^f.repr) ∧ ω^f.repr < ε₀ := small_iff.mp ⟨n,f,h,rfl⟩

mutual
/-- **A description of the library gives a rank here.** -/
theorem rank_T : ∀ (t : Tr) {D : Gen.Desc}, t.desc = some D → (toT t).Rank D.rank
  | .leaf U n, D, h => by
    rw [toT,Tree.Rank]
    have r := Tr.reads _ h
    rw [Tr.rows] at r
    refine ⟨leaves_iff.mp (.inl ⟨n,by rw [h]; rfl⟩),?_⟩
    rw [stem_eq]
    exact (plainRank_iff (valid_iff.mpr r.block.root.valid)).mpr r.block.rank
  | .src p, D, h => by
    rw [toT,Tree.Rank]
    have r := Tr.reads _ h
    rw [Tr.rows] at r
    refine ⟨leaves_iff.mp (.inr ⟨p,by rw [Tr.rows],by rw [h]; rfl⟩),?_⟩
    rw [stem_eq]
    exact (plainRank_iff (valid_iff.mpr r.block.root.valid)).mpr r.block.rank
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    have r := rank_T U hE
    obtain ⟨_,a,x,y⟩ := Desc.add_spec (Tr.reads U hE).ok (Good.one omegaNote) (fun e m => by
      cases List.mem_singleton.mp m; rw [omegaNote_repr]; exact omega0_pos)
    rw [toT,Tree.Rank]
    refine ⟨a,x ▸ r,?_⟩
    rw [y]
    change ε_ (a + (ω^omegaNote.repr + 0)) = _
    rw [omegaNote_repr,add_zero]
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next no =>
    have ok := (Tr.reads U hE).ok
    have g := (Sp.jumps s hk).1
    obtain ⟨gc,a⟩ := amt_W w ok g hc
    rw [toT,Tree.Rank]
    refine ⟨_,_,_,rank_T U hE,is_J s hk,a,fun e => last_W w g hc ?_,(closes_iff ok g gc).mpr ⟨D,h,rfl⟩⟩
    cases f : w.fin k with
    | true => rfl
    | false => exact absurd ⟨by (cases o <;> first | rfl | cases e),f⟩ no
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next co =>
    obtain ⟨no,ha,le⟩ := co
    obtain ⟨A,hA,hx⟩ := Option.bind_eq_some_iff.mp hx
    have oA := (Tr.reads X hA).ok
    obtain ⟨gx,ex⟩ := oA.expr hx
    obtain rfl := asExpr_some hx
    have g := (Sp.jumps s hk).1
    obtain ⟨gc,a⟩ := amt_W w oA g hc
    rw [toT,Tree.Rank]
    refine ⟨_,_,_,_,rank_T U hE,rank_T X hA,(expr_of oA).mpr ⟨x,hx,gx,ex.symm⟩,?_,?_,is_J s hk,a,fun e => ?_,(closes_iff oA g gc).mpr ⟨D,h,rfl⟩⟩
    · have q := cmpG_spec (Tr.reads U hE).ok oA
      cases e : cmpG E (pureD x) with
      | lt => rw [e] at q; exact le_of_lt q
      | eq => rw [e] at q; exact le_of_eq q
      | gt => rw [e] at le; cases le
    · rw [rows_T X hA]; exact ((rows_W w hc).has _).mpr ha
    · have : o = .opn := by cases o <;> first | rfl | cases e
      obtain ⟨s,f⟩ := no.resolve_left (fun h => h this)
      exact ⟨(shut_to w).mpr s,last_W w g hc f⟩
theorem is_J : ∀ (s : Sp) {k : SKey}, s.key = some k → (toJ s).Is (kd k)
  | .eps, k, h => by rw [Sp.key] at h; cases h; rw [toJ,Jump.Is]; rfl
  | .ins n P Q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A,hA,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨B,hB,hv⟩ := Option.bind_eq_some_iff.mp hv
    have oA := (Tr.reads P hA).ok
    have oB := (Tr.reads Q hB).ok
    obtain ⟨gu,eu⟩ := oA.expr hu
    obtain ⟨gv,ev⟩ := oB.expr hv
    rw [toJ,Jump.Is]
    exact ⟨_,_,rank_T P hA,(expr_of oA).mpr ⟨u,hu,gu,eu.symm⟩,rank_T Q hB,(expr_of oB).mpr ⟨v,hv,gv,ev.symm⟩,by rw [eu,ev]; rfl⟩
theorem amt_W : ∀ (e : Wd) {D : Gen.Desc} {k : SKey} {c : Cnf}, D.Ok → KGoodS k → e.inc D k = some c → Good c ∧ (toW e).Amt D.rank (kd k) (cnfVal εF c)
  | .one s, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    have G := Good.one 0
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,is_J s hk,?_⟩
    have := (counts_iff ok g (Sp.jumps s hk).1 G).mpr ⟨c,h,rfl⟩
    rwa [show cnfVal εF [(none,(0:NONote))] = 1 by change ω^((0:NONote).repr) + 0 = (1:O); rw [zero_repr,opow_zero,add_zero]] at this
  | .put s X, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A,hA,hw⟩ := Option.bind_eq_some_iff.mp hw
    have oA := (Tr.reads X hA).ok
    obtain ⟨gw,ew⟩ := oA.expr hw
    have G := gw.digit 0
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,is_J s hk,rank_T X hA,(expr_of oA).mpr ⟨w,hw,gw,ew.symm⟩,?_⟩
    have := (counts_iff ok g (Sp.jumps s hk).1 G).mpr ⟨c,h,rfl⟩
    rwa [digit_val,← ew] at this
  | .sm s X n, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    have G := Good.one f
    rw [toW,Word.Amt]
    obtain ⟨a,b⟩ := small_plain hf
    refine ⟨absorb_good G h,_,_,is_J s hk,a,b,?_⟩
    have := (counts_iff ok g (Sp.jumps s hk).1 G).mpr ⟨c,h,rfl⟩
    rwa [show cnfVal εF [(none,f)] = ω^f.repr from add_zero _] at this
  | .cat a b, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,ra⟩ := amt_W a ok g hx
    obtain ⟨gb,rb⟩ := amt_W b ok g hy
    rw [toW,Word.Amt]
    exact ⟨ga.add gb,_,_,ra,rb,ga.val_add gb⟩
  | .cap s a, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    have G := ga.mul nOne
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,is_J s hk,ra,nz_of ne,?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec ga.sorted _).2,nOne_repr,opow_one] at this
  | .inn s a, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    have G := ga.mul omegaNote
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,is_J s hk,ra,nz_of ne,?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec ga.sorted _).2,omegaNote_repr] at this
  | .ptr s a b, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    obtain ⟨gb,rb⟩ := amt_W b ok g' hy
    have gs := ga.add gb
    have G := gs.mul omegaNote
    have nz := nz_of ne
    rw [ga.val_add gb] at nz
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,_,is_J s hk,ra,rb,nz,?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec gs.sorted _).2,omegaNote_repr,ga.val_add gb] at this
  | .ovr s a X n, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    have G := ga.mul f
    obtain ⟨p,q⟩ := small_plain hf
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,_,is_J s hk,ra,nz_of fun e => ne (.inl e),p,q,small_ne_one fun e => ne (.inr e),?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec ga.sorted _).2] at this
  | .nst s a b d, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    obtain ⟨gb,rb⟩ := amt_W b ok g' hy
    obtain ⟨gd,rd⟩ := amt_W d ok g' hv
    have gs := (ga.add gb).add gd
    have G := gs.mul towNote
    have nz := nz_of ne
    rw [(ga.add gb).val_add gd,ga.val_add gb] at nz
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,_,_,is_J s hk,ra,rb,rd,nz,?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec gs.sorted _).2,towNote_repr,(ga.add gb).val_add gd,ga.val_add gb] at this
  | .hi s a N, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    have G := ga.mul (towN N)
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,is_J s hk,ra,nz_of fun e => ne (.inl e),?_,?_⟩
    · rw [parts_to]; have := not_not.mp fun q => ne (.inr q); omega
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec ga.sorted _).2,towN_repr,← tow_eq] at this
  | .mk s a p v, D, k, c, ok, g, h => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    obtain ⟨ga,ra⟩ := amt_W a ok g' hx
    have G := ga.mul (rpN m.1 (m.2+v))
    rw [toW,Word.Amt]
    refine ⟨absorb_good G h,_,_,m.1,m.2,is_J s hk,ra,nz_of ne,by rw [data_to,hm],?_⟩
    have := (counts_iff ok g g' G).mpr ⟨c,h,rfl⟩
    rwa [(cnfMulPow_spec ga.sorted _).2,rpN_repr,← tow_eq] at this
theorem last_W : ∀ (e : Wd) {D : Gen.Desc} {k k₀ : SKey} {c : Cnf}, KGoodS k → e.inc D k₀ = some c → e.fin k = true → (toW e).Last (kd k)
  | .cat a b, D, k, k₀, c, g, h, f => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.fin] at f
    rw [toW,Word.Last]
    exact last_W b g hy f
  | .one s, D, k, k₀, c, g, h, f | .put s _, D, k, k₀, c, g, h, f | .sm s _ _, D, k, k₀, c, g, h, f | .cap s _, D, k, k₀, c, g, h, f | .inn s _, D, k, k₀, c, g, h, f
  | .ptr s _ _, D, k, k₀, c, g, h, f | .ovr s _ _ _, D, k, k₀, c, g, h, f | .nst s _ _ _, D, k, k₀, c, g, h, f | .hi s _ _, D, k, k₀, c, g, h, f => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fin] at f
    rw [toW,Word.Last,← kd_fin s g hk f]
    exact is_J s hk
  | .mk s a p v, D, k, k₀, c, g, h, f => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fin] at f
    rw [toW,Word.Last,← kd_fin s g hk f]
    exact is_J s hk
end

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
