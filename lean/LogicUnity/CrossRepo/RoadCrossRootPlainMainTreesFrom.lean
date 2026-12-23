import LogicUnity.CrossRepo.RoadCrossRootPlainMainTreesTo

/-! # From the trees of `RoadCrossRootPlainMainTrees` to those of the library, and `RecBlock U ↔ TreeBase U` -/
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
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {n i j : ℕ} {x y z z' p q v f : O} {D E : Gen.Desc} {k k' : SKey} {c d : Cnf} {o : Op}

def ofD : Dir' → Dir
  | .left => .l
  | .right => .r
  | .under => .c
  | .again => .s
theorem to_ofD (p : List Dir') : (p.map ofD).map toD = p := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  exact List.map_congr_left fun a _ => by cases a <;> rfl
theorem to_ofE (e : Ending) : toE (ofE e) = e := by cases e <;> rfl

/-- The tree t has a preimage in the library with a description of rank z. -/
def BackT (t : Tree) (z : O) : Prop := ∃ (t' : Tr) (D : Gen.Desc), toT t' = t ∧ t'.desc = some D ∧ D.rank = z
def BackJ (s : Jump) (t : JumpData) : Prop := ∃ (s' : Sp) (k : SKey), toJ s' = s ∧ s'.key = some k ∧ kd k = t
def BackW (w : Word) (z : O) (t : JumpData) (c : O) : Prop := ∀ (D : Gen.Desc) (k : SKey), D.Ok → KGoodS k → D.rank = z → kd k = t →
  ∃ (e : Wd) (c' : Cnf), toW e = w ∧ e.inc D k = some c' ∧ Good c' ∧ cnfVal εF c' = c ∧ ∀ k₀, KGoodS k₀ → w.Last (kd k₀) → e.fin k₀ = true

theorem back_unique {t : Tree} (a : BackT t z) (b : BackT t z') : z = z' := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := a
  obtain ⟨s',D',e,hs',rfl⟩ := b
  have r := Tr.reads s hs
  have r' := Tr.reads s' hs'
  rw [← rows_T s hs,← e,rows_T s' hs'] at r
  exact Raw.hasRankRaw_unique r.block.rank r'.block.rank

theorem counts_back (ok : D.Ok) (g : KGoodS k) (g' : KGoodS k') (gc : Good c) (e : cnfVal εF c = x) (h : Counts D.rank (kd k) (kd k') x y) :
    ∃ d, absorbS D k k' c = some d ∧ Good d ∧ cnfVal εF d = y := by
  subst e
  obtain ⟨d,h,e⟩ := (counts_iff ok g g' gc).mp h
  exact ⟨d,h,absorb_good gc h,e⟩

theorem fin_back {s : Sp} (g : KGoodS k) (h : s.key = some k') (e : kd k' = kd k) : (s.key.map (sameS k)).getD false = true := by
  obtain rfl := kd_inj g (Sp.jumps s h).1 e
  rw [h]; exact sameS_refl g

theorem val_nil (h : cnfVal εF c ≠ 0) : ¬ c.isEmpty = true := fun e => h ((amount_empty c).mp e)

theorem one_val : cnfVal εF [(none,(0:NONote))] = 1 := by
  change ω^((0:NONote).repr) + 0 = (1:O); rw [zero_repr,opow_zero,add_zero]

theorem expr_back {t : Tr} (h : t.desc = some D) (v : Value 0 D.rank) : ∃ u, t.desc.bind asExpr = some u ∧ GoodE u ∧ u.val εF = D.rank := by
  obtain ⟨u,a,b,c⟩ := (expr_of (Tr.reads t h).ok).mp v
  exact ⟨u,by rw [h]; exact a,b,c⟩

set_option maxHeartbeats 1000000 in -- one structural induction over trees, jumps and words
mutual
theorem back_T : ∀ (t : Tree) {z : O}, t.Rank z → BackT t z
  | .leaf U, z, h => by
    rw [Tree.Rank] at h
    obtain ⟨l,r⟩ := h
    rw [stem_eq] at r
    rcases leaves_iff.mpr l with ⟨n,h⟩|⟨p,rfl,h⟩
    · obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
      have q := (Tr.reads _ h)
      rw [Tr.rows] at q
      exact ⟨_,D,by rw [toT],h,Raw.hasRankRaw_unique q.block.rank ((plainRank_iff (valid_iff.mpr q.block.root.valid)).mp r)⟩
    · obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
      have q := (Tr.reads _ h)
      exact ⟨.src p,D,by rw [toT,Tr.rows],h,Raw.hasRankRaw_unique q.block.rank ((plainRank_iff (valid_iff.mpr q.block.root.valid)).mp r)⟩
  | .stub B, z, h => by
    rw [Tree.Rank] at h
    obtain ⟨a,h,rfl⟩ := h
    obtain ⟨t,D,rfl,hD,e⟩ := back_T B h
    have h' : (Tr.stub t).desc = some (D.add [(none,omegaNote)]) := by rw [Tr.desc,hD]; rfl
    refine ⟨.stub t,_,by rw [toT],h',?_⟩
    have r := rank_T _ h'
    rw [toT,Tree.Rank] at r
    obtain ⟨a',r,e'⟩ := r
    have : a' = a := epsilon_jump.normal.strictMono.injective ((back_unique (back_T _ r) (back_T _ h)))
    rw [e',this]
  | .comp e B s w, z, h => by
    rw [Tree.Rank] at h
    obtain ⟨x,t,c,hB,hs,hw,hl,hc⟩ := h
    obtain ⟨B,D,rfl,hD,rfl⟩ := back_T B hB
    obtain ⟨s,k,rfl,hk,rfl⟩ := back_J s hs
    have ok := (Tr.reads B hD).ok
    have g := (Sp.jumps s hk).1
    obtain ⟨w,c,rfl,hi,gc,rfl,l⟩ := back_W w hw D k ok g rfl rfl
    rw [← to_ofE e] at hc
    obtain ⟨E,hE,r⟩ := (closes_iff ok g gc).mp hc
    refine ⟨.row (ofE e) B s w,E,by rw [toT,to_ofE],?_,r⟩
    rw [Tr.desc,hD,Option.bind_some,hk,Option.bind_some,hi,Option.bind_some,if_neg,hE]
    rintro ⟨a,b⟩
    rw [l k g (hl (by cases e <;> first | rfl | cases a))] at b; cases b
  | .over e B X s w, z, h => by
    rw [Tree.Rank] at h
    obtain ⟨b,x,t,c,hB,hX,hv,le,ha,hs,hw,hl,hc⟩ := h
    obtain ⟨B,D,rfl,hD,rfl⟩ := back_T B hB
    obtain ⟨X,A,rfl,hA,rfl⟩ := back_T X hX
    obtain ⟨s,k,rfl,hk,rfl⟩ := back_J s hs
    have oA := (Tr.reads X hA).ok
    obtain ⟨u,hu,gu,eu⟩ := expr_back hA hv
    obtain rfl : A = pureD u := asExpr_some (by rw [hA] at hu; exact hu)
    have g := (Sp.jumps s hk).1
    obtain ⟨w,c,rfl,hi,gc,rfl,l⟩ := back_W w hw _ k oA g rfl rfl
    rw [← to_ofE e] at hc
    obtain ⟨E,hE,r⟩ := (closes_iff oA g gc).mp hc
    refine ⟨.big (ofE e) B X s w,E,by rw [toT,to_ofE],?_,r⟩
    rw [Tr.desc,hD,Option.bind_some,hu,Option.bind_some,hk,Option.bind_some,hi,Option.bind_some,if_pos,hE]
    refine ⟨?_,?_,?_⟩
    · cases e with
      | none => obtain ⟨a,b⟩ := hl rfl; exact .inr ⟨(shut_to w).mp a,l k g b⟩
      | one => exact .inl (by simp [ofE])
      | two => exact .inl (by simp [ofE])
    · rw [rows_T X hA] at ha; exact ((rows_W w hi).has _).mp ha
    · have q := cmpG_spec (Tr.reads B hD).ok oA
      cases e : cmpG D (pureD u) with
      | lt => rfl
      | eq => rfl
      | gt => rw [e] at q; exact absurd le (not_le.mpr q)
theorem back_J : ∀ (s : Jump) {t : JumpData}, s.Is t → BackJ s t
  | .eps, t, h => by rw [Jump.Is] at h; subst h; exact ⟨.eps,none,by rw [toJ],by rw [Sp.key],rfl⟩
  | .ins n P Q, t, h => by
    rw [Jump.Is] at h
    obtain ⟨p,q,hP,vp,hQ,vq,rfl⟩ := h
    obtain ⟨P,A,rfl,hA,rfl⟩ := back_T P hP
    obtain ⟨Q,B,rfl,hB,rfl⟩ := back_T Q hQ
    obtain ⟨u,hu,_,eu⟩ := expr_back hA vp
    obtain ⟨v,hv,_,ev⟩ := expr_back hB vq
    exact ⟨.ins n P Q,some (n,u,v),by rw [toJ],by rw [Sp.key,hu,Option.bind_some,hv]; rfl,by rw [← eu,← ev]; rfl⟩
theorem func_J : ∀ (s : Jump) {t t' : JumpData}, s.Is t → s.Is t' → t = t'
  | .eps, t, t', h, h' => by rw [Jump.Is] at h h'; rw [h,h']
  | .ins n P Q, t, t', h, h' => by
    rw [Jump.Is] at h h'
    obtain ⟨p,q,hP,_,hQ,_,rfl⟩ := h
    obtain ⟨p',q',hP',_,hQ',_,rfl⟩ := h'
    rw [back_unique (back_T P hP) (back_T P hP'),back_unique (back_T Q hQ) (back_T Q hQ')]
theorem back_W : ∀ (w : Word) {z : O} {t : JumpData} {c : O}, w.Amt z t c → BackW w z t c
  | .one s, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,hs,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    obtain ⟨d,a,gd,b⟩ := counts_back ok g (Sp.jumps s hk).1 (Good.one 0) one_val h
    exact ⟨.one s,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,a],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .put s X, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,r,hs,hX,hv,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    obtain ⟨X,A,rfl,hA,rfl⟩ := back_T X hX
    obtain ⟨w,hw,gw,ew⟩ := expr_back hA hv
    obtain ⟨d,a,gd,b⟩ := counts_back ok g (Sp.jumps s hk).1 (gw.digit 0) (by rw [digit_val,ew]) h
    exact ⟨.put s X,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,a],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .sm s X, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,r,hs,hX,hv,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    obtain ⟨n,f,hf,rfl⟩ := small_iff.mpr ⟨hX,hv⟩
    obtain ⟨d,a,gd,b⟩ := counts_back ok g (Sp.jumps s hk).1 (Good.one f) (add_zero _) h
    exact ⟨.sm s X n,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,hf,Option.bind_some,a],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .cat a b, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨x,y,ha,hb,rfl⟩ := h
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k ok g rfl rfl
    obtain ⟨b,d,rfl,ib,gd,rfl,l⟩ := back_W b hb D k ok g rfl rfl
    exact ⟨.cat a b,cnfAdd c d,by rw [toW],by rw [Wd.inc,ia,Option.bind_some,ib]; rfl,gc.add gd,gc.val_add gd,fun k₀ g₀ h => by
      rw [Word.Last] at h; rw [Wd.fin]; exact l k₀ g₀ h⟩
  | .cap s a, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,hs,ha,nz,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    obtain ⟨d,a',gd,b⟩ := counts_back ok g g' (gc.mul nOne) (by rw [(cnfMulPow_spec gc.sorted _).2,nOne_repr,opow_one]) h
    exact ⟨.cap s a,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,if_neg (val_nil nz),a'],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .inn s a, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,hs,ha,nz,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    obtain ⟨d,a',gd,b⟩ := counts_back ok g g' (gc.mul omegaNote) (by rw [(cnfMulPow_spec gc.sorted _).2,omegaNote_repr]) h
    exact ⟨.inn s a,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,if_neg (val_nil nz),a'],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .ptr s a b, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,y,hs,ha,hb,nz,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    obtain ⟨b,c₂,rfl,ib,gc₂,rfl,_⟩ := back_W b hb D k' ok g' rfl rfl
    have gs := gc.add gc₂
    rw [← gc.val_add gc₂] at nz
    obtain ⟨d,a',gd,b'⟩ := counts_back ok g g' (gs.mul omegaNote) (by rw [(cnfMulPow_spec gs.sorted _).2,omegaNote_repr,gc.val_add gc₂]) h
    exact ⟨.ptr s a b,d,by rw [toW],by rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,ib,Option.bind_some,if_neg (val_nil nz),a'],gd,b',fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .ovr s a X, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,r,hs,ha,nz,hX,hr,r1,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    obtain ⟨n,f,hf,rfl⟩ := small_iff.mpr ⟨hX,hr⟩
    obtain ⟨d,a',gd,b⟩ := counts_back ok g g' (gc.mul f) (by rw [(cnfMulPow_spec gc.sorted _).2]) h
    have f0 : f ≠ 0 := by rintro rfl; exact r1 (by rw [zero_repr,opow_zero])
    exact ⟨.ovr s a X n,d,by rw [toW],by
      rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,hf,Option.bind_some,if_neg (by rintro (h|h); exacts [val_nil nz h,f0 h]),a'],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .nst s a b e, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,y,v,hs,ha,hb,he,nz,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    obtain ⟨b,c₂,rfl,ib,gc₂,rfl,_⟩ := back_W b hb D k' ok g' rfl rfl
    obtain ⟨e,c₃,rfl,ie,gc₃,rfl,_⟩ := back_W e he D k' ok g' rfl rfl
    have gs := (gc.add gc₂).add gc₃
    rw [← gc.val_add gc₂,← (gc.add gc₂).val_add gc₃] at nz
    obtain ⟨d,a',gd,b'⟩ := counts_back ok g g' (gs.mul towNote)
      (by rw [(cnfMulPow_spec gs.sorted _).2,towNote_repr,(gc.add gc₂).val_add gc₃,gc.val_add gc₂]) h
    exact ⟨.nst s a b e,d,by rw [toW],by
      rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,ib,Option.bind_some,ie,Option.bind_some,if_neg (val_nil nz),a'],gd,b',fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .hi s a N, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,hs,ha,nz,hN,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    rw [parts_to] at hN
    obtain ⟨d,a',gd,b⟩ := counts_back ok g g' (gc.mul (towN N)) (by rw [(cnfMulPow_spec gc.sorted _).2,towN_repr,← tow_eq]) h
    exact ⟨.hi s a N,d,by rw [toW],by
      rw [Wd.inc,hk,Option.bind_some,ia,Option.bind_some,if_neg (by rintro (h|h); exacts [val_nil nz h,h (by omega)]),a'],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
  | .mk s a p v, z, t, c, h => by
    rw [Word.Amt] at h
    rintro D k ok g rfl rfl
    obtain ⟨u,x,m,r,hs,ha,nz,hm,h⟩ := h
    have fs := fun t => func_J s (t':=t) hs
    obtain ⟨s,k',rfl,hk,rfl⟩ := back_J s hs
    have g' := (Sp.jumps s hk).1
    obtain ⟨a,c,rfl,ia,gc,rfl,_⟩ := back_W a ha D k' ok g' rfl rfl
    rw [← to_ofD p,data_to] at hm
    obtain ⟨d,a',gd,b⟩ := counts_back ok g g' (gc.mul (rpN m (r+v))) (by rw [(cnfMulPow_spec gc.sorted _).2,rpN_repr,← tow_eq]) h
    exact ⟨.mk s a (p.map ofD) v,d,by rw [toW,to_ofD],by
      rw [Wd.inc,hm,Option.bind_some,hk,Option.bind_some,ia,Option.bind_some,if_neg (val_nil nz),a'],gd,b,fun k₀ g₀ l => by
      rw [Word.Last] at l; rw [Wd.fin]; exact fin_back g₀ hk (fs _ l)⟩
end

/-- **The blocks of the recursive class of the library are the blocks `RecBlock`.** -/
theorem recBlock_iff {U : Tape} : RecBlock U ↔ TreeBase U := by
  rw [block_iff]
  constructor
  · rintro ⟨t,z,r,rfl⟩
    obtain ⟨t,D,rfl,hD,_⟩ := back_T t r
    exact ⟨t,(rows_T t hD).symm,by rw [hD]; rfl⟩
  · rintro ⟨t,rfl,h⟩
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp h
    exact ⟨toT t,_,rank_T t hD,rows_T t hD⟩

/-- **The rank of a tree is the rank of the tape "stem and rows"**, and there is no other. -/
theorem tree_rank {t : Tree} {z : O} (h : t.Rank z) : Valid (stem ++ t.rows) ∧ ∀ x, PlainRank (stem ++ t.rows) x ↔ x = z := by
  obtain ⟨t,D,rfl,hD,rfl⟩ := back_T t h
  have r := Tr.reads t hD
  rw [rows_T t hD,stem_eq]
  have v := valid_iff.mpr r.block.root.valid
  refine ⟨v,fun x => ?_⟩
  rw [plainRank_iff v]
  exact ⟨fun a => Raw.hasRankRaw_unique a r.block.rank,fun a => a ▸ r.block.rank⟩

theorem recBlock_eq : RecBlock = TreeBase := funext fun _ => propext recBlock_iff

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.recBlock_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.tree_rank
