import LogicUnity.CrossRepo.RoadCrossRootWqoCore

/-!
# CROSS-ROOT: unique reading of words

`Wd.nf e j`: the word `e` at the slot `j` in the four constructors of `Co`; the definitions of `Wd.norm` and `Wd.core` are the
list of the remaining rewritings (`ptr`, `nst`, `hi` as rows to cuts; `cap`, `inn` as placed blocks of one and two rows; a letter
as a block placed at its step; the markers and budgets are dropped).
* `Wd.rd_of_inc`: a word with an amount is readable.
* **`reading`**: two words with amounts have the same rows at `j` exactly if `Rw` joins their forms.
* `step_unique`: two steps with keys and the same rows have the same stage and the same rows of position and coefficient.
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
variable {D D' : Desc} {k k' : SKey} {c c' : Cnf} {U X : Pat} {j n : ℕ}

/-! ## Blocks start with a row to the root -/

theorem Block.headed {a : O} (b : Block U a) : Headed U := by
  cases U with
  | nil => exact .inl rfl
  | cons r U =>
    refine .inr ?_
    have s3 : stem.length = 3 := rfl
    have l : 3 < (stem ++ r::U).length := by rw [List.length_append,s3,List.length_cons]; omega
    have v := b.root.valid.rows 3 l
    have e : (stem ++ r::U)[3] = r := by
      rw [List.getElem_append_right (by rw [s3])]
      simp [s3]
    rw [e] at v
    have f := b.linked r List.mem_cons_self
    obtain ⟨w,m⟩ := r
    have inc := v.increasing
    have nt := v.nontrivial
    have own := v.own
    have nx := v.next
    dsimp only at inc nt own nx
    have key : ∀ (y : ℕ) (t : Row), List.Pairwise (·<·) (y::t) → 3 ≤ y → 2 ≤ t.length → fromEnd (y::t) 2 = 4 → y = 3 := by
      intro y t i g l o
      unfold fromEnd at o
      have z : 4 ∈ t := by
        rw [List.length_cons,show t.length+1-2 = (t.length-2)+1 by omega,List.getD_cons_succ,
          List.getD_eq_getElem _ _ (by omega)] at o
        rw [← o]; exact List.getElem_mem _
      have := (List.pairwise_cons.mp i).1 4 z
      omega
    change tgt (w,m) = some 3
    cases f with
    | upper h =>
      cases w with
      | nil => simp at nt
      | cons y t =>
        have g : 3 ≤ y := h.1 y List.mem_cons_self
        obtain rfl := key y t inc g (by simpa using nt) own
        simp [tgt]
    | @link w' h1 h2 =>
      match w', h1 with
      | [y,z,u], _ =>
        have g : 3 ≤ y := h2 y (by simp)
        have o : z = 4 := own
        have : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
          (List.pairwise_cons.mp (show List.Pairwise (·<·) [0,1,2,y,z,u] from inc)).2).2).2).1 z (by simp)
        obtain rfl : y = 3 := by omega
        simp [tgt]

theorem small_headed {f : NONote} (h : smallG n X = some f) : Headed X := Block.headed (smallG_sound h)

theorem small_ne {f : NONote} (h : smallG n X = some f) (ne : f ≠ 0) : X ≠ [] := by
  rintro rfl
  have e := hasRankRaw_unique (smallG_sound h).rank unit.rank
  refine ne (note_inj ?_)
  rw [zero_repr]
  by_contra q
  exact absurd e (ne_of_gt (one_lt_opow.mpr ⟨one_lt_omega0,q⟩))

theorem desc_headed {s : Tr} {D : Desc} (h : s.desc = some D) : Headed s.rows ∧ s.rows ≠ [] :=
  ⟨Block.headed (s.reads h).block,List.length_pos_iff.mp (s.reads h).len⟩

theorem expr_headed {s : Tr} {u : Expr} (h : s.desc.bind asExpr = some u) : Headed s.rows ∧ s.rows ≠ [] := by
  obtain ⟨D,h,_⟩ := Option.bind_eq_some_iff.mp h
  exact desc_headed h

/-! ## Words with an amount are readable -/

def hdA : Wd → Prop
  | .put _ X => Headed X.rows
  | .sm _ X _ => Headed X
  | _ => True

theorem inc_san : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c → e.San hdA
  | .one s, _, _, _ => by rw [Wd.San]; trivial
  | .put s X, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact (expr_headed hw).1
  | .sm s X n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact small_headed hf
  | .cat a b, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨inc_san a hx,inc_san b hy⟩
  | .cap s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_san a hx
  | .inn s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_san a hx
  | .ptr s a b, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨inc_san a hx,inc_san b hy⟩
  | .ovr s a X n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next q => rw [Wd.San]; exact ⟨⟨f,hf,fun e => q (.inr e)⟩,inc_san a hx⟩
  | .nst s a b d, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨⟨inc_san a hx,inc_san b hy⟩,inc_san d hz⟩
  | .hi s w N, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next q => rw [Wd.San]; exact ⟨by by_contra g; exact q (.inr g),inc_san w hx⟩
  | .mk s w p v, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨by rw [hm]; rfl,inc_san w hx⟩

theorem rd_of_san : ∀ (e : Wd), e.San hdA → e.Plain → e.Rd
  | .one _, _, _ => trivial
  | .put _ _, h, _ => by rw [Wd.San] at h; exact h
  | .sm _ _ _, h, _ => by rw [Wd.San] at h; exact h
  | .cat a b, h, p => by
    rw [Wd.San] at h; rw [Wd.Plain] at p; rw [Wd.Rd]; exact ⟨rd_of_san a h.1 p.1,rd_of_san b h.2 p.2⟩
  | .cap _ a, h, p => by rw [Wd.San] at h; rw [Wd.Plain] at p; rw [Wd.Rd]; exact rd_of_san a h p
  | .inn _ a, h, p => by rw [Wd.San] at h; rw [Wd.Plain] at p; rw [Wd.Rd]; exact rd_of_san a h p
  | .ovr _ a X _, h, p => by
    rw [Wd.San] at h; rw [Wd.Plain] at p; rw [Wd.Rd]
    obtain ⟨⟨f,hf,ne⟩,h⟩ := h
    exact ⟨⟨small_headed hf,small_ne hf ne⟩,rd_of_san a h p⟩
  | .mk _ w _ _, h, p => by
    rw [Wd.San] at h; rw [Wd.Plain] at p; rw [Wd.Rd]; exact ⟨h.1,rd_of_san w h.2 p⟩
  | .ptr _ _ _, _, p => by rw [Wd.Plain] at p; exact p.elim
  | .nst _ _ _ _, _, p => by rw [Wd.Plain] at p; exact p.elim
  | .hi _ _ _, _, p => by rw [Wd.Plain] at p; exact p.elim

/-- A word with an amount: without `ptr`, `nst`, `hi` it is readable and has the same rows. -/
theorem Wd.rd_of_inc {e : Wd} (h : e.inc D k = some c) : e.norm.Rd ∧ ∀ j, e.norm.den j = e.den j :=
  ⟨rd_of_san _ (san_ok e (inc_san e h)).fine (norm_plain e),(san_ok e (inc_san e h)).den⟩

/-! ## The form of a word -/

/-- A step with rows placed at it. -/
def lett (T X : Pat) : Co := if X = [] then .st T else .ov (.st T) X

def Wd.core : Wd → ℕ → Co
  | .one s, j => .st (s.step j)
  | .put s X, j => lett (s.step j) X.rows
  | .sm s X _, j => lett (s.step j) X
  | .cat a b, j => .cat (a.core j) (b.core (j+(a.den j).length))
  | .cap _ a, j => .ov (a.core j) [nodeRow 3 4]
  | .inn _ a, j => .ov (a.core j) [nodeRow 3 4,nodeRow 4 5]
  | .ovr _ a X _, j => .ov (a.core j) X
  | .mk _ w p v, j => .mk (w.core j) (w.mkpos p j) v
  | _, _ => .st []

/-- **The form of a word** at the slot `j`. -/
def Wd.nf (e : Wd) (j : ℕ) : Co := e.norm.core j

theorem StepM.ne {T : ℕ → Pat} (h : StepM T) (hj : 4 < j) : T j ≠ [] := by
  obtain ⟨A,e,_⟩ := h hj; rw [e]; simp

theorem Sp.head (s : Sp) (hj : 4 < j) : (s.step j)[0]? = some (BOGainMultiplication.stub j) := by
  obtain ⟨A,e,_⟩ := s.stepM hj; rw [e]; rfl

/-- Every word starts with the first row of a step. -/
theorem Wd.first : ∀ (e : Wd) {j : ℕ}, 4 < j → e.Rd → (e.den j)[0]? = some (BOGainMultiplication.stub j)
  | .one s, _, hj, _ => by rw [Wd.den]; exact s.head hj
  | .put s X, j, hj, _ => by rw [Wd.den,Product.placed,List.getElem?_append_left (s.pos j)]; exact s.head hj
  | .sm s X _, j, hj, _ => by rw [Wd.den,Product.placed,List.getElem?_append_left (s.pos j)]; exact s.head hj
  | .cat a b, j, hj, h => by rw [Wd.Rd] at h; rw [Wd.den,two,List.getElem?_append_left (a.pos j)]; exact a.first hj h.1
  | .cap _ a, j, hj, h => by rw [Wd.Rd] at h; rw [Wd.den,capStep,List.getElem?_append_left (a.pos j)]; exact a.first hj h
  | .inn _ a, j, hj, h => by
    rw [Wd.Rd] at h
    rw [Wd.den,innStep,capStep,List.append_assoc,List.getElem?_append_left (a.pos j)]; exact a.first hj h
  | .ovr _ a _ _, j, hj, h => by
    rw [Wd.Rd] at h; rw [Wd.den,Product.placed,List.getElem?_append_left (a.pos j)]; exact a.first hj h.2
  | .mk _ w _ _, j, hj, h => by
    rw [Wd.Rd] at h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h.1
    rw [Wd.mk_den ht,List.getElem?_append_left (w.pos j)]; exact w.first hj h.2

/-- A cut is the start of a step. -/
def CutAt (e : Wd) (j x : ℕ) : Prop := j < x ∧ (e.den j)[x-j]? = some (BOGainMultiplication.stub x)

theorem CutAt.left {a e : Wd} {x : ℕ} {R : Pat} (h : CutAt a j x) (d : e.den j = a.den j ++ R) : CutAt e j x :=
  ⟨h.1,by rw [d,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h.2).1]; exact h.2⟩

theorem Wd.dep_cut : ∀ (e : Wd) (p : List Dir) (o : Bool) {j d : ℕ}, 4 < j → e.Rd → e.dep p o = some d → CutAt e j (e.mkpos p j)
  | .cat a b, [], o, j, d, hj, h, _ => by
    rw [Wd.Rd] at h
    have p := a.pos j
    refine ⟨by rw [Wd.mkpos]; omega,?_⟩
    rw [Wd.mkpos,Wd.den,two,List.getElem?_append_right (by omega),
      show j+(a.den j).length-j-(a.den j).length = 0 by omega]
    exact b.first (by omega) h.2
  | .cat a b, .l::p, o, j, d, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.dep] at q; rw [Wd.mkpos]
    exact (a.dep_cut p o hj h.1 q).left rfl
  | .cat a b, .r::p, o, j, d, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.dep] at q; rw [Wd.mkpos]
    obtain ⟨x,y⟩ := b.dep_cut p false (j:=j+(a.den j).length) (by omega) h.2 q
    refine ⟨by omega,?_⟩
    rw [Wd.den,two,List.getElem?_append_right (by omega),Nat.sub_sub]
    exact y
  | .cap s a, .c::p, o, j, d, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.dep] at q; rw [Wd.mkpos]
    obtain ⟨d',q,_⟩ := Option.map_eq_some_iff.mp q
    exact (a.dep_cut p true hj h q).left rfl
  | .cat _ _, .c::_, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .cat _ _, .s::_, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .one _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .put _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, _, _, _, h => by simp [Wd.dep] at h

theorem Wd.dS_cut : ∀ (e : Wd) (p : List Dir) {j : ℕ} {t : ℕ × ℕ}, 4 < j → e.Rd → e.dS p = some t → CutAt e j (e.mkpos p j)
  | .cat a b, .l::p, j, t, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.dS] at q; rw [Wd.mkpos]
    exact (a.dS_cut p hj h.1 q).left rfl
  | .cap s a, .c::p, j, t, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.mkpos]
    rcases Wd.dS_cap.mp q with ⟨q,_⟩|q
    · exact (a.dep_cut p true hj h q).left rfl
    · exact (a.dS_cut p hj h q).left rfl
  | .mk s w p v, [.s], j, t, hj, h, q => by
    rw [Wd.Rd] at h; rw [Wd.dS] at q; rw [Wd.mkpos]
    obtain ⟨u,q,_⟩ := Option.map_eq_some_iff.mp q
    exact (w.dS_cut p hj h.2 q).left (Wd.mk_den q j)
  | .cat _ _, [], _, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .one _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .put _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .inn _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, _, _, _, h => by simp [Wd.dS] at h

theorem StepM.ok {T : ℕ → Pat} (h : StepM T) (hj : 4 < j) : (Co.st (T j)).Ok j := ⟨h.ne hj,fun S => h.marks hj S⟩

theorem map_node {p d x y : ℕ} (hx : 3 ≤ x) (hy : 4 ≤ y) : mapRow (jump p d) (nodeRow x y) =
    nodeRow (if x = 3 then 3+min p d else x+d) (y+d) := by
  have a : (if x = 3 then 3+min p d else x+d) ≠ 0 := by split_ifs <;> omega
  have q : ∀ z, 4 ≤ z → jump p d z = z+d := fun z h => by simp only [jump,sh]; split_ifs <;> omega
  have l : ∀ z, z < 3 → jump p d z = z := fun z h => by simp only [jump,sh]; split_ifs <;> omega
  have w : jump p d x = if x = 3 then 3+min p d else x+d := by simp only [jump,sh]; split_ifs <;> omega
  simp only [mapRow,nodeRow,show x ≠ 0 by omega,a,if_false,List.map_cons,List.map_nil,l 0 (by omega),l 1 (by omega),
    l 2 (by omega),w,q y hy,q (y+1) (by omega)]
  rw [show y+1+d = y+d+1 by omega]

structure CoreOK (e : Wd) (j : ℕ) : Prop where
  ok : (e.core j).Ok j
  den : (e.core j).den j = e.den j
  sts : (e.core j).sts j = e.sts j
  md : (e.core j).md j = e.md j

theorem lett_ok {s : Sp} (hj : 4 < j) (h : Headed X) : (lett (s.step j) X).Ok j ∧
    (lett (s.step j) X).den j = Product.placed s.step X j ∧ (lett (s.step j) X).sts j = [] ∧
      (lett (s.step j) X).md j = if X = [] then some (j,false) else none := by
  unfold lett
  split_ifs with q
  · subst q
    exact ⟨s.stepM.ok hj,by simp [Co.den,Product.placed,relabel],rfl,rfl⟩
  · exact ⟨⟨s.stepM.ok hj,h,q⟩,rfl,rfl,rfl⟩

theorem Wd.core_ok : ∀ (e : Wd) {j : ℕ}, 4 < j → e.Rd → CoreOK e j
  | .one s, j, hj, _ => ⟨s.stepM.ok hj,rfl,rfl,rfl⟩
  | .put s X, j, hj, h => by
    rw [Wd.Rd] at h
    obtain ⟨a,b,c,d⟩ := lett_ok (s:=s) hj h
    exact ⟨a,b.trans (by rw [Wd.den]),c,d.trans (by rw [Wd.md])⟩
  | .sm s X _, j, hj, h => by
    rw [Wd.Rd] at h
    obtain ⟨a,b,c,d⟩ := lett_ok (s:=s) hj h
    exact ⟨a,b.trans (by rw [Wd.den]),c,d.trans (by rw [Wd.md])⟩
  | .cat a b, j, hj, h => by
    rw [Wd.Rd] at h
    have A := a.core_ok hj h.1
    have B := b.core_ok (j:=j+(a.den j).length) (by omega) h.2
    refine ⟨⟨A.ok,by rw [A.den]; exact B.ok⟩,?_,?_,?_⟩
    · rw [Wd.core,Co.den,A.den,B.den,Wd.den,two]
    · rw [Wd.core,Co.sts,A.den,B.sts,A.sts,Wd.sts]
    · rw [Wd.core,Co.md,A.den,B.md,Wd.md]
  | .cap _ a, j, hj, h => by
    rw [Wd.Rd] at h
    have A := a.core_ok hj h
    have p := a.pos j
    refine ⟨⟨A.ok,.inr rfl,by simp⟩,?_,rfl,rfl⟩
    rw [Wd.core,Co.den,A.den,Wd.den,capStep]
    congr 1
    rw [relabel,List.map_cons,List.map_nil,map_node le_rfl le_rfl,if_pos rfl]
    congr 2 <;> omega
  | .inn _ a, j, hj, h => by
    rw [Wd.Rd] at h
    have A := a.core_ok hj h
    have p := a.pos j
    refine ⟨⟨A.ok,.inr rfl,by simp⟩,?_,rfl,rfl⟩
    rw [Wd.core,Co.den,A.den,Wd.den,innStep,capStep,List.append_assoc]
    congr 1
    rw [relabel,List.map_cons,List.map_cons,List.map_nil,map_node le_rfl le_rfl,map_node (by omega) (by omega),if_pos rfl,
      if_neg (by omega),List.singleton_append]
    congr 2
    · omega
    · omega
    · congr 1 <;> omega
  | .ovr _ a X _, j, hj, h => by
    rw [Wd.Rd] at h
    have A := a.core_ok hj h.2
    exact ⟨⟨A.ok,h.1⟩,by rw [Wd.core,Co.den,A.den,Wd.den,Product.placed],rfl,rfl⟩
  | .mk _ w p v, j, hj, h => by
    rw [Wd.Rd] at h
    have A := w.core_ok hj h.2
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨_,y,z⟩ := w.cut_lt p j ht
    obtain ⟨l,g⟩ := w.dS_cut p hj h.2 ht
    exact ⟨⟨A.ok,l,by rw [A.sts]; exact y,by rw [A.md]; exact z,by rw [A.den]; exact g⟩,
      by rw [Wd.core,Co.den,A.den,Wd.mk_den ht],rfl,rfl⟩

/-- The form of a word with an amount is good and has the rows of the word. -/
theorem Wd.nf_ok {e : Wd} (hj : 4 < j) (h : e.inc D k = some c) : (e.nf j).Ok j ∧ (e.nf j).den j = e.den j := by
  obtain ⟨r,d⟩ := Wd.rd_of_inc h
  have q := e.norm.core_ok hj r
  exact ⟨q.ok,q.den.trans (d j)⟩

/-- **Unique reading of words.** Two words with amounts (over any descriptions, in any steps) have the same rows at a slot
exactly if the three rewritings join their forms. -/
theorem reading {e e' : Wd} (hj : 4 < j) (h : e.inc D k = some c) (h' : e'.inc D' k' = some c') :
    e.den j = e'.den j ↔ Co.Rw (e.nf j) (e'.nf j) := by
  obtain ⟨o,d⟩ := Wd.nf_ok hj h
  obtain ⟨o',d'⟩ := Wd.nf_ok hj h'
  rw [← d,← d']
  exact Co.Rw_iff hj o o'

/-! ## Steps -/

/-- The number of rows with the entry `3`. -/
def cnt (U : Pat) : ℕ := U.countP fun r => r.1.contains 3

theorem cnt_append (A B : Pat) : cnt (A ++ B) = cnt A + cnt B := List.countP_append

theorem cnt_low (hj : 2 < j) {A : Pat} (h : ∀ r ∈ A, LowR j r) : cnt A = 0 := by
  refine List.countP_eq_zero.mpr fun r m c => ?_
  rcases h r m 3 (List.contains_iff_mem.mp c) with q|q <;> omega

theorem cnt_pair {r : Row × ℕ} {x pos : ℕ} (m : 3 ∈ r.1) (hx : 3 < x) (hp : 3 < pos) : cnt [r,nodeRow x pos] = 1 := by
  have a : r.1.contains 3 = true := List.contains_iff_mem.mpr m
  have b : (nodeRow x pos).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  unfold cnt
  rw [List.countP_cons,List.countP_cons,a,b]
  simp

theorem cnt_block {i : ℕ} (hj : 4 < j) (hi : j < i) (V : Pat) : cnt (atBlock V j i) = 2 := by
  unfold atBlock extendBy Product.placed
  rw [cnt_append,cnt_append,show cnt (pairAt j i) = 1 from cnt_pair (by simp [back]) (by omega) (by omega),
    show cnt (arityPair j i (i+(pairAt j i).length)) = 1 from cnt_pair (by simp [readAt]) (by omega) (by omega),
    cnt_low (j:=j) (by omega) (relabel_low (by change j < 3+min (i+2-3) (i+2-4+2); omega) (by change j < 4+(i+2-4+2); omega) V)]

theorem cnt_lifted (hj : 4 < j) : ∀ i, cnt (lifted epsStep i j) = 3*i+1
  | 0 => by
    change cnt [BOGainMultiplication.stub j,nodeRow j (j+1)] = 1
    exact cnt_pair (by simp [BOGainMultiplication.stub]) (by omega) (by omega)
  | i+1 => by
    have ih := cnt_lifted hj i
    have lt : j < j+(lifted epsStep i j).length := by
      have := List.length_pos_iff.mpr ((stepM_lifted i).ne hj); omega
    unfold lifted at *
    rw [Function.iterate_succ_apply']
    have e : largeRows (largeRows^[i] epsStep) j = (largeRows^[i] epsStep j ++
        atBlock [] j (j+(largeRows^[i] epsStep j).length)) ++
        [readAt j (j+(Product.attach pairAt (largeRows^[i] epsStep) j).length)
          (j+(Product.attach (atBlock []) (largeRows^[i] epsStep) j).length),
          nodeRow j (j+(movePosition (largeRows^[i] epsStep) j).length)] :=
      List.append_assoc (Product.attach (atBlock []) (largeRows^[i] epsStep) j) [_] [_]
    rw [e,cnt_append,cnt_append,ih,cnt_block hj lt,cnt_pair (by simp [readAt]) (by omega) (by
      unfold movePosition; rw [List.length_append]; omega)]
    omega

/-- The rows of an inscribed step. -/
theorem ins_rows (i : ℕ) (p q : Tr) (j : ℕ) : (Sp.ins i p q).step j = lifted epsStep i j ++
    (atBlock p.rows j (j+(lifted epsStep i j).length) ++
      relabel (j+(lifted epsStep i j).length-3) (j+(lifted epsStep i j).length-4+(atBlock p.rows j (j+(lifted epsStep i j).length)).length)
        q.rows) := by
  rw [Sp.step]; rfl

theorem cnt_ins (hj : 4 < j) (i : ℕ) (p q : Tr) : cnt ((Sp.ins i p q).step j) = 3*i+3 := by
  have lt : j < j+(lifted epsStep i j).length := by
    have := List.length_pos_iff.mpr ((stepM_lifted i).ne hj); omega
  have b : 4 ≤ (atBlock p.rows j (j+(lifted epsStep i j).length)).length := by
    unfold atBlock extendBy Product.placed; simp [pairAt,arityPair]
  rw [ins_rows,cnt_append,cnt_append,cnt_lifted hj,cnt_block hj lt,
    cnt_low (j:=j) (by omega) (relabel_low (by omega) (by omega) _)]

theorem split_low {P : Row × ℕ → Prop} : ∀ {A A' B B' : Pat}, A ++ B = A' ++ B' → (∀ r ∈ A, P r) → (∀ r ∈ A', P r) →
    (∀ r, B.head? = some r → ¬ P r) → (∀ r, B'.head? = some r → ¬ P r) → B ≠ [] → B' ≠ [] → A = A' ∧ B = B'
  | [], [], _, _, e, _, _, _, _, _, _ => ⟨rfl,e⟩
  | [], a::A', B, B', e, _, h', hB, _, _, _ => by
    rw [List.nil_append] at e
    exact absurd (h' a List.mem_cons_self) (hB a (by rw [e]; rfl))
  | a::A, [], B, B', e, h, _, _, hB', _, _ => by
    rw [List.nil_append] at e
    exact absurd (h a List.mem_cons_self) (hB' a (by rw [← e]; rfl))
  | a::A, a'::A', B, B', e, h, h', hB, hB', n, n' => by
    rw [List.cons_append,List.cons_append] at e
    obtain ⟨q,g⟩ := List.cons.inj e
    subst q
    obtain ⟨x,y⟩ := split_low (P:=P) (A:=A) (A':=A') (B:=B) (B':=B') g (fun r m => h r (List.mem_cons_of_mem _ m)) (fun r m => h' r (List.mem_cons_of_mem _ m)) hB hB' n n'
    exact ⟨by rw [x],y⟩

/-- **Unique reading of steps**: the stage and the rows of the two parts can be read off. -/
theorem step_unique {s s' : Sp} (hj : 4 < j) (h : s.key = some k) (h' : s'.key = some k') :
    s.step j = s'.step j ↔ (s = .eps ∧ s' = .eps) ∨ ∃ i p q p' q', s = .ins i p q ∧ s' = .ins i p' q' ∧
      p.rows = p'.rows ∧ q.rows = q'.rows := by
  constructor
  swap
  · rintro (⟨rfl,rfl⟩|⟨i,p,q,p',q',rfl,rfl,a,b⟩)
    · rfl
    · rw [Sp.step,Sp.step,a,b]
  intro e
  have one : cnt (Sp.eps.step j) = 1 := by rw [Sp.step]; exact cnt_lifted hj 0
  cases s with
  | eps =>
    cases s' with
    | eps => exact .inl ⟨rfl,rfl⟩
    | ins i p q => have := cnt_ins hj i p q; rw [← e,one] at this; omega
  | ins i p q =>
    cases s' with
    | eps => have := cnt_ins hj i p q; rw [e,one] at this; omega
    | ins i' p' q' =>
      obtain rfl : i = i' := by
        have := cnt_ins hj i p q; rw [e,cnt_ins hj] at this; omega
      have hq : ∀ {i : ℕ} {p q : Tr} {k : SKey}, (Sp.ins i p q).key = some k → Headed q.rows ∧ q.rows ≠ [] := by
        intro i p q k h
        rw [Sp.key] at h
        obtain ⟨u,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
        exact expr_headed hv
      obtain ⟨a,b⟩ := hq h
      obtain ⟨a',b'⟩ := hq h'
      have l := List.length_pos_iff.mpr ((stepM_lifted i).ne hj)
      rw [ins_rows,ins_rows] at e
      have e := List.append_cancel_left e
      generalize hm : j+(lifted epsStep i j).length = m at e
      have hm : j < m := by omega
      have big : ∀ V : Pat, (atBlock V j m).length = 4+V.length := by
        intro V; unfold atBlock extendBy Product.placed
        rw [List.length_append,List.length_append,Co.relabel_length]; simp [pairAt,arityPair]; omega
      have sp : ∀ V : Pat, atBlock V j m = (pairAt j m ++ arityPair j m (m+2)) ++ relabel (m+2-3) (m+2-4+2) V := fun V => by
        rw [List.append_assoc]; rfl
      have low : ∀ V : Pat, ∀ r ∈ relabel (m+2-3) (m+2-4+2) V, LowR m r := fun V => relabel_low (by omega) (by omega) V
      have hd : ∀ {X : Pat} {d : ℕ}, m-3 ≤ d → Headed X → X ≠ [] → ∀ r, (relabel (m-3) d X).head? = some r → ¬ LowR m r := by
        intro X d hd hX ne r q
        cases X with
        | nil => exact absurd rfl ne
        | cons x X =>
          have t : tgt x = some 3 := hX.resolve_left ne
          obtain rfl := Option.some.inj q
          have g : tgt (mapRow (jump (m-3) d) x) = some m := by
            rw [tgt_map,t]; refine congrArg some ?_; simp only [jump,if_true]; omega
          intro z
          have := z m (List.mem_of_find?_eq_some g)
          omega
      have ne : ∀ {X : Pat} {d : ℕ}, X ≠ [] → relabel (m-3) d X ≠ [] := by
        intro X d h q; exact h (List.map_eq_nil_iff.mp q)
      rw [big,big,sp,sp,List.append_assoc,List.append_assoc (pairAt j m ++ arityPair j m (m+2)) _ (relabel _ _ q'.rows)] at e
      obtain ⟨x,y⟩ := split_low (P:=LowR m) (List.append_cancel_left e) (low _) (low _)
        (hd (d:=m-4+(4+p.rows.length)) (by omega) a b) (hd (d:=m-4+(4+p'.rows.length)) (by omega) a' b') (ne b) (ne b')
      have x := Co.relabel_inj x
      rw [x] at y
      exact .inr ⟨i,p,q,p',q',rfl,rfl,x,Co.relabel_inj y⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
