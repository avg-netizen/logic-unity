import LogicUnity.CrossRepo.RoadCrossRootFastProg

/-!
# CROSS-ROOT: the length of the step at a slot

`stepL`: reading on from a step until a row does not go on with it. `Wd.occ_stop`: every step of a readable word stands at a slot
where the reading stops exactly at its end.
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
open BOGainMultiplication (stub)
variable {U X P Q S R : Pat} {D E : Desc} {j k m n a pos : ℕ} {b : Bool}

/-! ## Reading on -/

theorem scan_none {S : St} {r : Row × ℕ} (h : (scanR S pos r).1 = none) :
    (r = stub pos ∧ scanR S pos r = (none,⟨pos::S.st,some (pos,true)⟩)) ∨
      (r ≠ stub pos ∧ inStep S.md pos r = true ∧ scanR S pos r = (none,⟨S.st,S.md.map fun m => (m.1,r.1.contains 3)⟩)) := by
  unfold scanR at h ⊢
  by_cases e : r = stub pos
  · exact .inl ⟨e,by rw [if_pos e]⟩
  · rw [if_neg e] at h ⊢
    by_cases i : inStep S.md pos r = true
    · exact .inr ⟨e,i,by rw [if_pos i]⟩
    · rw [if_neg i] at h
      cases h

theorem scan_grow {S : St} {r : Row × ℕ} (h : (scanR S pos r).1 = none) :
    S.st.length ≤ (scanR S pos r).2.st.length := by
  rcases scan_none h with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e]; simp
  · rw [e]

theorem marks_grow : ∀ (A : Pat) (pos : ℕ) (S : St), (marks A pos S).1 = List.replicate A.length none →
    S.st.length ≤ (marks A pos S).2.st.length
  | [], _, _, _ => le_rfl
  | r::A, pos, S, h => by
    rw [marks,List.length_cons,List.replicate_succ] at h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    exact (scan_grow h1).trans (marks_grow A _ _ h2)

theorem run_app {st : List ℕ} {R : Pat} : ∀ (A : Pat) (b : Bool) (pos : ℕ),
    marks A pos ⟨st,some (a,b)⟩ = (List.replicate A.length none,⟨st,some (a,false)⟩) →
      runL a b pos (A ++ R) = A.length + runL a false (pos+A.length) R
  | [], b, pos, h => by
    have : b = false := by
      have := congrArg (fun x => x.2.md) h
      simpa [marks] using this
    subst this
    simp
  | r::A, b, pos, h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [marks,List.length_cons,List.replicate_succ] at h1
    rw [marks] at h2
    dsimp only at h1 h2
    obtain ⟨h1,h3⟩ := List.cons.inj h1
    rcases scan_none h1 with ⟨_,e⟩|⟨ne,i,e⟩
    · exfalso
      rw [e] at h2 h3
      have := marks_grow A _ _ h3
      rw [h2] at this
      simp at this
    · rw [e] at h2 h3
      have q := run_app (R:=R) A (r.1.contains 3) (pos+1) (Prod.ext h3 h2)
      rw [List.cons_append,runL,if_pos ⟨ne,i⟩,q,List.length_cons,show pos+1+A.length = pos+(A.length+1) by omega]
      omega

/-- A row does not go on with the step at `a`. -/
def Stop (a pos : ℕ) (R : Pat) : Prop := ∀ r ∈ R.head?, r = stub pos ∨ inStep (some (a,false)) pos r = false

theorem Stop.run (h : Stop a pos R) : runL a false pos R = 0 := by
  cases R with
  | nil => rfl
  | cons r R =>
    rw [runL,if_neg]
    rintro ⟨x,y⟩
    rcases h r rfl with h|h
    · exact x h
    · rw [h] at y; cases y

theorem Stop.append {Z : Pat} (h : Stop a pos R) (h' : R = [] → Stop a pos Z) : Stop a pos (R ++ Z) := by
  cases R with
  | nil => exact h' rfl
  | cons r R => exact h

/-- A step reads as one step. -/
theorem stepL_app {T : ℕ → Pat} (t : StepM T) (hj : 4 < j) (h : Stop j (j+(T j).length) R) :
    stepL j (T j ++ R) = (T j).length := by
  obtain ⟨A,e,c⟩ := t hj
  have q := t.marks hj ⟨[0],none⟩
  rw [e] at q h ⊢
  have ne' : nodeRow j (j+1) ≠ stub (j+1) := by
    intro e
    have t : tgt (nodeRow j (j+1)) = some j := tgt_node (by omega)
    rw [e,tgt_stub] at t; have := Option.some.inj t; omega
  have n3 : (nodeRow j (j+1)).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  have r := run_app (R:=R) (a:=j) (st:=[0]) A false (j+2) (c [0])
  simp only [List.cons_append,List.nil_append,stepL,if_true,runL]
  rw [if_pos ⟨ne',by simp [inStep]⟩,n3,r]
  simp only [List.cons_append,List.nil_append,List.length_cons] at h ⊢
  rw [show j+2+A.length = j+(A.length+1+1) by omega,h.run]

/-! ## The steps of a word -/

theorem stop_node {x : ℕ} (hx : 3 < x) (l : x ≤ a) (hp : 3 < pos) (R : Pat) (p : ℕ) (e : p = pos) : Stop a p (nodeRow x pos :: R) := by
  subst e
  rintro r h
  obtain rfl := Option.some.inj h
  right
  rw [inStep,Bool.or_eq_false_iff]
  refine ⟨?_,?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h x ((node_mem hx.le).mpr (.inr (.inl rfl)))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    rcases this with q|q
    · exact absurd q (not_lt.mpr hx.le)
    · exact absurd q (not_lt.mpr l)
  · rw [if_neg Bool.false_ne_true,Bool.eq_false_iff]
    intro h
    have := (node_mem hx.le).mp (List.contains_iff_mem.mp h)
    omega

theorem stop_letter {d : ℕ} (hj : 4 < j) (hd : j-3 ≤ d) (l : j ≤ a) (h : Headed X) (R : Pat) (ne : X ≠ []) :
    Stop a pos (relabel (j-3) d X ++ R) := by
  rcases h with h|h
  · exact absurd h ne
  cases X with
  | nil => exact absurd rfl ne
  | cons r X =>
    have h : tgt r = some 3 := h
    have e : jump (j-3) d 3 = j := by simp only [jump,if_true]; omega
    rintro s hs
    obtain rfl := Option.some.inj hs
    right
    have m : j ∈ (mapRow (jump (j-3) d) r).1 := List.mem_map.mpr ⟨3,List.mem_of_find?_eq_some h,e⟩
    rw [inStep,Bool.or_eq_false_iff]
    refine ⟨?_,?_⟩
    · rw [Bool.eq_false_iff]
      intro h
      have := List.all_eq_true.mp h j m
      simp only [Bool.or_eq_true,decide_eq_true_eq] at this
      omega
    · rw [if_neg Bool.false_ne_true,Bool.eq_false_iff]
      intro h
      obtain ⟨z,_,q⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      simp only [jump,sh] at q
      split_ifs at q <;> omega

/-- The step stands in the word, and the row after it does not go on with it. -/
def Occ (T : ℕ → Pat) (e : Wd) (j : ℕ) : Prop := ∃ A R, A ++ T (j+A.length) ++ R = e.den j ∧
  (R = [] → e.md j = some (j+A.length,false)) ∧ Stop (j+A.length) (j+(A.length+(T (j+A.length)).length)) R

theorem Occ.under {T : ℕ → Pat} {e e' : Wd} {Z : Pat} (h : Occ T e j) (hd : e'.den j = e.den j ++ Z) (ne : Z ≠ [])
    (s : ∀ a, j ≤ a → e.md j = some (a,false) → Stop a (j+(e.den j).length) Z) : Occ T e' j := by
  obtain ⟨A,R,e1,m,st⟩ := h
  refine ⟨A,R++Z,by rw [hd,← e1]; simp only [List.append_assoc],fun q => absurd (List.append_eq_nil_iff.mp q).2 ne,st.append fun q => ?_⟩
  have := s _ (Nat.le_add_right _ _) (m q)
  rw [← e1,q] at this
  simpa [Nat.add_assoc] using this

theorem Wd.den_head : ∀ (e : Wd), e.Rd → ∀ {j : ℕ}, 4 < j → ∃ R, e.den j = stub j :: R
  | .one s, _, j, hj => by
    obtain ⟨A,e,_⟩ := s.stepM hj
    exact ⟨_,by rw [Wd.den,e]; rfl⟩
  | .put s X, _, j, hj => by
    obtain ⟨A,e,_⟩ := s.stepM hj
    exact ⟨_,by rw [Wd.den,Product.placed,e]; rfl⟩
  | .sm s X _, _, j, hj => by
    obtain ⟨A,e,_⟩ := s.stepM hj
    exact ⟨_,by rw [Wd.den,Product.placed,e]; rfl⟩
  | .cat a b, h, j, hj => by
    rw [Wd.Rd] at h
    obtain ⟨R,e⟩ := a.den_head h.1 hj
    exact ⟨_,by rw [Wd.den,two,e]; rfl⟩
  | .cap _ a, h, j, hj => by
    rw [Wd.Rd] at h
    obtain ⟨R,e⟩ := a.den_head h hj
    exact ⟨_,by rw [Wd.den,capStep,e]; rfl⟩
  | .inn _ a, h, j, hj => by
    rw [Wd.Rd] at h
    obtain ⟨R,e⟩ := a.den_head h hj
    exact ⟨_,by rw [Wd.den,innStep,capStep,e]; rfl⟩
  | .ovr _ a X _, h, j, hj => by
    rw [Wd.Rd] at h
    obtain ⟨R,e⟩ := a.den_head h.2 hj
    exact ⟨_,by rw [Wd.den,Product.placed,e]; rfl⟩
  | .mk s w p v, h, j, hj => by
    rw [Wd.Rd] at h
    obtain ⟨R,e⟩ := w.den_head h.2 hj
    obtain ⟨Z,z⟩ := Wd.mk_ext s w p v j
    exact ⟨_,by rw [z,e]; rfl⟩
  | .ptr _ _ _, h, _, _ => by simp [Wd.Rd] at h
  | .nst _ _ _ _, h, _, _ => by simp [Wd.Rd] at h
  | .hi _ _ _, h, _, _ => by simp [Wd.Rd] at h

/-- **Every step of a readable word is read to its end.** -/
theorem Wd.occ_stop : ∀ (e : Wd), e.Rd → ∀ {s : Sp}, s ∈ e.atoms → ∀ {j : ℕ}, 4 < j → Occ s.step e j
  | .one s, _, t, h, j, _ => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],[],by rw [Wd.den]; simp,fun _ => rfl,fun _ h => by cases h⟩
  | .put s X, r, t, h, j, hj => by
    obtain rfl := List.mem_singleton.mp h
    rw [Wd.Rd] at r
    refine ⟨[],relabel (j-3) (j-4+(t.step j).length) X.rows,by rw [Wd.den]; rfl,fun q => ?_,?_⟩
    · rw [Wd.md,if_pos (List.map_eq_nil_iff.mp q)]; rfl
    · have p := t.pos j
      by_cases ne : X.rows = []
      · rw [ne]; exact fun _ h => by cases h
      · have := stop_letter (a:=j+([]:Pat).length) (pos:=j+(([]:Pat).length+(t.step (j+([]:Pat).length)).length)) (d:=j-4+(t.step j).length)
          hj (by omega) (Nat.le_add_right _ _) r [] ne
        rwa [List.append_nil] at this
  | .sm s X _, r, t, h, j, hj => by
    obtain rfl := List.mem_singleton.mp h
    rw [Wd.Rd] at r
    refine ⟨[],relabel (j-3) (j-4+(t.step j).length) X,by rw [Wd.den]; rfl,fun q => ?_,?_⟩
    · rw [Wd.md,if_pos (List.map_eq_nil_iff.mp q)]; rfl
    · have p := t.pos j
      by_cases ne : X = []
      · rw [ne]; exact fun _ h => by cases h
      · have := stop_letter (a:=j+([]:Pat).length) (pos:=j+(([]:Pat).length+(t.step (j+([]:Pat).length)).length)) (d:=j-4+(t.step j).length)
          hj (by omega) (Nat.le_add_right _ _) r [] ne
        rwa [List.append_nil] at this
  | .cat a b, r, t, h, j, hj => by
    rw [Wd.Rd] at r
    rcases List.mem_append.mp h with h|h
    · obtain ⟨R,e⟩ := b.den_head r.2 (j:=j+(a.den j).length) (by omega)
      refine (a.occ_stop r.1 h hj).under (Z:=b.den (j+(a.den j).length)) (by rw [Wd.den,two]) (by rw [e]; simp) fun _ _ _ => ?_
      rw [e]
      intro r h
      exact .inl (Option.some.inj h).symm
    · obtain ⟨A,R,e,m,st⟩ := b.occ_stop r.2 h (j:=j+(a.den j).length) (by omega)
      refine ⟨a.den j ++ A,R,?_,fun q => ?_,?_⟩
      · rw [Wd.den,two,← e,List.length_append,← Nat.add_assoc]
        simp only [List.append_assoc]
      · rw [Wd.md,m q,List.length_append,Nat.add_assoc]
      · rw [List.length_append]
        simpa only [Nat.add_assoc] using st
  | .cap _ a, r, t, h, j, hj => by
    rw [Wd.Rd] at r
    exact (a.occ_stop r h hj).under (by rw [Wd.den,capStep]) (by simp) fun _ l _ => stop_node (by omega) l (by omega) _ _ rfl
  | .inn _ a, r, t, h, j, hj => by
    rw [Wd.Rd] at r
    exact (a.occ_stop r h hj).under (Z:=nodeRow j (j+(a.den j).length)::[nodeRow (j+(a.den j).length) (j+(a.den j).length+1)])
      (by rw [Wd.den,innStep,capStep,List.append_assoc]; rfl) (by simp) fun _ l _ => stop_node (by omega) l (by omega) _ _ rfl
  | .ovr _ a X _, r, t, h, j, hj => by
    rw [Wd.Rd] at r
    have p := a.pos j
    refine (a.occ_stop r.2 h hj).under (by rw [Wd.den,Product.placed]) (by simpa [relabel] using r.1.2) fun _ l _ => ?_
    have := stop_letter (pos:=j+(a.den j).length) (d:=j-4+(a.den j).length) hj (by omega) l r.1.1 [] r.1.2
    rwa [List.append_nil] at this
  | .mk s w p v, r, t, h, j, hj => by
    rw [Wd.Rd] at r
    obtain ⟨t',ht⟩ := Option.isSome_iff_exists.mp r.1
    obtain ⟨_,_,z⟩ := w.cut_lt p j ht
    refine (w.occ_stop r.2 h hj).under (Wd.mk_den ht j) (by rw [rowsTo]; simp) fun a _ q => ?_
    rw [rowsTo]
    exact stop_node (by have := w.mkpos_ge p j; omega) (z _ _ q) (by omega) _ _ rfl
  | .ptr _ _ _, r, _, _, _, _ => by simp [Wd.Rd] at r
  | .nst _ _ _ _, r, _, _, _, _ => by simp [Wd.Rd] at r
  | .hi _ _ _, r, _, _, _, _ => by simp [Wd.Rd] at r

/-! ## The word without pointer constructors has the same steps -/

theorem hiW_atoms (s : Sp) : ∀ (m : ℕ) (w : Wd), (hiW s m w).atoms = w.atoms
  | 0, w => by cases w <;> rfl
  | m+1, .cat a b => by rw [hiW,Wd.atoms,Wd.atoms,Wd.atoms,hiW_atoms s m b]
  | m+1, .one _ => rfl
  | m+1, .put _ _ => rfl
  | m+1, .sm _ _ _ => rfl
  | m+1, .cap _ _ => rfl
  | m+1, .inn _ _ => rfl
  | m+1, .ptr _ _ _ => rfl
  | m+1, .ovr _ _ _ _ => rfl
  | m+1, .nst _ _ _ _ => rfl
  | m+1, .hi _ _ _ => rfl
  | m+1, .mk _ _ _ _ => rfl

theorem norm_atoms : ∀ e : Wd, e.norm.atoms = e.atoms
  | .one _ => rfl
  | .put _ _ => rfl
  | .sm _ _ _ => rfl
  | .cat a b => by rw [Wd.norm,Wd.atoms,Wd.atoms,norm_atoms a,norm_atoms b]
  | .cap _ a => by rw [Wd.norm,Wd.atoms,Wd.atoms,norm_atoms a]
  | .inn _ a => by rw [Wd.norm,Wd.atoms,Wd.atoms,norm_atoms a]
  | .ovr _ a _ _ => by rw [Wd.norm,Wd.atoms,Wd.atoms,norm_atoms a]
  | .ptr _ a b => by simp only [Wd.norm,Wd.atoms,norm_atoms a,norm_atoms b]
  | .nst _ a b c => by simp only [Wd.norm,Wd.atoms,hiW_atoms,norm_atoms a,norm_atoms b,norm_atoms c,List.append_assoc]
  | .hi _ w _ => by
    rw [Wd.norm]; split
    · simp only [Wd.atoms,hiW_atoms,norm_atoms w]
    · rw [Wd.atoms,norm_atoms w]
  | .mk _ w _ _ => by
    rw [Wd.norm]; split
    · simp only [Wd.atoms,norm_atoms w]
    · rw [Wd.atoms,norm_atoms w]

/-- **The steps of a word with an amount, with their lengths.** -/
theorem Wd.step_at {e : Wd} {k : SKey} {c : Cnf} (h : e.inc D k = some c) {s : Sp} (m : s ∈ e.atoms) (hj : 4 < j) :
    ∃ A R, A ++ s.step (j+A.length) ++ R = e.den j ∧
      stepL (j+A.length) ((e.den j).drop A.length) = (s.step (j+A.length)).length := by
  obtain ⟨r,d⟩ := Wd.rd_of_inc h
  obtain ⟨A,R,q,_,st⟩ := e.norm.occ_stop r (by rw [norm_atoms]; exact m) hj
  rw [d] at q
  refine ⟨A,R,q,?_⟩
  rw [← q,List.append_assoc,List.drop_left]
  exact stepL_app s.stepM (by omega) (by rw [Nat.add_assoc]; exact st)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
