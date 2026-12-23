import LogicUnity.CrossRepo.RoadCrossRootWqoGapDer
/-!
# Trees of shapes with finite labels at the holes

A system: a set `A`, for each `a : A` an element `node a` of the code `e`; a hole holds a leaf `r : R` or a pair `(l,b)`, `l : ℕ`, `b : A` of smaller size. `IR`: a leaf goes to a leaf, also at any deeper place; `(l,a)` goes to `(l',b)` with `l ≤ l'`, or into the node of `b` if `l ≤ l'`. `Sys`: `le a b` follows from `rel (IR) (node a) (node b)`.
* **`nest`**: if `e` is good and the leaves are well-quasi-ordered, `le` is a well-quasi-order on `A`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
open Fo
/-- What a hole holds. -/
abbrev Item (A R : Type) := R ⊕ ℕ × A
/-- The label of the first is at most `l`; no condition for a leaf. -/
def okl {A R : Type} : Item A R → ℕ → Prop
  | .inl _,_ => True
  | .inr p,l => p.1 ≤ l
section
variable {e : Code} {R A : Type} {rR : R → R → Prop} {P : Set R} {node : A → Ob e (Item A R)} {sz : A → ℕ} {le : A → A → Prop}
  {a b w X T : A} {l l' c c' M n : ℕ} {r : R}
inductive IR (e : Code) (rR : R → R → Prop) (node : A → Ob e (Item A R)) (le : A → A → Prop) : Item A R → Item A R → Prop
  | leaf {r r' : R} : rR r r' → IR e rR node le (.inl r) (.inl r')
  | edge {l l' : ℕ} {a b : A} : l ≤ l' → le a b → IR e rR node le (.inr (l,a)) (.inr (l',b))
  | deep {x z : Item A R} {l' : ℕ} {b : A} : z ∈ its e (node b) → okl x l' → IR e rR node le x z → IR e rR node le x (.inr (l',b))
structure Sys (e : Code) (rR : R → R → Prop) (P : Set R) (node : A → Ob e (Item A R)) (sz : A → ℕ) (le : A → A → Prop) : Prop where
  lt : ∀ a l b, .inr (l,b) ∈ its e (node a) → sz b < sz a
  leaf : ∀ a r, .inl r ∈ its e (node a) → r ∈ P
  up : ∀ a b, rel (IR e rR node le) e (node a) (node b) → le a b
/-- The claim for the code `e` and the leaves in `P`. -/
def Nst (e : Code) (rR : R → R → Prop) (P : Set R) : Prop := ∀ (A : Type) (node : A → Ob e (Item A R)) (sz : A → ℕ) (le : A → A → Prop), Sys e rR P node sz le → Wq le

/-- `w` is reached from `a` by labels of at least `M`. -/
inductive Rch (e : Code) (node : A → Ob e (Item A R)) (M : ℕ) : A → A → Prop
  | refl (a : A) : Rch e node M a a
  | step {a b w : A} {l : ℕ} : .inr (l,b) ∈ its e (node a) → M ≤ l → Rch e node M b w → Rch e node M a w
theorem Rch.trans (h : Rch e node M a b) (h' : Rch e node M b w) : Rch e node M a w := by
  induction h with
  | refl => exact h'
  | step m q _ ih => exact .step m q (ih h')
theorem Rch.mono (h : Rch e node M a b) (q : n ≤ M) : Rch e node n a b := by
  induction h with
  | refl => exact .refl _
  | step m p _ ih => exact .step m (q.trans p) ih
theorem Rch.size (S : Sys e rR P node sz le) (h : Rch e node M a b) : sz b ≤ sz a := by
  induction h with
  | refl => exact le_rfl
  | step m _ _ ih => exact ih.trans (S.lt _ _ _ m).le
theorem Rch.ir (h : Rch e node c a w) (q : le b w) : ∀ c', c ≤ c' → IR e rR node le (.inr (c,b)) (.inr (c',a)) := by
  induction h with
  | refl => intro c' h; exact .edge h q
  | step m p _ ih => intro c' h; exact .deep m h (ih q _ p)
/-- The leaf `r` goes somewhere into `a`. -/
inductive Has (e : Code) (rR : R → R → Prop) (node : A → Ob e (Item A R)) (r : R) : A → Prop
  | here {a : A} {r' : R} : .inl r' ∈ its e (node a) → rR r r' → Has e rR node r a
  | there {a b : A} {l : ℕ} : .inr (l,b) ∈ its e (node a) → Has e rR node r b → Has e rR node r a
theorem Has.ir (h : Has e rR node r a) : ∀ c, IR e rR node le (.inl r) (.inr (c,a)) := by
  induction h with
  | here m q => intro c; exact .deep m trivial (.leaf q)
  | there m _ ih => intro c; exact .deep m trivial (ih _)
/-- All labels in `X` are at most `M`. -/
def Lab (e : Code) (node : A → Ob e (Item A R)) (M : ℕ) (X : A) : Prop := ∀ w, Rch e node 0 X w → ∀ l b, .inr (l,b) ∈ its e (node w) → l ≤ M
theorem Lab.sub (h : Lab e node M X) (m : .inr (l,b) ∈ its e (node X)) : Lab e node M b := fun w q => h w (.step m (Nat.zero_le _) q)
theorem lab_ex (S : Sys e rR P node sz le) : ∀ n X, sz X < n → ∃ M, Lab e node M X := by
  intro n
  induction n with
  | zero => intro X h; omega
  | succ n ih =>
    intro X hX
    have : ∀ L : List (Item A R), (∀ z ∈ L, z ∈ its e (node X)) → ∃ M, ∀ l b, .inr (l,b) ∈ L → l ≤ M ∧ Lab e node M b := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0,fun _ _ h => by cases h⟩
      | cons z L ihL =>
        intro H
        obtain ⟨M,hM⟩ := ihL fun z hz => H z (List.mem_cons_of_mem _ hz)
        rcases z with r|⟨l,b⟩
        · exact ⟨M,fun l b h => hM l b (by simpa using h)⟩
        · obtain ⟨M',hM'⟩ := ih b (by have := S.lt _ _ _ (H _ List.mem_cons_self); omega)
          refine ⟨max l (max M M'),fun l₁ b₁ h => ?_⟩
          rcases List.mem_cons.mp h with q|q
          · cases q
            exact ⟨le_max_left _ _,fun w hw l b hb => (hM' w hw l b hb).trans (by omega)⟩
          · have := hM _ _ q
            exact ⟨by omega,fun w hw l b hb => (this.2 w hw l b hb).trans (by omega)⟩
    obtain ⟨M,hM⟩ := this (its e (node X)) fun _ h => h
    refine ⟨M,fun w hw l b hb => ?_⟩
    cases hw with
    | refl => exact (hM _ _ hb).1
    | step m _ q => exact (hM _ _ m).2 w q l b hb

/-- The elements in which `X` is avoided at all places reached by labels `≥ M`, and the pairs with smaller labels are in `Low`. -/
def Dm (e : Code) (node : A → Ob e (Item A R)) (le : A → A → Prop) (M : ℕ) (X : A) (Low : Set (ℕ × A)) : Set A :=
  {T | ∀ w, Rch e node M T w → ¬ le X w ∧ ∀ c a, .inr (c,a) ∈ its e (node w) → c < M → (c,a) ∈ Low}
theorem Dm.sub {Low : Set (ℕ × A)} (h : T ∈ Dm e node le M X Low) (q : Rch e node M T w) : w ∈ Dm e node le M X Low := fun _ p => h _ (q.trans p)
/-- The pairs are well-quasi-ordered. -/
abbrev LowW (e : Code) (rR : R → R → Prop) (node : A → Ob e (Item A R)) (le : A → A → Prop) (Low : Set (ℕ × A)) : Prop := WqOn (fun p q => IR e rR node le (.inr p) (.inr q)) Low

/-- A part of a system that is closed under the contents of the holes. -/
theorem Nst.part {Q : Set R} (N : Nst e rR Q) (S : Sys e rR P node sz le) (B : Set A) (hB : ∀ a ∈ B, ∀ l b, .inr (l,b) ∈ its e (node a) → b ∈ B)
    (hQ : ∀ a ∈ B, ∀ r, .inl r ∈ its e (node a) → r ∈ Q) : WqOn le B := by
  let j : Item B R → Item A R := Sum.map id fun p => (p.1,p.2.1)
  have key : ∀ a : B, ∃ G : Ob e (Item B R), mp j e G = node a ∧ ∀ x ∈ its e G, True := fun a => by
    refine ob_lift j (fun _ => True) e (node a) fun z hz => ?_
    rcases z with r|⟨l,b⟩
    · exact ⟨.inl r,rfl,trivial⟩
    · exact ⟨.inr (l,⟨b,hB _ a.2 _ _ hz⟩),rfl,trivial⟩
  choose nd hn _ using key
  have mem : ∀ (a : B) z, z ∈ its e (nd a) → j z ∈ its e (node a) := fun a z hz => by rw [← hn a,its_mp]; exact List.mem_map_of_mem hz
  have ir : ∀ x y, IR e rR nd (fun a b => le a.1 b.1) x y → IR e rR node le (j x) (j y) := by
    intro x y h
    induction h with
    | leaf q => exact .leaf q
    | edge q p => exact .edge q p
    | @deep x z l' b m o _ ih => exact .deep (mem _ _ m) (by rcases x with x|x <;> exact o) ih
  have := N B nd (fun a => sz a.1) (fun a b => le a.1 b.1) ⟨fun a l b h => S.lt _ _ _ (mem a _ h),fun a r h => hQ _ a.2 _ (mem a _ h),fun a b h => S.up _ _ (by
    rw [← hn a,← hn b]; exact rel_mp e _ _ (fun x _ y _ q => ir x y q) h)⟩
  intro f hf
  exact this fun n => ⟨f n,hf n⟩

/-- **Trees that avoid `X` at all places reached by large labels.** -/
theorem avoid_top (S : Sys e rR P node sz le) (wP : WqOn rR P)
    (hN : ∀ (Y : Type) (rY : Y → Y → Prop) (K : Ob e (Item A R)), Wq rY → ∀ (R' : Type) (r' : R' → R' → Prop), Wq r' → Nst (der Y rY e K) r' Set.univ)
    (hR : ∀ r ∈ P, Nst e rR (P ∩ {s | ¬ rR r s})) {Low : Set (ℕ × A)} (hL : LowW e rR node le Low) :
    ∀ n X, sz X < n → Lab e node M X → WqOn le (Dm e node le M X Low) := by
  classical
  intro n
  induction n with
  | zero => intro X h; omega
  | succ n ih =>
  intro X hX lab
  let D := Dm e node le M X Low
  let R' := {z : Item A R // (∃ r ∈ P, z = .inl r) ∨ ∃ p ∈ Low, p.1 < M ∧ z = .inr p}
  let r' : R' → R' → Prop := fun y y' => IR e rR node le y.1 y'.1
  have wR : Wq r' := by
    have h1 : WqOn r' {y : R' | ∃ r ∈ P, y.1 = .inl r} := by
      intro f hf
      choose r hr hq using hf
      obtain ⟨i,k,ik,q⟩ := wP r hr
      exact ⟨i,k,ik,by change IR _ _ _ _ _ _; rw [hq,hq]; exact .leaf q⟩
    have h2 : WqOn r' {y : R' | ∃ p ∈ Low, p.1 < M ∧ y.1 = .inr p} := by
      intro f hf
      choose r hr _ hq using hf
      obtain ⟨i,k,ik,q⟩ := hL r hr
      exact ⟨i,k,ik,by change IR _ _ _ _ _ _; rw [hq,hq]; exact q⟩
    exact ((h1.union h2).mono (Q:=Set.univ) fun y _ => y.2).all
  let j : Item D R' → Item A R := fun z => match z with | .inl y => y.1 | .inr p => .inr (p.1,p.2.1)
  let OK : Item D R' → Prop := fun z => ∀ p, z = .inr p → M ≤ p.1
  let full : Item D R' → Prop := fun z => ∃ p, z = .inr p ∧ ∀ k ∈ its e (node X), IR e rR node le k (j z)
  let Y := {z : Item D R' // OK z ∧ ¬ full z}
  let rY : Y → Y → Prop := fun y y' => match y.1,y'.1 with | .inl a,.inl b => r' a b | .inr p,.inr q => p.1 ≤ q.1 ∧ le p.2.1 q.2.1 | _,_ => False
  -- the holes that are not full
  have pairs : ∀ B : Set A, WqOn le B → WqOn rY {y : Y | ∃ p, y.1 = .inr p ∧ p.2.1 ∈ B} := by
    intro B hB f hf
    choose p hp hq using hf
    obtain ⟨i,k,ik,q⟩ := (wq_nat.on (P:=Set.univ)).prod hB (fun n => ((p n).1,(p n).2.1)) fun n => ⟨trivial,hq n⟩
    exact ⟨i,k,ik,by change (match (f i).1,(f k).1 with | .inl a,.inl b => r' a b | .inr p,.inr q => p.1 ≤ q.1 ∧ le p.2.1 q.2.1 | _,_ => False); rw [hp,hp]; exact q⟩
  have wY : Wq rY := by
    have h1 : WqOn rY {y : Y | ∃ a, y.1 = .inl a} := by
      intro f hf
      choose p hp using hf
      obtain ⟨i,k,ik,q⟩ := wR p
      exact ⟨i,k,ik,by change (match (f i).1,(f k).1 with | .inl a,.inl b => r' a b | .inr p,.inr q => p.1 ≤ q.1 ∧ le p.2.1 q.2.1 | _,_ => False); rw [hp,hp]; exact q⟩
    have h2 : WqOn rY {y : Y | ∃ p, y.1 = .inr p} := by
      refine WqOn.list (its e (node X)) (fun k => {y : Y | ∃ p, y.1 = .inr p ∧ ¬ IR e rR node le k (.inr (p.1,p.2.1))}) (fun k hk => ?_) ?_
      · rcases k with r|⟨l,b⟩
        · have rP := S.leaf _ _ hk
          refine (pairs {a | ¬ Has e rR node r a} ((hR r rP).part S _ (fun a ha l b hb q => ha (.there hb q)) fun a ha s hs => ⟨S.leaf _ _ hs,fun q => ha (.here hs q)⟩)).mono ?_
          rintro y ⟨p,hp,q⟩
          exact ⟨p,hp,fun h => q (h.ir _)⟩
        · refine (pairs _ (ih b (by have := S.lt _ _ _ hk; omega) (lab.sub hk))).mono ?_
          rintro y ⟨p,hp,q⟩
          refine ⟨p,hp,fun w hw => ⟨fun h => q ?_,(p.2.2 w hw).2⟩⟩
          have lM := lab X (.refl _) _ _ hk
          exact (hw.mono lM).ir h _ (lM.trans (y.2.1 p hp))
      · rintro y ⟨p,hp⟩
        by_contra c
        refine y.2.2 ⟨p,hp,fun k hk => ?_⟩
        by_contra q
        exact c ⟨k,hk,p,hp,by rw [hp] at q; exact q⟩
    refine ((h1.union h2).mono (Q:=Set.univ) fun y _ => ?_).all
    rcases h : y.1 with a|p
    · exact .inl ⟨a,h⟩
    · exact .inr ⟨p,h⟩
  let i : Y → Item D R' := fun y => y.1
  -- the nodes, read as elements of the residue
  have key : ∀ T : D, ∃ G : Ob (der Y rY e (node X)) (Item D R'), mp j e (bk i e (node X) G) = node T.1 ∧ ∀ z ∈ its e (bk i e (node X) G), OK z := fun T => by
    obtain ⟨G,hG,oG⟩ := ob_lift j OK e (node T.1) fun z hz => by
      rcases z with r|⟨l,b⟩
      · exact ⟨.inl ⟨.inl r,.inl ⟨r,S.leaf _ _ hz,rfl⟩⟩,rfl,fun _ h => by cases h⟩
      · by_cases c : M ≤ l
        · exact ⟨.inr (l,⟨b,Dm.sub T.2 (.step hz c (.refl _))⟩),rfl,fun p h => by cases h; exact c⟩
        · exact ⟨.inl ⟨.inr (l,b),.inr ⟨(l,b),(T.2 _ (.refl _)).2 _ _ hz (by omega),by omega,rfl⟩⟩,rfl,fun _ h => by cases h⟩
    rcases der_cover (i:=i) (r:=rY) (full:=full) e (node X) G (fun z hz h => ⟨⟨z,oG z hz,h⟩,rfl⟩) with ⟨a,rfl⟩|h
    · exact ⟨a,hG,oG⟩
    · refine absurd (S.up _ _ ?_) (T.2 _ (.refl _)).1
      have := rel_mp (S':=IR e rR node le) (f:=id) (g:=j) e (node X) G (fun x hx y _ q => by obtain ⟨_,_,q⟩ := q; exact q x hx) h
      rwa [mp_id,hG] at this
  choose nd hn ok using key
  have mem : ∀ (T : D) z, z ∈ its _ (nd T) → z ∈ its e (bk i e (node X) (nd T)) := fun T z hz => bk_its i e (node X) (nd T) z hz
  have mem' : ∀ (T : D) z, z ∈ its e (bk i e (node X) (nd T)) → j z ∈ its e (node T.1) := fun T z hz => by rw [← hn T,its_mp]; exact List.mem_map_of_mem hz
  have ir : ∀ x y, IR (der Y rY e (node X)) r' nd (fun a b => le a.1 b.1) x y → OK y → IR e rR node le (j x) (j y) := by
    intro x y h
    induction h with
    | leaf q => intro _; exact q
    | edge q p => intro _; exact .edge q p
    | @deep x z l' b m o _ ih =>
      intro oy
      refine .deep (mem' _ _ (mem _ _ m)) ?_ (ih (ok _ _ (mem _ _ m)))
      rcases x with ⟨x,⟨r,_,rfl⟩|⟨p,_,pM,rfl⟩⟩|x
      · trivial
      · exact pM.le.trans (oy _ rfl)
      · exact o
  have := hN Y rY (node X) wY R' r' wR D nd (fun a => sz a.1) (fun a b => le a.1 b.1) ⟨fun a l b h => S.lt _ _ _ (mem' a _ (mem a _ h)),fun _ _ _ => trivial,fun a b h => S.up _ _ (by
    rw [← hn a,← hn b]
    refine rel_mp e _ _ (fun x _ y hy q => ir x y q (ok _ _ hy)) (der_rel (i:=i) (S:=IR (der Y rY e (node X)) r' nd fun a b => le a.1 b.1) ?_ e (node X) _ _ h)
    intro y y' q
    replace q : (match y.1,y'.1 with | .inl a,.inl b => r' a b | .inr p,.inr q => p.1 ≤ q.1 ∧ le p.2.1 q.2.1 | _,_ => False) := q
    change IR _ _ _ _ y.1 y'.1
    rcases h1 : y.1 with a|p <;> rcases h2 : y'.1 with b|p' <;> rw [h1,h2] at q
    · exact .leaf q
    · exact q.elim
    · exact q.elim
    · exact .edge q.1 q.2)⟩
  intro f hf
  exact this fun n => ⟨f n,hf n⟩

/-- **From labels `≥ b+1` to labels `≥ b`**, by a minimal bad sequence. -/
theorem avoid_down (S : Sys e rR P node sz le) (H : ∀ Low, LowW e rR node le Low → WqOn le (Dm e node le M X Low)) :
    ∀ d b, b+d = M → ∀ Low, LowW e rR node le Low → WqOn le (Dm e node le b X Low) := by
  intro d
  induction d with
  | zero => intro b h; rw [← h] at H; exact H
  | succ d ih =>
    intro b hb Low hL
    have ih := ih (b+1) (by omega)
    let D := Dm e node le b X Low
    let lb : A → A → Prop := fun a a' => ∃ w, Rch e node b a' w ∧ le a w
    have toL : ∀ B : Set A, WqOn lb B → LowW e rR node le (Low ∪ {p | p.1 = b ∧ p.2 ∈ B}) := fun B hB => by
      refine hL.union (hB.pull (fun p => p.2) _ (fun p hp => hp.2) ?_)
      rintro ⟨c,a⟩ ⟨rfl,_⟩ ⟨c',a'⟩ ⟨hc,_⟩ ⟨w,hw,q⟩
      exact hw.ir q _ (le_of_eq hc.symm)
    have wb : WqOn lb D := by
      by_contra c
      obtain ⟨f,hf,bad,mb⟩ := min_bad sz c
      obtain ⟨i,k,ik,q⟩ := ih _ (toL _ mb) f fun n w hw => ⟨(hf n w (hw.mono (by omega))).1,fun c a ha hc => by
        have hw' := hw.mono (Nat.le_succ b)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h|rfl
        · exact .inl ((hf n w hw').2 c a ha h)
        · have hr := hw'.trans (.step ha le_rfl (.refl _))
          refine .inr ⟨rfl,Dm.sub (hf n) hr,n,(S.lt _ _ _ ha).trans_le (hw'.size S),fun i => ?_⟩
          rintro ⟨w,p,q⟩
          exact ⟨w,hr.trans p,q⟩⟩
      exact bad i k ik ⟨_,.refl _,q⟩
    refine (ih _ (toL _ wb)).mono fun T hT w hw => ⟨(hT w (hw.mono (by omega))).1,fun c a ha hc => ?_⟩
    have hw' := hw.mono (Nat.le_succ b)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h|rfl
    · exact .inl ((hT w hw').2 c a ha h)
    · exact .inr ⟨rfl,Dm.sub hT (hw'.trans (.step ha le_rfl (.refl _)))⟩
end

/-- **Trees of good shapes with finite labels are well-quasi-ordered.** -/
theorem nest {e : Code} (he : Good e) : ∀ {R : Type} {rR : R → R → Prop} {P : Set R}, WqOn rR P → Nst e rR P := by
  induction he with
  | mk e ge ihe =>
  intro R rR P wP
  have bar := wP.bar
  induction bar with
  | mk P _ ihP =>
  intro A node sz le S
  have hR : ∀ r ∈ P, Nst e rR (P ∩ {s | ¬ rR r s}) := fun r hr => ihP r hr (wP.mono fun _ h => h.1)
  have av : ∀ X b, ∀ Low, LowW e rR node le Low → WqOn le (Dm e node le b X Low) := by
    intro X b Low hL
    obtain ⟨M,hM⟩ := lab_ex S _ X (Nat.lt_succ_self _)
    have hM' : Lab e node (max b M) X := fun w hw l c hc => (hM w hw l c hc).trans (le_max_right _ _)
    exact avoid_down S (fun Low hL => avoid_top S wP (fun Y rY K hY R' r' h' => ihe _ K Y rY hY h'.on) hR hL _ X (Nat.lt_succ_self _) hM') (max b M-b) b (by omega) Low hL
  have pr : ∀ n, ∀ f : ℕ → ℕ × A, (f 0).1 = n → (∀ i, n ≤ (f i).1) → ∃ i k, i < k ∧ IR e rR node le (.inr (f i)) (.inr (f k)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f f0 fn
    by_contra! c
    have hL : LowW e rR node le {p | p.1 < n} := by
      intro g hg
      obtain ⟨u,um,hu⟩ := (wq_nat.on (P:=Set.univ)).hom (fun k => (g k).1) fun _ => trivial
      obtain ⟨i,k,ik,q⟩ := ih _ (hg (u 0)) (fun k => g (u k)) rfl fun k => by
        rcases Nat.eq_zero_or_pos k with rfl|h
        · exact le_rfl
        · exact hu 0 k h
      exact ⟨_,_,um ik,q⟩
    have hD : ∀ k, f (k+1) ∈ {p : ℕ × A | p.1 ∈ Set.univ ∧ p.2 ∈ Dm e node le n (f 0).2 {p | p.1 < n}} := fun k => ⟨trivial,fun w hw => ⟨fun h => by
      have := hw.ir (rR:=rR) h _ (fn (k+1))
      rw [← f0] at this
      exact c 0 (k+1) (by omega) this,fun c a _ hc => hc⟩⟩
    obtain ⟨i,k,ik,q⟩ := (wq_nat.on (P:=Set.univ)).prod (av (f 0).2 n _ hL) (fun k => f (k+1)) hD
    exact c (i+1) (k+1) (by omega) (.edge q.1 q.2)
  have pw : LowW e rR node le Set.univ := by
    intro g _
    obtain ⟨u,um,hu⟩ := (wq_nat.on (P:=Set.univ)).hom (fun k => (g k).1) fun _ => trivial
    obtain ⟨i,k,ik,q⟩ := pr _ (fun k => g (u k)) rfl fun k => by
      rcases Nat.eq_zero_or_pos k with rfl|h
      · exact le_rfl
      · exact hu 0 k h
    exact ⟨_,_,um ik,q⟩
  let Z := {z : Item A R // ∀ r, z = .inl r → r ∈ P}
  have wZ : Wq (fun y y' : Z => IR e rR node le y.1 y'.1) := by
    have h1 : WqOn (IR e rR node le) {z | ∃ r ∈ P, z = .inl r} := by
      intro f hf
      choose r hr hq using hf
      obtain ⟨i,k,ik,q⟩ := wP r hr
      exact ⟨i,k,ik,by rw [hq,hq]; exact .leaf q⟩
    have h2 : WqOn (IR e rR node le) {z | ∃ p, z = .inr p} := by
      intro f hf
      choose r hq using hf
      obtain ⟨i,k,ik,q⟩ := pw r fun _ => trivial
      exact ⟨i,k,ik,by rw [hq,hq]; exact q⟩
    intro f
    refine (h1.union h2) (fun n => (f n).1) fun n => ?_
    rcases h : (f n).1 with r|p
    · exact .inl ⟨r,(f n).2 r h,rfl⟩
    · exact .inr ⟨p,rfl⟩
  have key : ∀ a, ∃ G : Ob e Z, mp Subtype.val e G = node a ∧ ∀ x ∈ its e G, True := fun a =>
    ob_lift Subtype.val (fun _ => True) e (node a) fun z hz => ⟨⟨z,fun r h => S.leaf a r (h ▸ hz)⟩,rfl,trivial⟩
  choose nd hn _ using key
  intro f
  obtain ⟨i,k,ik,q⟩ := good_wq (.mk e ge) wZ fun n => nd (f n)
  refine ⟨i,k,ik,S.up _ _ ?_⟩
  rw [← hn,← hn]
  exact rel_mp e _ _ (fun _ _ _ _ q => q) q
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.nest
