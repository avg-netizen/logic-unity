import LogicUnity.CrossRepo.RoadNamesInfo
/-!
# Translations: two common entries suffice

* **`names_of_two`**: a program that finds the name at a limit from the names of the entries at two fixed places gives a program for all names. (With the recursion theorem; the method works for any computed finite number of entries.)
* `two_entries`: for strict sequences with the Bachmann property, two limits that share two different entries are equal.
* **`translate_of_two`**: S and T are systems, T with one element for each rank, strict sequences and the Bachmann property. At each limit the sequence of S consists of entries of the sequence of T at the same rank, at unknown places. Then a program finds for each element of S the element of T of the same rank. No comparison is needed. So the two systems need not have the same sequences: two correct entries with known places in S are enough.
* **`translate_iff`**: the exact condition. If T also has a program for comparison and S has any strict sequences, then a translation from S to T exists exactly if a program finds for each limit x of S two places p, q such that, with λ the limit of T of the same rank, λ[0] < x[p] ≤ λ[j] ≤ x[q] for some j. So a translation is the same thing as a program that says how far to look.
-/
namespace LogicUnity.CrossRepo.RoadTranslateTwo
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open LogicUnity.CrossRepo.RoadNamesInfo
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {α β ι : Type} [Primcodable α] [Primcodable β] [Primcodable ι] {S : Calls α} {T : Calls β} {N : ι → O → Prop} {B : O}

/-- What program c says about y. -/
def ask (c : Code) (y : α) : Part ι := (c.eval (Encodable.encode y)).bind fun n => (Encodable.decode (α := ι) n : Part ι)
theorem ask_comp : Partrec₂ (ask : Code → α → Part ι) :=
  (Code.eval_part.comp .fst (Computable.encode.comp .snd)).bind (Computable.ofOption (Computable.decode.comp .snd)).to₂

/-- **Names from the names of two entries.** -/
theorem names_of_two {P : α →. ℕ × ℕ} (cP : Partrec P) {F : α × ι × ι →. ι} (cF : Partrec F) {o : ι} (ho : N o 0) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1))
    (st : ∀ x r, S.kind x = .limit → S.Rank x r → r < B → ∃ w ∈ P x, ∀ a b i j, S.Rank (S.next x w.1) a → S.Rank (S.next x w.2) b → N i a → N j b → ∃ k ∈ F (x,i,j), N k r) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x r, S.Rank x r → r < B → ∃ i ∈ f x, N i r := by
  let body : Code × α →. ι := fun w =>
    cond (decide (S.kind w.2 = .zero)) (Part.some o) (cond (decide (S.kind w.2 = .limit))
      ((P w.2).bind fun v => (ask w.1 (S.next w.2 v.1) : Part ι).bind fun i => (ask w.1 (S.next w.2 v.2) : Part ι).bind fun j => F (w.2,i,j))
      ((ask w.1 (S.next w.2 0) : Part ι).map fun i => cond (decide (S.kind w.2 = .successor)) (s i) i))
  have dec (c : Case) : Computable fun w : Code × α => decide (S.kind w.2 = c) :=
    (Primrec.eq.comp Primrec.id (Primrec.const c)).decide.to_comp.comp (S.kind_comp.comp .snd)
  have nx (n : ℕ) : Computable fun w : Code × α => S.next w.2 n := S.next_comp.comp .snd (.const n)
  have as (n : ℕ) : Partrec fun w : Code × α => (ask w.1 (S.next w.2 n) : Part ι) := ask_comp.comp .fst (nx n)
  have cb : Partrec body := by
    refine Partrec.cond (dec _) (Computable.const o).partrec (Partrec.cond (dec _) ?_ ?_)
    · refine (cP.comp .snd).bind ?_
      refine Partrec.bind (f := fun u : (Code × α) × (ℕ × ℕ) => (ask u.1.1 (S.next u.1.2 u.2.1) : Part ι)) (ask_comp.comp (Computable.fst.comp .fst) (S.next_comp.comp (Computable.snd.comp .fst) (Computable.fst.comp .snd))) ?_
      refine Partrec.bind (f := fun u : ((Code × α) × (ℕ × ℕ)) × ι => (ask u.1.1.1 (S.next u.1.1.2 u.1.2.2) : Part ι))
        (ask_comp.comp (Computable.fst.comp (Computable.fst.comp .fst)) (S.next_comp.comp (Computable.snd.comp (Computable.fst.comp .fst)) (Computable.snd.comp (Computable.snd.comp .fst)))) ?_
      exact cF.comp ((Computable.snd.comp (Computable.fst.comp (Computable.fst.comp .fst))).pair ((Computable.snd.comp .fst).pair .snd))
    · exact (as 0).map (Computable.cond ((dec _).comp .fst) (cs.comp .snd) .snd).to₂
  have cG : Partrec₂ fun (c : Code) (n : ℕ) => ((Encodable.decode (α := α) n : Part α).bind fun x => (body (c,x)).map Encodable.encode : Part ℕ) := by
    refine Partrec.bind (Computable.ofOption (Computable.decode.comp .snd)) ?_
    exact (cb.comp ((Computable.fst.comp .fst).pair .snd)).map (Computable.encode.comp .snd).to₂
  obtain ⟨c,hc⟩ := Code.fixed_point₂ cG
  have e (x : α) : (ask c x : Part ι) = body (c,x) := by
    unfold ask
    rw [hc]
    simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
    refine Part.ext fun i => ?_
    simp only [Part.mem_bind_iff,Part.mem_map_iff]
    constructor
    · rintro ⟨n,⟨j,m,rfl⟩,h⟩
      simp only [Encodable.encodek,Part.coe_some,Part.mem_some_iff] at h
      exact h ▸ m
    · intro m; exact ⟨_,⟨i,m,rfl⟩,by simp⟩
  refine ⟨fun x => ask c x,ask_comp.comp (.const c) .id,fun x r h => ?_⟩
  induction h with
  | zero k => intro _; exact ⟨o,by show _ ∈ (ask c _ : Part ι); rw [e]; simp [body,k],ho⟩
  | del k _ ih => intro l; obtain ⟨i,m,n⟩ := ih l; exact ⟨i,by show _ ∈ (ask c _ : Part ι); rw [e]; simpa [body,k] using m,n⟩
  | trans k _ ih => intro l; obtain ⟨i,m,n⟩ := ih l; exact ⟨i,by show _ ∈ (ask c _ : Part ι); rw [e]; simpa [body,k] using m,n⟩
  | succ k _ ih =>
    intro l; obtain ⟨i,m,n⟩ := ih ((lt_add_one _).trans l)
    exact ⟨s i,by show _ ∈ (ask c _ : Part ι); rw [e]; simp only [body,k]; simpa using ⟨i,m,rfl⟩,hs _ _ n⟩
  | lim f k h ih =>
    intro l
    obtain ⟨⟨p,q⟩,mp,st⟩ := st _ _ k (.lim f k h) l
    obtain ⟨i,m,n⟩ := ih p ((Ordinal.le_iSup f p).trans_lt l)
    obtain ⟨j,m',n'⟩ := ih q ((Ordinal.le_iSup f q).trans_lt l)
    obtain ⟨t,mt,nt⟩ := st _ _ _ _ (h p) (h q) n n'
    refine ⟨t,?_,nt⟩
    show _ ∈ (ask c _ : Part ι)
    rw [e]; simp only [body,k]
    simpa using ⟨p,q,mp,i,m,j,m',mt⟩

/-- **Two common entries determine the limit**: strict sequences f and g with the Bachmann property. -/
theorem two_entries {f g : ℕ → O} (hf : StrictMono f) (hg : StrictMono g)
    (b1 : ∀ n, g n < ⨆ m, f m → ⨆ m, f m ≤ g (n+1) → g n ≤ f 0) (b2 : ∀ n, f n < ⨆ m, g m → ⨆ m, g m ≤ f (n+1) → f n ≤ g 0)
    {i j i' j' : ℕ} (hi : f i = g i') (hj : f j = g j') (d : f i ≠ f j) : ⨆ m, f m = ⨆ m, g m := by
  classical
  have key {f g : ℕ → O} (hf : StrictMono f) (hg : StrictMono g) (b1 : ∀ n, g n < ⨆ m, f m → ⨆ m, f m ≤ g (n+1) → g n ≤ f 0)
      {i j i' j' : ℕ} (hi : f i = g i') (hj : f j = g j') (d : f i ≠ f j) : ¬ ⨆ m, f m < ⨆ m, g m := by
    intro l
    have ex : ∃ n, ⨆ m, f m ≤ g n := by obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n,h.le⟩
    have up (k : ℕ) : f k < ⨆ m, f m := (hf (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup f _)
    have at' {k k' : ℕ} (h : f k = g k') (n : ℕ) (hn : ⨆ m, f m ≤ g n) : k' < n := by
      by_contra q
      exact absurd (up k) (not_lt.mpr (h ▸ hn.trans (hg.monotone (not_lt.mp q))))
    have sp := Nat.find_spec ex
    cases hn : Nat.find ex with
    | zero => rw [hn] at sp; exact absurd (at' hi _ sp) (Nat.not_lt_zero _)
    | succ n =>
      rw [hn] at sp
      have lo : g n < ⨆ m, f m := not_le.mp (Nat.find_min ex (by omega))
      have b := b1 n lo sp
      have eq {k k' : ℕ} (h : f k = g k') : k' = n := by
        have a := at' h _ sp
        have : g n ≤ g k' := b.trans ((hf.monotone (Nat.zero_le k)).trans h.le)
        have := hg.le_iff_le.mp this
        omega
      exact d (by rw [hi,hj,eq hi,eq hj])
  exact le_antisymm (not_lt.mp (key hg hf b2 hi.symm hj.symm (by rwa [← hi,← hj]))) (not_lt.mp (key hf hg b1 hi hj d))

/-- The Bachmann property: a limit between two neighbouring entries of a sequence has its whole sequence from the lower one on. -/
def Bachmann (T : Calls β) : Prop := ∀ y z (f g : ℕ → O), T.kind y = .limit → T.kind z = .limit → (∀ m, T.Rank (T.next y m) (f m)) → (∀ m, T.Rank (T.next z m) (g m)) →
  ∀ n, g n < ⨆ m, f m → ⨆ m, f m ≤ g (n+1) → g n ≤ f 0

theorem parts {y : β} {r : O} (h : T.Rank y r) (k : T.kind y = .limit) : ∃ f : ℕ → O, (∀ m, T.Rank (T.next y m) (f m)) ∧ r = ⨆ m, f m := by
  cases h with
  | lim f _ h => exact ⟨f,h,rfl⟩
  | zero c => rw [k] at c; cases c
  | del c _ => rw [k] at c; cases c
  | succ c _ => rw [k] at c; cases c
  | trans c _ => rw [k] at c; cases c

/-- **Two correct entries suffice.** -/
theorem translate_of_two (p q : ℕ) (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z) (tot : ∀ y, ∃ a, T.Rank y a) (str : T.Strict) (bach : Bachmann T)
    {o : β} (ho : T.Rank o 0) {s : β → β} (cs : Computable s) (hs : ∀ y a, T.Rank y a → T.Rank (s y) (a+1))
    (com : ∀ x r a b, S.kind x = .limit → S.Rank x r → r < B → S.Rank (S.next x p) a → S.Rank (S.next x q) b →
      a ≠ b ∧ ∃ y i j, T.kind y = .limit ∧ T.Rank y r ∧ T.Rank (T.next y i) a ∧ T.Rank (T.next y j) b) :
    ∃ f : α →. β, Partrec f ∧ ∀ x r, S.Rank x r → r < B → ∃ y ∈ f x, T.Rank y r := by
  let P : (β × β) × (β × ℕ × ℕ) → Prop := fun w => T.kind w.2.1 = .limit ∧ Encodable.encode (T.next w.2.1 w.2.2.1) = Encodable.encode w.1.1 ∧ Encodable.encode (T.next w.2.1 w.2.2.2) = Encodable.encode w.1.2
  have c : ComputablePred P := by
    have y : Computable fun w : (β × β) × (β × ℕ × ℕ) => w.2.1 := Computable.fst.comp .snd
    have a : Computable fun w : (β × β) × (β × ℕ × ℕ) => decide (T.kind w.2.1 = .limit) :=
      (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp y)
    have b : Computable fun w : (β × β) × (β × ℕ × ℕ) => decide (Encodable.encode (T.next w.2.1 w.2.2.1) = Encodable.encode w.1.1) :=
      Primrec.eq.decide.to_comp.comp (Computable.encode.comp (T.next_comp.comp y (Computable.fst.comp (Computable.snd.comp .snd)))) (Computable.encode.comp (Computable.fst.comp .fst))
    have d : Computable fun w : (β × β) × (β × ℕ × ℕ) => decide (Encodable.encode (T.next w.2.1 w.2.2.2) = Encodable.encode w.1.2) :=
      Primrec.eq.decide.to_comp.comp (Computable.encode.comp (T.next_comp.comp y (Computable.snd.comp (Computable.snd.comp .snd)))) (Computable.encode.comp (Computable.snd.comp .fst))
    exact ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp a (Primrec.and.to_comp.comp b d),by funext w; simp [P]⟩
  obtain ⟨g,cg,h⟩ := search c.to_re
  refine names_of_two (S := S) (N := T.Rank) (B := B) (P := fun _ => Part.some (p,q)) (Computable.const (p,q)).partrec (F := fun w => (g w.2).map Prod.fst) ((cg.comp .snd).map (Computable.fst.comp .snd).to₂) ho cs hs ?_
  intro x r l hr hB
  refine ⟨_,Part.mem_some _,?_⟩
  intro a b u v ha hb hu hv
  obtain ⟨d,y,i,j,ly,hy,yi,yj⟩ := com x r a b l hr hB ha hb
  obtain ⟨w,m⟩ := Part.dom_iff_mem.mp ((h (u,v)).2 ⟨(y,i,j),ly,by rw [one _ _ _ yi hu],by rw [one _ _ _ yj hv]⟩)
  obtain ⟨lz,e1,e2⟩ := (h (u,v)).1 w m
  have e1 := Encodable.encode_injective e1; have e2 := Encodable.encode_injective e2
  obtain ⟨z,i',j'⟩ := w
  refine ⟨z,Part.mem_map _ m,?_⟩
  simp only at lz e1 e2
  obtain ⟨r',hz⟩ := tot z
  obtain ⟨f,hf,rfl⟩ := parts hy ly
  obtain ⟨g',hg,rfl⟩ := parts hz lz
  have := two_entries (str y f ly hf) (str z g' lz hg) (bach y z f g' ly lz hf hg) (bach z y g' f lz ly hg hf) (i := i) (j := j) (i' := i') (j' := j')
    ((hf i).unique (by rw [one _ _ _ yi hu,← e1]; exact hg i')) ((hf j).unique (by rw [one _ _ _ yj hv,← e2]; exact hg j'))
    (by rw [(hf i).unique yi,(hf j).unique yj]; exact d)
  rw [this]; exact hz

/-! ## The exact condition -/

/-- From entry p of S on one is above the first entry of the sequence of T, and between entries p and q of S there is one of T. -/
def Spans (S : Calls α) (T : Calls β) (x : α) (p q : ℕ) : Prop := ∀ r a b y, S.Rank x r → S.Rank (S.next x p) a → S.Rank (S.next x q) b → T.kind y = .limit → T.Rank y r →
  (∃ c < a, T.Rank (T.next y 0) c) ∧ ∃ j d, T.Rank (T.next y j) d ∧ a ≤ d ∧ d ≤ b

/-- **Such a pair of entries determines the limit.** -/
theorem spans_unique {f g : ℕ → O} (hf : StrictMono f) (hg : StrictMono g)
    (b1 : ∀ n, g n < ⨆ m, f m → ⨆ m, f m ≤ g (n+1) → g n ≤ f 0) (b2 : ∀ n, f n < ⨆ m, g m → ⨆ m, g m ≤ f (n+1) → f n ≤ g 0)
    {a b : O} {i j : ℕ} (f0 : f 0 < a) (g0 : g 0 < a) (fa : a ≤ f i) (fb : f i ≤ b) (ga : a ≤ g j) (gb : g j ≤ b)
    (lf : b < ⨆ m, f m) (lg : b < ⨆ m, g m) : ⨆ m, f m = ⨆ m, g m := by
  classical
  have key {f g : ℕ → O} (hg : StrictMono g) (b1 : ∀ n, g n < ⨆ m, f m → ⨆ m, f m ≤ g (n+1) → g n ≤ f 0)
      {j : ℕ} (f0 : f 0 < a) (ga : a ≤ g j) (gb : g j ≤ b) (lf : b < ⨆ m, f m) : ¬ ⨆ m, f m < ⨆ m, g m := by
    intro l
    have ex : ∃ n, ⨆ m, f m ≤ g n := by obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n,h.le⟩
    have sp := Nat.find_spec ex
    have lt : j < Nat.find ex := hg.lt_iff_lt.mp ((gb.trans_lt lf).trans_le sp)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))
    rw [hn] at sp lt
    have b := b1 n (not_le.mp (Nat.find_min ex (by omega))) sp
    exact absurd (ga.trans ((hg.monotone (Nat.le_of_lt_succ lt)).trans b)) (not_le.mpr f0)
  exact le_antisymm (not_lt.mp (key hf b2 g0 fa fb lg)) (not_lt.mp (key hg b1 f0 ga gb lf))

/-- **A translation is the same as a program for how far to look.** S has strictly increasing sequences. T has one element for each rank below B (and possibly more), a program for comparison, strict sequences, the Bachmann property. Then S is translatable into T below B exactly if a program finds for each limit x two places that span. -/
theorem translate_iff (strS : S.Strict) (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z) (tot : ∀ y, ∃ a, T.Rank y a) (str : T.Strict) (bach : Bachmann T)
    {l : β → β → Bool} (cl : Computable₂ l) (hl : ∀ y z a b, T.Rank y a → T.Rank z b → (l y z = true ↔ a < b))
    (all : ∀ r < B, Order.IsSuccLimit r → ∃ y, T.kind y = .limit ∧ T.Rank y r)
    {o : β} (ho : T.Rank o 0) {s : β → β} (cs : Computable s) (hs : ∀ y a, T.Rank y a → T.Rank (s y) (a+1)) :
    (∃ f : α →. β, Partrec f ∧ ∀ x r, S.Rank x r → r < B → ∃ y ∈ f x, T.Rank y r) ↔
    ∃ P : α →. ℕ × ℕ, Partrec P ∧ ∀ x r, S.kind x = .limit → S.Rank x r → r < B → ∃ w ∈ P x, Spans S T x w.1 w.2 := by
  have cn (n : ℕ) : Computable fun y => T.next y n := T.next_comp.comp .id (.const n)
  -- limits of S
  have lim {x r} (k : S.kind x = .limit) (h : S.Rank x r) : ∃ f : ℕ → O, (∀ m, S.Rank (S.next x m) (f m)) ∧ StrictMono f ∧ r = (⨆ m, f m) ∧ (∀ m, f m < r) ∧ Order.IsSuccLimit r := by
    obtain ⟨f,hf,rfl⟩ := parts h k
    have m := strS x f k hf
    have u (n : ℕ) : f n < ⨆ m, f m := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f _)
    refine ⟨f,hf,m,rfl,u,⟨fun h => ?_,fun a h => ?_⟩⟩
    · exact absurd (h (u 0).le) (not_le.mpr (u 0))
    · obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp h.lt
      exact h.2 hn (u n)
  constructor
  · rintro ⟨f,cf,hf⟩
    -- first place, place in T, second place
    let A : α × β →. ℕ := fun w => Nat.rfind fun p => (f (S.next w.1 p)).map fun u => l (T.next w.2 0) u
    let J : β × β →. ℕ := fun w => Nat.rfind fun j => Part.some (!l (T.next w.1 j) w.2)
    let Q : α × β →. ℕ := fun w => Nat.rfind fun q => (f (S.next w.1 q)).map fun u => !l u w.2
    have fx : Partrec fun w : (α × β) × ℕ => f (S.next w.1.1 w.2) := cf.comp (S.next_comp.comp (Computable.fst.comp .fst) .snd)
    have cA : Partrec A := Partrec.rfind (fx.map (cl.comp ((cn 0).comp (Computable.snd.comp (Computable.fst.comp .fst))) .snd).to₂).to₂
    have cJ : Partrec J := Partrec.rfind (Computable.partrec (Primrec.not.to_comp.comp (cl.comp (T.next_comp.comp (Computable.fst.comp .fst) .snd) (Computable.snd.comp .fst)))).to₂
    have cQ : Partrec Q := Partrec.rfind (fx.map (Primrec.not.to_comp.comp (cl.comp .snd (Computable.snd.comp (Computable.fst.comp .fst)))).to₂).to₂
    let P : α →. ℕ × ℕ := fun x => (f x).bind fun y => (A (x,y)).bind fun p => (f (S.next x p)).bind fun u => (J (y,u)).bind fun j => (Q (x,T.next y j)).map fun q => (p,q)
    have cP : Partrec P := by
      refine cf.bind ?_
      refine Partrec.bind (f := fun w : α × β => A w) cA ?_
      refine Partrec.bind (f := fun w : (α × β) × ℕ => f (S.next w.1.1 w.2)) fx ?_
      refine Partrec.bind (f := fun w : ((α × β) × ℕ) × β => J (w.1.1.2,w.2)) (cJ.comp ((Computable.snd.comp (Computable.fst.comp .fst)).pair .snd)) ?_
      refine Partrec.map (f := fun w : (((α × β) × ℕ) × β) × ℕ => Q (w.1.1.1.1,T.next w.1.1.1.2 w.2)) (cQ.comp ?_) ?_
      · have t : Computable fun w : (((α × β) × ℕ) × β) × ℕ => w.1.1.1 := Computable.fst.comp (Computable.fst.comp .fst)
        exact (Computable.fst.comp t).pair (T.next_comp.comp (Computable.snd.comp t) .snd)
      · exact ((Computable.snd.comp (Computable.fst.comp (Computable.fst.comp .fst))).pair .snd).to₂
    refine ⟨P,cP,fun x r k h hB => ?_⟩
    obtain ⟨F,hF,mF,eF,uF,rl⟩ := lim k h
    obtain ⟨z,lz,hz⟩ := all r hB rl
    obtain ⟨y,my,hy⟩ := hf x r h hB
    obtain rfl := one _ _ _ hz hy
    obtain ⟨G,hG,eG⟩ := parts hz lz
    have mG := str z G lz hG
    have uG (n : ℕ) : G n < r := eG ▸ (mG (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup G _)
    -- translated entries
    choose t ht rt using fun p => hf _ _ (hF p) ((uF p).trans hB)
    have run {v : ℕ → Bool} {K : ℕ →. Bool} (hK : ∀ n, v n ∈ K n) (ex : ∃ n, v n = true) : ∃ n ∈ Nat.rfind K, v n = true := by
      have d : (Nat.rfind K).Dom := Nat.rfind_dom.mpr (by obtain ⟨n,h⟩ := ex; exact ⟨n,h ▸ hK n,fun _ => Part.dom_iff_mem.mpr ⟨_,hK _⟩⟩)
      obtain ⟨n,m⟩ := Part.dom_iff_mem.mp d
      exact ⟨n,m,(Part.mem_unique (hK n) (Nat.rfind_spec m))⟩
    obtain ⟨p,mp,ep⟩ := run (K := fun p => (f (S.next x p)).map fun u => l (T.next z 0) u) (v := fun p => l (T.next z 0) (t p)) (fun p => Part.mem_map _ (ht p)) (by
      obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp (eF ▸ uG 0)
      exact ⟨n,(hl _ _ _ _ (hG 0) (rt n)).mpr h⟩)
    obtain ⟨j,mj,ej⟩ := run (K := fun j => Part.some (!l (T.next z j) (t p))) (v := fun j => !l (T.next z j) (t p)) (fun _ => Part.mem_some _) (by
      obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp (eG ▸ uF p)
      exact ⟨n,Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun e => absurd ((hl _ _ _ _ (hG n) (rt p)).mp e) h.not_gt⟩)
    obtain ⟨q,mq,eq⟩ := run (K := fun q => (f (S.next x q)).map fun u => !l u (T.next z j)) (v := fun q => !l (t q) (T.next z j)) (fun q => Part.mem_map _ (ht q)) (by
      obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp (eF ▸ uG j)
      exact ⟨n,Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun e => absurd ((hl _ _ _ _ (rt n) (hG j)).mp e) h.not_gt⟩)
    refine ⟨(p,q),Part.mem_bind my (Part.mem_bind mp (Part.mem_bind (ht p) (Part.mem_bind mj (Part.mem_map _ mq)))),?_⟩
    intro r' a b y' h' ha hb ly' hy'
    obtain rfl := h'.unique h
    obtain rfl := one _ _ _ hy' hz
    obtain rfl := ha.unique (hF p); obtain rfl := hb.unique (hF q)
    refine ⟨⟨_,(hl _ _ _ _ (hG 0) (rt p)).mp ep,hG 0⟩,j,G j,hG j,?_,?_⟩
    · exact not_lt.mp fun e => by simp [(hl _ _ _ _ (hG j) (rt p)).mpr e] at ej
    · exact not_lt.mp fun e => by simp [(hl _ _ _ _ (rt q) (hG j)).mpr e] at eq
  · rintro ⟨P,cP,hP⟩
    let W : (β × β) × (β × ℕ) → Prop := fun w => T.kind w.2.1 = .limit ∧ l (T.next w.2.1 0) w.1.1 = true ∧ l (T.next w.2.1 w.2.2) w.1.1 = false ∧ l w.1.2 (T.next w.2.1 w.2.2) = false ∧ l w.1.2 w.2.1 = true
    have c : ComputablePred W := by
      have y : Computable fun w : (β × β) × (β × ℕ) => w.2.1 := Computable.fst.comp .snd
      have u : Computable fun w : (β × β) × (β × ℕ) => w.1.1 := Computable.fst.comp .fst
      have v : Computable fun w : (β × β) × (β × ℕ) => w.1.2 := Computable.snd.comp .fst
      have yj : Computable fun w : (β × β) × (β × ℕ) => T.next w.2.1 w.2.2 := T.next_comp.comp y (Computable.snd.comp .snd)
      have a : Computable fun w : (β × β) × (β × ℕ) => decide (T.kind w.2.1 = .limit) :=
        (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp y)
      exact ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp a (Primrec.and.to_comp.comp (cl.comp ((cn 0).comp y) u)
        (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (cl.comp yj u)) (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (cl.comp v yj)) (cl.comp v y)))),by funext w; simp [W]⟩
    obtain ⟨g,cg,h⟩ := search c.to_re
    refine names_of_two (S := S) (N := T.Rank) (B := B) cP (F := fun w => (g w.2).map Prod.fst) ((cg.comp .snd).map (Computable.fst.comp .snd).to₂) ho cs hs ?_
    intro x r k hr hB
    obtain ⟨w,mw,sp⟩ := hP x r k hr hB
    refine ⟨w,mw,?_⟩
    intro a b u v ha hb hu hv
    obtain ⟨F,hF,mF,eF,uF,rl⟩ := lim k hr
    obtain ⟨y,ly,hy⟩ := all r hB rl
    obtain ⟨⟨c0,hc,h0⟩,j,d,hj,ad,db⟩ := sp r a b y hr ha hb ly hy
    have br : b < r := by obtain rfl := hb.unique (hF w.2); exact uF _
    obtain ⟨⟨z,i⟩,m⟩ := Part.dom_iff_mem.mp ((h (u,v)).2 ⟨(y,j),ly,(hl _ _ _ _ h0 hu).mpr hc,
      Bool.eq_false_iff.mpr fun e => absurd ((hl _ _ _ _ hj hu).mp e) ad.not_gt,Bool.eq_false_iff.mpr fun e => absurd ((hl _ _ _ _ hv hj).mp e) db.not_gt,(hl _ _ _ _ hv hy).mpr br⟩)
    obtain ⟨lz,e1,e2,e3,e4⟩ := (h (u,v)).1 _ m
    refine ⟨z,Part.mem_map _ m,?_⟩
    simp only at lz e1 e2 e3 e4
    obtain ⟨r',hz⟩ := tot z
    obtain ⟨f,hf,rfl⟩ := parts hy ly
    obtain ⟨g',hg,rfl⟩ := parts hz lz
    have no {y z : β} {a b : O} (hy : T.Rank y a) (hz : T.Rank z b) (e : l y z = false) : b ≤ a := not_lt.mp fun h => by rw [(hl _ _ _ _ hy hz).mpr h] at e; cases e
    have := spans_unique (str y f ly hf) (str z g' lz hg) (bach y z f g' ly lz hf hg) (bach z y g' f lz ly hg hf) (a := a) (b := b) (i := j) (j := i)
      ((hf 0).unique h0 ▸ hc) ((hl _ _ _ _ (hg 0) hu).mp e1) ((hf j).unique hj ▸ ad) ((hf j).unique hj ▸ db) (no (hg i) hu e2) (no hv (hg i) e3) br ((hl _ _ _ _ hv hz).mp e4)
    rw [this]; exact hz

end LogicUnity.CrossRepo.RoadTranslateTwo

#print axioms LogicUnity.CrossRepo.RoadTranslateTwo.translate_iff
#print axioms LogicUnity.CrossRepo.RoadTranslateTwo.translate_of_two
