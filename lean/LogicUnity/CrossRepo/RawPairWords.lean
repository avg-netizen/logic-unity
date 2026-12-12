import LogicUnity.CrossRepo.RawPointerAccessible

/-! Pointer words with a third letter for the four-entry transient row
`(b, a, n, n+1)/1`, the first row that moves a reference. A terminal
pair repeats the suffix from `a` once and redirects every mention of
`b` to `a`; if a copied letter mentions a name strictly between `b` and
`a`, the terminal is deleted instead.

Every good word is accessible. The proof extends concatenation to an
attaching lemma: a tail that avoids the band `(h, c)` over a context may
be placed after another tail with the name `h` redirected to the head of
that tail. The induction runs on the context length and then on `h`.
A redirected exit either has a strictly earlier source or the same
source with a strictly smaller moved name. -/
namespace LogicUnity.CrossRepo.RawPairWords

open LogicUnity.TrackA.Raw

inductive L where
  | root : L
  | ptr (p : ℕ) : L
  | pair (b a : ℕ) : L
deriving DecidableEq

abbrev Word := List L

/-- Names below `h` stay, names in `[h, c)` go to `c`, names from `c` move by `d`. -/
def att (h c d x : ℕ) : ℕ := if x < h then x else if x < c then c else x + d

def ren (f : ℕ→ℕ) : L→L
  | .root => .root
  | .ptr p => .ptr (f p)
  | .pair b a => .pair (f b) (f a)

def names : L→List ℕ
  | .root => []
  | .ptr p => [p]
  | .pair b a => [b,a]

/-- No letter mentions a name strictly between `lo` and `hi`. -/
def Clear (lo hi : ℕ) (w : Word) : Prop := ∀ l∈w,∀ x∈names l,x≤ lo ∨ hi≤ x

instance (lo hi : ℕ) (w : Word) : Decidable (Clear lo hi w) := by
  unfold Clear; infer_instance

def blocks (a : ℕ) (B : Word) : ℕ→Word
  | 0 => []
  | k+1 => blocks a B k++B.map (ren (sh a (B.length*k)))

def step (w : Word) (m : ℕ) : Option Word :=
  match w.getLast? with
  | none => none
  | some .root => if m=0 then some w.dropLast else none
  | some (.ptr p) =>
    some (w.dropLast.take (p-3)++blocks p (w.dropLast.drop (p-3)) (2^(m+1)))
  | some (.pair b a) =>
    if m=0 then
      if Clear b a (w.dropLast.drop (a-3)) then
        some (w.dropLast++(w.dropLast.drop (a-3)).map
          (ren (att b a (w.dropLast.drop (a-3)).length)))
      else some w.dropLast
    else none

def StepR (q p : Word) : Prop := ∃ i,step p i=some q

def GoodL : L→Prop
  | .root => True
  | .ptr p => 3≤ p
  | .pair b a => 3≤ b ∧ b<a

def Good (w : Word) : Prop := ∀ l∈w,GoodL l

/-! ## Basic facts -/

theorem nil_or_snoc (l : Word) : l=[] ∨ ∃ L b,l=L++[b] := by
  rcases List.eq_nil_or_concat l with h|⟨L,b,h⟩
  · exact .inl h
  · exact .inr ⟨L,b,by simpa using h⟩

theorem step_nil (m : ℕ) : step [] m=none := rfl

theorem step_root (w : Word) (m : ℕ) :
    step (w++[.root]) m=if m=0 then some w else none := by
  simp [step]

theorem step_ptr (w : Word) (p m : ℕ) :
    step (w++[.ptr p]) m=some (w.take (p-3)++blocks p (w.drop (p-3)) (2^(m+1))) := by
  simp [step]

theorem step_pair (w : Word) (b a m : ℕ) :
    step (w++[.pair b a]) m=
      if m=0 then
        if Clear b a (w.drop (a-3)) then
          some (w++(w.drop (a-3)).map (ren (att b a (w.drop (a-3)).length)))
        else some w
      else none := by
  simp [step]

theorem blocks_len (a : ℕ) (B : Word) (k : ℕ) : (blocks a B k).length=B.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks,List.length_append,List.length_map,ih,Nat.mul_succ]

theorem blocks_nil (a k : ℕ) : blocks a [] k=[] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks,ih]

theorem ren_id_of {f : ℕ→ℕ} (hf : ∀ x,f x=x) (l : L) : ren f l=l := by
  cases l <;> simp [ren,hf]

theorem sh_zero (a x : ℕ) : sh a 0 x=x := by
  unfold sh; split_ifs <;> rfl

theorem blocks_head (a : ℕ) (B : Word) (k : ℕ) : ∃ T,blocks a B (k+1)=B++T := by
  induction k with
  | zero =>
    refine ⟨[],?_⟩
    have id : B.map (ren (sh a (B.length*0)))=B := by
      rw [Nat.mul_zero]
      exact (List.map_congr_left (fun l _=>ren_id_of (sh_zero a) l)).trans (List.map_id B)
    rw [blocks,blocks,id,List.nil_append,List.append_nil]
  | succ k ih =>
    obtain ⟨T,e⟩ := ih
    exact ⟨T++B.map (ren (sh a (B.length*(k+1)))),by rw [blocks,e,List.append_assoc]⟩

theorem blocks_one (a : ℕ) (B : Word) : blocks a B 1=B := by
  have id : B.map (ren (sh a (B.length*0)))=B := by
    rw [Nat.mul_zero]
    exact (List.map_congr_left (fun l _=>ren_id_of (sh_zero a) l)).trans (List.map_id B)
  rw [blocks,blocks,id,List.nil_append]

/-- Every call on a nonempty word keeps everything except the terminal slot. -/
theorem step_extends (w : Word) (l : L) : ∃ T,step (w++[l]) 0=some (w++T) := by
  cases l with
  | root => exact ⟨[],by rw [step_root,if_pos rfl,List.append_nil]⟩
  | ptr p =>
    obtain ⟨T,e⟩ := blocks_head p (w.drop (p-3)) 1
    refine ⟨T,?_⟩
    rw [step_ptr,show 2^(0+1)=1+1 by norm_num,e,←List.append_assoc,List.take_append_drop]
  | pair b a =>
    rw [step_pair,if_pos rfl]
    by_cases c : Clear b a (w.drop (a-3))
    · exact ⟨_,by rw [if_pos c]⟩
    · exact ⟨[],by rw [if_neg c,List.append_nil]⟩

theorem acc_prefix {x : Word} (h : Acc StepR x) : ∀ w T,x=w++T→Acc StepR w := by
  induction h with
  | intro x hx ih =>
    intro w T e
    rcases nil_or_snoc T with rfl|⟨T₀,p,rfl⟩
    · rw [List.append_nil] at e
      exact e ▸ Acc.intro x hx
    · obtain ⟨T',hs⟩ := step_extends (w++T₀) p
      have move : StepR ((w++T₀)++T') x := ⟨0,by rw [e,←List.append_assoc]; exact hs⟩
      exact ih _ move w (T₀++T') (by simp)

theorem names_ren (f : ℕ→ℕ) (l : L) : names (ren f l)=(names l).map f := by
  cases l <;> rfl

theorem ren_congr {f g : ℕ→ℕ} {l : L} (h : ∀ x∈names l,f x=g x) : ren f l=ren g l := by
  cases l with
  | root => rfl
  | ptr p => simp only [ren]; rw [h p (by simp [names])]
  | pair b a => simp only [ren]; rw [h b (by simp [names]),h a (by simp [names])]

theorem ren_ren (f g : ℕ→ℕ) (l : L) : ren f (ren g l)=ren (f ∘ g) l := by
  cases l <;> rfl

theorem map_ren_congr {f g : ℕ→ℕ} {B : Word} (h : ∀ l∈B,∀ x∈names l,f x=g x) :
    B.map (ren f)=B.map (ren g) :=
  List.map_congr_left (fun l hl=>ren_congr (h l hl))

theorem clear_append {lo hi : ℕ} {u v : Word} :
    Clear lo hi (u++v) ↔ Clear lo hi u ∧ Clear lo hi v := by
  simp only [Clear,List.mem_append]
  constructor
  · exact fun h=>⟨fun l hl=>h l (.inl hl),fun l hl=>h l (.inr hl)⟩
  · rintro ⟨a,b⟩ l (hl|hl)
    · exact a l hl
    · exact b l hl

theorem clear_map {lo hi : ℕ} {f : ℕ→ℕ} {B : Word}
    (h : ∀ l∈B,∀ x∈names l,f x≤ lo ∨ hi≤ f x) : Clear lo hi (B.map (ren f)) := by
  intro l hl y hy
  obtain ⟨l₀,h₀,rfl⟩ := List.mem_map.mp hl
  rw [names_ren] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h l₀ h₀ x hx

theorem good_append {u v : Word} : Good (u++v) ↔ Good u ∧ Good v := by
  simp only [Good,List.mem_append]
  constructor
  · exact fun h=>⟨fun x hx=>h x (.inl hx),fun x hx=>h x (.inr hx)⟩
  · rintro ⟨a,b⟩ x (hx|hx)
    · exact a x hx
    · exact b x hx

theorem goodL_sh {a d : ℕ} {l : L} (g : GoodL l) : GoodL (ren (sh a d) l) := by
  cases l with
  | root => trivial
  | ptr p => change 3≤ sh a d p; change 3≤ p at g; unfold sh; split_ifs <;> omega
  | pair b c =>
    change 3≤ sh a d b ∧ sh a d b<sh a d c
    change 3≤ b ∧ b<c at g
    unfold sh; split_ifs <;> omega

/-- The attaching map keeps a letter good when the letter avoids the moved band. -/
theorem goodL_att {h c d : ℕ} {l : L} (g : GoodL l) (_hc : h≤ c) (pos : h<c→0<d)
    (cl : ∀ x∈names l,x≤ h ∨ c≤ x) : GoodL (ren (att h c d) l) := by
  cases l with
  | root => trivial
  | ptr p => change 3≤ att h c d p; change 3≤ p at g; unfold att; split_ifs <;> omega
  | pair b a =>
    change 3≤ att h c d b ∧ att h c d b<att h c d a
    change 3≤ b ∧ b<a at g
    have cb := cl b (by simp [names])
    have ca := cl a (by simp [names])
    unfold att; split_ifs <;> omega

theorem good_map_sh {a d : ℕ} {w : Word} (g : Good w) : Good (w.map (ren (sh a d))) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact goodL_sh (g x hx)

theorem good_map_att {h c d : ℕ} {w : Word} (g : Good w) (hc : h≤ c) (pos : h<c→0<d)
    (cl : Clear h c w) : Good (w.map (ren (att h c d))) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact goodL_att (g x hx) hc pos (cl x hx)

theorem good_blocks {a : ℕ} {B : Word} (g : Good B) (k : ℕ) : Good (blocks a B k) := by
  induction k with
  | zero => intro x hx; simp [blocks] at hx
  | succ k ih => exact good_append.mpr ⟨ih,good_map_sh g⟩

theorem good_step {w z : Word} {m : ℕ} (g : Good w) (e : step w m=some z) : Good z := by
  rcases nil_or_snoc w with rfl|⟨w₀,l,rfl⟩
  · simp [step_nil] at e
  · have g0 := (good_append.mp g).1
    have gl : GoodL l := g l (by simp)
    cases l with
    | root =>
      rw [step_root] at e
      split_ifs at e
      cases e
      exact g0
    | ptr p =>
      rw [step_ptr] at e
      cases e
      have parts : Good (w₀.take (p-3)++w₀.drop (p-3)) := by
        rw [List.take_append_drop]; exact g0
      exact good_append.mpr ⟨(good_append.mp parts).1,good_blocks (good_append.mp parts).2 _⟩
    | pair b a =>
      rw [step_pair] at e
      change 3≤ b ∧ b<a at gl
      split_ifs at e with m0 c
      · cases e
        have parts : Good (w₀.take (a-3)++w₀.drop (a-3)) := by
          rw [List.take_append_drop]; exact g0
        by_cases emp : w₀.drop (a-3)=[]
        · rw [emp,List.map_nil,List.append_nil]; exact g0
        · exact good_append.mpr ⟨g0,good_map_att (good_append.mp parts).2 gl.2.le
            (fun _=>List.length_pos_iff.mpr emp) c⟩
      · cases e; exact g0

theorem att_self (c d : ℕ) : att c c d=sh c d := by
  funext x; unfold att sh; split_ifs <;> omega

/-! ## The attaching lemma -/

/-- Over a context of length `n`, a tail that avoids the band `(h, n+3)` can be
attached after another tail, with the name `h` redirected to the head of that tail. -/
def Attach (n h : ℕ) : Prop :=
  ∀ C : Word,C.length=n→∀ U V : Word,h≤ n+3→(h<n+3→U≠[])→
    Good (C++U)→Good (C++V)→Clear h (n+3) V→Acc StepR (C++U)→Acc StepR (C++V)→
    Acc StepR (C++U++V.map (ren (att h (n+3) U.length)))

theorem pure_cat {n : ℕ} (R : Attach n (n+3)) (C : Word) (hC : C.length=n) (U V : Word)
    (gU : Good (C++U)) (gV : Good (C++V)) (aU : Acc StepR (C++U)) (aV : Acc StepR (C++V)) :
    Acc StepR (C++U++V.map (ren (sh (n+3) U.length))) := by
  have := R C hC U V le_rfl (fun h=>absurd h (lt_irrefl _)) gU gV
    (fun l _ x _=>by omega) aU aV
  rwa [att_self] at this

theorem iterate {n : ℕ} (R : Attach n (n+3)) (C : Word) (hC : C.length=n)
    (X : Word) (g : Good (C++X)) (a : Acc StepR (C++X)) (k : ℕ) :
    Acc StepR (C++blocks (n+3) X k) := by
  induction k with
  | zero => simpa [blocks] using acc_prefix a C X rfl
  | succ k ih =>
    have gk : Good (C++blocks (n+3) X k) :=
      good_append.mpr ⟨(good_append.mp g).1,good_blocks (good_append.mp g).2 k⟩
    have := pure_cat R C hC (blocks (n+3) X k) X gk g ih a
    rw [blocks_len] at this
    rwa [blocks,←List.append_assoc]

theorem blocks_att {h c p d : ℕ} (hc : h≤ c) (cp : c≤ p) (pos : h<c→0<d) (B : Word) (k : ℕ) :
    blocks (p+d) (B.map (ren (att h c d))) k=(blocks p B k).map (ren (att h c d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,ih,List.map_append,List.map_map,List.length_map]
    congr 1
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply,ren_ren]
    apply ren_congr
    intro x _
    simp only [Function.comp_apply]
    unfold att sh; split_ifs <;> omega

theorem att_back {h c d b a y : ℕ} (hle : h≤ c) (pos : h<c→0<d) (ca : c≤ a)
    (pb : b≤ h ∨ c≤ b) (py : y≤ h ∨ c≤ y)
    (img : att h c d y≤ att h c d b ∨ a+d≤ att h c d y) : y≤ b ∨ a≤ y := by
  unfold att at img; split_ifs at img <;> omega

theorem att_keeps {h c b a e y : ℕ} (ca : c≤ a) (ba : b<a)
    (py : y≤ h ∨ c≤ y) (oy : y≤ b ∨ a≤ y) : att b a e y≤ h ∨ c≤ att b a e y := by
  unfold att; split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem att_comm {h c d b a e y : ℕ} (hle : h≤ c) (pos : h<c→0<d) (ca : c≤ a) (ba : b<a)
    (pb : b≤ h ∨ c≤ b) (py : y≤ h ∨ c≤ y) (oy : y≤ b ∨ a≤ y) :
    att (att h c d b) (a+d) e (att h c d y)=att h c d (att b a e y) := by
  have hb : att h c d b=if b<h then b else if b<c then c else b+d := rfl
  have hy : att h c d y=if y<h then y else if y<c then c else y+d := rfl
  have hi : att b a e y=if y<b then y else if y<a then a else y+e := rfl
  by_cases y1 : y<b
  · have i1 : att b a e y=y := by rw [hi,if_pos y1]
    rw [i1]
    have lt : att h c d y<att h c d b := by rw [hb,hy]; split_ifs <;> omega
    unfold att at lt ⊢
    simp only [if_pos lt]
  · have yb : y=b ∨ a≤ y := by omega
    rcases yb with rfl|ay
    · have i1 : att y a e y=a := by rw [hi,if_neg (lt_irrefl _),if_pos ba]
      have i2 : att h c d a=a+d := by unfold att; split_ifs <;> omega
      rw [i1,i2]
      have lt : att h c d y<a+d := by rw [hy]; split_ifs <;> omega
      generalize att h c d y=q at lt ⊢
      unfold att; rw [if_neg (lt_irrefl _),if_pos lt]
    · have i1 : att b a e y=y+e := by rw [hi,if_neg y1,if_neg (by omega)]
      have i2 : att h c d y=y+d := by unfold att; split_ifs <;> omega
      have i3 : att h c d (y+e)=y+e+d := by unfold att; split_ifs <;> omega
      rw [i1,i2,i3]
      have lt : att h c d b<a+d := by rw [hb]; split_ifs <;> omega
      generalize att h c d b=q at lt ⊢
      unfold att; split_ifs <;> omega

set_option maxHeartbeats 1600000 in
theorem core (n h : ℕ) (outer : ∀ n'<n,∀ h',Attach n' h')
    (pure : h<n+3→Attach n (n+3)) (lower : h<n+3→∀ b<h,Attach n b) : Attach n h := by
  intro C hn U V hle hU gU gV cV aU aV
  have pos : h<n+3→0<U.length := fun lt=>List.length_pos_iff.mpr (hU lt)
  have inner : ∀ x,Acc StepR x→∀ V T,x=C++V++T→Good x→Clear h (n+3) V→
      Acc StepR (C++U++V.map (ren (att h (n+3) U.length))) := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro V T e gx cV
      rcases nil_or_snoc T with rfl|⟨T₀,l,rfl⟩
      · rw [List.append_nil] at e
        rcases nil_or_snoc V with rfl|⟨V₀,l,rfl⟩
        · simpa using aU
        · have cV₀ : Clear h (n+3) V₀ := (clear_append.mp cV).1
          have cl : ∀ y∈names l,y≤ h ∨ n+3≤ y := (clear_append.mp cV).2 l (by simp)
          have gl : GoodL l := gx l (by rw [e]; simp)
          have gV₀ : Good V₀ := by
            rw [e] at gx
            exact (good_append.mp (good_append.mp gx).2).1
          have pre : Acc StepR (C++U++V₀.map (ren (att h (n+3) U.length))) := by
            obtain ⟨T',hs⟩ := step_extends (C++V₀) l
            have hx' : step x 0=some (C++V₀++T') := by
              rw [e,←List.append_assoc]; exact hs
            exact ih _ ⟨0,hx'⟩ V₀ T' rfl (good_step gx hx') cV₀
          have gW : Good (C++U++V₀.map (ren (att h (n+3) U.length))) :=
            good_append.mpr ⟨gU,good_map_att gV₀ hle pos cV₀⟩
          refine Acc.intro _ ?_
          rintro z ⟨m,hz⟩
          rw [List.map_append,List.map_singleton,←List.append_assoc] at hz
          cases l with
          | root =>
            change step (_++[L.root]) m=some z at hz
            rw [step_root] at hz
            split_ifs at hz
            cases hz
            exact pre
          | ptr p =>
            change step (_++[L.ptr (att h (n+3) U.length p)]) m=some z at hz
            change 3≤ p at gl
            have cp := cl p (by simp [names])
            rw [step_ptr] at hz
            cases hz
            by_cases inside : n+3≤ p
            · have val : att h (n+3) U.length p=p+U.length := by
                unfold att; split_ifs <;> omega
              have hy : step x m=some (C++(V₀.take (p-3-n)++
                  blocks p (V₀.drop (p-3-n)) (2^(m+1)))) := by
                rw [e,←List.append_assoc,step_ptr]
                congr 1
                rw [List.take_append,List.drop_append,
                  List.take_of_length_le (by omega),List.drop_of_length_le (by omega),
                  hn,List.nil_append,List.append_assoc]
              have cNew : Clear h (n+3) (V₀.take (p-3-n)++blocks p (V₀.drop (p-3-n)) (2^(m+1))) := by
                have parts : Clear h (n+3) (V₀.take (p-3-n)++V₀.drop (p-3-n)) := by
                  rw [List.take_append_drop]; exact cV₀
                refine clear_append.mpr ⟨(clear_append.mp parts).1,?_⟩
                generalize 2^(m+1)=K
                induction K with
                | zero => intro l hl; simp [blocks] at hl
                | succ K ihK =>
                  refine clear_append.mpr ⟨ihK,clear_map ?_⟩
                  intro l hl y hy
                  have := (clear_append.mp parts).2 l hl y hy
                  unfold sh; split_ifs <;> omega
              have := ih _ ⟨m,hy⟩ _ [] (by rw [List.append_nil]) (good_step gx hy) cNew
              rw [List.map_append,←blocks_att hle inside pos] at this
              have shape : (C++U++V₀.map (ren (att h (n+3) U.length))).take (p+U.length-3)=
                  C++U++(V₀.take (p-3-n)).map (ren (att h (n+3) U.length)) := by
                rw [List.take_append,List.take_of_length_le (by simp; omega),List.map_take]
                congr 2
                simp; omega
              have shape' : (C++U++V₀.map (ren (att h (n+3) U.length))).drop (p+U.length-3)=
                  (V₀.drop (p-3-n)).map (ren (att h (n+3) U.length)) := by
                rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                  List.nil_append]
                congr 1
                simp; omega
              rw [val,shape,shape']
              simpa [List.append_assoc] using this
            · by_cases ph : p<h
              · have val : att h (n+3) U.length p=p := by
                  unfold att; split_ifs <;> omega
                rw [val]
                have lt : p-3<n := by omega
                have len : (C.take (p-3)).length=p-3 := by rw [List.length_take]; omega
                have t : (C++U++V₀.map (ren (att h (n+3) U.length))).take (p-3)=C.take (p-3) := by
                  rw [List.append_assoc,List.take_append_of_le_length (by omega)]
                have d : (C++U++V₀.map (ren (att h (n+3) U.length))).drop (p-3)=
                    C.drop (p-3)++U++V₀.map (ren (att h (n+3) U.length)) := by
                  rw [List.append_assoc,List.drop_append_of_le_length (by omega),List.append_assoc]
                rw [t,d]
                have whole : C.take (p-3)++(C.drop (p-3)++U++V₀.map (ren (att h (n+3) U.length)))=
                    C++U++V₀.map (ren (att h (n+3) U.length)) := by
                  rw [List.append_assoc,←List.append_assoc (C.take _),List.take_append_drop,
                    List.append_assoc]
                have := iterate (outer (p-3) lt (p-3+3)) (C.take (p-3)) len _
                  (whole ▸ gW) (whole ▸ pre) (2^(m+1))
                rwa [show p-3+3=p by omega] at this
              · have hp : p=h := by omega
                have hlt : h<n+3 := by omega
                have val : att h (n+3) U.length p=n+3 := by
                  unfold att; split_ifs <;> omega
                rw [val,show n+3-3=n by omega,List.append_assoc,List.take_left' hn,
                  List.drop_left' hn]
                exact iterate (pure hlt) C hn _ (by rw [←List.append_assoc]; exact gW)
                  (by rw [←List.append_assoc]; exact pre) (2^(m+1))
          | pair b a =>
            change step (_++[L.pair (att h (n+3) U.length b) (att h (n+3) U.length a)]) m=some z at hz
            change 3≤ b ∧ b<a at gl
            have cb := cl b (by simp [names])
            have ca := cl a (by simp [names])
            rw [step_pair] at hz
            split_ifs at hz with m0 clr
            · cases hz
              by_cases ai : n+3≤ a
              · -- the source lies in the tail
                have va : att h (n+3) U.length a=a+U.length := by
                  unfold att; split_ifs <;> omega
                have dr : (C++U++V₀.map (ren (att h (n+3) U.length))).drop (a+U.length-3)=
                    (V₀.drop (a-3-n)).map (ren (att h (n+3) U.length)) := by
                  rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                    List.nil_append]
                  congr 1
                  simp; omega
                have cV₂ : Clear h (n+3) (V₀.drop (a-3-n)) := by
                  have parts : Clear h (n+3) (V₀.take (a-3-n)++V₀.drop (a-3-n)) := by
                    rw [List.take_append_drop]; exact cV₀
                  exact (clear_append.mp parts).2
                rw [va,dr] at clr ⊢
                have orig : Clear b a (V₀.drop (a-3-n)) := by
                  intro l hl y hy
                  have py := cV₂ l hl y hy
                  have img := clr (ren (att h (n+3) U.length) l) (List.mem_map_of_mem hl)
                    (att h (n+3) U.length y) (by rw [names_ren]; exact List.mem_map_of_mem hy)
                  exact att_back hle pos ai cb py img
                have dx : (C++V₀).drop (a-3)=V₀.drop (a-3-n) := by
                  rw [List.drop_append,List.drop_of_length_le (by omega),hn,List.nil_append]
                have hy : step x 0=some (C++(V₀++(V₀.drop (a-3-n)).map
                    (ren (att b a (V₀.drop (a-3-n)).length)))) := by
                  rw [e,←List.append_assoc,step_pair,if_pos rfl,dx,if_pos orig,List.append_assoc]
                have cNew : Clear h (n+3) (V₀++(V₀.drop (a-3-n)).map
                    (ren (att b a (V₀.drop (a-3-n)).length))) := by
                  refine clear_append.mpr ⟨cV₀,clear_map ?_⟩
                  intro l hl y hy
                  exact att_keeps ai gl.2 (cV₂ l hl y hy) (orig l hl y hy)
                have := ih _ ⟨0,hy⟩ _ [] (by rw [List.append_assoc,List.append_nil])
                  (good_step gx hy) cNew
                rw [List.map_append,List.map_map] at this
                rw [List.length_map,List.map_map]
                have same : (V₀.drop (a-3-n)).map
                    (ren (att (att h (n+3) U.length b) (a+U.length) (V₀.drop (a-3-n)).length) ∘
                      ren (att h (n+3) U.length))=
                    (V₀.drop (a-3-n)).map (ren (att h (n+3) U.length) ∘
                      ren (att b a (V₀.drop (a-3-n)).length)) := by
                  apply List.map_congr_left
                  intro l hl
                  simp only [Function.comp_apply,ren_ren]
                  apply ren_congr
                  intro y hy
                  simp only [Function.comp_apply]
                  exact att_comm hle pos ai gl.2 cb (cV₂ l hl y hy) (orig l hl y hy)
                rw [same]
                simpa [List.append_assoc] using this
              · -- the source lies in the context
                have bh : b<h := by omega
                have vb : att h (n+3) U.length b=b := by
                  unfold att; split_ifs <;> omega
                by_cases ah : a<h
                · have va : att h (n+3) U.length a=a := by
                    unfold att; split_ifs <;> omega
                  have lt : a-3<n := by omega
                  have len : (C.take (a-3)).length=a-3 := by rw [List.length_take]; omega
                  have d : (C++U++V₀.map (ren (att h (n+3) U.length))).drop (a-3)=
                      C.drop (a-3)++U++V₀.map (ren (att h (n+3) U.length)) := by
                    rw [List.append_assoc,List.drop_append_of_le_length (by omega),
                      List.append_assoc]
                  have whole : C.take (a-3)++(C.drop (a-3)++U++
                      V₀.map (ren (att h (n+3) U.length)))=
                      C++U++V₀.map (ren (att h (n+3) U.length)) := by
                    rw [List.append_assoc,←List.append_assoc (C.take _),List.take_append_drop,
                      List.append_assoc]
                  rw [vb,va,d] at clr ⊢
                  have ne : C.drop (a-3)++U++V₀.map (ren (att h (n+3) U.length))≠[] := by
                    intro emp
                    have := congrArg List.length emp
                    simp only [List.length_append,List.length_drop,List.length_nil] at this
                    omega
                  have := outer (a-3) lt b (C.take (a-3)) len _ _ (by omega) (fun _=>ne)
                    (whole ▸ gW) (whole ▸ gW) (by rw [show a-3+3=a by omega]; exact clr)
                    (whole ▸ pre) (whole ▸ pre)
                  rw [show a-3+3=a by omega,whole] at this
                  exact this
                · have hlt : h<n+3 := by omega
                  have va : att h (n+3) U.length a=n+3 := by
                    unfold att; split_ifs <;> omega
                  have d : (C++U++V₀.map (ren (att h (n+3) U.length))).drop (n+3-3)=
                      U++V₀.map (ren (att h (n+3) U.length)) := by
                    rw [show n+3-3=n by omega,List.append_assoc,List.drop_left' hn]
                  rw [vb,va,d] at clr ⊢
                  have ne : U++V₀.map (ren (att h (n+3) U.length))≠[] := by
                    intro emp
                    exact hU hlt (List.append_eq_nil_iff.mp emp).1
                  have := lower hlt b bh C hn _ _ (by omega) (fun _=>ne)
                    (by rw [←List.append_assoc]; exact gW) (by rw [←List.append_assoc]; exact gW)
                    clr (by rw [←List.append_assoc]; exact pre)
                    (by rw [←List.append_assoc]; exact pre)
                  rw [←List.append_assoc] at this
                  exact this
            · cases hz; exact pre
      · obtain ⟨T',hs⟩ := step_extends (C++V++T₀) l
        have hx' : step x 0=some (C++V++(T₀++T')) := by
          rw [e,←List.append_assoc,←List.append_assoc]; simpa [List.append_assoc] using hs
        exact ih _ ⟨0,hx'⟩ V (T₀++T') rfl (good_step gx hx') cV
  exact inner _ aV V [] (by simp) gV cV

theorem attach_all : ∀ n h,Attach n h := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n outer =>
    have pure : Attach n (n+3) :=
      core n (n+3) outer (fun h=>absurd h (lt_irrefl _)) (fun h=>absurd h (lt_irrefl _))
    intro h
    induction h using Nat.strong_induction_on with
    | h h ihh =>
      by_cases hc : h<n+3
      · exact core n h outer (fun _=>pure) (fun _ b hb=>ihh b hb)
      · by_cases e : h=n+3
        · subst e; exact pure
        · intro C hn U V hle
          omega

/-- Every good word is accessible, four-entry transient letters included. -/
theorem good_accessible (w : Word) : Good w→Acc StepR w := by
  induction w using List.reverseRecOn with
  | nil => exact fun _=>Acc.intro _ (by rintro z ⟨m,h⟩; simp [step_nil] at h)
  | append_singleton w l ih =>
    intro g
    have gw : Good w := (good_append.mp g).1
    have aw := ih gw
    have gl : GoodL l := g l (by simp)
    refine Acc.intro _ ?_
    rintro z ⟨m,hz⟩
    cases l with
    | root =>
      rw [step_root] at hz
      split_ifs at hz
      cases hz
      exact aw
    | ptr p =>
      change 3≤ p at gl
      rw [step_ptr] at hz
      cases hz
      by_cases fit : p-3≤ w.length
      · have len : (w.take (p-3)).length=p-3 := by rw [List.length_take]; omega
        have := iterate (attach_all (p-3) (p-3+3)) (w.take (p-3)) len (w.drop (p-3))
          (by rw [List.take_append_drop]; exact gw) (by rw [List.take_append_drop]; exact aw)
          (2^(m+1))
        rwa [show p-3+3=p by omega] at this
      · rw [List.drop_of_length_le (by omega),blocks_nil,List.append_nil,
          List.take_of_length_le (by omega)]
        exact aw
    | pair b a =>
      change 3≤ b ∧ b<a at gl
      rw [step_pair] at hz
      split_ifs at hz with m0 clr
      · cases hz
        by_cases fit : a-3<w.length
        · have len : (w.take (a-3)).length=a-3 := by rw [List.length_take]; omega
          have whole : w.take (a-3)++w.drop (a-3)=w := List.take_append_drop ..
          have ne : w.drop (a-3)≠[] := by
            intro emp
            have := congrArg List.length emp
            simp only [List.length_drop,List.length_nil] at this
            omega
          have := attach_all (a-3) b (w.take (a-3)) len (w.drop (a-3)) (w.drop (a-3))
            (by omega) (fun _=>ne) (whole.symm ▸ gw) (whole.symm ▸ gw)
            (by rw [show a-3+3=a by omega]; exact clr) (whole.symm ▸ aw) (whole.symm ▸ aw)
          rw [show a-3+3=a by omega,whole] at this
          exact this
        · rw [List.drop_of_length_le (by omega),List.map_nil,List.append_nil]
          exact aw
      · cases hz; exact aw

end LogicUnity.CrossRepo.RawPairWords

#print axioms LogicUnity.CrossRepo.RawPairWords.attach_all
#print axioms LogicUnity.CrossRepo.RawPairWords.good_accessible
