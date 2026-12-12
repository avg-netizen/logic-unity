import LogicUnity.CrossRepo.RawPairWords

/-! Words for the patterns all of whose rows have at most four entries.
Such a pattern consists of rows `(a, i, i+1)/1` and `(b, a, i, i+1)/1`
only, the two base rows included, so a word lists letters `tri a` and
`quad b a` and slot `j` stands for the row at index `j+1`. Names start
at 0.

A terminal `tri 0` is deleted. A terminal `tri a` with `a ≥ 1` repeats
the suffix from `a` once. A terminal `quad b a` repeats the suffix from
`a` once and redirects every mention of `b` to `a`; if a copied letter
mentions a name strictly between `b` and `a`, the terminal is deleted
instead.

Every good word is accessible. The proof is the attaching lemma of
`RawPairWords` with the address offset 1 in place of 3. The one new
point is that `tri 0` mentions the name 0, which a `quad 0 a` call
redirects: a redirected `tri 0` is no longer a deletion but copies the
block from the head of the attached tail, and concatenation over the
same context covers it. -/
namespace LogicUnity.CrossRepo.RawShortWords

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawPairWords (att att_self att_back att_keeps att_comm sh_zero)

inductive L where
  | tri (a : ℕ) : L
  | quad (b a : ℕ) : L
deriving DecidableEq

abbrev Word := List L

def ren (f : ℕ→ℕ) : L→L
  | .tri a => .tri (f a)
  | .quad b a => .quad (f b) (f a)

def names : L→List ℕ
  | .tri a => [a]
  | .quad b a => [b,a]

/-- No letter mentions a name strictly between `lo` and `hi`. -/
def Clear (lo hi : ℕ) (w : Word) : Prop := ∀ l∈w,∀ x∈names l,x≤ lo ∨ hi≤ x

instance (lo hi : ℕ) (w : Word) : Decidable (Clear lo hi w) := by
  unfold Clear; infer_instance

def blocks (a : ℕ) (B : Word) : ℕ→Word
  | 0 => []
  | k+1 => blocks a B k++B.map (ren (sh a (B.length*k)))

/-- Only index 0 is a call. The word calculus does not stop at the two base
letters; the raw calculus does, which only removes successors. -/
def step (w : Word) (m : ℕ) : Option Word :=
  match w.getLast? with
  | none => none
  | some (.tri a) =>
    if m=0 then
      if a=0 then some w.dropLast
      else some (w.dropLast++(w.dropLast.drop (a-1)).map
        (ren (sh a (w.dropLast.drop (a-1)).length)))
    else none
  | some (.quad b a) =>
    if m=0 then
      if Clear b a (w.dropLast.drop (a-1)) then
        some (w.dropLast++(w.dropLast.drop (a-1)).map
          (ren (att b a (w.dropLast.drop (a-1)).length)))
      else some w.dropLast
    else none

def StepR (q p : Word) : Prop := ∃ i,step p i=some q

def GoodL : L→Prop
  | .tri _ => True
  | .quad b a => b<a

def Good (w : Word) : Prop := ∀ l∈w,GoodL l

/-! ## Basic facts -/

theorem nil_or_snoc (l : Word) : l=[] ∨ ∃ L b,l=L++[b] := by
  rcases List.eq_nil_or_concat l with h|⟨L,b,h⟩
  · exact .inl h
  · exact .inr ⟨L,b,by simpa using h⟩

theorem step_nil (m : ℕ) : step [] m=none := rfl

theorem step_tri (w : Word) (a m : ℕ) :
    step (w++[.tri a]) m=
      if m=0 then
        if a=0 then some w
        else some (w++(w.drop (a-1)).map (ren (sh a (w.drop (a-1)).length)))
      else none := by
  simp [step]

theorem step_quad (w : Word) (b a m : ℕ) :
    step (w++[.quad b a]) m=
      if m=0 then
        if Clear b a (w.drop (a-1)) then
          some (w++(w.drop (a-1)).map (ren (att b a (w.drop (a-1)).length)))
        else some w
      else none := by
  simp [step]

theorem ren_id_of {f : ℕ→ℕ} (hf : ∀ x,f x=x) (l : L) : ren f l=l := by
  cases l <;> simp [ren,hf]

/-- The call of a terminal `tri a`, `a ≥ 1`, in block form: two copies of the suffix. -/
theorem step_tri_blocks (w : Word) {a : ℕ} (a0 : a≠0) :
    step (w++[.tri a]) 0=some (w.take (a-1)++blocks a (w.drop (a-1)) 2) := by
  have id : (w.drop (a-1)).map (ren (sh a ((w.drop (a-1)).length*0)))=w.drop (a-1) := by
    rw [Nat.mul_zero]
    exact (List.map_congr_left (fun l _=>ren_id_of (sh_zero a) l)).trans (List.map_id _)
  rw [step_tri,if_pos rfl,if_neg a0,blocks,blocks,blocks,id,List.nil_append,Nat.mul_one,
    ←List.append_assoc,List.take_append_drop]

/-- Every call on a nonempty word keeps everything except the terminal slot. -/
theorem step_extends (w : Word) (l : L) : ∃ T,step (w++[l]) 0=some (w++T) := by
  cases l with
  | tri a =>
    rw [step_tri,if_pos rfl]
    by_cases a0 : a=0
    · exact ⟨[],by rw [if_pos a0,List.append_nil]⟩
    · exact ⟨_,by rw [if_neg a0]⟩
  | quad b a =>
    rw [step_quad,if_pos rfl]
    by_cases c : Clear b a (w.drop (a-1))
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
  | tri p => simp only [ren]; rw [h p (by simp [names])]
  | quad b a => simp only [ren]; rw [h b (by simp [names]),h a (by simp [names])]

theorem ren_ren (f g : ℕ→ℕ) (l : L) : ren f (ren g l)=ren (f ∘ g) l := by
  cases l <;> rfl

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

theorem clear_drop {lo hi : ℕ} {w : Word} (c : Clear lo hi w) (k : ℕ) :
    Clear lo hi (w.drop k) :=
  fun l hl=>c l (List.mem_of_mem_drop hl)

theorem good_append {u v : Word} : Good (u++v) ↔ Good u ∧ Good v := by
  simp only [Good,List.mem_append]
  constructor
  · exact fun h=>⟨fun x hx=>h x (.inl hx),fun x hx=>h x (.inr hx)⟩
  · rintro ⟨a,b⟩ x (hx|hx)
    · exact a x hx
    · exact b x hx

theorem good_drop {w : Word} (g : Good w) (k : ℕ) : Good (w.drop k) :=
  fun l hl=>g l (List.mem_of_mem_drop hl)

theorem goodL_sh {a d : ℕ} {l : L} (g : GoodL l) : GoodL (ren (sh a d) l) := by
  cases l with
  | tri p => trivial
  | quad b c =>
    change sh a d b<sh a d c
    change b<c at g
    unfold sh; split_ifs <;> omega

/-- The attaching map keeps a letter good when the letter avoids the moved band. -/
theorem goodL_att {h c d : ℕ} {l : L} (g : GoodL l) (_hc : h≤ c) (pos : h<c→0<d)
    (cl : ∀ x∈names l,x≤ h ∨ c≤ x) : GoodL (ren (att h c d) l) := by
  cases l with
  | tri p => trivial
  | quad b a =>
    change att h c d b<att h c d a
    change b<a at g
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

theorem good_step {w z : Word} {m : ℕ} (g : Good w) (e : step w m=some z) : Good z := by
  rcases nil_or_snoc w with rfl|⟨w₀,l,rfl⟩
  · simp [step_nil] at e
  · have g0 := (good_append.mp g).1
    have gl : GoodL l := g l (by simp)
    cases l with
    | tri a =>
      rw [step_tri] at e
      split_ifs at e with m0 a0
      · cases e; exact g0
      · cases e
        exact good_append.mpr ⟨g0,good_map_sh (good_drop g0 _)⟩
    | quad b a =>
      rw [step_quad] at e
      change b<a at gl
      split_ifs at e with m0 c
      · cases e
        by_cases emp : w₀.drop (a-1)=[]
        · rw [emp,List.map_nil,List.append_nil]; exact g0
        · exact good_append.mpr ⟨g0,good_map_att (good_drop g0 _) gl.le
            (fun _=>List.length_pos_iff.mpr emp) c⟩
      · cases e; exact g0

/-! ## The attaching lemma -/

/-- Over a context of length `n`, a tail that avoids the band `(h, n+1)` can be
attached after another tail, with the name `h` redirected to the head of that tail. -/
def Attach (n h : ℕ) : Prop :=
  ∀ C : Word,C.length=n→∀ U V : Word,h≤ n+1→(h<n+1→U≠[])→
    Good (C++U)→Good (C++V)→Clear h (n+1) V→Acc StepR (C++U)→Acc StepR (C++V)→
    Acc StepR (C++U++V.map (ren (att h (n+1) U.length)))

theorem pure_cat {n : ℕ} (R : Attach n (n+1)) (C : Word) (hC : C.length=n) (U V : Word)
    (gU : Good (C++U)) (gV : Good (C++V)) (aU : Acc StepR (C++U)) (aV : Acc StepR (C++V)) :
    Acc StepR (C++U++V.map (ren (sh (n+1) U.length))) := by
  have := R C hC U V le_rfl (fun h=>absurd h (lt_irrefl _)) gU gV
    (fun l _ x _=>by omega) aU aV
  rwa [att_self] at this

/-- Shifting a block past a tail commutes with attaching. -/
theorem sh_att {h c p d e y : ℕ} (hc : h≤ c) (cp : c≤ p) (pos : h<c→0<d) :
    sh (p+d) e (att h c d y)=att h c d (sh p e y) := by
  unfold att sh; split_ifs <;> omega

set_option maxHeartbeats 1600000 in
theorem core (n h : ℕ) (outer : ∀ n'<n,∀ h',Attach n' h')
    (pure : h<n+1→Attach n (n+1)) (lower : h<n+1→∀ b<h,Attach n b) : Attach n h := by
  intro C hn U V hle hU gU gV cV aU aV
  have pos : h<n+1→0<U.length := fun lt=>List.length_pos_iff.mpr (hU lt)
  have inner : ∀ x,Acc StepR x→∀ V T,x=C++V++T→Good x→Clear h (n+1) V→
      Acc StepR (C++U++V.map (ren (att h (n+1) U.length))) := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro V T e gx cV
      rcases nil_or_snoc T with rfl|⟨T₀,l,rfl⟩
      · rw [List.append_nil] at e
        rcases nil_or_snoc V with rfl|⟨V₀,l,rfl⟩
        · simpa using aU
        · have cV₀ : Clear h (n+1) V₀ := (clear_append.mp cV).1
          have cl : ∀ y∈names l,y≤ h ∨ n+1≤ y := (clear_append.mp cV).2 l (by simp)
          have gl : GoodL l := gx l (by rw [e]; simp)
          have gV₀ : Good V₀ := by
            rw [e] at gx
            exact (good_append.mp (good_append.mp gx).2).1
          have pre : Acc StepR (C++U++V₀.map (ren (att h (n+1) U.length))) := by
            obtain ⟨T',hs⟩ := step_extends (C++V₀) l
            have hx' : step x 0=some (C++V₀++T') := by
              rw [e,←List.append_assoc]; exact hs
            exact ih _ ⟨0,hx'⟩ V₀ T' rfl (good_step gx hx') cV₀
          have gW : Good (C++U++V₀.map (ren (att h (n+1) U.length))) :=
            good_append.mpr ⟨gU,good_map_att gV₀ hle pos cV₀⟩
          refine Acc.intro _ ?_
          rintro z ⟨m,hz⟩
          rw [List.map_append,List.map_singleton,←List.append_assoc] at hz
          cases l with
          | tri p =>
            change step (_++[L.tri (att h (n+1) U.length p)]) m=some z at hz
            have cp := cl p (by simp [names])
            rw [step_tri] at hz
            split_ifs at hz with m0 z0
            · -- the image is `tri 0`: a deletion
              cases hz
              exact pre
            · cases hz
              by_cases inside : n+1≤ p
              · -- the source lies in the tail: mirrored
                have val : att h (n+1) U.length p=p+U.length := by
                  unfold att; split_ifs <;> omega
                have dx : (C++V₀).drop (p-1)=V₀.drop (p-1-n) := by
                  rw [List.drop_append,List.drop_of_length_le (by omega),hn,List.nil_append]
                have hy : step x 0=some (C++(V₀++(V₀.drop (p-1-n)).map
                    (ren (sh p (V₀.drop (p-1-n)).length)))) := by
                  rw [e,←List.append_assoc,step_tri,if_pos rfl,if_neg (by omega),dx,
                    List.append_assoc]
                have cV₂ : Clear h (n+1) (V₀.drop (p-1-n)) := clear_drop cV₀ _
                have cNew : Clear h (n+1) (V₀++(V₀.drop (p-1-n)).map
                    (ren (sh p (V₀.drop (p-1-n)).length))) := by
                  refine clear_append.mpr ⟨cV₀,clear_map ?_⟩
                  intro l hl y hy
                  have := cV₂ l hl y hy
                  unfold sh; split_ifs <;> omega
                have := ih _ ⟨0,hy⟩ _ [] (by rw [List.append_assoc,List.append_nil])
                  (good_step gx hy) cNew
                rw [List.map_append,List.map_map] at this
                have dr : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (p+U.length-1)=
                    (V₀.drop (p-1-n)).map (ren (att h (n+1) U.length)) := by
                  rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                    List.nil_append]
                  congr 1
                  simp; omega
                rw [val,dr,List.length_map,List.map_map]
                have same : (V₀.drop (p-1-n)).map
                    (ren (sh (p+U.length) (V₀.drop (p-1-n)).length) ∘
                      ren (att h (n+1) U.length))=
                    (V₀.drop (p-1-n)).map (ren (att h (n+1) U.length) ∘
                      ren (sh p (V₀.drop (p-1-n)).length)) := by
                  apply List.map_congr_left
                  intro l _
                  simp only [Function.comp_apply,ren_ren]
                  apply ren_congr
                  intro y _
                  simp only [Function.comp_apply]
                  exact sh_att hle inside pos
                rw [same]
                simpa [List.append_assoc] using this
              · by_cases ph : p<h
                · -- an unmoved source in the context: a copy over a shorter context
                  have val : att h (n+1) U.length p=p := by
                    unfold att; split_ifs; omega
                  rw [val] at z0 ⊢
                  have lt : p-1<n := by omega
                  have len : (C.take (p-1)).length=p-1 := by rw [List.length_take]; omega
                  have d : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (p-1)=
                      C.drop (p-1)++U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [List.append_assoc,List.drop_append_of_le_length (by omega),
                      List.append_assoc]
                  have whole : C.take (p-1)++(C.drop (p-1)++U++
                      V₀.map (ren (att h (n+1) U.length)))=
                      C++U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [List.append_assoc,←List.append_assoc (C.take _),List.take_append_drop,
                      List.append_assoc]
                  rw [d]
                  have := pure_cat (outer (p-1) lt (p-1+1)) (C.take (p-1)) len _ _
                    (whole ▸ gW) (whole ▸ gW) (whole ▸ pre) (whole ▸ pre)
                  rw [show p-1+1=p by omega,whole] at this
                  exact this
                · -- the moved name: the image copies the block from the head of `U`
                  have hlt : h<n+1 := by omega
                  have val : att h (n+1) U.length p=n+1 := by
                    unfold att; split_ifs <;> omega
                  have d : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (n+1-1)=
                      U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [show n+1-1=n by omega,List.append_assoc,List.drop_left' hn]
                  rw [val,d]
                  have := pure_cat (pure hlt) C hn _ _
                    (by rw [←List.append_assoc]; exact gW) (by rw [←List.append_assoc]; exact gW)
                    (by rw [←List.append_assoc]; exact pre)
                    (by rw [←List.append_assoc]; exact pre)
                  rw [←List.append_assoc] at this
                  exact this
          | quad b a =>
            change step (_++[L.quad (att h (n+1) U.length b) (att h (n+1) U.length a)]) m=
              some z at hz
            change b<a at gl
            have cb := cl b (by simp [names])
            have ca := cl a (by simp [names])
            rw [step_quad] at hz
            split_ifs at hz with m0 clr
            · cases hz
              by_cases ai : n+1≤ a
              · -- the source lies in the tail
                have va : att h (n+1) U.length a=a+U.length := by
                  unfold att; split_ifs <;> omega
                have dr : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (a+U.length-1)=
                    (V₀.drop (a-1-n)).map (ren (att h (n+1) U.length)) := by
                  rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                    List.nil_append]
                  congr 1
                  simp; omega
                have cV₂ : Clear h (n+1) (V₀.drop (a-1-n)) := clear_drop cV₀ _
                rw [va,dr] at clr ⊢
                have orig : Clear b a (V₀.drop (a-1-n)) := by
                  intro l hl y hy
                  have py := cV₂ l hl y hy
                  have img := clr (ren (att h (n+1) U.length) l) (List.mem_map_of_mem hl)
                    (att h (n+1) U.length y) (by rw [names_ren]; exact List.mem_map_of_mem hy)
                  exact att_back hle pos ai cb py img
                have dx : (C++V₀).drop (a-1)=V₀.drop (a-1-n) := by
                  rw [List.drop_append,List.drop_of_length_le (by omega),hn,List.nil_append]
                have hy : step x 0=some (C++(V₀++(V₀.drop (a-1-n)).map
                    (ren (att b a (V₀.drop (a-1-n)).length)))) := by
                  rw [e,←List.append_assoc,step_quad,if_pos rfl,dx,if_pos orig,List.append_assoc]
                have cNew : Clear h (n+1) (V₀++(V₀.drop (a-1-n)).map
                    (ren (att b a (V₀.drop (a-1-n)).length))) := by
                  refine clear_append.mpr ⟨cV₀,clear_map ?_⟩
                  intro l hl y hy
                  exact att_keeps ai gl (cV₂ l hl y hy) (orig l hl y hy)
                have := ih _ ⟨0,hy⟩ _ [] (by rw [List.append_assoc,List.append_nil])
                  (good_step gx hy) cNew
                rw [List.map_append,List.map_map] at this
                rw [List.length_map,List.map_map]
                have same : (V₀.drop (a-1-n)).map
                    (ren (att (att h (n+1) U.length b) (a+U.length) (V₀.drop (a-1-n)).length) ∘
                      ren (att h (n+1) U.length))=
                    (V₀.drop (a-1-n)).map (ren (att h (n+1) U.length) ∘
                      ren (att b a (V₀.drop (a-1-n)).length)) := by
                  apply List.map_congr_left
                  intro l hl
                  simp only [Function.comp_apply,ren_ren]
                  apply ren_congr
                  intro y hy
                  simp only [Function.comp_apply]
                  exact att_comm hle pos ai gl cb (cV₂ l hl y hy) (orig l hl y hy)
                rw [same]
                simpa [List.append_assoc] using this
              · -- the source lies in the context
                have bh : b<h := by omega
                have vb : att h (n+1) U.length b=b := by
                  unfold att; split_ifs; omega
                by_cases ah : a<h
                · have va : att h (n+1) U.length a=a := by
                    unfold att; split_ifs; omega
                  have lt : a-1<n := by omega
                  have len : (C.take (a-1)).length=a-1 := by rw [List.length_take]; omega
                  have d : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (a-1)=
                      C.drop (a-1)++U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [List.append_assoc,List.drop_append_of_le_length (by omega),
                      List.append_assoc]
                  have whole : C.take (a-1)++(C.drop (a-1)++U++
                      V₀.map (ren (att h (n+1) U.length)))=
                      C++U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [List.append_assoc,←List.append_assoc (C.take _),List.take_append_drop,
                      List.append_assoc]
                  rw [vb,va,d] at clr ⊢
                  have ne : C.drop (a-1)++U++V₀.map (ren (att h (n+1) U.length))≠[] := by
                    intro emp
                    have := congrArg List.length emp
                    simp only [List.length_append,List.length_drop,List.length_nil] at this
                    omega
                  have := outer (a-1) lt b (C.take (a-1)) len _ _ (by omega) (fun _=>ne)
                    (whole ▸ gW) (whole ▸ gW) (by rw [show a-1+1=a by omega]; exact clr)
                    (whole ▸ pre) (whole ▸ pre)
                  rw [show a-1+1=a by omega,whole] at this
                  exact this
                · have hlt : h<n+1 := by omega
                  have va : att h (n+1) U.length a=n+1 := by
                    unfold att; split_ifs <;> omega
                  have d : (C++U++V₀.map (ren (att h (n+1) U.length))).drop (n+1-1)=
                      U++V₀.map (ren (att h (n+1) U.length)) := by
                    rw [show n+1-1=n by omega,List.append_assoc,List.drop_left' hn]
                  rw [vb,va,d] at clr ⊢
                  have ne : U++V₀.map (ren (att h (n+1) U.length))≠[] := by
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
    have pure : Attach n (n+1) :=
      core n (n+1) outer (fun h=>absurd h (lt_irrefl _)) (fun h=>absurd h (lt_irrefl _))
    intro h
    induction h using Nat.strong_induction_on with
    | h h ihh =>
      by_cases hc : h<n+1
      · exact core n h outer (fun _=>pure) (fun _ b hb=>ihh b hb)
      · by_cases e : h=n+1
        · subst e; exact pure
        · intro C hn U V hle
          omega

/-- Every good word over the two short letters is accessible. -/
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
    | tri a =>
      rw [step_tri] at hz
      split_ifs at hz with m0 a0
      · cases hz; exact aw
      · cases hz
        by_cases fit : a-1≤ w.length
        · have len : (w.take (a-1)).length=a-1 := by rw [List.length_take]; omega
          have whole : w.take (a-1)++w.drop (a-1)=w := List.take_append_drop ..
          have := pure_cat (attach_all (a-1) (a-1+1)) (w.take (a-1)) len (w.drop (a-1))
            (w.drop (a-1)) (whole.symm ▸ gw) (whole.symm ▸ gw) (whole.symm ▸ aw)
            (whole.symm ▸ aw)
          rw [show a-1+1=a by omega,whole] at this
          exact this
        · rw [List.drop_of_length_le (by omega),List.map_nil,List.append_nil]
          exact aw
    | quad b a =>
      change b<a at gl
      rw [step_quad] at hz
      split_ifs at hz with m0 clr
      · cases hz
        by_cases fit : a-1<w.length
        · have len : (w.take (a-1)).length=a-1 := by rw [List.length_take]; omega
          have whole : w.take (a-1)++w.drop (a-1)=w := List.take_append_drop ..
          have ne : w.drop (a-1)≠[] := by
            intro emp
            have := congrArg List.length emp
            simp only [List.length_drop,List.length_nil] at this
            omega
          have := attach_all (a-1) b (w.take (a-1)) len (w.drop (a-1)) (w.drop (a-1))
            (by omega) (fun _=>ne) (whole.symm ▸ gw) (whole.symm ▸ gw)
            (by rw [show a-1+1=a by omega]; exact clr) (whole.symm ▸ aw) (whole.symm ▸ aw)
          rw [show a-1+1=a by omega,whole] at this
          exact this
        · rw [List.drop_of_length_le (by omega),List.map_nil,List.append_nil]
          exact aw
      · cases hz; exact aw

end LogicUnity.CrossRepo.RawShortWords

#print axioms LogicUnity.CrossRepo.RawShortWords.attach_all
#print axioms LogicUnity.CrossRepo.RawShortWords.good_accessible
