import LogicUnity.CrossRepo.RawPointerWords

/-! Every pointer word is accessible, so the pure node half of
general I-1 holds. The proof uses no ordinal score. Two tails that
are accessible over one context can be placed in sequence: the later
tail keeps its addresses in the context and its own addresses move
past the earlier tail. A call whose source lies in the context then
repeats a tail over a strictly shorter context, where the same
statement is already available. -/
namespace LogicUnity.CrossRepo.RawPointerAccessible

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RawNodeProjection RawPointerWords RawStableFrontier


theorem nil_or_snoc (l : Word) : l=[] ∨ ∃ L b,l=L++[b] := by
  rcases List.eq_nil_or_concat l with h|⟨L,b,h⟩
  · exact .inl h
  · exact .inr ⟨L,b,by simpa using h⟩

def Good (w : Word) : Prop := ∀ x∈w,x=0 ∨ 3≤ x

theorem step_nil (m : ℕ) : step [] m=none := rfl

theorem step_snoc_zero (w : Word) (m : ℕ) :
    step (w++[0]) m=if m=0 then some w else none := by
  simp [step]

theorem step_snoc_succ (w : Word) (a m : ℕ) :
    step (w++[a+1]) m=
      some (w.take (a+1-3)++blocks (a+1) (w.drop (a+1-3)) (2^(m+1))) := by
  simp [step]

theorem blocks_len (a : ℕ) (B : Word) (k : ℕ) : (blocks a B k).length=B.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks,List.length_append,List.length_map,ih,Nat.mul_succ]

theorem blocks_nil (a k : ℕ) : blocks a [] k=[] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks,ih]

theorem sh_zero (a x : ℕ) : sh a 0 x=x := by
  unfold sh; split_ifs <;> rfl

theorem blocks_head (a : ℕ) (B : Word) (k : ℕ) : ∃ T,blocks a B (k+1)=B++T := by
  induction k with
  | zero =>
    refine ⟨[],?_⟩
    have id : B.map (sh a (B.length*0))=B := by
      rw [Nat.mul_zero]
      exact (List.map_congr_left (fun x _=>sh_zero a x)).trans (List.map_id B)
    rw [blocks,blocks,id,List.nil_append,List.append_nil]
  | succ k ih =>
    obtain ⟨T,e⟩ := ih
    exact ⟨T++B.map (sh a (B.length*(k+1))),by rw [blocks,e,List.append_assoc]⟩

/-- Every call on a nonempty word keeps everything except the terminal slot. -/
theorem step_extends (w : Word) (p m : ℕ) (pm : p=0→m=0) :
    ∃ T,step (w++[p]) m=some (w++T) := by
  cases p with
  | zero => exact ⟨[],by rw [step_snoc_zero,if_pos (pm rfl),List.append_nil]⟩
  | succ a =>
    obtain ⟨k,hk⟩ : ∃ k,2^(m+1)=k+1 := ⟨2^(m+1)-1,by have := Nat.one_le_two_pow (n:=m+1); omega⟩
    obtain ⟨T,e⟩ := blocks_head (a+1) (w.drop (a+1-3)) k
    refine ⟨T,?_⟩
    rw [step_snoc_succ,hk,e,←List.append_assoc,List.take_append_drop]

theorem acc_prefix {x : Word} (h : Acc (StepR step) x) :
    ∀ w T,x=w++T→Acc (StepR step) w := by
  induction h with
  | intro x hx ih =>
    intro w T e
    rcases nil_or_snoc T with rfl|⟨T₀,p,rfl⟩
    · rw [List.append_nil] at e
      exact e ▸ Acc.intro x hx
    · obtain ⟨T',hs⟩ := step_extends (w++T₀) p 0 (fun _=>rfl)
      have move : StepR step ((w++T₀)++T') x := ⟨0,by rw [e,←List.append_assoc]; exact hs⟩
      exact ih _ move w (T₀++T') (by simp)

theorem good_append {u v : Word} : Good (u++v) ↔ Good u ∧ Good v := by
  simp only [Good,List.mem_append]
  constructor
  · exact fun h=>⟨fun x hx=>h x (.inl hx),fun x hx=>h x (.inr hx)⟩
  · rintro ⟨a,b⟩ x (hx|hx)
    · exact a x hx
    · exact b x hx

theorem good_map {a d : ℕ} (ha : 0<a) {w : Word} (g : Good w) : Good (w.map (sh a d)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rcases g x hx with rfl|x3
  · left; simp [sh,ha]
  · right; unfold sh; split_ifs <;> omega

theorem good_blocks {a : ℕ} (ha : 0<a) {B : Word} (g : Good B) (k : ℕ) : Good (blocks a B k) := by
  induction k with
  | zero => intro x hx; simp [blocks] at hx
  | succ k ih => exact good_append.mpr ⟨ih,good_map ha g⟩

theorem good_step {w z : Word} {m : ℕ} (g : Good w) (e : step w m=some z) : Good z := by
  rcases nil_or_snoc w with rfl|⟨w₀,p,rfl⟩
  · simp [step_nil] at e
  · have g0 := (good_append.mp g).1
    cases p with
    | zero =>
      rw [step_snoc_zero] at e
      split_ifs at e
      cases e
      exact g0
    | succ a =>
      rw [step_snoc_succ] at e
      cases e
      have parts : Good (w₀.take (a+1-3)++w₀.drop (a+1-3)) := by
        rw [List.take_append_drop]; exact g0
      exact good_append.mpr ⟨(good_append.mp parts).1,
        good_blocks (Nat.succ_pos a) (good_append.mp parts).2 _⟩

theorem sh_comm {c p d e x : ℕ} (cp : c≤ p) : sh (p+d) e (sh c d x)=sh c d (sh p e x) := by
  unfold sh; split_ifs <;> omega

theorem blocks_map {c p d : ℕ} (cp : c≤ p) (B : Word) (k : ℕ) :
    blocks (p+d) (B.map (sh c d)) k=(blocks p B k).map (sh c d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,ih,List.map_append,List.map_map,List.length_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact sh_comm cp

/-- Appending copies of one tail, given the concatenation property of a context. -/
theorem iterate (H : Word)
    (cat : ∀ U V : Word,Good (H++U)→Good (H++V)→Acc (StepR step) (H++U)→
      Acc (StepR step) (H++V)→Acc (StepR step) (H++U++V.map (sh (H.length+3) U.length)))
    (X : Word) (g : Good (H++X)) (a : Acc (StepR step) (H++X)) (k : ℕ) :
    Acc (StepR step) (H++blocks (H.length+3) X k) := by
  induction k with
  | zero => simpa [blocks] using acc_prefix a H X rfl
  | succ k ih =>
    have gk : Good (H++blocks (H.length+3) X k) :=
      good_append.mpr ⟨(good_append.mp g).1,good_blocks (by omega) (good_append.mp g).2 k⟩
    have := cat (blocks (H.length+3) X k) X gk g ih a
    rw [blocks_len] at this
    rwa [blocks,←List.append_assoc]

/-- Concatenation: two accessible tails over one context can be placed in sequence. -/
theorem concat_acc (n : ℕ) : ∀ H : Word,H.length=n→∀ U V : Word,
    Good (H++U)→Good (H++V)→Acc (StepR step) (H++U)→Acc (StepR step) (H++V)→
    Acc (StepR step) (H++U++V.map (sh (n+3) U.length)) := by
  induction n using Nat.strong_induction_on with
  | h n outer =>
    intro H hn
    have inner : ∀ x,Acc (StepR step) x→∀ V T,x=H++V++T→Good x→
        ∀ U,Good (H++U)→Acc (StepR step) (H++U)→
          Acc (StepR step) (H++U++V.map (sh (n+3) U.length)) := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro V T e gx U gU aU
        rcases nil_or_snoc T with rfl|⟨T₀,p,rfl⟩
        · rw [List.append_nil] at e
          rcases nil_or_snoc V with rfl|⟨V₀,p,rfl⟩
          · simpa using aU
          · have pre : Acc (StepR step) (H++U++V₀.map (sh (n+3) U.length)) := by
              obtain ⟨T',hs⟩ := step_extends (H++V₀) p 0 (fun _=>rfl)
              have hx' : step x 0=some (H++V₀++T') := by
                rw [e,←List.append_assoc]; exact hs
              exact ih _ ⟨0,hx'⟩ V₀ T' rfl (good_step gx hx') U gU aU
            refine Acc.intro _ ?_
            rintro z ⟨m,hz⟩
            have hp : p=0 ∨ 3≤ p := gx p (by rw [e]; simp)
            rw [List.map_append,List.map_singleton,←List.append_assoc] at hz
            rcases hp with rfl|p3
            · have z0 : sh (n+3) U.length 0=0 := by simp [sh]
              rw [z0,step_snoc_zero] at hz
              split_ifs at hz
              cases hz
              exact pre
            · obtain ⟨a,rfl⟩ : ∃ a,p=a+1 := ⟨p-1,by omega⟩
              by_cases inside : n+3≤ a+1
              · -- internal pointer
                have val : sh (n+3) U.length (a+1)=(a+U.length)+1 := by
                  unfold sh; rw [if_neg (by omega)]; omega
                rw [val,step_snoc_succ] at hz
                cases hz
                have hy : step x m=some (H++(V₀.take (a+1-3-n)++
                    blocks (a+1) (V₀.drop (a+1-3-n)) (2^(m+1)))) := by
                  rw [e,←List.append_assoc,step_snoc_succ]
                  congr 1
                  rw [List.take_append,List.drop_append,
                    List.take_of_length_le (by omega),List.drop_of_length_le (by omega),
                    hn,List.nil_append,List.append_assoc]
                have := ih _ ⟨m,hy⟩ (V₀.take (a+1-3-n)++blocks (a+1) (V₀.drop (a+1-3-n)) (2^(m+1))) []
                  (by rw [List.append_nil]) (good_step gx hy) U gU aU
                rw [List.map_append,←blocks_map inside] at this
                have shape : (H++U++V₀.map (sh (n+3) U.length)).take (a+U.length+1-3)=
                    H++U++(V₀.take (a+1-3-n)).map (sh (n+3) U.length) := by
                  rw [List.take_append,List.take_of_length_le (by simp; omega),List.map_take]
                  congr 2
                  simp; omega
                have shape' : (H++U++V₀.map (sh (n+3) U.length)).drop (a+U.length+1-3)=
                    (V₀.drop (a+1-3-n)).map (sh (n+3) U.length) := by
                  rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                    List.nil_append]
                  congr 1
                  simp; omega
                rw [shape,shape',show a+U.length+1=a+1+U.length by omega]
                simpa [List.append_assoc] using this
              · -- pointer into the context
                have val : sh (n+3) U.length (a+1)=a+1 := by
                  unfold sh; rw [if_pos (by omega)]
                rw [val,step_snoc_succ] at hz
                cases hz
                have lt : (H.take (a+1-3)).length<n := by
                  rw [List.length_take]; omega
                have len : (H.take (a+1-3)).length+3=a+1 := by
                  rw [List.length_take]; omega
                have t : (H++U++V₀.map (sh (n+3) U.length)).take (a+1-3)=H.take (a+1-3) := by
                  rw [List.append_assoc,List.take_append_of_le_length (by omega)]
                have d : (H++U++V₀.map (sh (n+3) U.length)).drop (a+1-3)=
                    H.drop (a+1-3)++U++V₀.map (sh (n+3) U.length) := by
                  rw [List.append_assoc,List.drop_append_of_le_length (by omega),List.append_assoc]
                rw [t,d]
                have whole : H.take (a+1-3)++(H.drop (a+1-3)++U++V₀.map (sh (n+3) U.length))=
                    H++U++V₀.map (sh (n+3) U.length) := by
                  rw [List.append_assoc,←List.append_assoc (H.take _),List.take_append_drop,
                    List.append_assoc]
                have gX : Good (H.take (a+1-3)++(H.drop (a+1-3)++U++V₀.map (sh (n+3) U.length))) := by
                  rw [whole]
                  have gV := (good_append.mp (e ▸ gx)).2
                  exact good_append.mpr ⟨gU,good_map (by omega) (good_append.mp gV).1⟩
                have := iterate (H.take (a+1-3))
                  (outer _ lt (H.take (a+1-3)) rfl) _ gX (whole ▸ pre) (2^(m+1))
                rwa [len] at this
        · obtain ⟨T',hs⟩ := step_extends (H++V++T₀) p 0 (fun _=>rfl)
          have hx' : step x 0=some (H++V++(T₀++T')) := by
            rw [e,←List.append_assoc,←List.append_assoc]; simpa [List.append_assoc] using hs
          exact ih _ ⟨0,hx'⟩ V (T₀++T') rfl (good_step gx hx') U gU aU
    intro U V gU gV aU aV
    exact inner _ aV V [] (by simp) gV U gU aU

/-- Every word whose entries are root markers or addresses at least three is accessible. -/
theorem good_accessible (w : Word) : Good w→Acc (StepR step) w := by
  induction w using List.reverseRecOn with
  | nil => exact fun _=>Acc.intro _ (by rintro z ⟨m,h⟩; simp [step_nil] at h)
  | append_singleton w p ih =>
    intro g
    have gw : Good w := (good_append.mp g).1
    have aw := ih gw
    refine Acc.intro _ ?_
    rintro z ⟨m,hz⟩
    rcases g p (by simp) with rfl|p3
    · rw [step_snoc_zero] at hz
      split_ifs at hz
      cases hz
      exact aw
    · obtain ⟨a,rfl⟩ : ∃ a,p=a+1 := ⟨p-1,by omega⟩
      rw [step_snoc_succ] at hz
      cases hz
      by_cases fit : a+1-3≤ w.length
      · have len : (w.take (a+1-3)).length+3=a+1 := by rw [List.length_take]; omega
        have := iterate (w.take (a+1-3)) (concat_acc _ _ rfl) (w.drop (a+1-3))
          (by rw [List.take_append_drop]; exact gw) (by rw [List.take_append_drop]; exact aw)
          (2^(m+1))
        rwa [len] at this
      · rw [List.drop_of_length_le (by omega),blocks_nil,List.append_nil,
          List.take_of_length_le (by omega)]
        exact aw

theorem allowed_good {w : Word} (ok : Allowed w) : Good w := by
  intro x hx
  obtain ⟨j,fit,rfl⟩ := List.getElem_of_mem hx
  exact (ok j fit).elim .inl (fun h=>.inr h.1)

/-- The pointer-word calculus of A-R687–692 is well-founded. -/
theorem pointer_words_accessible : ∀ w,Allowed w→Acc (StepR step) w :=
  fun w ok=>good_accessible w (allowed_good ok)

/-- Every valid pure node chart has a rank. -/
theorem pure_ranked : ∀ P,Valid P→Pure P→Ranked P := by
  intro P v pure
  have eq := encode_decode v pure
  have ok := encode_valid_iff.mp (eq.symm ▸ v)
  exact eq ▸ (rank_iff_word ok).mpr (pointer_words_accessible _ ok)

/-- No valid pattern starts an infinite raw path that avoids M. -/
theorem beforeM_accessible : ∀ P,Valid P→Acc BeforeM P :=
  beforeM_iff_pure.mpr pure_ranked

/-- General I-1 is exactly the exclusion of recurring M on complete paths. -/
theorem general_i1_iff_noRecurringM : (∀ P,Valid P→Ranked P) ↔ NoRecurringM := by
  rw [I1_word_and_M]
  exact ⟨fun h=>h.2,fun h=>⟨pointer_words_accessible,h⟩⟩

end LogicUnity.CrossRepo.RawPointerAccessible

#print axioms LogicUnity.CrossRepo.RawPointerAccessible.pointer_words_accessible
#print axioms LogicUnity.CrossRepo.RawPointerAccessible.general_i1_iff_noRecurringM
