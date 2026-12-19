import LogicUnity.CrossRepo.RealizeAdmittedChart

/-!
# Joining unlabelled Qi charts at a shared address

A valid tape acts as a relation from its third point to its last point
with the first two points held fixed. Concatenating the remaining rows
with the raw shift realizes ordinary relational composition exactly.
-/

namespace LogicUnity.CrossRepo.RealizeTapeJoin

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply AppFiniteLimitTransport
open AppSingleLevelPathBudget AppSingleLevelQiEvaluator RealizeAdmittedChart
open AppSuccessorChunks (head)
open AppMixedSuffix (valid_bounded)

variable {K m c x y z t : ℕ} {P Q : Pat} {θ : ℕ → ℕ}

/-- The first two addresses stay fixed. The third address of Q is
identified with the last address of P. -/
def joinTape (P Q : Pat) : Pat :=
  P ++ (Q.drop 1).map (mapRow (sh 2 (P.length-1)))

theorem join_length (P Q : Pat) :
    (joinTape P Q).length = P.length + (Q.length-1) := by simp [joinTape]

theorem head_tail (p : Valid P) : head ++ P.drop 1 = P := by
  obtain ⟨T,rfl⟩ := p.starts
  simp [base,head]

theorem join_valid (p : Valid P) (q : Valid Q) : Valid (joinTape P Q) := by
  have v : Valid (head ++ P.drop 1) := by rwa [head_tail p]
  have w : Valid (head ++ Q.drop 1) := by rwa [head_tail q]
  have s := RawTransientClosure.valid_concat v w
  rw [head_tail p,List.length_drop] at s
  exact s

theorem sh_join (p : Valid P) (q : Valid Q) :
    sh 2 (P.length-1) (Q.length+1) = (joinTape P Q).length+1 := by
  have := p.base_len
  have := q.base_len
  rw [join_length,sh,if_neg (by omega)]
  omega

theorem sh_two (p : Valid P) : sh 2 (P.length-1) 2 = P.length+1 := by
  have := p.base_len
  rw [sh,if_neg (by decide)]
  omega

structure Diagram (K : ℕ) (P : Pat) (θ : ℕ → ℕ) : Prop where
  valid : Valid P
  good : Good K θ (P.length+1)
  rows : ∃ ws, Rows K θ P ws

theorem of_chart (C : Chart K m P) : Diagram K P C.theta :=
  ⟨C.valid,C.good,_,C.rows⟩

theorem Diagram.lining (D : Diagram K P θ) : Lined K (θ 0) 1 (θ 1) (θ 2) := by
  obtain ⟨ws,r⟩ := D.rows
  have a := D.valid.base_len
  obtain ⟨w,⟨_,e⟩,b⟩ := rebase D.valid r D.good le_rfl (by omega)
  exact ⟨_,⟨D.good.mono (by decide) (by omega),rfl⟩,w,e,b 0 (by simp),b 1 (by simp)⟩

theorem Diagram.chart (D : Diagram K P θ) (h : Lined K (θ 0) m (θ 1) (θ 2)) :
    ∃ C : Chart K m P, C.theta = θ := by
  obtain ⟨ws,r⟩ := D.rows
  obtain ⟨w,e⟩ := rows_last_exists r D.valid
  exact ⟨⟨D.valid,θ,D.good,ws,r,w,e,h⟩,rfl⟩

theorem split (p : Valid P) (q : Valid Q) (D : Diagram K (joinTape P Q) θ) :
    Diagram K P θ ∧ Diagram K Q (θ ∘ sh 2 (P.length-1)) := by
  let d := P.length-1
  let ψ := θ ∘ sh 2 d
  have a := p.base_len
  have b := q.base_len
  have e := sh_join p q
  obtain ⟨ws,R⟩ := D.rows
  unfold joinTape at R
  obtain ⟨r,s⟩ := R.split
  have g : Good K θ (P.length+1) := D.good.restrict (by rw [join_length];omega)
  refine ⟨⟨p,g,_,r⟩,q,⟨?_,?_⟩,?_⟩
  · intro i j l m
    exact D.good.mono (RawStableCopy.shift_mono _ _ l)
      ((RawStableCopy.shift_mono _ _).monotone m |>.trans_eq e)
  · rw [Function.comp_apply,e]
    exact D.good.active
  · obtain ⟨w,h⟩ := rebase p r g (show 2 ≤ P.length+1 by omega) le_rfl
    have f : Rows K ψ head [w] := by
      refine .cons ?_ .nil
      change AppFiniteSourceSupply.Row K w [ψ 0,ψ 1,ψ 2] 1
      have eq : ψ 2 = θ (P.length+1) := congrArg θ (sh_two p)
      rw [eq]
      exact h
    have t := f.append (rows_unshift s)
    rw [head_tail q] at t
    exact ⟨_,t⟩

def combined (n : ℕ) (θ ψ : ℕ → ℕ) (i : ℕ) :=
  if i ≤ n+1 then θ i else ψ (i-(n-1))

theorem join_diagram {ψ : ℕ → ℕ} (A : Diagram K P θ) (B : Diagram K Q ψ)
    (f₀ : θ 0 = ψ 0) (f₁ : θ 1 = ψ 1) (link : θ (P.length+1) = ψ 2) :
    Diagram K (joinTape P Q) (combined P.length θ ψ) := by
  let χ := combined P.length θ ψ
  have a := A.valid.base_len
  have b := B.valid.base_len
  have e := sh_join A.valid B.valid
  have old (i) (hi : i ≤ P.length+1) : χ i = θ i := if_pos hi
  have new (j) : χ (sh 2 (P.length-1) j) = ψ j := by
    by_cases h : j < 2
    · rw [sh,if_pos h,old _ (by omega)]
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
      · exact f₀
      · exact f₁
    rw [sh,if_neg h]
    by_cases j2 : j = 2
    · rw [j2,show 2+(P.length-1) = P.length+1 by omega,old _ le_rfl,link]
    · unfold χ combined
      rw [if_neg (by omega),Nat.add_sub_cancel]
  have high (i) (h : P.length+1 < i) : χ i = ψ (i-(P.length-1)) := if_neg h.not_ge
  refine ⟨join_valid A.valid B.valid,⟨?_,?_⟩,?_⟩
  · intro i j l m
    change χ i < χ j
    rw [join_length] at m
    by_cases small : j ≤ P.length+1
    · rw [old i (l.le.trans small),old _ small]
      exact A.good.mono l small
    rw [high j (by omega)]
    by_cases left : i ≤ P.length+1
    · rw [old _ left]
      exact (A.good.le left le_rfl).trans_lt
        (link.trans_lt (B.good.mono (by omega) (by omega)))
    rw [high i (by omega)]
    exact B.good.mono (by omega) (by omega)
  · change χ _ < K
    rw [←e,new]
    exact B.good.active
  · obtain ⟨us,U⟩ := A.rows
    obtain ⟨vs,V⟩ := B.rows
    have v : Rows K ψ (head ++ Q.drop 1) vs := by rw [head_tail B.valid];exact V
    have L := U.agree (valid_bounded A.valid) old
    have R : Rows K χ ((Q.drop 1).map (mapRow (sh 2 (P.length-1)))) (vs.drop head.length) := by
      have u := v.split.2
      generalize Q.drop 1 = S at u ⊢
      generalize vs.drop head.length = w at u ⊢
      induction u with
      | nil => exact .nil
      | @cons r z S w h _ ih =>
        refine .cons ?_ ih
        change AppFiniteSourceSupply.Row K z ((r.1.map (sh 2 (P.length-1))).map χ) r.2
        rw [List.map_map,show χ ∘ sh 2 (P.length-1) = ψ from funext new]
        exact h
    exact ⟨_,L.append R⟩

def Through (K : ℕ) (P : Pat) (c x y z : ℕ) :=
  ∃ θ, Diagram K P θ ∧ θ 0 = c ∧ θ 1 = x ∧ θ 2 = y ∧ θ (P.length+1) = z

theorem compose (p : Valid P) (q : Valid Q) :
    Through K (joinTape P Q) c x y z ↔
      ∃ u, Through K P c x y u ∧ Through K Q c x u z := by
  constructor
  · rintro ⟨θ,D,a,b,y₀,z₀⟩
    obtain ⟨A,B⟩ := split p q D
    exact ⟨_,⟨θ,A,a,b,y₀,rfl⟩,_,B,a,b,congrArg θ (sh_two p),
      (congrArg θ (sh_join p q)).trans z₀⟩
  · rintro ⟨u,⟨θ,A,a,b,r,s⟩,⟨ψ,B,a',b',r',s'⟩⟩
    refine ⟨_,join_diagram A B (a.trans a'.symm) (b.trans b'.symm) (s.trans r'.symm),
      a,b,?_,?_⟩
    · unfold combined
      rw [if_pos (by have := p.base_len;omega),r]
    · have := p.base_len
      have := q.base_len
      unfold combined
      rw [join_length,if_neg (by omega),show P.length+(Q.length-1)+1-(P.length-1) =
        Q.length+1 by omega,s']

end LogicUnity.CrossRepo.RealizeTapeJoin

#print axioms LogicUnity.CrossRepo.RealizeTapeJoin.join_valid
#print axioms LogicUnity.CrossRepo.RealizeTapeJoin.split
#print axioms LogicUnity.CrossRepo.RealizeTapeJoin.join_diagram
#print axioms LogicUnity.CrossRepo.RealizeTapeJoin.compose
