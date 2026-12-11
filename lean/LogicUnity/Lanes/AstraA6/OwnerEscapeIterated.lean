import LogicUnity.Lanes.AstraA6.OwnerEscapeActual

/-! A new normalized BO limit can still have several terminal
five-rows. One more E/normalization removes the final one and does
not change the retained parent owner chain. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

structure EscapeSite (d n : ℕ) where
  pre : Pat
  h : ℕ
  v : ℕ
  dh : d+2 < h
  hv : h < v
  size : pre.length+1=v
  stable : Stable pre
  chain : TerminalOwnerChain pre d n
  starts : ∃ xs, pre=([0,1,2],1)::xs

def EscapeSite.pattern {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) : Pat :=
  s.pre++[escapeLink d s.h s.v]++templateBlock s.h s.v (s.v+1) t++
    [nodeRow (s.v+1) (s.v+t.length+2)]

theorem EscapeSite.pattern_case {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) :
    Raw.case (s.pattern t)=.limit := by
  have H := escapeNormalized_case (d:=d) (h:=s.h) (v:=s.v) t 0 s.starts (by have := s.dh; have := s.hv; omega)
  simpa [EscapeSite.pattern,escapeNormalized,escapePrefix,templateBlocks] using H

theorem templateBlock_shift_above {h v w c : ℕ} (hc : h<c) (vc : v<c) (cw : c≤w)
    (t : EscapeTemplate) (s : ℕ) :
    (templateBlock h v w t).map (mapRow (sh c s))=templateBlock h v (w+s) t := by
  have A : sh c s h=h := by simp [sh,hc]
  have B : sh c s v=v := by simp [sh,vc]
  have C (i : ℕ) : sh c s (w+i)=w+s+i := by
    simp [sh,show ¬(w+i < c) by omega]
    omega
  have C0 : sh c s w=w+s := by simpa only [Nat.add_zero] using C 0
  have row (i : ℕ) (x : Option ℕ) :
    mapRow (sh c s) (templateRow h v w i x)=templateRow h v (w+s) i x := by
    cases x <;> simp only [templateRow,escapeRollFive,mapRow,List.map_cons,List.map_nil,
      A,B,C0,Nat.add_assoc,C]
  have rows (i : ℕ) : (templateRows h v w i t).map (mapRow (sh c s))=
      templateRows h v (w+s) i t := by
    induction t generalizing i with
    | nil=>rfl
    | cons x xs ih=>simp only [templateRows,List.map_cons,row,ih]
  simp only [templateBlock,List.map_cons,mapRow,A,B,C0,C,List.map_nil,rows]

theorem escapedBlocks_template_general {h v w : ℕ} (hw : h<w) (vw : v<w)
    (t : EscapeTemplate) (k : ℕ) :
    escapedBlocks w (templateBlock h v w t) k=templateBlocks h v w t k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [escapedBlocks,templateBlocks,ih,templateBlock_shift_above hw vw le_rfl,templateBlock_length]

theorem EscapeSite.E_pattern {d n : ℕ} (s : EscapeSite d n) {t : EscapeTemplate}
    (fit : TemplateFits 1 t) (m : ℕ) :
    E (s.pattern t) m=some
      (s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) t (2^m)) := by
  let U := s.pre++[escapeLink d s.h s.v]
  let B := templateBlock s.h s.v (s.v+1) t
  have len : U.length+1=s.v+1 := by
    have sz := s.size
    simp [U]
    omega
  have ltH := s.hv
  have dh := s.dh
  have pos : 0<B.length := by simp [B]
  have bd (r : Row × ℕ) (hr : r∈B) (x : ℕ) (hx : x∈r.1) :
      x≤s.v+1+B.length := by
    have H := templateBlock_bound s.hv (show s.v≤s.v+1 by omega) fit r hr x hx
    change x≤s.h ∨ (s.v≤x ∧ x≤s.v+1+B.length) at H
    omega
  have same (k : ℕ) : (suffixLayout (s.v+1) B pos bd).blocks (s.v+1) k=
      templateBlocks s.h s.v (s.v+1) t k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Layout.blocks,ih,templateBlocks]
      simp only [suffixLayout,Nat.add_sub_cancel_left,B,templateBlock_length]
      rw [templateBlock_shift_above (by omega : s.h < s.v+1) (by omega : s.v < s.v+1) le_rfl]
  have H := E_suffix len (by omega : 3≤s.v+1) pos bd (s.v+t.length+2) m
  rw [same] at H
  exact H

def EscapeSite.advance {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (k : ℕ) : EscapeSite d n where
  pre := escapePrefix s.pre d s.h s.v t k
  h := s.v+1+(t.length+2)*k
  v := s.v+(t.length+2)*(k+1)
  dh := by
    have h := s.dh
    have v := s.hv
    omega
  hv := by rw [Nat.mul_succ]; omega
  size := escapePrefix_length s.size t k
  stable := escapePrefix_stable s.size s.stable t k
  chain := by
    unfold escapePrefix
    exact (((s.chain.append _).append _).append _)
  starts := by
    obtain ⟨xs,e⟩ := s.starts
    exact ⟨xs++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) (t++[none]) k++
      templateBlock s.h s.v (s.v+1+(t.length+2)*k) t,by simp [escapePrefix,e]⟩

def EscapeSite.after {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) : ℕ→EscapeSite d n
  | 0=>s
  | k+1=>(s.advance t (k+1)).after t k

theorem EscapeSite.after_eq {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate) (k : ℕ) :
    (s.after t k).pattern t=escapeNormalized s.pre d s.h s.v t k := by
  induction k generalizing s with
  | zero=>simp [EscapeSite.after,EscapeSite.pattern,escapeNormalized,escapePrefix,templateBlocks]
  | succ k ih=>
    rw [EscapeSite.after,ih,escapeNormalized]
    rfl

/-- A single E choice followed by its transient moves drops the
rightmost five-row from the literal retained template. -/
theorem EscapeSite.strip_five {d n : ℕ} (s : EscapeSite d n) {t : EscapeTemplate}
    (fit : TemplateFits 1 (t++[none])) (m : ℕ) :
    (E (s.pattern (t++[none])) m).bind (moves (2^m+n))=
      some ((s.after t (2^m-1)).pattern t) := by
  let k := 2^m-1
  have pos : 0<2^m := by positivity
  have K : k+1=2^m := by dsimp [k]; omega
  have N : k+n+1=2^m+n := by omega
  rw [s.E_pattern fit,Option.bind_some,←N,←K,EscapeSite.after_eq]
  exact moves_escape_normalized t fit k s.dh s.hv s.size s.stable s.chain

theorem EscapeSite.strip_five_rank {d n : ℕ} (s : EscapeSite d n) {t : EscapeTemplate}
    (fit : TemplateFits 1 (t++[none])) {α : Ordinal.{0}} :
    HasRankRaw (s.pattern (t++[none])) α ↔
      ∃ f : ℕ→Ordinal.{0},
        (∀ m, HasRankRaw ((s.after t (2^(m+1)-1)).pattern t) (f m)) ∧ α=⨆ m,f m := by
  have K := s.pattern_case (t++[none])
  have H (m : ℕ) := s.strip_five fit (m+1)
  let child (m : ℕ) := s.pre++[escapeLink d s.h s.v]++
    templateBlocks s.h s.v (s.v+1) (t++[none]) (2^(m+1))
  have Eeq : ∀ m, E (s.pattern (t++[none])) (m+1)=some (child m) := fun m=>s.E_pattern fit (m+1)
  have move (m : ℕ) :
      moves (2^(m+1)+n) (child m)=some ((s.after t (2^(m+1)-1)).pattern t) := by
    simpa only [Eeq,Option.bind_some] using H m
  constructor
  · intro h
    cases h with
    | zero bad | del bad _ | succ bad _ | trans bad _ _ => rw [K] at bad; cases bad
    | lim f q _ eq ranks =>
      exact ⟨f,fun m=>(moves_rank_iff (move m)).mp
        (Option.some.inj ((eq m).symm.trans (Eeq m)) ▸ ranks m),rfl⟩
  · rintro ⟨f,ranks,rfl⟩
    exact HasRankRaw.lim f child K Eeq (fun m=>(moves_rank_iff (move m)).mpr (ranks m))

private theorem trailing_fives_fit (i k : ℕ) : TemplateFits i (List.replicate k (none : Option ℕ)) := by
  induction k generalizing i with
  | zero=>trivial
  | succ k ih=>
    rw [List.replicate_succ,TemplateFits]
    exact ih (i+1)

abbrev EscapeChoices : ℕ→Type
  | 0=>PUnit
  | k+1=>ℕ×EscapeChoices k

def EscapeSite.peelFives {d n : ℕ} (t : EscapeTemplate) :
    (k : ℕ) → EscapeSite d n → EscapeChoices k → EscapeSite d n
  | 0,s,_=>s
  | k+1,s,c=>(s.after (t++List.replicate k none) (2^(c.1+1)-1)).peelFives t k c.2

/-- Every final choice of the strip sequence must rank, and this
is sufficient. This is an equivalence for an arbitrary finite run
of trailing five-rows, not an unbounded descent assertion. -/
theorem EscapeSite.ranks_peelFives {d n : ℕ} (t : EscapeTemplate) (fit : TemplateFits 1 t) (k : ℕ) :
    ∀ s : EscapeSite d n,
      (∃ α, HasRankRaw (s.pattern (t++List.replicate k none)) α) ↔
      ∀ c : EscapeChoices k, ∃ α, HasRankRaw ((s.peelFives t k c).pattern t) α := by
  induction k with
  | zero=>
    intro s
    simp only [List.replicate_zero,List.append_nil]
    exact ⟨fun h _=>h,fun h=>h PUnit.unit⟩
  | succ k ih=>
    intro s
    let u := t++List.replicate k (none : Option ℕ)
    have H : t++List.replicate (k+1) (none : Option ℕ)=u++[none] := by
      rw [List.replicate_succ',List.append_assoc]
    rw [H]
    have Ufit : TemplateFits 1 (u++[none]) := by
      rw [←H,templateFits_append]
      exact ⟨fit,trailing_fives_fit _ _⟩
    constructor
    · rintro ⟨α,h⟩ c
      obtain ⟨f,hf,_⟩ := (s.strip_five_rank Ufit).mp h
      exact ((ih (s.after u (2^(c.1+1)-1))).mp ⟨f c.1,hf c.1⟩) c.2
    · intro h
      have ranks (m : ℕ) : ∃ α, HasRankRaw ((s.after u (2^(m+1)-1)).pattern u) α :=
        (ih (s.after u (2^(m+1)-1))).mpr (fun c=>h (m,c))
      choose f hf using ranks
      exact ⟨_,(s.strip_five_rank Ufit).mpr ⟨f,hf,rfl⟩⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.strip_five

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.ranks_peelFives
