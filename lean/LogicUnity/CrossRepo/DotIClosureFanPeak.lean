import LogicUnity.CrossRepo.DotIClosureFanOne

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Least cut for unbounded finite negative height. -/
def HeightsUnbounded (A : Ω→Prop) (D : Ω→ℕ→Prop) (t : Ω) :=
  ∀ n,∃ b<t,A b ∧ ¬D b n

structure HeightPeak (A : Ω→Prop) (D : Ω→ℕ→Prop) (q t : Ω) : Prop where
  le : t≤q
  unbounded : HeightsUnbounded A D t
  bounded : ∀ r<t,∃ n,∀ b≤r,A b→D b n
  tail : ∀ r<t,∀ n,∃ b<t,r<b ∧ A b ∧ ¬D b n
  no_prev : ∀ r,¬r⋖t

theorem height_peak {A : Ω→Prop} {D : Ω→ℕ→Prop} {q : Ω}
    (mono : ∀ b n m,n≤m→D b n→D b m) (fin : ∀ b,A b→∃ n,D b n)
    (unb : HeightsUnbounded A D q) : ∃ t,HeightPeak A D q t := by
  classical
  let S := {t | HeightsUnbounded A D t}
  let t := wellFounded_lt.min S ⟨q,unb⟩
  have ht : HeightsUnbounded A D t := wellFounded_lt.min_mem S _
  have le : t≤q := wellFounded_lt.min_le (s:=S) unb
  have bd (r : Ω) (rt : r<t) : ∃ n,∀ b≤r,A b→D b n := by
    have h : ¬HeightsUnbounded A D r := fun e=>wellFounded_lt.not_lt_min S e rt
    unfold HeightsUnbounded at h
    push Not at h
    obtain ⟨n,j⟩:=h
    by_cases ar : A r
    · obtain ⟨m,k⟩:=fin r ar
      refine ⟨max n m,?_⟩
      intro b br a
      rcases br.lt_or_eq with u|rfl
      · exact mono _ _ _ (le_max_left ..) (j _ u a)
      · exact mono _ _ _ (le_max_right ..) k
    exact ⟨n,fun b br a=>j _ (br.lt_of_ne (fun e=>ar (e ▸ a))) a⟩
  have tail (r : Ω) (rt : r<t) (n : ℕ) : ∃ b<t,r<b ∧ A b ∧ ¬D b n := by
    obtain ⟨m,k⟩:=bd r rt
    obtain ⟨b,bt,a,no⟩:=ht (max m n)
    have rb : r<b := lt_of_not_ge fun h=>no (mono _ _ _ (le_max_left ..) (k _ h a))
    exact ⟨b,bt,rb,a,fun h=>no (mono _ _ _ (le_max_right ..) h)⟩
  exact ⟨t,le,ht,bd,tail,fun r e=>by
    obtain ⟨b,bt,rb,_,_⟩:=tail r e.1 0
    exact e.2 rb bt⟩

/-- An explicit increasing sequence witnessing both types of cofinality:
height escapes every finite budget and positions escape every lower bound. -/
theorem HeightPeak.sequence {A : Ω→Prop} {D : Ω→ℕ→Prop} {q t : Ω}
    (p : HeightPeak A D q t) (mono : ∀ b n m,n≤m→D b n→D b m) :
    ∃ B : ℕ→Ω,StrictMono B ∧
      (∀ n,B n<t ∧ A (B n) ∧ ¬D (B n) n) ∧
      (∀ r<t,∃ N,∀ n≥N,r<B n) := by
  classical
  let start := (p.unbounded 0).choose
  have hs := (p.unbounded 0).choose_spec
  let nxt (r : {b // b<t}) (n : ℕ) := (p.tail r r.property n).choose
  have hn (r : {b // b<t}) (n : ℕ) := (p.tail r r.property n).choose_spec
  let B : ℕ→{b // b<t} := fun n=>Nat.rec (⟨start,hs.1⟩ : {b // b<t})
    (fun i r=>⟨nxt r (i+1),(hn r (i+1)).1⟩) n
  have rel (n : ℕ) : (B n).val<(B (n+1)).val := by
    change (B n).val<nxt (B n) (n+1)
    exact (hn (B n) (n+1)).2.1
  have ok (n : ℕ) : A (B n).val ∧ ¬D (B n).val n := by
    cases n with
    | zero=>exact hs.2
    | succ n=>exact (hn (B n) (n+1)).2.2
  refine ⟨fun n=>(B n).val,strictMono_nat_of_lt_succ rel,fun n=>⟨(B n).property,(ok n).1,(ok n).2⟩,?_⟩
  intro r rt
  obtain ⟨m,k⟩:=p.bounded r rt
  refine ⟨m,fun n mn=>lt_of_not_ge fun br=>(ok n).2 (mono _ _ _ mn (k _ br (ok n).1))⟩

/-- Terminal one-coordinate height fans have a least limit of valid
answers with an increasing sequence leaving every finite proof height. -/
theorem singleton_peak {xs : List Ω} {l : ℕ} {a c q : Ω}
    (fin : ∀ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] →
      ∃ n,OneDepth c n (extendPair xs l a b) (l+1))
    (unb : ∀ n,∃ b<q,Answer (BelowR Fact c) (xs++[c]) l [a] [b] ∧
      ¬OneDepth c n (extendPair xs l a b) (l+1)) :
    ∃ t,HeightPeak (fun b=>Answer (BelowR Fact c) (xs++[c]) l [a] [b])
      (fun b n=>OneDepth c n (extendPair xs l a b) (l+1)) q t :=
  height_peak (fun _ _ _ nm h=>OneDepth.mono nm h) fin unb

#print axioms height_peak
#print axioms HeightPeak.sequence
#print axioms singleton_peak
end LogicUnity.CrossRepo.DotIClosureLinked
