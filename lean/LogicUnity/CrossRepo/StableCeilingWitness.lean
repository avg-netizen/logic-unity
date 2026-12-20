import LogicUnity.CrossRepo.StableCeilingTerminal

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

/-!
# Exact witnesses at one stable tape

The reduced M sources have bounded terminal width, share a single
bound on their canonical ranks, and have completions obtained by
actual calls from the same stable ranked tape. The low and high
sides agree on a completed initial segment of an arbitrary earlier
opening, and on the completion of the reduced source prefix.
-/

structure Witness (P U Z : Pat) (t : Row × ℕ) (Q : Pat) (a y : O) : Prop where
  valid : Valid (Z++[t])
  lower : 2 ≤ Z.length
  kind : Raw.case (Z++[t])=.M
  image : M (Z++[t])=some Q
  irreducible : Critical Z t Q
  width : t.1.length ≤ P.length+2
  rank : HasRankRaw Q y
  profile : Profile Q (4*P.length) (5*P.length+2)
  low : Reaches (canonical P) (canonical (Z++[t]))
  absorbed : canonical U <+: canonical Z
  jump : a+ε₀<y
  below : y<stableSup

theorem Witness.prefix_valid (g : Witness P U Z t Q a y) : Valid Z := by
  have h := g.valid.dropLast (by have := g.lower;simp;omega)
  rwa [List.dropLast_concat] at h

theorem Witness.common (g : Witness P U Z t Q a y) :
    canonical Z <+: canonical (Z++[t]) ∧ canonical Z <+: Q := by
  have e := g.image
  unfold M at e
  obtain ⟨B,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have keep := copied_preserves h
  rw [List.dropLast_concat] at keep
  exact ⟨canonical_prefix g.valid g.prefix_valid (List.prefix_append ..),
    canonical_prefix (copied_valid g.valid h) g.prefix_valid keep⟩

theorem Witness.unstable (g : Witness P U Z t Q a y) (r : HasRankRaw (canonical P) a) :
    ¬ Stable (Z++[t]) := by
  intro st
  obtain ⟨b,l,h⟩ := rank_below_reaches r g.low
  rw [←stable_fixed st (canonical_path _)] at h
  exact (le_self_add.trans_lt g.jump).not_ge
    ((hasRankRaw_unique (.trans g.kind g.image g.rank) h).trans_le l)

theorem Witness.single (g : Witness P U Z t Q a y) (r : HasRankRaw (canonical P) a) (st : Stable Z) :
    suitable t.1=true ∧ ¬Triv (Z++[t]) t ∧
    canonical (Z++[t]) = fullcomp (Z++[t]) (Z.length+1) ∧
    ∃ z ≤ a, HasRankRaw (fullcomp (Z++[t]) (Z.length+1)) z := by
  have b := g.unstable r
  have p := terminal_failure g.valid st b
  have e := single_completion g.valid st b
  refine ⟨p.1,p.2,e,?_⟩
  rw [←e]
  exact rank_below_reaches r g.low

theorem Witness.internal (g : Witness P U Z t Q a y) (bad : ¬Stable Z) :
    ¬ Affine (Z++[t]) ∧
      (∃ j, j < Z.length ∧ cutLo t ≤ j+1 ∧ j+1 < cutHi t ∧ ¬ReadyAt Z j) ∧
      (∀ i, i < Z.length → ¬ReadyAt Z i → cutLo t ≤ i+1 ∧ i+1 < cutHi t) :=
  g.irreducible.moving g.valid g.lower g.kind g.image bad

theorem witness_at (c : Crossing P w f) (r : HasRankRaw (canonical P) a)
    (l : x<stableSup) (n : ℕ) :
    ∃ Z t Q y, Witness P (w n) Z t Q a y ∧ x<y := by
  obtain ⟨m,le,R,Q,y,z,s,k,o,v,_,_,_,_,e,low,_,_,gap,l',b⟩ :=
    c.loss r (max_lt l (c.small n)) n
  have p : ReflTransGen BeforeM R P := s.tail ⟨⟨m,c.child m⟩,by rw [c.lim];decide⟩
  have bound := (basic_profile c.valid).from c.valid v (before_from c.valid p)
  have profile := output_profile c.valid (show FirstMExit P Q from ⟨R,p,k,o⟩)
  obtain ⟨xx,ff⟩ := max_lt_iff.mp l'
  have vn := raw_call_valid c.valid (c.child n)
  have keep := (high_preserves (raw_call_valid c.valid (c.child m))
    vn (c.nested le) (c.ranks n) s k o e ff).1
  rcases nil_or_last R with h|⟨X,u,rfl⟩
  · have a := v.base_len;rw [h] at a;contradiction
  rw [List.dropLast_concat] at keep
  have len := vn.base_len.trans keep.length_le
  obtain ⟨Z,t,g,d,width,_,kind,img,hit⟩ := critical_exists v len k o
  have vu : Valid X := v.prefix (vn.starts.trans keep) (List.prefix_append ..)
  have incl := canonical_prefix vu vn keep
  rw [canonical_same vu d] at incl
  rw [canonical_same v g] at low
  have sz := width.trans_le (bound.width _ (by simp))
  exact ⟨Z,t,Q,y,⟨completes_valid g v,len.trans (length_mono d),kind,img,hit,sz,e,profile,
    low,incl,gap,b⟩,xx⟩

def Family (P : Pat) (w : ℕ → Pat) (a : O) (F : Pat → Row × ℕ → Prop) : Prop :=
  ∀ x < stableSup, ∀ n, ∃ m ≥ n, ∃ Z t Q y, Witness P (w m) Z t Q a y ∧ x<y ∧ F Z t

theorem family_split (c : Crossing P w f) (r : HasRankRaw (canonical P) a)
    (F : Pat → Row × ℕ → Prop) : Family P w a F ∨ Family P w a (fun Z t => ¬ F Z t) := by
  by_cases h : Family P w a F
  · exact .inl h
  right
  unfold Family at h
  push Not at h
  obtain ⟨x,l,n,fail⟩ := h
  intro u h k
  obtain ⟨Z,t,Q,y,g,bynd⟩ := witness_at c r (max_lt l h) (max n k)
  obtain ⟨left,right⟩ := max_lt_iff.mp bynd
  exact ⟨_,le_max_right ..,Z,t,Q,y,g,right,fail _ (le_max_left ..) _ _ _ _ g left⟩

theorem gap_split (gap : stableSup<allRankSup) :
    ∃ P w f a, Crossing P w f ∧ HasRankRaw (canonical P) a ∧ a<stableSup ∧
      (Family P w a (fun Z _ => Stable Z) ∨ Family P w a (fun Z _ => ¬Stable Z)) := by
  obtain ⟨P,w,f,a,c,r,l⟩ := gap_iff_ranked_crossing.mp gap
  exact ⟨P,w,f,a,c,r,l,family_split c r (fun Z _ => Stable Z)⟩

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.Witness.common
#print axioms LogicUnity.CrossRepo.StableCeiling.Witness.unstable
#print axioms LogicUnity.CrossRepo.StableCeiling.Witness.single
#print axioms LogicUnity.CrossRepo.StableCeiling.Witness.internal
#print axioms LogicUnity.CrossRepo.StableCeiling.witness_at
#print axioms LogicUnity.CrossRepo.StableCeiling.family_split
#print axioms LogicUnity.CrossRepo.StableCeiling.gap_split

