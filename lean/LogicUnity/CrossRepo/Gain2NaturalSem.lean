import LogicUnity.CrossRepo.Gain2NaturalHer
import LogicUnity.CrossRepo.DeepRequestsSyntax

/-! A frame-reading Church semantics of the request grammar, on one base (the ordinals),
with frames read from an environment and the innermost frame read at the bottom
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NATURAL-draft.md`).

A-R1028's `sem` changes base at every zone change and reads frames through a fixed atom
family. An atom at an inner base cannot see the input of an outer forest, so only the
innermost frame can be read semantically there. Here the base never changes:

* an environment `E : List (O → O)` gives every frame as a function of the bottom
  argument (a constant for a frozen frame, `id` for the innermost one);
* a list denotes a pair: its ordinal count `ov` (a function of the bottom) and its
  Church numeral at every level, exactly as in A-R1028 for `nil`, `node` and `req`;
* a unit row is a bottom-reading numeral (`nmr`) whose count is the forest applied to the
  frame value. At its bottom `β` the unit **freezes** the environment (`freeze E β`) and
  pushes `id` for its own frame, which is the forest's input;
* a forest is a map `O → O` (its input is its frame), a body a map of forests;
* frame atoms read the environment (`atom (frm E c)`), so the innermost frame is read at
  the bottom of each atom's own application;
* `om` and `kf` denote their move results, with `kf`'s material replaced by the frame.

Every limit child is below its parent for the same reason as in A-R1028: leaf parents
are `P` applied to the child constructor (`Gain2NaturalLim`). -/
namespace LogicUnity.CrossRepo.Gain2Natural
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

/-- Frames as functions of the bottom, outermost first. -/
abbrev Env := List (O → O)

/-- Frame `c` (`0` beyond the stack). -/
def frm (E : Env) (c : ℕ) : O → O := E.getD c (fun _ => 0)

/-- The innermost frame. -/
def lastF (E : Env) : O → O := frm E (E.length - 1)

/-- Freeze every frame at the bottom `β`. -/
def freeze (E : Env) (β : O) : Env := E.map (fun f _ => f β)

/-- The base of a list with owner form `own`. -/
def fb (E : Env) : Form → O → O
  | none => fun _ => 0
  | some c => frm E c

/-- The empty forest (the `unit0` material): `v ↦ v + ω^v`. -/
noncomputable def fnil : Fn O 1 := fun v => (show O from v) + ω^(show O from v)

/-- Denotations by zone: lists carry their count and their Church numeral. -/
abbrev SemT : Zone → Type 1
  | .forest => Fn O 1
  | .body => Fn O 2
  | _ => (O → O) × ((e : ℕ) → Fn O (e+2))

/-- The copy list of `om`'s move result, `X own nil i↑`, read under the copy head,
given the Church numerals of `i` with an ordinary owner and with owner `some c`. -/
noncomputable def omK (own : Form) (E : Env) (Nn : (e : ℕ) → Fn O (e+2))
    (Nr : (e : ℕ) → Fn O (e+2)) : (e : ℕ) → Fn O (e+2) :=
  match own with
  | none => fun e G x => Nn (e+1) (P ordBase e) G x
  | some c => fun e G x => Nr (e+1) (P ordBase e) (atom (frm E c) e G) x

/-- **The denotation.** -/
noncomputable def sem : {z : Zone} → Term z → Env → Form → SemT z
  | .forest, .nil, _, _ => fnil
  | .body, .nil, E, _ => atom (lastF E) 1 (P ordBase 0)
  | .roots, .nil, _, _ => (fun _ => 0, fun _ _ x => x)
  | .kids, .nil, _, _ => (fun _ => 0, fun _ _ x => x)
  | .items, .nil, _, _ => (fun _ => 0, fun _ _ x => x)
  | .forest, .node l k, E, own => fun v =>
      (sem k E none).2 2 (P ordBase 1) (P ordBase 0) (sem l E own) v
  | .body, .node b k, E, own =>
      (sem k E none).2 3 (P ordBase 2) (P ordBase 1) (sem b E own)
  | .roots, .node i k, E, own =>
      (fun β => (sem i E own).1 β + ω^((sem k E none).1 β),
       fun e G x => (sem k E none).2 (e+1) (P ordBase e) G ((sem i E own).2 e G x))
  | .kids, .node i k, E, own =>
      (fun β => (sem i E own).1 β + ω^((sem k E none).1 β),
       fun e G x => (sem k E none).2 (e+1) (P ordBase e) G ((sem i E own).2 e G x))
  | .items, .node i k, E, own =>
      (fun β => (sem i E own).1 β + ω^((sem k E none).1 β),
       fun e G x => (sem k E none).2 (e+1) (P ordBase e) G ((sem i E own).2 e G x))
  | .forest, .req c l k, E, own => fun v =>
      (sem k E (some c)).2 2 (P ordBase 1) (atom (frm E c) 1 (P ordBase 0)) (sem l E own) v
  | .body, .req c b k, E, own =>
      (sem k E (some c)).2 3 (P ordBase 2) (atom (frm E c) 2 (P ordBase 1)) (sem b E own)
  | .roots, .req c i k, E, own =>
      (fun β => (sem i E own).1 β + ω^(frm E c β + (sem k E (some c)).1 β),
       fun e G x => (sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G)
         ((sem i E own).2 e G x))
  | .kids, .req c i k, E, own =>
      (fun β => (sem i E own).1 β + ω^(frm E c β + (sem k E (some c)).1 β),
       fun e G x => (sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G)
         ((sem i E own).2 e G x))
  | .items, .req c i k, E, own =>
      (fun β => (sem i E own).1 β + ω^(frm E c β + (sem k E (some c)).1 β),
       fun e G x => (sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G)
         ((sem i E own).2 e G x))
  | .items, .unit i l, E, own =>
      (fun β => sem l (freeze E β ++ [id]) own (fb E own β + (sem i E own).1 β),
       fun e G x => nmr (fun β => sem l (freeze E β ++ [id]) own (fb E own β + (sem i E own).1 β))
         e G x)
  | .items, .om i, E, own =>
      (fun β => omK own (freeze E β) (sem i (freeze E β) none).2 (sem i (freeze E β) own).2
          3 (P ordBase 2) (atom id 2 (P ordBase 1)) (atom id 1 (P ordBase 0)) fnil
          (fb E own β + (sem i E own).1 β),
       fun e G x => nmr (fun β => omK own (freeze E β) (sem i (freeze E β) none).2
          (sem i (freeze E β) own).2 3 (P ordBase 2) (atom id 2 (P ordBase 1))
          (atom id 1 (P ordBase 0)) fnil (fb E own β + (sem i E own).1 β)) e G x)
  | .forest, .mark l b, E, own => sem b E own (sem l E own)
  | .body, .copy b k, E, own =>
      (sem k E (some (E.length - 1))).2 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1))
        (sem b E own)
  | .forest, .kf, E, _ => fun v =>
      atom (lastF E) 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1))
        (atom (lastF E) 1 (P ordBase 0)) fnil v

/-- The root value: the Church count at level 0 against the successor, from `0`. -/
noncomputable def V (t : Roots) : O := (sem t [] none).2 0 succF zeroF

theorem V_nil : V .nil = 0 := rfl

theorem V_leaf (i : Roots) : V (.node i .nil) = V i + 1 := by
  change Order.succ (V i) = _
  exact Order.succ_eq_add_one _

end LogicUnity.CrossRepo.Gain2Natural
