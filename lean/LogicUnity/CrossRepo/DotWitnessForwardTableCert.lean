import LogicUnity.CrossRepo.LaverFBridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace LogicUnity.CrossRepo.DotWitnessForwardTableCert
open Proofs.III25 LogicUnity.TrackA LaverFBridge

abbrev Table := Array (Array ℕ)

def row (T : Table) (a : ℕ) : Array ℕ := T[a]!

def lookup (T : Table) (a b : ℕ) : ℕ :=
  let r:=row T a
  r[(b-1)%r.size]!

/-- A short-period table certificate. Every entry is checked just once
per literal period, including the wrap edge. -/
def RowCert (N : ℕ) (T : Table) (a : ℕ) : Prop :=
  let r:=row T a
  0<r.size ∧ lookup T a 1=a+1 ∧
  ∀ j : Fin r.size, a<r[j] ∧ r[j]≤N ∧
    r[(j.val+1)%r.size]! = lookup T r[j] (a+1)

def Cert (N : ℕ) (T : Table) : Prop :=
  (∀ b : Fin N,lookup T N (b.val+1)=b.val+1) ∧
  ∀ a : Fin N,a.val+1<N→RowCert N T (a.val+1)

def rowCheck (N : ℕ) (T : Table) (a : ℕ) : Bool :=
  let r := row T a
  decide (0<r.size) && decide (lookup T a 1=a+1) &&
  (List.range r.size).all (fun j =>
    decide (a<r[j]!) && decide (r[j]!≤N) &&
    decide (r[(j+1)%r.size]! = lookup T r[j]! (a+1)))

def check (N : ℕ) (T : Table) : Bool :=
  (List.range N).all (fun b => decide (lookup T N (b+1)=b+1)) &&
  (List.range N).all (fun a => if a+1<N then rowCheck N T (a+1) else true)

theorem rowCheck_sound {N : ℕ} {T : Table} {a : ℕ}
    (h : rowCheck N T a = true) : RowCert N T a := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro j
  have v := h.2 j.val (List.mem_range.mpr j.isLt)
  have e : (row T a)[j.val]! = (row T a)[j] := by apply getElem!_pos
  rw [e] at v
  exact ⟨v.1.1,v.1.2,v.2⟩

theorem check_sound {N : ℕ} {T : Table} (h : check N T = true) : Cert N T := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  constructor
  · intro b
    exact h.1 b.val (List.mem_range.mpr b.isLt)
  · intro a ap
    have w := h.2 a.val (List.mem_range.mpr a.isLt)
    rw [if_pos ap] at w
    exact rowCheck_sound w

/-- Turn the cyclic certificate into the defining row equations at every
legal column, without running the recursive Laver table definition. -/
theorem equations {N : ℕ} {T : Table} (C : Cert N T) {a : ℕ} (ap : 0<a) (an : a<N) :
    lookup T a 1=a+1 ∧ ∀ b,0<b→a<lookup T a b ∧ lookup T a b≤N ∧
    lookup T a (b+1)=lookup T (lookup T a b) (a+1) := by
  let i : Fin N := ⟨a-1,by omega⟩
  have iE : i.val+1=a := by dsimp [i];omega
  have H:=C.2 i (by rw [iE];exact an)
  rw [iE] at H
  obtain ⟨p,F,R⟩:=H
  refine ⟨F,?_⟩
  intro b bp
  let j : Fin (row T a).size := ⟨(b-1)%(row T a).size,Nat.mod_lt _ p⟩
  have L : lookup T a b=(row T a)[j] := by
    unfold lookup; dsimp [j]
    apply getElem!_pos
  obtain ⟨lo,hi,e⟩:=R j
  refine ⟨by rwa [L],by rwa [L],?_⟩
  rw [L]
  unfold lookup
  dsimp only
  have eq : (b+1-1)%(row T a).size=(j.val+1)%(row T a).size := by
    dsimp [j]
    calc
      _ = ((b-1)+1)%(row T a).size := congrArg (fun x => x%(row T a).size) (by omega)
      _ = _ := (Nat.mod_add_mod _ _ _).symm
  rw [eq]
  exact e

/-- Soundness for every certified row and column, using the original
Laver table recursion, not a new assumption or a trusted external table. -/
theorem lookup_exact {N : ℕ} {T : Table} (C : Cert N T) {a b : ℕ} (ap : 0<a) (an : a≤N)
    (bp : 0<b) (bn : b≤N) : lookup T a b=value N a b := by
  suffices ∀ k a b,k=N-a→0<a→a≤N→0<b→b≤N→lookup T a b=value N a b from this _ _ _ rfl ap an bp bn
  intro k
  induction k using Nat.strong_induction_on with
  | h k IH =>
    intro a b E ap an bp bn
    rcases an.lt_or_eq with L|e
    swap
    · subst a
      have Q:=C.1 ⟨b-1,by omega⟩
      change lookup T N (b-1+1)=b-1+1 at Q
      rw [show b-1+1=b by omega] at Q
      rw [Q,(value_source N).top bp bn]
    have eq := equations C ap L
    induction b,bp using Nat.le_induction with
    | base => rw [eq.1,(value_source N).first ap L]
    | succ b bp I =>
      have H:=eq.2 b (by omega)
      have a' := H.1
      have n' := H.2.1
      have b' := H.2.2
      rw [b',IH (N-lookup T a b) (by omega) _ _ rfl (by omega) n' (by omega) (by omega),I (by omega)]
      exact ((value_source N).next ap L (by omega) (by omega)).symm

#print axioms lookup_exact
end LogicUnity.CrossRepo.DotWitnessForwardTableCert
