import LogicUnity.CrossRepo.WideNativeReachableCapsules

/-! A completed capsule is a literal atom in an older
head window, not erased history. This tail language keeps
the full closed capsules when a later call copies them. -/
namespace LogicUnity.CrossRepo.WideOuterHeadTail

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideNativeCapsuleCopies WideNativeCapsuleCountdown
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even replica_length)
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideWarmRibbon (X_head)
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

inductive Symbol
  | first
  | capsule (q : ℕ)
  deriving DecidableEq, Repr

def Symbol.weight : Symbol→ℕ
  | .first => 0
  | .capsule q => q+1

def Symbol.width : Symbol→ℕ
  | .first => 1
  | .capsule q => 2+q

structure Head where
  a : ℕ
  s : ℕ
  t : ℕ
  g : ℕ
  l : ℕ
  p : ℕ
  old : 3<a
  firstOrder : s<t
  firstBelow : t+2<a
  leadOrder : g<l
  leadCut : l+1<p
  leadBelow : p<a

def Head.rows (H : Head) (j : ℕ) : Symbol→Pat
  | .first => [firstRow H.s H.t H.a j]
  | .capsule q => [firstRow H.s H.t H.a j,lead H.g H.l H.p H.a j (j+1)]++
      replicas H.s H.t j (j+2) q

def Head.tape (H : Head) : ℕ→List Symbol→Pat
  | _,[] => []
  | j,x::w => H.rows j x++H.tape (j+x.width) w

def width (w : List Symbol) : ℕ := (w.map Symbol.width).sum

theorem row_length (H : Head) (j : ℕ) (s : Symbol) : (H.rows j s).length=s.width := by
  cases s <;> simp [Head.rows,Symbol.width,replica_length,Nat.add_comm] <;> omega

theorem tape_length (H : Head) (j : ℕ) (w : List Symbol) : (H.tape j w).length=width w := by
  induction w generalizing j with
  | nil => rfl
  | cons x w ih =>
    simp only [Head.tape,List.length_append,row_length,ih,width,List.map_cons,List.sum_cons]

theorem tape_append (H : Head) (j : ℕ) (w z : List Symbol) :
    H.tape j (w++z)=H.tape j w++H.tape (j+width w) z := by
  induction w generalizing j with
  | nil => simp [Head.tape,width]
  | cons x w ih =>
    simp only [List.cons_append,Head.tape,ih,List.append_assoc,width,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem rows_even (H : Head) (j : ℕ) (x : Symbol) :
    ∀ r∈H.rows j x,suitable r.1=false := by
  cases x with
  | first => simp [Head.rows,firstRow,X_head,suitable]
  | capsule q =>
    intro r hr
    simp only [Head.rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl|rfl)|tail
    · simp [firstRow,X_head,suitable]
    · simp [lead,suitable]
    · exact replica_even _ _ _ _ _ _ tail

theorem tape_even (H : Head) (j : ℕ) (w : List Symbol) :
    ∀ r∈H.tape j w,suitable r.1=false := by
  induction w generalizing j with
  | nil => simp [Head.tape]
  | cons x w ih =>
    intro r hr
    rcases List.mem_append.mp hr with first|rest
    · exact rows_even H j x r first
    · exact ih (j+x.width) r rest

theorem tape_stable {P : Pat} (s : Stable P) (H : Head) (j : ℕ) (w : List Symbol) :
    Stable (P++H.tape j w) := stable_even_suffix s (tape_even H j w)

def phaseHead {h d : ℕ} (F : Phase h d) : Head :=
  ⟨F.a,F.s,F.t,F.g,F.l,F.p,F.old,F.firstOrder,F.firstBelow,F.leadOrder,F.leadCut,F.leadBelow⟩

theorem phaseHead_copy {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    phaseHead (F.copy q b)=phaseHead F := rfl

theorem rows_band {h d : ℕ} (F : Phase h d) (q : ℕ) :
    (phaseHead F).rows F.j (.capsule q)=F.band q := rfl

theorem tape_replicate_snoc (H : Head) (j : ℕ) (b : ℕ) (x : Symbol) :
    H.tape j (List.replicate (b+1) x)=
      H.tape j (List.replicate b x)++H.rows (j+x.width*b) x := by
  have eq : List.replicate (b+1) x=List.replicate b x++[x] := by
    simp only [List.replicate_add,List.replicate_one]
  rw [eq,tape_append]
  have len : width (List.replicate b x)=x.width*b := by simp [width,Nat.mul_comm]
  simp [Head.tape,len]

theorem phase_blocks {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    (F.layout q).blocks F.j b=(phaseHead F).tape F.j (List.replicate b (.capsule q)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Layout.blocks,ih,tape_replicate_snoc]
    congr 1
    have e : (F.layout q).width=(Symbol.capsule q).width := band_length F q
    change (F.band q).map (mapRow (sh F.j (F.j+(F.layout q).width*b-F.j)))=_
    rw [Nat.add_sub_cancel_left,shift_band]
    change (phaseHead (F.copy q b)).rows (F.copy q b).j (.capsule q)=_
    rw [phaseHead_copy,show (F.copy q b).j=F.j+(F.layout q).width*b from rfl,e]

theorem phase_prefix {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    (F.copy q b).prefixRows=F.prefixRows++
      (phaseHead F).tape F.j (List.replicate b (.capsule q)) := by
  change F.prefixRows++(F.layout q).blocks F.j b=_
  rw [phase_blocks]

def gate (H : Head) (P : Pat) (w : List Symbol) : Pat :=
  (P++H.tape (P.length+1) w)++[nodeRow H.a (P.length+width w+1)]

theorem gate_snoc (H : Head) (P : Pat) (w : List Symbol) (x : Symbol) :
    gate H P (w++[x])=(P++H.tape (P.length+1) w)++
      H.rows (P.length+1+width w) x++[nodeRow H.a (P.length+width w+x.width+1)] := by
  have e : width (w++[x])=width w+x.width := by simp [width]
  simp only [gate,tape_append,e,Head.tape,List.append_nil,List.append_assoc,Nat.add_assoc]

end LogicUnity.CrossRepo.WideOuterHeadTail
