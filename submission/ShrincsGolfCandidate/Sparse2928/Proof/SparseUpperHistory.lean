import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperExposed
import ShrincsGolfCandidate.Sparse2928.Proof.SparseActualRoots

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000

def newIssued (l : Fin 4) (t : Word) (i : Nat) (raw : BitVec 256) : Issued :=
  ⟨l,t,i,fun j => if h:j<htL l then
    extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) ⟨j,h⟩ else 0⟩

abbrev WordTable := Fin 4 → Word → Nat → Option (BitVec 256)
def Recorded (R : WordTable) (hist : List Issued) : Prop :=
  ∀ r∈hist, ∃ raw, R r.layer r.tree r.leaf=some raw ∧ r=newIssued r.layer r.tree r.leaf raw ∧
    wotsAccept r.layer (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) = true

theorem recorded_empty (R : WordTable) : Recorded R [] := fun _ e=>by cases e

theorem recorded_add (R : WordTable) (hist : List Issued) (old : Recorded R hist)
    (l : Fin 4) (t : Word) (i : Nat) (raw : BitVec 256) (found : R l t i=some raw)
    (valid : wotsAccept l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) = true) :
    Recorded R (newIssued l t i raw::hist) := by
  intro r hr
  obtain rfl|hr:= List.mem_cons.mp hr
  · exact ⟨raw,found,rfl,valid⟩
  · exact old r hr

theorem covered_word (R : WordTable) (hist : List Issued) (good : Recorded R hist)
    (l : Fin 4) (t : Word) (i : Nat) (lo hi : Word) (valid : wotsAccept l lo hi=true)
    (covered : ∀ j : Fin (htL l), ChainVisible hist l t i j (htW l-1-extractDigit l lo hi j)) :
    ∃ raw, R l t i=some raw ∧ lo=raw.extractLsb' 0 64 ∧ hi=raw.extractLsb' 64 64 := by
  have pos := (show ∀ s : Fin 4, 0<htL s by decide) l
  obtain ⟨_,_,r,hr,rl,rt,ri,_⟩:=covered ⟨0,pos⟩
  obtain ⟨raw,found,_,accepted⟩:=good r hr
  rw [rl,rt,ri] at found
  rw [rl] at accepted
  refine ⟨raw,found,wots_incomparable l valid accepted (fun j=>?_)⟩
  obtain ⟨_,_,v,hv,vl,vt,vi,start⟩:=covered j
  obtain ⟨b,eq,desc,acc⟩:=good v hv
  rw [vl,vt,vi] at eq
  have same := Option.some.inj (found.symm.trans eq)
  subst b
  rw [vl] at desc
  have sameWord : v.remaining j.val = extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j := by
    have z := congrArg (fun r : Issued => r.remaining j.val) desc
    simpa only [newIssued,j.isLt,dif_pos] using z
  rw [sameWord] at start
  have a:=extractDigit_le_w_sub_one l lo hi j
  have b:=extractDigit_le_w_sub_one l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j
  omega

/-- The canonical table is indexed by physical address and authenticated child root.
Each counter search reads the same table that the real public signer reads. -/
def firstAt (h : Hash) (root : Fin 4 → Word → Nat → BitVec 129) : WordTable :=
  fun l t i =>
    let q:= fun c=>_root_.Sparse2928.wordQ l i c t (root l t i)
    (run h (search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)).map (fun v=>h (q v.1))

theorem found_issued (h : Hash) (root : Fin 4 → Word → Nat → BitVec 129)
    (l : Fin 4) (t : Word) (i c : Nat) (ds : Fin (htL l)→Nat) (child : BitVec 129)
    (canonical : child=root l t i)
    (searched : run h (search (fun n=>_root_.Sparse2928.wordQ l i n t child)
      (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=some (c,ds)) :
    let raw := h (_root_.Sparse2928.wordQ l i c t child)
    firstAt h root l t i=some raw ∧
    wotsAccept l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64)=true ∧
    ∀ j : Fin (htL l), (newIssued l t i raw).remaining j.val=ds j := by
  subst child
  have fit := (found h _ _ _ 0 c ds searched).2.2
  dsimp only [readDigits] at fit
  dsimp only
  constructor
  · dsimp only [firstAt]
    rw [searched];rfl
  · split at fit
    next a =>
      obtain rfl:=Option.some.inj fit
      refine ⟨a,fun j=>?_⟩
      simp [newIssued]
    next => contradiction

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.covered_word
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.found_issued
