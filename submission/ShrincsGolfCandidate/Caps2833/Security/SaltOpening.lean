import ShrincsGolfCandidate.Caps2833.Security.SaltGate
import ShrincsGolfCandidate.F5_2871.SecPlantedTransfer
import ShrincsGolfCandidate.Caps2833.Security.SaltSelect

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open F5_2871.SecPlantedTransfer F5_2871.SecPlanting F5_2871.SecFinalTransfer
open F5_2871.Spec (findCtrAux)
open Advance (Answer Counter Answers hmsgAccept)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def wire (m:Message) (x:Answer) (i:Nat) := Forest.hmsgQuery (Forest.initialSalt x^^^i) m

theorem distinct (m:Message) (x:Answer) (i j:Nat) (hi:i<2^25) (hj:j<2^25) (ne:i≠j) : wire m x i≠wire m x j := by
  intro e
  have a:=(Forest.trial_salt_lt x i hi).trans_le (by decide : Logical.ChainSize≤2^129)
  have b:=(Forest.trial_salt_lt x j hj).trans_le (by decide : Logical.ChainSize≤2^129)
  have eq:=(ForestFrame.hmsg_injective a b e).1
  have c:=congrArg (fun u=>Forest.initialSalt x ^^^ u) eq
  exact ne (by simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using c)

def costop (h:Hash) (m:Message) (x:Answer) := findCtrAux (fun i=>hmsgAccept (h (wire m x i))) (2^25) 0

/-- The signer executes its original chronological search, and its continuation
receives the original shared oracle, with every visited salt entry installed. -/
theorem open_prefix {A:Type} (E:Finset Query) (m:Message) (x:Answer) (cache:ResidualCache)
   (inside:∀i,i<2^25→wire m x i∈E) (k:Option Nat→Hash→ProbComp A) :
  𝒮[($ᵗ Words E) >>= fun t=>let h:=F5_2871.SecTransfer.extend E cache t; k (costop h m x) h] =
  𝒮[(do let tape← $ᵗ Answers
        let g:=fun i:Nat=>(cache (wire m x i)).getD (tape (Fin.ofNat _ i))
        let out:=replayPrefix (wire m x) hmsgAccept g (2^25) 0 cache
        let t←$ᵗ Words E
        k out.1 (F5_2871.SecTransfer.extend E out.2 t))] := by
  unfold costop
  rw [openPrefix E (wire m x) hmsgAccept _ 0 cache (fun i _ hi=>inside i (by simpa using hi))]
  have wire_distinct (i j:Nat) (_:0 ≤ i) (hj:j<0+2^25) (hij:i<j) : wire m x i≠wire m x j:=distinct _ _ _ _ (by omega) (by omega) (by omega)
  have sites (i j:Nat) (_:0 ≤ i) (hj:j<0+2^25) (hij:i<j) : (Fin.ofNat (2^25) i:Counter)≠Fin.ofNat (2^25) j := by
    intro eq
    have e:=congrArg Fin.val eq
    change i%(2^25)=j%(2^25) at e
    rw [Nat.mod_eq_of_lt (by omega : i<2^25),Nat.mod_eq_of_lt (by omega : j<2^25)] at e
    omega
  have law:=read_cached (wire m x) (Fin.ofNat (2^25)) hmsgAccept (2^25) 0 cache wire_distinct sites
  simp only [evalSPMF_bind,law,evalSPMF_map,bind_map_left,Function.comp_def]

#print axioms distinct
#print axioms open_prefix
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Forest.Evaluation Signer
open F5_2871.Spec (findCtrAux)
open F5_2871.SecPlantedTransfer F5_2871.SecPlanting F5_2871.SecFinalTransfer
open Advance (Answer Answers hmsgAccept)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def picked (h:Hash) (m:Message) (seed:Answer) (i:Option Nat) : Pick :=
  selected (fun j=>decode (h (wire m seed j))) (fun j=>initialSalt seed^^^j) i

theorem seek_count (h:Hash) (m:Message) (seed:Answer) :
  evalWithAnswerFn h (seekSalt ask m (initialSalt seed) 0 (2^25))=picked h m seed (costop h m seed) :=
  seek_ordered h m (initialSalt seed) 0 (2^25)

/-- The actual ordered signing search has the same joint output, subsidy-free
counter, and residual public hash as opening the cached prefix once. -/
theorem open_seek {A:Type} (E:Finset Query) (m:Message) (x:Answer) (cache:ResidualCache)
   (inside:∀i,i<2^25→wire m x i∈E) (k:Pick→Hash→ProbComp A) :
  𝒮[($ᵗ Words E) >>= fun t=>let h:=F5_2871.SecTransfer.extend E cache t; k (evalWithAnswerFn h (seekSalt ask m (initialSalt x) 0 (2^25))) h] =
  𝒮[(do let tape← $ᵗ Answers
        let g:=fun i:Nat=>(cache (wire m x i)).getD (tape (Fin.ofNat _ i))
        let out:=replayPrefix (wire m x) hmsgAccept g (2^25) 0 cache
        let t←$ᵗ Words E
        let h:=F5_2871.SecTransfer.extend E out.2 t
        k (picked h m x out.1) h)] := by
  simp only [seek_count]
  exact open_prefix E m x cache inside (fun i h=>k (picked h m x i) h)

#print axioms seek_count
#print axioms open_seek
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end
