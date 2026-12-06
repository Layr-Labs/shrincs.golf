import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafHash

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def body (ends : List Nat) := ends.flatMap (fun x=>[x,x/2^64])
def high (ends : List Nat) :=
  (List.range ends.length).foldl (fun acc i=>acc+(ends[i]!/2^128)*2^i) 0
def words (l lf tree : Nat) (ends : List Nat) :=
  (28+256*l+4096*lf+2^24*tree)::(body ends++List.replicate (46-(body ends).length) 0++[high ends])

theorem body_size (ends : List Nat) : (body ends).length=2*ends.length := by
  induction ends with
  | nil=>rfl
  | cons a xs ih=>simp only [body,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *;omega

theorem words_size (l lf tree : Nat) (ends : List Nat) (bound : ends.length≤23) :
    (words l lf tree ends).length=48 := by simp [words,body_size];omega

theorem pack (l lf tree : Nat) (ends : List Nat) (bound : ends.length≤23) :
    Logical.leafQuery l lf tree ends=
      (⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn (fun i : Fin 48=>(words l lf tree ends)[i.val]?.getD 0)))⟩:Query) := by
  change (⟨5,BitVec.ofNat 3072 (Logical.packWords (words l lf tree ends))⟩:Query)=_
  congr 3
  apply List.ext_getElem
  · rw [words_size _ _ _ _ bound,List.length_ofFn]
  · intro j hj hk
    rw [List.getElem_ofFn]
    simp only [List.getElem?_eq_getElem hj,Option.getD_some]

theorem logical_run (s : MachineState) (pc : s.pc=0x252c#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x6=result) (res : s.getReg .x7=22193#64) (l lf tree : Nat) (ends : List Nat)
    (bound : ends.length≤23)
    (frame : HashFrame.wordsAt s src 48 (fun i=>(words l lf tree ends)[i.val]?.getD 0)) :
    SimRun signImage s (qQuery (Logical.leafQuery l lf tree ends)) 35
      (fun t ans c=> (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 ans ∧
        t.getReg .x2=0xdffd90#64 ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ c=⟨35,826,6,1⟩) := by
  rw [pack _ _ _ _ bound]
  exact run s pc ss out res _ frame

#print axioms logical_run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
