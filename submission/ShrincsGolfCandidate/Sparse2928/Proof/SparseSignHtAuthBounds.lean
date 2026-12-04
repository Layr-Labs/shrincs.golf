import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtPairHash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedLoad
namespace ShrincsGolfCandidate.Sparse2928.SignHtAuth
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
def src (i:Nat):Word:=SignHtPairHash.slot i
def field (l:Fin 4) (h:Fin 10) : Fin 180 :=
  ⟨(SignTreeEntry.cursor l+htL l+h.val)%180,Nat.mod_lt _ (by decide)⟩
def sibling (i:Fin 1024) (h:Fin 10) := (i.val/2^h.val)^^^1
def outputBase (l:Fin 4):Word:=W (0xffe178+24*(SignTreeEntry.cursor l+htL l))
def inputReg:=pin SymState.init .x29 0xff7c98
shrincs_block lookup:=symRunAux {} (Images.signCode.drop 1421) 0x2634 2 (pin SymState.init .x2 SignHtWalk.sp)
shrincs_block indexer:=pathRun {} Images.signImage 0x2664 10 0x263c inputReg
shrincs_block read:=pathRun {} Images.signImage 0x2674 4 0x2664 SymState.init
shrincs_block save:=pathRun {} Images.signImage 0x2680 3 0x2674 SymState.init

theorem idx_math (i:Fin 1024) (h:Fin 10) :
    let x:=(BinOp.eval (.w .sra) (W i.val) (W h.val) ^^^ 1) <<< (32:Nat)
    0xff7c98+((x >>> (27:Nat))-(x >>> (29:Nat)))=src (sibling i h) :=by
  fin_cases h <;> revert i <;> decide +kernel

theorem length_math (h:Fin 10):(W h.val <<< (5:Nat))-(W h.val <<< (3:Nat))=W (24*h.val) :=by revert h;decide +kernel
theorem dest_math (l:Fin 4) (h:Fin 10) (hh:h.val<htH l):outputBase l+W (24*h.val)=lane (field l h) 0 :=by revert l h;decide +kernel
theorem source_valid (i:Fin 1024) (h:Fin 10):let a:=src (sibling i h);accessValid (a+0) 8=true ∧ accessValid (a+8) 8=true ∧ accessValid (a+16) 8=true :=by
  fin_cases h <;> revert i <;> decide +kernel

end ShrincsGolfCandidate.Sparse2928.SignHtAuth
