import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.R2a.Spec

namespace ShrincsGolfCandidate.V3.CarryAuth

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv
open ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Requests

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def merged (height : Nat) (payload : Word) (node : Node) : Node :=
  (node.1 ||| (if height < 2 then payload else 0), node.2)

def read (s : MachineState) (height ptr : Nat) : Node :=
  merged height (s.getMem 0x10060) (RvCommon.nodeAt s (BitVec.ofNat 64 ptr))

theorem first_merged (l : Fin 4) (n : Node) (p : Nat) (hp : p < 2^htP l)
    (clear : ShrincsGolfCandidate.R2a.Spec.carryTarget l n = 0) :
    merged 1 (BitVec.ofNat 64 p) n = ShrincsGolfCandidate.R2a.Spec.carrySplice l n p := by
  refine Prod.ext ?_ rfl
  change n.1 ||| BitVec.ofNat 64 p = _
  have div : n.1.toNat / 2^htP l * 2^htP l = n.1.toNat := by
    have e := Nat.mod_add_div n.1.toNat (2^htP l)
    change n.1.toNat % 2^htP l = 0 at clear
    rw [clear,Nat.zero_add,Nat.mul_comm] at e
    exact e
  have fit : p + n.1.toNat / 2^htP l * 2^htP l < 2^64 := by
    have mult : 2^htP l * (2^(64-htP l)) = 2^64 := by
      fin_cases l <;> decide
    have divBound : n.1.toNat / 2^htP l < 2^(64-htP l) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm,mult]; exact n.1.isLt)
    calc
      _ < (n.1.toNat / 2^htP l + 1) * 2^htP l := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ (2^(64-htP l))*2^htP l := Nat.mul_le_mul_right _ divBound
      _ = 2^64 := by rw [Nat.mul_comm,mult]
  have part : (BitVec.ofNat 64 (n.1.toNat / 2^htP l) <<< htP l) = n.1 := by
    rw [word_shiftNat,div,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [← part,BitVec.or_comm,word_or_shift _ _ _ hp fit]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 (n.1.toNat / 2^htP l * 2^htP l + p % 2^htP l)
  rw [Nat.mod_eq_of_lt hp,Nat.add_comm]

shrincs_block firstWord := pathRun {} Images.verifyImage 0x1e24 10 0x1e20 SymState.init
shrincs_block readRest := symRunAux {} (Images.verifyCode.drop 905) 0x1e24 3 SymState.init

def state (s : MachineState) : MachineState := readRest.res.toState (firstWord.res.toState s)

theorem steps (s : MachineState) (pc : s.pc = 0x1e20) (ptr : Nat)
    (reg : s.getReg .x21 = BitVec.ofNat 64 ptr) (align : ptr % 8 = 0) (bound : ptr+16 ≤ 0x2000) :
    Steps Images.verifyImage s 11 14 (state s) := by
  let t := firstWord.res.toState s
  have small : MEMORY_BYTES = 16777216 := rfl
  have readLo : firstWord.res.obligs s := by
    simp only [firstWord.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    change accessValid (s.getReg .x21) 8 = true
    rw [reg]; exact word_access (by omega) align
  have a : Steps Images.verifyImage s 8 11 t := RvCommon.path_steps firstWord readLo (RvCommon.init_entry s pc)
  have readHi : readRest.res.obligs t := by
    simp only [readRest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,E.eval]
    change accessValid (s.getReg .x21 + BitVec.ofNat 64 8) 8 = true
    rw [reg,word_addNat]; exact word_access (by omega) (by omega)
  have b : Steps Images.verifyImage t 3 3 (state s) := RvCommon.block_steps readRest
    (RvCommon.codeAt_drop Images.verifyImage 0x1e24 905 rfl (by decide)) readHi (RvCommon.init_entry t rfl)
  exact a.trans b

theorem low (s : MachineState) (height ptr : Nat) (bound : height < 2^64)
    (hreg : s.getReg .x22 = BitVec.ofNat 64 height) (preg : s.getReg .x21 = BitVec.ofNat 64 ptr) :
    (state s).getReg .x28 = (read s height ptr).1 := by
  change (s.getMem (s.getReg .x21) ||| ((if (s.getReg .x22).ult 2 then (1:Word) else 0) * s.getMem 0x10060)) = _
  rw [hreg,preg,BitVec.ult_eq_decide,word_toNat_of_lt _ bound]
  by_cases hh : height < 2 <;> simp [read,merged,RvCommon.nodeAt,hh]

theorem high (s : MachineState) (height ptr : Nat) (preg : s.getReg .x21 = BitVec.ofNat 64 ptr) :
    (state s).getReg .x29 = (read s height ptr).2 := by change s.getMem (s.getReg .x21+8) = _; rw [preg]; rfl

end ShrincsGolfCandidate.V3.CarryAuth
