-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Location
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)

namespace Emit

def three (op f g : Nat) (d x y : Reg) :=
  op + 128*d.toNat + 4096*f + 32768*x.toNat + 1048576*y.toNat + 33554432*g

def imm (op f : Nat) (d x : Reg) (n : Nat) :=
  op + 128*d.toNat + 4096*f + 32768*x.toNat + 1048576*n

def store (f : Nat) (x y : Reg) (n : Nat) :=
  35 + 128*(n%32) + 4096*f + 32768*x.toNat + 1048576*y.toNat + 33554432*(n/32)

def branch (f : Nat) (x y : Reg) (n : Nat) :=
  99 + 128*(n/2048%2) + 256*(n/2%16) + 4096*f + 32768*x.toNat + 1048576*y.toNat
    + 33554432*(n/32%64) + 2147483648*(n/4096)

def jump (d : Reg) (n : Nat) :=
  111 + 128*d.toNat + 4096*(n/4096%256) + 1048576*(n/2048%2)
    + 2097152*(n/2%1024) + 2147483648*(n/1048576)

/-- Compile the used RV64 subset. Every output word must subsequently
decode back to its source under the challenge's official decoder. -/
def raw : Instr → Nat
  | .ADD d x y => three 51 0 0 d x y
  | .SLL d x y => three 51 1 0 d x y
  | .SLTU d x y => three 51 3 0 d x y
  | .XOR d x y => three 51 4 0 d x y
  | .SRL d x y => three 51 5 0 d x y
  | .OR d x y => three 51 6 0 d x y
  | .AND d x y => three 51 7 0 d x y
  | .SUB d x y => three 51 0 32 d x y
  | .MUL d x y => three 51 0 1 d x y
  | .MULHU d x y => three 51 3 1 d x y
  | .DIVU d x y => three 51 5 1 d x y
  | .REMU d x y => three 51 7 1 d x y
  | .ADDI d x v => imm 19 0 d x v.toNat
  | .SLLI d x v => imm 19 1 d x v.toNat
  | .SLTIU d x v => imm 19 3 d x v.toNat
  | .XORI d x v => imm 19 4 d x v.toNat
  | .SRLI d x v => imm 19 5 d x v.toNat
  | .ORI d x v => imm 19 6 d x v.toNat
  | .ANDI d x v => imm 19 7 d x v.toNat
  | .LUI d v => 55 + 128*d.toNat + 4096*v.toNat
  | .LD d x v => imm 3 3 d x v.toNat
  | .LBU d x v => imm 3 4 d x v.toNat
  | .LHU d x v => imm 3 5 d x v.toNat
  | .LWU d x v => imm 3 6 d x v.toNat
  | .SD x y v => store 3 x y v.toNat
  | .SH x y v => store 1 x y v.toNat
  | .SW x y v => store 2 x y v.toNat
  | .SB x y v => store 0 x y v.toNat
  | .BEQ x y v => branch 0 x y v.toNat
  | .BNE x y v => branch 1 x y v.toNat
  | .BLT x y v => branch 4 x y v.toNat
  | .BGE x y v => branch 5 x y v.toNat
  | .BLTU x y v => branch 6 x y v.toNat
  | .BGEU x y v => branch 7 x y v.toNat
  | .JAL d v => jump d v.toNat
  | .ECALL => 115
  | .EBREAK => 0x00100073
  | _ => 0

def instruction (a : Instr) := BitVec.ofNat 32 (raw a)
def assemble (c : Code) (data : List (BitVec 8) := []) : Image := ⟨c.map instruction, data⟩

def valid (c : Code) : Bool :=
  c.all fun i => decide (asBase (instruction i) = some i)

theorem faithful {c : Code} {data : List (BitVec 8)} (ok : valid c = true) (hl : c.length ≤ 2^18) :
    Located (assemble c data) 0 c := by
  apply Located.checked hl
  change (c.map instruction).map asBase = c.map some
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ok i hi)

theorem valid_append (c d : Code) : valid (c ++ d) = (valid c && valid d) := List.all_append

end Emit

end A156.Sign

