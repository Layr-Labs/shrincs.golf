import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_ofNat_zext8)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def guarded (r : Fin 12) : Bool := r = 5 || r = 11
def depth (r : Fin 12) : Nat := if r = 11 then 3 else 4
def offset (r : Fin 12) : Nat := ![0, 4, 8, 12, 16, 20, 25, 29, 33, 37, 41, 45] r
def capAddr (r : Fin 12) : Word := BitVec.ofNat 64 (0xfdf3f8 + 5 * (shape r.val).val)

abbrev owner (d : HMsgDecoded) (r : Fin 12) : Nat := (bgsOwner d r).addr
abbrev leaf (d : HMsgDecoded) (r : Fin 12) : Nat := selectedLeaf d r
abbrev digit (d : HMsgDecoded) (r : Fin 12) (j : Nat) : Nat := (selectedDigits d r).getD j 0
abbrev tree (d : HMsgDecoded) : Word := BitVec.ofNat 64 d.pos.val

theorem leaf_lt (d : HMsgDecoded) (r : Fin 12) : leaf d r < 16 := by
  change selectedLeaf d r < 16
  unfold selectedLeaf
  split
  · exact d.edge11.isLt.trans (by decide)
  · exact (d.edges11 _).isLt

theorem leaf_byte (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (h : RowAt s d r) :
    (s.getByte (VerifyAccBgsDecodeRoundHead.leafAddr r.val)).zeroExtend 64 = BitVec.ofNat 64 (leaf d r) :=
  by rw [h.leaf]; exact bv_ofNat_zext8 _ ((leaf_lt d r).trans (by decide))

theorem owner_byte (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (h : RowAt s d r) :
    (s.getByte (VerifyAccBgsDecodeRoundHead.ownerAddr r.val)).zeroExtend 64 = BitVec.ofNat 64 (owner d r) :=
  by rw [h.owner]; exact bv_ofNat_zext8 _ (OccOwner.Owner.addr_lt _)

theorem width_eq (r : Fin 12) : width (shape r.val) = depth r + (guarded r).toNat := by
  fin_cases r <;> decide

theorem cap_le (r : Fin 12) (j : Fin 5) : rowCap r.val j.val ≤ 12 := by
  fin_cases r <;> fin_cases j <;> decide

attribute [local irreducible] r0Digits rglDigits rgDigits rlDigits

theorem digit_le (d : HMsgDecoded) (r : Fin 12) (j : Nat) (hj : j < width (shape r.val)) :
    digit d r j ≤ rowCap r.val j := by
  fin_cases r
  · have h : j < 4 := hj
    interval_cases j
    · exact r0Digit_le d.rk0 0
    · exact r0Digit_le d.rk0 1
    · exact r0Digit_le d.rk0 2
    · exact r0Digit_le d.rk0 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 0) 0
    · exact rglDigit_le (d.rkGL 0) 1
    · exact rglDigit_le (d.rkGL 0) 2
    · exact rglDigit_le (d.rkGL 0) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 1) 0
    · exact rglDigit_le (d.rkGL 1) 1
    · exact rglDigit_le (d.rkGL 1) 2
    · exact rglDigit_le (d.rkGL 1) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 2) 0
    · exact rglDigit_le (d.rkGL 2) 1
    · exact rglDigit_le (d.rkGL 2) 2
    · exact rglDigit_le (d.rkGL 2) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 3) 0
    · exact rglDigit_le (d.rkGL 3) 1
    · exact rglDigit_le (d.rkGL 3) 2
    · exact rglDigit_le (d.rkGL 3) 3
  · have h : j < 5 := hj
    interval_cases j
    · exact rgDigit_le d.rkG5 0
    · exact rgDigit_le d.rkG5 1
    · exact rgDigit_le d.rkG5 2
    · exact rgDigit_le d.rkG5 3
    · exact rgDigit_le d.rkG5 4
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 4) 0
    · exact rglDigit_le (d.rkGL 4) 1
    · exact rglDigit_le (d.rkGL 4) 2
    · exact rglDigit_le (d.rkGL 4) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 5) 0
    · exact rglDigit_le (d.rkGL 5) 1
    · exact rglDigit_le (d.rkGL 5) 2
    · exact rglDigit_le (d.rkGL 5) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 6) 0
    · exact rglDigit_le (d.rkGL 6) 1
    · exact rglDigit_le (d.rkGL 6) 2
    · exact rglDigit_le (d.rkGL 6) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 7) 0
    · exact rglDigit_le (d.rkGL 7) 1
    · exact rglDigit_le (d.rkGL 7) 2
    · exact rglDigit_le (d.rkGL 7) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rglDigit_le (d.rkGL 8) 0
    · exact rglDigit_le (d.rkGL 8) 1
    · exact rglDigit_le (d.rkGL 8) 2
    · exact rglDigit_le (d.rkGL 8) 3
  · have h : j < 4 := hj
    interval_cases j
    · exact rlDigit_le d.rkL 0
    · exact rlDigit_le d.rkL 1
    · exact rlDigit_le d.rkL 2
    · exact rlDigit_le d.rkL 3

theorem digit_byte (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (j : Nat)
    (hj : j < width (shape r.val)) (h : RowAt s d r) :
    (s.getByte (VerifyAccBgsDecodeDigit.digitAddr r.val j)).zeroExtend 64 = BitVec.ofNat 64 (digit d r j) := by
  have hw : width (shape r.val) ≤ 5 := by fin_cases r <;> decide
  rw [h.values j hj]
  exact bv_ofNat_zext8 _ ((digit_le d r j hj).trans_lt ((cap_le r ⟨j, by omega⟩).trans_lt (by decide)))

def nodeIndex (r : Fin 12) (j : Fin 5) : Fin N_CHAIN :=
  ⟨offset r + j.val, by
    have hj := j.isLt
    have h : offset r ≤ 45 := by fin_cases r <;> decide
    change _ < 136
    omega⟩

abbrev guardNode (sig : Sig) (r : Fin 12) : NodeC := sigChainNode sig (nodeIndex r 0)

def edgeNode (sig : Sig) (r : Fin 12) (j : Nat) : NodeC :=
  sigChainNode sig (nodeIndex r ⟨(guarded r).toNat + j % 4, by
    have h : (guarded r).toNat ≤ 1 := by cases guarded r <;> decide
    omega⟩)

def guardProgram (d : HMsgDecoded) (sig : Sig) (r : Fin 12) : OracleComp HashSpec NodeC :=
  if guarded r then
    VerifyBgsRound.guard (tree d) r.val (owner d r) (leaf d r) (rowCap r.val (depth r))
      (digit d r (depth r)) (guardNode sig r)
  else pure zeroNodeC

def climb (d : HMsgDecoded) (sig : Sig) (r : Fin 12) : Nat → NodeC → OracleComp HashSpec NodeC
  | 0, cur => pure cur
  | k + 1, cur => do
    let x ← VerifyBgsRound.level (tree d) r.val (owner d r) (leaf d r) k
      (digit d r k) (edgeNode sig r k) cur (depth r - (k + 1))
    climb d sig r k x

def roundProgram (d : HMsgDecoded) (sig : Sig) (r : Fin 12)
    (child : NodeC) : OracleComp HashSpec NodeC := do
  let g ← guardProgram d sig r
  let x ← VerifyBgsRound.leaf (tree d) r.val (owner d r) (leaf d r) g child
  climb d sig r (depth r) x

def rounds (d : HMsgDecoded) (sig : Sig) : Nat → NodeC → OracleComp HashSpec NodeC
  | 0, cur => pure cur
  | n + 1, cur =>
    if h : n < 12 then roundProgram d sig ⟨n, h⟩ cur >>= rounds d sig n
    else pure cur

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
