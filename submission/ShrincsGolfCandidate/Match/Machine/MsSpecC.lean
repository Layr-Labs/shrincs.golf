import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # `MsSpec3` with the registers that the search may change as a parameter (`MsSpecC.lean`)

`MsSpecC callerClob` is `MsSpec3`. The tree routine of sign reloads `s0 … s9` from its own frame right after the search; the
tree routine of keygen restores `ra` only, and the top level of keygen reads no saved register after it. So nobody reads the
`s0 … s11` that the search of keygen leaves: it saves `ra` instead of thirteen registers and meets `MsSpecC msKG`, which is
all that the tree routine of keygen asks of it (`TreeT.tree_runK`). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- What the search of keygen may change: the caller-saved registers and `s0 … s11`. -/
abbrev msKG : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- `MsSpec3`, where the search may change the registers `cl`. -/
def MsSpecC (cl : List Reg) (image : Image) (pc : Word) (scan : Bool := false) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCycles scan k + t.hard) (fun u r cst =>
      Ret s u cl [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCycles scan k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

/-- What the search of keygen may change: `msKG` and `sp`, which it does not restore (it does not return). -/
abbrev msKGX : List Reg := .x2 :: msKG

/-- `Ret` with the place `rp s` where the routine goes on instead of `ra`. -/
def RetR (rp : MachineState → Word) (s t : MachineState) (clob : List Reg) (rs : List (Nat × Nat)) : Prop :=
  t.pc = rp s ∧ RegsPreserved clob s t ∧ MemEqOutside rs s t

/-- `MsSpecC` for a search that goes on at `rp s` when it is done (`MsSpecC` is `rp s = ra`). -/
def MsSpecR (rp : MachineState → Word) (cl : List Reg) (image : Image) (pc : Word) (scan : Bool := false) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCycles scan k + t.hard) (fun u r cst =>
      RetR rp s u cl [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCycles scan k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

theorem MsSpecR.toC {image : Image} {pc : Word} {cl : List Reg} {scan : Bool} (h : MsSpecR (fun s => s.getReg .x1 &&& ~~~1#64) cl image pc scan) : MsSpecC cl image pc scan := h

theorem MsSpecC.spec3 {image : Image} {pc : Word} (h : MsSpecC callerClob image pc) : MsSpec3 image pc := h
theorem MsSpec3.specC {image : Image} {pc : Word} (h : MsSpec3 image pc) : MsSpecC callerClob image pc := h

end ShrincsGolfCandidate.S2769.Machine
