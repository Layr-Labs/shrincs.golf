import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest treeEntry)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (shape)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn (fixedStoresFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (ownerAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

def capBase (r : Fin 12) : Word := BitVec.ofNat 64 (0xfffb24 + 5 * shape r.val)

def leafHeader (r o i : Nat) : Word := BitVec.ofNat 64 (256 * r + 4096 * o + 1048576 * i)

theorem leafHeader_succ (r o i : Nat) :
    leafHeader r o (i + 1) = leafHeader r o i + 0x100000#64 := by
  calc
    leafHeader r o (i + 1) = BitVec.ofNat 64 (256 * r + 4096 * o + 1048576 * i + 1048576) :=
      congrArg (BitVec.ofNat 64) (by omega)
    _ = _ := (bv_ofNat_add (256 * r + 4096 * o + 1048576 * i) 1048576).symm

theorem leafHeader_leaf (r o i : Nat) (hr : r < 12) (ho : o < 256) (hi : i < 16) :
    leafHeader r o i + 8#64 = w0BgsLeaf r o i := by
  calc
    leafHeader r o i + 8#64 = BitVec.ofNat 64 (256 * r + 4096 * o + 1048576 * i + 8) :=
      bv_ofNat_add (256 * r + 4096 * o + 1048576 * i) 8
    _ = w0BgsLeaf r o i := by
      unfold w0BgsLeaf
      rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hi]
      exact congrArg (BitVec.ofNat 64) (by omega)

theorem leafHeader_prf (r o i : Nat) (hr : r < 12) (ho : o < 256) (hi : i < 16) :
    leafHeader r o i + 1#64 = w0PrfBgs r o i := by
  calc
    leafHeader r o i + 1#64 = BitVec.ofNat 64 (256 * r + 4096 * o + 1048576 * i + 1) :=
      bv_ofNat_add (256 * r + 4096 * o + 1048576 * i) 1
    _ = w0PrfBgs r o i := by
      unfold w0PrfBgs
      rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hi]
      exact congrArg (BitVec.ofNat 64) (by omega)

private def isRound (r k : Nat) : Word := if r = k then 1#64 else 0#64

structure Classified (s : MachineState) (r : Fin 12) : Prop where
  depth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val)
  last : s.getReg .x10 = isRound r.val 11
  guarded : s.getReg .x11 = isRound r.val 5

theorem entry_classifies (s : MachineState) (r : Fin 12)
    (hr : s.getReg .x11 = BitVec.ofNat 64 r.val) :
    Classified (treeEntry.res.toState s) r := by
  constructor <;> simp only [Result.toState_getReg, treeEntry.res, RegFile.get, E.eval, BinOp.eval,
    hr] <;> fin_cases r <;> rfl

private def init (r : Nat) : SymState := by
  let rf := RegFile.init.set .x2 (.c treeStack)
  let rf := rf.set .x18 (.c (BitVec.ofNat 64 r))
  let rf := rf.set .x24 (.c digest)
  let rf := rf.set .x8 (.c (BitVec.ofNat 64 (rowDepth r)))
  let rf := rf.set .x10 (.c (isRound r 11))
  let rf := rf.set .x11 (.c (isRound r 5))
  exact { SymState.init with regs := rf }

local macro "tree_setup " id:ident r:num : command =>
  `(shrincs_block $id := pathRun {} signImage 0x2c50#64 53 0x2b6c#64 (init $r))

tree_setup setup0 0
tree_setup setup1 1
tree_setup setup2 2
tree_setup setup3 3
tree_setup setup4 4
tree_setup setup5 5
tree_setup setup6 6
tree_setup setup7 7
tree_setup setup8 8
tree_setup setup9 9
tree_setup setup10 10
tree_setup setup11 11

private def setup (r : Fin 12) : Result :=
  (![setup0.res, setup1.res, setup2.res, setup3.res, setup4.res, setup5.res,
    setup6.res, setup7.res, setup8.res, setup9.res, setup10.res, setup11.res] : Fin 12 → Result) r

private theorem certificate (r : Fin 12) :
    pathRun {} signImage 0x2c50#64 53 0x2b6c#64 (init r.val) = some (setup r) := by
  fin_cases r
  · exact setup0
  · exact setup1
  · exact setup2
  · exact setup3
  · exact setup4
  · exact setup5
  · exact setup6
  · exact setup7
  · exact setup8
  · exact setup9
  · exact setup10
  · exact setup11

private theorem smallShift (o : Nat) (ho : o < 256) :
    ((((BitVec.ofNat 64 o).truncate 32) <<< 12).signExtend 64 : Word) =
      BitVec.ofNat 64 o <<< 12 := by
  let w := ((BitVec.ofNat 64 o).truncate 32) <<< 12
  have hw : w.toNat = 4096 * o := by
    simp only [w, BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false_iff_not.mpr (by omega)
  change w.signExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hw, hm, Bool.false_eq_true, if_false, Nat.add_zero,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem header_correct (s : MachineState) (r : Fin 12) (o : Nat)
    (ho : o < 256) (howner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o) :
    ((setup r).toState s).getMem 0xfff1c8#64 = leafHeader r.val o 0 := by
  have he : ((setup r).toState s).getMem 0xfff1c8#64 =
      BitVec.ofNat 64 (256 * r.val) |||
        (((s.getMem 0xfff1f0#64).truncate 32 <<< 12).signExtend 64) := by
    fin_cases r <;> rfl
  rw [he, howner, smallShift o ho, bv_or_shift_eq_add (k := 12) (by have := r.isLt; omega)
    (by decide) (by omega)]
  unfold leafHeader
  congr 1
  omega

private theorem childOffset (o : Nat) (ho : o < 256) :
    ((BitVec.ofNat 64 o <<< 60 >>> 56) * 24#64 : Word) =
      BitVec.ofNat 64 (384 * (o % 16)) := by
  apply BitVec.eq_of_toNat_eq
  have hlo : (BitVec.ofNat 64 o <<< 60 >>> 60).toNat = o % 16 := by
    rw [bv_shl_shr_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by omega)]
    rfl
  have he : (BitVec.ofNat 64 o <<< 60 >>> 56).toNat = 16 * (o % 16) := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hlo ⊢
    omega
  simp only [BitVec.toNat_mul, he, BitVec.toNat_ofNat]
  omega

structure Prepared (s : MachineState) (r : Fin 12) (o selected : Nat) (next : Word) : Prop where
  pc : s.pc = 0x2c50#64
  stack : s.getReg .x2 = treeStack
  depth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val)
  radix : s.getReg .x9 = 139#64
  round : s.getReg .x18 = BitVec.ofNat 64 r.val
  leaf : s.getReg .x19 = 0#64
  answer : s.getReg .x20 = 0x1180#64
  leafOffset : s.getReg .x21 = 0#64
  nextChild : s.getReg .x22 = next + BitVec.ofNat 64 (384 * (o % 16))
  digestReg : s.getReg .x24 = digest
  slot : s.getReg .x26 = nodeSlot 0 + 16#64
  counter : s.getReg .x27 = 0#64
  guardFlag : s.getMem 0xfff1a0#64 = BitVec.ofNat 64 (if rowHasGuard r.val then 1 else 0)
  mask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64
  header : s.getMem 0xfff1c8#64 = leafHeader r.val o 0
  roundDigest : s.getMem 0xfff1b8#64 = digest + BitVec.ofNat 64 r.val
  owner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o
  selectedOwner : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected
  caps : s.getMem 0xfff198#64 = capBase r
  guardCap : s.getMem 0xfff1c0#64 = capBase r + BitVec.ofNat 64 (rowDepth r.val)
  digits : s.getMem 0xfff190#64 = digitAddr r.val 0
  guardDigit : s.getMem 0xfff188#64 = digitAddr r.val (rowDepth r.val)
  digestMem : s.getMem 0xfff1e8#64 = digest
  nextMem : s.getMem 0xfff1d8#64 = next

private theorem setup_saved (s : MachineState) (r : Fin 12) :
    ((setup r).toState s).getMem 0xfff1b0#64 = s.getMem 0xfff1b0#64 := by
  fin_cases r <;> rfl

/-- Initialize the leaf loop, with the cap and digit pointers for this row
and the child pointer for the owner's low nibble. -/
theorem prepare (s : MachineState) (r : Fin 12) (o selected : Nat) (next : Word)
    (ho : o < 256) (hsel : selected < 256) (hpc : s.pc = 0x2b6c#64)
    (hsp : s.getReg .x2 = treeStack) (hr : s.getReg .x18 = BitVec.ofNat 64 r.val)
    (hd : s.getReg .x24 = digest) (howner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o)
    (hnext : s.getMem 0xfff1d8#64 = next)
    (hb : s.getByte (ownerAddr r.val) = BitVec.ofNat 8 selected) (hclass : Classified s r) :
    ∃ t n c, Steps signImage s n c t ∧ n ≤ 52 ∧ c ≤ 55 ∧ Prepared t r o selected next ∧
      MemEqOutside [(0xfff188, 0xfff1f0)] s t ∧
      t.getMem 0xfff1b0#64 = s.getMem 0xfff1b0#64 := by
  let t := (setup r).toState s
  have hinit : (init r.val).toState s 0x2b6c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext reg
    cases reg <;> first | rfl | exact hsp.symm | exact hr.symm | exact hd.symm |
      exact hclass.depth.symm | exact hclass.last.symm | exact hclass.guarded.symm
  have hobl : ∀ a ∈ (setup r).st.obl, a.holds s := by
    have he : (setup r).st.obl = [] := by fin_cases r <;> rfl
    simp [he]
  have hs := (pathRun_sound {} signImage 0x2c50#64 s 53 0x2b6c#64 (init r.val)
    (setup r) (certificate r) hobl).1
  rw [hinit] at hs
  have hsteps : (setup r).steps ≤ 52 := by fin_cases r <;> decide
  have hcycles : (setup r).cycles ≤ 55 := by fin_cases r <;> decide
  have hframe : MemEqOutside [(0xfff188, 0xfff1f0)] s t :=
    fixedStoresFrame s 0xfff188 0xfff1f0 (by fin_cases r <;> rfl)
  have hc : t.getReg .x22 = next + BitVec.ofNat 64 (384 * (o % 16)) := by
    have he : t.getReg .x22 = s.getMem 0xfff1d8#64 +
        (s.getMem 0xfff1f0#64 <<< 60 >>> 56) * 24#64 := by fin_cases r <;> rfl
    rw [he, howner, hnext, childOffset o ho]
  have hb' : t.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected := by
    have he : t.getMem 0xfff1e0#64 = (s.getByte (ownerAddr r.val)).zeroExtend 64 := by
      fin_cases r <;> rfl
    rw [he, hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hnext' : t.getMem 0xfff1d8#64 = next := by
    have he : t.getMem 0xfff1d8#64 = s.getMem 0xfff1d8#64 := by fin_cases r <;> rfl
    exact he.trans hnext
  have hdata : Prepared t r o selected next := by
    constructor
    all_goals first
      | exact hc
      | exact hb'
      | exact header_correct s r o ho howner
      | exact (hframe 0xfff1f0#64 (by decide)).trans howner
      | exact hnext'
      | (fin_cases r <;> rfl)
  exact ⟨t, _, _, hs, hsteps, hcycles, hdata, hframe, setup_saved s r⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup
