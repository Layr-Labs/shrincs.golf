import ShrincsGolfCandidate.Wct5.Machine.GroupedSearchSim
import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyRetry
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Wire Scheme Codebook
open Images Rv Helpers CodebookHelpers GroupedVerifyRetry GroupedSearchSim

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def word (l tree leaf i : Nat) (cur : Node) (j : Nat) : Word :=
  if j=0 then BitVec.ofNat 64 (TAG_H_WOTS+(l%16)*2^8+(leaf%4096)*2^12+
      (i%2^24)*2^24+nodeHiBit cur*2^48)
  else if j=1 then BitVec.ofNat 64 tree
  else if j=2 then nodeLo0 cur
  else if j=3 then nodeLo1 cur
  else 0

def AtWords (s : MachineState) (l tree leaf i : Nat) (cur : Node) : Prop :=
  ∀ j < 8, s.getMem (ADDR_HBUF+BitVec.ofNat 64 (8*j)) = word l tree leaf i cur j

theorem words_of_query {s : MachineState} {l tree leaf i : Nat} {cur : Node}
    (src : s.getReg .x10 = ADDR_HBUF) (len : s.getReg .x11 = 64#64)
    (q : hashInput s = wireHWots l tree leaf i cur) : AtWords s l tree leaf i cur := by
  rw [hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl src len (by decide) (by decide)] at q
  intro j hj
  have eq := congrArg (fun (a : Query) => unpackWord a.2 j) q
  simpa only [wireHWots, query_word 1 le_rfl _ (by omega : j<8*1),word] using eq

theorem query_of_words {s : MachineState} {l tree leaf i : Nat} {cur : Node}
    (src : s.getReg .x10 = ADDR_HBUF) (len : s.getReg .x11 = 64#64)
    (words : AtWords s l tree leaf i cur) : hashInput s = wireHWots l tree leaf i cur := by
  rw [hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl src len (by decide) (by decide)]
  apply mkQuery_congr
  exact words

def clobbered : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x28,.x29,.x30,.x31]

def InputFrame (s t : MachineState) : Prop := ∀ a : Word, a.toNat<0x1000 → t.getMem a = s.getMem a

structure HashState (s : MachineState) (l tree leaf i : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x127c#64
  operation : s.getReg .x5 = 0#64
  src : s.getReg .x10 = ADDR_HBUF
  len : s.getReg .x11 = 64#64
  dest : s.getReg .x12 = ADDR_HOUT
  words : AtWords s l tree leaf i cur
  layer : s.getReg .x22 = BitVec.ofNat 64 l
  layer_lt : l < D_LAYERS

structure Hit (origin s : MachineState) (l tree leaf i : Nat) (cur : Node) (digits : WotsDigits) : Prop where
  pc : s.pc = 0x1288#64
  regs : RegsPreserved clobbered origin s
  frame : InputFrame origin s
  values : ∀ j : Fin 21, j.val < htL l → (s.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val)).toNat = (digits j).val
  valid : wotsValid l digits

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
