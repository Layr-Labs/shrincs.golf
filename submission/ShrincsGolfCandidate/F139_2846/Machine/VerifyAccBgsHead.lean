import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel (width shape)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open private word mem_word dataEnd from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

abbrev tables : List (Word × Word) :=
  [(0xfdf3f8#64, 0x0808070009090807#64), (0xfdf400#64, 0x80a070808070004#64),
    (0xfdf408#64, 0x0c080400000c0a09#64), (0xfdf410#64, 0x2d2925211d191410#64)]

theorem tables_at (s : MachineState) (hr : RodataAt verifyImage s) :
    ∀ kv ∈ tables, s.getMem kv.1 = kv.2 := by
  intro kv hk
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    exact (mem_word s hr _ (by decide) (by rw [dataBase_verify]; decide)
      (by rw [dataEnd]; decide)).trans rfl

abbrev lo := BitVec.ofNat 64

def roundHeader (d : HMsgDecoded) (r : Fin 12) : Word :=
  lo (256 * r.val + 4096 * owner d r)

def leafBits (d : HMsgDecoded) (r : Fin 12) : Word := lo (2 ^ 20 * leaf d r)
def digitPtr (r : Fin 12) : Word := digest + lo (36 + 5 * r.val)
def sigPtr (r : Fin 12) : Word := WireSlots.chainAddr (nodeIndex r 0)

def literalHeader (d : HMsgDecoded) (r : Fin 12) : Word :=
  (lo (owner d r) <<< 12) ||| lo (256 * r.val)

theorem round_header (d : HMsgDecoded) (r : Fin 12) : literalHeader d r = roundHeader d r := by
  have hr := r.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  unfold literalHeader roundHeader
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide : 12 ≤ 64) (by omega)]
  apply congrArg lo
  omega

theorem shift_lo (n k : Nat) (hk : k ≤ 64) (h : n * 2 ^ k < 2 ^ 64) :
    lo n <<< k = lo (n * 2 ^ k) := by
  simpa only [Nat.zero_add, BitVec.zero_or] using
    (bv_or_shift_eq_add (a := 0) (b := n) (k := k) (Nat.two_pow_pos k) hk h)

theorem leaf_bits (d : HMsgDecoded) (r : Fin 12) :
    (lo (leaf d r) <<< 20) = leafBits d r := by
  have hl := leaf_lt d r
  rw [shift_lo _ _ (by decide) (by omega), leafBits, Nat.mul_comm]

theorem leaf_header (d : HMsgDecoded) (r : Fin 12) :
    (leafBits d r ||| roundHeader d r) + 8#64 = w0BgsLeaf r.val (owner d r) (leaf d r) := by
  have hr := r.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  have hl := leaf_lt d r
  change _ + lo 8 = _
  rw [← leaf_bits, BitVec.or_comm, roundHeader,
    bv_or_shift_eq_add (by omega) (by decide : 20 ≤ 64) (by omega),
    bv_ofNat_add, w0BgsLeaf, Nat.mod_eq_of_lt (by omega : r.val < 16),
    Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hl]
  apply congrArg lo
  omega

structure Cursor (s : MachineState) (r : Fin 12) (child : NodeC) : Prop where
  pc : s.pc = 0x1df0#64
  count : s.getReg .x19 = lo (r.val + 1)
  size : s.getReg .x15 = 24#64
  sigBase : s.getReg .x17 = 0x2000#64
  child0 : s.getReg .x27 = (chainSlot child).1
  child1 : s.getReg .x23 = (chainSlot child).2.1
  child2 : s.getReg .x24 = (chainSlot child).2.2

structure LeafRegs (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (child : NodeC) : Prop where
  round : s.getReg .x19 = lo r.val
  depthWord : s.getReg .x9 = lo (depth r)
  last : s.getReg .x18 = if r = 11 then 1#64 else 0#64
  digitHalf : s.getReg .x20 = digest + lo (36 + r.val)
  digitStride : s.getReg .x22 = lo (4 * r.val)
  leafWord : s.getReg .x21 = leafBits d r
  header : s.getReg .x25 = roundHeader d r
  treePtr : s.getReg .x8 = digest
  capPtr : s.getMem (stack + 72#64) = capAddr r
  sigOffset : s.getMem (stack + 80#64) = lo (offset r)
  leafSlot : s.getMem (stack + 104#64) = lo (leaf d r)
  child0 : s.getReg .x27 = (chainSlot child).1
  child1 : s.getReg .x23 = (chainSlot child).2.1
  child2 : s.getReg .x24 = (chainSlot child).2.2

private def known : List (Word × Word) :=
  [(stack + 16#64, digest + 12#64), (stack + 24#64, digest + 24#64),
    (stack + 8#64, digest + 36#64), (stack + 88#64, digest)] ++ tables

private theorem known_at (s : MachineState) (hs : Saved s) (hr : RodataAt verifyImage s) :
    ∀ kv ∈ known, s.getMem kv.1 = kv.2 := by
  intro kv hk
  rw [known, List.mem_append] at hk
  rcases hk with hk | hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hs.owners
    · exact hs.leaves
    · exact hs.digits
    · exact hs.decoded
  · exact tables_at s hr kv hk

private def initial (r : Fin 12) : SymState :=
  seed [(.x2, stack), (.x19, lo (r.val + 1)), (.x15, 24#64), (.x17, 0x2000#64)] known

private def dest (r : Fin 12) : Word := if guarded r then 0x290c#64 else 0x1f44#64

shrincs_block head0 := pathRun {} verifyImage (dest 0) 80 0x1df0#64 (initial 0)
shrincs_block head1 := pathRun {} verifyImage (dest 1) 80 0x1df0#64 (initial 1)
shrincs_block head2 := pathRun {} verifyImage (dest 2) 80 0x1df0#64 (initial 2)
shrincs_block head3 := pathRun {} verifyImage (dest 3) 80 0x1df0#64 (initial 3)
shrincs_block head4 := pathRun {} verifyImage (dest 4) 80 0x1df0#64 (initial 4)
shrincs_block head5 := pathRun {} verifyImage (dest 5) 80 0x1df0#64 (initial 5)
shrincs_block head6 := pathRun {} verifyImage (dest 6) 80 0x1df0#64 (initial 6)
shrincs_block head7 := pathRun {} verifyImage (dest 7) 80 0x1df0#64 (initial 7)
shrincs_block head8 := pathRun {} verifyImage (dest 8) 80 0x1df0#64 (initial 8)
shrincs_block head9 := pathRun {} verifyImage (dest 9) 80 0x1df0#64 (initial 9)
shrincs_block head10 := pathRun {} verifyImage (dest 10) 80 0x1df0#64 (initial 10)
shrincs_block head11 := pathRun {} verifyImage (dest 11) 80 0x1df0#64 (initial 11)

private def result (r : Fin 12) : Result :=
  ![head0.res, head1.res, head2.res, head3.res, head4.res, head5.res, head6.res, head7.res, head8.res, head9.res, head10.res, head11.res] r

private theorem run_eq (r : Fin 12) :
    pathRun {} verifyImage (dest r) 80 0x1df0#64 (initial r) = some (result r) := by
  fin_cases r
  · exact head0
  · exact head1
  · exact head2
  · exact head3
  · exact head4
  · exact head5
  · exact head6
  · exact head7
  · exact head8
  · exact head9
  · exact head10
  · exact head11

private theorem start_eq (s : MachineState) (r : Fin 12) (child : NodeC)
    (hc : Cursor s r child) (hs : Saved s) (hr : RodataAt verifyImage s) :
    (initial r).toState s 0x1df0#64 = s := by
  refine MachineState.ext' ?_ ?_ rfl hc.pc.symm rfl rfl rfl rfl
  · funext reg
    cases reg <;> first | rfl | exact hs.sp.symm | exact hc.count.symm |
      exact hc.size.symm | exact hc.sigBase.symm
  · funext a
    exact seed_mem s [(.x2, stack), (.x19, lo (r.val + 1)), (.x15, 24#64), (.x17, 0x2000#64)] known (known_at s hs hr) a

private theorem path (s : MachineState) (r : Fin 12) (child : NodeC)
    (hc : Cursor s r child) (hs : Saved s) (hr : RodataAt verifyImage s) :
    let t := (result r).toState s
    Steps verifyImage s (result r).steps (result r).cycles t ∧
      (result r).steps ≤ 80 ∧ (result r).cycles ≤ 90 ∧ t.pc = dest r ∧
      t.getReg .x2 = stack ∧ MemEqOutside bodyRanges s t := by
  have hobl : (result r).st.obl = [] := by fin_cases r <;> rfl
  have h := (pathRun_sound {} verifyImage (dest r) s 80 0x1df0#64 (initial r)
    (result r) (run_eq r) (by rw [hobl]; simp)).1
  rw [start_eq s r child hc hs hr] at h
  refine ⟨h, ?_, ?_, ?_, ?_, result_frame bodyRanges known _ s ?_ (known_at s hs hr)⟩ <;>
    fin_cases r <;> first | rfl | decide

private theorem leaf_regs (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (child : NodeC)
    (hc : Cursor s r child) (hd : At s d) :
    LeafRegs ((result r).toState s) d r child := by
  have ho := owner_byte s d r (hd.round r)
  have hl := leaf_byte s d r (hd.round r)
  have h₀ : ((result r).toState s).getReg .x21 =
      (s.getByte (VerifyAccBgsDecodeRoundHead.leafAddr r.val)).zeroExtend 64 <<< 20 := by
    fin_cases r <;> rfl
  have h₁ : ((result r).toState s).getReg .x25 =
      ((s.getByte (VerifyAccBgsDecodeRoundHead.ownerAddr r.val)).zeroExtend 64 <<< 12) |||
        lo (256 * r.val) := by fin_cases r <;> rfl
  have h₂ : ((result r).toState s).getMem (stack + 104#64) =
      (s.getByte (VerifyAccBgsDecodeRoundHead.leafAddr r.val)).zeroExtend 64 := by
    fin_cases r <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [h₀, hl, leaf_bits],
    by rw [h₁, ho]; exact round_header d r, ?_, ?_, ?_, h₂.trans hl, ?_, ?_, ?_⟩ <;>
    fin_cases r <;> first | rfl | exact hc.child0 | exact hc.child1 | exact hc.child2

private theorem no_guard (s : MachineState) (r : Fin 12) (hg : guarded r = false) :
    SlotAt ((result r).toState s) guardOut zeroNodeC := by
  fin_cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
