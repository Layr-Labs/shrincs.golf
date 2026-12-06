import ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgMain
import ShrincsGolfCandidate.F139_2846.Machine.SignGlueCache
import ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open BgsCode DigitsCarry Requests Spec
open Rv Base Images AutoLayout SignTopHeap
open SignStart (stack Inputs)
open KeygenMerkleAnswer (AnswerAt)
open SignDecodeHMsgFields (At)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def SaltAt (s : MachineState) (salt : Salt) : Prop :=
  s.getMem 0x2cc0#64 = saltLo salt ∧ s.getMem 0x2cc8#64 = saltHi salt ∧
    s.getMem 0x2cd0#64 = BitVec.ofNat 64 (saltTop1 salt)

structure MainFrame (s : MachineState) (sk : SecretKey) (msg : Message) : Prop where
  sp : s.getReg .x2 = stack
  answerPointer : s.getReg .x8 = 0x1180#64
  inputs : Inputs s sk msg
  savedReturn : s.getMem 0xfff718#64 = 0x1008#64

structure PreludeHit (s : MachineState) (a : Accepted) : Prop where
  pc : s.pc = 0x11a4#64
  answer : AnswerAt s a.answer
  saltLow : s.getReg .x25 = saltLo a.salt
  saltHigh : s.getReg .x20 = saltHi a.salt
  saltBit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 a.salt)
  cache : CacheAt s 8 1 a.cache

structure PreludeReturned (t : MachineState) (sk : SecretKey) (msg : Message)
    (r : Option Accepted) (c : ExecCost) : Prop where
  time : c.cycles < 8_000_000_000
  result : match r with
    | none => t.pc = 0x1008#64 ∧ t.getReg .x10 = 1#64
    | some a => MainFrame t sk msg ∧ PreludeHit t a

abbrev digestOf (a : Accepted) : HMsgDecoded := decodeHMsg a.answer

private def stackInit : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block decodeCall := symRunAux {} sign_block_11a4 0x11a4#64 8 stackInit

private theorem stackInit_eq (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    stackInit.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

theorem fixedStores {r : Result} (s : MachineState) (lo hi : Nat)
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
      decide (lo ≤ kv.1.off.toNat ∧ kv.1.off.toNat < hi)) = true) :
    MemEqOutside [(lo, hi)] s (r.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk addr hout he
  have hh := List.all_eq_true.mp h kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hnil := Option.isNone_iff_eq_none.mp hh.1
  have he' : addr = kv.1.off := by simpa [Addr.eval, hnil] using he
  rw [he'] at hout
  have ho := hout (lo, hi) (by simp)
  omega

theorem call_decode (s : MachineState) (a : Accepted) (hp : PreludeHit s a)
    (hsp : s.getReg .x2 = stack) :
    let t := decodeCall.res.toState s
    Steps signImage s 7 7 t ∧ t.pc = sign_pc_decode_hmsg ∧ t.getReg .x1 = 0x11c0#64 ∧
      t.getReg .x10 = SignDecodeHMsgEntry.digest ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x19 = 0x3000#64 ∧
      SaltAt t a.salt ∧ AnswerAt t a.answer ∧
      MemEqOutside [(0x2cc0, 0x2cd8)] s t := by
  have hs := (symRunAux_sound {} signImage s sign_block_11a4 0x11a4#64 8 stackInit
    decodeCall.res decodeCall codeAt_sign_block_11a4 (by simp [decodeCall.res])).1
  rw [stackInit_eq s _ hp.pc hsp] at hs
  exact ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, ⟨hp.saltLow, hp.saltHigh, hp.saltBit⟩,
    hp.answer, fixedStores s 0x2cc0 0x2cd8 rfl⟩

private abbrev decodeRanges := [(0x2cc0, 0x2cd8)] ++ SignDecodeHMsgEntry.frames

private theorem keep_cache {s t : MachineState} {a : Accepted}
    (h : CacheAt s 8 1 a.cache) (hm : MemEqOutside decodeRanges s t) :
    CacheAt t 8 1 a.cache := by
  intro d hd j hj
  apply node_at_of_frame (h d hd j hj)
  intro n hn
  have hrow := cache_contains (i := 1) hj n (by omega)
  have hbound := bound_row (show 8 - d ≤ 8 by omega) (by decide : (1 + 1) * 2 ^ 8 ≤ 512)
  have hi : 1 * 2 ^ (8 - d) + j < 512 := by
    rw [Nat.add_mul, Nat.one_mul] at hbound
    omega
  have ⟨hl, hh⟩ := row_in_cache hrow hbound
  apply hm
  rw [cacheAddress_toNat hi n (by omega)]
  intro r hr
  simp only [decodeRanges, SignDecodeHMsgEntry.frames, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> omega

theorem decode (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted)
    (hf : MainFrame s sk msg) (hh : PreludeHit s a) :
    ∃ t n c, Steps signImage s n c t ∧ c < 12007 ∧ t.pc = 0x11c0#64 ∧
      MainFrame t sk msg ∧ t.getReg .x19 = 0x3000#64 ∧ At t (digestOf a) ∧
      SaltAt t a.salt ∧ CacheAt t 8 1 a.cache := by
  obtain ⟨hs, hp, hra, harg, hsp, hx8, hx19, hSalt, hAnswer, hm⟩ := call_decode s a hh hf.sp
  let u := decodeCall.res.toState s
  have hu := hf.inputs.of_frame hm (by decide) (by decide) (by decide)
  obtain ⟨t, n, c, ht, hc, hpc, hd, hr, hMem⟩ := SignDecodeHMsgMain.decode_hmsg_spec
    u a.answer hp hsp harg hAnswer hu.rodata (by rw [hra]; decide)
  have hAll := hm.append hMem
  refine ⟨t, 7 + n, 7 + c, hs.trans ht, by omega, hpc.trans hra,
    ⟨(hr .x2 (by decide)).trans hsp, (hr .x8 (by decide)).trans (hx8.trans hf.answerPointer),
      hf.inputs.of_frame hAll (by decide) (by decide) (by decide),
      (hAll _ (by decide)).trans hf.savedReturn⟩, (hr .x19 (by decide)).trans hx19, hd,
    ⟨(hMem _ (by decide)).trans hSalt.1, (hMem _ (by decide)).trans hSalt.2.1,
      (hMem _ (by decide)).trans hSalt.2.2⟩, keep_cache hh.cache hAll⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
