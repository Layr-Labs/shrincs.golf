import ShrincsGolfCandidate.F139_2846.Machine.SignGlueBgsCall
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open BgsCode Requests Spec
open Rv Base Images AutoLayout WireSlots
open SignStart (stack)
open SignBgsRunLayout (prefixSlot)
open KeygenChainStep (SlotAt)
open KeygenMerkleAnswer (AnswerAt)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- BGS's portion of the unpacked signature buffer. -/
structure BgsSlots (s : MachineState) (sig : BgsSig) : Prop where
  first : ∀ j : Fin 4, SlotAt s (prefixSlot 0 j.val) (sig.bgs0 j)
  high : ∀ (r : Fin 4) (j : Fin 4),
    SlotAt s (prefixSlot ⟨r.val + 1, by have := r.isLt; omega⟩ j.val) (sig.bgsHi r j)
  guard5 : SlotAt s (prefixSlot 5 0) sig.bgs5.guard
  edge5 : ∀ j : Fin 4, SlotAt s (prefixSlot 5 (j.val + 1)) (sig.bgs5.edges j)
  low : ∀ (r : Fin 5) (j : Fin 4),
    SlotAt s (prefixSlot ⟨r.val + 6, by have := r.isLt; omega⟩ j.val) (sig.bgsLo r j)
  guard11 : SlotAt s (prefixSlot 11 0) sig.bgsL.guard
  edge11 : ∀ j : Fin 3, SlotAt s (prefixSlot 11 (j.val + 1)) (sig.bgsL.edges j)
  siblingC : SlotAt s (chainAddr 49) sig.uPath0
  siblingsM : ∀ j : Fin 4,
    AuthNodeAt s (merkleAddr ⟨j.val, by have := j.isLt; change _ < 36; omega⟩) (sig.uPath j)

structure BgsReturned (t : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted)
    (b : BgsSig × BitVec 256) (c : ExecCost) : Prop where
  time : c.cycles < 10_000_000_000
  pc : t.pc = 0x1278#64
  frame : MainFrame t sk msg
  pos : t.getMem digest = BitVec.ofNat 64 (digestOf a).pos.val
  cached : CachedAt t a
  authLow : t.getReg .x21 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).1
  authHigh : t.getReg .x23 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).2
  signature : BgsSlots t b.1
  answer : AnswerAt t b.2

structure HtEntry (t : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted)
    (b : BgsSig × BitVec 256) : Prop where
  pc : t.pc = sign_pc_prepare_factorials
  link : t.getReg .x1 = 0x1290#64
  frame : MainFrame t sk msg
  pos : t.getMem digest = BitVec.ofNat 64 (digestOf a).pos.val
  cached : CachedAt t a
  authLow : t.getReg .x21 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).1
  authHigh : t.getReg .x23 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).2
  signature : BgsSlots t b.1
  child₀ : t.getReg .x25 = b.2.extractLsb' 0 64
  child₁ : t.getReg .x26 = b.2.extractLsb' 64 64
  child₂ : t.getReg .x27 = b.2.extractLsb' 128 64
  child₃ : t.getReg .x18 = b.2.extractLsb' 192 64

private def htInit : SymState :=
  { SymState.init with regs := RegFile.init.set .x8 (.c 0x1180#64) }

shrincs_block htCall := symRunAux {} sign_block_1278 0x1278#64 7 htInit

private theorem cache_of_mem {s t : MachineState} {a : Accepted}
    (h : CachedAt s a) (hm : t.mem = s.mem) : CachedAt t a := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [SaltAt, MachineState.getMem, hm] using h.salt
  · simpa only [TopQuotAt, MachineState.getMem, hm] using h.quotient
  · simpa only [TopPathAt, AuthNodeAt, MachineState.getMem, hm] using h.path

private theorem slots_of_mem {s t : MachineState} {b : BgsSig}
    (h : BgsSlots s b) (hm : t.mem = s.mem) : BgsSlots t b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  constructor
  · simpa only [SlotAt, MachineState.getMem, hm] using h0
  · simpa only [SlotAt, MachineState.getMem, hm] using h1
  · simpa only [SlotAt, MachineState.getMem, hm] using h2
  · simpa only [SlotAt, MachineState.getMem, hm] using h3
  · simpa only [SlotAt, MachineState.getMem, hm] using h4
  · simpa only [SlotAt, MachineState.getMem, hm] using h5
  · simpa only [SlotAt, MachineState.getMem, hm] using h6
  · simpa only [SlotAt, MachineState.getMem, hm] using h7
  · simpa only [AuthNodeAt, MachineState.getMem, hm] using h8


/-- Load the full BGS root into the four rolling-child registers and call
factorial initialization, the first routine of the hypertree phase. -/
theorem enter_ht (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted)
    (b : BgsSig × BitVec 256) (c : ExecCost) (h : BgsReturned s sk msg a b c) :
    let t := htCall.res.toState s
    Steps signImage s 6 6 t ∧ HtEntry t sk msg a b := by
  have he : htInit.toState s 0x1278#64 = s := by
    refine MachineState.ext' ?_ rfl rfl h.pc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h.frame.answerPointer.symm
  have hs := (symRunAux_sound {} signImage s sign_block_1278 0x1278#64 7 htInit
    htCall.res htCall codeAt_sign_block_1278 (by simp [htCall.res])).1
  rw [he] at hs
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.answer
  exact ⟨hs, rfl, rfl, ⟨h.frame.sp, rfl, h.frame.inputs.of_mem rfl, h.frame.savedReturn⟩, h.pos,
    cache_of_mem h.cached rfl, h.authLow, h.authHigh, slots_of_mem h.signature rfl, h₀, h₁, h₂, h₃⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
