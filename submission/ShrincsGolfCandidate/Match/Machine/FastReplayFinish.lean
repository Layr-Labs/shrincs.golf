import ShrincsGolfCandidate.Match.Machine.FastReplayTrace

/-! Universal boot postcondition for the compact verifier. The checkpoint
witnesses in FastReplayTrace must be accepted by the Lean kernel. -/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def FastReplayTabsAt (s : MachineState) : Prop :=
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
  RodataAt s

private def fastFrameOK (p : Addr × E) : Bool :=
  match p.1.base with
  | none => decide (0xffe4f0 ≤ p.1.off.toNat)
  | some _ => false

private theorem fastFrameChecked : fastReplayEnd.2.mem.all fastFrameOK = true := by
  decide +kernel

private theorem fastFrameSound (s : MachineState) (p : Addr × E)
    (h : p ∈ fastReplayEnd.2.mem) : 0xffe4f0 ≤ (p.1.eval s).toNat := by
  have hh := List.all_eq_true.mp fastFrameChecked p h
  rcases p with ⟨⟨b, o⟩, v⟩
  cases b with
  | none => simpa [fastFrameOK, Addr.eval] using hh
  | some e => simp [fastFrameOK] at hh

private theorem fastEndPC : fastReplayEnd.1 = VF_PC_unpack_sig := by decide +kernel
private theorem fastEndX1 : fastReplayEnd.2.regs.get .x1 = .c 0x1004#64 := by decide +kernel
private theorem fastEndX2 : fastReplayEnd.2.regs.get .x2 = .c (BitVec.ofNat 64 RO_R0) := by decide +kernel

private theorem fastEndR0 : ∀ i < 32,
    readMem {} ⟨none, BitVec.ofNat 64 (0xffe4f0 + 8 * i)⟩ fastReplayEnd.2.mem =
      some (.c (bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)), []) := by decide +kernel
private theorem fastEndR1 : ∀ i < 32,
    readMem {} ⟨none, BitVec.ofNat 64 (0xffe5f0 + 8 * i)⟩ fastReplayEnd.2.mem =
      some (.c (bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)), []) := by decide +kernel
private theorem fastEndR14 : ∀ i < 32,
    readMem {} ⟨none, BitVec.ofNat 64 (0xffe6f0 + 8 * i)⟩ fastReplayEnd.2.mem =
      some (.c (bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)), []) := by decide +kernel
private theorem fastEndMT : ∀ i < 32,
    readMem {} ⟨none, BitVec.ofNat 64 (0xfff970 + 8 * i)⟩ fastReplayEnd.2.mem =
      some (.c (bytesToWordLE ((mtBytes.drop (8 * i)).take 8)), []) := by decide +kernel
private theorem fastEndRO : ∀ i < 178,
    readMem {} ⟨none, BitVec.ofNat 64 (RODATA_LO + 8 * i)⟩ fastReplayEnd.2.mem =
      some (.c (roWords.getD i 0), []) := by decide +kernel

theorem fastReplayEndTables (s : MachineState) :
    FastReplayTabsAt (fastReplayEnd.2.toState s fastReplayEnd.1) := by
  exact ⟨fun i hi => fastReplayRead s _ _ _ _ (fastEndR0 i hi),
    fun i hi => fastReplayRead s _ _ _ _ (fastEndR1 i hi),
    fun i hi => fastReplayRead s _ _ _ _ (fastEndR14 i hi),
    fun i hi => fastReplayRead s _ _ _ _ (fastEndMT i hi),
    fun i hi => fastReplayRead s _ _ _ _ (fastEndRO i hi)⟩

/-- All 14151 instructions (including dispatch), for every message, public key
and signature. Low memory is framed, not checked on sample inputs. -/
theorem fastReplayVerifyBoot (msg : Message) (pk : PublicKey) (sig : Sig) :
    ∃ u, Steps verifyImage (initialState vfSub .verify (msg, pk, sig)) 14151 14151 u ∧
      u.pc = VF_PC_unpack_sig ∧ u.getReg .x1 = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      PkInMem u pk ∧ MsgInMem u msg ∧ readBuffer u 80 S_BYTES = sig ∧
      FastReplayTabsAt u ∧ ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := by
  let s := initialState vfSub .verify (msg, pk, sig)
  let s1 := replayEntry.res.toState s
  let u := fastReplayEnd.2.toState s1 fastReplayEnd.1
  obtain ⟨_, _, hpk, hmsg, hsig, _, hz⟩ := fast_verify_init msg pk sig
  have hs : Steps verifyImage s 14151 14151 u :=
    fastReplayExecution msg pk sig fastReplayEnd.1 fastReplayEnd.2 fastReplayExact
  have hu_low : ∀ a : Word, a.toNat < RO_R0 → u.getMem a = s.getMem a := by
    intro a ha
    exact (fastReplayFrame s1 _ _ (fastFrameSound s1) a ha).trans (show s1.getMem a = s.getMem a from rfl)
  refine ⟨u, hs, fastEndPC, ?_, ?_, ?_, ?_, ?_, fastReplayEndTables s1, ?_⟩
  · simp only [u, SymState.toState_getReg, fastEndX1, E.eval]
  · simp only [u, SymState.toState_getReg, fastEndX2, E.eval]
  · exact ⟨(hu_low _ (by decide)).trans hpk.1, (hu_low _ (by decide)).trans hpk.2⟩
  · intro i hi
    exact (hu_low _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_R0; omega)).trans (hmsg i hi)
  · have hrb : readBuffer u 80 S_BYTES = readBuffer s 80 S_BYTES := by
      unfold readBuffer
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      have hlt := Finset.mem_range.mp hi
      simp only [S_BYTES] at hlt
      obtain ⟨q, b, hb, hq⟩ : ∃ q b, b < 8 ∧ 80 + i = 8 * q + b :=
        ⟨(80 + i) / 8, (80 + i) % 8, by omega, by omega⟩
      have hgb : ∀ st : MachineState, st.getByte (BitVec.ofNat 64 (80 + i)) =
          extractByte (st.getMem (BitVec.ofNat 64 (8 * q))) b := fun st => by
        have e := bv_ofNat_toNat_of_lt (n := 8 * q) (by omega)
        have h := getByte_aligned_eq st (BitVec.ofNat 64 (8 * q)) (by rw [e]; omega) 0 b hb (by rw [e]; omega)
        rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
        simpa [hq] using h
      rw [hgb u, hgb s, hu_low _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_R0; omega)]
    exact hrb.trans hsig
  · intro a hlo hhi
    exact (hu_low a hhi).trans (hz a hlo (by unfold RO_R0 at hhi; unfold FAST_DATA_BASE; omega))

end ShrincsGolfCandidate.S2769.Machine
