-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); it replaces bruce-104's PR 1025 version (compact verifier entry and scaled dictionary arithmetic, 10,508 bytes) together with its header line; verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the dictionary pass ends at 0x1c80; prepare words 0..5 sit in dead words of ht_verify; the start-up takes 114,159 steps (was 114,157).
-- Modified 2026-12-18 (Yukon, verify tramp): the decoder setup starts at 0x1960 and takes one more step (7,333); the handoff is at 0x18d0; the start-up takes 114,157 steps (was 114,155).
-- Modified 2026-12-18 (Yukon, verify foldhole): the decoder starts at 0x3454; the fold-stream body is installed at 0x20e4 inside the routines.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the disk is at 0xfffc40 (rank part at 0xfffd48), the decoder at 0x3478; the start-up takes 114,155 steps; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): the disk (264-byte fold payload, rank part at 0xfffc78) is at 0xfffb70; the tape passes take 7,332 steps (dictionary 4,613); the start-up takes 112,567 steps; the payload is at 0xfffb70; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the disk is at 0xfffa60 (fold payload, eight zero bytes, rank part at 0xfffc78), the decoder at 0x3470; the start-up takes 110,714 steps; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the disk is at 0xfffa10, the decoder at 0x3448, the rank part at 0xfffc20 after the tape passes; the start-up takes 110,720 steps; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the disk (fold payload and `RankBoot.vsgCompact`) is at 0xfff990, the decoder at 0x3408; after the tape passes (5,479 steps) the rank part is at 0xfffba0; the start-up takes 110,729 steps; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk is the fold payload and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfff910; the decoder starts at 0x33e4; the start-up takes 110,789 steps (was 111,761).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
import ShrincsGolfCandidate.Match.Machine.VdpInstall
import ShrincsGolfCandidate.Match.Machine.VTapeIndex
import ShrincsGolfCandidate.Match.Machine.VTapeDict

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

namespace Survive

open NttBoot

set_option maxHeartbeats 2500000

private theorem vdp_at : CodeAt verifyImage VF_PC_boot Vdp.synthCode := by
  have code : bootWords = Vdp.synthCode := by decide +kernel
  rw [← code]
  exact codeAt_boot

/-- The fold-stream body and its exit jump sit in words 8..16 of the packed-key routine,
which its jump at word 7 skips. -/
private theorem fold_at : CodeAt verifyImage 0x20e4 (FoldStream.bodyCode ++ Vdp.foldExit) := by
  have link := CodeAt.sub codeAt_routines 1019 9 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 1019).take 9 = FoldStream.bodyCode ++ Vdp.foldExit by decide +kernel] at link
  exact link

/-- The boot handoff sits in the dead words 182..185 of bgs_verify. -/
private theorem handoff_at : CodeAt verifyImage 0x18d0 Vdp.handoffCode := by
  have link := CodeAt.sub codeAt_routines 502 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 502).take 4 = Vdp.handoffCode by decide +kernel] at link
  exact link

/-- The first three decoder setup words and the jump back sit in the dead words 218..221 of bgs_verify. -/
private theorem setup_at : CodeAt verifyImage 0x1960 VTape.Index.setupHead := by
  have link := CodeAt.sub codeAt_routines 538 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 538).take 4 = VTape.Index.setupHead by decide +kernel] at link
  exact link

/-- Prepare words 0..2 and their jump sit in the dead words 177..180 of ht_verify. -/
private theorem prepA_at : CodeAt verifyImage 0x1c80 Vdp.prepareA := by
  have link := CodeAt.sub codeAt_routines 738 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 738).take 4 = Vdp.prepareA by decide +kernel] at link
  exact link

/-- Prepare words 3..5 and the jump back sit in the dead words 214..217 of ht_verify. -/
private theorem prepB_at : CodeAt verifyImage 0x1d14 Vdp.prepareB := by
  have link := CodeAt.sub codeAt_routines 775 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 775).take 4 = Vdp.prepareB by decide +kernel] at link
  exact link

private theorem vdp_keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

/-- Reconstruct the table loader's input. The index pass ends before the
stored payload. The dictionary pass starts immediately after the index
output and stops at its end pointer, below the compact rank data (Yukon Y1: which now
sits higher, at 0xfffd48 since Yukon Y3; Yukon Y5: the dictionary pass is a nibble decoder). -/
private theorem tape_restore {u : MachineState}
    (pc : u.pc = 0x1960) (sp : u.getReg .x2 = W 0xfffc40)
    (blank : Vdp.Blank u)
    (ld : DataAt (VTape.payload ++ RankBoot.vsgCompact) 0xfffc40 u) :
    ∃ w, Steps verifyImage u 7333 7333 w ∧ w.pc = 0x1c80 ∧
      w.getReg .x2 = W 0xfff630 ∧ Vdp.Blank w ∧
      DataAt FoldStream.src 0xfff630 w ∧ DataAt RankBoot.vsgCompact 0xfffd48 w ∧
      MemEqOutside [(0xfff630,0xfffb20)] u w := by
  obtain ⟨tape,ranks⟩ := DpBoot.split_data (b := 0xfffd48) ld
    (by rw [VTape.payload_length]) (by rw [VTape.payload_length])
  obtain ⟨v,uv,vp,vs,v10,v28,idx,vm⟩ :=
    VTape.index_run setup_at codeAt_indices pc sp tape
  have packet : DataAt VTape.payload 0xfffc40 v := by
    apply Vdp.keep_data tape _ (by rw [VTape.payload_length]; decide)
    intro x lo _
    exact vm x (by simp; omega)
  obtain ⟨w,vw,wp,ws,dict,wm⟩ :=
    VTape.dict_run codeAt_dictionary vp vs v10 v28 packet
  have frame : MemEqOutside [(0xfff630,0xfffb20)] u w := by
    intro x hx
    simp at hx
    exact (wm x (by simp; omega)).trans (vm x (by simp; omega))
  have fresh : Vdp.Blank w := by
    intro q hq hlt
    have qnat : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    exact (frame (W q) (by simp only [List.mem_singleton,forall_eq]; rw [qnat]; omega)).trans (blank q hq hlt)
  have len : (wordsLE (FoldStream.cells.take 55)).length = 440 := by
    rw [wordsLE_length,List.length_take,FoldStream.cells_len,Nat.min_eq_left (by decide)]
  have idx' : DataAt (wordsLE (FoldStream.cells.take 55)) 0xfff630 w := by
    apply Vdp.keep_data idx _ (by rw [len]; decide)
    intro x _ hi
    rw [len] at hi
    exact wm x (by simp; omega)
  have fold : DataAt FoldStream.src 0xfff630 w := by
    have both := joinData idx' dict (by rw [len]) (by rw [len])
    unfold wordsLE at both
    rw [← List.flatMap_append,List.take_append_drop] at both
    exact both
  have packed : DataAt RankBoot.vsgCompact 0xfffd48 w := by
    apply Vdp.keep_data ranks _ (by rw [RankBoot.vsgCompact_len]; decide)
    intro x lo _
    exact frame x (by simp; omega)
  exact ⟨w,uv.trans vw,wp,ws,fresh,fold,packed,frame⟩

/-- Recover the old logical verifier data. The compact image has a higher
load address. Below the scratch region, all initial zeroes are preserved. -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 114159 114159 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ RodataAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc, hr, hpk, hmsg, hsig, hro, hzero⟩ := verify_init msg pk sig
  let u := surviveEntry.res.toState s
  have he := symRun_sound surviveEntry codeAt_entry s hpc
    (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have blank : Vdp.Blank u := by
    intro a ha hb
    change s.getMem (W a) = _
    apply hzero
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
  have packet : DataAt (VTape.payload ++ RankBoot.vsgCompact) 0xfffc40 u := by
    intro i hi
    exact hro i hi
  obtain ⟨w,uw,wp,ws,fresh,load,packed,decoded⟩ := tape_restore (u := u) rfl hr blank packet
  obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩ :=
    Vdp.restore (Vdp.schedule vdp_at fold_at handoff_at prepA_at prepB_at) (s := w) wp ws fresh load packed
  have hs : MemEqOutside [(0xfe05f0,0x1000000)] s t := by
    intro a ha
    have before : t.getMem a = w.getMem a := frame a ha
    simp at ha
    exact before.trans (decoded a (by simp; omega))
  have eq (a : Word) (h : a.toNat < 0xfe05f0) : t.getMem a = s.getMem a :=
    hs a (by simp [h])
  refine ⟨t,(he.trans uw).trans ht,hentry,hra,hsp,
    ⟨(eq _ (by decide)).trans hpk.1,(eq _ (by decide)).trans hpk.2⟩,?_,?_,?_,?_⟩
  · intro i hi
    have l : (BitVec.ofNat 64 (48+8*i)).toNat < 0xfe05f0 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (eq _ l).trans (hmsg i hi)
  · exact (vdp_keep_sig hs (by simp) (by simp)).trans hsig
  · unfold RodataAt
    rw [DpBoot.original]
    exact data
  · intro a lo hi
    exact (eq a hi).trans (hzero a lo (by unfold diskBase;omega))

end Survive
end ShrincsGolfCandidate.S2769.Machine
