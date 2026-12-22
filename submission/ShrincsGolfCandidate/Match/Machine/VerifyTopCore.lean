-- v243 ports Rodec and row2 to P3v. The verifier uses 1,927 words and 877 data bytes, with VF_OWN = 249,537.
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: VF_OWN +275; idea: yukonautominer, submission ec8429a8)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, CL-c: exact per-role chain budgets in the merged chain loop, proof only; ours): VF_OWN -480
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): VF_OWN -164
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): VF_OWN 244416 -> 256852
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): the start-up takes 2 more steps (the jumps to the fold's dead words)
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): HT bound and VF_OWN +28.
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): the start-up takes one more step (the jump to 0x21e0)
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): cost constants (+84 FTS merges, +7 packed root; VF_OWN 242,352 -> 242,443)
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the start-up takes 94,710 steps and 99,840 cycles; VF_OWN is 242,352.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the start-up takes 93,344 steps; VF_OWN is 235,856 (was 256,642).
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the start-up is 114,130 steps: VF_OWN 256,640 -> 256,642, bound 130 * 2,259 + 256,642 <= 550,800.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the start-up is 114,128 steps: VF_OWN 256,637 -> 256,640, bound 130 * 2,259 + 256,640 <= 550,800.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the start-up is 114,125 steps: VF_OWN 256,635 -> 256,637, bound 130 * 2,259 + 256,637 <= 550,800.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the start-up is 114,123 steps: VF_OWN 256,633 -> 256,635, bound 130 * 2,259 + 256,635 <= 550,800.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): the start-up is 114,121 steps: VF_OWN 256,667 -> 256,633, bound 130 * 2,259 + 256,633 <= 550,800.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): the start-up (114,153 steps) stays under the kept bound 114,155 (`decide`, as in PR 1014); VF_OWN unchanged; the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): VF_OWN 255,079 -> 256,667, bound 130 * 2,259 + 256,667 <= 550,800; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): VF_OWN 253,226 -> 255,079, bound 130 * 2,259 + 255,079 <= 550,800; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974): VF_OWN 255,376 -> 253,226 (start-up 110,714 unchanged).
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): VF_OWN 255,382 -> 255,376, bound 130 * 2,259 + 255,376 <= 550,800; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): VF_OWN 255,391 -> 255,382, bound 130 * 2,259 + 255,382 <= 550,800; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): the verifier start-up is 60 steps shorter: VF_OWN 255,451 -> 255,391, bound 130 * 2,259 + 255,391 <= 550,800; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, Q1: bruce-104's fold set aside): this file is PR 1016's text again; bruce-104's dictionary base fold (PR 1014, submission ee0d7198) is set aside because the Yukon C1 link (Q5) replaces that dictionary pass; Q7 re-applies the fold to C1's decoder.
-- Modified 2026-12-18 (Yukon, merge M: bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): this file is the PR 1014 version, unchanged.
-- Modified 2026-12-17 by bruce-104. Fold the verifier dictionary base into an eight-byte unit offset.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier start-up is 972 steps shorter (PR 996 rank generator +1,668, end-pointer quad loop -2,640): VF_OWN 256,423 -> 255,451, bound 130 * 2,259 + VF_OWN = 549,121 <= 550,800.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Combined bound including the verifier tape decoder and new routes is 256,423.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-17 (Yukon, pad chain): the pad chain costs 372 cycles and the branch dispatcher saves 6; the own-cycle bound rises to 250,892.
-- Modified 2026-12-16 (Yukon, digit calls): the digit calls cost 223 cycles; the own-cycle bound rises to 250,526.
-- Modified 2026-12-16 (Yukon, scan loop): the scan loop costs 1,091 cycles; the own-cycle bound rises to 250,303.
-- Modified 2026-12-16 (Yukon, limb loop): the limb-copy loop saves 88 cycles; the own-cycle bound drops to 249,212.
-- Modified 2026-12-16 (Yukon, group loop): the suffix loop saves 26 cycles; the own-cycle bound drops to 249,300.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker. Budget the 87 extra jumps in the verifier.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
import ShrincsGolfCandidate.Match.Machine.PathSlots

namespace ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def BgsVerifySpec : Prop :=
  ∀ (s : MachineState) (_hpc : s.pc = VF_PC_bgs_verify) (gd : GoodDigest) (p : ParsedSig) (_hro : RodataAt s) (_hsig : SigInMem s p)
    (_hgd : DigMem s gd) (_hsl : SlotsInMem s gd.pos p) (_hp : Encodable p) (_hsp : StackOK s 144) (_hhi : (s.getReg .x2).toNat ≤ RO_FOLD_ODD),
    SimRun verifyImage s (ftsVerifyM gd p) 23766 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 23766)

variable {pk : PublicKey}

theorem writes {st : SymState} {ws : List (Nat × Nat)} (s : MachineState) (pc : Word)
    (h : (st.mem.all fun kv => kv.1.base.isNone && ws.any fun w => decide (w.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < w.2)) = true) :
    MemEqOutside ws s (st.toState s pc) := by
  refine SymState.memEqOutside s pc fun kv hkv a ha he => ?_
  have h1 := List.all_eq_true.mp h kv hkv
  obtain ⟨⟨b, off⟩, v⟩ := kv
  cases b with
  | some b => simp at h1
  | none =>
    simp only [Option.isNone_none, Bool.true_and, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have := ha w hw
    rw [he] at this
    simp only [Addr.eval] at this
    omega

theorem bgs_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 28) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 125190 125190 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 125189) (K := 125189) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  have h := BG u rfl gd p fu.ro su du lu hp (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 23766) (K := 23766) (n' := 101423) (K' := 101423)
    (P := fun t r => t.pc = PV 29 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (STACK_TOP - 144, STACK_TOP)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 29 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    exact ht_jump HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) h4 h5

def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) {ws : List (Nat × Nat)}
    (hm : MemEqOutside ws s t) (hal : ∀ r ∈ ws, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ws, 2834 ≤ r.1) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (keep_sig hm hal hlo).trans h1, h2⟩

theorem slots_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 26) (h5 : s.getReg .x5 = 0x1000#64) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX)
    (hat : TopSlot s pk top) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 127450 127450 Done := by
  refine Sim.steps (blk v59 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 127449) (K := 127449) ?_
  set u := v59.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  obtain ⟨sig, r1, r2⟩ := hr.ex
  have rawu : readBuffer u 80 S_BYTES = sig :=
    (keep_sig (s := s) (t := u) (ranges := []) (fun _ _ => rfl) (by decide) (by decide)).trans r1
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, ok, sl⟩ :=
    PS u sig p gd.pos rfl h5 rawu r2 (du.leaf 1 (by decide)) (du.leaf 3 (by decide)) su.hi
  refine Sim.steps hst 2258 hk hc (n := 125191) (K := 125191) ?_
  have p1 : (v60.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 52 else PV 28 := rfl
  refine Sim.steps (blk v60 (by decide) t (rpc 27 h1 rfl (by decide)) trivial) 1 (by decide) (by decide) (n := 125190) (K := 125190) ?_
  have hpad : padOK gd.pos p = true := by
    rw [padOK, (stream_route gd.pos).2]
    exact decide_eq_true p.stream.isLt
  rw [ok, if_neg (by decide)] at p1
  rw [if_neg (by simp [hpad])]
  exact bgs_run_of_bgs BG HT _ p1 gd p top ((fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)).same rfl fun _ => rfl) hp
    (sig_keep (sig_keep su (eqOn h3 (by decide))) fun _ _ => rfl) (dg_keep (dg_keep du (eqOn h3 (by decide))) fun _ _ => rfl) hb
    (slots_keep sl fun _ _ => rfl) (top_keep (top_keep au (eqOn h3 (by decide))) fun _ _ => rfl)

theorem join_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec)
    (s : MachineState) (hpc : s.pc = VF_PC_top) (gd : GoodDigest) (p : ParsedSig) (carry : Nat)
    (hc : carry < HMSG_T) (hf : Fr pk s) (hr : Raw s p) (hp : Encodable p)
    (hsig : SigInMem s p) (hgd : DigMem s gd) (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) :
    Sim s (afterDigest pk p gd carry) 127514 127514 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ :=
    top_spec s pk _ _ hp.2.2.1 hc hpc hf.ro hf.pk hsig.top h8
  refine Sim.steps hst 64 (by omega) hcy (n := 127450) (K := 127450) ?_
  unfold afterDigest
  cases hd : authTopJoin p.authTopRem carry with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some top =>
    rw [hd] at post
    obtain ⟨pc, slot, h5, hb⟩ := post
    exact slots_run_of_bgs BG HT PS t pc h5 gd p top (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
      (dg_keep hgd (eqOn hm (by decide))) hb slot

def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem dig_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec)
    (s : MachineState) (hpc : s.pc = PV 21) (p : ParsedSig) (a : BitVec 256) (ha : s.getReg .x10 = 0x1000#64)
    (hf : Fr pk s) (hh : HoutAt s a) (hr : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (afterHash pk p a) 127944 127944 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ := digest_spec s a hpc hf.ro hh ha
  refine Sim.steps hst 430 (by omega) hcy (n := 127514) (K := 127514) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at post
    obtain ⟨pc, dg, hc, h8⟩ := post
    exact join_run_of_bgs BG HT PS t pc gd p carry hc (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide))) dg h8

theorem hash_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 127968 127967 Done := by
  refine Sim.steps (follow_run v2 (CodeAt.sub codeAt_entryWords 2 18 (by decide)) ⟨hashAt,trivial⟩ s hpc trivial) 23 (by decide) (by decide) (n := 127945) (K := 127944) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg (widen p.r) msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0.trans (widen_lo _).symm, hsig.r1.trans (widen_hi _).symm, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 20 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 127944) (K' := 127944) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, rfl⟩ _
    exact ⟨h1, le_rfl⟩
  · rintro t a rfl
    have h12 : u.getReg .x12 = 0x1040#64 := rfl
    have hm : MemEqOutside [(0x1000, 0x1060)] s (writeHash u a) := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      have ne : ∀ k : Nat, 0x1040 ≤ k → k < 0x1060 → b ≠ BitVec.ofNat 64 k := fun k h1 h2 he => by
        rw [he, bv_ofNat_toNat_of_lt (by omega)] at hb'; omega
      rw [writeHash_getMem_ne u a b (by rw [h12]; exact ne 0x1040 (by decide) (by decide)) (by rw [h12]; exact ne 0x1048 (by decide) (by decide))
        (by rw [h12]; exact ne 0x1050 (by decide) (by decide)) (by rw [h12]; exact ne 0x1058 (by decide) (by decide))]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    have hg : ∀ r, (writeHash u a).getReg r = u.getReg r := fun r => writeHash_regsPreserved [] u a r (by simp)
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u a
    refine dig_run_of_bgs BG HT PS _ rfl p a (hg .x10) (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  unfold verifyParsedM
  generalize hQuery (wireHMsg (widen p.r) msg) = query
  unfold afterHash
  generalize decodeHMsg = digest
  unfold afterDecode afterDigest
  generalize authTopJoin = join
  as_aux_lemma =>
    unfold afterJoin
    generalize padOK = pad, ftsVerifyM = fts, layersM = layers, pkUnpackSum pk = pkSum
    as_aux_lemma => rfl

theorem all_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 252078 252077 Done := by
  obtain ⟨s, st, pc, ra, sp, hpk, hmsg, hsig, ro, tab, zero⟩ := verify_start_init msg pk sig
  refine Sim.steps st 104790 (by decide) le_rfl (n := 147288) (K := 147287) ?_
  have hf : Fr pk (cleared s) := ⟨sp, ro,
    (cleared_low _ _ (by decide)).trans hpk.1, (cleared_low _ _ (by decide)).trans hpk.2⟩
  have cm : MsgInMem (cleared s) msg := by
    intro i hi
    rw [cleared_low _ _ (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)]
    exact hmsg i hi
  obtain ⟨t, k, c, hk, hc, hst, g2, g4⟩ := unpack_spec s sig pc ro tab hsig
  refine Sim.steps hst 19319 hk hc (n := 127969) (K := 127968) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ g4).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨g3, g1, ok, ds, hs, raw⟩ := g4
    have p1 : (v1.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 52 else PV 2 := rfl
    refine Sim.steps (blk v1 (by decide) t (rpc 1 g1 ra (by decide)) trivial) 1 (by decide) (by decide) (n := 127968) (K := 127967) ?_
    rw [ok, if_neg (by decide)] at p1
    simp only
    rw [parsed_eq]
    have hr : Raw (cleared s) p := ⟨sig, (cleared_sig s).trans hsig, hd⟩
    have ctr (l : Nat) (hl : l < 4) : t.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0 := by
      have ha := bv_ofNat_toNat_of_lt (n := 0x1070 + 8*l) (by omega)
      rw [g3 _ (by
        intro r hr
        simp at hr
        rw [ha]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)]
      rw [cleared_low _ _ (by omega)]
      exact zero _ (by omega) (by omega) (by omega)
    exact hash_run_of_bgs BG HT PS _ p1 p msg ((hf.next (g2 .x2 (by decide)) g3 (by decide) (by decide)).same rfl fun _ => rfl)
      (msg_keep (s := cleared s) cm (eqOn g3 (by decide)))
      ((hr.keep g3 (by decide) (by decide)).keep (ws := []) (fun _ _ => rfl) (by decide) (by decide))
      (Bind2.encode_decode hd).1 (sig_keep (sigInMem_of_raw hd hs raw ctr) fun _ _ => rfl)

end ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

abbrev VF_OWN : Nat := 252078
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN = 545748 := by decide

theorem verify_sim_of_bgs (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  (VerifyTopP.all_run_of_bgs (pk := pk) BG HT pathSlots_spec msg sig).halt (by decide) fun t ok c ⟨⟨h1, h2, h3⟩, h4⟩ _ => by
    refine ⟨h1, h2, ?_, rfl, ?_⟩
    · cases ok <;> simp [h3]
    · simp only [VF_OWN]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Program → Image}

theorem verify_initial_eq (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

theorem verify_eval (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.cycles ≤ 545748 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_initial_eq hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_sim_of_bgs BG HT msg pk sig).eval h
  have hk := Bud.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (compBlocks_map h _ _).symm, (hc.trans ((verify_sim_of_bgs BG HT msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)

theorem verify_ok_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval BG HT hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

theorem progOkP_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec)
    (hv : image .verify = verifyImage) : ProgOkP layout69 image .verify :=
  verify_ok_of BG HT hv

theorem verify_cycles_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 550800 :=
  fun h (msg, pk, sig) =>
    (verify_eval BG HT hv h msg pk sig).2.2.2.trans (by decide : 545748 ≤ 550800)

end ShrincsGolfCandidate.S2769.Machine.Survive
