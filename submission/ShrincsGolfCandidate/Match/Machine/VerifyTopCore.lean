-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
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
    SimRun verifyImage s (ftsVerifyM gd p) 24032 (fun t r c =>
      Ret s t (.x3 :: allClob) [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 24032)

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

theorem bgs_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 24) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 125640 125640 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 125639) (K := 125639) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  have h := BG u rfl gd p fu.ro su du lu hp (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 24032) (K := 24032) (n' := 101607) (K' := 101607)
    (P := fun t r => t.pc = PV 25 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (STACK_TOP - 144, STACK_TOP)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 25 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6⟩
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

theorem slots_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 22) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX)
    (hat : TopSlot s pk top) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 128058 128058 Done := by
  refine Sim.steps (blk v59 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 128057) (K := 128057) ?_
  set u := v59.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  obtain ⟨sig, r1, r2⟩ := hr.ex
  have rawu : readBuffer u 80 S_BYTES = sig :=
    (keep_sig (s := s) (t := u) (ranges := []) (fun _ _ => rfl) (by decide) (by decide)).trans r1
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, ok, sl⟩ :=
    PS u sig p gd.pos rfl rawu r2 (du.leaf 1 (by decide)) (du.leaf 3 (by decide)) su.hi
  refine Sim.steps hst 2416 hk hc (n := 125641) (K := 125641) ?_
  have p1 : (v60.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 51 else PV 24 := rfl
  refine Sim.steps (blk v60 (by decide) t (rpc 23 h1 rfl (by decide)) trivial) 1 (by decide) (by decide) (n := 125640) (K := 125640) ?_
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
    Sim s (afterDigest pk p gd carry) 128118 128118 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ :=
    top_spec s pk _ _ hp.2.2.1 hc hpc hf.ro hf.pk hsig.top h8
  refine Sim.steps hst 60 (by omega) hcy (n := 128058) (K := 128058) ?_
  unfold afterDigest
  cases hd : authTopJoin p.authTopRem carry with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some top =>
    rw [hd] at post
    obtain ⟨pc, slot, hb⟩ := post
    exact slots_run_of_bgs BG HT PS t pc gd p top (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
      (dg_keep hgd (eqOn hm (by decide))) hb slot

def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem dig_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec)
    (s : MachineState) (hpc : s.pc = PV 17) (p : ParsedSig) (a : BitVec 256)
    (hf : Fr pk s) (hh : HoutAt s a) (hr : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (afterHash pk p a) 128552 128552 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ := digest_spec s a hpc hf.ro hh
  refine Sim.steps hst 434 (by omega) hcy (n := 128118) (K := 128118) ?_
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

private def qcopyCodeV : List (BitVec 32) :=
  [0x000e3383#32, 0x007eb023#32, 0x008e0e13#32, 0x008e8e93#32, 0xffee18e3#32, 0x00008067#32]
shrincs_block qcopyStepV := symRun {} (qcopyCodeV.take 5) 0x10d8#64 5
private theorem qcopy_loop_v :
    ∀ n (s : MachineState) (src dst : Nat), 1 ≤ n →
    s.pc = 0x10d8#64 → s.getReg .x28 = BitVec.ofNat 64 src → s.getReg .x29 = BitVec.ofNat 64 dst →
    s.getReg .x30 = BitVec.ofNat 64 (src + 8 * n) →
    src % 8 = 0 → dst % 8 = 0 → src + 8 * n ≤ MEMORY_BYTES → dst + 8 * n ≤ MEMORY_BYTES →
    (src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) →
    ∃ t, Steps verifyImage s (5 * n + 1) (5 * n + 1) t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x7, .x28, .x29] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (dst + 8 * i)) = s.getMem (BitVec.ofNat 64 (src + 8 * i))) ∧
      MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hq : CodeAt verifyImage 0x10d8#64 qcopyCodeV := by
    have link := CodeAt.sub codeAt_routines 0 6 (by rw [routineWords_length]; decide)
    rw [show (routineWords.drop 0).take 6 = qcopyCodeV by decide +kernel] at link
    exact link
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro s src dst _ hp h28 h29 h30 hs hd hsh hdh hdisj
    have hob : qcopyStepV.res.obligs s := by
      simp only [Result.obligs, qcopyStepV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h28, h29, BitVec.add_zero]
      exact ⟨accessValid_of_align8 hd (by omega), accessValid_of_align8 hs (by omega)⟩
    have su := symRun_sound qcopyStepV (CodeAt.sub hq 0 5 (by decide)) s hp hob
    let u := qcopyStepV.res.toState s
    have ru : RegsPreserved [.x7, .x28, .x29] s u := SymState.regsPreserved rfl s _
    have u28 : u.getReg .x28 = BitVec.ofNat 64 (src + 8) := by
      change s.getReg .x28 + 8#64 = _; rw [h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have u29 : u.getReg .x29 = BitVec.ofNat 64 (dst + 8) := by
      change s.getReg .x29 + 8#64 = _; rw [h29, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have u30 : u.getReg .x30 = BitVec.ofNat 64 (src + 8 * (n + 1)) := (ru .x30 (by decide)).trans h30
    have um : ∀ a, u.getMem a = if a = BitVec.ofNat 64 dst then s.getMem (BitVec.ofNat 64 src) else s.getMem a := by
      intro a; simp [u, Result.toState, SymState.toState_getMem, qcopyStepV.res, memEval, Addr.eval, E.eval, h28, h29]
    have hmem_ne : MemEqOutside [(dst, dst + 8 * (n + 1))] s u := fun a ha => by
      have hh := ha (dst, dst + 8 * (n + 1)) (by simp)
      rw [um, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hdh; omega)] at hh; omega)]
    by_cases hn : n = 0
    · subst n
      have hpc : u.pc = (0x10d8#64 : Word) + BitVec.ofNat 64 (4 * 5) := by
        change (if (s.getReg .x28 + 8#64 != s.getReg .x30) = true then 0x10d8#64 else 0x10ec#64) = _
        rw [show s.getReg .x28 + 8#64 = u.getReg .x28 from rfl, u28, h30, if_neg (by simp)]
        rfl
      have sr := Steps.of_ret hq 5 rfl u hpc
      refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), (su.trans sr).of_eq rfl rfl, rfl,
        fun r hr => (by simpa using ru r hr), fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa [um] using rfl,
        fun a ha => by simpa using hmem_ne a ha⟩
    · have hne : BitVec.ofNat 64 (src + 8) ≠ BitVec.ofNat 64 (src + 8 * (n + 1)) := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsh; omega),
            bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsh; omega)] at this; omega
      have hpc : u.pc = 0x10d8#64 := by
        change (if (s.getReg .x28 + 8#64 != s.getReg .x30) = true then 0x10d8#64 else 0x10ec#64) = _
        rw [show s.getReg .x28 + 8#64 = u.getReg .x28 from rfl, u28, h30, if_pos (by simp [hne])]
      obtain ⟨t, st, tp, rt, tw, tm⟩ := ih u (src + 8) (dst + 8) (by omega) hpc u28 u29
        (by rw [u30]; congr 1; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, (su.trans st).of_eq (by rw [show qcopyStepV.res.steps = 5 from rfl]; omega)
        (by rw [show qcopyStepV.res.cycles = 5 from rfl]; omega), tp.trans (congrArg (· &&& ~~~1#64) (ru .x1 (by decide))),
        ru.trans rt (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun a ha => ?_⟩
      · cases i with
        | zero =>
          have := tm (BitVec.ofNat 64 dst) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hdh; omega)]; omega)
          simpa [um] using this
        | succ j =>
          have h1 := tw j (by omega)
          have hne' : BitVec.ofNat 64 (src + 8 + 8 * j) ≠ BitVec.ofNat 64 dst := by
            intro he; have := congrArg BitVec.toNat he
            rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsh; omega),
                bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hdh; omega)] at this; omega
          rw [um, if_neg hne'] at h1
          simpa [Nat.add_assoc, show 8 + 8 * j = 8 * (j + 1) by omega] using h1
      · have hh := ha (dst, dst + 8 * (n + 1)) (by simp)
        exact (tm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega)).trans (hmem_ne a ha)

theorem hash_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 128595 128594 Done := by
  refine Sim.steps (blk v2a (by decide) s hpc trivial) 13 (by decide) (by decide) (n := 128582) (K := 128581) ?_
  have hwa : MemEqOutside [(0x1000, 0x1018)] s (v2a.res.toState s) := writes s _ (by decide)
  set ua := v2a.res.toState s
  obtain ⟨uq, sq, uqp, uqr, uqw, uqm⟩ := qcopy_loop_v 4 ua 48 0x1018 (by decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine Sim.steps sq 21 (by decide) (by decide) (n := 128561) (K := 128560) ?_
  refine Sim.steps (blk v2b (by decide) uq (rpc 15 uqp rfl (by decide)) trivial) 2 (by decide) (by decide) (n := 128559) (K := 128558) ?_
  set u := v2b.res.toState uq
  have hw : MemEqOutside [(0x1000, 0x1038)] s u := fun a ha => by
    have hh := ha (0x1000, 0x1038) (by simp)
    exact (uqm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega)).trans
      (hwa a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega))
  have u6 : u.getReg .x6 = 0x1000#64 := (uqr .x10 (by decide))
  have hh := hashTail12_spec (s := u) (q := wireHMsg (widen p.r) msg) rfl u6 (fun w w10 w11 wm w56 => by
    refine hashInput_eq_mkQuery w 0x1000#64 1 le_rfl _ w10 w11 (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wm _ (by decide)]; exact (uqm _ (by decide)).trans rfl
    · rw [wm _ (by decide)]; exact (uqm _ (by decide)).trans (hsig.r0.trans (widen_lo _).symm)
    · rw [wm _ (by decide)]; exact (uqm _ (by decide)).trans (hsig.r1.trans (widen_hi _).symm)
    · rw [wm _ (by decide)]; exact (uqw 0 (by decide)).trans (by rw [hwa _ (by decide)]; exact hmsg 0 (by decide))
    · rw [wm _ (by decide)]; exact (uqw 1 (by decide)).trans (by rw [hwa _ (by decide)]; exact hmsg 1 (by decide))
    · rw [wm _ (by decide)]; exact (uqw 2 (by decide)).trans (by rw [hwa _ (by decide)]; exact hmsg 2 (by decide))
    · rw [wm _ (by decide)]; exact (uqw 3 (by decide)).trans (by rw [hwa _ (by decide)]; exact hmsg 3 (by decide))
    · exact w56) rfl
  refine Sim.bind (n := 7) (K := 6) (n' := 128552) (K' := 128552)
    (P := fun t a => t.pc = PV 17 ∧ HoutAt t a ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060)] s t)
    (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, h2, h3, h4, h5, _⟩ _
    have hm : MemEqOutside [(0x1000, 0x1060)] s t := fun b hb =>
      (h4 b hb).trans (hw b (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := hb (0x1000, 0x1060) (by simp); omega))
    exact ⟨⟨rpc 17 h1 rfl (by decide), h2, (h3 .x2 (by decide)).trans (uqr .x2 (by decide)), hm⟩, h5⟩
  · rintro t a ⟨h1, h2, h3, hm⟩
    exact dig_run_of_bgs BG HT PS t h1 p a (hf.next h3 hm (by decide) (by decide)) h2
      (hraw.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))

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

theorem all_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 253427 253426 Done := by
  obtain ⟨s, st, pc, ra, sp, hpk, hmsg, hsig, ro, tab, zero⟩ := verify_start_init msg pk sig
  refine Sim.steps st 105816 (by decide) le_rfl (n := 147611) (K := 147610) ?_
  have hf : Fr pk s := ⟨sp, ro, hpk⟩
  obtain ⟨t, k, c, hk, hc, hst, g2, g3, g4⟩ := unpack_spec s sig pc ro tab hsig
  refine Sim.steps hst 19015 hk hc (n := 128596) (K := 128595) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ g4).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨g1, ok, ds, hs, raw⟩ := g4
    have p1 : (v1.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 51 else PV 2 := rfl
    refine Sim.steps (blk v1 (by decide) t (rpc 1 g1 ra (by decide)) trivial) 1 (by decide) (by decide) (n := 128595) (K := 128594) ?_
    rw [if_neg (by simpa [beq_iff_eq] using ok)] at p1
    simp only
    rw [parsed_eq]
    have hr : Raw s p := ⟨sig, hsig, hd⟩
    have ctr (l : Nat) (hl : l < 4) : t.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0 := by
      have ha := bv_ofNat_toNat_of_lt (n := 0x1070 + 8*l) (by omega)
      rw [g3 _ (by
        intro r hr
        simp at hr
        rw [ha]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)]
      exact zero _ (by omega) (by omega) (by omega)
    exact hash_run_of_bgs BG HT PS _ p1 p msg ((hf.next (g2 .x2 (by decide)) g3 (by decide) (by decide)).same rfl fun _ => rfl)
      (msg_keep (s := s) hmsg (eqOn g3 (by decide)))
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

abbrev VF_OWN : Nat := 253427
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 550800 := by decide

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
      r.cycles ≤ 550800 := by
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
  fun h (msg, pk, sig) => (verify_eval BG HT hv h msg pk sig).2.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive
