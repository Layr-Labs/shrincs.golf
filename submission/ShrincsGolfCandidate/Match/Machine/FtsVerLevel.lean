-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): `CODE_sm` (words 69..132), `smFree`, `codeAt_smFree`
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): `bgs_verify`'s dead words 218..221 hold the first four glue words (0x1960).
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the tape set-up's jump back is re-encoded.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the tape set-up's jump back is re-encoded.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): a jump re-encoded for the start-up code that moved down 6 words.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): `CODE_bgs_verify` holds the boot handoff (words 182..185) and the tape set-up (218..221) in its never-executed words.
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Hash

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

def CODE_hout_node_c1 : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x08700393#32, 0x02737333#32, 0x0016b613#32,
  0x00760713#32, 0x00e595b3#32, 0x00e5d5b3#32, 0x40e003b3#32, 0x007313b3#32, 0x0075e5b3#32, 0x00e35633#32, 0x00008067#32]

theorem codeAt_VF_hout_node_c1 : CodeAt verifyImage VF_PC_hout_node_c1 CODE_hout_node_c1 := by
  have link := CodeAt.sub codeAt_routines 637 16 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 637).take 16 = CODE_hout_node_c1 by decide +kernel] at link
  exact link

def CODE_hout_nodem : List (BitVec 32) := [0x00000693#32, 0xfbdff06f#32]

theorem codeAt_VF_hout_nodem : CodeAt verifyImage VF_PC_hout_nodem CODE_hout_nodem := by
  have link := CodeAt.sub codeAt_routines 653 2 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 653).take 2 = CODE_hout_nodem by decide +kernel] at link
  exact link

def CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x00189393#32, 0x00e3e3b3#32, 0x02839393#32, 0x007563b3#32, 0x00733023#32, 0x00b33423#32, 0x00c33823#32,
  0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x04050613#32, 0x00000073#32, 0x00008067#32]

theorem codeAt_VF_hash_merge_m : CodeAt verifyImage VF_PC_hash_merge_m CODE_hash_merge_m := by
  have link := CodeAt.sub codeAt_routines 24 19 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 24).take 19 = CODE_hash_merge_m by decide +kernel] at link
  exact link

def CODE_run_chain : List (BitVec 32) := [
  0x08080863#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x084001ef#32, 0x00e53423#32, 0x08700713#32, 0x00079663#32,
  0x00088463#32, 0x08f00713#32, 0x02179313#32, 0x0066e6b3#32, 0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32,
  0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32,
  0x08700713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32,
  0xfa081ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32, 0x00001537#32, 0x02053023#32, 0x02053423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00018067#32]

theorem codeAt_VF_run_chain : CodeAt verifyImage VF_PC_run_chain CODE_run_chain := by
  have link := CodeAt.sub codeAt_routines 43 46 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 43).take 46 = CODE_run_chain by decide +kernel] at link
  exact link

/-- P6e `bgs_verify` (228w at 0x15cc..0x195c) with shared `swp12`, `mv18`, and `mkTw` helpers. -/
def CODE_bgs_verify : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x000012b7#32, 0x0e028293#32, 0x0002b403#32, 0x00e00493#32, 0x00000913#32, 0x00000993#32,
  0x00000a13#32, 0x00048513#32, 0x010002b7#32, 0xd3828293#32, 0x00349313#32, 0x006282b3#32, 0x06513423#32, 0x0042ca83#32,
  0x000012b7#32, 0x40028293#32, 0x006282b3#32, 0x0002bb83#32, 0x0802bb03#32, 0x1002b583#32, 0x00001637#32, 0x24060613#32,
  0x0f8010ef#32, 0x030b1393#32, 0x00746c33#32, 0x00e00293#32, 0x04549863#32, 0x00200a93#32, 0x000022b7#32, 0x0002b503#32,
  0x0082b583#32, 0x0102b603#32, 0x2000e6b7#32, 0x30068693#32, 0x010b9293#32, 0x0056e6b3#32, 0x000c0713#32, 0x000012b7#32,
  0x24028293#32, 0x0102b803#32, 0x01100313#32, 0x410307b3#32, 0x00100893#32, 0xb05ff0ef#32, 0x2a4001ef#32, 0x0440006f#32,
  0x40000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x000c0593#32, 0x00090613#32, 0x00098693#32,
  0x000a0713#32, 0x000c8793#32, 0x000d0813#32, 0x000d8893#32, 0x06d0006f#32, 0x08700693#32, 0x408000ef#32, 0x260001ef#32,
  0x00000c93#32, 0x419a8d33#32, 0xfffd0d13#32, 0x06813283#32, 0x01a282b3#32, 0x0002cd83#32, 0x00090513#32, 0x00098593#32,
  0x000a0613#32, 0x000b8393#32, 0x244001ef#32, 0x00000793#32, 0x000d8813#32, 0x00000893#32, 0xa81ff0ef#32, 0x06a13823#32,
  0x06b13c23#32, 0x08c13023#32, 0x06813283#32, 0x0072c283#32, 0x01a282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x001bc393#32, 0x1fc001ef#32, 0x000012b7#32, 0x24028293#32, 0x003d1313#32,
  0x006282b3#32, 0x0002b803#32, 0x410d87b3#32, 0x00000893#32, 0xa29ff0ef#32, 0x001bf293#32, 0x02029063#32, 0x00050793#32,
  0x00058813#32, 0x00060893#32, 0x07013603#32, 0x07813683#32, 0x08013703#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32,
  0x00050613#32, 0x07013783#32, 0x07813803#32, 0x08013883#32, 0x001bdb93#32, 0x020d1263#32, 0x02048063#32, 0x00060913#32,
  0x00068993#32, 0x00070a13#32, 0x00078c93#32, 0x00080d13#32, 0x00088d93#32, 0x0640006f#32, 0x00c49513#32, 0x50050513#32,
  0x010b9293#32, 0x00556533#32, 0x01cd1293#32, 0x00556533#32, 0x000c0593#32, 0x003d4293#32, 0x0054e2b3#32, 0x00029a63#32,
  0x000022b7#32, 0xa402b283#32, 0x02129293#32, 0x00556533#32, 0x93dff0ef#32, 0x01a4e2b3#32, 0x00029663#32, 0x304000ef#32,
  0x00c0006f#32, 0x08700693#32, 0x2b8000ef#32, 0x110001ef#32, 0x001c8c93#32, 0xeb5ce8e3#32, 0xfff48493#32, 0xdc04d4e3#32,
  0x000012b7#32, 0x11028293#32, 0x0002bb83#32, 0x00000c93#32, 0x0082ba83#32, 0xfffa8a93#32, 0x00003b37#32, 0x0a0b0b13#32,
  0x005c9293#32, 0x005b02b3#32, 0x5bd000ef#32, 0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x0b10006f#32, 0x074001ef#32,
  0x0040006f#32, 0x001bdb93#32, 0x60000513#32, 0x010b9293#32, 0x00556533#32, 0x01cc9293#32, 0x00556533#32, 0x00040593#32,
  0x8adff0ef#32, 0x27c000ef#32, 0x094001ef#32, 0x001c8c93#32, 0xfb5ce8e3#32, 0x005a9293#32, 0x005b02b3#32, 0x569000ef#32,
  0x00008f37#32, 0x04800f93#32, 0x00ff4537#32, 0x7440006f#32, 0x020001ef#32, 0x00060513#32, 0x00068593#32, 0x00070613#32,
  0x00078693#32, 0x00080713#32, 0x00088793#32, 0x0440006f#32, 0x001bfe13#32, 0x020e1063#32, 0x00090613#32, 0x00098693#32,
  0x000a0713#32, 0x00030793#32, 0x00038813#32, 0x00000893#32, 0x00018067#32, 0x00030613#32, 0x00038693#32, 0x00000713#32,
  0x00090793#32, 0x00098813#32, 0x000a0893#32, 0x00018067#32, 0x00013083#32, 0x09010113#32, 0x00008067#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x00018067#32, 0x30000693#32, 0x00c49293#32, 0x0056e6b3#32, 0x01039293#32, 0x0056e6b3#32,
  0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32, 0x00018067#32]

theorem codeAt_VF_bgs_verify : CodeAt verifyImage VF_PC_bgs_verify CODE_bgs_verify := by
  have link := CodeAt.sub codeAt_routines 317 228 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 317).take 228 = CODE_bgs_verify by decide +kernel] at link
  exact link

def CODE_sm : List (BitVec 32) := [
  0xffe30313#32, 0x00c33393#32, 0x04038a63#32, 0x00337313#32, 0x00233393#32, 0x04038063#32, 0x014001ef#32, 0x01c383b3#32,
  0x02031663#32, 0x01d383b3#32, 0x0240006f#32, 0x0062d393#32, 0x0033b393#32, 0x0032de13#32, 0x007e7e13#32, 0x003e3e13#32,
  0x0072fe93#32, 0x003ebe93#32, 0x00018067#32, 0x0023b293#32, 0x00008067#32, 0x00100293#32, 0x00008067#32, 0xf61ff06f#32,
  0x00008067#32, 0x01853283#32, 0x01053303#32, 0x00853583#32, 0x00053503#32, 0x08700393#32, 0x0192d613#32, 0x02765733#32,
  0x02767633#32, 0x03061613#32, 0x02729293#32, 0x0102d293#32, 0x00566633#32, 0x02935293#32, 0x00566633#32, 0x027656b3#32,
  0x02767633#32, 0x02071713#32, 0x0106d293#32, 0x00576733#32, 0x03069693#32, 0x03061613#32, 0x01731313#32, 0x01035313#32,
  0x00666633#32, 0x0395d293#32, 0x00566633#32, 0x027652b3#32, 0x0056e6b3#32, 0x00000793#32, 0x02767633#32, 0x00759593#32,
  0x0075d593#32, 0x03961293#32, 0x0055e5b3#32, 0x00765613#32, 0x00008067#32, 0x00113423#32, 0x00b13823#32, 0x00c13c23#32,
  0xf65ff0ef#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0x02d13c23#32, 0x04e13023#32, 0x01013503#32, 0xf49ff0ef#32,
  0x07c003ef#32, 0x02013683#32, 0x02813703#32, 0x03013783#32, 0x00f60633#32, 0x068003ef#32, 0x08700393#32, 0x00700093#32,
  0x03813303#32, 0x01813283#32, 0xfff28293#32, 0x00029863#32, 0x04013303#32, 0x027383b3#32, 0x001080b3#32, 0x401007b3#32,
  0x027302b3#32, 0x02733333#32, 0x00f296b3#32, 0x0012d733#32, 0x00f313b3#32, 0x00776733#32, 0x001357b3#32, 0x00f60633#32,
  0x01c003ef#32, 0x0395d293#32, 0x00761613#32, 0x00566633#32, 0x08700393#32, 0x00813083#32, 0xf41ff06f#32, 0x00d50533#32,
  0x00d532b3#32, 0x00e585b3#32, 0x00e5b333#32, 0x00660633#32, 0x005585b3#32, 0x0055b333#32, 0x00660633#32, 0x00038067#32,
  0x03861613#32, 0x0085e283#32, 0x0054b023#32, 0x00458593#32, 0x01048493#32, 0xfea498e3#32, 0x21048513#32, 0x0054b023#32,
  0x01048493#32, 0xfea49ce3#32, 0xcb0ff06f#32, 0x003b1293#32, 0x0172e2b3#32, 0x1ff2f293#32, 0x00048313#32, 0x07d000ef#32,
  0x02028063#32, 0x006b5c93#32, 0x003cb293#32, 0x00029e63#32, 0x9ecff0ef#32, 0x00060513#32, 0xe4dff0ef#32, 0xf70ff06f#32,
  0x9dcff0ef#32, 0xf60ff06f#32, 0x03fb7293#32, 0x00200313#32, 0x006c8c63#32, 0x0c028393#32, 0x006c9313#32, 0x10028d13#32,
  0x006d0d33#32, 0x00c0006f#32, 0x18028393#32, 0x1c028d13#32, 0x03039393#32, 0x007465b3#32, 0x9a4ff0ef#32, 0x00008313#32,
  0x00060e13#32, 0x04810e93#32, 0x02060f13#32, 0x930ff0ef#32, 0x00030093#32, 0x030d1d13#32, 0x01a46d33#32, 0x01a53423#32,
  0x00000073#32, 0x04810513#32, 0x00060593#32, 0x000c8613#32, 0xe65ff0ef#32, 0xef8ff06f#32]

theorem codeAt_VF_sm : CodeAt verifyImage VF_PC_sm CODE_sm := by
  have link := CodeAt.sub codeAt_routines 793 166 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 793).take 166 = CODE_sm by decide +kernel] at link
  exact link

private def hnc1P6e : List (BitVec 32) := CODE_hout_node_c1.take 15
shrincs_block hnc1Sym := symRun {} hnc1P6e 0x1acc#64 20
private theorem houtNodeC1_p6e_gen (s : MachineState) (hpc : s.pc = VF_PC_hout_node_c1)
    (ans : BitVec 256) (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let d : Nat := if s.getReg .x13 = 0#64 then 1 else 0
    let sh : Nat := 7 + d
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 135#64
    ∃ t, Steps verifyImage s 16 19 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ans.extractLsb' 0 64 ∧
      t.getReg .x11 = (((ans.extractLsb' 64 64) <<< sh) >>> sh) ||| (q <<< (64 - sh)) ∧
      t.getReg .x12 = (if d = 1 then 0#64 else q >>> 7) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hob : hnc1Sym.res.obligs s := by simp [Result.obligs, hnc1Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have st := symRun_sound hnc1Sym (CodeAt.sub codeAt_VF_hout_node_c1 0 15 (by decide)) s hpc hob
  let u := hnc1Sym.res.toState s
  have hret := Steps.of_ret codeAt_VF_hout_node_c1 15 rfl u rfl
  have ur : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h13 : s.getReg .x13 = 0#64
  · refine ⟨_, Steps.of_eq (st.trans hret) rfl rfl, ?_, ?_, ?_, ?_,
      fun r hr => by rw [MachineState.getReg_setPC]; exact ur r hr,
      fun a => by rw [MachineState.getMem_setPC]; exact um a⟩
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [ur .x1 (by decide)]
    · simp [u, hnc1Sym.res, RegFile.get, E.eval, ADDR_HOUT, hm0]
    · rw [MachineState.getReg_setPC]
      simp only [u, hnc1Sym.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h13,
        BitVec.ult_eq_decide, decide_eq_true (show (0#64 : Word).toNat < (1#64 : Word).toNat by decide),
        ↓reduceIte,
        show (1 + 7#64 : Word).toNat % 64 = 8 from rfl,
        show (0#64 - (1 + 7#64) : Word).toNat % 64 = 56 from rfl,
        show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl,
        show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl,
        hm8, hm16, show (64 - (7 + 1) : Nat) = 56 from rfl, show (7 + 1 : Nat) = 8 from rfl]
    · rw [MachineState.getReg_setPC]
      simp only [u, hnc1Sym.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h13,
        BitVec.ult_eq_decide, decide_eq_true (show (0#64 : Word).toNat < (1#64 : Word).toNat by decide),
        ↓reduceIte,
        show (1 + 7#64 : Word).toNat % 64 = 8 from rfl,
        show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, hm16]
      have hq_lt : (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat < 135 := by
        rw [rv64_remu_toNat _ _ (by decide)]; exact Nat.mod_lt _ (by decide)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (show (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat < 2 ^ 8 by show _ < 256; omega)
  · have hult : (s.getReg .x13).ult 1#64 = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      intro hlt; apply h13; apply BitVec.eq_of_toNat_eq; simp at hlt ⊢; omega
    refine ⟨_, Steps.of_eq (st.trans hret) rfl rfl, ?_, ?_, ?_, ?_,
      fun r hr => by rw [MachineState.getReg_setPC]; exact ur r hr,
      fun a => by rw [MachineState.getMem_setPC]; exact um a⟩
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [ur .x1 (by decide)]
    · simp [u, hnc1Sym.res, RegFile.get, E.eval, ADDR_HOUT, hm0]
    · rw [MachineState.getReg_setPC]
      simp only [u, hnc1Sym.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h13, hult,
        Bool.false_eq_true, ↓reduceIte,
        show (0 + 7#64 : Word).toNat % 64 = 7 from rfl,
        show (0#64 - (0 + 7#64) : Word).toNat % 64 = 57 from rfl,
        show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl,
        show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl,
        hm8, hm16, show (64 - (7 + 0) : Nat) = 57 from rfl, show (7 + 0 : Nat) = 7 from rfl]
    · rw [MachineState.getReg_setPC]
      simp only [u, hnc1Sym.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, h13, hult,
        Bool.false_eq_true, ↓reduceIte,
        show (0 + 7#64 : Word).toNat % 64 = 7 from rfl,
        show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, hm16, show (0 : Nat) ≠ 1 by decide]

theorem houtNodeChain_p6e (s : MachineState) (hpc : s.pc = VF_PC_hout_node_c1)
    (ans : BitVec 256) (ha3 : s.getReg .x13 = 135#64)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t, Steps verifyImage s 16 19 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have g := houtNodeC1_p6e_gen s hpc ans hm0 hm8 hm16
  simp only [ha3, show (135#64 : Word) ≠ 0#64 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
    Nat.add_zero, show (64 - 7 : Nat) = 57 from rfl] at g
  obtain ⟨hp0, hp1, hp2⟩ := chainNodeOf_parts ans
  simpa only [hp0, hp1, hp2] using g

shrincs_block hnmJump := symRun {} (CODE_hout_nodem.take 1) VF_PC_hout_nodem 1
shrincs_block hnmJal := symRun {} (CODE_hout_nodem.drop 1) (VF_PC_hout_nodem + 4#64) 1
theorem houtNodeM_p6e (s : MachineState) (hpc : s.pc = VF_PC_hout_nodem)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t, Steps verifyImage s 18 21 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have s1 := symRun_sound hnmJump (CodeAt.sub codeAt_VF_hout_nodem 0 1 (by decide)) s hpc trivial
  let u1 := hnmJump.res.toState s
  have s2 := symRun_sound hnmJal (CodeAt.sub codeAt_VF_hout_nodem 1 1 (by decide)) u1 rfl trivial
  let u2 := hnmJal.res.toState u1
  have hr12 : RegsPreserved [.x13] s u2 :=
    (SymState.regsPreserved rfl s _ : RegsPreserved [.x13] s u1).trans
      (SymState.regsPreserved rfl u1 _ : RegsPreserved [] u1 u2) (fun _ h => h) (by decide)
  have hm2 : ∀ a, u2.getMem a = s.getMem a := fun _ => rfl
  have g := houtNodeC1_p6e_gen u2 rfl ans (by rwa [hm2]) (by rwa [hm2]) (by rwa [hm2])
  have u13 : u2.getReg .x13 = 0#64 := rfl
  simp only [u13, ↓reduceIte] at g
  obtain ⟨t, st3, tp, t10, t11, t12, tr, tm⟩ := g
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  exact ⟨t, Steps.of_eq ((s1.trans s2).trans st3) rfl rfl,
    tp.trans (congrArg (· &&& ~~~1#64) (hr12 .x1 (by decide))),
    t10.trans hp0.symm, t11.trans hp1.symm, t12.trans hp2.symm,
    (hr12.mono (by decide)).trans (tr.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => (tm a).trans (hm2 a)⟩

shrincs_block hmmP6e := symRun {} (CODE_hash_merge_m.take 17) VF_PC_hash_merge_m 20
theorem hashMergeN_p6e (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun verifyImage s (hQuery q) 19
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hobl : hmmP6e.res.obligs s := by simp [Result.obligs, hmmP6e.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_sound hmmP6e (CodeAt.sub codeAt_VF_hash_merge_m 0 17 (by decide)) s hpc hobl
  let u := hmmP6e.res.toState s
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved rfl s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmP6e.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch verifyImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_VF_hash_merge_m 17 0x00000073#32 rfl u rfl, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := rfl
  have hu10 : u.getReg .x10 = ADDR_HBUF := rfl
  have hu11 : u.getReg .x11 = 64#64 := rfl
  have hu12 : u.getReg .x12 = ADDR_HOUT := rfl
  have hv := hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have buf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) = packet kind layer word1 idx1 idx2 step l r j := by
    unfold packet; intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmP6e.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hq : hashInput u = q := hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl (packet kind layer word1 idx1 idx2 step l r) hu10 hu11 (by decide) (by decide) buf
  have hcomb := (SimRun.steps_then hst1 (SimRun.of_hash hf_ec hu5 hv hq)).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      exact Steps.of_ret codeAt_VF_hash_merge_m 18 rfl (writeHash u ans) (by rw [writeHash_pc]; rfl))
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨by change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg, hregs1 .x1 (by decide)],
    by rw [MachineState.getMem_setPC]; exact hw.1,
    by rw [MachineState.getMem_setPC]; exact hw.2.1,
    by rw [MachineState.getMem_setPC]; exact hw.2.2.1,
    by rw [MachineState.getMem_setPC]; exact hw.2.2.2,
    fun reg hreg => by rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg,
    fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
      · exact hmem1 a ha
      all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega),
    by simp [ExecCost.add, hmmP6e.res, q, wireCircuit, mkQuery_blocks]; decide⟩

abbrev runChainP6eClob : List Reg := .x3 :: runChainClob
shrincs_block rc0P := symRun {} (CODE_run_chain.take 1) VF_PC_run_chain 1
shrincs_block rcH1P := symRun {} ((CODE_run_chain.drop 1).take 4) (VF_PC_run_chain + 4#64) 4
shrincs_block rcHzP := symRun {} ((CODE_run_chain.drop 37).take 8) (VF_PC_run_chain + 148#64) 8
shrincs_block rcHzRetP := symRun {} ((CODE_run_chain.drop 45).take 1) (VF_PC_run_chain + 180#64) 1
shrincs_block rcH2aP := symRun {} ((CODE_run_chain.drop 5).take 2) (VF_PC_run_chain + 20#64) 2
shrincs_block rcBr1P := symRun {} ((CODE_run_chain.drop 7).take 1) (VF_PC_run_chain + 28#64) 1
shrincs_block rcBr2P := symRun {} ((CODE_run_chain.drop 8).take 1) (VF_PC_run_chain + 32#64) 1
shrincs_block rcSet143P := symRun {} ((CODE_run_chain.drop 9).take 1) (VF_PC_run_chain + 36#64) 1
shrincs_block rcH2cP := symRun {} ((CODE_run_chain.drop 10).take 4) (VF_PC_run_chain + 40#64) 4
shrincs_block rcPreP := symRun {} ((CODE_run_chain.drop 14).take 5) (VF_PC_run_chain + 56#64) 5
shrincs_block rcPostP := symRun {} ((CODE_run_chain.drop 20).take 13) (VF_PC_run_chain + 80#64) 13
shrincs_block rcExP := symRun {} ((CODE_run_chain.drop 33).take 3) (VF_PC_run_chain + 132#64) 3

private theorem rc_pre_mem_outside (s : MachineState) (hx10 : s.getReg .x10 = ADDR_HBUF) :
    MemEqOutside hashBufRange s (rcPreP.res.toState s) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
  simp only [rcPreP.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl <;> (rintro rfl; simp only [Addr.eval, E.eval, hx10, ADDR_HBUF] at h0; revert h0; decide)

private theorem rc_post_mem_eq (s : MachineState) (a : Word) :
    (rcPostP.res.toState s).getMem a = s.getMem a := by
  rw [Result.toState_getMem, show rcPostP.res.st.mem = [] from rfl]; rfl

private theorem rc_pre_mem_ne (s : MachineState) (hx10 : s.getReg .x10 = ADDR_HBUF)
    (a : Word) (h0 : a ≠ 4096#64) (h16 : a ≠ 4112#64) (h24 : a ≠ 4120#64) :
    (rcPreP.res.toState s).getMem a = s.getMem a := by
  simp only [Result.toState_getMem, rcPreP.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF,
    show (4096#64 + 24#64 : Word) = 4120#64 from rfl,
    show (4096#64 + 16#64 : Word) = 4112#64 from rfl,
    show (4096#64 + 0#64 : Word) = 4096#64 from rfl]
  rw [if_neg h24, if_neg h16, if_neg h0]

private theorem rc_pre_input (s : MachineState) (kind layer idx1 idx2 word1 start : Nat) (nd : Node)
    (hx10 : s.getReg .x10 = ADDR_HBUF) (hx11 : s.getReg .x11 = 64#64)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (h28 : s.getReg .x28 = nodeLo0 nd) (h29 : s.getReg .x29 = nodeLo1 nd) (h30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd))
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64) (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : s.getMem (ADDR_HBUF + 48#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    hashInput (rcPreP.res.toState s) = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
  have hu10 : (rcPreP.res.toState s).getReg .x10 = ADDR_HBUF := hx10
  have hu11 : (rcPreP.res.toState s).getReg .x11 = 64#64 := hx11
  refine hashInput_eq_mkQuery (rcPreP.res.toState s) ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide) fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
      Result.toState_getMem, rcPreP.res, memEval, Addr.eval, E.eval, BinOp.eval, hx10, hx13, h30,
      ADDR_HBUF, show (40#64 : Word).toNat % 64 = 40 from rfl]
    rw [hiMaskOf_singleton]
    exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))
  · show (rcPreP.res.toState s).getMem (ADDR_HBUF + 8#64) = _
    rw [rc_pre_mem_ne s hx10 _ (by decide) (by decide) (by decide)]; exact hm8
  · simp only [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ↓reduceIte, nodesPayloadWord,
      Result.toState_getMem, rcPreP.res, memEval, Addr.eval, E.eval, hx10, h28, ADDR_HBUF]
    rfl
  · simp only [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl, show (3 = 0) = False by decide,
      show (3 = 1) = False by decide, ↓reduceIte, nodesPayloadWord,
      Result.toState_getMem, rcPreP.res, memEval, Addr.eval, E.eval, hx10, h29, ADDR_HBUF]
    rfl
  · show (rcPreP.res.toState s).getMem (ADDR_HBUF + 32#64) = _
    rw [rc_pre_mem_ne s hx10 _ (by decide) (by decide) (by decide)]; exact hm32
  · show (rcPreP.res.toState s).getMem (ADDR_HBUF + 40#64) = _
    rw [rc_pre_mem_ne s hx10 _ (by decide) (by decide) (by decide)]; exact hm40
  · show (rcPreP.res.toState s).getMem (ADDR_HBUF + 48#64) = _
    rw [rc_pre_mem_ne s hx10 _ (by decide) (by decide) (by decide)]; exact hm48
  · show (rcPreP.res.toState s).getMem (ADDR_HBUF + 56#64) = _
    rw [rc_pre_mem_ne s hx10 _ (by decide) (by decide) (by decide)]; exact hm56

private theorem rc_post_node (u1 : MachineState) (ans : BitVec 256) (useStep1 : Bool) (start : Nat)
    (hu1_12 : u1.getReg .x12 = ADDR_HOUT)
    (hu1_14 : u1.getReg .x14 = if useStep1 = true ∧ start = 0 then HI_1 else HI_A) :
    let w := rcPostP.res.toState (writeHash u1 ans)
    let res := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
    w.getReg .x28 = nodeLo0 res ∧ w.getReg .x29 = nodeLo1 res ∧ w.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) := by
  intro w res
  have hw := writeHash_getMem_words u1 ans
  rw [hu1_12] at hw
  have hm0 : (writeHash u1 ans).getMem 4160#64 = ans.extractLsb' 0 64 := hw.1
  have hm8 : (writeHash u1 ans).getMem 4168#64 = ans.extractLsb' 64 64 := hw.2.1
  have hm16 : (writeHash u1 ans).getMem 4176#64 = ans.extractLsb' 128 64 := hw.2.2.1
  have h12 : (writeHash u1 ans).getReg .x12 = ADDR_HOUT := (writeHash_getReg u1 ans .x12).trans hu1_12
  have h14 : (writeHash u1 ans).getReg .x14 = if useStep1 = true ∧ start = 0 then HI_1 else HI_A :=
    (writeHash_getReg u1 ans .x14).trans hu1_14
  refine ⟨?_, ?_, ?_⟩
  · simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, Addr.eval, h12, ADDR_HOUT,
      BitVec.add_zero, hm0, res]
    by_cases hc : useStep1 = true ∧ start = 0
    · rw [if_pos hc]; exact (step1NodeOf_parts ans).1.symm
    · rw [if_neg hc]; exact (chainNodeOf_parts ans).1.symm
  · simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h12, h14, ADDR_HOUT,
      show (4160#64 + 8#64 : Word) = 4168#64 from rfl,
      show (4160#64 + 16#64 : Word) = 4176#64 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (57#64 : Word).toNat % 64 = 57 from rfl,
      hm8, hm16, res]
    by_cases hc : useStep1 = true ∧ start = 0
    · simp only [if_pos hc, show ((HI_1 : Nat) : Word) = 143#64 from rfl]; exact (step1NodeOf_parts ans).2.1.symm
    · simp only [if_neg hc, show ((HI_A : Nat) : Word) = 135#64 from rfl]; exact (chainNodeOf_parts ans).2.1.symm
  · simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h12, h14, ADDR_HOUT,
      show (4160#64 + 16#64 : Word) = 4176#64 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      hm16, res]
    by_cases hc : useStep1 = true ∧ start = 0
    · simp only [if_pos hc, show ((HI_1 : Nat) : Word) = 143#64 from rfl]; exact (step1NodeOf_parts ans).2.2.symm
    · simp only [if_neg hc, show ((HI_A : Nat) : Word) = 135#64 from rfl]; exact (chainNodeOf_parts ans).2.2.symm

private theorem rc_post_regs (u : MachineState) (kind layer idx1 idx2 start k : Nat) (useStep1 : Bool)
    (hx5 : u.getReg .x5 = 0#64) (hx10 : u.getReg .x10 = ADDR_HBUF) (hx11 : u.getReg .x11 = 64#64)
    (hx12 : u.getReg .x12 = ADDR_HOUT)
    (hx13 : u.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (hx16 : u.getReg .x16 = BitVec.ofNat 64 (k + 2)) (hx17 : u.getReg .x17 = (1#64 <<< 33))
    (hbound : start + (k + 2) < 128) :
    let w := rcPostP.res.toState u
    w.pc = VF_PC_run_chain + 56#64 ∧
    w.getReg .x5 = 0#64 ∧ w.getReg .x10 = ADDR_HBUF ∧ w.getReg .x11 = 64#64 ∧ w.getReg .x12 = ADDR_HOUT ∧
    w.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 ∧
    w.getReg .x14 = (if useStep1 = true ∧ start + 1 = 0 then HI_1 else HI_A) ∧
    w.getReg .x16 = BitVec.ofNat 64 (k + 1) ∧ w.getReg .x17 = (1#64 <<< 33) := by
  intro w
  have hr : RegsPreserved [.x7, .x13, .x14, .x16, .x28, .x29, .x30, .x31] u w := SymState.regsPreserved rfl u _
  have hdec : BitVec.ofNat 64 (k + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) := bv_add_neg_one (by omega)
  have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
  refine ⟨by simp only [w, Result.toState_pc, rcPostP.res, E.eval, BinOp.eval, hx16, hdec, CmpOp.eval, bne_iff_ne, if_pos hne0]; rfl,
    (hr .x5 (by decide)).trans hx5, (hr .x10 (by decide)).trans hx10,
    (hr .x11 (by decide)).trans hx11, (hr .x12 (by decide)).trans hx12,
    by simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, BinOp.eval, hx13, hx17]; exact packHdr0_add_step kind layer idx1 idx2 start (by omega),
    by simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, Nat.succ_ne_zero, and_false, ↓reduceIte, HI_A]; rfl,
    by simp only [w, Result.toState_getReg, rcPostP.res, RegFile.get, E.eval, BinOp.eval, hx16, hdec],
    (hr .x17 (by decide)).trans hx17⟩

private theorem rc_post_mem_ne (u : MachineState) (a : Word) :
    (rcPostP.res.toState u).getMem a = u.getMem a :=
  rc_post_mem_eq u a

set_option maxRecDepth 16000 in
private theorem runChain_loop_p6e (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ k start (hbound : start + (k + 1) < 128) (nd : Node) (s : MachineState),
    s.pc = VF_PC_run_chain + 56#64 →
    s.getReg .x5 = 0#64 → s.getReg .x10 = ADDR_HBUF → s.getReg .x11 = 64#64 → s.getReg .x12 = ADDR_HOUT →
    s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 →
    s.getReg .x14 = (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = (1#64 <<< 33) →
    s.getReg .x28 = nodeLo0 nd → s.getReg .x29 = nodeLo1 nd → s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) →
    s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
    s.getMem (ADDR_HBUF + 32#64) = 0#64 → s.getMem (ADDR_HBUF + 40#64) = 0#64 →
    s.getMem (ADDR_HBUF + 48#64) = 0#64 → s.getMem (ADDR_HBUF + 56#64) = 0#64 →
    SimRun verifyImage s (chainIdeal kind layer idx1 idx2 word1 useStep1 start (k + 1) nd) (19 * (k + 1))
      (fun t res c => t.pc = VF_PC_run_chain + 132#64 ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainP6eClob s t ∧ MemEqOutside hashBufRange s t ∧
        c = ⟨19 * (k + 1), (21 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩) := by
  intro k
  induction k with
  | zero =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 h28 h29 h30 hm8 hm32 hm40 hm48 hm56
    have hob : rcPreP.res.obligs s := by
      simp [Result.obligs, rcPreP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10]; decide
    have hstPre := symRun_sound rcPreP (CodeAt.sub codeAt_VF_run_chain 14 5 (by decide)) s hpc hob
    let u1 := rcPreP.res.toState s
    have hpreR : RegsPreserved [.x6, .x7] s u1 := SymState.regsPreserved rfl s _
    have hregs1 : RegsPreserved runChainP6eClob s u1 := hpreR.mono (by decide)
    have hmem1 := rc_pre_mem_outside s hx10
    have hf_ec : fetch verifyImage u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_VF_run_chain 19 0x00000073#32 rfl u1 rfl, decode_ecall]
    have hu1_5 : u1.getReg .x5 = 0#64 := (hpreR .x5 (by decide)).trans hx5
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := (hpreR .x10 (by decide)).trans hx10
    have hu1_11 : u1.getReg .x11 = 64#64 := (hpreR .x11 (by decide)).trans hx11
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := (hpreR .x12 (by decide)).trans hx12
    have hu1_13 : u1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := (hpreR .x13 (by decide)).trans hx13
    have hu1_14 : u1.getReg .x14 = (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := (hpreR .x14 (by decide)).trans hx14
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 1 := (hpreR .x16 (by decide)).trans hx16
    have hu1_17 : u1.getReg .x17 = (1#64 <<< 33) := (hpreR .x17 (by decide)).trans hx17
    have hv := hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq := rc_pre_input s kind layer idx1 idx2 word1 start nd hx10 hx11 hx13 h28 h29 h30 hm8 hm32 hm40 hm48 hm56
    have hstep1 := (SimRun.steps_then hstPre (SimRun.of_hash hf_ec hu1_5 hv hq)).then_steps
      (f := fun t => rcPostP.res.toState t) (k := rcPostP.res.steps) (cyc := rcPostP.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hoblP : rcPostP.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcPostP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_sound rcPostP (CodeAt.sub codeAt_VF_run_chain 20 13 (by decide)) (writeHash u1 ans) (by rw [writeHash_pc]; rfl) hoblP)
    have hs_pre : rcPreP.res.steps = 5 := rfl
    have hs_post : rcPostP.res.steps = 13 := rfl
    have hbind := hstep1.bind
      (ideal₂ := fun ans => pure (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 0)
      (P₂ := fun u2 ans _ t res c => t = u2 ∧ res = (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans) ∧ c = ⟨0, 0, 0, 0⟩)
      (fun u2 ans _ _ _ => SimRun.of_steps_val _ (Steps.refl u2))
    refine hbind.conseq (by rw [hs_pre, hs_post]) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hw := writeHash_getMem_words u1 ans
    rw [hu1_12] at hw
    have hpc : (rcPostP.res.toState (writeHash u1 ans)).pc = VF_PC_run_chain + 132#64 := by
      simp [rcPostP.res, Result.toState_pc, E.eval, BinOp.eval, CmpOp.eval, hu1_16]; rfl
    obtain ⟨hn28, hn29, hn30⟩ := rc_post_node u1 ans useStep1 start hu1_12 hu1_14
    refine ⟨hpc, hn28, hn29, hn30,
      hregs1.trans ((writeHash_regsPreserved runChainP6eClob u1 ans).trans (SymState.regsPreserved rfl _ _) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [rc_post_mem_eq, writeHash_getMem_ne u1 ans a]
        · exact hmem1 a ha
        all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega),
      by
        have hc1 : rcPreP.res.cycles = 5 := rfl
        have hc2 : rcPostP.res.cycles = 16 := rfl
        simp only [ExecCost.add, wireCircuit, mkQuery_blocks, hs_pre, hs_post, hc1, hc2]
        rfl⟩
  | succ k' ih =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 h28 h29 h30 hm8 hm32 hm40 hm48 hm56
    have hob : rcPreP.res.obligs s := by
      simp [Result.obligs, rcPreP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10]; decide
    have hstPre := symRun_sound rcPreP (CodeAt.sub codeAt_VF_run_chain 14 5 (by decide)) s hpc hob
    let u1 := rcPreP.res.toState s
    have hpreR : RegsPreserved [.x6, .x7] s u1 := SymState.regsPreserved rfl s _
    have hregs1 : RegsPreserved runChainP6eClob s u1 := hpreR.mono (by decide)
    have hmem1 : MemEqOutside hashBufRange s u1 := rc_pre_mem_outside s hx10
    have hbuf1 : ∀ off : Word, (off = 8#64 ∨ off = 32#64 ∨ off = 40#64 ∨ off = 48#64 ∨ off = 56#64) →
        u1.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
      rcases hoff with rfl | rfl | rfl | rfl | rfl
      · exact rc_pre_mem_ne s hx10 (ADDR_HBUF + 8#64) (by decide) (by decide) (by decide)
      · exact rc_pre_mem_ne s hx10 (ADDR_HBUF + 32#64) (by decide) (by decide) (by decide)
      · exact rc_pre_mem_ne s hx10 (ADDR_HBUF + 40#64) (by decide) (by decide) (by decide)
      · exact rc_pre_mem_ne s hx10 (ADDR_HBUF + 48#64) (by decide) (by decide) (by decide)
      · exact rc_pre_mem_ne s hx10 (ADDR_HBUF + 56#64) (by decide) (by decide) (by decide)
    have hstPre' : Steps verifyImage s rcPreP.res.steps rcPreP.res.cycles u1 := hstPre
    have hu1_pc : u1.pc = VF_PC_run_chain + 76#64 := rfl
    have hf_ec : fetch verifyImage u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_VF_run_chain 19 0x00000073#32 rfl u1 hu1_pc, decode_ecall]
    have hu1_5 : u1.getReg .x5 = 0#64 := (hpreR .x5 (by decide)).trans hx5
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := (hpreR .x10 (by decide)).trans hx10
    have hu1_11 : u1.getReg .x11 = 64#64 := (hpreR .x11 (by decide)).trans hx11
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := (hpreR .x12 (by decide)).trans hx12
    have hu1_13 : u1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := (hpreR .x13 (by decide)).trans hx13
    have hu1_14 : u1.getReg .x14 = (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := (hpreR .x14 (by decide)).trans hx14
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (k' + 2) := (hpreR .x16 (by decide)).trans hx16
    have hu1_17 : u1.getReg .x17 = (1#64 <<< 33) := (hpreR .x17 (by decide)).trans hx17
    have hv := hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] :=
      rc_pre_input s kind layer idx1 idx2 word1 start nd hx10 hx11 hx13 h28 h29 h30 hm8 hm32 hm40 hm48 hm56
    clear_value u1
    have hstep1 := (SimRun.steps_then hstPre' (SimRun.of_hash hf_ec hu1_5 hv hq)).then_steps
      (f := fun t => rcPostP.res.toState t) (k := rcPostP.res.steps) (cyc := rcPostP.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hoblP : rcPostP.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcPostP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_sound rcPostP (CodeAt.sub codeAt_VF_run_chain 20 13 (by decide)) (writeHash u1 ans) (by rw [writeHash_pc, hu1_pc]; rfl) hoblP)
    have hbind := hstep1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k' + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 19 * (k' + 1))
      (P₂ := fun u2 _ _ t res c => t.pc = VF_PC_run_chain + 132#64 ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainP6eClob u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c = ⟨19 * (k' + 1), (21 + ORACLE_QUERY_RISCV_CYCLES) * (k' + 1), k' + 1, k' + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ := hP1
      have hw := writeHash_getMem_words u1 ans
      rw [hu1_12] at hw
      obtain ⟨wp, w5, w10, w11, w12, w13, w14, w16, w17⟩ :=
        rc_post_regs (writeHash u1 ans) kind layer idx1 idx2 start k' useStep1
          ((writeHash_getReg u1 ans .x5).trans hu1_5)
          ((writeHash_getReg u1 ans .x10).trans hu1_10)
          ((writeHash_getReg u1 ans .x11).trans hu1_11)
          ((writeHash_getReg u1 ans .x12).trans hu1_12)
          ((writeHash_getReg u1 ans .x13).trans hu1_13)
          ((writeHash_getReg u1 ans .x16).trans hu1_16)
          ((writeHash_getReg u1 ans .x17).trans hu1_17) hbound
      have hbuf_eq : ∀ off : Word, (off = 8#64 ∨ off = 32#64 ∨ off = 40#64 ∨ off = 48#64 ∨ off = 56#64) →
          (rcPostP.res.toState (writeHash u1 ans)).getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
        rw [rc_post_mem_ne, writeHash_getMem_ne u1 ans (ADDR_HBUF + off)]
        · exact hbuf1 off hoff
        all_goals (rw [hu1_12]; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
      obtain ⟨hn28, hn29, hn30⟩ := rc_post_node u1 ans useStep1 start hu1_12 hu1_14
      exact ih (start + 1) (by omega)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)
        (rcPostP.res.toState (writeHash u1 ans)) wp
        w5 w10 w11 w12 w13 w14 w16 w17 hn28 hn29 hn30
        (by rw [hbuf_eq 8#64 (by simp), hm8]) (by rw [hbuf_eq 32#64 (by simp), hm32])
        (by rw [hbuf_eq 40#64 (by simp), hm40]) (by rw [hbuf_eq 48#64 (by simp), hm48])
        (by rw [hbuf_eq 56#64 (by simp), hm56])
    refine hbind.conseq (by
      have hs_pre : rcPreP.res.steps = 5 := rfl
      have hs_post : rcPostP.res.steps = 13 := rfl
      omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, _,
      ⟨htpc, h28', h29', h30', hregT, hmemT, rfl⟩, _, rfl⟩ _
    have hregs2 : RegsPreserved runChainP6eClob (writeHash u1 ans) (rcPostP.res.toState (writeHash u1 ans)) := SymState.regsPreserved rfl _ _
    have hmem12 : MemEqOutside hashBufRange s (rcPostP.res.toState (writeHash u1 ans)) := fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [rc_post_mem_ne, writeHash_getMem_ne u1 ans a]
      · exact hmem1 a ha
      all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    refine ⟨htpc, h28', h29', h30',
      hregs1.trans ((writeHash_regsPreserved runChainP6eClob u1 ans).trans (hregs2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      hmem12.trans hmemT,
      by
        have hs_pre : rcPreP.res.steps = 5 := rfl
        have hc_pre : rcPreP.res.cycles = 5 := rfl
        have hs_post : rcPostP.res.steps = 13 := rfl
        have hc_post : rcPostP.res.cycles = 16 := rfl
        simp only [ExecCost.add, wireCircuit, mkQuery_blocks, hs_pre, hc_pre, hs_post, hc_post]
        congr 1 <;> ring⟩

private theorem rc_hz_p6e (s : MachineState) (hpc : s.pc = VF_PC_run_chain)
    (kind layer idx1 idx2 word1 start k : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + (k + 1) < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd) (ha1 : s.getReg .x11 = nodeLo1 nd) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start) (ha6 : s.getReg .x16 = BitVec.ofNat 64 (k + 1))
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    ∃ uZr, Steps verifyImage s 14 14 uZr ∧ uZr.pc = VF_PC_run_chain + 20#64 ∧
      RegsPreserved [.x3, .x5, .x10, .x11, .x12, .x28, .x29, .x30] s uZr ∧
      MemEqOutside hashBufRange s uZr ∧
      uZr.getReg .x5 = 0#64 ∧ uZr.getReg .x10 = ADDR_HBUF ∧ uZr.getReg .x11 = 64#64 ∧ uZr.getReg .x12 = ADDR_HOUT ∧
      uZr.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0 ∧ uZr.getReg .x14 = BitVec.ofNat 64 word1 ∧
      uZr.getReg .x15 = BitVec.ofNat 64 start ∧ uZr.getReg .x16 = BitVec.ofNat 64 (k + 1) ∧
      uZr.getReg .x17 = (if useStep1 then 1#64 else 0#64) ∧
      uZr.getReg .x28 = nodeLo0 nd ∧ uZr.getReg .x29 = nodeLo1 nd ∧ uZr.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      uZr.getMem 4128#64 = 0#64 ∧ uZr.getMem 4136#64 = 0#64 ∧ uZr.getMem 4144#64 = 0#64 ∧ uZr.getMem 4152#64 = 0#64 := by
  have st0 := symRun_sound rc0P (CodeAt.sub codeAt_VF_run_chain 0 1 (by decide)) s hpc trivial
  have hne : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
  have hpc0 : (rc0P.res.toState s).pc = VF_PC_run_chain + 4#64 := by
    simp [rc0P.res, Result.toState_pc, E.eval, CmpOp.eval, ha6, hne]; rfl
  have st1 := symRun_sound rcH1P (CodeAt.sub codeAt_VF_run_chain 1 4 (by decide)) (rc0P.res.toState s) hpc0 trivial
  have stZ := symRun_sound rcHzP (CodeAt.sub codeAt_VF_run_chain 37 8 (by decide))
    (rcH1P.res.toState (rc0P.res.toState s)) rfl (by simp [Result.obligs, rcHzP.res, Oblig.all])
  have hretZ := symRun_sound rcHzRetP (CodeAt.sub codeAt_VF_run_chain 45 1 (by decide))
    (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s))) rfl trivial
  have hr0 : RegsPreserved [] s (rc0P.res.toState s) := SymState.regsPreserved rfl s _
  have hr1 : RegsPreserved [.x3, .x28, .x29, .x30] _ (rcH1P.res.toState (rc0P.res.toState s)) := SymState.regsPreserved rfl _ _
  have hrZ : RegsPreserved [.x5, .x10, .x11, .x12] _ (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s))) := SymState.regsPreserved rfl _ _
  have hrZr : RegsPreserved [] _ (rcHzRetP.res.toState (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s)))) := SymState.regsPreserved rfl _ _
  have hmZ : MemEqOutside hashBufRange s (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s))) :=
    SymState.memEqOutside (rcH1P.res.toState (rc0P.res.toState s)) _ fun kv hkv a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcHzP.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;> (rintro rfl; simp only [Addr.eval] at h0; revert h0; decide)
  have hst := ((st0.trans st1).trans stZ).trans hretZ
  have hpc_f : (rcHzRetP.res.toState (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s)))).pc = VF_PC_run_chain + 20#64 := by
    change (rcHzP.res.toState (rcH1P.res.toState (rc0P.res.toState s))).getReg .x3 &&& ~~~1#64 = _
    rw [hrZ .x3 (by decide)]
    exact show (VF_PC_run_chain + 20#64 : Word) &&& ~~~1#64 = VF_PC_run_chain + 20#64 by decide
  refine ⟨_, hst.of_eq rfl rfl, hpc_f,
    (((hr0.mono (by decide)).trans (hr1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hrZ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hrZr.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hmZ,
    hrZr .x5 (by decide), hrZr .x10 (by decide), hrZr .x11 (by decide), hrZr .x12 (by decide),
    (hrZr .x13 (by decide)).trans ((hrZ .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans ((hr0 .x13 (by decide)).trans ha3))),
    (hrZr .x14 (by decide)).trans ((hrZ .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans ((hr0 .x14 (by decide)).trans ha4))),
    (hrZr .x15 (by decide)).trans ((hrZ .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans ((hr0 .x15 (by decide)).trans ha5))),
    (hrZr .x16 (by decide)).trans ((hrZ .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans ((hr0 .x16 (by decide)).trans ha6))),
    (hrZr .x17 (by decide)).trans ((hrZ .x17 (by decide)).trans ((hr1 .x17 (by decide)).trans ((hr0 .x17 (by decide)).trans ha7))),
    (hrZr .x28 (by decide)).trans ((hrZ .x28 (by decide)).trans (by simp [rcH1P.res, RegFile.get, E.eval, (hr0 .x10 (by decide)).trans ha0])),
    (hrZr .x29 (by decide)).trans ((hrZ .x29 (by decide)).trans (by simp [rcH1P.res, RegFile.get, E.eval, (hr0 .x11 (by decide)).trans ha1])),
    (hrZr .x30 (by decide)).trans ((hrZ .x30 (by decide)).trans (by simp [rcH1P.res, RegFile.get, E.eval, (hr0 .x12 (by decide)).trans ha2])),
    by simp [Result.toState_getMem, rcHzRetP.res, rcHzP.res, memEval, Addr.eval, E.eval],
    by simp [Result.toState_getMem, rcHzRetP.res, rcHzP.res, memEval, Addr.eval, E.eval],
    by simp [Result.toState_getMem, rcHzRetP.res, rcHzP.res, memEval, Addr.eval, E.eval],
    by simp [Result.toState_getMem, rcHzRetP.res, rcHzP.res, memEval, Addr.eval, E.eval]⟩

private theorem rc_h2b_p6e (u2a : MachineState) (hpc : u2a.pc = VF_PC_run_chain + 28#64)
    (start : Nat) (useStep1 : Bool) (hstart : start < 128)
    (h14 : u2a.getReg .x14 = HI_A) (h15 : u2a.getReg .x15 = BitVec.ofNat 64 start)
    (h17 : u2a.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    ∃ u2b kb, kb ≤ 3 ∧ Steps verifyImage u2a kb kb u2b ∧ u2b.pc = VF_PC_run_chain + 40#64 ∧
      u2b.getReg .x14 = (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
      RegsPreserved [.x14] u2a u2b ∧ ∀ a, u2b.getMem a = u2a.getMem a := by
  have s_br1 := symRun_sound rcBr1P (CodeAt.sub codeAt_VF_run_chain 7 1 (by decide)) u2a hpc trivial
  have v1r : RegsPreserved [] u2a (rcBr1P.res.toState u2a) := SymState.regsPreserved rfl u2a _
  by_cases hs0 : start = 0
  · subst hs0
    have v1pc : (rcBr1P.res.toState u2a).pc = VF_PC_run_chain + 32#64 := by
      simp [rcBr1P.res, Result.toState_pc, E.eval, CmpOp.eval, h15]; rfl
    have s_br2 := symRun_sound rcBr2P (CodeAt.sub codeAt_VF_run_chain 8 1 (by decide)) (rcBr1P.res.toState u2a) v1pc trivial
    have v2r : RegsPreserved [] _ (rcBr2P.res.toState (rcBr1P.res.toState u2a)) := SymState.regsPreserved rfl _ _
    cases useStep1
    · have v2pc : (rcBr2P.res.toState (rcBr1P.res.toState u2a)).pc = VF_PC_run_chain + 40#64 := by
        simp [rcBr2P.res, Result.toState_pc, E.eval, CmpOp.eval, v1r .x17 (by decide), h17]; rfl
      exact ⟨_, 2, by decide, s_br1.trans s_br2, v2pc,
        (v2r .x14 (by decide)).trans ((v1r .x14 (by decide)).trans h14),
        (v1r.trans (c := []) v2r (by decide) (by decide)).mono (by decide), fun _ => rfl⟩
    · have v2pc : (rcBr2P.res.toState (rcBr1P.res.toState u2a)).pc = VF_PC_run_chain + 36#64 := by
        simp [rcBr2P.res, Result.toState_pc, E.eval, CmpOp.eval, v1r .x17 (by decide), h17]; rfl
      have s_set := symRun_sound rcSet143P (CodeAt.sub codeAt_VF_run_chain 9 1 (by decide))
        (rcBr2P.res.toState (rcBr1P.res.toState u2a)) v2pc trivial
      have v3r : RegsPreserved [.x14] _ (rcSet143P.res.toState (rcBr2P.res.toState (rcBr1P.res.toState u2a))) := SymState.regsPreserved rfl _ _
      exact ⟨_, 3, le_rfl, (s_br1.trans s_br2).trans s_set, rfl, rfl,
        (v1r.trans (c := []) v2r (by decide) (by decide)).trans v3r (by decide) (by decide), fun _ => rfl⟩
  · have hsn : BitVec.ofNat 64 start ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hs0 this
    have v1pc : (rcBr1P.res.toState u2a).pc = VF_PC_run_chain + 40#64 := by
      simp [rcBr1P.res, Result.toState_pc, E.eval, CmpOp.eval, h15, hsn]; rfl
    exact ⟨_, 1, by decide, s_br1, v1pc, by simp [hs0, (v1r .x14 (by decide)).trans h14], v1r.mono (by decide), fun _ => rfl⟩

private theorem rc_head_p6e (s : MachineState) (hpc : s.pc = VF_PC_run_chain)
    (kind layer idx1 idx2 word1 start k : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + (k + 1) < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd) (ha1 : s.getReg .x11 = nodeLo1 nd) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start) (ha6 : s.getReg .x16 = BitVec.ofNat 64 (k + 1))
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    ∃ u2 kb, kb ≤ 23 ∧ Steps verifyImage s kb kb u2 ∧ u2.pc = VF_PC_run_chain + 56#64 ∧
      RegsPreserved runChainP6eClob s u2 ∧ MemEqOutside hashBufRange s u2 ∧
      u2.getReg .x5 = 0#64 ∧ u2.getReg .x10 = ADDR_HBUF ∧ u2.getReg .x11 = 64#64 ∧ u2.getReg .x12 = ADDR_HOUT ∧
      u2.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 ∧
      u2.getReg .x14 = (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
      u2.getReg .x16 = BitVec.ofNat 64 (k + 1) ∧ u2.getReg .x17 = (1#64 <<< 33) ∧
      u2.getReg .x28 = nodeLo0 nd ∧ u2.getReg .x29 = nodeLo1 nd ∧ u2.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      u2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
      u2.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ u2.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
      u2.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ u2.getMem (ADDR_HBUF + 56#64) = 0#64 := by
  obtain ⟨uZr, stZ, huZr_pc, hrZ, hmZ, hz5, hz10, hz11, hz12, hz13, hz14, hz15, hz16, hz17, hz28, hz29, hz30,
    hm32, hm40, hm48, hm56⟩ := rc_hz_p6e s hpc kind layer idx1 idx2 word1 start k useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hob2 : rcH2aP.res.obligs uZr := by
    simp [Result.obligs, rcH2aP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz10]; decide
  have st2a := symRun_sound rcH2aP (CodeAt.sub codeAt_VF_run_chain 5 2 (by decide)) uZr huZr_pc hob2
  have hr2a : RegsPreserved [.x14] uZr (rcH2aP.res.toState uZr) := SymState.regsPreserved rfl uZr _
  have hm2a : MemEqOutside hashBufRange uZr (rcH2aP.res.toState uZr) :=
    SymState.memEqOutside uZr _ fun kv hkv a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcH2aP.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      rintro rfl; simp only [Addr.eval, E.eval, hz10, ADDR_HBUF] at h0; revert h0; decide
  have hm2a_8 : (rcH2aP.res.toState uZr).getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 := by
    simp only [Result.toState_getMem, rcH2aP.res, memEval, Addr.eval, E.eval, hz10, ADDR_HBUF, if_true, hz14]
  have hm2a_ne : ∀ off : Word, off ≠ 8#64 → (rcH2aP.res.toState uZr).getMem (ADDR_HBUF + off) = uZr.getMem (ADDR_HBUF + off) := fun off hoff => by
    simp only [Result.toState_getMem, rcH2aP.res, memEval, Addr.eval, E.eval, hz10, ADDR_HBUF]
    rw [if_neg (by intro h; apply hoff; have h' := congrArg (fun x => x - 4096#64) h; simpa using h')]
  obtain ⟨u2b, kb, hkb, st2b, hu2b_pc, hu2b_14, hr2b, hm2b⟩ :=
    rc_h2b_p6e (rcH2aP.res.toState uZr) rfl start useStep1 (by omega) rfl
      ((hr2a .x15 (by decide)).trans hz15) ((hr2a .x17 (by decide)).trans hz17)
  have st2c := symRun_sound rcH2cP (CodeAt.sub codeAt_VF_run_chain 10 4 (by decide)) u2b hu2b_pc trivial
  have hr2c : RegsPreserved [.x6, .x13, .x17] u2b (rcH2cP.res.toState u2b) := SymState.regsPreserved rfl u2b _
  have hu2_13 : (rcH2cP.res.toState u2b).getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := by
    simp only [Result.toState_getReg, rcH2cP.res, RegFile.get, E.eval, BinOp.eval,
      (hr2b .x13 (by decide)).trans ((hr2a .x13 (by decide)).trans hz13),
      (hr2b .x15 (by decide)).trans ((hr2a .x15 (by decide)).trans hz15)]
    exact packHdr0_or_step kind layer idx1 idx2 start (by omega)
  have hr_all : RegsPreserved runChainP6eClob s (rcH2cP.res.toState u2b) :=
    (((hrZ.mono (by decide)).trans (hr2a.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hr2b.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hr2c.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hst := ((stZ.trans st2a).trans st2b).trans st2c
  refine ⟨_, 14 + 2 + kb + 4, by omega, hst.of_eq rfl rfl, rfl, hr_all,
    hmZ.trans (hm2a.trans (fun a _ => hm2b a)),
    (hr2c .x5 (by decide)).trans ((hr2b .x5 (by decide)).trans ((hr2a .x5 (by decide)).trans hz5)),
    (hr2c .x10 (by decide)).trans ((hr2b .x10 (by decide)).trans ((hr2a .x10 (by decide)).trans hz10)),
    (hr2c .x11 (by decide)).trans ((hr2b .x11 (by decide)).trans ((hr2a .x11 (by decide)).trans hz11)),
    (hr2c .x12 (by decide)).trans ((hr2b .x12 (by decide)).trans ((hr2a .x12 (by decide)).trans hz12)),
    hu2_13, (hr2c .x14 (by decide)).trans hu2b_14,
    (hr2c .x16 (by decide)).trans ((hr2b .x16 (by decide)).trans ((hr2a .x16 (by decide)).trans hz16)),
    rfl,
    (hr2c .x28 (by decide)).trans ((hr2b .x28 (by decide)).trans ((hr2a .x28 (by decide)).trans hz28)),
    (hr2c .x29 (by decide)).trans ((hr2b .x29 (by decide)).trans ((hr2a .x29 (by decide)).trans hz29)),
    (hr2c .x30 (by decide)).trans ((hr2b .x30 (by decide)).trans ((hr2a .x30 (by decide)).trans hz30)),
    (hm2b _).trans hm2a_8,
    (hm2b _).trans ((hm2a_ne 32#64 (by decide)).trans hm32),
    (hm2b _).trans ((hm2a_ne 40#64 (by decide)).trans hm40),
    (hm2b _).trans ((hm2a_ne 48#64 (by decide)).trans hm48),
    (hm2b _).trans ((hm2a_ne 56#64 (by decide)).trans hm56)⟩

theorem runChain_p6e (s : MachineState) (hpc : s.pc = VF_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd) (ha1 : s.getReg .x11 = nodeLo1 nd) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start) (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SimRun verifyImage s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (27 + 19 * steps)
      (fun t res c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧ t.getReg .x11 = nodeLo1 res ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainP6eClob s t ∧ MemEqOutside hashBufRange s t ∧
        c.steps ≤ 27 + 19 * steps ∧ c.cycles ≤ 27 + (21 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧ c.calls = steps) := by
  cases steps with
  | zero =>
    have st0 := symRun_sound rc0P (CodeAt.sub codeAt_VF_run_chain 0 1 (by decide)) s hpc trivial
    let u0 := rc0P.res.toState s
    have hr0 : RegsPreserved [] s u0 := SymState.regsPreserved rfl s _
    have hpc0 : u0.pc = VF_PC_run_chain + BitVec.ofNat 64 (4 * 36) := by
      simp [u0, rc0P.res, Result.toState_pc, E.eval, CmpOp.eval, ha6]; rfl
    have hret := Steps.of_ret codeAt_VF_run_chain 36 rfl u0 hpc0
    refine (SimRun.of_steps_val nd (st0.trans hret)).conseq (by decide) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by change u0.getReg .x1 &&& ~~~1#64 = _; rw [hr0 .x1 (by decide)], ha0, ha1, ha2,
      fun r hr => by rw [MachineState.getReg_setPC]; exact hr0.mono (by decide) r hr,
      fun a _ => by rw [MachineState.getMem_setPC]; rfl,
      by decide, by decide, rfl, rfl⟩
  | succ k =>
    obtain ⟨u2, kb, hkb, hhead, hu2p, hr_all, hm_all, u5, u10, u11, u12, u13, u14, u16, u17, u28, u29, u30, m8, m32, m40, m48, m56⟩ :=
      rc_head_p6e s hpc kind layer idx1 idx2 word1 start k useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    have hloop := runChain_loop_p6e kind layer idx1 idx2 word1 useStep1 k start hbound nd u2 hu2p
      u5 u10 u11 u12 u13 u14 u16 u17 u28 u29 u30 m8 m32 m40 m48 m56
    have hcomb := (SimRun.steps_then hhead hloop).then_steps
      (f := fun t => (rcExP.res.toState t).setPC ((rcExP.res.toState t).getReg .x1 &&& ~~~1#64))
      (k := 4) (cyc := 4) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have stEx := symRun_sound rcExP (CodeAt.sub codeAt_VF_run_chain 33 3 (by decide)) t htpc trivial
        have hret := Steps.of_ret codeAt_VF_run_chain 36 rfl (rcExP.res.toState t) rfl
        exact Steps.of_eq (stEx.trans hret) rfl rfl)
    refine hcomb.conseq (by omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, h28, h29, h30, hrv, hmv, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hre : RegsPreserved runChainP6eClob v (rcExP.res.toState v) := SymState.regsPreserved rfl v _
    exact ⟨by change (rcExP.res.toState v).getReg .x1 &&& ~~~1#64 = _; rw [hre .x1 (by decide), hrv .x1 (by decide), hr_all .x1 (by decide)],
      h28, h29, h30,
      hr_all.trans (hrv.trans (hre.trans (fun _ _ => rfl) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      hm_all.trans (hmv.trans fun _ _ => rfl),
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
      by simp [ExecCost.add], by simp [ExecCost.add]⟩

end ShrincsGolfCandidate.S2769.Machine.Survive

section E1FtsVerBase

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def Sim (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (K B : Nat) (Q : MachineState → α → Prop) : Prop :=
  SimRun Survive.verifyImage s ideal K (fun t r c => Q t r ∧ Cost c K B)

theorem Sim.mono {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K B K' B' : Nat} {Q Q' : MachineState → α → Prop}
    (h : Sim s i K B Q) (hK : K ≤ K') (hB : B ≤ B') (hQ : ∀ t a, Q t a → Q' t a) : Sim s i K' B' Q' :=
  SimRun.conseq h hK fun t a c ⟨hq, h1, h2⟩ _ => ⟨hQ t a hq, by omega, h2.trans hB⟩

theorem Sim.pure {s : MachineState} {α : Type} {a : α} {Q : MachineState → α → Prop} (h : Q s a) : Sim s (pure a) 0 0 Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨h, by simp [Cost]⟩

theorem Sim.steps {s t : MachineState} {k cyc : Nat} {α : Type} {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Prop}
    (hs : Steps Survive.verifyImage s k cyc t) (K1 : Nat) (h1 : k ≤ K1) (h2 : cyc ≤ K1) (h : Sim t i K B Q) : Sim s i (K1 + K) B Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨hq, h3, h4⟩, _, hc⟩ _ => by
    subst hc; exact ⟨hq, by simp only [Cost, ExecCost.add, Nat.zero_add]; constructor <;> omega⟩

theorem Sim.bind {s : MachineState} {α β : Type} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K B K' B' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Sim s i K B P) (h' : ∀ t a, P t a → Sim t (j a) K' B' Q) : Sim s (i >>= j) (K + K') (B + B') Q :=
  SimRun.bind_flat h fun t a c ⟨hp, h1, h2⟩ _ => (h' t a hp).conseq le_rfl fun u b c' ⟨hq, h3, h4⟩ _ =>
    ⟨hq, by simp only [Cost, ExecCost.add, Nat.mul_add] at *; constructor <;> omega⟩

theorem blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg ((Survive.CODE_bgs_verify.drop off).take n) pc fuel = some r) (hp : pc = Survive.VF_PC_bgs_verify + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ Survive.CODE_bgs_verify.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub Survive.codeAt_VF_bgs_verify off n hl) s hpc ho

theorem resRegs {clob : List Reg} {r : Result} (h : regFilePreserved clob r.st.regs = true) (s : MachineState) : RegsPreserved clob s (r.toState s) :=
  SymState.regsPreserved h s _
theorem resMem {r : Result} (h : r.st.mem = []) (s : MachineState) (a : Word) : (r.toState s).getMem a = s.getMem a := SymState.memEq_of_nil h s _ a

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

structure Env (gd : GoodDigest) (p : ParsedSig) where
  s0 : MachineState
  sp : Word
  ra : Word
  ro : Survive.RodataAt s0
  sig : Survive.SigInMem s0 p
  dg : Survive.DigMem s0 gd
  sl : Survive.SlotsInMem s0 gd.pos p
  hd : ∀ j, p.hi j < pathRad.getD j.val 0
  non : p.non 4 < 128
  al : sp.toNat % 8 = 0
  lo : 0x200000 ≤ sp.toNat
  hi : sp.toNat + 144 ≤ Survive.RO_FOLD_ODD

variable {gd : GoodDigest} {p : ParsedSig}

def Env.rg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260), (e.sp.toNat, e.sp.toNat + 144)]

structure Fr (e : Env gd p) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = e.sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 gd.pos.nat
  mem : MemEqOutside e.rg e.s0 s
  ra : s.getMem e.sp = e.ra
  gp : RegsPreserved (.x2 :: .x3 :: allClob) e.s0 s

theorem Env.slot (e : Env gd p) {k : Nat} (hk : k < 144) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Survive.RO_FOLD_ODD at this; omega)]

theorem Env.slotOk (e : Env gd p) {k : Nat} (hk : k + 8 ≤ 144) (h8 : k % 8 = 0) : accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al
  exact accessValid_of_nat _ 8 (by rw [e.slot (by omega)]; unfold Survive.RO_FOLD_ODD MEMORY_BYTES at *; omega) (by rw [e.slot (by omega)]; omega)

theorem Fr.get {e : Env gd p} {s : MachineState} (h : Fr e s) (a : Nat)
    (ha : (0x1060 ≤ a ∧ a < 0x1240) ∨ (0x1260 ≤ a ∧ a < 0x200000) ∨ (Survive.RO_FOLD_ODD ≤ a ∧ a < 2 ^ 64)) :
    s.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := by
  have h1 := e.lo; have h2 := e.hi
  refine h.mem _ fun rng hr => ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> unfold Survive.RO_FOLD_ODD at * <;> omega

def callRg : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260)]

theorem callRg_slot (e : Env gd p) {k : Nat} (hk : k < 144) :
    ∀ rng ∈ callRg, (e.sp + BitVec.ofNat 64 k).toNat < rng.1 ∨ rng.2 ≤ (e.sp + BitVec.ofNat 64 k).toNat := by
  have h1 := e.lo
  intro rng hr
  rw [e.slot hk]
  simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only <;> omega

theorem hash_callRg {s t : MachineState} (h : MemEqOutside hashBufRange s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [hashBufRange, List.mem_singleton] at hr; subst hr; simp [callRg])
theorem memAll {rg : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rg s t := fun a _ => h a

theorem Fr.step {e : Env gd p} {s t : MachineState} (h : Fr e s) {c : List Reg} (hr : RegsPreserved c s t) (hm : MemEqOutside callRg s t)
    (hc : ∀ r ∈ [Reg.x2, .x8], r ∉ c) (hg : ∀ r ∈ c, r ∈ Reg.x2 :: .x3 :: allClob := by decide) : Fr e t where
  gp := h.gp.trans hr (fun _ h => h) hg
  x2 := (hr _ (hc _ (by simp))).trans h.x2
  x8 := (hr _ (hc _ (by simp))).trans h.x8
  mem := h.mem.trans (hm.mono fun a ha rng hr => ha rng (by
    simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [Env.rg]))
  ra := by
    have := hm (e.sp + BitVec.ofNat 64 0) (callRg_slot e (by omega))
    rw [BitVec.add_zero] at this; exact this.trans h.ra

structure Lv (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Fr e s where
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r)
  digs : FDigs s r (gd.ch.digitsAt gd.pos.U r)

def MergeSpec : Prop :=
  ∀ {gd : GoodDigest} {p : ParsedSig} (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState),
    r < 14 → s.pc = 0x1f28#64 → Lv e r s → s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) →
    s.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 →
    NodeRegs s .x12 .x13 .x14 q.1 → NodeRegs s .x15 .x16 .x17 q.2 →
    s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) →
    s.getReg .x22 = BitVec.ofNat 64 (gd.owner r) →
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q) 306 2
      (fun t nd => Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) ∧
        t.pc = 0x16c8#64 ∧ NodeRegs t .x10 .x11 .x12 nd)

theorem caps_le (r : Nat) : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide

theorem Lv.step {e : Env gd p} {r : Nat} {s t : MachineState} (h : Lv e r s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: .x3 :: allClob := by decide) : Lv e r t where
  toFr := h.toFr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x9 := (hr _ (hc _ (by simp))).trans h.x9
  x24 := (hr _ (hc _ (by simp))).trans h.x24
  x21 := (hr _ (hc _ (by simp))).trans h.x21
  rnd := (hash_callRg hm _ (callRg_slot e (k := 104) (by omega))).trans h.rnd
  digs := fun d hd => by
    have := caps_le r
    refine (hm _ fun rng hr => ?_).trans (h.digs d hd)
    simp only [hashBufRange, List.mem_singleton] at hr; subst hr
    right; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem roundAddr (U ow r : Nat) (hr : r < 15) :
    Survive.roundCap U ow r % 8 = 0 ∧ Survive.RO_FOLD_ODD ≤ Survive.roundCap U ow r ∧
    Survive.roundCap U ow r + 8 ≤ MEMORY_BYTES := by
  unfold Survive.roundCap
  split
  · unfold Survive.rankCap
    obtain ⟨ha,hb,hc⟩ := Survive.rankBase_bounds U ow 1
    unfold Survive.RO_FOLD_ODD Survive.RO_F_MID Survive.RO_TOP_LIMIT MEMORY_BYTES at *
    omega
  · unfold Survive.RO_F_ROUNDS Survive.RODATA_LO Survive.RO_FOLD_ODD MEMORY_BYTES
    omega

theorem roundL_le (r : Nat) : 2 ≤ roundL r ∧ roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
theorem roundL_caps : ∀ r < 15, roundL r ≤ (S2795.caps r).length := by decide
theorem cap_le (gd : GoodDigest) (r : Nat) (hr : r < 15) (d : Nat) (hd : d < 4) :
    CodeW.capAt gd.pos.U (gd.owner r) r d ≤ 19 := by
  unfold CodeW.capAt CodeW.capsAt
  split
  · split_ifs <;> revert d <;> decide
  · exact (by decide : ∀ i < 15, ∀ j < 4, CodeW.cap i j ≤ 19) r hr d hd
theorem edge_le : ∀ r < 15, ∀ d < roundL r, 1 + ftsEdgeOff r + d < 133 := by decide

theorem owner_lt (gd : GoodDigest) (r : Nat) : gd.owner r < 512 := by
  unfold GoodDigest.owner
  cases r with
  | zero =>
    have h1 : gd.pos.U ≤ 64 := by
      unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
    have h2 : 0 < gd.pos.U := Nat.two_pow_pos _
    exact lt_of_lt_of_le (Nat.mod_lt _ h2) (by omega)
  | succ r => unfold CodeW.owner; split_ifs
              · exact Nat.mod_lt _ (by decide)
              · decide

theorem leaf_lt (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.leaf r < 2 ^ roundL r := by
  rw [Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt

theorem digits_mem (gd : GoodDigest) {r : Nat} (hr : r < 15) :
    gd.ch.digitsAt gd.pos.U r ∈ CodeW.wordsAt gd.pos.U (gd.owner r) r := by
  rw [CodeW.Choice.digitsAt, dif_pos hr, CodeW.digitsAt]
  have h : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.wordsAt gd.pos.U (gd.owner r) r).length := by
    rw [(CodeW.wordsAt_ok _ _ _ hr).1]
    exact (gd.ch.wd ⟨r,hr⟩).isLt
  unfold GoodDigest.owner at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem digit_le (gd : GoodDigest) {r d : Nat} (hr : r < 15) (hd : d < (S2795.caps r).length) :
    (gd.ch.digitsAt gd.pos.U r).getD d 0 ≤ CodeW.capAt gd.pos.U (gd.owner r) r d := by
  obtain ⟨h1, _, h3⟩ := (CodeW.wordsAt_ok _ _ _ hr).2 _ (digits_mem gd hr)
  apply h3 d
  rw [h1]
  unfold CodeW.capsAt
  split
  · subst r
    split_ifs <;> exact hd
  · rwa [CodeW.caps_length_s2795]

theorem word1 (pos ow : Nat) (hpos : pos < 2 ^ 40) (how : ow < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 ow <<< 48) = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
  rw [bv_or_shift_eq_add (k := 48) (by omega) (by decide) (by omega)]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hpos, Nat.mod_eq_of_lt how]; simp

theorem hdrGuard (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    ((768#64 ||| (BitVec.ofNat 64 r <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_GUARD, show (3#64 <<< 8 : Word) = 768#64 from rfl] using h
theorem hdrNode (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    ((1280#64 ||| (BitVec.ofNat 64 r <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_NODE r idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_NODE r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_NODE, show (5#64 <<< 8 : Word) = 1280#64 from rfl] using h
theorem hdrLeaf (r lf : Nat) (hr : r < 16) (hi : lf < 4096) :
    (1024#64 ||| (BitVec.ofNat 64 r <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_LEAF r lf 0 0 (by decide) (by decide) hr hi (by decide) (by decide)
  simpa [KIND_BGS_LEAF, show (4#64 <<< 8 : Word) = 1024#64 from rfl] using h
theorem hdrMerkle (idx k : Nat) (hi : idx < 4096) (hk : k < 32) :
    (1536#64 ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 k <<< 28) = packHdr0 0 KIND_BGS_MERKLE 0 idx k 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_MERKLE 0 idx k 0 (by decide) (by decide) (by decide) hi hk (by decide)
  simpa [KIND_BGS_MERKLE, show (6#64 <<< 8 : Word) = 1536#64 from rfl] using h
theorem hdrLast (lf : Nat) (hi : lf < 4096) : 536929024#64 ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_GUARD 14 lf 2 0 0 := by
  rw [← hdrGuard 14 lf 2 (by decide) hi (by decide), BitVec.or_assoc (768#64 ||| _), BitVec.or_comm (BitVec.ofNat 64 lf <<< 16), ← BitVec.or_assoc]
  rfl

theorem and1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]
theorem xor1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have h : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow hn (by decide)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt h]
theorem shr1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]

theorem chainCall (s : MachineState) (hpc : s.pc = Survive.VF_PC_run_chain) (pos r ow d idx start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h3 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0)
    (h4 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) (h7 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (27 + 21 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved Survive.runChainP6eClob s t ∧ MemEqOutside hashBufRange s t) := by
  have h := Survive.runChain_p6e s hpc KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) start steps _ nd hb hn.1 hn.2.1 hn.2.2 h3 h4 h5 h6 h7
  rw [chainIdeal_eq_ftsChainM] at h
  refine h.conseq (by omega) ?_
  rintro t a c ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ _
  refine ⟨⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩, ?_, by omega⟩
  rw [h9, Nat.add_mul] at *; omega

theorem mergeCall (s : MachineState) (hpc : s.pc = Survive.VF_PC_hash_merge_m) (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (h0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0) (h1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hl : NodeRegs s .x12 .x13 .x14 l) (hr : NodeRegs s .x15 .x16 .x17 r) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 19 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside hashBufRange s t) := by
  refine (Survive.hashMergeN_p6e s hpc kind layer word1 idx1 idx2 step l r h0 h1 hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2).conseq le_rfl ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerBase

section E1FtsVerClimb

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

abbrev cut (off n : Nat) : List (BitVec 32) := (Survive.CODE_bgs_verify.drop off).take n
shrincs_block c1 := symRun {} (cut 65 4) 0x16d0#64 40
shrincs_block c2a := symRun {} (cut 70 5) 0x16e4#64 40
shrincs_block mkTwBlk := symRun {} (cut 219 9) 0x1938#64 40
shrincs_block c2b := symRun {} (cut 75 4) 0x16f8#64 40
shrincs_block c3 := symRun {} (cut 79 3) 0x1708#64 40
shrincs_block c4a := symRun {} (cut 82 11) 0x1714#64 40
shrincs_block c4b := symRun {} (cut 93 8) 0x1740#64 40
shrincs_block c5 := symRun {} (cut 101 2) 0x1760#64 40
shrincs_block c6e := symRun {} (cut 103 7) 0x1768#64 40
shrincs_block c6o := symRun {} (cut 110 6) 0x1784#64 40
shrincs_block c7 := symRun {} (cut 116 2) 0x179c#64 40
shrincs_block c8 := symRun {} (cut 118 1) 0x17a4#64 40
shrincs_block c9 := symRun {} (cut 119 7) 0x17a8#64 40
shrincs_block c10 := symRun {} (cut 126 10) 0x17c4#64 40
shrincs_block c10n := symRun {} (cut 136 4) 0x17ec#64 40
shrincs_block c10j := symRun {} (cut 140 1) 0x17fc#64 40
shrincs_block c11 := symRun {} (cut 141 2) 0x1800#64 40
shrincs_block c12 := symRun {} (cut 143 1) 0x1808#64 40
shrincs_block c13 := symRun {} (cut 144 1) 0x180c#64 40
shrincs_block c14 := symRun {} (cut 145 2) 0x1810#64 40
shrincs_block c15a := symRun {} (cut 147 1) 0x1818#64 40
shrincs_block mv18Blk := symRun {} (cut 215 4) 0x1928#64 40
shrincs_block c15b := symRun {} (cut 148 2) 0x181c#64 40

structure Hd (e : Env gd p) (r d idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lv : Lv e r s
  pc : s.pc = 0x16d0#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

structure Mid (e : Env gd p) (r d idx : Nat) (s : MachineState) : Prop where
  lv : Lv e r s
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x27 : s.getReg .x27 = BitVec.ofNat 64 (CodeW.capAt gd.pos.U (gd.owner r) r d)

theorem Mid.step {e : Env gd p} {r d idx : Nat} {s t : MachineState} (h : Mid e r d idx s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21, .x25, .x23, .x26, .x27], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: .x3 :: allClob := by decide) : Mid e r d idx t where
  lv := h.lv.step hr hm (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x25 := (hr _ (hc _ (by simp))).trans h.x25
  x23 := (hr _ (hc _ (by simp))).trans h.x23
  x26 := (hr _ (hc _ (by simp))).trans h.x26
  x27 := (hr _ (hc _ (by simp))).trans h.x27

theorem byteAt (s : MachineState) (a b : Nat) (h8 : a % 8 = 0) (hb : b < 8) (ha : a + 8 < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + b)) = extractByte (s.getMem (BitVec.ofNat 64 a)) b := by
  have e := bv_ofNat_toNat_of_lt (n := a) (by omega)
  have h := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [e]; exact h8) 0 b hb (by rw [e]; omega)
  rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  exact h

theorem Fr.rndByte {e : Env gd p} {s : MachineState} (h : Fr e s) {r : Nat} (hr : r < 15)
    {d : Nat} (hd : d < 8) :
    (extractByte (s.getMem (BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r))) d).zeroExtend 64 =
      BitVec.ofNat 64 (Survive.roundField gd.pos.U (gd.owner r) r d) := by
  obtain ⟨al,lo,hi⟩ := roundAddr gd.pos.U (gd.owner r) r hr
  unfold MEMORY_BYTES at hi
  rw [h.get _ (by omega), ← byteAt e.s0 _ d al hd (by omega)]
  exact e.ro.roundCapByte _ _ _ _ hr hd

private theorem lvlA_call (v : MachineState) (r d idx : Nat) (cur : Node) (pos ow cap : Nat)
    (hpc : v.pc = 0x16e4#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096)
    (hnv : NodeRegs v .x18 .x19 .x20 cur)
    (h9 : v.getReg .x9 = BitVec.ofNat 64 r) (h23 : v.getReg .x23 = BitVec.ofNat 64 idx)
    (h24 : v.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h26 : v.getReg .x26 = BitVec.ofNat 64 d) (h27 : v.getReg .x27 = BitVec.ofNat 64 cap) :
    ∃ w, Steps Survive.verifyImage v 18 18 w ∧ w.pc = Survive.VF_PC_run_chain ∧
      w.getReg .x1 = 0x1708#64 ∧ NodeRegs w .x10 .x11 .x12 cur ∧
      w.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 ∧
      w.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
      w.getReg .x15 = BitVec.ofNat 64 0 ∧ w.getReg .x16 = BitVec.ofNat 64 cap ∧
      w.getReg .x17 = 0#64 ∧
      RegsPreserved [.x1, .x3, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] v w ∧
      (∀ a, w.getMem a = v.getMem a) := by
  have st3a := blk 70 5 c2a rfl (by decide) v hpc trivial
  let w1 := c2a.res.toState v
  have w1r : RegsPreserved [.x3, .x7, .x10, .x11, .x12] v w1 := resRegs rfl v
  have w1_3 : w1.getReg .x3 = 0x16f8#64 := rfl
  have w1_7 : w1.getReg .x7 = v.getReg .x23 := rfl
  have w1_10 : w1.getReg .x10 = v.getReg .x18 := rfl
  have w1_11 : w1.getReg .x11 = v.getReg .x19 := rfl
  have w1_12 : w1.getReg .x12 = v.getReg .x20 := rfl
  have hm_w1 : ∀ a, w1.getMem a = v.getMem a := resMem rfl v
  have st3t := blk 219 9 mkTwBlk rfl (by decide) w1 rfl trivial
  let w2 := mkTwBlk.res.toState w1
  have w2r : RegsPreserved [.x5, .x13, .x14] w1 w2 := resRegs rfl w1
  have w2_13 : w2.getReg .x13 = ((768#64 ||| (w1.getReg .x9 <<< 12)) ||| (w1.getReg .x7 <<< 16)) ||| (w1.getReg .x26 <<< 28) := by
    simp [w2, mkTwBlk.res, RegFile.get, E.eval, BinOp.eval]
  have w2_14 : w2.getReg .x14 = w1.getReg .x24 := rfl
  have hm_w2 : ∀ a, w2.getMem a = w1.getMem a := resMem rfl w1
  have w2pc : w2.pc = 0x16f8#64 := by change w1.getReg .x3 &&& ~~~1#64 = _; rw [w1_3]; decide
  have st3b := blk 75 4 c2b rfl (by decide) w2 w2pc trivial
  let w := c2b.res.toState w2
  have w3r : RegsPreserved [.x1, .x15, .x16, .x17] w2 w := resRegs rfl w2
  have wr : RegsPreserved [.x1, .x3, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] v w :=
    (w1r.trans (c := [.x3, .x5, .x7, .x10, .x11, .x12, .x13, .x14]) w2r (by decide) (by decide)).trans w3r (by decide) (by decide)
  refine ⟨w, Steps.of_eq ((st3a.trans st3t).trans st3b) rfl rfl, rfl, rfl,
    ⟨(w3r .x10 (by decide)).trans ((w2r .x10 (by decide)).trans (w1_10.trans hnv.1)),
     (w3r .x11 (by decide)).trans ((w2r .x11 (by decide)).trans (w1_11.trans hnv.2.1)),
     (w3r .x12 (by decide)).trans ((w2r .x12 (by decide)).trans (w1_12.trans hnv.2.2))⟩,
    ?_, (w3r .x14 (by decide)).trans (w2_14.trans ((w1r .x24 (by decide)).trans h24)), rfl,
    (w2r .x27 (by decide)).trans ((w1r .x27 (by decide)).trans h27), rfl, wr,
    fun a => (resMem rfl w2 a).trans ((hm_w2 a).trans (hm_w1 a))⟩
  rw [w3r .x13 (by decide), w2_13, (w1r .x9 (by decide)).trans h9, w1_7, h23,
    (w1r .x26 (by decide)).trans h26]
  exact hdrGuard r idx d (by omega) hi (by omega)

theorem lvlA {e : Env gd p} {r d idx : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d idx 0 (CodeW.capAt gd.pos.U (gd.owner r) r d) cur) (23 + (27 + 21 * CodeW.capAt gd.pos.U (gd.owner r) r d)) (CodeW.capAt gd.pos.U (gd.owner r) r d) (fun t a =>
      Mid e r d idx t ∧ t.pc = 0x1708#64 ∧ NodeRegs t .x10 .x11 .x12 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le gd r hr d (by omega)
  obtain ⟨al,lo,hiAddr⟩ := roundAddr gd.pos.U (gd.owner r) r hr
  unfold MEMORY_BYTES at hiAddr
  have hrnd := h.lv.rnd
  have hob : c1.res.obligs s := by
    simp only [Result.obligs, c1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2]
    exact e.slotOk (k := 104) (by omega) (by omega)
  have st1 := blk 65 4 c1 rfl (by decide) s h.pc hob
  set u := c1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x26] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hdd : BitVec.ofNat 64 (roundL r) - BitVec.ofNat 64 (roundL r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    congr 1; omega
  have u26 : u.getReg .x26 = BitVec.ofNat 64 d := by
    simp only [hu, Result.toState_getReg, c1.res, RegFile.get, E.eval, BinOp.eval, h.lv.x21, h.x25]; exact hdd
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r + d) := by
    simp only [hu, Result.toState_getReg, c1.res, RegFile.get, E.eval, BinOp.eval, h.lv.x21, h.x25, h.lv.x2, hrnd]
    rw [BitVec.add_assoc, hdd, bv_ofNat_add]
  have hf : fetch Survive.verifyImage u = some (.base (.LBU .x27 .x5 0#12)) := by
    rw [CodeAt.fetch_at Survive.codeAt_VF_bgs_verify 69 _ rfl u rfl]; rfl
  have e5 : u.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r + d) := by rw [u5]; exact BitVec.add_zero _
  have st2 := Steps.of_lbu hf (by
    rw [e5]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _))
  set v := (u.setReg .x27 ((u.getByte (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hv
  have vr : RegsPreserved [.x27] u v := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have vm : ∀ a, v.getMem a = u.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have v27 : v.getReg .x27 = BitVec.ofNat 64 (CodeW.capAt gd.pos.U (gd.owner r) r d) := by
    have hb := byteAt u (Survive.roundCap gd.pos.U (gd.owner r) r) d al (by omega) (by omega)
    rw [um] at hb
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), e5, hb]
    have val := h.lv.toFr.rndByte hr (d := d) (by omega)
    rwa [Survive.roundField, if_pos (show d < 4 by omega)] at val
  have hMv : Mid e r d idx v := by
    have r1 : RegsPreserved [.x5, .x26, .x27] s v := ur.trans vr (by decide) (by decide)
    exact ⟨h.lv.step r1 (memAll fun a => (vm a).trans (um a)) (by decide), (r1 _ (by decide)).trans h.x25, (r1 _ (by decide)).trans h.x23,
      (vr _ (by decide)).trans u26, v27⟩
  have hnv : NodeRegs v .x18 .x19 .x20 cur :=
    ⟨((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.1, ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.1,
      ((vr _ (by decide)).trans (ur _ (by decide))).trans h.nd.2.2⟩
  have vpc : v.pc = 0x16e4#64 := rfl
  clear_value v
  obtain ⟨w, st3, wpc, w1_ra, wn, w13, w14, w15, w16, w17, wr, wm⟩ :=
    lvlA_call v r d idx cur gd.pos.nat (gd.owner r) _ vpc hr (by omega) hi hnv hMv.lv.x9 hMv.x23 hMv.lv.x24 hMv.x26 v27
  have hMw : Mid e r d idx w := hMv.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  refine (Sim.steps ((st1.trans st2).trans st3) 23 (by decide) (by decide)
    (chainCall w wpc gd.pos.nat r (gd.owner r) d idx 0 (CodeW.capAt gd.pos.U (gd.owner r) r d) cur (by omega)
    wn w13 w14 w15 w16 (by rw [decide_eq_false hne]; exact w17))).mono le_rfl le_rfl ?_
  rintro t a ⟨h1, h2, h3, h4⟩
  exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1_ra]; rfl, h2⟩

theorem lvlB {e : Env gd p} {r d idx : Nat} {a : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1708#64)
    (hn : NodeRegs s .x10 .x11 .x12 a) (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.capAt gd.pos.U (gd.owner r) r d - (gd.ch.digitsAt gd.pos.U r).getD d 0) ((gd.ch.digitsAt gd.pos.U r).getD d 0)
        (p.chainLike (1 + ftsEdgeOff r + d))) (3 + (28 + (27 + 21 * (gd.ch.digitsAt gd.pos.U r).getD d 0))) ((gd.ch.digitsAt gd.pos.U r).getD d 0) (fun t b =>
      Mid e r d idx t ∧ t.pc = 0x1760#64 ∧ NodeRegs t .x10 .x11 .x12 b ∧ NodeAt t (e.sp + 112#64) a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le gd r hr d (by omega)
  have hdc : d < (S2795.caps r).length := lt_of_lt_of_le hd (roundL_caps r hr)
  have hdig := digit_le gd hr hdc
  have hedge := edge_le r hr d hd
  set dg := (gd.ch.digitsAt gd.pos.U r).getD d 0 with hdg
  have hob : c3.res.obligs s := by
    simp only [Result.obligs, c3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2]
    exact ⟨e.slotOk (k := 128) (by omega) (by omega), e.slotOk (k := 120) (by omega) (by omega), e.slotOk (k := 112) (by omega) (by omega)⟩
  have st1 := blk 79 3 c3 rfl (by decide) s hpc hob
  set u := c3.res.toState s with hu
  have ur : RegsPreserved [] s u := resRegs rfl s
  have uo : ∀ b : Word, (b.toNat < e.sp.toNat + 112 ∨ e.sp.toNat + 136 ≤ b.toNat) → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [c3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.lv.x2] <;> intro hh <;> have hh := congrArg BitVec.toNat hh
    · have : (e.sp + 128#64).toNat = _ := e.slot (k := 128) (by omega); omega
    · have : (e.sp + 120#64).toNat = _ := e.slot (k := 120) (by omega); omega
    · have : (e.sp + 112#64).toNat = _ := e.slot (k := 112) (by omega); omega
  have uN : NodeAt u (e.sp + 112#64) a := by
    obtain ⟨n1, n2, n3⟩ := hn
    refine ⟨?_, ?_, ?_⟩ <;> simp [hu, c3.res, memEval, Addr.eval, E.eval, h.lv.x2, BitVec.add_assoc, n1, n2, n3]
  have hMu : Mid e r d idx u := by
    have hlo := e.lo
    have s104 := e.slot (k := 104) (by omega)
    have hlen := caps_le r
    refine ⟨⟨⟨(ur _ (by decide)).trans h.lv.x2, (ur _ (by decide)).trans h.lv.x8, ?_, ?_, h.lv.gp.trans ur (fun _ h => h) (by decide)⟩, (ur _ (by decide)).trans h.lv.x9,
      (ur _ (by decide)).trans h.lv.x24, (ur _ (by decide)).trans h.lv.x21, ?_, ?_⟩, (ur _ (by decide)).trans h.x25, (ur _ (by decide)).trans h.x23,
      (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
    · intro b hb
      have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
      rw [uo b (by simp only at this; omega)]; exact h.lv.mem b hb
    · rw [uo _ (by omega)]; exact h.lv.ra
    · rw [uo _ (by left; rw [show (104#64 : Word) = BitVec.ofNat 64 104 from rfl, s104]; omega)]; exact h.lv.rnd
    · intro k hk
      rw [uo _ (by left; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact h.lv.digs k hk
  have upc : u.pc = 0x1714#64 := rfl
  clear_value u
  have m1 : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r) := hMu.lv.rnd
  obtain ⟨al,lo,hiAddr⟩ := roundAddr gd.pos.U (gd.owner r) r hr
  unfold MEMORY_BYTES at hiAddr
  have m3 : LoadKind.fromWord .bu (u.getMem (BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r))) 7 =
      BitVec.ofNat 64 (1 + ftsEdgeOff r) := by
    have val := hMu.lv.toFr.rndByte hr (d := 7) (by decide)
    simp only [Survive.roundField, show ¬ 7 < 4 by decide, if_false, show (7 = 4) = False by decide,
      show (7 = 5) = False by decide, false_and, if_true] at val
    exact val
  have aN : ∀ k, (BitVec.ofNat 64 (1 + ftsEdgeOff r) + BitVec.ofNat 64 d) <<< 5 + BitVec.ofNat 64 (8192 + k) =
      BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k) := fun k => by
    rw [bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; unfold slotA; omega
  have aD : (BitVec.ofNat 64 d) <<< 3 + 4672#64 = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), BitVec.add_comm]; congr 2; omega
  have m4 := hMu.lv.digs d hdc
  have hob_a : c4a.res.obligs u := by
    have hA : slotA (1 + ftsEdgeOff r + d) % 8 = 0 ∧ slotA (1 + ftsEdgeOff r + d) < 0x4000 := by unfold slotA; omega
    simp only [Result.obligs, c4a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3,
      BitVec.reduceToNat, Nat.reduceMod]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aN 16]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 0]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    · exact e.slotOk (k := 104) (by omega) (by omega)
  have st2a := blk 82 11 c4a rfl (by decide) u upc hob_a
  set w1 := c4a.res.toState u
  have w1r : RegsPreserved [.x3, .x5, .x6, .x7, .x10, .x11, .x12] u w1 := resRegs rfl u
  have st2t := blk 219 9 mkTwBlk rfl (by decide) w1 rfl trivial
  set w2 := mkTwBlk.res.toState w1
  have w2r : RegsPreserved [.x5, .x13, .x14] w1 w2 := resRegs rfl w1
  have w2pc : w2.pc = 0x1740#64 := by change w1.getReg .x3 &&& ~~~1#64 = _; rw [show w1.getReg .x3 = 0x1740#64 from rfl]; decide
  have hob_b : c4b.res.obligs w2 := by
    simp only [Result.obligs, c4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      (w2r .x26 (by decide)).trans ((w1r .x26 (by decide)).trans hMu.x26), BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, BitVec.ofNat_add_ofNat]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have st2b := blk 93 8 c4b rfl (by decide) w2 w2pc hob_b
  set w := c4b.res.toState w2 with hw
  have w3r : RegsPreserved [.x1, .x5, .x6, .x15, .x16, .x17] w2 w := resRegs rfl w2
  have wr : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u w :=
    (w1r.trans (c := [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14]) w2r (by decide) (by decide)).trans w3r (by decide) (by decide)
  have wm : ∀ a, w.getMem a = u.getMem a := fun _ => rfl
  have wpc : w.pc = Survive.VF_PC_run_chain := rfl
  have w1_ra : w.getReg .x1 = 0x1760#64 := rfl
  have w14 : w.getReg .x14 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := (w3r .x14 (by decide)).trans ((w1r .x24 (by decide)).trans hMu.lv.x24)
  have w17 : w.getReg .x17 = 0#64 := rfl
  have hMw : Mid e r d idx w := hMu.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  have hsig := e.sig.chains (1 + ftsEdgeOff r + d) hedge
  have hg : ∀ k ≤ 16, u.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k)) =
      e.s0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) := fun k hk => by
    rw [hMu.lv.toFr.get _ (by unfold slotA; omega), bv_ofNat_add]
  have hm_w2 : ∀ q, w2.getMem q = u.getMem q := fun _ => rfl
  refine (Sim.steps st1 3 (by decide) (by decide) (Sim.steps ((st2a.trans st2t).trans st2b) 28 (by decide) (by decide)
    (chainCall w wpc gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.capAt gd.pos.U (gd.owner r) r d - dg) dg _ (by omega)
    ⟨?_, ?_, ?_⟩ ?_ w14 ?_ ?_ ?_))).mono le_rfl le_rfl ?_
  · rw [w3r .x10 (by decide), w2r .x10 (by decide)]
    simp only [w1, Result.toState_getReg, c4a.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 0, hg 0 (by omega), BitVec.add_zero]; exact hsig.1
  · rw [w3r .x11 (by decide), w2r .x11 (by decide)]
    simp only [w1, Result.toState_getReg, c4a.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 8, hg 8 (by omega)]; exact hsig.2.1
  · rw [w3r .x12 (by decide), w2r .x12 (by decide)]
    simp only [w1, Result.toState_getReg, c4a.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 16, hg 16 (by omega)]; exact hsig.2.2
  · rw [w3r .x13 (by decide)]
    simp only [w2, Result.toState_getReg, mkTwBlk.res, RegFile.get, E.eval, BinOp.eval,
      (w1r .x9 (by decide)).trans hMu.lv.x9,
      show w1.getReg .x7 = u.getReg .x23 ^^^ 1#64 from rfl, hMu.x23,
      (w1r .x26 (by decide)).trans hMu.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [xor1 idx (by omega)]
    exact hdrGuard r _ d (by omega) (Nat.xor_lt_two_pow (n := 12) hi (by decide)) (by omega)
  · simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval, BinOp.eval,
      (w2r .x26 (by decide)).trans ((w1r .x26 (by decide)).trans hMu.x26),
      (w2r .x27 (by decide)).trans ((w1r .x27 (by decide)).trans hMu.x27), BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, hm_w2, m4]; exact bv_ofNat_sub hdig (by omega)
  · simp only [hw, Result.toState_getReg, c4b.res, RegFile.get, E.eval, BinOp.eval,
      (w2r .x26 (by decide)).trans ((w1r .x26 (by decide)).trans hMu.x26), BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, hm_w2, m4]
  · rw [decide_eq_false hne]; exact w17
  · rintro t b ⟨h1, h2, h3, h4⟩
    refine ⟨hMw.step h3 h4 (by decide), by rw [h1, w1_ra]; rfl, h2, ?_⟩
    have hk : ∀ k < 144, t.getMem (e.sp + BitVec.ofNat 64 k) = u.getMem (e.sp + BitVec.ofNat 64 k) := fun k hk =>
      (hash_callRg h4 _ (callRg_slot e hk)).trans (wm _)
    obtain ⟨n1, n2, n3⟩ := uN
    refine ⟨(hk 112 (by omega)).trans n1, ?_, ?_⟩
    · rw [BitVec.add_assoc] at n2 ⊢; exact (hk 120 (by omega)).trans n2
    · rw [BitVec.add_assoc] at n3 ⊢; exact (hk 128 (by omega)).trans n3

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerClimb

section E1FtsVerLevel

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1760#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeAt s (e.sp + 112#64) a) (hi : idx < 4096) :
    ∃ t k, k ≤ 9 ∧ Steps Survive.verifyImage s k k t ∧ Mid e r d idx t ∧ t.pc = 0x179c#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have a1 := ha.1
  have a2 : s.getMem (e.sp + 120#64) = nodeLo1 a := by have := ha.2.1; rwa [BitVec.add_assoc] at this
  have a3 : s.getMem (e.sp + 128#64) = BitVec.ofNat 64 (nodeHiBit a) := by have := ha.2.2; rwa [BitVec.add_assoc] at this
  have st1 := blk 101 2 c5 rfl (by decide) s hpc (by simp [Result.obligs, c5.res, Oblig.all])
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if idx % 2 = 0 then 0x1768#64 else 0x1784#64 := by
    simp only [hu, Result.toState_pc, c5.res, E.eval, BinOp.eval, CmpOp.eval, h.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  have hob : ∀ k, k + 8 ≤ 144 → k % 8 = 0 → accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := fun k => e.slotOk
  have b1 := (ur .x10 (by decide)).trans hb.1
  have b2 := (ur .x11 (by decide)).trans hb.2.1
  have b3 := (ur .x12 (by decide)).trans hb.2.2
  rw [← um] at a1 a2 a3
  clear_value u
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 103 7 c6e rfl (by decide) u upc (by
      simp only [Result.obligs, c6e.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6e.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 9, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, c6e.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 110 6 c6o rfl (by decide) u upc (by
      simp only [Result.obligs, c6o.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6o.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 8, by decide, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, c6o.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]

structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x1824#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x18 .x19 .x20 q.1
  snd : NodeRegs s .x25 .x26 .x27 q.2

structure Root (e : Env gd p) (q : Node × Node) (s : MachineState) : Prop where
  md : Mid e 0 0 0 s
  pc : s.pc = 0x17c4#64
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2
def TopQ (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop := if r = 0 then Root e q s else Top e r q s

theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x179c#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 10 ∧ Steps Survive.verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x17c4#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 116 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    exact shr1 idx (by omega)
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), (ur _ (by decide)).trans h.x25, u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x17a4#64 else 0x17c4#64 := by
    simp only [hu, Result.toState_pc, c7.res, E.eval, CmpOp.eval, h.x26]
    clear * - hd; revert d; decide
  have u1 : NodeRegs u .x12 .x13 .x14 q.1 := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 q.2 := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  by_cases hd0 : d = 0
  swap
  · rw [if_neg hd0] at upc
    exact ⟨u, 2, by decide, st1, by rw [if_neg (by tauto)]; exact ⟨hMu, upc, u1, u2⟩⟩
  rw [if_pos hd0] at upc
  have st2 := blk 118 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x17c4#64 else 0x17a8#64 := by
    simp only [hv, Result.toState_pc, c8.res, E.eval, CmpOp.eval, hMu.lv.x9]
    clear * - hr; revert r; decide
  have hMv : Mid e r d (idx / 2) v := hMu.step vr (memAll vm) (by decide)
  have v1 : NodeRegs v .x12 .x13 .x14 q.1 := ⟨(vr _ (by decide)).trans u1.1, (vr _ (by decide)).trans u1.2.1, (vr _ (by decide)).trans u1.2.2⟩
  have v2 : NodeRegs v .x15 .x16 .x17 q.2 := ⟨(vr _ (by decide)).trans u2.1, (vr _ (by decide)).trans u2.2.1, (vr _ (by decide)).trans u2.2.2⟩
  clear_value v
  by_cases hr0 : r = 0
  · rw [if_pos hr0] at vpc
    exact ⟨v, 3, by decide, Steps.of_eq (st1.trans st2) rfl rfl, by rw [if_neg (by tauto)]; exact ⟨hMv, vpc, v1, v2⟩⟩
  rw [if_neg hr0] at vpc
  have st3 := blk 119 7 c9 rfl (by decide) v vpc (by simp [Result.obligs, c9.res, Oblig.all])
  set w := c9.res.toState v with hw
  have wr : RegsPreserved [.x18, .x19, .x20, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨w, 10, le_rfl, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_⟩
  rw [if_pos ⟨hr0, hd0⟩]
  refine ⟨hMv.lv.toFr.step wr (memAll (resMem rfl v)) (by decide), rfl, (wr _ (by decide)).trans hMv.lv.x9, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v1.1, v1.2.1, v1.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v2.1, v2.2.1, v2.2.2]

theorem nodeRed {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1800#64) (hr : r < 15) (hd : d < 4)
    (ans : BitVec 256) (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t k c, k ≤ 25 ∧ c ≤ 25 ∧ Steps Survive.verifyImage s k c t ∧ Mid e r d idx t ∧ t.pc = 0x1818#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans) := by
  have st1 := blk 141 2 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if r = 0 ∧ d = 0 then 0x1808#64 else 0x1810#64 := by
    simp only [hu, Result.toState_pc, c11.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x1810#64 else 0x1808#64) =
      if r = 0 ∧ d = 0 then 0x1808#64 else 0x1810#64) r hr d hd
  simp only [← um] at hm
  clear_value u
  split_ifs at upc ⊢ with h0
  · have st2 := blk 143 1 c12 rfl (by decide) u upc (by simp [Result.obligs, c12.res, Oblig.all])
    set v := c12.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x180c#64 := by simp only [hv, Result.toState_getReg, c12.res, RegFile.get, E.eval]
    have vpc : v.pc = Survive.VF_PC_hout_nodem := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := Survive.houtNodeM_p6e v vpc ans hm.1 hm.2.1 hm.2.2
    have hMt : Mid e r d idx t := hMv.step tr (memAll tm) (by decide)
    have st4 := blk 144 1 c13 rfl (by decide) t (by rw [tpc, v1]; rfl) (by simp [Result.obligs, c13.res, Oblig.all])
    have wr : RegsPreserved [] t (c13.res.toState t) := resRegs rfl t
    exact ⟨_, _, _, by decide, by decide, ((st1.trans st2).trans st3).trans st4, hMt.step wr (memAll (resMem rfl t)) (by decide), rfl,
      (wr _ (by decide)).trans t1, (wr _ (by decide)).trans t2, (wr _ (by decide)).trans t3⟩
  · have st2 := blk 145 2 c14 rfl (by decide) u upc (by simp [Result.obligs, c14.res, Oblig.all])
    set v := c14.res.toState u with hv
    have vr : RegsPreserved [.x1, .x13] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1818#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have v13 : v.getReg .x13 = 135#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have vpc : v.pc = Survive.VF_PC_hout_node_c1 := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := Survive.houtNodeChain_p6e v vpc ans v13 hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, (st1.trans st2).trans st3, hMv.step tr (memAll tm) (by decide), by rw [tpc, v1]; rfl, t1, t2, t3⟩

theorem nodeH {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17c4#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t, Steps Survive.verifyImage s 10 10 t ∧ RegsPreserved [.x5, .x10, .x11] s t ∧ Mid e r d idx t ∧ t.pc = (if r = 0 ∧ d = 3 then 0x17ec#64 else 0x17fc#64) ∧
      t.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
  have st1 := blk 126 10 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10, .x11] s (c10.res.toState s) := resRegs rfl s
  refine ⟨_, st1, ur, h.step ur (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, c10.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| (BitVec.ofNat 64 d ^^^ 3#64) != 0#64) = true then 0x17fc#64 else 0x17ec#64) =
      if r = 0 ∧ d = 3 then 0x17ec#64 else 0x17fc#64) r hr d hd
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (BitVec.ofNat 64 r <<< 12) + 1280#64 = 1280#64 ||| (BitVec.ofNat 64 r <<< 12) by
      clear * - hr; revert r; decide +kernel]
    exact hdrNode r idx d (by omega) hi (by omega)
  · exact (show (c10.res.toState s).getReg .x11 = s.getReg .x24 by simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24

theorem nodeT {e : Env gd p} {r d idx i1 n : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17fc#64)
    (h10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE r i1 d n 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)))
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) :
    Sim s (do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 gd.pos.nat 0 (gd.owner r)) i1 d n [l, r'])
              pure (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) (1 + (19 + (25 + (7 + 0)))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧
        (r = 0 ∧ d = 0 → InMerkle nd) ∧ t.pc = if d = 0 then 0x1824#64 else 0x16d0#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 140 1 c10j rfl (by decide) s hpc (by simp [Result.obligs, c10j.res, Oblig.all])
  set u := c10j.res.toState s with hu
  have ur : RegsPreserved [.x1] s u := resRegs rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll (resMem rfl s)) (by decide)
  have upc : u.pc = Survive.VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x1800#64 := by simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval]
  have u10 := (ur .x10 (by decide)).trans h10
  have u11 := (ur .x11 (by decide)).trans h11
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  refine Sim.steps st1 1 (by decide) (by decide) (Sim.bind (mergeCall u upc KIND_BGS_NODE r _ i1 d n l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  obtain ⟨w, k, c, hk, hc, st2, hMw, wpc, wn⟩ := nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ans vm
  refine Sim.steps st2 25 hk hc ?_
  have st3a := blk 147 1 c15a rfl (by decide) w wpc trivial
  set w1 := c15a.res.toState w
  have w1r : RegsPreserved [.x3] w w1 := resRegs rfl w
  have st3m := blk 215 4 mv18Blk rfl (by decide) w1 rfl trivial
  set w2 := mv18Blk.res.toState w1
  have w2r : RegsPreserved [.x18, .x19, .x20] w1 w2 := resRegs rfl w1
  have w2pc : w2.pc = 0x181c#64 := by change w1.getReg .x3 &&& ~~~1#64 = _; rw [show w1.getReg .x3 = 0x181c#64 from rfl]; decide
  have st3b := blk 148 2 c15b rfl (by decide) w2 w2pc trivial
  refine Sim.steps ((st3a.trans st3m).trans st3b) 7 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x3, .x18, .x19, .x20, .x25] w (c15b.res.toState w2) :=
    (w1r.trans (c := [.x3, .x18, .x19, .x20]) w2r (by decide) (by decide)).trans (resRegs rfl w2 : RegsPreserved [.x25] w2 _) (by decide) (by decide)
  have h25 : BitVec.ofNat 64 (roundL r - 1 - d) + 1#64 = BitVec.ofNat 64 (roundL r - d) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨hMw.lv.step tr (memAll fun _ => rfl) (by decide), (tr _ (by decide)).trans hMw.x23, ?_, ?_, ?_, ?_⟩
  · change w2.getReg .x25 + 1#64 = _
    rw [(w2r .x25 (by decide)).trans ((w1r .x25 (by decide)).trans hMw.x25)]; exact h25
  · exact ⟨(w2r .x10 (by decide) |> fun _ => (resRegs rfl w2 : RegsPreserved [.x25] w2 _) .x18 (by decide)).trans ((w1r .x10 (by decide)).trans wn.1),
           ((resRegs rfl w2 : RegsPreserved [.x25] w2 _) .x19 (by decide)).trans ((w1r .x11 (by decide)).trans wn.2.1),
           ((resRegs rfl w2 : RegsPreserved [.x25] w2 _) .x20 (by decide)).trans ((w1r .x12 (by decide)).trans wn.2.2)⟩
  · intro hc; rw [if_pos hc]; exact inMerkle_merkleNodeOf ans
  · change (if (w2.getReg .x25 + 1#64).ult (w2.getReg .x21) then 0x16d0#64 else 0x1824#64) = _
    rw [(w2r .x25 (by decide)).trans ((w1r .x25 (by decide)).trans hMw.x25),
        (w2r .x21 (by decide)).trans ((w1r .x21 (by decide)).trans hMw.lv.x21), h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, decide_eq_false (by omega)]; rfl
    · rw [if_neg hd0, decide_eq_true (by omega)]; rfl

theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17c4#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) (hd0 : d ≠ 0) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx (p.non 4) l r') (10 + (4 + (1 + (19 + (25 + (7 + 0)))))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x16d0#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨t, st, tr, hM, tpc, t10, t11⟩ := nodeH h hpc hr (by omega) hi
  have hl : NodeRegs t .x12 .x13 .x14 l := ⟨(tr _ (by decide)).trans h1.1, (tr _ (by decide)).trans h1.2.1, (tr _ (by decide)).trans h1.2.2⟩
  have hr' : NodeRegs t .x15 .x16 .x17 r' := ⟨(tr _ (by decide)).trans h2.1, (tr _ (by decide)).trans h2.2.1, (tr _ (by decide)).trans h2.2.2⟩
  refine Sim.steps st 10 le_rfl le_rfl ?_
  unfold ftsNodeM
  split at tpc
  · rename_i hq
    rw [if_pos hq]
    obtain ⟨rfl, rfl⟩ := hq
    have hn : t.getMem 0x1a40#64 = BitVec.ofNat 64 (p.non 4) := (hM.lv.toFr.get 0x1a40 (by omega)).trans (e.sig.nonce 4 (by decide))
    have st2 := blk 136 4 c10n rfl (by decide) t tpc (by simp [Result.obligs, c10n.res, Oblig.all])
    have ur : RegsPreserved [.x5, .x10] t (c10n.res.toState t) := resRegs rfl t
    have u10 : (c10n.res.toState t).getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 idx 3 (p.non 4) 0 := by
      simp only [Result.toState_getReg, c10n.res, RegFile.get, E.eval, BinOp.eval, t10, hn, BitVec.reduceToNat, Nat.reduceMod]
      exact hdr_nonce _ _ _ _ _ e.non
    have g := nodeT (hM.step ur (memAll (resMem rfl t)) (by decide)) rfl u10 ((ur _ (by decide)).trans t11)
      ⟨(ur _ (by decide)).trans hl.1, (ur _ (by decide)).trans hl.2.1, (ur _ (by decide)).trans hl.2.2⟩
      ⟨(ur _ (by decide)).trans hr'.1, (ur _ (by decide)).trans hr'.2.1, (ur _ (by decide)).trans hr'.2.2⟩ hr hd
    exact Sim.steps st2 4 le_rfl le_rfl (g.mono le_rfl le_rfl fun _ _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.2⟩)
  · rename_i hq
    rw [if_neg hq]
    have g := nodeT hM tpc t10 t11 hl hr' hr hd
    simp only [if_neg hd0, if_neg (show ¬ (r = 0 ∧ d = 0) by tauto)] at g
    exact g.mono (by decide) le_rfl (fun _ _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.2⟩)

theorem rootN {e : Env gd p} {q : Node × Node} {s : MachineState} (h : Root e q s) :
    Sim s (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 q.1 q.2); pure (merkleNodeOf ans)) (10 + (4 + (1 + (19 + (25 + (7 + 0)))))) (1 + 0)
      (fun t nd => Lv e 0 t ∧ NodeRegs t .x18 .x19 .x20 nd ∧ InMerkle nd ∧ t.pc = 0x1824#64) := by
  obtain ⟨t, st, tr, hM, tpc, t10, t11⟩ := nodeH h.md h.pc (by decide) (by decide) (by decide)
  rw [if_neg (by decide)] at tpc
  have g := nodeT hM tpc t10 t11
    ⟨(tr _ (by decide)).trans h.fst.1, (tr _ (by decide)).trans h.fst.2.1, (tr _ (by decide)).trans h.fst.2.2⟩
    ⟨(tr _ (by decide)).trans h.snd.1, (tr _ (by decide)).trans h.snd.2.1, (tr _ (by decide)).trans h.snd.2.2⟩ (by decide) (by decide)
  exact Sim.steps st 10 le_rfl le_rfl (g.mono (by decide) le_rfl fun _ _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1 ⟨rfl,rfl⟩, h.2.2.2.2.2⟩)

def wk (gd : GoodDigest) (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk gd r ds d + (CodeW.capAt gd.pos.U (gd.owner r) r d + ds.getD d 0)

theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 2 ^ (d + 1))
    (hrec : ∀ nd t, d ≠ 0 → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) →
      NodeRegs t .x18 .x19 .x20 nd → t.pc = 0x16d0#64 →
      Sim t (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B (fun t q => TopQ e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (127 + 21 * (CodeW.capAt gd.pos.U (gd.owner r) r d + (gd.ch.digitsAt gd.pos.U r).getD d 0) + ((if d = 0 then 0 else 66) + K)) ((if d = 0 then 0 else 1) + (CodeW.capAt gd.pos.U (gd.owner r) r d + (gd.ch.digitsAt gd.pos.U r).getD d 0) + B) (fun t q => TopQ e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hi' : idx < 4096 := lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide) (show d + 1 ≤ 4 by omega)).trans (by decide))
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi') (K' := (3 + (28 + (27 + 21 * (gd.ch.digitsAt gd.pos.U r).getD d 0))) + (9 + (10 + ((if d = 0 then 0 else 66) + K))))
    (B' := (gd.ch.digitsAt gd.pos.U r).getD d 0 + ((if d = 0 then 0 else 1) + B)) ?_).mono (by omega) (by omega) (fun _ _ h => h)
  rintro t1 a ⟨hM1, hpc1, hn1⟩
  refine Sim.bind (lvlB hM1 hpc1 hn1 hr hd hi') ?_
  rintro t2 b ⟨hM2, hpc2, hn2, hs2⟩
  obtain ⟨t3, k3, hk3, st3, hM3, hpc3, hl3, hr3⟩ := lvlC hM2 hpc2 hn2 hs2 hi'
  refine Sim.steps st3 9 hk3 hk3 ?_
  obtain ⟨t4, k4, hk4, st4, h4⟩ := lvlD hM3 hpc3 hl3 hr3 hr (by omega) hi'
  refine Sim.steps st4 10 hk4 hk4 ?_
  by_cases hd0 : d = 0
  · subst hd0
    simp only [if_true]
    refine (Sim.pure (?_ : TopQ e r _ t4)).mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ h => h)
    unfold TopQ
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_neg (by tauto), show idx / 2 = 0 by omega] at h4
      exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
    · rw [if_pos ⟨hr0, rfl⟩] at h4
      rwa [if_neg hr0]
  · rw [if_neg (by tauto)] at h4
    simp only [if_neg hd0]
    obtain ⟨hM4, hpc4, hl4, hr4⟩ := h4
    refine Sim.bind (lvlN hM4 hpc4 hl4 hr4 hr hd (by omega) hd0) ?_
    rintro t5 nd ⟨h1, h2, h3, h5, h6⟩
    exact hrec nd t5 hd0 h1 h2 h3 h5 h6

theorem climb {e : Env gd p} {r : Nat} (hr : r < 15) : ∀ (d idx : Nat) (cur : Node) (s : MachineState), d < roundL r → idx < 2 ^ (d + 1) → Hd e r d idx cur s →
    Sim s (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (127 + 193 * d + 21 * wk gd r (gd.ch.digitsAt gd.pos.U r) (d + 1)) (d + wk gd r (gd.ch.digitsAt gd.pos.U r) (d + 1)) (fun t q => TopQ e r q t)
  | 0, idx, cur, s, hd, hi, h =>
    (level (K := 0) (B := 0) h hr hd hi fun nd t hc => absurd rfl hc).mono (by simp only [wk, if_true]; omega) (by simp only [wk]; simp) (fun _ _ h => h)
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by rw [pow_succ] at hi; omega)
      ⟨h1, h5, h3.trans (by congr 1; omega), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerLevel
