-- Modified 2026-12-22 (Yukon, HTV: ht_verify rejects go to the fail exit; ours)
-- Modified 2026-12-22 (Yukon, B44: relinked; ours)
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): the prepare jump in ht_verify's dead words re-encoded
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): `CODE_ht_verify` word 96 jumps to the fold's mask loop at 0x2a94.
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the prepare words in `ht_verify`'s dead words set x9 = 0xff4a40 (the end of the fold tables).
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): `CODE_ht_verify` holds six start-up prepare words in its never-executed words 177..180 and 214..217.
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
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Use the compact read-only data layout. Identify the packed left descriptor. Specify the packed right-row descriptor.
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (CodeAt.sub)

/-- The relocated jumps select the fold schedule and restore both kinds of siblings; Yukon V14 (RKursatV, submission b9562a43): the never-executed words 177..180 and 214..217 hold six start-up prepare words, chained by jumps. -/
def CODE_ht_verify : List (BitVec 32) := [
  0xf6010113#32, 0x00113023#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32, 0x08d13023#32, 0x08e13423#32,
  0x08f13823#32, 0x000012b7#32, 0x1182b283#32, 0x00529293#32, 0x00003337#32, 0x0a030313#32, 0x006282b3#32,
  0x08513c23#32, 0x00000413#32, 0x010002b7#32, 0xa7028293#32, 0x00741313#32, 0x006284b3#32, 0x000012b7#32,
  0x0e028293#32, 0x0002b303#32, 0x0004b383#32, 0x0104be03#32, 0x01c383b3#32, 0x00735933#32, 0x00341393#32,
  0x007282b3#32, 0x0082b983#32, 0x000012b7#32, 0x07028293#32, 0x007282b3#32, 0x0002b303#32, 0x07813383#32,
  0x09013e03#32, 0x00400e93#32, 0x00841f13#32, 0x01eeeeb3#32, 0x00c99f13#32, 0x01eeeeb3#32, 0x01831f13#32,
  0x01eeeeb3#32, 0x03039f13#32, 0x01eeeeb3#32, 0x031e1f13#32, 0x01eeeeb3#32, 0x00001537#32, 0x01d53023#32,
  0x01253423#32, 0x06813303#32, 0x07013383#32, 0x08013e03#32, 0x08813e83#32, 0x00653823#32, 0x00753c23#32,
  0x03c53023#32, 0x03d53423#32, 0x02053823#32, 0x02053c23#32, 0x2bc013ef#32, 0x00000073#32, 0x00063503#32,
  0x00863583#32, 0x01063603#32, 0x0484b683#32, 0x0504b703#32, 0x0584b783#32, 0x0ac000ef#32, 0x0404b283#32,
  0xe8557263#32, 0x0304b303#32, 0x026573b3#32, 0x000012b7#32, 0x00441e13#32, 0x01c28e33#32, 0x0a8e3e83#32,
  0x0a0e3e03#32, 0x026e0f33#32, 0x026e3fb3#32, 0x026e8e33#32, 0x01cf8fb3#32, 0x007f0f33#32, 0x007f3e33#32,
  0x01cf8fb3#32, 0x038fde13#32, 0x08700e93#32, 0xe5de7063#32, 0x37e2b023#32, 0x37f2b423#32, 0x40d0006f#32,
  0x00048513#32, 0x505000ef#32, 0x5bd0006f#32, 0x29801eef#32, 0x02d37333#32, 0x00759593#32, 0x0075d593#32,
  0x03931393#32, 0x0075e5b3#32, 0x00735613#32, 0x00008067#32, 0x08700393#32, 0x27401eef#32, 0x02737333#32,
  0x00859593#32, 0x0085d593#32, 0x03831313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32, 0x03061293#32,
  0x01f2d293#32, 0x02f5d313#32, 0x0062e2b3#32, 0x02f2b3b3#32, 0x02d38e33#32, 0x02d3beb3#32, 0x02e38f33#32,
  0x01ee8eb3#32, 0x41c50f33#32, 0x01c53fb3#32, 0x41d58eb3#32, 0x41fe8eb3#32, 0x02eee063#32, 0x00ee9463#32,
  0x00df6c63#32, 0x00df3fb3#32, 0x40df0f33#32, 0x40ee8eb3#32, 0x41fe8eb3#32, 0x00138393#32, 0x00038513#32,
  0x000f0593#32, 0x000e8613#32, 0x00008067#32, 0x01253423#32, 0x188013ef#32, 0x00000073#32, 0xf6dff0ef#32,
  0x00050a13#32, 0x00058a93#32, 0x00000b13#32, 0x0004bb83#32, 0x00300293#32, 0x00540463#32, 0xfffb8b93#32,
  0x00098513#32, 0x0684b583#32, 0xe90ff0ef#32, 0x00050c93#32, 0x00058d13#32, 0x09813c03#32, 0x000012b7#32,
  0x36028293#32, 0x00c0006f#32, 0x000c0293#32, 0x020c0c13#32, 0x271000ef#32, 0x00058413#32, 0x0a048593#32,
  0x29048613#32, 0x2f00006f#32, 0x00000713#32, 0x00000893#32, 0x001cfe13#32, 0x000e1c63#32, 0x000a0613#32,
  0x000a8693#32, 0x00030793#32, 0x00038813#32, 0x0140006f#32, 0x00030613#32, 0x00038693#32, 0x000a0793#32,
  0x000a8813#32, 0x001cdc93#32, 0x20000513#32, 0x00c41293#32, 0x00556533#32, 0x010c9293#32, 0x00556533#32,
  0x01cd1293#32, 0x00556533#32, 0x01656533#32, 0x00000b13#32, 0x00090593#32, 0xd04ff0ef#32, 0xea9ff0ef#32,
  0x00050a13#32, 0x00058a93#32, 0x001d0d13#32, 0xf77d68e3#32, 0x3580006f#32, 0x000c0293#32, 0x1e9000ef#32,
  0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x6a90006f#32, 0x00000e13#32, 0x020c0c13#32, 0x09813c23#32,
  0x001cfe93#32, 0x020e9063#32, 0x07413423#32, 0x07513823#32, 0x07613c23#32, 0x08613023#32, 0x08713423#32,
  0x09c13823#32, 0x01c0006f#32, 0x06613423#32, 0x06713823#32, 0x07c13c23#32, 0x09413023#32, 0x09513423#32,
  0x09613823#32, 0x00140413#32, 0xcd5ff06f#32, 0x00013083#32, 0x0a010113#32, 0x00008067#32]

theorem codeAt_VF_ht_verify : CodeAt verifyImage VF_PC_ht_verify CODE_ht_verify := by
  have link := CodeAt.sub codeAt_routines 534 223 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 534).take 223 = CODE_ht_verify by decide +kernel] at link
  exact link

theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage VF_PC_divmod_144_nhtx Machine.CODE_divmod_144_nhtx := by
  have h : (routineWords.drop 645).take 25 = Machine.CODE_divmod_144_nhtx := by decide +kernel
  rw [← h]
  exact CodeAt.sub codeAt_routines 645 25 (by rw [routineWords_length]; decide)

end ShrincsGolfCandidate.S2769.Machine.Survive

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (0x2044 + 4 * i)

theorem code_sl (i n : Nat) (h : i + n ≤ 244) : CodeAt legacyVerifyImage (pcv i) (sl i n) := by
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by have : CODE_ht_verify.length = 244 := by decide +kernel
                                                    omega)
  rwa [show VF_PC_ht_verify = BitVec.ofNat 64 0x2044 from rfl, bv_ofNat_add] at h1

theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 244) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps legacyVerifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

end ShrincsGolfCandidate.S2769.Machine.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (0x191c + 4 * i)

/-- HTV: reject exits (fail block, fail jump). -/
def BadPC (t : MachineState) : Prop := t.pc = 0x10b8#64 ∨ t.pc = 0x21c4#64

theorem code_sl (i n : Nat) (h : i + n ≤ 223) : CodeAt verifyImage (pcv i) (sl i n) := by
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by have : CODE_ht_verify.length = 223 := by decide +kernel
                                                    omega)
  rwa [show VF_PC_ht_verify = BitVec.ofNat 64 0x191c from rfl, bv_ofNat_add] at h1

theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 223) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

theorem simPre {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α} {P Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) (h : ∀ u a c, P u a c → Q u a ((ExecCost.mk k cyc 0 0).add c)) :
    SimRun image s ideal (k + m) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (by rintro u a c ⟨c', hp, _, rfl⟩ _; exact h u a c' hp)

theorem simPure {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} {Q : MachineState → α → ExecCost → Prop} (a : α)
    (hs : Steps image s k cyc t) (h : Q t a ⟨k, cyc, 0, 0⟩) : SimRun image s (pure a) k Q :=
  (SimRun.of_steps_val a hs).conseq le_rfl (by rintro u b c ⟨rfl, rfl, rfl⟩ _; exact h)

theorem costMono {c : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (hK : K ≤ K') (hB : B ≤ B') : Cost c K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem costAdd {c d : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (h' : Cost d K' B') : Cost (c.add d) (K + K') (B + B') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only [Cost, ExecCost.add, Nat.mul_add]
  omega
theorem costSteps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this

def NdA (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem ndA_iff (s : MachineState) (a : Nat) (nd : Node) : NodeAt s (BitVec.ofNat 64 a) nd ↔ NdA s a nd := by
  unfold NodeAt NdA
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_add]

structure Env (s0 : MachineState) (gd : PairedVerify.Item) (p : ParsedSig) (authTop : Nat) : Prop where
  enc : Encodable p
  ro : RodataAt s0
  pool : VerifyTopP.Extra s0
  cuts : ∀ l : Fin 4, s0.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l.val + 8 * 7)) =
    BitVec.ofNat 64 (PairedVerify.row l).cuts
  sig : SigInMem s0 p
  dig : DigMem s0 gd
  slots : SlotsInMem s0 gd.pos p
  top : ∃ pk, TopSlot s0 pk authTop
  topOk : authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  sp8 : (s0.getReg .x2).toNat % 8 = 0
  spLo : 0x200000 + 224 ≤ (s0.getReg .x2).toNat
  spHi : (s0.getReg .x2).toNat ≤ Mid.bookBase

abbrev rng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s0 224]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside (rng s0) s0 s

def Saf (n : Nat) : Prop := n < 48 ∨ (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨ (0x1380 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨
  (0x38d0 ≤ n ∧ n < 0x200000) ∨ (0xff3c90 ≤ n ∧ n < 0x1000000)

def spn (s0 : MachineState) : Nat := (s0.getReg .x2).toNat - 160

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

theorem Env.spn_spec (E : Env s0 gd p authTop) : spn s0 % 8 = 0 ∧ 0x200040 ≤ spn s0 ∧ spn s0 + 160 ≤ 0xff3c90 ∧ (s0.getReg .x2).toNat = spn s0 + 160 := by
  have h1 := E.sp8; have h2 := E.spLo; have h3 := E.spHi
  unfold spn; simp only [Mid.bookBase] at h3; omega

theorem Env.get (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (hn : Saf n) :
    s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := by
  obtain ⟨h1, h2, h3, h4⟩ := E.spn_spec
  apply h
  intro r hr
  have hlt : n < 2 ^ 64 := by unfold Saf at hn; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  unfold Saf at hn
  simp only [rng, stk, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h4] <;> omega

theorem Env.node (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (nd : Node) (hn : NodeAt s0 (BitVec.ofNat 64 n) nd)
    (h0 : Saf n) (h1 : Saf (n + 8)) (h2 : Saf (n + 16)) : NdA s n nd := by
  obtain ⟨a, b, c⟩ := (ndA_iff _ _ _).1 hn
  exact ⟨(E.get h _ h0).trans a, (E.get h _ h1).trans b, (E.get h _ h2).trans c⟩

theorem Env.rodata (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) :
    RodataAt s := by
  apply VerifyTopP.ro_keep E.ro
  rintro a ⟨r, hr, ha, _⟩
  rw [List.mem_singleton.mp hr] at ha
  have sp := E.spHi
  apply h
  intro w hw
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stk, RO_FOLD_ODD, Mid.bookBase] at ha sp ⊢ <;> omega

theorem Env.extra (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) :
    VerifyTopP.Extra s := by
  apply VerifyTopP.extra_keep E.pool
  rintro a ⟨r, hr, ha, _⟩
  rw [List.mem_singleton.mp hr] at ha
  have sp := E.spHi
  apply h
  intro w hw
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stk, Mid.bookBase] at ha sp ⊢ <;> omega

def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, (PairedVerify.row l).cuts,
   K_HIT_144 * htCarryT l, N_HTX l % 2^64, N_HTX l / 2^64, htBarrettM l,
   packedLeft (Fin.ofNat 4 l), htDeep l, slotA (1 + htChainOff l),
   packedRight (Fin.ofNat 4 l)]

private def descriptor := (dataSections.getD 18 (0, [])).2

private theorem descriptor_word (l : Fin 4) (i : Fin 16) :
    bytesToWordLE ((descriptor.drop (8 * (16 * l.val + i.val))).take 8) =
      BitVec.ofNat 64 ((metaRow l.val).getD i.val 0) := by
  fin_cases l <;> fin_cases i <;> decide +kernel

theorem Env.row (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) {l : Nat} (hl : l < 4) (i : Nat) (hi : i < 16) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := by
  have link : (RO_META, descriptor) ∈ dataSections := List.mem_of_getElem? (i := 18) rfl
  have m := (E.rodata h).section link (16*l+i) (by rw [show descriptor.length = 1424 by rfl]; omega)
  rw [show 0xfffa70 + 128*l + 8*i = RO_META + 8*(16*l+i) by unfold RO_META RODATA_LO; omega]
  exact m.trans (descriptor_word ⟨l,hl⟩ ⟨i,hi⟩)

theorem loadedCut {s : MachineState} (h : RodataAt s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128*l.val + 8*7)) =
      BitVec.ofNat 64 (PairedVerify.row l).cuts := by
  have link : (RO_META, descriptor) ∈ dataSections := List.mem_of_getElem? (i := 18) rfl
  have m := h.section link (16*l.val+7) (by rw [show descriptor.length = 1424 by rfl]; omega)
  rw [show 0xfffa70 + 128*l.val + 8*7 = RO_META + 8*(16*l.val+7) by unfold RO_META RODATA_LO; omega]
  exact m.trans (descriptor_word l ⟨7,by decide⟩)

theorem Fr.step {s t : MachineState} {rs : List (Nat × Nat)} (h : Fr s0 s) (hm : MemEqOutside rs s t) (hs : ∀ r ∈ rs, ∃ q ∈ rng s0, q.1 ≤ r.1 ∧ r.2 ≤ q.2) :
    Fr s0 t := fun a ha => (hm a fun r hr => by
      obtain ⟨q, hq, h1, h2⟩ := hs r hr
      have := ha q hq; omega).trans (h a ha)

structure LR (s0 : MachineState) (l tree lf : Nat) (t : MachineState) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 (spn s0)
  x8 : t.getReg .x8 = BitVec.ofNat 64 l
  x9 : t.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)
  x18 : t.getReg .x18 = BitVec.ofNat 64 tree
  x19 : t.getReg .x19 = BitVec.ofNat 64 lf

theorem LR.keep {l tree lf : Nat} {s t : MachineState} {c : List Reg} (h : LR s0 l tree lf s) (hr : RegsPreserved c s t)
    (hc : ([.x2, .x8, .x9, .x18, .x19] : List Reg).all (fun r => !c.contains r) = true) : LR s0 l tree lf t := by
  have k : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x19] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by decide)).trans h.x2, (k _ (by decide)).trans h.x8, (k _ (by decide)).trans h.x9, (k _ (by decide)).trans h.x18,
    (k _ (by decide)).trans h.x19⟩

theorem nrKeep {a b d : Reg} {nd : Node} {s t : MachineState} {c : List Reg} (h : NodeRegs s a b d nd) (hr : RegsPreserved c s t)
    (hc : ([a, b, d] : List Reg).all (fun r => !c.contains r) = true) : NodeRegs t a b d nd := by
  have k : ∀ r ∈ ([a, b, d] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by simp)).trans h.1, (k _ (by simp)).trans h.2.1, (k _ (by simp)).trans h.2.2⟩

theorem and_one (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 n) 1 (by decide)
  rw [show BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 from rfl] at h
  rw [h, BitVec.toNat_ofNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

theorem ecall_fetch (i : Nat) (_hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (s : MachineState) (hpc : s.pc = pcv i) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_ht_verify i 0x00000073#32 hw s (by rw [hpc, show VF_PC_ht_verify = BitVec.ofNat 64 0x191c from rfl, bv_ofNat_add]), decode_ecall]

theorem hash_step {s : MachineState} (i src b : Nat) (q : Query) (hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (hpc : s.pc = pcv i)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hb : 1 ≤ b) (h8 : src % 8 = 0) (hr : src + 64 * b ≤ 0x1000000) (hq : hashInput s = q) (hqb : q.blocks = b) :
    SimRun verifyImage s (hQuery q) 1 (fun t a c => t.pc = pcv (i + 1) ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost c 0 b) := by
  have hv := hashArgumentsValid_of s (BitVec.ofNat 64 src) ADDR_HOUT b h10 h11 h12 hb (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hr) (by decide) (by decide)
  refine (SimRun.of_hash (ecall_fetch i hi hw s hpc) h5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨?_, fun j hj => ?_, fun r => writeHash_getReg _ _ _, fun x hx => ?_, ?_⟩
  · rw [writeHash_pc, hpc]
    exact (bv_ofNat_add _ 4).trans (congrArg _ (by omega))
  · interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [Cost, hqb, le_refl, and_true, Nat.add_zero]

theorem htL_le : ∀ l < 4, htL l ≤ 22 ∧ 1 ≤ htL l ∧ htW l ≤ 54 ∧ 1 ≤ htW l ∧ 1 + htChainOff l + htL l ≤ 133 ∧ htN l ≤ 992 ∧ htV l ≤ 443 := by decide

def leafO (l tree lf n : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (Option Node) := if PairedVerify.FoldOK l ds then some <$> PairedVerify.foldLeafM l tree lf n ds x else pure none

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
