-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify T2): bgs_verify's dead words 218..221 hold the fold table glue's first words.
-- Modified 2026-12-19 (Yukon, verify L): the start-up calls in `CODE_sm`'s freed words and the decoder setup jump follow the start-up code (row routine 0x2ed4, index decoder 0x3250).
-- Modified 2026-12-19 (Yukon, verify V2): `CODE_sm` with the shared add (words 112..120) and start-up words (121..132); the decoder setup jumps to 0x33b0; a merge costs at most 278 steps.
-- Modified 2026-12-19 (Yukon, verify V1): the decoder setup's jump back targets 0x33f4.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the decoder setup's jump back targets 0x3430.
-- Modified 2026-12-18 (Yukon, verify tramp): the never-executed words 182..185 and 218..221 of bgs_verify hold the moved boot handoff and decoder setup.
-- Modified 2026-12-18 (Yukon, P4 = W2a on PR 1016: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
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

theorem codeAt_VF_hout_node_c1 : CodeAt verifyImage VF_PC_hout_node_c1 CODE_hout_node_c1 := by
  have link := CodeAt.sub codeAt_routines 658 12 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 658).take 12 = CODE_hout_node_c1 by decide +kernel] at link
  exact link

theorem codeAt_VF_hout_nodem : CodeAt verifyImage VF_PC_hout_nodem CODE_hout_nodem := by
  have link := CodeAt.sub codeAt_routines 670 13 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 670).take 13 = CODE_hout_nodem by decide +kernel] at link
  exact link

theorem codeAt_VF_hash_merge_m : CodeAt verifyImage VF_PC_hash_merge_m CODE_hash_merge_m := by
  have link := CodeAt.sub codeAt_routines 18 20 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 18).take 20 = CODE_hash_merge_m by decide +kernel] at link
  exact link

theorem codeAt_VF_run_chain : CodeAt verifyImage VF_PC_run_chain CODE_run_chain := by
  have link := CodeAt.sub codeAt_routines 38 45 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 38).take 45 = CODE_run_chain by decide +kernel] at link
  exact link

/-- Rank lookup, guard length, nonce level and both path jumps in the installed code. -/
def CODE_bgs_verify := (((((((((((((((((((((((Machine.CODE_bgs_verify).set 24 0x490010ef#32).set 42 0x01100313#32).set 45 0xae5ff0ef#32).set 62 0x1150006f#32).set 64 0x448000ef#32).set 88 0xa39ff0ef#32).set 117 0x9c5ff0ef#32).set 150 0x003d4293#32).set 157 0x8d5ff0ef#32).set 160 0x2f8000ef#32).set 163 0x2bc000ef#32).set 181 0x0540106f#32).set 208 0x809ff0ef#32).set 209 0x234000ef#32).set 217 0x7f90006f#32).set 182 0x000010b7#32).set 183 0x00408093#32).set 184 0x00fa0137#32).set 185 0x1350006f#32).set 218 0x00ff4537#32).set 219 0xc9050513#32).set 220 0x02a00613#32).set 221 0x7780006f#32

theorem codeAt_VF_bgs_verify : CodeAt verifyImage VF_PC_bgs_verify CODE_bgs_verify := by
  have link := CodeAt.sub codeAt_routines 320 241 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 320).take 241 = CODE_bgs_verify by decide +kernel] at link
  exact link

/-- Yukon V2: the three 192-bit adds call one copy (words 112..120) through x7; words 121..132 hold
start-up words. -/
def CODE_sm : List (BitVec 32) := [
  0xffe30313#32, 0x00c33393#32, 0x04038463#32, 0x00337313#32, 0x00233393#32, 0x02038a63#32, 0x0062d393#32, 0x0033b393#32, 0x0032de13#32, 0x007e7e13#32,
  0x003e3e13#32, 0x01c383b3#32, 0x00031863#32, 0x0072fe13#32, 0x003e3e13#32, 0x01c383b3#32, 0x0023b293#32, 0x00008067#32, 0x00100293#32, 0x00008067#32,
  0xf6dff06f#32, 0x00008067#32, 0x01853283#32, 0x01053303#32, 0x00853583#32, 0x00053503#32, 0x08700393#32, 0x0192d613#32, 0x02765733#32, 0x02767633#32,
  0x03061613#32, 0x02729293#32, 0x0102d293#32, 0x00566633#32, 0x02935293#32, 0x00566633#32, 0x027656b3#32, 0x02767633#32, 0x02071713#32, 0x0106d293#32,
  0x00576733#32, 0x03069693#32, 0x03061613#32, 0x01731313#32, 0x01035313#32, 0x00666633#32, 0x0395d293#32, 0x00566633#32, 0x027652b3#32, 0x0056e6b3#32,
  0x00000793#32, 0x02767633#32, 0x00759593#32, 0x0075d593#32, 0x03961293#32, 0x0055e5b3#32, 0x00765613#32, 0x00008067#32, 0x00113423#32, 0x00b13823#32,
  0x00c13c23#32, 0xf65ff0ef#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0x02d13c23#32, 0x04e13023#32, 0x01013503#32, 0xf49ff0ef#32, 0x0ac003ef#32,
  0x02013683#32, 0x02813703#32, 0x03013783#32, 0x00f60633#32, 0x098003ef#32, 0x01813283#32, 0xfff28293#32, 0x02028663#32, 0x03813303#32, 0x08700393#32,
  0x027302b3#32, 0x02733333#32, 0x03929693#32, 0x0072d713#32, 0x03931393#32, 0x00776733#32, 0x00735793#32, 0x02c0006f#32, 0x04013303#32, 0x000043b7#32,
  0x73138393#32, 0x027302b3#32, 0x02733333#32, 0x03229693#32, 0x00e2d713#32, 0x03231393#32, 0x00776733#32, 0x00e35793#32, 0x00f60633#32, 0x034003ef#32,
  0x0395d293#32, 0x00761613#32, 0x00566633#32, 0x08700393#32, 0x02767633#32, 0x00759593#32, 0x0075d593#32, 0x03961293#32, 0x0055e5b3#32, 0x00765613#32,
  0x00813083#32, 0x00008067#32, 0x00d50533#32, 0x00d532b3#32, 0x00e585b3#32, 0x00e5b333#32, 0x00660633#32, 0x005585b3#32, 0x0055b333#32, 0x00660633#32,
  0x00038067#32, 0xea858613#32, 0x18f00513#32, 0x651000ef#32, 0x00fea5b7#32, 0x80058593#32, 0xeb058613#32, 0x0d200513#32, 0x63d000ef#32, 0xeb058613#32,
  0x18f00513#32, 0x631000ef#32, 0x6ed0006f#32, 0x003b1293#32, 0x0172e2b3#32, 0x1ff2f293#32, 0x00048313#32, 0x3a5000ef#32, 0x02028063#32, 0x006b5c93#32,
  0x003cb293#32, 0x00029e63#32, 0x918ff0ef#32, 0x00060513#32, 0xe19ff0ef#32, 0xec8ff06f#32, 0x908ff0ef#32, 0xeb8ff06f#32, 0x03fb7293#32, 0x00200313#32,
  0x006c8c63#32, 0x0c028393#32, 0x006c9313#32, 0x10028d13#32, 0x006d0d33#32, 0x00c0006f#32, 0x18028393#32, 0x1c028d13#32, 0x03039393#32, 0x007465b3#32,
  0x8d0ff0ef#32, 0x00063303#32, 0x00863383#32, 0x04613423#32, 0x04713823#32, 0x01063303#32, 0x01863383#32, 0x04613c23#32, 0x06713023#32, 0x030d1d13#32,
  0x01a46d33#32, 0x01a53423#32, 0x00000073#32, 0x04810513#32, 0x00060593#32, 0x000c8613#32, 0xe29ff0ef#32, 0xe48ff06f#32]

theorem codeAt_VF_sm : CodeAt verifyImage VF_PC_sm CODE_sm := by
  have link := CodeAt.sub codeAt_routines 830 178 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 830).take 178 = CODE_sm by decide +kernel] at link
  exact link

end ShrincsGolfCandidate.S2769.Machine.Survive

section E1FtsVerBase

/-!
# `bgs_verify`: tools

`Sim` is `SimRun` in the verify image with one number for steps and for cycles besides the hash calls. `Env` holds what the routine reads and never
writes; `Fr` is what stays true all the way; `Lv` adds what stays true within one round.
-/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Simulation with one bound -/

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

/-! ### Blocks of the routine -/

theorem blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg ((Survive.CODE_bgs_verify.drop off).take n) pc fuel = some r) (hp : pc = Survive.VF_PC_bgs_verify + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ Survive.CODE_bgs_verify.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps Survive.verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub Survive.codeAt_VF_bgs_verify off n hl) s hpc ho

theorem resRegs {clob : List Reg} {r : Result} (h : regFilePreserved clob r.st.regs = true) (s : MachineState) : RegsPreserved clob s (r.toState s) :=
  SymState.regsPreserved h s _
theorem resMem {r : Result} (h : r.st.mem = []) (s : MachineState) (a : Word) : (r.toState s).getMem a = s.getMem a := SymState.memEq_of_nil h s _ a

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-! ### What stays true -/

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
  gp : RegsPreserved (.x2 :: allClob) e.s0 s

/-- The stack slot at offset `k`. -/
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

/-- Memory changes of the called routines. -/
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
theorem digs_callRg {s t : MachineState} (h : MemEqOutside [(0x1240, 0x1260)] s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [List.mem_singleton] at hr; subst hr; simp [callRg])
theorem memAll {rg : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rg s t := fun a _ => h a

theorem Fr.step {e : Env gd p} {s t : MachineState} (h : Fr e s) {c : List Reg} (hr : RegsPreserved c s t) (hm : MemEqOutside callRg s t)
    (hc : ∀ r ∈ [Reg.x2, .x8], r ∉ c) (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Fr e t where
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

/-- The mask and merge code owned by the shared routine lane, from PC 1643 to PC 865. -/
def MergeSpec : Prop :=
  ∀ {gd : GoodDigest} {p : ParsedSig} (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState),
    r < 14 → s.pc = 0x2004#64 → Lv e r s → s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) →
    s.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 →
    NodeRegs s .x12 .x13 .x14 q.1 → NodeRegs s .x15 .x16 .x17 q.2 →
    s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) →
    s.getReg .x22 = BitVec.ofNat 64 (gd.owner r) →
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q) 278 2
      (fun t nd => Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) ∧
        t.pc = 0x16fc#64 ∧ NodeRegs t .x10 .x11 .x12 nd)

theorem caps_le (r : Nat) : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide

theorem Lv.step {e : Env gd p} {r : Nat} {s t : MachineState} (h : Lv e r s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Lv e r t where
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

/-! ### Constants, addresses and bounds -/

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

/-- Headers as the code builds them. -/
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

/-- `andi x, 1` as a test of the parity. -/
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

/-! ### The called routines -/

theorem chainCall (s : MachineState) (hpc : s.pc = Survive.VF_PC_run_chain) (pos r ow d idx start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h3 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0)
    (h4 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) (h7 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (26 + 21 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside hashBufRange s t) := by
  have h := runChain_spec Survive.codeAt_VF_run_chain s hpc KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) start steps _ nd hb hn.1 hn.2.1 hn.2.2 h3 h4 h5 h6 h7
  rw [chainIdeal_eq_ftsChainM] at h
  refine h.conseq (by omega) ?_
  rintro t a c ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ _
  refine ⟨⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩, ?_, by omega⟩
  rw [h9, Nat.add_mul] at *; omega

theorem mergeCall (s : MachineState) (hpc : s.pc = Survive.VF_PC_hash_merge_m) (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (h0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0) (h1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hl : NodeRegs s .x12 .x13 .x14 l) (hr : NodeRegs s .x15 .x16 .x17 r) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 20 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside hashBufRange s t) := by
  refine (hashMergeN_spec Survive.codeAt_VF_hash_merge_m s hpc kind layer word1 idx1 idx2 step l r h0 h1 hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2).conseq le_rfl ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerBase

section E1FtsVerClimb

/-! # `bgs_verify`: one level of an owner tree, and the climb -/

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
shrincs_block c1 := symRun {} (cut 69 4) 0x170c#64 40
shrincs_block c2 := symRun {} (cut 74 15) 0x1720#64 40
shrincs_block c3 := symRun {} (cut 89 3) 0x175c#64 40
shrincs_block c4 := symRun {} (cut 92 26) 0x1768#64 40
shrincs_block c5 := symRun {} (cut 118 2) 0x17d0#64 40
shrincs_block c6e := symRun {} (cut 120 7) 0x17d8#64 40
shrincs_block c6o := symRun {} (cut 127 6) 0x17f4#64 40
shrincs_block c7 := symRun {} (cut 133 2) 0x180c#64 40
shrincs_block c8 := symRun {} (cut 135 1) 0x1814#64 40
shrincs_block c9 := symRun {} (cut 136 7) 0x1818#64 40
shrincs_block c10 := symRun {} (cut 143 10) 0x1834#64 40
shrincs_block c10n := symRun {} (cut 153 4) 0x185c#64 40
shrincs_block c10j := symRun {} (cut 157 1) 0x186c#64 40
shrincs_block c11 := symRun {} (cut 158 2) 0x1870#64 40
shrincs_block c12 := symRun {} (cut 160 1) 0x1878#64 40
shrincs_block c13 := symRun {} (cut 161 1) 0x187c#64 40
shrincs_block c14 := symRun {} (cut 162 2) 0x1880#64 40
shrincs_block c15 := symRun {} (cut 164 5) 0x1888#64 40

/-- Head of `bv_climb_loop`, level `d`. -/
structure Hd (e : Env gd p) (r d idx : Nat) (cur : Node) (s : MachineState) : Prop where
  lv : Lv e r s
  pc : s.pc = 0x170c#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

/-- Registers of one level after its set-up. -/
structure Mid (e : Env gd p) (r d idx : Nat) (s : MachineState) : Prop where
  lv : Lv e r s
  x25 : s.getReg .x25 = BitVec.ofNat 64 (roundL r - 1 - d)
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 d
  x27 : s.getReg .x27 = BitVec.ofNat 64 (CodeW.capAt gd.pos.U (gd.owner r) r d)

theorem Mid.step {e : Env gd p} {r d idx : Nat} {s t : MachineState} (h : Mid e r d idx s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21, .x25, .x23, .x26, .x27], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Mid e r d idx t where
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

/-- Chain of the current node. -/
theorem lvlA {e : Env gd p} {r d idx : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d idx 0 (CodeW.capAt gd.pos.U (gd.owner r) r d) cur) (20 + (26 + 21 * CodeW.capAt gd.pos.U (gd.owner r) r d)) (CodeW.capAt gd.pos.U (gd.owner r) r d) (fun t a =>
      Mid e r d idx t ∧ t.pc = 0x175c#64 ∧ NodeRegs t .x10 .x11 .x12 a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le gd r hr d (by omega)
  obtain ⟨al,lo,hiAddr⟩ := roundAddr gd.pos.U (gd.owner r) r hr
  unfold MEMORY_BYTES at hiAddr
  have hrnd := h.lv.rnd
  -- level number and cap address
  have hob : c1.res.obligs s := by
    simp only [Result.obligs, c1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2]
    exact e.slotOk (k := 104) (by omega) (by omega)
  have st1 := blk 69 4 c1 rfl (by decide) s h.pc hob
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
    rw [CodeAt.fetch_at Survive.codeAt_VF_bgs_verify 73 _ rfl u rfl]; rfl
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
  -- arguments
  have vpc : v.pc = 0x1720#64 := rfl
  clear_value v
  have st3 := blk 74 15 c2 rfl (by decide) v vpc (by simp [Result.obligs, c2.res, Oblig.all])
  set w := c2.res.toState v with hw
  have wr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wpc : w.pc = Survive.VF_PC_run_chain := rfl
  have w1 : w.getReg .x1 = 0x175c#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w10 : w.getReg .x10 = nodeLo0 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.1]
  have w11 : w.getReg .x11 = nodeLo1 cur := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.1]
  have w12 : w.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur) := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, hnv.2.2]
  have w14 := (show w.getReg .x14 = v.getReg .x24 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans hMv.lv.x24
  have w15 : w.getReg .x15 = BitVec.ofNat 64 0 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have w16 := (show w.getReg .x16 = v.getReg .x27 by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]).trans v27
  have w17 : w.getReg .x17 = 0#64 := by simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval]
  have hMw : Mid e r d idx w := hMv.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  refine (Sim.steps ((st1.trans st2).trans st3) 20 (by decide) (by decide) (chainCall w wpc gd.pos.nat r (gd.owner r) d idx 0 (CodeW.capAt gd.pos.U (gd.owner r) r d) cur (by omega)
    ⟨w10, w11, w12⟩ ?_ w14 w15 w16 ?_)).mono le_rfl le_rfl ?_
  · simp only [hw, Result.toState_getReg, c2.res, RegFile.get, E.eval, BinOp.eval, hMv.lv.x9, hMv.x23, hMv.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrGuard r idx d (by omega) hi (by omega)
  · rw [decide_eq_false hne]; exact w17
  · rintro t a ⟨h1, h2, h3, h4⟩
    exact ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2⟩

/-- Chain of the sent node. -/
theorem lvlB {e : Env gd p} {r d idx : Nat} {a : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x175c#64)
    (hn : NodeRegs s .x10 .x11 .x12 a) (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) :
    Sim s (ftsChainM gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.capAt gd.pos.U (gd.owner r) r d - (gd.ch.digitsAt gd.pos.U r).getD d 0) ((gd.ch.digitsAt gd.pos.U r).getD d 0)
        (p.chainLike (1 + ftsEdgeOff r + d))) (3 + (26 + (26 + 21 * (gd.ch.digitsAt gd.pos.U r).getD d 0))) ((gd.ch.digitsAt gd.pos.U r).getD d 0) (fun t b =>
      Mid e r d idx t ∧ t.pc = 0x17d0#64 ∧ NodeRegs t .x10 .x11 .x12 b ∧ NodeAt t (e.sp + 112#64) a) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hcap := cap_le gd r hr d (by omega)
  have hdc : d < (S2795.caps r).length := lt_of_lt_of_le hd (roundL_caps r hr)
  have hdig := digit_le gd hr hdc
  have hedge := edge_le r hr d hd
  set dg := (gd.ch.digitsAt gd.pos.U r).getD d 0 with hdg
  -- save the first chain end
  have hob : c3.res.obligs s := by
    simp only [Result.obligs, c3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2]
    exact ⟨e.slotOk (k := 128) (by omega) (by omega), e.slotOk (k := 120) (by omega) (by omega), e.slotOk (k := 112) (by omega) (by omega)⟩
  have st1 := blk 89 3 c3 rfl (by decide) s hpc hob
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
  have upc : u.pc = 0x1768#64 := rfl
  clear_value u
  -- arguments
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
  have hob2 : c4.res.obligs u := by
    have hA : slotA (1 + ftsEdgeOff r + d) % 8 = 0 ∧ slotA (1 + ftsEdgeOff r + d) < 0x4000 := by unfold slotA; omega
    simp only [Result.obligs, c4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3,
      BitVec.reduceToNat, Nat.reduceMod]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aD, BitVec.ofNat_add_ofNat]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 16]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [aN 0]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    · exact e.slotOk (k := 104) (by omega) (by omega)
  have st2 := blk 92 26 c4 rfl (by decide) u upc hob2
  set w := c4.res.toState u with hw
  have wr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
  have wm : ∀ a, w.getMem a = u.getMem a := resMem rfl u
  have wpc : w.pc = Survive.VF_PC_run_chain := rfl
  have w1 : w.getReg .x1 = 0x17d0#64 := by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]
  have w14 := (show w.getReg .x14 = u.getReg .x24 by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]).trans hMu.lv.x24
  have w17 : w.getReg .x17 = 0#64 := by simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval]
  have hMw : Mid e r d idx w := hMu.step wr (memAll wm) (by decide)
  have hne : ¬ (r = 14 ∧ d = 2) := by rintro ⟨rfl, rfl⟩; revert hd; decide
  have hsig := e.sig.chains (1 + ftsEdgeOff r + d) hedge
  have hg : ∀ k ≤ 16, u.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d) + k)) =
      e.s0.getMem (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d)) + BitVec.ofNat 64 k) := fun k hk => by
    rw [hMu.lv.toFr.get _ (by unfold slotA; omega), bv_ofNat_add]
  refine (Sim.steps st1 3 (by decide) (by decide) (Sim.steps st2 26 (by decide) (by decide)
    (chainCall w wpc gd.pos.nat r (gd.owner r) d (idx ^^^ 1) (CodeW.capAt gd.pos.U (gd.owner r) r d - dg) dg _ (by omega)
    ⟨?_, ?_, ?_⟩ ?_ w14 ?_ ?_ ?_))).mono le_rfl le_rfl ?_
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 0, hg 0 (by omega), BitVec.add_zero]; exact hsig.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 8, hg 8 (by omega)]; exact hsig.2.1
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, hMu.lv.x2, hMu.x26, m1, m3, BitVec.reduceToNat, Nat.reduceMod]
    rw [aN 16, hg 16 (by omega)]; exact hsig.2.2
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x9, hMu.x23, hMu.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [xor1 idx (by omega)]
    exact hdrGuard r _ d (by omega) (Nat.xor_lt_two_pow (n := 12) hi (by decide)) (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, hMu.x27, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]; exact bv_ofNat_sub hdig (by omega)
  · simp only [hw, Result.toState_getReg, c4.res, RegFile.get, E.eval, BinOp.eval, hMu.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [aD, m4]
  · rw [decide_eq_false hne]; exact w17
  · rintro t b ⟨h1, h2, h3, h4⟩
    refine ⟨hMw.step h3 h4 (by decide), by rw [h1, w1]; rfl, h2, ?_⟩
    have hk : ∀ k < 144, t.getMem (e.sp + BitVec.ofNat 64 k) = u.getMem (e.sp + BitVec.ofNat 64 k) := fun k hk =>
      (hash_callRg h4 _ (callRg_slot e hk)).trans (wm _)
    obtain ⟨n1, n2, n3⟩ := uN
    refine ⟨(hk 112 (by omega)).trans n1, ?_, ?_⟩
    · rw [BitVec.add_assoc] at n2 ⊢; exact (hk 120 (by omega)).trans n2
    · rw [BitVec.add_assoc] at n3 ⊢; exact (hk 128 (by omega)).trans n3

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerClimb

section E1FtsVerLevel

/-! # `bgs_verify`: end of a level, and the climb through one owner tree -/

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

/-- Put the two chain ends in order. -/
theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x17d0#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeAt s (e.sp + 112#64) a) (hi : idx < 4096) :
    ∃ t k, k ≤ 9 ∧ Steps Survive.verifyImage s k k t ∧ Mid e r d idx t ∧ t.pc = 0x180c#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have a1 := ha.1
  have a2 : s.getMem (e.sp + 120#64) = nodeLo1 a := by have := ha.2.1; rwa [BitVec.add_assoc] at this
  have a3 : s.getMem (e.sp + 128#64) = BitVec.ofNat 64 (nodeHiBit a) := by have := ha.2.2; rwa [BitVec.add_assoc] at this
  have st1 := blk 118 2 c5 rfl (by decide) s hpc (by simp [Result.obligs, c5.res, Oblig.all])
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if idx % 2 = 0 then 0x17d8#64 else 0x17f4#64 := by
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
    have st2 := blk 120 7 c6e rfl (by decide) u upc (by
      simp only [Result.obligs, c6e.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6e.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 9, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, c6e.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 127 6 c6o rfl (by decide) u upc (by
      simp only [Result.obligs, c6o.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hMu.lv.x2]
      exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
    set w := c6o.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 8, by decide, Steps.of_eq (st1.trans st2) rfl rfl, hMu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, c6o.res, RegFile.get, E.eval, BinOp.eval, hMu.lv.x2, a1, a2, a3, b1, b2, b3,
        and_true]

/-- End of a round: the top pair. -/
structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x189c#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x18 .x19 .x20 q.1
  snd : NodeRegs s .x25 .x26 .x27 q.2

/-- End of a climb. In round 0 the pair stays in the argument registers for the owner root hash. -/
structure Root (e : Env gd p) (q : Node × Node) (s : MachineState) : Prop where
  md : Mid e 0 0 0 s
  pc : s.pc = 0x1834#64
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2
def TopQ (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop := if r = 0 then Root e q s else Top e r q s

/-- At `bv_do_merge`: halve the index; either the round ends or the parent is hashed. -/
theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x180c#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 10 ∧ Steps Survive.verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x1834#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 133 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    exact shr1 idx (by omega)
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), (ur _ (by decide)).trans h.x25, u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x1814#64 else 0x1834#64 := by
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
  have st2 := blk 135 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x1834#64 else 0x1818#64 := by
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
  have st3 := blk 136 7 c9 rfl (by decide) v vpc (by simp [Result.obligs, c9.res, Oblig.all])
  set w := c9.res.toState v with hw
  have wr : RegsPreserved [.x18, .x19, .x20, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨w, 10, le_rfl, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_⟩
  rw [if_pos ⟨hr0, hd0⟩]
  refine ⟨hMv.lv.toFr.step wr (memAll (resMem rfl v)) (by decide), rfl, (wr _ (by decide)).trans hMv.lv.x9, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v1.1, v1.2.1, v1.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v2.1, v2.2.1, v2.2.2]

/-- Reduction of the hash of a node at level `d`. -/
theorem nodeRed {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1870#64) (hr : r < 15) (hd : d < 4)
    (ans : BitVec 256) (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t k c, k ≤ 20 ∧ c ≤ 20 ∧ Steps Survive.verifyImage s k c t ∧ Mid e r d idx t ∧ t.pc = 0x1888#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans) := by
  have st1 := blk 158 2 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if r = 0 ∧ d = 0 then 0x1878#64 else 0x1880#64 := by
    simp only [hu, Result.toState_pc, c11.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x1880#64 else 0x1878#64) =
      if r = 0 ∧ d = 0 then 0x1878#64 else 0x1880#64) r hr d hd
  simp only [← um] at hm
  clear_value u
  split_ifs at upc ⊢ with h0
  · have st2 := blk 160 1 c12 rfl (by decide) u upc (by simp [Result.obligs, c12.res, Oblig.all])
    set v := c12.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x187c#64 := by simp only [hv, Result.toState_getReg, c12.res, RegFile.get, E.eval]
    have vpc : v.pc = Survive.VF_PC_hout_nodem := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeM_spec Survive.codeAt_VF_hout_nodem v vpc ans hm.1 hm.2.1 hm.2.2
    have hMt : Mid e r d idx t := hMv.step tr (memAll tm) (by decide)
    have st4 := blk 161 1 c13 rfl (by decide) t (by rw [tpc, v1]; rfl) (by simp [Result.obligs, c13.res, Oblig.all])
    have wr : RegsPreserved [] t (c13.res.toState t) := resRegs rfl t
    exact ⟨_, _, _, by decide, by decide, ((st1.trans st2).trans st3).trans st4, hMt.step wr (memAll (resMem rfl t)) (by decide), rfl,
      (wr _ (by decide)).trans t1, (wr _ (by decide)).trans t2, (wr _ (by decide)).trans t3⟩
  · have st2 := blk 162 2 c14 rfl (by decide) u upc (by simp [Result.obligs, c14.res, Oblig.all])
    set v := c14.res.toState u with hv
    have vr : RegsPreserved [.x1, .x13] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1888#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have v13 : v.getReg .x13 = 135#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have vpc : v.pc = Survive.VF_PC_hout_node_c1 := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeChain_spec Survive.codeAt_VF_hout_node_c1 v vpc ans v13 hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, (st1.trans st2).trans st3, hMv.step tr (memAll tm) (by decide), by rw [tpc, v1]; rfl, t1, t2, t3⟩

/-- The header of a node, and the test for the nonce. -/
theorem nodeH {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1834#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t, Steps Survive.verifyImage s 10 10 t ∧ RegsPreserved [.x5, .x10, .x11] s t ∧ Mid e r d idx t ∧ t.pc = (if r = 0 ∧ d = 3 then 0x185c#64 else 0x186c#64) ∧
      t.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
  have st1 := blk 143 10 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10, .x11] s (c10.res.toState s) := resRegs rfl s
  refine ⟨_, st1, ur, h.step ur (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, c10.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| (BitVec.ofNat 64 d ^^^ 3#64) != 0#64) = true then 0x186c#64 else 0x185c#64) =
      if r = 0 ∧ d = 3 then 0x185c#64 else 0x186c#64) r hr d hd
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (BitVec.ofNat 64 r <<< 12) + 1280#64 = 1280#64 ||| (BitVec.ofNat 64 r <<< 12) by
      clear * - hr; revert r; decide +kernel]
    exact hdrNode r idx d (by omega) hi (by omega)
  · exact (show (c10.res.toState s).getReg .x11 = s.getReg .x24 by simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24

/-- The hash of a node, from the call to the end of the level. -/
theorem nodeT {e : Env gd p} {r d idx i1 n : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x186c#64)
    (h10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE r i1 d n 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)))
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) :
    Sim s (do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 gd.pos.nat 0 (gd.owner r)) i1 d n [l, r'])
              pure (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) (1 + (20 + (20 + (5 + 0)))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧
        (r = 0 ∧ d = 0 → InMerkle nd) ∧ t.pc = if d = 0 then 0x189c#64 else 0x170c#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 157 1 c10j rfl (by decide) s hpc (by simp [Result.obligs, c10j.res, Oblig.all])
  set u := c10j.res.toState s with hu
  have ur : RegsPreserved [.x1] s u := resRegs rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll (resMem rfl s)) (by decide)
  have upc : u.pc = Survive.VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x1870#64 := by simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval]
  have u10 := (ur .x10 (by decide)).trans h10
  have u11 := (ur .x11 (by decide)).trans h11
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  refine Sim.steps st1 1 (by decide) (by decide) (Sim.bind (mergeCall u upc KIND_BGS_NODE r _ i1 d n l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  obtain ⟨w, k, c, hk, hc, st2, hMw, wpc, wn⟩ := nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ans vm
  refine Sim.steps st2 20 hk hc ?_
  have st3 := blk 164 5 c15 rfl (by decide) w wpc (by simp [Result.obligs, c15.res, Oblig.all])
  refine Sim.steps st3 5 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x18, .x19, .x20, .x25] w (c15.res.toState w) := resRegs rfl w
  have h25 : BitVec.ofNat 64 (roundL r - 1 - d) + 1#64 = BitVec.ofNat 64 (roundL r - d) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨hMw.lv.step tr (memAll (resMem rfl w)) (by decide), (tr _ (by decide)).trans hMw.x23, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, c15.res, RegFile.get, E.eval, BinOp.eval, hMw.x25]; exact h25
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, c15.res, RegFile.get, E.eval, wn.1, wn.2.1, wn.2.2]
  · intro hc; rw [if_pos hc]; exact inMerkle_merkleNodeOf ans
  · simp only [Result.toState_pc, c15.res, E.eval, BinOp.eval, CmpOp.eval, hMw.x25, hMw.lv.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, decide_eq_false (by omega)]; rfl
    · rw [if_neg hd0, decide_eq_true (by omega)]; rfl

/-- Parent node below the root, and the end of the level. -/
theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1834#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) (hd0 : d ≠ 0) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx (p.non 4) l r') (10 + (4 + (1 + (20 + (20 + (5 + 0)))))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x170c#64) := by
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
    have st2 := blk 153 4 c10n rfl (by decide) t tpc (by simp [Result.obligs, c10n.res, Oblig.all])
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

/-- The owner root always uses zero in both index fields and in the step. -/
theorem rootN {e : Env gd p} {q : Node × Node} {s : MachineState} (h : Root e q s) :
    Sim s (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 q.1 q.2); pure (merkleNodeOf ans)) (10 + (4 + (1 + (20 + (20 + (5 + 0)))))) (1 + 0)
      (fun t nd => Lv e 0 t ∧ NodeRegs t .x18 .x19 .x20 nd ∧ InMerkle nd ∧ t.pc = 0x189c#64) := by
  obtain ⟨t, st, tr, hM, tpc, t10, t11⟩ := nodeH h.md h.pc (by decide) (by decide) (by decide)
  rw [if_neg (by decide)] at tpc
  have g := nodeT hM tpc t10 t11
    ⟨(tr _ (by decide)).trans h.fst.1, (tr _ (by decide)).trans h.fst.2.1, (tr _ (by decide)).trans h.fst.2.2⟩
    ⟨(tr _ (by decide)).trans h.snd.1, (tr _ (by decide)).trans h.snd.2.1, (tr _ (by decide)).trans h.snd.2.2⟩ (by decide) (by decide)
  exact Sim.steps st 10 le_rfl le_rfl (g.mono (by decide) le_rfl fun _ _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1 ⟨rfl,rfl⟩, h.2.2.2.2.2⟩)

/-- Chain steps of the levels below `n`. -/
def wk (gd : GoodDigest) (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk gd r ds d + (CodeW.capAt gd.pos.U (gd.owner r) r d + ds.getD d 0)

/-- One level, then the rest of the climb. -/
theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 2 ^ (d + 1))
    (hrec : ∀ nd t, d ≠ 0 → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) →
      NodeRegs t .x18 .x19 .x20 nd → t.pc = 0x170c#64 →
      Sim t (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B (fun t q => TopQ e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (120 + 21 * (CodeW.capAt gd.pos.U (gd.owner r) r d + (gd.ch.digitsAt gd.pos.U r).getD d 0) + ((if d = 0 then 0 else 60) + K)) ((if d = 0 then 0 else 1) + (CodeW.capAt gd.pos.U (gd.owner r) r d + (gd.ch.digitsAt gd.pos.U r).getD d 0) + B) (fun t q => TopQ e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hi' : idx < 4096 := lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide) (show d + 1 ≤ 4 by omega)).trans (by decide))
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi') (K' := (3 + (26 + (26 + 21 * (gd.ch.digitsAt gd.pos.U r).getD d 0))) + (9 + (10 + ((if d = 0 then 0 else 60) + K))))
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

/-- The climb from level `d` to the top of the owner tree. -/
theorem climb {e : Env gd p} {r : Nat} (hr : r < 15) : ∀ (d idx : Nat) (cur : Node) (s : MachineState), d < roundL r → idx < 2 ^ (d + 1) → Hd e r d idx cur s →
    Sim s (ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (120 + 180 * d + 21 * wk gd r (gd.ch.digitsAt gd.pos.U r) (d + 1)) (d + wk gd r (gd.ch.digitsAt gd.pos.U r) (d + 1)) (fun t q => TopQ e r q t)
  | 0, idx, cur, s, hd, hi, h =>
    (level (K := 0) (B := 0) h hr hd hi fun nd t hc => absurd rfl hc).mono (by simp only [wk, if_true]; omega) (by simp only [wk]; simp) (fun _ _ h => h)
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by rw [pow_succ] at hi; omega)
      ⟨h1, h5, h3.trans (by congr 1; omega), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerLevel
