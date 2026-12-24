-- Modified 2026-12-24. Use the VM-hosted key generator (3,096 bytes; hashsmasher420 3d223292, re-encoded in yukonautominer f43c60f9 / hashsmasher420 05b0b374, wired to the 2,753 line in prasincs 1f14594c S54KgMerged) on the images of sean-regents 1cf8b23e; total 47,440 bytes.
-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- Modified 2026-12-24. Move the linear part of the signer boot stage (162 words) from the appended extension into the 173-word NOP run of Mid.Pack.core at 0x78e0; signer 31,496 bytes, instruction count unchanged; total 46,328 bytes.
-- Grouped 2026-12-19 by Kasimir. Keep the original proof sections together for the opening table archive.
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Machine.RvsSearch
import ShrincsGolfCandidate.Match.Machine.RvsFOpen
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.S54KgMerged
set_option debug.skipKernelTC true

section
-- Modified 2026-12-18 by Kasimir. Paired digest, rank loop and accepted HT0 words.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks.

/-! # Accepted F-layer WOTS reread at `0x6694`

Reissues the layer-0 `wireHWots` query once on an accepted F pair, building the
64-byte packet in `0x1000..0x1040` from `Mid.DigMem` (`0x10e0`, `0x10e8`) and
`PairFAt` (`0x60040`, `0x60060`), writing the discarded hash output to
`0x1040..0x1060`, and jumping absolutely to `0x1c48`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

/-- 25 RV64I words linked at `0x6694`: assemble the layer-0 `wireHWots` packet
    at `0x1000..0x1040`, invoke `HASH` (`0x1040..0x1060`), and jump absolutely
    to `0x1c48`. -/
def rereadCode : List (BitVec 32) := [
  0x00001537#32, --  0: lui   a0, 1
  0x0e853283#32, --  1: ld    t0, 0xe8(a0)
  0x00c29293#32, --  2: slli  t0, t0, 12
  0x00428293#32, --  3: addi  t0, t0, 4
  0x00553023#32, --  4: sd    t0, 0x00(a0)
  0x0e053283#32, --  5: ld    t0, 0xe0(a0)
  0x0092d293#32, --  6: srli  t0, t0, 9
  0x00553423#32, --  7: sd    t0, 0x08(a0)
  0x00060337#32, --  8: lui   t1, 0x60
  0x04033283#32, --  9: ld    t0, 0x40(t1)
  0x00553823#32, -- 10: sd    t0, 0x10(a0)
  0x04833283#32, -- 11: ld    t0, 0x48(t1)
  0x00553c23#32, -- 12: sd    t0, 0x18(a0)
  0x06033283#32, -- 13: ld    t0, 0x60(t1)
  0x02553023#32, -- 14: sd    t0, 0x20(a0)
  0x06833283#32, -- 15: ld    t0, 0x68(t1)
  0x02553423#32, -- 16: sd    t0, 0x28(a0)
  0x02053823#32, -- 17: sd    x0, 0x30(a0)
  0x02053c23#32, -- 18: sd    x0, 0x38(a0)
  0x00000293#32, -- 19: addi  t0, x0, 0
  0x04000593#32, -- 20: addi  a1, x0, 64
  0x04050613#32, -- 21: addi  a2, a0, 0x40
  0x00000073#32, -- 22: ecall
  0x000022b7#32, -- 23: lui x5, 0x2
  0xc4828067#32 -- 24: jalr x0, x5, -952
]

theorem reread_fits : rereadCode.length ≤ 25 := by decide

namespace RvsRead

private def preCode : List (BitVec 32) := rereadCode.take 22
private def postCode : List (BitVec 32) := (rereadCode.drop 23).take 2

shrincs_block preBlock := symRun {} preCode 0x6694#64 22
shrincs_block postBlock := symRun {} postCode 0x66f0#64 2

private theorem postMemNil : postBlock.res.st.mem = [] := rfl
private theorem sh12 : (12#64 : Word).toNat % 64 = 12 := rfl
private theorem sh9 : (9#64 : Word).toNat % 64 = 9 := rfl

private theorem ffit_merkle {h : Nat} {tr : Tr} {v : VT} (hh : 2 ≤ h) (hf : FFit (h + 1) tr v) :
    InMerkle v.val := by
  cases tr with
  | tip _ => cases v <;> exact False.elim hf
  | join _ _ _ _ =>
    cases v with
    | low _ _ _ => exact False.elim hf
    | up val _ _ _ =>
      simp only [FFit, show ¬ h ≤ 1 by omega, ↓reduceIte] at hf
      exact hf.1

private theorem vtAt_node {s : MachineState} {heap : Word} {v : VT} {i : Nat}
    (h : VTAt s heap v i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v.val := by
  cases v with
  | low _ _ _ => exact h.1
  | up _ _ _ _ => exact h.1

private theorem pairF_roots {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT}
    (hpair : PairFAt s 0x60000 gd.pos.uLog q) :
    InMerkle q.1.val ∧ InMerkle q.2.val ∧
    NodeAt s 0x60040#64 q.1.val ∧ NodeAt s 0x60060#64 q.2.val := by
  have hu := FtsSignP.uLog_mem gd.pos
  have hfit := hpair.fit
  have hmk : InMerkle q.1.val ∧ InMerkle q.2.val := by
    cases eq : ftsShape gd.pos.uLog with
    | tip _ => rw [eq] at hfit; exact False.elim hfit
    | join _ _ a b =>
      rw [eq] at hfit
      exact ⟨ffit_merkle (h := gd.pos.uLog + 1) (by omega) hfit.1,
             ffit_merkle (h := gd.pos.uLog + 1) (by omega) hfit.2⟩
  have h1 := vtAt_node hpair.left
  have h2 := vtAt_node hpair.right
  rw [show (0x60000 : Word) + BitVec.ofNat 64 (32 * 2) = 0x60040#64 from by decide] at h1
  rw [show (0x60000 : Word) + BitVec.ofNat 64 (32 * 3) = 0x60060#64 from by decide] at h2
  exact ⟨hmk.1, hmk.2, h1, h2⟩

private theorem pre_eval (s : MachineState) :
    let u := preBlock.res.toState s
    u.pc = 0x66ec#64 ∧
    u.getReg .x5 = 0#64 ∧
    u.getReg .x10 = 0x1000#64 ∧
    u.getReg .x11 = 64#64 ∧
    u.getReg .x12 = 0x1040#64 ∧
    u.getMem 0x1000#64 = (s.getMem 0x10e8#64 <<< 12) + 4#64 ∧
    u.getMem 0x1008#64 = s.getMem 0x10e0#64 >>> 9 ∧
    u.getMem 0x1010#64 = s.getMem 0x60040#64 ∧
    u.getMem 0x1018#64 = s.getMem 0x60048#64 ∧
    u.getMem 0x1020#64 = s.getMem 0x60060#64 ∧
    u.getMem 0x1028#64 = s.getMem 0x60068#64 ∧
    u.getMem 0x1030#64 = 0#64 ∧
    u.getMem 0x1038#64 = 0#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, preBlock.res, E.eval]
  · simp only [Result.toState_getReg, preBlock.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, preBlock.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, preBlock.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, preBlock.res, RegFile.get, E.eval]
  all_goals
    simp only [Result.toState_getMem, preBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, sh12, sh9]
    repeat (first | rw [if_true] | rw [if_neg (by decide)])

private theorem post_pc (v : MachineState) :
    (postBlock.res.toState v).pc = 0x1c48#64 := by
  simp only [Result.toState_pc, postBlock.res, E.eval]

private theorem add_8_eq :
    (0x60040#64 : Word) + 8#64 = 0x60048#64 ∧
    (0x60060#64 : Word) + 8#64 = 0x60068#64 ∧
    (0x10e0#64 : Word) + 8#64 = 0x10e8#64 ∧
    (0x6694 : Word) + BitVec.ofNat 64 (4 * 22) = 0x66ec#64 ∧
    (0x6694 : Word) + BitVec.ofNat 64 (4 * 23) = 0x66f0#64 ∧
    (0x66ec#64 : Word) + 4#64 = 0x66f0#64 := by
  decide

private theorem hbuf_addrs :
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 := by
  decide

end RvsRead

theorem reread_run {im : Image} (hc : CodeAt im 0x6694 rereadCode) : ReadSpec im := by
  open RvsRead ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
    ShrincsGolfCandidate.S2795.Scheme in
  intro s gd q g es ds hpc hdig hpair
  obtain ⟨hmk1, hmk2, hq1, hq2⟩ := pairF_roots hpair
  have hpos : s.getMem 0x10e0#64 = w gd.pos.nat := hdig.pos
  have hlf : s.getMem 0x10e8#64 = w (gd.pos.leafAt 0) := by
    have h := hdig.leaf 0 (by decide)
    rw [show (ADDR_POS : Word) + BitVec.ofNat 64 (8 + 8 * 0) = 0x10e8#64 from add_8_eq.2.2.1] at h
    exact h
  have hlf_lt : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hq1_1 : s.getMem 0x60048#64 = nodeLo1 q.1.val := by
    have h := hq1.2.1; rw [add_8_eq.1] at h; exact h
  have hq2_1 : s.getMem 0x60068#64 = nodeLo1 q.2.val := by
    have h := hq2.2.1; rw [add_8_eq.2.1] at h; exact h
  have hhdr : (s.getMem 0x10e8#64 <<< 12) + 4#64 =
      BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 +
        (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49) := by
    have hsum : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 +
        (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49 =
        4 + gd.pos.leafAt 0 * 2 ^ 12 := by
      rw [merkle_hiBit_zero hmk1, merkle_hiBit_zero hmk2,
        Nat.mod_eq_of_lt (by omega : gd.pos.leafAt 0 < 4096)]
      unfold TAG_H_WOTS; omega
    rw [hsum, hlf, w, bv_shl_ofNat_eq _ _ (by decide) (by omega),
      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, Nat.add_comm]
  have htr : s.getMem 0x10e0#64 >>> 9 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) := by
    rw [hpos, w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  -- Block 1: instructions 0..21 build the 64-byte wireHWots packet at 0x1000..0x1040
  have hsub_pre : CodeAt im 0x6694#64 preCode := by
    simpa [preCode] using CodeAt.sub hc 0 22 (by decide)
  have hpre : Steps im s 22 22 (preBlock.res.toState s) :=
    symRun_sound preBlock hsub_pre s hpc (by simp only [Result.obligs, preBlock.res, Oblig.all])
  set u := preBlock.res.toState s with hu_def
  obtain ⟨hupc, hu5, hu10, hu11, hu12, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := pre_eval s
  rw [← hu_def] at hupc hu5 hu10 hu11 hu12 hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  have hm_pre : MemEqOutside [(0x1000, 0x1040)] s u := by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out := ha _ (List.mem_cons_self ..)
    simp only [preBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out
  have hwords : ∀ j < 8, u.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) =
      (if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 +
          (gd.pos.leafAt 0 % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49)
       else if j = 1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat)
       else if j = 2 then nodeLo0 q.1.val
       else if j = 3 then nodeLo1 q.1.val
       else if j = 4 then nodeLo0 q.2.val
       else if j = 5 then nodeLo1 q.2.val
       else 0) := by
    intro j hj
    interval_cases j
    · rw [hbuf_addrs.1, hm0, hhdr]; rfl
    · rw [hbuf_addrs.2.1, hm1, htr]; rfl
    · rw [hbuf_addrs.2.2.1, hm2, hq1.1]; rfl
    · rw [hbuf_addrs.2.2.2.1, hm3, hq1_1]; rfl
    · rw [hbuf_addrs.2.2.2.2.1, hm4, hq2.1]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.1, hm5, hq2_1]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.1, hm6]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.2, hm7]; rfl
  -- Instruction 22: ecall HASH
  have hfetch : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 22 0x00000073#32 rfl u (hupc.trans add_8_eq.2.2.2.1.symm)).trans decode_ecall
  have hvalid : hashArgumentsValid u = true :=
    hashArgumentsValid_of u 0x1000#64 0x1040#64 1 hu10 hu11 hu12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by decide) (by decide) hwords
  have hhash := SimRun.of_hash hfetch hu5 hvalid hq
  -- Block 2: instructions 23..24 jump absolutely to 0x1c48
  have hsub_post : CodeAt im 0x66f0#64 postCode := by
    have h := CodeAt.sub hc 23 2 (by decide)
    rw [add_8_eq.2.2.2.2.1] at h
    exact h
  have htop : (openFts (PairedVerify.old gd) q g es).top = (q.1.val, q.2.val) := rfl
  rw [askFts, htop]
  have hbind := hhash.bind (m₂ := 2)
    (P₂ := fun _ _ _ t y c₂ =>
      t.pc = 0x1c48#64 ∧ y = some (openFts (PairedVerify.old gd) q g es, ds) ∧ c₂ = ⟨2, 2, 0, 0⟩ ∧
      MemEqOutside [(0x1040, 0x1060)] u t)
    (fun v ans _ hv _ => by
      obtain ⟨rfl, _⟩ := hv
      have hvpc : (writeHash u ans).pc = 0x66f0#64 := by
        rw [writeHash_pc, hupc, add_8_eq.2.2.2.2.2]
      have hpost : Steps im (writeHash u ans) 2 2 (postBlock.res.toState (writeHash u ans)) :=
        symRun_sound postBlock hsub_post (writeHash u ans) hvpc
          (by simp only [Result.obligs, postBlock.res, Oblig.all])
      have hm_post : ∀ a, (postBlock.res.toState (writeHash u ans)).getMem a =
          (writeHash u ans).getMem a :=
        SymState.memEq_of_nil postMemNil (writeHash u ans) _
      refine (SimRun.of_steps_val (some (openFts (PairedVerify.old gd) q g es, ds)) hpost).conseq le_rfl ?_
      rintro t y c₂ ⟨rfl, rfl, rfl⟩ _
      refine ⟨post_pc _, rfl, rfl, fun a ha => ?_⟩
      have out := ha _ (List.mem_cons_self ..)
      rw [hm_post a]
      apply writeHash_getMem_ne <;> rw [hu12] <;> rintro rfl <;> revert out <;> decide)
  refine (SimRun.steps_then hpre hbind).conseq (by decide) ?_
  rintro t y c ⟨c', ⟨v, ans, c₁, c₂, ⟨_, rfl⟩, _, ⟨htpc, hy, rfl, hm_hi⟩, _, rfl⟩, _, rfl⟩ _
  refine ⟨by simp only [ExecCost.add, wireHWots, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]; omega,
    htpc, hy, fun a ha => ?_⟩
  have hlo : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) (List.mem_cons_self ..)
  have h1 : t.getMem a = u.getMem a := hm_hi a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)
  have h2 : u.getMem a = s.getMem a := hm_pre a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)
  exact h1.trans h2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end

section
-- 2026-12-18, Kasimir. Paired rank dispatch and memory frames adapted from PR 1008, 95b69c39d6fd.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! # Guard and edge node ranges for `signRounds`

Every execution of `signRounds` produces a guard node below `STEP1_RADIX`
(`InStep1`) and edge nodes below `CHAIN_RADIX` (`InChain`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

open PairedVerify (Item signRounds)

namespace RvsRange

private theorem pathInv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    PathInv Q (pure a) := h

private theorem zero_chain : InChain 0 := by decide

private theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x :=
  lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))

private theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide)
  unfold InChain chainNodeOf CHAIN_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega

private theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_1 > 0 by decide)
  unfold InStep1 step1NodeOf STEP1_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega

private theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)

private theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed
  split
  · exact inStep1_step1NodeOf a
  · exact chain_step1 (inChain_chainNodeOf a)

private theorem ftsChain_step1 (pos r ow d idx : Nat) :
    ∀ n st nd, InStep1 nd → PathInv InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => h
  | n + 1, st, _, _ =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)

private theorem ftsChain_in (pos r ow d idx : Nat) :
    ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) →
      PathInv InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => h rfl
  | n + 1, st, _, _, h2 =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_in pos r ow d idx n (st + 1) _
          (fun hn => by
            unfold ftsRed
            rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]
            exact inChain_chainNodeOf a)
          (fun h => by have := h2 h; omega)

private theorem ftsSave_in (U pos r ow d idx e : Nat) (nd : Node) (h : InChain nd)
    (hd : ¬(r = 14 ∧ d = 2)) :
    PathInv (fun x => InChain x.1 ∧ InChain x.2) (ftsChainSaveM U pos r ow d idx e nd) :=
  PathInv.bind (ftsChain_in pos r ow d idx _ 0 nd (fun _ => h) (fun h' => absurd h' hd))
    fun _ hm =>
      PathInv.bind (ftsChain_in pos r ow d idx _ _ _ (fun _ => hm) (fun h' => absurd h' hd))
        fun _ hf => ⟨hf, hm⟩

private theorem ftsGuard_in (U pos ow idx e : Nat) (nd : Node) (h : InStep1 nd) :
    PathInv (fun x => InChain x.1 ∧ InStep1 x.2) (ftsChainSaveM U pos 14 ow 2 idx e nd) := by
  have hc : CodeW.capAt U ow 14 2 = 17 := rfl
  unfold ftsChainSaveM
  rw [hc]
  by_cases he : e = 0
  · subst he
    exact PathInv.bind
      (ftsChain_in pos 14 ow 2 idx 17 0 nd (fun h => absurd h (by decide)) (fun _ => by decide))
      fun _ hm =>
        PathInv.bind
          (ftsChain_in pos 14 ow 2 idx 0 17 _ (fun _ => hm) (fun _ => by decide))
          fun _ hf => ⟨hf, chain_step1 hm⟩
  · exact PathInv.bind (ftsChain_step1 pos 14 ow 2 idx (17 - e) 0 nd h) fun _ hm =>
      PathInv.bind
        (ftsChain_in pos 14 ow 2 idx e (17 - e) _ (fun h => absurd h he) (fun _ => by omega))
        fun _ hf => ⟨hf, hm⟩

private theorem ftsGroup_in (U pos r g : Nat) (tp : Node × Node) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x) (ftsGroupM U pos r g tp) := by
  unfold ftsGroupM
  split
  · refine PathInv.bind (Out.all _) fun _ _ x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact inChain_smValue _ j
  · exact Range.each _ InChain
      (fun _ => by
        rw [map_eq_bind_pure_comp]
        exact PathInv.bind (Out.all _) fun a _ => inChain_chainNodeOf a) 8 0

private theorem ftsMergeRow_in (pos U r : Nat) (tops : List (Node × Node)) :
    PathInv (fun mg => ∀ g ∈ mg, ∀ x ∈ g, InChain x) (ftsMergeRowM pos U r tops) :=
  Range.each _ _ (fun g => ftsGroup_in U pos r g _) _ 0

private theorem seedRow_in (n : Nat) (ds : List Nat) : ∀ x ∈ seedRow n ds, InStep1 x := by
  induction n generalizing ds with
  | zero => simp [seedRow]
  | succ n ih =>
    cases n with
    | zero => simpa [seedRow] using seed_in (BitVec.ofNat 128 (ds.headD 0))
    | succ n =>
      rw [seedRow]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seed_in _
      · exact ih _ x hx

private theorem rowProgram (n : Nat) (a : OracleComp HashSpec (List (BitVec 256))) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (a >>= fun xs => pure (seedRow n (seedDiffs xs))) :=
  PathInv.bind (Out.all a) fun xs _ => pathInv_pure (seedRow_in n (seedDiffs xs))

private theorem ftsSeeds_in (seed : BitVec 128) (pos r : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (if r = 14 then ftsSeedsM seed pos else pure []) := by
  split
  · exact rowProgram 2048 _
  · exact pathInv_pure (fun _ h => nomatch h)

private theorem ftsLeaves_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r ow : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (e : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x.1 ∧ InStep1 x.2)
      (ftsLeavesM U seeds pos r ow tops mg e) := by
  unfold ftsLeavesM
  split
  · exact Range.each _ _
      (fun x => ftsGuard_in U pos ow x e _ (Range.getD (chain_step1 zero_chain) hs _)) 4 0
  split
  · refine pathInv_pure fun x hx => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨Range.getD zero_chain ?_ _, chain_step1 zero_chain⟩
    exact Range.getD (d := []) (P := fun g => ∀ y ∈ g, InChain y) (fun _ h => nomatch h) hm _
  · exact Range.each _ _
      (fun _ => PathInv.bind (Out.all _) fun a _ =>
        pathInv_pure ⟨inChain_chainNodeOf a, chain_step1 zero_chain⟩) _ 0

private theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) :
    PathInv InChain (ftsNodeM pos r ow d idx 0 a b) :=
  PathInv.bind (Out.all _) fun v _ => inChain_chainNodeOf v

private theorem ftsClimb_in (U pos r ow lf : Nat) (ds : List Nat) :
    ∀ d cur, (∀ x ∈ cur, InChain x) → (r = 14 → d ≤ 2) →
      PathInv (fun o => ∀ x ∈ o.2, InChain x) (ftsClimbM U pos r ow lf ds d cur)
  | 0, _, _, _ => fun _ h => nomatch h
  | d + 1, cur, h, hd => by
    rw [ftsClimbM]
    refine PathInv.bind
      (Range.each _ _ (fun j =>
        ftsSave_in U pos r ow d j _ (cur.getD j 0) (Range.getD zero_chain h j)
          (fun h' => by have := hd h'.1; omega)) _ 0)
      fun ch hch => ?_
    have ed : InChain (ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2 :=
      (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InChain p.2)
        ⟨zero_chain, zero_chain⟩ hch _).2
    split
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ed
    · refine PathInv.bind (Range.each _ _ (fun _ => ftsNode_in pos r ow d _ _ _) _ 0)
        fun nxt hn =>
          PathInv.bind (ftsClimb_in U pos r ow lf ds d nxt hn (by omega)) fun o ho x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact ho x hx
      · rw [List.mem_singleton.mp hx]
        exact ed

private theorem ftsOwner_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (lf : Nat) (ds : List Nat) (ow : Nat) :
    PathInv OwnerOK (ftsOwnerM U seeds pos r tops mg lf ds ow) := by
  unfold ftsOwnerM
  refine PathInv.bind (ftsLeaves_in U seeds hs pos r ow tops mg hm (ds.getD 2 0)) fun lv hlv => ?_
  refine PathInv.bind
    (ftsClimb_in U pos r ow lf ds (roundL r) (lv.map Prod.fst)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hlv y hy).1)
      (by rintro rfl; decide))
    fun _ ho => ?_
  refine ⟨?_, ho⟩
  exact (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InStep1 p.2)
    ⟨zero_chain, chain_step1 zero_chain⟩ hlv lf).2

private theorem pathInv_ite_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {c : Prop}
    [Decidable c] {a b : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : PathInv P (if c then a else b)) (hf : ∀ x, P x → PathInv Q (f x)) :
    PathInv Q (if c then a >>= f else b >>= f) := by
  split_ifs at * <;> exact PathInv.bind h hf

private theorem ftsRounds_in (seed : BitVec 128) (gd : Item) :
    ∀ n tops, PathInv OwnerOK (signRounds seed gd n tops)
  | 0, _ => ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩
  | r + 1, tops => by
    rw [signRounds]
    refine pathInv_ite_bind (ftsSeeds_in seed gd.pos.nat r) fun seeds hs => ?_
    refine PathInv.bind (ftsMergeRow_in gd.pos.nat gd.pos.U r tops) fun mg hm => ?_
    refine PathInv.bind
      (Range.each _ OwnerOK (fun ow =>
        ftsOwner_in gd.pos.U seeds hs gd.pos.nat r tops mg hm (gd.ch.leaf r) _ ow) _ 0)
      fun os hos => ?_
    have ho : OwnerOK (os.getD (gd.owner r) ([], 0, [])) :=
      Range.getD (d := ([], 0, [])) ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩ hos _
    refine PathInv.bind (ftsRounds_in seed gd r (os.flatMap Prod.fst)) fun t ht => ?_
    refine ⟨?_, ?_⟩
    · dsimp only
      split
      · exact ho.1
      · exact ht.1
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ht.2 z hz
      · exact ho.2 z hz

end RvsRange

attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM signRounds ftsMergeRowM

theorem owner_range : OwnerRange := by
  intro seed gd
  exact RvsRange.ftsRounds_in seed gd ROUNDS []

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end

section
-- Modified 2026-12-18 by Kasimir. Paired digest, rank loop and accepted HT0 words.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! # Path, chain and nonce bounds for F and HT openings (`RvsBounds.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

namespace RvsBounds

private def wayR : Tr → List Bool → Option Nat
  | .tip r, [] => some r
  | .join _ _ a b, x :: xs => wayR (if x then b else a) xs
  | _, _ => none

private theorem route_len (n i : Nat) : (route n i).length = n := by
  simp [route]

private theorem route_succ (n i : Nat) :
    route (n + 1) i = i.testBit n :: route n i := by
  simp [route, List.range_succ]

private theorem div_pow_step (x k : Nat) :
    (if x.testBit k then 2 * (x / 2 ^ (k + 1)) + 1 else 2 * (x / 2 ^ (k + 1))) = x / 2 ^ k := by
  have h1 : x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h1, h2]
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

private theorem way_deep {t : Nat} (ht : t ≠ 4) (nd x : Nat) (hx : x < nd) :
    ∀ m d, wayR (shape t nd m d (x / 2 ^ m)) (route m x) = some (mNonce t)
  | 0, d => by
    simp [shape, ht, route, wayR]
  | m + 1, d => by
    have hcond : ¬ (t ≠ 4 ∧ m = 0 ∧ nd ≤ 2 * (x / 2 ^ (m + 1))) := by
      rintro ⟨_, rfl, hle⟩
      change nd ≤ 2 * (x / 2) at hle
      omega
    rw [shape, if_neg hcond, route_succ, wayR]
    have step := div_pow_step x m
    cases hb : x.testBit m <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at step ⊢
    · rw [step]; exact way_deep ht nd x hx m (d + 1)
    · rw [step]; exact way_deep ht nd x hx m (d + 1)

private theorem way_shallow {t : Nat} (ht : t ≠ 4) (nd x : Nat) (hx : nd ≤ 2 * x) :
    ∀ k d, wayR (shape t nd (k + 1) d (x / 2 ^ k)) (route k x) = some (mNonce t)
  | 0, d => by
    simp [shape, ht, hx, route, wayR]
  | k + 1, d => by
    have hcond : ¬ (t ≠ 4 ∧ k + 1 = 0 ∧ nd ≤ 2 * (x / 2 ^ (k + 1))) := by omega
    rw [shape, if_neg hcond, route_succ, wayR]
    have step := div_pow_step x k
    cases hb : x.testBit k <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at step ⊢
    · rw [step]; exact way_shallow ht nd x hx k (d + 1)
    · rw [step]; exact way_shallow ht nd x hx k (d + 1)

private theorem way_ht {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    wayR (htShape l) (leafRoute l lf) = some (mNonce l) := by
  have ht : l ≠ 4 := by omega
  have hfull := tree_full l hl
  have hH : 1 ≤ htHeight l := by interval_cases l <;> decide
  have hD : htDeep l ≤ 2 ^ htHeight l := by interval_cases l <;> decide
  unfold htShape leafRoute pathLen shallow leafIdx
  by_cases hs : htDeep l ≤ lf
  · rw [if_pos hs, if_pos hs]
    have h2 : htDeep l ≤ 2 * (htDeep l / 2 + (lf - htDeep l)) := by omega
    have hlt : htDeep l / 2 + (lf - htDeep l) < 2 ^ (htHeight l - 1) := by omega
    have hdiv : (htDeep l / 2 + (lf - htDeep l)) / 2 ^ (htHeight l - 1) = 0 :=
      Nat.div_eq_of_lt hlt
    have heq : (htHeight l - 1) + 1 = htHeight l := by omega
    have hw := way_shallow ht (htDeep l) (htDeep l / 2 + (lf - htDeep l)) h2 (htHeight l - 1) 0
    rwa [heq, hdiv] at hw
  · rw [if_neg hs, if_neg hs, Nat.sub_zero]
    have hlt : lf < 2 ^ htHeight l := by omega
    have hdiv : lf / 2 ^ htHeight l = 0 := Nat.div_eq_of_lt hlt
    have hw := way_deep ht (htDeep l) lf (by omega) (htHeight l) 0
    rwa [hdiv] at hw

private theorem fit_val {t : Tr} {x : VT} (h : Fit t x) : InMerkle x.val := by
  cases t <;> cases x <;> first | exact h.1 | exact h.elim

private theorem path_fit : ∀ (bs : List Bool) (t : Tr) (x : VT) (R : Nat),
    Fit t x → wayR t bs = some R →
    (x.path bs).1.length = bs.length ∧ (∀ y ∈ (x.path bs).1, InMerkle y) ∧ (x.path bs).2 < R
  | [], .tip r, .low v n _, R, h, hw => by
    cases hw; exact ⟨rfl, (fun _ hm => nomatch hm), h.2⟩
  | [], .join _ _ _ _, _, _, _, hw => by cases hw
  | _ :: _, .tip _, _, _, _, hw => by cases hw
  | _, .tip _, .up _ _ _ _, _, h, _ => h.elim
  | _, .join _ _ _ _, .low _ _ _, _, h, _ => h.elim
  | b :: bs, .join _ _ t1 t2, .up v x y _, R, h, hw => by
    cases b
    · have ih := path_fit bs t1 x R h.2.1 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact fit_val h.2.2
    · have ih := path_fit bs t2 y R h.2.2 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact fit_val h.2.1

private theorem open_fit {t : Tr} {p : VT × VT} {bs : List Bool} {R : Nat}
    (h : FitPair t p) (hw : wayR t bs = some R) :
    (openPair p bs).1.length = bs.length ∧
      (∀ y ∈ (openPair p bs).1, InMerkle y) ∧ (openPair p bs).2 < R := by
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 =>
    cases bs with
    | nil => cases hw
    | cons x xs =>
      exact path_fit (x :: xs) (.join b n t1 t2) (.up 0 p.1 p.2 0) R ⟨by decide, h.1, h.2⟩ hw

private theorem auth_fit {l : Nat} (p : HTPos) (hl : l < 4) {q : VT × VT}
    (hq : FitPair (htShape l) q) :
    (authPath l (p.leafAt l) q).1.length = pathLen l (p.leafAt l) ∧
    (∀ x ∈ (authPath l (p.leafAt l) q).1, InMerkle x) ∧
    (authPath l (p.leafAt l) q).2 < mNonce l := by
  have hlf : p.leafAt l < htN l := by
    interval_cases l
    · exact p.lf0.isLt
    · exact p.lf1.isLt
    · exact p.lf2.isLt
    · exact p.lf3.isLt
  have h := open_fit hq (way_ht hl hlf)
  exact ⟨h.1.trans (route_len _ _), h.2.1, h.2.2⟩

private theorem fWay (nd : Nat) : ∀ (u d i : Nat) (bs : List Bool), bs.length = u + 3 →
    wayR (shape 4 nd u d i) bs = some (mNonce 4)
  | 0, d, i, bs, h => by
    rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at h
    · simp at h
    · simp at h
    · simp only [shape, ite_true, ownerShape, wayR]
      cases a <;> cases b <;> cases c <;> rfl
    · simp at h
  | _ + 1, _, _, [], h => by simp at h
  | u + 1, d, i, a :: bs, h => by
    simp only [shape, ne_eq, not_true_eq_false, false_and, if_false, wayR]
    cases a <;> exact fWay nd u _ _ bs (by simp at h; omega)

private def Value (k : Nat) (v m : Node) : Prop :=
  if k < 3 then InChain m else InMerkle v

private theorem value_of_ffit {k : Nat} {t : Tr} {x : VT} (h : FFit k t x) :
    Value k x.val x.mid := by
  cases k with
  | zero =>
    cases t <;> cases x <;> first | exact h.elim | exact h.2.2
  | succ k =>
    cases t <;> cases x <;> try exact h.elim
    cases k with
    | zero => exact h.1.2
    | succ k =>
      cases k with
      | zero => exact h.1.2
      | succ k => exact h.1

private structure RouteOk (n : Nat) (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : o.2 < mNonce 4
  len : o.1.length = n
  saved : ms.length = n
  vals : ∀ k < n, Value k (o.1.getD k 0) (ms.getD k 0)

private theorem RouteOk.snoc {n : Nat} {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : RouteOk n o ms) (hz : Value n z m) :
    RouteOk (n + 1) (o.1 ++ [z], o.2) (ms ++ [m]) := by
  refine ⟨h.nonce, by simp [h.len], by simp [h.saved], fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length = n) :
      (xs ++ [a]).getD k 0 = if k < n then xs.getD k 0 else a := by
    by_cases h' : k < n
    · rw [if_pos h', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
    · rw [if_neg h', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show k - xs.length = 0 by omega]; rfl
  dsimp only
  rw [push _ _ h.len, push _ _ h.saved]
  split
  · exact h.vals k (by omega)
  · obtain rfl : k = n := by omega
    exact hz

private theorem routeOk : ∀ {k : Nat} {t : Tr} {x : VT} {bs : List Bool}, FFit k t x →
    wayR t bs = some (mNonce 4) → RouteOk k (x.path bs) (x.openings bs)
  | 0, .tip _, .low .., [], h, w => by
    rw [wayR] at w; cases w; exact ⟨h.2.1, rfl, rfl, by simp⟩
  | 0, .tip _, .low .., _ :: _, _, w => by cases w
  | 0, .join .., _, _, h, _ => h.elim
  | 0, .tip _, .up .., _, h, _ => h.elim
  | _ + 1, .tip _, _, _, h, _ => h.elim
  | _ + 1, .join .., .low .., _, h, _ => h.elim
  | _ + 1, .join .., .up .., [], _, w => by cases w
  | k + 1, .join .., .up .., b :: bs, h, w => by
    cases b
    · exact (routeOk h.2.1 (bs := bs) w).snoc (value_of_ffit h.2.2)
    · exact (routeOk h.2.2 (bs := bs) w).snoc (value_of_ffit h.2.1)

private def savedPath (q : VT × VT) : List Bool → List Node
  | [] => []
  | b :: bs => (if b then q.2 else q.1).openings bs

private theorem pairRoute {n : Nat} {t : Tr} {q : VT × VT} {bs : List Bool}
    (h : Guard.FitsPair (n + 2) t q) (w : wayR t bs = some (mNonce 4)) :
    ∃ m, RouteOk (n + 3) (openPair q bs) (savedPath q bs ++ [m]) := by
  cases t with
  | tip => exact h.elim
  | join b m l r =>
    cases bs with
    | nil => cases w
    | cons a bs =>
      have good : FFit (n + 3) (.join b m l r) (.up 0 q.1 q.2 0) :=
        ⟨by simp; decide, h.1, h.2⟩
      exact ⟨(if a then q.1 else q.2).mid, routeOk good (bs := a :: bs) w⟩

end RvsBounds

theorem opening_bounds : OpeningBounds := by
  intro gd o q top w2 w1 w0 a2 a1 a0 ds hOwn hEdsLen hFts hCache
    hFit3 hFit2 hFit1 hFit0 hVal2 hVal1 hVal0
  let bs := route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2)
  have hbsLen : bs.length = gd.pos.uLog + 3 := by
    simp [bs, RvsBounds.route_len]
  have hu : 4 ≤ gd.pos.uLog := by
    have := FtsSignP.uLog_mem gd.pos
    omega
  obtain ⟨m, hok⟩ := RvsBounds.pairRoute hFts (RvsBounds.fWay (2 ^ gd.pos.uLog) _ 0 0 bs hbsLen)
  have hsaved : ∀ k < 3, InChain ((RvsBounds.savedPath q bs).getD k 0) := by
    intro k hk
    have hval := hok.vals k (by omega)
    have hlen := hok.saved
    rw [List.length_append, List.length_singleton] at hlen
    rw [RvsBounds.Value, if_pos hk, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)] at hval
    exact hval
  have hEdgesEq : (openFts (PairedVerify.old gd) q o.2.1 o.2.2).edges =
      [(RvsBounds.savedPath q bs).getD 2 0, (RvsBounds.savedPath q bs).getD 1 0,
       (RvsBounds.savedPath q bs).getD 0 0] ++ o.2.2 := by
    unfold openFts; unfold bs; dsimp only [PairedVerify.old,GoodDigest.owner,PairedVerify.Item.owner]
    cases route gd.pos.uLog (CodeW.owner gd.pos.U gd.ch 0) ++ route 3 (gd.ch.leaf 0 / 2) <;> rfl
  have hAuth0 := RvsBounds.auth_fit gd.pos (by decide : 0 < 4) hFit0
  have hAuth1 := RvsBounds.auth_fit gd.pos (by decide : 1 < 4) hFit1
  have hAuth2 := RvsBounds.auth_fit gd.pos (by decide : 2 < 4) hFit2
  have hAuth3 := RvsBounds.auth_fit gd.pos (by decide : 3 < 4) hFit3
  refine ⟨hOwn.1, ?_, ?_, hok.nonce, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hEdgesEq]; simp [hEdsLen], ?_⟩
    rw [hEdgesEq]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x ((rfl | rfl | rfl) | hx)
    · exact hsaved 2 (by decide)
    · exact hsaved 1 (by decide)
    · exact hsaved 0 (by decide)
    · exact hOwn.2 x hx
  · refine ⟨?_, ?_⟩
    · change ((openPair q bs).1.drop 3).length = gd.pos.uLog
      rw [List.length_drop, hok.len]; omega
    · intro x hx
      change x ∈ (openPair q bs).1.drop 3 at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.length_drop, hok.len] at hj
      have hval := hok.vals (3 + j) (by omega)
      rw [RvsBounds.Value, if_neg (by omega)] at hval
      simpa only [List.getD_eq_getElem?_getD, List.getElem_drop,
        List.getElem?_eq_getElem (by rw [hok.len]; omega : 3 + j < (openPair q bs).1.length),
        Option.getD_some] using hval
  · intro l hl
    interval_cases l
    · exact hAuth0.1
    · exact hAuth1.1
    · exact hAuth2.1
    · exact hAuth3.1
  · intro l hl
    interval_cases l
    · exact hAuth0.2.1
    · exact hAuth1.2.1
    · exact hAuth2.2.1
    · exact hAuth3.2.1
  · intro l hl
    interval_cases l
    · exact Range.opened gd.pos 0 w0 a0 ds hVal0
    · exact Range.opened gd.pos 1 w1 a1 w0.word hVal1
    · exact Range.opened gd.pos 2 w2 a2 w1.word hVal2
    · simp only [layers, topLayer, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, Range.Opened,
        List.length_map, List.length_range, List.forall_mem_map, true_and]
      exact fun c _ => hCache _ c _
  · intro l hl
    interval_cases l <;> rfl
  · intro l hl
    interval_cases l
    · exact hAuth0.2.2
    · exact hAuth1.2.2
    · exact hAuth2.2.2
    · exact hAuth3.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end

section
-- Modified 2026-12-18 by Kasimir. Paired digest, rank loop and accepted HT0 words.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-!
# Signature field assembly (`RvsFields.lean`)

Assembles `Encodable (mkSig r gd.pos f os)`, the Merkle range bound on
`sentNodes f os`, and `PackMem s (mkSig r gd.pos f os) (sentNodes f os)`
from `Limits`, `FtsInMem`, `LayerInMem`, salt, and top-carry facts.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

private theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node}
    (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

private theorem block_getD {α : Type} (z : α) (E : List α) (c : Nat → List α)
    (off len : Nat → Nat) (h0 : E.length = off 0)
    (hs : ∀ l < 4, off (l + 1) = off l + len l) (hc : ∀ l < 4, (c l).length = len l)
    {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3).getD (off l + j) z = (c l).getD j z := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have right {A B : List α} {n j : Nat} (hA : A.length = n) :
      (A ++ B).getD (n + j) z = B.getD j z := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, right h0,
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.append_assoc,
      right (n := off 1) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc,
      right (n := off 2) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [right (n := off 3) (by simp only [List.length_append]; omega)]

private def blk (os : Nat → LayerOut) (l : Nat) : List Node :=
  if l = 3 then ((os 3).path.drop 1).dropLast else (os l).path.drop 1

private theorem sent_eq (f : FtsOut) (os : Nat → LayerOut) :
    sentNodes f os = f.path ++ blk os 0 ++ blk os 1 ++ blk os 2 ++ blk os 3 := rfl

private theorem laySlot_four (p : HTPos) : laySlot p 4 = N_MERKLE := by
  rw [← Bind2.slotBits_length p]
  simp only [slotBits, List.length_append, List.length_map, List.length_range, List.length_flatMap,
    laySlot, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem blk_len {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) : (blk os l).length = layLen gd.pos l := by
  have e := lim.lengths l hl
  unfold blk layLen
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]
  · rw [List.length_drop, e]; omega

private theorem blk_getD {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (blk os l).getD j 0 = (os l).path.getD (j + 1) 0 := by
  have e := blk_len lim hl
  have e2 : (blk os l).getD j 0 = ((os l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]
  simp [List.getD_eq_getElem?_getD]

private theorem sent_lay {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (sentNodes f os).getD (laySlot gd.pos l + j) 0 = (os l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk os) (laySlot gd.pos) (layLen gd.pos) lim.path.1
    (fun _ _ => rfl) (fun l hl => blk_len lim hl) hl hj, blk_getD lim hl hj]

private theorem sent_fts {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {j : Nat} (hj : j < gd.pos.uLog) :
    (sentNodes f os).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.path.1]; exact hj)

private theorem sig_edge {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {i : Nat} (hi : i < 46) :
    (mkSig r gd.pos f os).chainLike (1 + i) = f.edges.getD i 0 := by
  have hn : i < N_CHAINS := hi.trans (by decide)
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.edges.1]; exact hi)

private theorem sig_chain {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) :
    (mkSig r gd.pos f os).chainLike (1 + htChainOff l + c) = (os l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have e := block_getD 0 f.edges (fun l => (os l).chains) htChainOff htL lim.edges.1
    (fun _ _ => rfl) (fun l hl => (lim.chains l hl).1) hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

private theorem sent_in {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) : ∀ x ∈ sentNodes f os, InMerkle x := by
  intro x hx
  have hb : ∀ l < 4, ∀ x ∈ blk os l, InMerkle x := fun l hl x hx => by
    unfold blk at hx
    split_ifs at hx with h3
    · exact lim.values 3 (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    · exact lim.values l hl x (List.mem_of_mem_drop hx)
  rw [sent_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  exacts [lim.path.2 x hx, hb 0 (by decide) x hx, hb 1 (by decide) x hx,
    hb 2 (by decide) x hx, hb 3 (by decide) x hx]

private theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle x) :
    (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ AUTH0_LO := by
  have h : ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ AUTH0_LO) := by
    intro l hl; interval_cases l <;> decide
  unfold auth0Strip
  dsimp only
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))

private theorem sig_encodable {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    (lim : Limits gd f os) (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f os) := by
  have hT : InMerkle ((os 3).path.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
    exact getD_in (by decide) (lim.values 3 (by decide)) _
  refine ⟨fun l => ?_, fun t => ?_, authTopStripR5_rem hT, fun l => ?_, lim.guard, fun i => ?_,
    fun j => ?_, hr⟩
  · change (os l.val).ctr < htMaxCtr l.val
    rw [lim.ctr l.val l.isLt]
    exact Nat.one_pos
  · change (if t.val < 4 then (os t.val).nonce else f.nonce) < mNonce t.val
    split_ifs with ht
    · exact lim.nonces t.val ht
    · rw [show t.val = 4 by omega]; exact lim.nonce
  · exact auth0_rem l.isLt (getD_in (by decide) (lim.values l.val l.isLt) 0)
  · refine getD_in (by decide : InChain 0) (fun x hx => ?_) _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [lim.edges.2 x hx, (lim.chains 0 (by decide)).2 x hx, (lim.chains 1 (by decide)).2 x hx,
      (lim.chains 2 (by decide)).2 x hx, (lim.chains 3 (by decide)).2 x hx]
  · exact Bind2.highOf_lt gd.pos (sentNodes f os) j (getD_in (by decide) (sent_in lim) _)

private theorem chain_cases {i : Nat} (hi : i < 132) :
    i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by
  by_cases h0 : i < 46
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : i < 67
  · exact ⟨0, by decide, i - 46, by change _ < 21; omega, by change i = 46 + _; omega⟩
  by_cases h2 : i < 89
  · exact ⟨1, by decide, i - 67, by change _ < 22; omega, by change i = 67 + _; omega⟩
  by_cases h3 : i < 110
  · exact ⟨2, by decide, i - 89, by change _ < 21; omega, by change i = 89 + _; omega⟩
  · exact ⟨3, by decide, i - 110, by change _ < 22; omega, by change i = 110 + _; omega⟩

private theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) :
    j < p.uLog ∨ ∃ l < 4, ∃ i < layLen p l, j = laySlot p l + i := by
  have h4 : laySlot p 4 = 36 := laySlot_four p
  by_cases h0 : j < laySlot p 0
  · exact Or.inl h0
  refine Or.inr ?_
  simp only [laySlot] at h4 h0
  by_cases h1 : j < laySlot p 1
  · exact ⟨0, by decide, j - laySlot p 0, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h2 : j < laySlot p 2
  · exact ⟨1, by decide, j - laySlot p 1, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h3 : j < laySlot p 3
  · exact ⟨2, by decide, j - laySlot p 2, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  · exact ⟨3, by decide, j - laySlot p 3, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩

private theorem sig_packMem {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    {s : MachineState} (lim : Limits gd f os) (hf : FtsInMem s (PairedVerify.old gd) f)
    (hl : ∀ l < 4, LayerInMem s gd.pos l (os l))
    (hr0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (hr1 : s.getMem (ADDR_R97 + 8) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (htop : W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1) :
    PackMem s (mkSig r gd.pos f os) (sentNodes f os) where
  r0 := hr0
  r1 := hr1
  ctr l h := by rw [dif_pos h]; exact (hl l h).ctr
  top := htop
  carried l h := by unfold ParsedSig.carried; rw [dif_pos h]; exact (hl l h).rem
  chains i hi := by
    cases i with
    | zero => exact hf.guard
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases (by omega : i < 132) with h | ⟨l, hl', c, hc, h⟩
      · rw [sig_edge r lim h]; exact hf.edges i h
      · rw [h, ← Nat.add_assoc, sig_chain r lim hl' hc]; exact (hl l hl').chains c hc
  nonce t ht := by
    have e : (mkSig r gd.pos f os).non t = if t < 4 then (os t).nonce else f.nonce := by
      unfold ParsedSig.non; rw [dif_pos ht]; rfl
    rw [e]; split_ifs with h
    · exact (hl t h).nonce
    · rw [show t = 4 by omega]; exact hf.nonce
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩
    · rw [sent_fts lim h]; exact hf.path j h
    · rw [h, sent_lay lim hl' hi]; exact (hl l hl').path i (by unfold layLen at hi; omega)

theorem fields : FieldsSpec := fun lim hr hf hl hr0 hr1 htop =>
  ⟨sig_encodable lim hr, sent_in lim, sig_packMem lim hf hl hr0 hr1 htop⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end

section
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Pack from position flags directly after the paired signer.
-- Modified 2026-12-17. Count 1743 code words and 368 data bytes for the key generator from nakpolatpublic-creator PR 1013.
-- Modified 2026-12-17. The fold from yukonautominer PR 1012 saves 70 words. The verifier now has 2256 code words and 1296 data bytes.
-- Modified 2026-12-17. Count the 2326 instruction words and 1296 data bytes of the verifier with generated fold tables.
-- Modified 2026-12-17. Place the PR 1008 fold generator in the conversion gap at 0x156c and remove 28 appended words.
-- Modified 2026-12-17. Reuse the unpacker's memory limit for the stack base in the PR 998 key generator from Sikloon-btc PR 1008.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): signer 29,440 bytes (cycle bound 62,813,203,362), total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): signer 29,952 bytes (cycle bound 62,813,212,367), total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): verifier 11,104 bytes, total 49,509 bytes.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generator 1,752 words + 373 bytes (PR 998); total 50,821 bytes.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Share keygen loops and relocate the subsequent code. Based on the observation in Sikloon-btc PR 991.
-- Modified 2026-12-16. Share the keygen setup constant and reuse zero bytes in the unpacking region.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier is 122 words shorter (17,784 bytes); total 63,225 bytes.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier is 210 words shorter (18,272 bytes); total 63,713 bytes.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier is 250 words shorter (19,112 bytes); total 64,553 bytes.
-- Modified 2026-12-16 (Yukon, group loop): the verifier is 580 words shorter (20,112 bytes); total 65,553 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
-- Modified 2026-12-16 (Yukon, packed data): sizes and the signer cycle bound for the packed key-generator and signer data segments.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.

/-! Composition for the scheduled signer. The three program proofs share
one image family. The sign branch needs proofs for each linked helper. -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
open ShrincsGolf OracleComp OracleSpec
set_option maxRecDepth 8000

variable (b : Blocks)

open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)

/-- The two query lists agree in order, including repeated calls on a win
and every rejected offer. This follows before any cost comparison. -/
private theorem trace_eq {β : Type} {R : Riscv.Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Riscv.Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) : asked h exec = asked h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: asked h (f (h q)) = q :: asked h (g (h q))
    rw [ih (h q)]

theorem sign_trace (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    asked h ((Top.sub69 layout69 (S54Kg.images69' b.parts.image)).run .sign input) =
      asked h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2) := by
  obtain ⟨sk,msg⟩ := input
  unfold Submission.run
  rw [asked_bind,asked_pure,List.append_nil]
  exact trace_eq (b.simulation proof (imgs := S54Kg.images69' b.parts.image) rfl sk msg) h

/-- All exits, including rejection 26 and exhaustion, execute HALT. A
failure in the ideal program returns status one on the real machine. -/
theorem sign_halt (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    let imgs := S54Kg.images69' b.parts.image
    let e := evalWithAnswerFn h (Riscv.execute (imgs .sign) CYCLE_LIMIT
      (initialState (Top.sub69 layout69 imgs) .sign input))
    let out := evalWithAnswerFn h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2)
    Loop.Done (imgs .sign) e.state out ∧ e.exit = (if out.isSome then .success else .failure) := by
  obtain ⟨sk,msg⟩ := input
  exact ((b.simulation proof (imgs := S54Kg.images69' b.parts.image) rfl sk msg).eval h).2

theorem sign_byteSize : (S54Kg.images69' b.parts.image .sign).byteSize = 31496 :=
  b.size

theorem sign_cycles (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h
      ((Top.sub69 layout69 (S54Kg.images69' b.parts.image)).run .sign input)).cycles ≤ 63449124466 :=
  (b.simulation proof (imgs := S54Kg.images69' b.parts.image) rfl).cycles_le h input

theorem admission : (Top.sub69 layout69 (S54Kg.images69' b.parts.image)).Admission := by
  refine ⟨show Red.Sizes69.Valid by decide, ?_⟩
  intro pr
  cases pr with
  | keygen => exact S54Kg.keygen_valid'
  | sign =>
    have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
    have cap := (b.parts.valid fit).1
    change b.parts.image.Valid Red.Sizes69 layout69
    refine ⟨cap,?_,by decide⟩
    intro buf mem
    simp only [ShrincsGolf.Riscv.layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rw [b.parts.image_base fit] <;> decide
  | verify => exact Survive.verify_valid

theorem sign_all (proof : b.Proofs) : Signer.PairedSignerOk (S54Kg.images69' b.parts.image) :=
  b.sign_ok proof rfl

/-- Staged program contracts. The paired signer is compared against its full
message loop. Key generation and verifier keep their independent specifications. -/
def StagedOk (imgs : Program → Riscv.Image) : Program → Prop
  | .keygen => Top.ProgOkP layout69 imgs .keygen
  | .sign => Signer.PairedSignerOk imgs
  | .verify => Survive.PairedVerifierOk imgs

theorem programs_ok (proof : b.Proofs) : ∀ pr, StagedOk (S54Kg.images69' b.parts.image) pr
  | .keygen => S54Kg.keygen_ok b.parts.image
  | .sign => b.sign_all proof
  | .verify => verify_ok rfl

theorem termination (proof : b.Proofs) :
    (Top.sub69 layout69 (S54Kg.images69' b.parts.image)).Termination :=
  by
    intro h p i
    cases p with
    | keygen => exact (S54Kg.keygen_ok b.parts.image h i).2.2.2
    | sign => exact (b.sign_all proof h i).2.2.2
    | verify =>
      have ok : Survive.PairedVerifierOk (S54Kg.images69' b.parts.image) := verify_ok rfl
      exact (ok h i).2.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleSpec Scheme Bud
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1000000 in
/-- This prefix has no run assumptions on the four open slots. A miss
includes marking the ban and restoring the loop or reaching the last HALT.
A hit stops before the twin test, even when the ideal answer is none. -/
theorem Blocks.search_or_retry (b : Blocks) (hs : b.search = searchCode)
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected}
    {a2 a1 a0 : Active} {s : MachineState} (cap : j ≤ REJ_CAP)
    (input : Row.Input b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    SimRun b.parts.image s
      (PairedVerify.signRounds (skSeedOf sk) gd ROUNDS [] >>= fun o => query gd o (carry0 gd w0))
      396932383 fun t y cost =>
        cost.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 508495133 ∧
        ((y = none ∧ (if j+1 > REJ_CAP then Loop.Done b.parts.image t none else
            t.pc = 0x45cc ∧ Live b.parts t sk msg top x fuel i (j+1) (c.mark gd.pos 0))) ∨
          (Retained b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t ∧
            ∃ a d m n ans, Candidate gd.pos.uLog t a d m n ∧ y = chosen a d m n ans ∧
              WDigs t ((HT0.checked (carry0 gd w0) ans).getD []) (htL 0))) := by
  obtain ⟨resume,l,_⟩ := b.linked_control
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := Mid.Sign.rounds_run l.controller (Mid.Sign.owner_run l.owner)
    (Mid.Sign.prepare_run l.prepare) input.pc ⟨(b.parts.data_at fit inp.1).2.1,(b.parts.table_at fit inp.1).1⟩ input.digest sd
  refine Mid.Sign.passBind call (m₂ := 300161051) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ := enter_run fit l.init l.grid l.jump l.walk
    (retain fit input out) out
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have hc := l.search
  rw [hs] at hc
  have trial := search_run hc (reader fit) l.walk l.route (guard_blocks fit).1
    ready bound packet.fix packet.count packet.skip
  refine SimRun.then_steps_var (M := 44) ((SimRun.steps_then st trial).conseq
    (show n+300000000 ≤ 300161007 by omega) (fun _ _ _ h _ => h)) ?_
  rintro v y _ ⟨bill,⟨price,frame,exit⟩,_,rfl⟩ _
  have iv := iz.keep fit (t := v) (by intro q hq; apply frame; simp [searchWrites]; omega)
    (Mid.Sign.dig_frame frame (by intro q ha hb hd; simp [searchWrites]; omega) iz.digest)
  rcases exit with ⟨pc,rfl⟩ | hit
  · obtain ⟨u,jump,pc',_,iu⟩ := retry_run fit l.retry iv pc
    obtain ⟨r,m,hm,restore,done⟩ := Resume.failure_run fit resume (by decide : 0 < 4)
      pc' cap iu.saved iu.pending
    exact ⟨_,_,r,by omega,jump.trans restore,by simp only [ExecCost.add]; omega,
      Or.inl ⟨rfl,done⟩⟩
  · exact ⟨0,0,v,by decide,Steps.refl _,by simp only [ExecCost.add]; omega,Or.inr ⟨iv,hit⟩⟩

/- The remaining four slots have fixed entry PCs. Their size bounds
suffice for placement and admission, independently of the run proofs. -/
variable (twins : {xs : List (BitVec 32) // xs.length ≤ 112})
  (paths : {xs : List (BitVec 32) // xs.length ≤ 89})
  (chains : {xs : List (BitVec 32) // xs.length ≤ 92})
  (header : {xs : List (BitVec 32) // xs.length ≤ 278})

def assemble : Blocks :=
  ⟨searchCode, twins.val, rereadCode, fOpenCode, paths.val, chains.val, header.val,
    search_fits, twins.property, reread_fits, fOpen_fits, paths.property, chains.property,
    header.property⟩

theorem assemble_proofs
    (sort : ∀ {im : Image}, CodeAt im 0x6818 twins.val → TwinsSpec im)
    (path : ∀ {im : Image}, CodeAt im 0x6a48 paths.val → PathsSpec im)
    (chain : ∀ {im : Image}, CodeAt im 0x6bac chains.val → ChainsSpec im)
    (head : ∀ {im : Image}, CodeAt im 0x6d1c header.val → HeaderSpec im) :
    (assemble twins paths chains header).Proofs :=
  ⟨@search_run, @sort, @reread_run, @fOpen_run, @path, @chain, @head,
    @opening_bounds, @fields, @owner_range⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec Loop.Row.Final
set_option maxRecDepth 8000

/-- Each slot is padded to the next entry point by the linker. -/
def signer : Blocks :=
  assemble ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩

theorem signer_proofs : signer.Proofs :=
  assemble_proofs ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩
    @twins_run @paths_run @chains_run @header_run

def signImage : Image := signer.parts.image
def images69 : Program → Image := S54Kg.images69' signImage
def submission69 : Submission := Top.sub69 layout69 images69

theorem images69_keygen : images69 .keygen = S54Kg.emuKeygenImage := rfl
theorem images69_sign : images69 .sign = signImage := rfl
theorem images69_verify : images69 .verify = verifyImage := rfl
theorem keygen_byteSize : (images69 .keygen).byteSize = 3096 := S54Kg.keygen_byteSize' signImage
theorem sign_byteSize : (images69 .sign).byteSize = 31496 := signer.sign_byteSize
theorem algorithm_bytes :
    (images69 .keygen).byteSize + (images69 .sign).byteSize + (images69 .verify).byteSize =
      46328 :=
  by rw [keygen_byteSize, sign_byteSize, images69_verify, verify_byteSize]

theorem admission69 : submission69.Admission := signer.admission

theorem sign_ok : Signer.Simulation images69 := signer.simulation signer_proofs rfl
theorem sign_all : Signer.PairedSignerOk images69 := sign_ok.ok

theorem programs_ok : ∀ p, Blocks.StagedOk images69 p := signer.programs_ok signer_proofs

theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ 63449124466 :=
  signer.sign_cycles signer_proofs h input

theorem sign_trace (h : Hash) (input : Input Red.Sizes69 .sign) :
    S2795.Red.asked h (submission69.run .sign input) =
      S2795.Red.asked h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2) :=
  signer.sign_trace signer_proofs h input

theorem sign_halt (h : Hash) (input : Input Red.Sizes69 .sign) :
    let e := evalWithAnswerFn h (execute signImage CYCLE_LIMIT (initialState submission69 .sign input))
    let out := evalWithAnswerFn h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2)
    Loop.Done signImage e.state out ∧ e.exit = (if out.isSome then .success else .failure) :=
  signer.sign_halt signer_proofs h input

end ShrincsGolfCandidate.S2769.Machine.Survive
end
