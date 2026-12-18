-- Modified 2026-12-17 (Yukon, X2: signer relink from 0x5114 on PR 1008): signer pcs at or after 0x5144 relinked; the 12 NOPs at 0x5114 and the 3 unused words at 0x52cc are dropped and the 15-word boot row/emit routine moves into the never-executed spare pickCode words at 0x2414 (as our link U3 on PR 1002).
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-! # Accepted F-layer WOTS reread at `0x661c`

Reissues the layer-0 `wireHWots` query once on an accepted F pair, building the
64-byte packet in `0x1000..0x1040` from `DigMem` (`0x10e0`, `0x10e8`) and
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

/-- 25 RV64I words linked at `0x661c`: assemble the layer-0 `wireHWots` packet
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

shrincs_block preBlock := symRun {} preCode 0x661c#64 22
shrincs_block postBlock := symRun {} postCode 0x6678#64 2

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

private theorem pairF_roots {s : MachineState} {gd : GoodDigest} {q : VT × VT}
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
    u.pc = 0x6674#64 ∧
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
    (0x661c : Word) + BitVec.ofNat 64 (4 * 22) = 0x6674#64 ∧
    (0x661c : Word) + BitVec.ofNat 64 (4 * 23) = 0x6678#64 ∧
    (0x6674#64 : Word) + 4#64 = 0x6678#64 := by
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

theorem reread_run {im : Image} (hc : CodeAt im 0x661c rereadCode) : ReadSpec im := by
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
  have hsub_pre : CodeAt im 0x661c#64 preCode := by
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
  have hsub_post : CodeAt im 0x6678#64 postCode := by
    have h := CodeAt.sub hc 23 2 (by decide)
    rw [add_8_eq.2.2.2.2.1] at h
    exact h
  have htop : (openFts gd q g es).top = (q.1.val, q.2.val) := rfl
  rw [askFts, htop]
  have hbind := hhash.bind (m₂ := 2)
    (P₂ := fun _ _ _ t y c₂ =>
      t.pc = 0x1c48#64 ∧ y = some (openFts gd q g es, ds) ∧ c₂ = ⟨2, 2, 0, 0⟩ ∧
      MemEqOutside [(0x1040, 0x1060)] u t)
    (fun v ans _ hv _ => by
      obtain ⟨rfl, _⟩ := hv
      have hvpc : (writeHash u ans).pc = 0x6678#64 := by
        rw [writeHash_pc, hupc, add_8_eq.2.2.2.2.2]
      have hpost : Steps im (writeHash u ans) 2 2 (postBlock.res.toState (writeHash u ans)) :=
        symRun_sound postBlock hsub_post (writeHash u ans) hvpc
          (by simp only [Result.obligs, postBlock.res, Oblig.all])
      have hm_post : ∀ a, (postBlock.res.toState (writeHash u ans)).getMem a =
          (writeHash u ans).getMem a :=
        SymState.memEq_of_nil postMemNil (writeHash u ans) _
      refine (SimRun.of_steps_val (some (openFts gd q g es, ds)) hpost).conseq le_rfl ?_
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
