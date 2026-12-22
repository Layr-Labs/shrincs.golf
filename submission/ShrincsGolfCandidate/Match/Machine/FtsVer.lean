-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: relinked; ours)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): cost constants (merge +6 per round, packed root +7)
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
import ShrincsGolfCandidate.Match.Machine.VerifyTopCore
import ShrincsGolfCandidate.Match.Machine.FtsVerRound

section E1FtsVerTree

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

shrincs_block e1 := symRun {} (cut 162 8) 0x1810#64 40
shrincs_block hFts := symRun {} ((Survive.helperWords.drop 0).take 3) 0x25f8#64 3
shrincs_block hSlotCarry := symRun {} ((Survive.helperWords.drop 8).take 13) 0x2618#64 13
shrincs_block eTest := symRun {} (cut 177 2) 0x184c#64 40
shrincs_block fTest := symRun {} (cut 210 3) 0x18d0#64 40
shrincs_block e2 := symRun {} (cut 170 3) 0x1830#64 40
shrincs_block e3 := symRun {} (cut 179 7) 0x1854#64 40
shrincs_block e4 := symRun {} (cut 186 6) 0x1870#64 40
shrincs_block e5 := symRun {} (cut 192 8) 0x1888#64 40
shrincs_block e6 := symRun {} (cut 200 1) 0x18a8#64 40
shrincs_block e7 := Survive.follow {} 0x18ac#64 (cut 201 1) SymState.init [(Survive.incPC,Survive.incBody),(0x18b0#64,cut 202 1)]
shrincs_block f1 := symRun {} (cut 203 3) 0x18b4#64 40
shrincs_block f2 := symRun {} (cut 213 7) 0x18dc#64 40
shrincs_block f3 := symRun {} (cut 220 6) 0x18f8#64 40
shrincs_block f4 := symRun {} (cut 226 3) 0x1910#64 40
shrincs_block b1 := symRun {} (cut 0 2) 0x1588#64 40
shrincs_block b2 := symRun {} (cut 2 7) 0x1590#64 40

structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x21 : s.getReg .x21 = BitVec.ofNat 64 h
  x22 : s.getReg .x22 = 0x30a0#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur
  bound : InMerkle cur

theorem Tr.step {e : Env gd p} {h k idx : Nat} {cur : Node} {s t : MachineState} (H : Tr e h k idx cur s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x21, .x22, .x25, .x23, .x18, .x19, .x20], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Tr e h k idx cur t where
  fr := H.fr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x21 := (hr _ (hc _ (by simp))).trans H.x21
  x22 := (hr _ (hc _ (by simp))).trans H.x22
  x25 := (hr _ (hc _ (by simp))).trans H.x25
  x23 := (hr _ (hc _ (by simp))).trans H.x23
  nd := nodeKeep hr H.nd (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
  bound := H.bound

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem shl5' {j : Nat} (hj : j < 36) (k : Nat) : 0x30a0#64 + BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + (0x30a0 + k)) := by
  rw [BitVec.add_comm 0x30a0#64, show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, shl5 hj, bv_ofNat_add, Nat.add_assoc]

theorem sibX {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36)
    {cur : Node} (hc : InMerkle cur) :
    let a := 0x30a0#64 + BitVec.ofNat 64 j <<< 5
    let r := Survive.residue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64)) (s.getMem (a + 24#64))
    let lo := s.getMem a + r
    accessValid a 8 = true ∧ accessValid (a + 8#64) 8 = true ∧ accessValid (a + 16#64) 8 = true ∧
    accessValid (a + 24#64) 8 = true ∧ lo = nodeLo0 (sibAt gd.pos p j cur) ∧
    s.getMem (a + 8#64) + (if lo.ult r then 1#64 else 0#64) = nodeLo1 (sibAt gd.pos p j cur) ∧
    0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  have sl : Survive.SlotsInMem s gd.pos p := by
    apply Survive.VerifyTopP.slots_keep e.sl
    rintro a ⟨rg,hr,hl,hh⟩
    simp only [Survive.VerifyTopP.slR, List.mem_singleton] at hr
    subst rg
    apply h.mem
    have := e.lo
    intro w hw
    simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only at hl hh ⊢ <;> omega
  have join := Survive.SlotsInMem.join sl e.hd hj (cur := cur) (lt_of_lt_of_le hc (by decide))
  dsimp only at join ⊢
  have q0 := shl5' hj 0
  rw [BitVec.add_zero] at q0
  rw [shl5' hj 8, shl5' hj 16, shl5' hj 24, q0]
  refine ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega), valid8 (by omega) (by unfold MEMORY_BYTES; omega),
    valid8 (by omega) (by unfold MEMORY_BYTES; omega), valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_⟩
  have eq (k : Nat) : 32*j + (0x30a0 + k) = mnodeA j + k := by unfold mnodeA; omega
  rw [eq 8, eq 16, eq 24, show 32*j + 0x30a0 = mnodeA j by unfold mnodeA; omega]
  exact join

theorem treeA {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1830#64) (hk : k < 36)
    (hi : idx < 4096) :
    ∃ t n c, n ≤ 28 ∧ c ≤ 40 ∧ Steps Survive.verifyImage s n c t ∧ Tr e h k idx cur t ∧ t.pc = 0x1888#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p k cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p k cur)).2 := by
  have start := blk 170 3 e2 rfl (by decide) s hpc trivial
  set y := e2.res.toState s with hy
  have yr : RegsPreserved [.x1, .x5] s y := resRegs rfl s
  have Y := H.step yr (memAll (resMem rfl s)) (by decide)
  have ptr : y.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 k <<< 5 := by
    simp only [hy, Result.toState_getReg, e2.res, RegFile.get, E.eval, BinOp.eval, H.x25, H.x22, BitVec.reduceToNat, Nat.reduceMod]
  have y1 : y.getReg .x1 = 0x183c#64 := rfl
  have ypc : y.pc = 0x25f8#64 := rfl
  clear_value y
  have stF := symRun_sound hFts (CodeAt.sub Survive.codeAt_helpers 0 3 (by rw [Survive.helperWords_length]; decide)) y ypc trivial
  set y' := hFts.res.toState y with hy'
  have y'r : RegsPreserved [.x6, .x7] y y' := resRegs rfl y
  have Y' := Y.step y'r (memAll (resMem rfl y)) (by decide)
  have ptr' : y'.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 k <<< 5 := (y'r .x5 (by decide)).trans ptr
  have y'1 : y'.getReg .x1 = 0x183c#64 := (y'r .x1 (by decide)).trans y1
  have y'6 : y'.getReg .x6 = nodeLo0 cur := by
    simp only [hy', Result.toState_getReg, hFts.res, RegFile.get, E.eval, Y.nd.1]
  have y'7 : y'.getReg .x7 = nodeLo1 cur := by
    simp only [hy', Result.toState_getReg, hFts.res, RegFile.get, E.eval, Y.nd.2.1]
  have y'pc : y'.pc = 0x2618#64 := rfl
  clear_value y'
  obtain ⟨va, vb, vc, vd, m1, m2, m3⟩ := sibX Y'.fr hk H.bound
  have ob : hSlotCarry.res.obligs y' := by
    simp only [Result.obligs, hSlotCarry.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr', BitVec.add_zero, va, vb, vc, vd, and_true]
  have st := symRun_sound hSlotCarry (CodeAt.sub Survive.codeAt_helpers 8 13 (by rw [Survive.helperWords_length]; decide)) y' y'pc ob
  set z := hSlotCarry.res.toState y' with hz
  have zr : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] y' z := resRegs rfl y'
  have Z := Y'.step zr (memAll (resMem rfl y')) (by decide)
  have zpc : z.pc = 0x184c#64 := by
    simp only [hz, Result.toState_pc, hSlotCarry.res, E.eval, BinOp.eval, y'1]; rfl
  have z6 : z.getReg .x6 = nodeLo0 (sibAt gd.pos p k cur) := by
    rw [← m1]
    simp only [hz, Result.toState_getReg, hSlotCarry.res, RegFile.get, E.eval, BinOp.eval, ptr', y'6, y'7]
    rfl
  have z7 : z.getReg .x7 = nodeLo1 (sibAt gd.pos p k cur) := by
    rw [← m2]
    simp only [hz, Result.toState_getReg, hSlotCarry.res, RegFile.get, E.eval, BinOp.eval, ptr', y'6, y'7]
    rfl
  have last := blk 177 2 eTest rfl (by decide) z zpc trivial
  have st1 := ((start.trans stF).trans st).trans last
  set u := eTest.res.toState z with hu
  have ur : RegsPreserved [.x28] z u := resRegs rfl z
  have hTu := Z.step ur (memAll (resMem rfl z)) (by decide)
  have u6 := (ur .x6 (by decide)).trans z6
  have u7 := (ur .x7 (by decide)).trans z7
  have upc : u.pc = if idx % 2 = 0 then 0x1854#64 else 0x1870#64 := by
    simp only [hu, Result.toState_pc, eTest.res, E.eval, BinOp.eval, CmpOp.eval, Z.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 179 7 e3 rfl (by decide) u upc (by simp [Result.obligs, e3.res, Oblig.all])
    set w := e3.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x29] u w := resRegs rfl u
    refine ⟨w, _, _, by decide, by decide, st1.trans st2, hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, e3.res, RegFile.get, E.eval, u6, u7, ← m3, n1, n2, n3, and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 186 6 e4 rfl (by decide) u upc (by simp [Result.obligs, e4.res, Oblig.all])
    set w := e4.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x29] u w := resRegs rfl u
    refine ⟨w, _, _, by decide, by decide, st1.trans st2, hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, e4.res, RegFile.get, E.eval, u6, u7, ← m3, n1, n2, n3, and_true]

theorem treeB {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1830#64) (hk : k < h) (hh : h < 36 - 4)
    (hi : idx < 4096) :
    Sim s (do let ans ← hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)
              pure (merkleNodeOf ans)) (40 + (8 + (20 + (1 + (18 + (7 + 0)))))) (1 + 0)
      (fun t nd => Tr e h (k + 1) (idx / 2) nd t ∧ t.pc = if k + 1 < h then 0x1830#64 else 0x18b4#64) := by
  obtain ⟨t, n, c, hn, hc, st0, hT, tpc, hl, hr⟩ := treeA H hpc (by omega) hi
  refine Sim.steps st0 40 (by omega) hc ?_
  have st1 := blk 192 8 e5 rfl (by decide) t tpc (by simp [Result.obligs, e5.res, Oblig.all])
  refine Sim.steps st1 8 (by decide) (by decide) ?_
  set u := e5.res.toState t with hu
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x23] t u := resRegs rfl t
  have u1 : u.getReg .x1 = 0x18a8#64 := by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, hT.x25, BitVec.reduceToNat, Nat.reduceMod, hsr]
    exact hdrMerkle _ _ (by omega) (by omega)
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans (posNat_lt gd.pos) (by decide))]; simp
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u.getReg .x11 = t.getReg .x8 by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans hT.fr.x8
  have hTu : Tr e h k (idx / 2) cur u := ⟨hT.fr.step ur (memAll (resMem rfl t)) (by decide), (ur _ (by decide)).trans hT.x21,
    (ur _ (by decide)).trans hT.x22, (ur _ (by decide)).trans hT.x25, u23, nodeKeep ur hT.nd (by decide), hT.bound⟩
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value u
  refine Sim.bind (mergeCall u upc KIND_BGS_MERKLE 0 _ (idx / 2) k 0 _ _ u10 u11 ul ur') ?_
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  have hTv := hTu.step vr vme (by decide)
  have st2 := blk 200 1 e6 rfl (by decide) v (vpc.trans rfl) (by simp [Result.obligs, e6.res, Oblig.all])
  refine Sim.steps st2 1 (by decide) (by decide) ?_
  set w := e6.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have w1 : w.getReg .x1 = 0x18ac#64 := by simp only [hw, Result.toState_getReg, e6.res, RegFile.get, E.eval]
  have wpc : w.pc = Survive.VF_PC_hout_nodem := rfl
  have hTw := hTv.step wr (memAll wm) (by decide)
  simp only [← wm] at vm
  clear_value w
  obtain ⟨x, st3, xpc, x1, x2, x3, xr, xm⟩ := Survive.houtNodeM_specVf Survive.loadAt Survive.codeAt_VF_hout_nodem w wpc ans vm.1 vm.2.1 vm.2.2
  rw [w1] at xpc
  have hTx := hTw.step xr (memAll xm) (by decide)
  refine Sim.steps st3 18 (by decide) le_rfl ?_
  have st4 := Survive.follow_run e7 (CodeAt.sub Survive.codeAt_VF_bgs_verify 201 1 (by decide)) ⟨Survive.incAt,CodeAt.sub Survive.codeAt_VF_bgs_verify 202 1 (by decide),trivial⟩ x (xpc.trans rfl) (by simp [Result.obligs, e7.res, Oblig.all])
  refine Sim.steps st4 7 (by decide) (by decide) (Sim.pure ?_)
  have yr : RegsPreserved [.x18, .x19, .x20, .x25, .x29] x (e7.res.toState x) := resRegs rfl x
  have h25 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  refine ⟨⟨hTx.fr.step yr (memAll (resMem rfl x)) (by decide), (yr _ (by decide)).trans hTx.x21, (yr _ (by decide)).trans hTx.x22, ?_,
    (yr _ (by decide)).trans hTx.x23, ?_, inMerkle_merkleNodeOf ans⟩, ?_⟩
  · simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, BinOp.eval, hTx.x25, h25]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, x1, x2, x3]
  · simp only [Result.toState_pc, e7.res, E.eval, BinOp.eval, CmpOp.eval, hTx.x25, hTx.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h1 : k + 1 < h
    · rw [if_pos h1, decide_eq_true h1]; rfl
    · rw [if_neg h1, decide_eq_false h1]; rfl

theorem climb_succ (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) (n k idx : Nat) (cur : Node) :
    climbM ask sib (n + 1) k idx cur = (do let ans ← hQuery (ask k (idx / 2) (order idx cur (sib k cur)).1 (order idx cur (sib k cur)).2); pure (merkleNodeOf ans)) >>=
      climbM ask sib n (k + 1) (idx / 2) := by
  simp only [climbM, bind_assoc, pure_bind]

theorem tree {e : Env gd p} {h : Nat} (hh : h < 36 - 4) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = h → idx < 4096 →
    Tr e h k idx cur s → s.pc = 0x1830#64 →
    Sim s (climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (n + 1) k idx cur) (94 * (n + 1)) (n + 1) (fun t nd =>
      Tr e h h (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x18b4#64)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]; simp only [climbM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_neg (by omega)] at tpc
    refine Sim.pure ⟨?_, tpc⟩
    have : k + 1 = h := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 94 * (n + 1)) (B' := n + 1) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_pos (by omega)] at tpc
    refine (tree hh n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

theorem tail {e : Env gd p} {h idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h h idx cur s) (hpc : s.pc = 0x18b4#64) (hh : h < 36)
    (hi : idx < 4096) :
    ∃ t n c, n ≤ 32 ∧ c ≤ 44 ∧ Steps Survive.verifyImage s n c t ∧ t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x10 .x11 .x12 (order idx cur (sibAt gd.pos p h cur)).1 ∧
      NodeRegs t .x13 .x14 .x15 (order idx cur (sibAt gd.pos p h cur)).2 := by
  have start := blk 203 3 f1 rfl (by decide) s hpc trivial
  set y := f1.res.toState s with hy
  have yr : RegsPreserved [.x1, .x5] s y := resRegs rfl s
  have Y := H.step yr (memAll (resMem rfl s)) (by decide)
  have ptr : y.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 h <<< 5 := by
    simp only [hy, Result.toState_getReg, f1.res, RegFile.get, E.eval, BinOp.eval, H.x21, H.x22, BitVec.reduceToNat, Nat.reduceMod]
  have y1 : y.getReg .x1 = 0x18c0#64 := rfl
  have ypc : y.pc = 0x25f8#64 := rfl
  clear_value y
  have stF := symRun_sound hFts (CodeAt.sub Survive.codeAt_helpers 0 3 (by rw [Survive.helperWords_length]; decide)) y ypc trivial
  set y' := hFts.res.toState y with hy'
  have y'r : RegsPreserved [.x6, .x7] y y' := resRegs rfl y
  have Y' := Y.step y'r (memAll (resMem rfl y)) (by decide)
  have ptr' : y'.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 h <<< 5 := (y'r .x5 (by decide)).trans ptr
  have y'1 : y'.getReg .x1 = 0x18c0#64 := (y'r .x1 (by decide)).trans y1
  have y'6 : y'.getReg .x6 = nodeLo0 cur := by
    simp only [hy', Result.toState_getReg, hFts.res, RegFile.get, E.eval, Y.nd.1]
  have y'7 : y'.getReg .x7 = nodeLo1 cur := by
    simp only [hy', Result.toState_getReg, hFts.res, RegFile.get, E.eval, Y.nd.2.1]
  have y'pc : y'.pc = 0x2618#64 := rfl
  clear_value y'
  obtain ⟨va, vb, vc, vd, m1, m2, m3⟩ := sibX Y'.fr hh H.bound
  have ob : hSlotCarry.res.obligs y' := by
    simp only [Result.obligs, hSlotCarry.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr', BitVec.add_zero, va, vb, vc, vd, and_true]
  have st := symRun_sound hSlotCarry (CodeAt.sub Survive.codeAt_helpers 8 13 (by rw [Survive.helperWords_length]; decide)) y' y'pc ob
  set z := hSlotCarry.res.toState y' with hz
  have zr : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] y' z := resRegs rfl y'
  have Z := Y'.step zr (memAll (resMem rfl y')) (by decide)
  have zpc : z.pc = 0x18d0#64 := by
    simp only [hz, Result.toState_pc, hSlotCarry.res, E.eval, BinOp.eval, y'1]; rfl
  have z6 : z.getReg .x6 = nodeLo0 (sibAt gd.pos p h cur) := by
    rw [← m1]
    simp only [hz, Result.toState_getReg, hSlotCarry.res, RegFile.get, E.eval, BinOp.eval, ptr', y'6, y'7]
    rfl
  have z7 : z.getReg .x7 = nodeLo1 (sibAt gd.pos p h cur) := by
    rw [← m2]
    simp only [hz, Result.toState_getReg, hSlotCarry.res, RegFile.get, E.eval, BinOp.eval, ptr', y'6, y'7]
    rfl
  have last := blk 210 3 fTest rfl (by decide) z zpc trivial
  have st1 := ((start.trans stF).trans st).trans last
  set u := fTest.res.toState z with hu
  have ur : RegsPreserved [.x5, .x28] z u := resRegs rfl z
  have hTu := Z.step ur (memAll (resMem rfl z)) (by decide)
  have u6 := (ur .x6 (by decide)).trans z6
  have u7 := (ur .x7 (by decide)).trans z7
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p h cur)) := m3
  have upc : u.pc = if idx % 2 = 0 then 0x18dc#64 else 0x18f8#64 := by
    simp only [hu, Result.toState_pc, fTest.res, E.eval, BinOp.eval, CmpOp.eval, Z.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  have fin : ∀ v : MachineState, Fr e v → v.pc = 0x1910#64 → Steps Survive.verifyImage v 3 3 (f4.res.toState v) ∧ (f4.res.toState v).pc = e.ra &&& ~~~1#64 ∧
      (f4.res.toState v).getReg .x2 = e.sp + 144#64 ∧ RegsPreserved [.x1, .x2] v (f4.res.toState v) ∧
      ∀ a, (f4.res.toState v).getMem a = v.getMem a := fun v hF hv => by
    have hra := hF.ra
    refine ⟨blk 226 3 f4 rfl (by decide) v hv ?_, ?_, ?_, resRegs rfl v, resMem rfl v⟩
    · simp only [Result.obligs, f4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hF.x2]
      exact e.slotOk (k := 0) (by omega) (by omega)
    · simp only [Result.toState_pc, f4.res, E.eval, BinOp.eval, hF.x2, hra]; rfl
    · simp only [Result.toState_getReg, f4.res, RegFile.get, E.eval, BinOp.eval, hF.x2]
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 213 7 f2 rfl (by decide) u upc (by simp [Result.obligs, f2.res, Oblig.all])
    set w := f2.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, n1, n2, n3]
    have g2 : NodeRegs w .x13 .x14 .x15 (sibAt gd.pos p h cur) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, u6, u7, u5]
    have wpc : w.pc = 0x1910#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_pos h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩
  · rw [if_neg h0] at upc
    have st2 := blk 220 6 f3 rfl (by decide) u upc (by simp [Result.obligs, f3.res, Oblig.all])
    set w := f3.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 (sibAt gd.pos p h cur) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, u6, u7, u5]
    have g2 : NodeRegs w .x13 .x14 .x15 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, n1, n2, n3]
    have wpc : w.pc = 0x1910#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_neg h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩

theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = Survive.VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) : ∃ t, Steps Survive.verifyImage s 9 9 t ∧ Rh e 14 0 t := by
  have hlo := e.lo
  have hhi := e.hi
  have e0 : e.sp + BitVec.ofNat 64 0 = e.sp := BitVec.add_zero _
  have st1 := blk 0 2 b1 rfl (by decide) s hpc (by
    simp only [Result.obligs, b1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    have := e.slotOk (k := 0) (by omega) (by omega)
    rwa [e0] at this)
  set u := b1.res.toState s with hu
  have ur : RegsPreserved [.x2] s u := resRegs rfl s
  have u2 : u.getReg .x2 = e.sp := by simp only [hu, Result.toState_getReg, b1.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have uo : ∀ b, b ≠ e.sp → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [b1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, hsp]; exact hb
  have ura : u.getMem e.sp = e.ra := by
    simp only [hu, Result.toState_getMem, b1.res, memEval, Addr.eval, E.eval, hsp, if_true, hra]
  have upc : u.pc = 0x1590#64 := rfl
  clear_value u
  have um : MemEqOutside e.rg e.s0 u := fun b hb => by
    rw [hs]
    refine uo b ?_
    rintro rfl
    have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at this; omega
  have upos : u.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := by
    rw [uo _ (fun h => by have := congrArg BitVec.toNat h; rw [← this] at hlo; revert hlo; decide), ← hs]; exact e.dg.pos
  have st2 := blk 2 7 b2 rfl (by decide) u upc (by simp [Result.obligs, b2.res, Oblig.all])
  have vr : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20] u (b2.res.toState u) := resRegs rfl u
  have vm : ∀ a, (b2.res.toState u).getMem a = u.getMem a := resMem rfl u
  refine ⟨_, Steps.of_eq (st1.trans st2) rfl rfl, ⟨(vr _ (by decide)).trans u2, ?_, um.trans (memAll vm), (vm _).trans ura, ?_⟩, rfl, ?_,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval, upos]
  · rw [hs]; exact ur.trans vr (by decide) (by decide)
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval]

theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h0 : Lv e 0 s) (hpc : s.pc = 0x1808#64) (hn : NodeRegs s .x18 .x19 .x20 cur) (hc : InMerkle cur) :
    ∃ t, Steps Survive.verifyImage s 10 10 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x1830#64 := by
  have st0 := blk 160 2 d10 rfl (by decide) s hpc (by simp [Result.obligs, d10.res, Oblig.all])
  have r0 : RegsPreserved [.x9] s (d10.res.toState s) := resRegs rfl s
  have h := h0.toFr.step r0 (memAll (resMem rfl s)) (by decide)
  have hpc' : (d10.res.toState s).pc = 0x1810#64 := by
    simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, h0.x9]; decide
  replace hn := nodeKeep r0 hn (by decide)
  generalize d10.res.toState s = s' at *
  have h1 : s'.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s'.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 162 8 e1 rfl (by decide) s' hpc' (by simp [Result.obligs, e1.res, Oblig.all])
  have tr : RegsPreserved [.x5, .x21, .x22, .x23, .x25] s' (e1.res.toState s') := resRegs rfl s'
  refine ⟨_, Steps.of_eq (st0.trans st) rfl rfl, ⟨h.step tr (memAll (resMem rfl s')) (by decide), ?_, ?_, ?_, ?_, nodeKeep tr hn (by decide), hc⟩, rfl⟩
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, h1]

theorem whole (MG : MergeSpec) {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = Survive.VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) :
    Sim s (ftsVerifyM gd p) 23766 655 (fun t r => t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) = 23169 ∧ sumB (14 + 1) = 645 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc hsp hra
  have hE : ftsVerifyM gd p = (ftsVerifyRoundsM gd p ROUNDS 0 >>= fun t =>
      (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 t.1 t.2); pure (merkleNodeOf ans)) >>= fun r =>
      climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (gd.pos.uLog - 1) 0 (gd.owner 0) r >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sibAt gd.pos p (gd.pos.uLog - 1) nd))) := by
    simp only [ftsVerifyM, bind_assoc, pure_bind]
  rw [hE]
  refine Sim.mono (K := 9 + (sumK (14 + 1) + ((10 + (4 + (1 + (20 + (22 + (7 + 0)))))) + (10 + (94 * (n + 1) + (44 + 0)))))) (B := sumB (14 + 1) + (1 + 0 + (n + 1 + 0))) ?_
    (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 9 le_rfl le_rfl (Sim.bind (rounds MG 14 0 t (by decide) ht) ?_)
  rintro u q hR
  refine Sim.bind (rootN hR) ?_
  rintro u' r ⟨hF, un, hc, upc⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un hc
  refine Sim.steps st2 10 le_rfl le_rfl ?_
  rw [hn] at hT ⊢
  refine Sim.bind (tree (by omega) n 0 (gd.owner 0) r v (by omega) (by omega) hT vpc) ?_
  rintro w nd ⟨hW, wpc⟩
  obtain ⟨x, n', c, h1, h2, st3, h3, h4, h5, h6, h7, h8⟩ := tail hW wpc (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  exact Sim.steps st3 44 (by omega) h2 (Sim.pure ⟨h3, h4, h5, h6, h7, h8⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerTree

section E1FtsVer

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_of (MG : FtsVerP.MergeSpec) : Survive.VerifyTopP.BgsVerifySpec := by
  intro s hpc gd p hro hsig hgd hsl hp hsp hhi
  have hdig := hp.2.2.2.2.2.2.1
  have hnon : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]
    exact lt_trans (hp.2.1 4) (by decide)
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getReg .x1, hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; omega⟩
  refine SimRun.conseq (FtsVerP.whole MG (e := e) rfl hpc hsub rfl) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc⟩ _
  refine ⟨⟨h1, fun x hx => ?_, h4.mono fun a ha rng hr => ?_⟩, h5, h6, hc.1⟩
  · by_cases hx2 : x = .x2
    · subst hx2; rw [h2]; exact S2795.Machine.VfCommonHelpers.bv_sub_add_cancel_nat (k := 144) (by omega)
    · exact h3 x (by simp only [List.mem_cons, not_or]; exact ⟨hx2, hx⟩)
  · have hs := ha (stk s 144) (by simp)
    simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · simp only [stk] at hs
      simp only [e, hn]; omega

end ShrincsGolfCandidate.S2769.Machine

end E1FtsVer
