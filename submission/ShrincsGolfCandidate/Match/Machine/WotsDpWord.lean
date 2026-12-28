-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. The verifier retains the 53 instructions through the unrank return.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Extract the high-word adjustment, prepare the stride and relink the unrank blocks. Unpack both row starts and the common digit width. The split continues to use full rows. Keep the independent split blocks separate from the decoder proof.
import ShrincsGolfCandidate.Match.Machine.WotsDpMath


namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def uwP : List (BitVec 32) := Survive.unrankCore.take 6
private def uwQ : List (BitVec 32) := (Survive.unrankCore.drop 6).take 11
private def uwA : List (BitVec 32) := (Survive.unrankCore.drop 17).take 7
private def uwD : List (BitVec 32) := (Survive.unrankCore.drop 24).take 5
private def uwF : List (BitVec 32) := (Survive.unrankCore.drop 31).take 3
private def uwG : List (BitVec 32) := (Survive.unrankCore.drop 35).take 5
private def uwH : List (BitVec 32) := (Survive.unrankCore.drop 41).take 4
private def uwR : List (BitVec 32) := (Survive.unrankCore.drop 46).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
private abbrev uwQTail : List (BitVec 32) := (Survive.unrankCore.drop 7).take 10
shrincs_block sgJ6Blk := symRun {} [0xc05ff06f#32] 0x1dd8#64 4
shrincs_block sgH0Blk := symRun {} (Survive.sgCoreHead.take 2) 0x19dc#64 6
shrincs_block sgHLBlk := symRun {} ((Survive.sgCoreHead.drop 2).take 2) 0x19e4#64 6
shrincs_block sgQTailBlk := symRun {} uwQTail 0x1ddc#64 20

theorem call_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := Steps.of_jal_ra ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

private theorem core_sub {image : Image} {b : Word} {callDiv callL callR headW : BitVec 32}
    (hc : CodeAt image b ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW))
    (i n : Nat) (h : i + n ≤ 6 ∨ (7 ≤ i ∧ i + n ≤ 34) ∨ (35 ≤ i ∧ i + n ≤ 40) ∨ (41 ≤ i ∧ i+n ≤ 45) ∨ (46 ≤ i ∧ i+n ≤ 53)) :
    CodeAt image (b + BitVec.ofNat 64 (4 * i)) ((Survive.unrankCore.drop i).take n) := by
  have hlen : i + n ≤ ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW).length := by
    simp only [List.length_set]
    have : Survive.unrankCore.length = 53 := by decide
    omega
  have hs := CodeAt.sub hc i n hlen
  have heq : (((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW).drop i).take n = (Survive.unrankCore.drop i).take n := by
    apply List.ext_getElem
    · simp [List.length_set]
    · intro k hk1 hk2
      simp only [List.length_take, List.length_drop, List.length_set] at hk1
      have h6 : 6 ≠ i + k := by omega
      have hne : 34 ≠ i + k := by omega
      have hl : 40 ≠ i + k := by omega
      have hr : 45 ≠ i + k := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_set_ne h6,
        List.getElem_set_ne hne, List.getElem_set_ne hr, List.getElem_set_ne hl]
  rwa [heq] at hs

section
variable {image : Image} {b : Word} {callDiv callL callR headW : BitVec 32} (hc : CodeAt image b ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW)) (s : MachineState)
include hc

theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
    t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
    t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧ t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧
    t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧ t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_reloc uwPs uwPi (by have h := core_sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]

theorem uwQ_run (h6 : headW = 0x06053403#32) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {l : Fin 4} {m : Word} (hm : Survive.WotsMetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) : ∃ t, Steps image s 11 11 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x8 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase l) 11 0) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) (htV l)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (htRight l) ∧
    t.getReg .x30 = BitVec.ofNat 64 (Survive.dpSlide (Survive.wotsLeftBase l)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (htW l-1) ∧
    t.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase l) 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) 0) ∧
    RegsPreserved [.x6, .x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨g2,g3,g1,g4⟩ := hm
  have v : ∀ j, j % 8 = 0 → j < 128 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have hsub : CodeAt image (b + BitVec.ofNat 64 (4 * 6)) uwQ := by
    have hlen : 6 + 11 ≤ ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW).length := by
      simp only [List.length_set]; decide
    have hs := CodeAt.sub hc 6 11 hlen
    have heq : (((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW).drop 6).take 11 = uwQ := by
      subst h6; apply List.ext_getElem
      · simp [uwQ, List.length_set]
      · intro k hk1 _
        simp only [List.length_take, List.length_drop, List.length_set] at hk1
        by_cases hk0 : k = 0
        · subst hk0; simp [uwQ]; rfl
        · have h6' : 6 ≠ 6 + k := by omega
          have h34 : 34 ≠ 6 + k := by omega
          have h40 : 40 ≠ 6 + k := by omega
          have h45 : 45 ≠ 6 + k := by omega
          simp only [uwQ, List.getElem_take, List.getElem_drop, List.getElem_set_ne h6',
            List.getElem_set_ne h34, List.getElem_set_ne h45, List.getElem_set_ne h40]
    rwa [heq] at hs
  have h := symRun_reloc uwQs uwQi hsub s hpc (by
    simp only [Result.obligs, uwQs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10]
    exact ⟨v 120 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10, g1, g2, g3, g4] <;> clear h g1 g2 g3 g4 <;>
    fin_cases l <;> decide

theorem uwQ_run_sg (hb : b = 0x1dc0#64) (h6 : headW = 0xc05ff06f#32)
    (hhead : CodeAt image 0x19dc#64 Survive.sgCoreHead)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {l : Fin 4} {m : Word} (hm : Survive.WotsMetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) : ∃ t, Steps image s 15 15 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x8 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase l) 11 0) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) (htV l)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (htRight l) ∧
    t.getReg .x30 = BitVec.ofNat 64 (Survive.dpSlide (Survive.wotsLeftBase l)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (htW l-1) ∧
    t.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase l) 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) 0) ∧
    RegsPreserved [.x5, .x6, .x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  subst hb h6
  obtain ⟨g2,g3,g1,g4⟩ := hm
  have v : ∀ j, j % 8 = 0 → j < 128 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have hj6c : CodeAt image 0x1dd8#64 [0xc05ff06f#32] := by
    have hs := CodeAt.sub hc 6 1 (by simp only [List.length_set]; decide)
    have heq : (((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 0xc05ff06f#32).drop 6).take 1 = [0xc05ff06f#32] := by
      apply List.ext_getElem
      · simp [List.length_set]; decide
      · intro i hi1 _
        have hi0 : i = 0 := by simp [List.length_set] at hi1; omega
        subst hi0; simp [List.length_set]
    rwa [heq, show (0x1dc0#64 : Word) + BitVec.ofNat 64 (4 * 6) = 0x1dd8#64 from by decide] at hs
  have st0 := symRun_sound sgJ6Blk hj6c s (hpc.trans (by decide)) (by simp [Result.obligs, sgJ6Blk.res, Oblig.all])
  let u0 := sgJ6Blk.res.toState s
  have r0 : RegsPreserved [] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p0 : u0.pc = 0x19dc#64 := rfl
  have st1 := symRun_sound sgH0Blk (by simpa using CodeAt.sub hhead 0 2 (by decide)) u0 p0
    (by simp [Result.obligs, sgH0Blk.res, Oblig.all])
  let u1 := sgH0Blk.res.toState u0
  have r1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have hsh : m >>> 32 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have : m.toNat < 2 ^ 24 := by unfold MEMORY_BYTES at hmhi; omega
    simp [BitVec.toNat_ushiftRight]; omega
  have u0_10 : u0.getReg .x10 = m := (r0 .x10 (by decide)).trans h10
  have u1_10 : u1.getReg .x10 = m := (r1 .x10 (by decide)).trans u0_10
  have p1 : u1.pc = 0x19e4#64 := by
    simp only [u1, Result.toState_pc, sgH0Blk.res, E.eval, CmpOp.eval, BinOp.eval, u0_10]
    rw [show (32#64 : Word).toNat % 64 = 32 from rfl, hsh]; decide
  have hcL : CodeAt image 0x19e4#64 ((Survive.sgCoreHead.drop 2).take 2) := by
    simpa only [show (0x19dc#64 : Word) + BitVec.ofNat 64 (4 * 2) = 0x19e4#64 from by decide] using
      CodeAt.sub hhead 2 2 (by decide)
  have st2 := symRun_sound sgHLBlk hcL u1 p1 (by
    simp only [Result.obligs, sgHLBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u1_10]
    exact v 96 (by decide) (by decide))
  let u2 := sgHLBlk.res.toState u1
  have r2 : RegsPreserved [.x8] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have p2 : u2.pc = 0x1ddc#64 := rfl
  have u2_8 : u2.getReg .x8 = s.getMem (m + 96#64) := by
    simp only [u2, Result.toState_getReg, sgHLBlk.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, u1_10, m1, m0]
  have u2_10 : u2.getReg .x10 = m := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10))
  have hcT : CodeAt image 0x1ddc#64 uwQTail := by
    simpa only [show (0x1dc0#64 : Word) + BitVec.ofNat 64 (4 * 7) = 0x1ddc#64 from by decide] using
      core_sub hc 7 10 (by decide)
  have st3 := symRun_sound sgQTailBlk hcT u2 p2 (by
    simp only [Result.obligs, sgQTailBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_10]
    exact ⟨v 120 (by decide) (by decide), v 24 (by decide) (by decide)⟩)
  let u3 := sgQTailBlk.res.toState u2
  have r3 : RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have r03 : RegsPreserved [.x5, .x6, .x8, .x9, .x16, .x17, .x18, .x30, .x31] s u3 :=
    fun r hr => (r3 r (by simp at hr ⊢; tauto)).trans ((r2 r (by simp at hr ⊢; tauto)).trans
      ((r1 r (by simp at hr ⊢; tauto)).trans (r0 r (by simp))))
  refine ⟨u3, ((st0.trans st1).trans st2).trans st3, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r03,
    fun a => (m3 a).trans ((m2 a).trans ((m1 a).trans (m0 a)))⟩ <;>
    simp only [u3, Result.toState_getReg, sgQTailBlk.res, RegFile.get, E.eval, BinOp.eval,
      u2_8, u2_10, m2, m1, m0, g1, g2, g3, g4] <;>
    clear st0 st1 st2 st3 g1 g2 g3 g4 <;> fin_cases l <;> decide

theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64) ∧
      t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hP_hi : x * y / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (core_sub hc 17 7 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) +
          (if (s.getReg .x11).ult (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) then 1#64 else 0#64))) = true
      then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
    br_pc (x := 4152#64) (y := 4124#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g29 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x29 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) +
      (if (s.getReg .x11).ult (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) then 1#64 else 0#64) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28, .x29] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hst : uwAs.res.steps = 7 ∧ uwAs.res.cycles = 13 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e7, e28, h11] at g29
  rw [h9] at g15
  rw [h8, h9, e7, e28, h11, h12] at p
  have hult : ((BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64))) = decide (r < x * y) := by
    set P := x * y
    have hlow : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) = decide (r % 2 ^ 64 < P % 2 ^ 64) := by
      simp [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlow]
    by_cases hlt : r % 2 ^ 64 < P % 2 ^ 64
    · rw [if_pos (decide_eq_true hlt), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        bv_ofNat_add, ofNat_ult (by omega) hP_hi]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
    · rw [if_neg (by rw [decide_eq_false hlt]; decide), BitVec.add_zero, ofNat_ult (by omega) (by omega)]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
  rw [hult] at p
  simp only [decide_eq_true_eq] at p
  exact ⟨t, 7, 13, le_rfl, le_rfl, h, p, g7, g29, g15, rp, mp⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (P / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) then 1#64 else 0#64)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (core_sub hc 24 5 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h12, h29]
    rw [sub_add_eq_sub_sub]
    exact hs.2

theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 31)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (core_sub hc 31 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (core_sub hc 35 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 45) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧ t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
    RegsPreserved [.x10, .x11, .x14, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (core_sub hc 41 4 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 46)) {S : Nat} (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (core_sub hc 46 6 (by decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have hret : ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW)[52]? = some 0x00008067#32 := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; rfl
  have h' := Steps.of_ret hc 52 hret (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end

def sc (w plain g V j : Nat) : Nat := count w plain 11 j * count w g g (V - j)

theorem split_run {image : Image} {b : Word} {callDiv callL callR headW : BitVec 32} (hc : CodeAt image b ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 headW)) {tbl right w plain g V : Nat} (hw : w ≤ 54) (hg0 : 10 ≤ g) (hg : g ≤ 11)
    (hV : V ≤ 443) (ht : Fits tbl 11) (htR : Fits right g) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s tbl w plain 11 V → Table s right w g g V → r < ∑ j ∈ Finset.range fuel, sc w plain g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (ent w plain tbl 11 d) → s.getReg .x9 = BitVec.ofNat 64 (ent w g right g (V - d)) →
    let x := find (sc w plain g V) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (ent w plain tbl 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent w g right g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count w g g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    have Ht := ht
    have Hr := htR
    unfold Fits Survive.RO_FOLD_ODD MEMORY_BYTES at Ht Hr
    have lb := start_bound (k := 11) hw plain (by decide)
    have rb := start_bound hw g hg
    have he : ent w plain tbl 11 d + 8 ≤ 2 ^ 24 ∧ ent w plain tbl 11 d % 8 = 0 ∧ ent w g right g (V - d) + 8 ≤ 2 ^ 24 ∧ ent w g right g (V - d) % 8 = 0 ∧ 8 ≤ ent w g right g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a29, a15, r1, m1⟩ := cmp_run hc s hpc (x := count w plain 11 d) (y := count w g g (V - d)) hr128
      (count_lt64 hw (by omega) plain _) (count_lt64 hw hg g _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8, ← page_high (k := 11) tbl (by omega)]; exact hdp 11 (by omega) d (by omega) (Or.inl rfl))
      (by rw [h9, ← page_high (k := g) right hg0]; exact hright g le_rfl (V - d) (by omega) (Or.inl rfl)) h11 h12
    change t1.pc = if r < sc w plain g V d then _ else _ at p1
    by_cases hlt : r < sc w plain g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc w plain g V) fuel (d + 1) (r - sc w plain g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc w plain g V d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a29
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run hc hw hg0 hg hV ht htR fuel (d + 1) (r - sc w plain g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩


namespace VF10a

def unrankClobVf : List Reg := callerClob ++ [.x22, .x23, .x24, .x25, .x26]
def clipClobVf : List Reg := unrankClobVf ++ [.x27]

private def uwP : List (BitVec 32) := Survive.unrankCoreVf.take 1
private abbrev uwSel : List (BitVec 32) := (Survive.unrankCoreVf.drop 1).take 2
private def uwQ : List (BitVec 32) := (Survive.unrankCoreVf.drop 3).take 11
private def uwA : List (BitVec 32) := (Survive.unrankCoreVf.drop 14).take 7
private def uwD : List (BitVec 32) := (Survive.unrankCoreVf.drop 21).take 5
private def uwF : List (BitVec 32) := (Survive.unrankCoreVf.drop 26).take 3
private def uwG : List (BitVec 32) := (Survive.unrankCoreVf.drop 30).take 5
private def uwH : List (BitVec 32) := (Survive.unrankCoreVf.drop 36).take 4

shrincs_block uwPs := symRun {} uwP 0x1000#64 4
shrincs_block uwSels := symRun {} uwSel 0x14a8#64 6
shrincs_block uwQs := symRun {} uwQ 0x1000#64 20
shrincs_block uwAs := symRun {} uwA 0x1000#64 20
shrincs_block uwDs := symRun {} uwD 0x1000#64 20
shrincs_block uwFs := symRun {} uwF 0x1000#64 10
shrincs_block uwGs := symRun {} uwG 0x1000#64 10
shrincs_block uwHs := symRun {} uwH 0x1000#64 10

private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl

section
variable {image : Image} {b : Word} (hc : CodeAt image b Survive.unrankCoreVf) (s : MachineState)
include hc

theorem uwP_run (hpc : s.pc = b) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 1) ∧
      t.getReg .x26 = s.getReg .x1 ∧ RegsPreserved [.x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image b uwP := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h
  have h := symRun_reloc uwPs uwPi hsub s hpc (by simp [Result.obligs, uwPs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_eq b _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwQ_run_vf (hb : b = 0x14a4#64) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 1))
    {l : Fin 4} {m : Word} (hm : Survive.WotsMetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x22 = BitVec.ofNat 64 (ent (htW l) (11 - htCut l) (Survive.wotsLeftBase l) 11 0) ∧
      t.getReg .x23 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) (htV l)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (htRight l) ∧
      t.getReg .x30 = BitVec.ofNat 64 (Survive.dpSlide (Survive.wotsLeftBase l)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11 - htCut l) (Survive.wotsLeftBase l) 11 0) ∧
      t.getReg .x17 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase l) (htRight l) 0) ∧
      RegsPreserved [.x5, .x16, .x17, .x22, .x23, .x24, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  subst hb
  obtain ⟨g2, g3, g1, g4⟩ := hm
  have v : ∀ j, j % 8 = 0 → j < 128 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have hsel : CodeAt image 0x14a8#64 uwSel := by
    simpa only [show (0x14a4#64 : Word) + BitVec.ofNat 64 (4 * 1) = 0x14a8#64 from by decide] using
      CodeAt.sub hc 1 2 (by decide)
  have st1 := symRun_sound uwSels hsel s (hpc.trans (by decide)) (by simp [Result.obligs, uwSels.res, Oblig.all])
  obtain ⟨u1, hu1⟩ : ∃ u, u = uwSels.res.toState s := ⟨_, rfl⟩
  rw [← hu1] at st1
  have r1 : RegsPreserved [.x5] s u1 := hu1 ▸ SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1]; exact SymState.memEq_of_nil (st := uwSels.res.st) rfl s _ a
  have hsh : m >>> 32 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have : m.toNat < 2 ^ 24 := by unfold MEMORY_BYTES at hmhi; omega
    simp [BitVec.toNat_ushiftRight]; omega
  have p1 : u1.pc = (0x14a4#64 : Word) + BitVec.ofNat 64 (4 * 3) := by
    rw [hu1]; simp only [Result.toState_pc, uwSels.res, E.eval, CmpOp.eval, BinOp.eval, h10]
    rw [show (32#64 : Word).toNat % 64 = 32 from rfl, hsh]; decide
  have u1_10 : u1.getReg .x10 = m := (r1 .x10 (by decide)).trans h10
  have st2 := symRun_reloc uwQs uwQi (CodeAt.sub hc 3 11 (by decide)) u1 p1 (by
    simp only [Result.obligs, uwQs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u1_10]
    exact ⟨v 120 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  obtain ⟨u2, hu2⟩ : ∃ u, u = uwQs.res.st.toState u1 (uwQs.res.pc.eval u1 + ((0x14a4#64 + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) := ⟨_, rfl⟩
  rw [← hu2] at st2
  have r2 : RegsPreserved [.x16, .x17, .x22, .x23, .x24, .x30, .x31] u1 u2 := hu2 ▸ SymState.regsPreserved rfl u1 _
  have m2a : ∀ a, u2.getMem a = u1.getMem a := fun a => by
    rw [hu2]; exact SymState.memEq_of_nil (st := uwQs.res.st) rfl u1 _ a
  have m2 : ∀ a, u2.getMem a = s.getMem a := fun a => (m2a a).trans (m1 a)
  have r12 : RegsPreserved [.x5, .x16, .x17, .x22, .x23, .x24, .x30, .x31] s u2 :=
    r1.trans r2 (by decide) (by decide)
  have p2 : u2.pc = (0x14a4#64 : Word) + BitVec.ofNat 64 (4 * 14) := by
    rw [hu2]; exact bv_reloc_off 0x14a4#64 _ _ _ (by simp [uwQs.res, E.eval])
  refine ⟨u2, st1.trans st2, p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r12, m2⟩ <;>
    (rw [hu2]; simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval,
      u1_10, m1, g1, g2, g3, g4]; clear st1 st2 g1 g2 g3 g4; fin_cases l <;> decide)

theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 14)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v22 : accessValid (s.getReg .x22) 8 = true) (v23 : accessValid (s.getReg .x23) 8 = true)
    (h22 : s.getMem (s.getReg .x22) = BitVec.ofNat 64 x) (h23 : s.getMem (s.getReg .x23) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64) ∧
      t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hP_hi : x * y / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 14 7 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v23, v22⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x22)) (s.getMem (s.getReg .x23)) +
          (if (s.getReg .x11).ult (s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23)) then 1#64 else 0#64))) = true
      then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21) :=
    br_pc (x := 4144#64) (y := 4124#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23) := rfl
  have g29 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x29 =
    rv64_mulhu (s.getMem (s.getReg .x22)) (s.getMem (s.getReg .x23)) +
      (if (s.getReg .x11).ult (s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23)) then 1#64 else 0#64) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x23) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28, .x29] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hst : uwAs.res.steps = 7 ∧ uwAs.res.cycles = 13 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) = t at *
  rw [h22, h23, e7] at g7
  rw [h22, h23, e7, e28, h11] at g29
  rw [h23] at g15
  rw [h22, h23, e7, e28, h11, h12] at p
  have hult : ((BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64))) = decide (r < x * y) := by
    set P := x * y
    have hlow : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) = decide (r % 2 ^ 64 < P % 2 ^ 64) := by
      simp [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlow]
    by_cases hlt : r % 2 ^ 64 < P % 2 ^ 64
    · rw [if_pos (decide_eq_true hlt), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        bv_ofNat_add, ofNat_ult (by omega) hP_hi]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
    · rw [if_neg (by rw [decide_eq_false hlt]; decide), BitVec.add_zero, ofNat_ult (by omega) (by omega)]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
  rw [hult] at p
  simp only [decide_eq_true_eq] at p
  exact ⟨t, 7, 13, le_rfl, le_rfl, h, p, g7, g29, g15, rp, mp⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 21)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (P / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) then 1#64 else 0#64)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧ t.getReg .x22 = s.getReg .x22 + 8#64 ∧ t.getReg .x23 = s.getReg .x23 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x11, .x12, .x22, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 21 5 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h12, h29]
    rw [sub_add_eq_sub_sub]
    exact hs.2

theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 26)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 29) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 26 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 30)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 35) ∧
    t.getReg .x25 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x22 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 30 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 36)) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x10 = s.getReg .x25 ∧ t.getReg .x11 = s.getReg .x23 ∧ t.getReg .x14 = s.getReg .x24 ∧ t.getReg .x16 = s.getReg .x17 ∧
    RegsPreserved [.x10, .x11, .x14, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 36 4 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

theorem split_run {image : Image} {b : Word} (hc : CodeAt image b Survive.unrankCoreVf)
    {tbl right w plain g V : Nat} (hw : w ≤ 54) (hg0 : 10 ≤ g) (hg : g ≤ 11)
    (hV : V ≤ 443) (ht : Fits tbl 11) (htR : Fits right g) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 14) →
    Table s tbl w plain 11 V → Table s right w g g V → r < ∑ j ∈ Finset.range fuel, sc w plain g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x22 = BitVec.ofNat 64 (ent w plain tbl 11 d) → s.getReg .x23 = BitVec.ofNat 64 (ent w g right g (V - d)) →
    let x := find (sc w plain g V) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 26) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x22 = BitVec.ofNat 64 (ent w plain tbl 11 x.1) ∧ t.getReg .x23 = BitVec.ofNat 64 (ent w g right g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count w g g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x11, .x12, .x15, .x22, .x23, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h22, h23 => by
    intro x
    have Ht := ht
    have Hr := htR
    unfold Fits Survive.RO_FOLD_ODD MEMORY_BYTES at Ht Hr
    have lb := start_bound (k := 11) hw plain (by decide)
    have rb := start_bound hw g hg
    have he : ent w plain tbl 11 d + 8 ≤ 2 ^ 24 ∧ ent w plain tbl 11 d % 8 = 0 ∧ ent w g right g (V - d) + 8 ≤ 2 ^ 24 ∧ ent w g right g (V - d) % 8 = 0 ∧ 8 ≤ ent w g right g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a29, a15, r1, m1⟩ := cmp_run hc s hpc (x := count w plain 11 d) (y := count w g g (V - d)) hr128
      (count_lt64 hw (by omega) plain _) (count_lt64 hw hg g _) (by rw [h22]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h23]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h22, ← page_high (k := 11) tbl (by omega)]; exact hdp 11 (by omega) d (by omega) (Or.inl rfl))
      (by rw [h23, ← page_high (k := g) right hg0]; exact hright g le_rfl (V - d) (by omega) (Or.inl rfl)) h11 h12
    change t1.pc = if r < sc w plain g V d then _ else _ at p1
    by_cases hlt : r < sc w plain g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h22,
        (r1 _ (by decide)).trans h23, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc w plain g V) fuel (d + 1) (r - sc w plain g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b22, b23, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc w plain g V d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a29
      rw [r1 .x22 (by decide), h22] at b22
      rw [r1 .x23 (by decide), h23, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b23
      have H := split_run hc hw hg0 hg hV ht htR fuel (d + 1) (r - sc w plain g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b22.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b23.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w22, w23, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w22, w23, w15,
        (r1.trans r2 (c := [.x5, .x7, .x11, .x12, .x15, .x22, .x23, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

end VF10a

end ShrincsGolfCandidate.S2769.Machine.WDp
