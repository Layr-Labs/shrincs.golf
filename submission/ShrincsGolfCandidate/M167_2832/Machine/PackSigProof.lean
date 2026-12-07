import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

/-!
# `M167_2832` Complete `pack_sig` RV64IM Refinement Proof (`PackSigProof.lean`)

Proves `packSig_spec` (`SG_PC_pack_sig = 0x3010`, 209 words including the exit jump, deterministic `Steps`, `cyc ≤ 55,000`):
given `ParsedSigInMem s p` and `Encodable p`, `pack_sig` writes the exact 2,829-byte canonical
signature `Codec.encodeSig p` into `[0x50, 0xb60)` (`readBuffer t 0x50 2829 = encodeSig p`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.PackSigProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Limb-to-Byte Helpers for Region 3 -/

private theorem ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32)]
    have hsplit : ∀ m, (l + FracCodec.ofLimbs rest * 2 ^ 32).testBit m =
        if m < 32 then l.testBit m else (FracCodec.ofLimbs rest).testBit (m - 32) := by
      intro m
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hm : m < 32
      · rw [if_pos hm]
        have hdiv : (l + FracCodec.ofLimbs rest * 2 ^ 32) / 2 ^ m =
            l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m) := by
          have hpow : (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have hev : (FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (32 - m) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod,
          show (l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = (l / 2 ^ m) % 2 by omega]
      · rw [if_neg hm]
        have hpow : (2 : Nat) ^ m = 2 ^ 32 * 2 ^ (m - 32) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hl, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit]
    cases k with
    | zero => simp [hb]
    | succ k' =>
      rw [if_neg (by omega), show 32 * (k' + 1) + b - 32 = 32 * k' + b by omega]
      exact ih hrest k' b (by simpa using hk) hb

private theorem encodeSig_byte_r3 (p : ParsedSig) (ls : List Nat) (hlen : ls.length = 44)
    (hok : FracCodec.LimbsOK ls) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p))
    (b : Nat) (hb : b < 171) :
    (encodeSig p).extractLsb' (8 * (2658 + b)) 8 =
      (BitVec.ofNat 64 (ls.getD (b / 4) 0)).extractLsb' (8 * (b % 4)) 8 := by
  have hl_lt : ls.getD (b / 4) 0 < 2 ^ 32 := by
    have hk : b / 4 < ls.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hok ls[b / 4] (List.getElem_mem hk)
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2658 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_SMALL) by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2658 + b) + bit - BIT_OFF_SMALL = 32 * (b / 4) + (8 * (b % 4) + bit) by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← hval, ofLimbs_testBit ls hok (b / 4) (8 * (b % 4) + bit) (by omega) (by omega),
    ← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : ls.getD (b / 4) 0 < 2 ^ 64)]

/-! ============================================================================
    SECTION 1: Zero the packing limbs
    ============================================================================ -/

private def psZInit  : List (BitVec 32) := (CODE_pack_sig.drop 129).take 3
private def psZLoop  : List (BitVec 32) := (CODE_pack_sig.drop 132).take 3

shrincs_block psZInitSym := symRun {} psZInit 0x1000#64 5
shrincs_block psZLoopSym := symRun {} psZLoop 0x1000#64 6

private theorem psIndepZInit : allPcIndep psZInit = true := rfl
private theorem psIndepZLoop : allPcIndep psZLoop = true := rfl

private theorem psPresZInit : regFilePreserved [.x5, .x6] psZInitSym.res.st.regs = true := rfl
private theorem psPresZLoop : regFilePreserved [.x5] psZLoopSym.res.st.regs = true := rfl

private theorem psMemZInit : psZInitSym.res.st.mem = [] := rfl

private theorem ps_zlimbs_loop {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig) :
    ∀ (rem k : Nat), k + rem = 44 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x210#64 →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 352#64 →
      ∃ t, Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = SG_PC_pack_sig + 0x21c#64 ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t ∧
        (∀ i, k ≤ i → i < 44 → t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = 0#64) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro k hkrem _ s hpc h5 h6
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc psZLoopSym psIndepZLoop (CodeAt.sub hc 132 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psZLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := psZLoopSym.res.st.toState s (psZLoopSym.res.pc.eval s + ((base + 0x210#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym psPresZLoop s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psZLoopSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hs1_0 : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = 0#64 := by
      rw [SymState.toState_getMem]; dsimp only [psZLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]; rfl
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psZLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rem' with
    | zero =>
      have hk43 : k = 43 := by omega
      have hs1pc : s1.pc = base + 0x21c#64 := by
        rw [SymState.toState_pc]; dsimp only [psZLoopSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x100c#64 0x21c#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [psZLoopSym.res]) (by dsimp only [psZLoopSym.res]),
        hs1pc, hs1pr, hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩),
        fun i hi1 hi2 => by have hik : i = k := (by omega); rw [hik]; exact hs1_0⟩
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x210#64 := by
        rw [SymState.toState_pc]; dsimp only [psZLoopSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x1000#64 0x210#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, ht0⟩ := ih (k + 1) (by omega) (by omega) s1 hs1pc hs1_5 ((hs1pr .x6 (by simp)).trans h6)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [psZLoopSym.res]; omega) (by dsimp only [psZLoopSym.res]; omega),
        htpc, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; rw [htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega)]; exact hs1_0
      · exact ht0 i (by omega) hi2

private theorem ps_zlimbs_spec {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x204#64) :
    ∃ t, Steps image s 135 135 t ∧
      t.pc = SG_PC_pack_sig + 0x21c#64 ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t (List.replicate 44 0) ∧
      FracCodec.ofLimbs (List.replicate 44 0) = 0 := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psZInitSym psIndepZInit (CodeAt.sub hc 129 3 (by decide)) s hpc (by trivial)
  set s1 := psZInitSym.res.st.toState s (psZInitSym.res.pc.eval s + ((base + 0x204#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x210#64 := by
    rw [SymState.toState_pc]; dsimp only [psZInitSym.res, E.eval]; exact bv_reloc_off base 0x204#64 0x100c#64 0x210#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6] s s1 := regsPreserved_of_sym psPresZInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemZInit s _
  obtain ⟨t, hstL, htpc, htpr, htm, ht0⟩ := ps_zlimbs_loop hc 44 0 rfl (by decide) s1 hs1pc
    (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psZInitSym.res, RegFile.get, E.eval]; decide))
    (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psZInitSym.res, RegFile.get, E.eval]; decide))
  have hrep0 : FracCodec.ofLimbs (List.replicate 44 0) = 0 := by decide
  refine ⟨t, Steps.of_eq (hstI.trans hstL) (by dsimp only [psZInitSym.res]) (by dsimp only [psZInitSym.res]),
    htpc, hs1pr.sgComp (htpr.sgWeaken (by decide)), fun a ha => (htm a ha).trans (hs1m a),
    ⟨by simp, fun x hx => by simp at hx; subst hx; decide, fun i hi => by
      rw [ht0 i (Nat.zero_le _) hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]⟩, hrep0⟩

/-! ============================================================================
    SECTION 2: Store the packed limbs and establish the signature postcondition
    ============================================================================ -/

private def psStInit : List (BitVec 32) := (CODE_pack_sig.drop 194).take 3
private def psStArg  : List (BitVec 32) := (CODE_pack_sig.drop 197).take 3
private def psStNext : List (BitVec 32) := (CODE_pack_sig.drop 201).take 3
private def psStLast : List (BitVec 32) := (CODE_pack_sig.drop 204).take 3

shrincs_block psStInitSym := symRun {} psStInit 0x1000#64 5
shrincs_block psStArgSym  := symRun {} psStArg  0x1000#64 6
shrincs_block psStNextSym := symRun {} psStNext 0x1000#64 6
shrincs_block psStLastSym := symRun {} psStLast 0x1000#64 6

private theorem psIndepStInit : allPcIndep psStInit = true := rfl
private theorem psIndepStArg  : allPcIndep psStArg  = true := rfl
private theorem psIndepStNext : allPcIndep psStNext = true := rfl
private theorem psIndepStLast : allPcIndep psStLast = true := rfl

private theorem psPresStInit : regFilePreserved [.x9, .x18] psStInitSym.res.st.regs = true := rfl
private theorem psPresStArg  : regFilePreserved [.x10, .x11, .x12] psStArgSym.res.st.regs = true := rfl
private theorem psPresStNext : regFilePreserved [.x8, .x9] psStNextSym.res.st.regs = true := rfl
private theorem psPresStLast : regFilePreserved [.x10, .x11, .x12] psStLastSym.res.st.regs = true := rfl

private theorem psMemStInit : psStInitSym.res.st.mem = [] := rfl
private theorem psMemStArg  : psStArgSym.res.st.mem = [] := rfl
private theorem psMemStNext : psStNextSym.res.st.mem = [] := rfl
private theorem psMemStLast : psStLastSym.res.st.mem = [] := rfl

private theorem ps_stlimbs_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (ls : List Nat) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p)) :
    ∀ (rem i : Nat), i + rem = 42 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x314#64 →
      LimbsAt s ls →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * i) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = ADDR_SMALL_LIMBS + 336#64 →
      SigBytesAt s p (2658 + 4 * i) →
      ∃ st t, Steps image s st st t ∧ st ≤ 30 * rem ∧
        t.pc = SG_PC_pack_sig + 0x330#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2826 ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42) ∧
        RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        SigBytesAt t p 2826 := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc hls h8 h9 h18 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hlimN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)).toNat = 0x50 + 2658 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA := symRun_reloc psStArgSym psIndepStArg (CodeAt.sub hc.ps 197 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psStArgSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h9, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hlimN]; omega) (by rw [hlimN]; omega))
    set s1 := psStArgSym.res.st.toState s (psStArgSym.res.pc.eval s + ((base + 0x314#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 200) := by
      rw [SymState.toState_pc]; dsimp only [psStArgSym.res, E.eval]; exact bv_reloc_off base 0x314#64 0x100c#64 0x320#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresStArg s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStArg s _
    obtain ⟨s2, hstS, hs2pc, hs2pr1, hs2m1, hs2b, hs2bo⟩ :=
      ps_call_store_le_bytes hc 200 0xef9fe0ef#32 0x1feef8#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) (BitVec.ofNat 64 (ls.getD i 0)) 4 (by decide) (by decide)
        (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, Addr.eval]; rw [h9]; exact hls.2.2 i (by omega))
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2sig : SigBytesAt s2 p (2658 + 4 * (i + 1)) := by
      intro k hk
      by_cases hk1 : k < 2658 + 4 * i
      · rw [hs2bo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig k hk1
      · set r := k - (2658 + 4 * i)
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) + BitVec.ofNat 64 r := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs2b r (by omega), show k = 2658 + (4 * i + r) by omega,
          encodeSig_byte_r3 p ls hls.1 hls.2.1 hval (4 * i + r) (by omega),
          show (4 * i + r) / 4 = i by omega, show (4 * i + r) % 4 = r by omega]
    have hstN := symRun_reloc psStNextSym psIndepStNext (CodeAt.sub hc.ps 201 3 (by decide)) s2 hs2pc (by trivial)
    set s3 := psStNextSym.res.st.toState s2 (psStNextSym.res.pc.eval s2 + ((base + 0x324#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x8, .x9] s2 s3 := regsPreserved_of_sym psPresStNext s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStNext s2 _
    have hs3pr : RegsPreserved (.x8 :: .x9 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m : MemEqOutside [(0x50, 0xb60)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
    have hs3_8 : s3.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x8 (by decide)).trans h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3_9 : s3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x9 (by decide)).trans h9, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3sig : SigBytesAt s3 p (2658 + 4 * (i + 1)) := hs2sig.of_memEqOutside (by omega) (rs := []) (fun a _ => hs3m2 a) (by simp)
    cases rem' with
    | zero =>
      have hi41 : i = 41 := by omega
      have hs3pc : s3.pc = base + 0x330#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x324#64 0x100c#64 0x330#64 (by decide)
      exact ⟨_, s3, (hstA.trans hstS).trans hstN, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        hs3pc, by rw [hs3_8, hi41], by rw [hs3_9, hi41], hs3pr, hs3m, by simpa [hi41] using hs3sig⟩
    | succ rem'' =>
      have hs3pc : s3.pc = base + 0x314#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x324#64 0x0ff0#64 0x314#64 (by decide)
      have hs3ls : LimbsAt s3 ls := ⟨hls.1, hls.2.1, fun k hk =>
        (hs3m _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans (hls.2.2 k hk)⟩
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht9, htpr3, htm3, htsig⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3pc hs3ls hs3_8 hs3_9 ((hs3pr .x18 (by decide)).trans h18) hs3sig
      exact ⟨_, t, ((hstA.trans hstS).trans hstN).trans hstR, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        htpc, ht8, ht9, hs3pr.sgComp htpr3, hs3m.trans htm3, htsig⟩

private theorem ps_store_limbs_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (ls : List Nat) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x308#64)
    (hls : LimbsAt s ls) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658)
    (hsig : SigBytesAt s p 2658) :
    ∃ st t, Steps image s st st t ∧ st ≤ 1400 ∧
      t.pc = SG_PC_pack_sig + 0x340#64 ∧
      RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      SigBytesAt t p 2829 := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psStInitSym psIndepStInit (CodeAt.sub hc.ps 194 3 (by decide)) s hpc (by trivial)
  set s1 := psStInitSym.res.st.toState s (psStInitSym.res.pc.eval s + ((base + 0x308#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x314#64 := by
    rw [SymState.toState_pc]; dsimp only [psStInitSym.res, E.eval]; exact bv_reloc_off base 0x308#64 0x100c#64 0x314#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18] s s1 := regsPreserved_of_sym psPresStInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStInit s _
  obtain ⟨stL, s2, hstL, hstLLe, hs2pc, hs2_8, hs2_9, hs2pr1, hs2m1, hs2sig⟩ :=
    ps_stlimbs_loop hc p ls hval 42 0 rfl (by decide) s1 hs1pc
      ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
      ((hs1pr .x8 (by simp)).trans h8) (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psStInitSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psStInitSym.res, RegFile.get, E.eval]; decide))
      (hsig.of_memEqOutside (by decide) (rs := []) (fun a _ => hs1m a) (by simp))
  have hs2pr : RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s s2 :=
    (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hs2ls43 : s2.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42)) = BitVec.ofNat 64 (ls.getD 42 0) :=
    (hs2m _ (fun r hr => by simp at hr; subst hr; right; decide)).trans (hls.2.2 42 (by decide))
  have hstA := symRun_reloc psStLastSym psIndepStLast (CodeAt.sub hc.ps 204 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psStLastSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_9]; decide)
  set s3 := psStLastSym.res.st.toState s2 (psStLastSym.res.pc.eval s2 + ((base + 0x330#64) - 0x1000#64))
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 207) := by
    rw [SymState.toState_pc]; dsimp only [psStLastSym.res, E.eval]; exact bv_reloc_off base 0x330#64 0x100c#64 0x33c#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresStLast s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStLast s2 _
  obtain ⟨t, hstS, htpc, htpr3, htm3, htb, htbo⟩ :=
    ps_call_store_le_bytes hc 207 0xeddfe0ef#32 0x1feedc#21 rfl rfl (by decide) s3 hs3pc
      (0x50#64 + BitVec.ofNat 64 2826) (BitVec.ofNat 64 (ls.getD 42 0)) 3 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs2_8)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2_9]; exact hs2ls43)
      (by rw [SymState.toState_getReg]; rfl)
  refine ⟨_, t, ((hstI.trans hstL).trans hstA).trans hstS, by dsimp only [psStInitSym.res, psStLastSym.res]; omega,
    htpc, hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide))),
    hs2m.trans (fun a ha => (htm3 a ha).trans (hs3m2 a)), ?_⟩
  intro k hk
  by_cases hk1 : k < 2826
  · rw [htbo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
    unfold MachineState.getByte; rw [hs3m2]; exact hs2sig k hk1
  · set r := k - 2826
    have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2826) + BitVec.ofNat 64 r := by
      rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2826 + r = k by omega])
    rw [hkeq, htb r (by omega), show k = 2658 + (168 + r) by omega,
      encodeSig_byte_r3 p ls hls.1 hls.2.1 hval (168 + r) (by omega),
      show (168 + r) / 4 = 42 by omega, show (168 + r) % 4 = r by omega]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2829) :
    readBuffer t 0x50 2829 = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 0x50 2829 i hi]
  have haddr : BitVec.ofNat 64 (0x50 + i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr, hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb']
  simp [Nat.mod_lt i (by decide : 0 < 8), show 8 * (i / 8) + i % 8 = i by omega]

/-- Packing writes the signature and its two scratch arrays. The stack is outside
    these ranges, even on an input that does not satisfy the codec invariant. -/
abbrev packWrites : List (Nat × Nat) := [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fa8)]

private theorem pack_mem {s a b c t : MachineState}
    (fields : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fa8)] s a)
    (zeroing : MemEqOutside [(0x1800, 0x1960)] a b)
    (horner : MemEqOutside [(0x1800, 0x1960)] b c)
    (store : MemEqOutside [(0x50, 0xb60)] c t) : MemEqOutside packWrites s t := by
  intro addr hout
  have ho := hout (0x50, 0xb60) (by simp [packWrites])
  have hl := hout (0x1800, 0x1960) (by simp [packWrites])
  have hd := hout (0x1a00, 0x1fa8) (by simp [packWrites])
  have hstore := store addr (by intro r hr; simp at hr; subst r; exact ho)
  have hz := zeroing addr (by intro r hr; simp at hr; subst r; exact hl)
  have hh := horner addr (by intro r hr; simp at hr; subst r; exact hl)
  have hf := fields addr (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact ho; exact hd)
  exact hstore.trans (hh.trans (hz.trans hf))

/-- The signer enters the encoder once, with no returning caller.  Stop at its
    direct success transfer after all signature bytes have been written. -/
theorem packSig_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x0#64)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 45000 ∧ cyc ≤ 55000 ∧
      t.pc = SG_PC_pack_sig + 0x340#64 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside packWrites s t ∧ readBuffer t 0x50 2829 = encodeSig p := by
  obtain ⟨st2, s2, hst2, hst2Le, hs2pc, hs2_8, hs2_19, hs2pr, hs2m, hs2sig0, hs2dg0⟩ :=
    ps_fields_spec hc p s hpc hpm
  have hs2sig : SigBytesAt s2 p 2658 := hs2sig0 hp
  have hs2dg : SmallDigsAt s2 p := hs2dg0 hp
  -- Clear the limb array.
  obtain ⟨s3, hst3, hs3pc, hs3pr, hs3m, hs3ls, hs3val0⟩ := ps_zlimbs_spec hc.ps s2 hs2pc
  have hs3ro : RodataAt s3 :=
    (hro.of_memEqOutside hs2m (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)).of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; decide)
  have hs3dg : SmallDigsAt s3 p := hs2dg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide)
  -- Accumulate the mixed-radix digits.
  obtain ⟨ls', st4, cyc4, s4, hst4, hst4Le, hcyc4Le, hs4pc, hs4pr, hs4m, hs4ls, hs4val⟩ :=
    ps_horner_spec hc p hp s3 hs3pc hs3ro hs3dg hs3ls hs3val0 ((hs3pr .x19 (by simp)).trans hs2_19)
  have hs4sig : SigBytesAt s4 p 2658 :=
    (hs2sig.of_memEqOutside (by decide) hs3m (fun r hr => by simp at hr; subst hr; left; decide)).of_memEqOutside
      (by decide) hs4m (fun r hr => by simp at hr; subst hr; left; decide)
  have hs4_8 : s4.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658 :=
    (hs4pr .x8 (by decide)).trans ((hs3pr .x8 (by simp)).trans hs2_8)
  -- Write the full limbs and the three-byte final piece.
  obtain ⟨st5, s5, hst5, hst5Le, hs5pc, hs5pr, hs5m, hs5sig⟩ :=
    ps_store_limbs_spec hc p ls' hs4val s4 hs4pc hs4ls hs4_8 hs4sig
  exact ⟨_, _, s5, ((hst2.trans hst3).trans hst4).trans hst5, by omega, by omega,
    hs5pc, (hs5pr .x2 (by decide)).trans ((hs4pr .x2 (by decide)).trans ((hs3pr .x2 (by decide)).trans (hs2pr .x2 (by decide)))),
    pack_mem hs2m hs3m hs4m hs5m, readBuffer_of_sigBytesAt hs5sig⟩

private theorem ps_stlimbs_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (rem i : Nat), i + rem = 42 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x314#64 →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * i) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = ADDR_SMALL_LIMBS + 336#64 →
      ∃ st t, Steps image s st st t ∧ st ≤ 30 * rem ∧
        t.pc = SG_PC_pack_sig + 0x330#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2826 ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42) ∧
        RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧
        MemEqOutside [(0x50, 0xb60)] s t := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc h8 h9 h18
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hlimN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)).toNat = 0x50 + 2658 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA := symRun_reloc psStArgSym psIndepStArg (CodeAt.sub hc.ps 197 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psStArgSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h9, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hlimN]; omega) (by rw [hlimN]; omega))
    set s1 := psStArgSym.res.st.toState s (psStArgSym.res.pc.eval s + ((base + 0x314#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 200) := by
      rw [SymState.toState_pc]; dsimp only [psStArgSym.res, E.eval]; exact bv_reloc_off base 0x314#64 0x100c#64 0x320#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresStArg s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStArg s _
    obtain ⟨s2, hstS, hs2pc, hs2pr1, hs2m1, _, _⟩ :=
      ps_call_store_le_bytes hc 200 0xef9fe0ef#32 0x1feef8#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) (s1.getReg .x11) 4 (by decide) (by decide)
        (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, BinOp.eval]; exact h8) rfl
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hstN := symRun_reloc psStNextSym psIndepStNext (CodeAt.sub hc.ps 201 3 (by decide)) s2 hs2pc (by trivial)
    set s3 := psStNextSym.res.st.toState s2 (psStNextSym.res.pc.eval s2 + ((base + 0x324#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x8, .x9] s2 s3 := regsPreserved_of_sym psPresStNext s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStNext s2 _
    have hs3pr : RegsPreserved (.x8 :: .x9 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m : MemEqOutside [(0x50, 0xb60)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
    have hs3_8 : s3.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x8 (by decide)).trans h8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 2658 + 4 * i + 4 = 2658 + 4 * (i + 1) by omega])
    have hs3_9 : s3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x9 (by decide)).trans h9, BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega])
    cases rem' with
    | zero =>
      have hi41 : i = 41 := by omega
      have hs3pc : s3.pc = base + 0x330#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x324#64 0x100c#64 0x330#64 (by decide)
      exact ⟨_, s3, (hstA.trans hstS).trans hstN, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        hs3pc, by rw [hs3_8, hi41], by rw [hs3_9, hi41], hs3pr, hs3m⟩
    | succ rem'' =>
      have hs3pc : s3.pc = base + 0x314#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x324#64 0x0ff0#64 0x314#64 (by decide)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht9, htpr3, htm3⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3pc hs3_8 hs3_9 ((hs3pr .x18 (by decide)).trans h18)
      exact ⟨_, t, ((hstA.trans hstS).trans hstN).trans hstR, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        htpc, ht8, ht9, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_store_limbs_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x308#64)
    (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658) :
    ∃ st t, Steps image s st st t ∧ st ≤ 1400 ∧
      t.pc = SG_PC_pack_sig + 0x340#64 ∧
      RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psStInitSym psIndepStInit (CodeAt.sub hc.ps 194 3 (by decide)) s hpc (by trivial)
  set s1 := psStInitSym.res.st.toState s (psStInitSym.res.pc.eval s + ((base + 0x308#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x314#64 := by
    rw [SymState.toState_pc]; dsimp only [psStInitSym.res, E.eval]; exact bv_reloc_off base 0x308#64 0x100c#64 0x314#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18] s s1 := regsPreserved_of_sym psPresStInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStInit s _
  obtain ⟨stL, s2, hstL, hstLLe, hs2pc, hs2_8, hs2_9, hs2pr1, hs2m1⟩ :=
    ps_stlimbs_loop_any hc 42 0 rfl (by decide) s1 hs1pc ((hs1pr .x8 (by simp)).trans h8) rfl rfl
  have hs2pr : RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hstA := symRun_reloc psStLastSym psIndepStLast (CodeAt.sub hc.ps 204 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psStLastSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_9]; decide)
  set s3 := psStLastSym.res.st.toState s2 (psStLastSym.res.pc.eval s2 + ((base + 0x330#64) - 0x1000#64))
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 207) := by
    rw [SymState.toState_pc]; dsimp only [psStLastSym.res, E.eval]; exact bv_reloc_off base 0x330#64 0x100c#64 0x33c#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresStLast s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStLast s2 _
  obtain ⟨t, hstS, htpc, htpr3, htm3, _, _⟩ :=
    ps_call_store_le_bytes hc 207 0xeddfe0ef#32 0x1feedc#21 rfl rfl (by decide) s3 hs3pc
      (0x50#64 + BitVec.ofNat 64 2826) (s3.getReg .x11) 3 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs2_8) rfl
      (by rw [SymState.toState_getReg]; rfl)
  exact ⟨_, t, ((hstI.trans hstL).trans hstA).trans hstS, by dsimp only [psStInitSym.res, psStLastSym.res]; omega,
    htpc, hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide))),
    hs2m.trans (fun a ha => (htm3 a ha).trans (hs3m2 a))⟩

/-- Every input reaches the success transfer within the existing packing bounds. -/
theorem packSig_spec_cond {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x0#64)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 45000 ∧ cyc ≤ 55000 ∧
      t.pc = SG_PC_pack_sig + 0x340#64 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside packWrites s t ∧ (Encodable p → readBuffer t 0x50 2829 = encodeSig p) := by
  by_cases hp : Encodable p
  · obtain ⟨st, cyc, t, hst, ht, hc', hpc', hsp, hm, hbuf⟩ := packSig_spec hc p hp s hpc hro hpm
    exact ⟨st, cyc, t, hst, ht, hc', hpc', hsp, hm, fun _ => hbuf⟩
  · obtain ⟨st2, s2, hst2, hst2Le, hs2pc, hs2_8, hs2_19, hs2pr, hs2m, _, _⟩ := ps_fields_spec hc p s hpc hpm
    obtain ⟨s3, hst3, hs3pc, hs3pr, hs3m, _, _⟩ := ps_zlimbs_spec hc.ps s2 hs2pc
    obtain ⟨st4, cyc4, s4, hst4, hst4Le, hcyc4Le, hs4pc, hs4pr, hs4m⟩ := ps_horner_steps_any hc s3 hs3pc ((hs3pr .x19 (by simp)).trans hs2_19)
    have hs4_8 : s4.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658 := (hs4pr .x8 (by decide)).trans ((hs3pr .x8 (by simp)).trans hs2_8)
    obtain ⟨st5, s5, hst5, hst5Le, hs5pc, hs5pr, hs5m⟩ := ps_store_limbs_any hc s4 hs4pc hs4_8
    exact ⟨_, _, s5, ((hst2.trans hst3).trans hst4).trans hst5, by omega, by omega,
      hs5pc, (hs5pr .x2 (by decide)).trans ((hs4pr .x2 (by decide)).trans ((hs3pr .x2 (by decide)).trans (hs2pr .x2 (by decide)))),
      pack_mem hs2m hs3m hs4m hs5m, fun h => absurd h hp⟩

end ShrincsGolfCandidate.M167_2832.Machine.PackSigProof
