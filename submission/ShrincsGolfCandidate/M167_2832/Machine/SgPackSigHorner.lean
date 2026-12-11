import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

/-!
# `M167_2832` `pack_sig` Horner Mixed-Radix Encoding (`SgPackSigHorner.lean`)

Proves `ps_horner_spec` (`CODE_pack_sig[153..212]`): encodes all 181 small digits in
`ADDR_SMALL_DIGS` into 44 32-bit limbs at `ADDR_SMALL_LIMBS` whose `FracCodec.ofLimbs`
equals `FracCodec.encode smallRadList (smallDigitsOf p)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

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
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Pure Mixed-Radix & `muladd_limbs32` Call Helper -/

private theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

private def tailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

private theorem smallRadList_getD_val :
    (∀ k < 10, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 3000000) ∧
    (∀ k, 10 ≤ k → k < 19 → smallRadList.getD k 0 = 176) ∧
    (∀ k, 19 ≤ k → k < 181 → smallRadList.getD k 0 = 148) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 10 < 9 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 10 < 9 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 10 < 9) by omega, ↓reduceIte]
    by_cases h144 : k < 144
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 10 - 9 < 125 by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 10 - 9 < 125 by omega, ↓reduceIte, Option.getD_some, HI_A]
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show ¬ (k - 10 - 9 < 125) by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_MERKLE_UNCARRY, show k - 10 - 9 - 125 < 37 by omega, ↓reduceIte, Option.getD_some, HI_A]

private theorem smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

private theorem smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [smallDigitsOf_len hp]; exact hk)

private theorem tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    tailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [smallDigitsOf_len hp]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

private theorem tailVal_181 (p : ParsedSig) : tailVal p 181 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

private theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
    tailVal p k < 2 ^ (8 * SMALL_BYTES) := by
  have hsub : ∀ {rs xs : List Nat}, FracCodec.valid rs xs = true →
      ∀ j ≤ rs.length, FracCodec.encode (rs.drop j) (xs.drop j) < (rs.drop j).prod ∧
        (rs.drop j).prod ≤ rs.prod := by
    intro rs xs hv; induction rs generalizing xs with
    | nil => cases xs with
      | nil => intro j hj; simp at hj; subst hj; simp
      | cons _ _ => simp [FracCodec.valid] at hv
    | cons r rs ih => cases xs with
      | nil => simp [FracCodec.valid] at hv
      | cons x xs =>
        obtain ⟨hx, hv'⟩ := FracCodec.valid_cons.mp hv
        intro j hj
        cases j with
        | zero => exact ⟨FracCodec.encode_lt (FracCodec.valid_cons.mpr ⟨hx, hv'⟩), le_rfl⟩
        | succ j' =>
          obtain ⟨h1, h2⟩ := ih hv' j' (by simpa using hj)
          refine ⟨h1, le_trans h2 ?_⟩
          rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hsub (smallDigitsOf_valid hp) k (by rw [smallRadList_length]; exact hk)
  exact lt_trans (lt_of_lt_of_le h1.1 h1.2) smallRadList_prod_lt

private theorem ps_call_muladd {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps image s 402 534 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec hc.mal D carry ls hD hcarry s1 hs1pc
    ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
    ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
  have hsp := FracCodec.mulAddLimbs32_spec D ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 D ls carry).1, t,
    Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a), htls, hsp⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h4]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases k with
    | zero =>
      have hev : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).toNat % 2 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_PC_pack_sig]; omega
      have h0 : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).getLsbD 0 = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_zero, hev]; rfl
      rw [h0]; rfl
    | succ k' => simp [hk, show (1#64 : Word).getLsbD (k' + 1) = false by
        rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp]
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ [.x5, .x6, .x7, .x28, .x29] := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]

/-! ### Horner Mixed-Radix Batches (`153..212`) -/

private def psH148Tail : List (BitVec 32) := (CODE_pack_sig.drop 153).take 7
private def psH148Init : List (BitVec 32) := (CODE_pack_sig.drop 161).take 3
private def psH148Body : List (BitVec 32) := (CODE_pack_sig.drop 164).take 16
private def psH148Step : List (BitVec 32) := (CODE_pack_sig.drop 181).take 2
private def psH176Init : List (BitVec 32) := (CODE_pack_sig.drop 183).take 2
private def psH176Body : List (BitVec 32) := (CODE_pack_sig.drop 185).take 14
private def psH176Step : List (BitVec 32) := (CODE_pack_sig.drop 200).take 2
private def psHHeadIni : List (BitVec 32) := (CODE_pack_sig.drop 202).take 3
private def psHHeadBdy : List (BitVec 32) := (CODE_pack_sig.drop 205).take 5
private def psHHeadStp : List (BitVec 32) := (CODE_pack_sig.drop 211).take 2

shrincs_block psH148TailSym := symRun {} psH148Tail 0x1000#64 10
shrincs_block psH148InitSym := symRun {} psH148Init 0x1000#64 6
shrincs_block psH148BodySym := symRun {} psH148Body 0x1000#64 20
shrincs_block psH148StepSym := symRun {} psH148Step 0x1000#64 4
shrincs_block psH176InitSym := symRun {} psH176Init 0x1000#64 6
shrincs_block psH176BodySym := symRun {} psH176Body 0x1000#64 18
shrincs_block psH176StepSym := symRun {} psH176Step 0x1000#64 4
shrincs_block psHHeadIniSym := symRun {} psHHeadIni 0x1000#64 6
shrincs_block psHHeadBdySym := symRun {} psHHeadBdy 0x1000#64 8
shrincs_block psHHeadStpSym := symRun {} psHHeadStp 0x1000#64 4

private theorem psIndepH148Tail : allPcIndep psH148Tail = true := rfl
private theorem psIndepH148Init : allPcIndep psH148Init = true := rfl
private theorem psIndepH148Body : allPcIndep psH148Body = true := rfl
private theorem psIndepH148Step : allPcIndep psH148Step = true := rfl
private theorem psIndepH176Init : allPcIndep psH176Init = true := rfl
private theorem psIndepH176Body : allPcIndep psH176Body = true := rfl
private theorem psIndepH176Step : allPcIndep psH176Step = true := rfl
private theorem psIndepHHeadIni : allPcIndep psHHeadIni = true := rfl
private theorem psIndepHHeadBdy : allPcIndep psHHeadBdy = true := rfl
private theorem psIndepHHeadStp : allPcIndep psHHeadStp = true := rfl

private theorem psPresH148Tail : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH148TailSym.res.st.regs = true := rfl
private theorem psPresH148Init : regFilePreserved [.x9, .x18] psH148InitSym.res.st.regs = true := rfl
private theorem psPresH148Body : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH148BodySym.res.st.regs = true := rfl
private theorem psPresH148Step : regFilePreserved [.x9] psH148StepSym.res.st.regs = true := rfl
private theorem psPresH176Init : regFilePreserved [.x9, .x18] psH176InitSym.res.st.regs = true := rfl
private theorem psPresH176Body : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH176BodySym.res.st.regs = true := rfl
private theorem psPresH176Step : regFilePreserved [.x9] psH176StepSym.res.st.regs = true := rfl
private theorem psPresHHeadIni : regFilePreserved [.x9, .x18] psHHeadIniSym.res.st.regs = true := rfl
private theorem psPresHHeadBdy : regFilePreserved [.x5, .x6, .x10, .x11] psHHeadBdySym.res.st.regs = true := rfl
private theorem psPresHHeadStp : regFilePreserved [.x9] psHHeadStpSym.res.st.regs = true := rfl

private theorem psMemH148Tail : psH148TailSym.res.st.mem = [] := rfl
private theorem psMemH148Init : psH148InitSym.res.st.mem = [] := rfl
private theorem psMemH148Body : psH148BodySym.res.st.mem = [] := rfl
private theorem psMemH148Step : psH148StepSym.res.st.mem = [] := rfl
private theorem psMemH176Init : psH176InitSym.res.st.mem = [] := rfl
private theorem psMemH176Body : psH176BodySym.res.st.mem = [] := rfl
private theorem psMemH176Step : psH176StepSym.res.st.mem = [] := rfl
private theorem psMemHHeadIni : psHHeadIniSym.res.st.mem = [] := rfl
private theorem psMemHHeadBdy : psHHeadBdySym.res.st.mem = [] := rfl
private theorem psMemHHeadStp : psHHeadStpSym.res.st.mem = [] := rfl

private theorem ps_h148_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (j : Nat), j ≤ 39 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x290#64 →
      SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (19 + 4 * (j + 1)) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (148 ^ 4) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 570 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2dc#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 19 := by
  intro j; induction j with
  | zero =>
    intro _ ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 152#64 := by decide
    have hstB := symRun_reloc psH148BodySym psIndepH148Body (CodeAt.sub hc.ps 164 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH148BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psH148BodySym.res.st.toState s (psH148BodySym.res.pc.eval s + ((base + 0x290#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
      rw [SymState.toState_pc]; dsimp only [psH148BodySym.res, E.eval]; exact bv_reloc_off base 0x290#64 0x1040#64 0x2d0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Body s _
    set d0 := (smallDigitsOf p).getD 19 0
    set d1 := (smallDigitsOf p).getD 20 0
    set d2 := (smallDigitsOf p).getD 21 0
    set d3 := (smallDigitsOf p).getD 22 0
    have hd0 : d0 < 148 := by have h := smallDigitsOf_lt_rad hp 19 (by omega); rw [smallRadList_getD_val.2.2 19 (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 148 := by have h := smallDigitsOf_lt_rad hp 20 (by omega); rw [smallRadList_getD_val.2.2 20 (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 148 := by have h := smallDigitsOf_lt_rad hp 21 (by omega); rw [smallRadList_getD_val.2.2 21 (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 148 := by have h := smallDigitsOf_lt_rad hp 22 (by omega); rw [smallRadList_getD_val.2.2 22 (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 148 + d2) * 148 + d1) * 148 + d0
    have hchunkLt : chunk < 148 ^ 4 := by omega
    have htv19 : tailVal p 19 = tailVal p 23 * 148 ^ 4 + chunk := by
      rw [tailVal_step hp 19 (by omega), tailVal_step hp 20 (by omega), tailVal_step hp 21 (by omega), tailVal_step hp 22 (by omega),
        smallRadList_getD_val.2.2 19 (by omega) (by omega), smallRadList_getD_val.2.2 20 (by omega) (by omega),
        smallRadList_getD_val.2.2 21 (by omega) (by omega), smallRadList_getD_val.2.2 22 (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH148BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (ADDR_SMALL_DIGS + 152#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 22) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 21) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 20) from by decide,
        show (ADDR_SMALL_DIGS + 152#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 19) from by decide,
        hdg 22 (by decide), hdg 21 (by decide), hdg 20 (by decide), hdg 19 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hfit : FracCodec.ofLimbs ls * 148 ^ 4 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← htv19]; exact lt_trans (tailVal_lt hp 19 (by decide)) (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 180 0xf31fe0ef#32 0x1fef30#21 rfl rfl (by decide) (148 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH148BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH148StepSym psIndepH148Step (CodeAt.sub hc.ps 181 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH148StepSym.res.st.toState s2 (psH148StepSym.res.pc.eval s2 + ((base + 0x2d4#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2dc#64 := by
      rw [SymState.toState_pc]; dsimp only [psH148StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2d4#64 0x1008#64 0x2dc#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH148Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Step s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv19]⟩
  | succ j' ih =>
    intro hj ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 19 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH148BodySym psIndepH148Body (CodeAt.sub hc.ps 164 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH148BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH148BodySym.res.st.toState s (psH148BodySym.res.pc.eval s + ((base + 0x290#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
      rw [SymState.toState_pc]; dsimp only [psH148BodySym.res, E.eval]; exact bv_reloc_off base 0x290#64 0x1040#64 0x2d0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Body s _
    set d0 := (smallDigitsOf p).getD idx 0
    set d1 := (smallDigitsOf p).getD (idx + 1) 0
    set d2 := (smallDigitsOf p).getD (idx + 2) 0
    set d3 := (smallDigitsOf p).getD (idx + 3) 0
    have hd0 : d0 < 148 := by have h := smallDigitsOf_lt_rad hp idx (by omega); rw [smallRadList_getD_val.2.2 idx (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 148 := by have h := smallDigitsOf_lt_rad hp (idx + 1) (by omega); rw [smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 148 := by have h := smallDigitsOf_lt_rad hp (idx + 2) (by omega); rw [smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 148 := by have h := smallDigitsOf_lt_rad hp (idx + 3) (by omega); rw [smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 148 + d2) * 148 + d1) * 148 + d0
    have hchunkLt : chunk < 148 ^ 4 := by omega
    have htv : tailVal p idx = tailVal p (idx + 4) * 148 ^ 4 + chunk := by
      rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega),
        tailVal_step hp (idx + 2) (by omega), tailVal_step hp (idx + 3) (by omega),
        smallRadList_getD_val.2.2 idx (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega),
        smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH148BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega),
        hdg (idx + 3) (by unfold SMALL_DIGITS; omega), hdg (idx + 2) (by unfold SMALL_DIGITS; omega),
        hdg (idx + 1) (by unfold SMALL_DIGITS; omega), hdg idx (by unfold SMALL_DIGITS; omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hidx4 : idx + 4 = 19 + 4 * (j' + 1 + 1) := by omega
    have hfit : FracCodec.ofLimbs ls * 148 ^ 4 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← hidx4, ← htv]; exact lt_trans (tailVal_lt hp idx (by omega)) (by decide)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 180 0xf31fe0ef#32 0x1fef30#21 rfl rfl (by decide) (148 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH148BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH148StepSym psIndepH148Step (CodeAt.sub hc.ps 181 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH148StepSym.res.st.toState s2 (psH148StepSym.res.pc.eval s2 + ((base + 0x2d4#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x290#64 := by
      rw [SymState.toState_pc]; dsimp only [psH148StepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2d4#64 0x0fbc#64 0x290#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH148Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← hidx4, ← htv])
        (by rw [SymState.toState_getReg]; dsimp only [psH148StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

private theorem ps_h176_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (j : Nat), j ≤ 2 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x2e4#64 →
      SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (10 + 3 * (j + 1)) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (176 ^ 3) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 570 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x328#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 10 := by
  intro j; induction j with
  | zero =>
    intro _ ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + ((((BitVec.ofNat 64 0 <<< ((1#64 : Word).toNat % 64)) + BitVec.ofNat 64 0) + 10#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 80#64 := by decide
    have hstB := symRun_reloc psH176BodySym psIndepH176Body (CodeAt.sub hc.ps 185 14 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH176BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psH176BodySym.res.st.toState s (psH176BodySym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 199) := by
      rw [SymState.toState_pc]; dsimp only [psH176BodySym.res, E.eval]; exact bv_reloc_off base 0x2e4#64 0x1038#64 0x31c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH176Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH176Body s _
    set d0 := (smallDigitsOf p).getD 10 0
    set d1 := (smallDigitsOf p).getD 11 0
    set d2 := (smallDigitsOf p).getD 12 0
    have hd0 : d0 < 176 := by have h := smallDigitsOf_lt_rad hp 10 (by omega); rw [smallRadList_getD_val.2.1 10 (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 176 := by have h := smallDigitsOf_lt_rad hp 11 (by omega); rw [smallRadList_getD_val.2.1 11 (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 176 := by have h := smallDigitsOf_lt_rad hp 12 (by omega); rw [smallRadList_getD_val.2.1 12 (by omega) (by omega)] at h; exact h
    set chunk := (d2 * 176 + d1) * 176 + d0
    have hchunkLt : chunk < 176 ^ 3 := by omega
    have htv10 : tailVal p 10 = tailVal p 13 * 176 ^ 3 + chunk := by
      rw [tailVal_step hp 10 (by omega), tailVal_step hp 11 (by omega), tailVal_step hp 12 (by omega),
        smallRadList_getD_val.2.1 10 (by omega) (by omega), smallRadList_getD_val.2.1 11 (by omega) (by omega),
        smallRadList_getD_val.2.1 12 (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH176BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (ADDR_SMALL_DIGS + 80#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 12) from by decide,
        show (ADDR_SMALL_DIGS + 80#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 11) from by decide,
        show (ADDR_SMALL_DIGS + 80#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 10) from by decide,
        hdg 12 (by decide), hdg 11 (by decide), hdg 10 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hfit : FracCodec.ofLimbs ls * 176 ^ 3 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← htv10]; exact lt_trans (tailVal_lt hp 10 (by decide)) (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 199 0xee5fe0ef#32 0x1feee4#21 rfl rfl (by decide) (176 ^ 3) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH176BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH176StepSym psIndepH176Step (CodeAt.sub hc.ps 200 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH176StepSym.res.st.toState s2 (psH176StepSym.res.pc.eval s2 + ((base + 0x320#64) - 0x1000#64))
    have htpc : t.pc = base + 0x328#64 := by
      rw [SymState.toState_pc]; dsimp only [psH176StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x320#64 0x1008#64 0x328#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH176Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH176Step s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv10]⟩
  | succ j' ih =>
    intro hj ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 10 + 3 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + ((((BitVec.ofNat 64 (j' + 1) <<< ((1#64 : Word).toNat % 64)) + BitVec.ofNat 64 (j' + 1)) + 10#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 2 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptrN : ∀ off : Nat, off ≤ 2 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH176BodySym psIndepH176Body (CodeAt.sub hc.ps 185 14 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH176BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega)⟩)
    set s1 := psH176BodySym.res.st.toState s (psH176BodySym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 199) := by
      rw [SymState.toState_pc]; dsimp only [psH176BodySym.res, E.eval]; exact bv_reloc_off base 0x2e4#64 0x1038#64 0x31c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH176Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH176Body s _
    set d0 := (smallDigitsOf p).getD idx 0
    set d1 := (smallDigitsOf p).getD (idx + 1) 0
    set d2 := (smallDigitsOf p).getD (idx + 2) 0
    have hd0 : d0 < 176 := by have h := smallDigitsOf_lt_rad hp idx (by omega); rw [smallRadList_getD_val.2.1 idx (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 176 := by have h := smallDigitsOf_lt_rad hp (idx + 1) (by omega); rw [smallRadList_getD_val.2.1 (idx + 1) (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 176 := by have h := smallDigitsOf_lt_rad hp (idx + 2) (by omega); rw [smallRadList_getD_val.2.1 (idx + 2) (by omega) (by omega)] at h; exact h
    set chunk := (d2 * 176 + d1) * 176 + d0
    have hchunkLt : chunk < 176 ^ 3 := by omega
    have htv : tailVal p idx = tailVal p (idx + 3) * 176 ^ 3 + chunk := by
      rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega), tailVal_step hp (idx + 2) (by omega),
        smallRadList_getD_val.2.1 idx (by omega) (by omega), smallRadList_getD_val.2.1 (idx + 1) (by omega) (by omega),
        smallRadList_getD_val.2.1 (idx + 2) (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH176BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        hptrOff 2 (by omega), hptrOff 1 (by omega),
        hdg (idx + 2) (by unfold SMALL_DIGITS; omega),
        hdg (idx + 1) (by unfold SMALL_DIGITS; omega), hdg idx (by unfold SMALL_DIGITS; omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hidx3 : idx + 3 = 10 + 3 * (j' + 1 + 1) := by omega
    have hfit : FracCodec.ofLimbs ls * 176 ^ 3 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← hidx3, ← htv]; exact lt_trans (tailVal_lt hp idx (by omega)) (by decide)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 199 0xee5fe0ef#32 0x1feee4#21 rfl rfl (by decide) (176 ^ 3) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH176BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH176StepSym psIndepH176Step (CodeAt.sub hc.ps 200 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH176StepSym.res.st.toState s2 (psH176StepSym.res.pc.eval s2 + ((base + 0x320#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x2e4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH176StepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x320#64 0x0fc4#64 0x2e4#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH176Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH176Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← hidx3, ← htv])
        (by rw [SymState.toState_getReg]; dsimp only [psH176StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

private theorem ps_hhead_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x334#64 →
      RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (k + 1) →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 550 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x354#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 0 := by
  intro k; induction k with
  | zero =>
    intro _ ls s hpc hro hdg hls hval h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 205 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x334#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 210) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x334#64 0x1014#64 0x348#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hr0 := smallRadList_getD_val.1 0 (by decide)
    have hd0 : (smallDigitsOf p).getD 0 0 < smallHeadRad 0 := by
      have h := smallDigitsOf_lt_rad hp 0 (by decide); rw [hr0.1] at h; exact h
    have htv0 : tailVal p 0 = tailVal p 1 * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 := by
      rw [tailVal_step hp 0 (by decide), hr0.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htv0]; exact lt_trans (tailVal_lt hp 0 (by decide)) (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 210 0xeb9fe0ef#32 0x1feeb8#21 rfl rfl (by decide) (smallHeadRad 0) ((smallDigitsOf p).getD 0 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hro.smallHead 0 (by decide))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hdg 0 (by decide))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 211 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x34c#64) - 0x1000#64))
    have htpc : t.pc = base + 0x354#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x34c#64 0x1008#64 0x354#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv0]⟩
  | succ k' ih =>
    intro hk ls s hpc hro hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xffffb0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 205 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega),
                 bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x334#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 210) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x334#64 0x1014#64 0x348#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hrk := smallRadList_getD_val.1 (k' + 1) (by omega)
    have hdk : (smallDigitsOf p).getD (k' + 1) 0 < smallHeadRad (k' + 1) := by
      have h := smallDigitsOf_lt_rad hp (k' + 1) (by omega); rw [hrk.1] at h; exact h
    have htvk : tailVal p (k' + 1) = tailVal p (k' + 2) * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 := by
      rw [tailVal_step hp (k' + 1) (by omega), hrk.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htvk]; exact lt_trans (tailVal_lt hp (k' + 1) (by omega)) (by decide)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 210 0xeb9fe0ef#32 0x1feeb8#21 rfl rfl (by decide) (smallHeadRad (k' + 1)) ((smallDigitsOf p).getD (k' + 1) 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, hsh8]; exact hro.smallHead (k' + 1) (by omega))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hsh8]; exact hdg (k' + 1) (by unfold SMALL_DIGITS; omega))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 211 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x34c#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x334#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x34c#64 0x0fe8#64 0x334#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hro.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; decide))
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← htvk])
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

theorem ps_horner_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x264#64)
    (hro : RodataAt s) (hdg : SmallDigsAt s p)
    (hls : LimbsAt s (List.replicate 44 0)) (hval0 : FracCodec.ofLimbs (List.replicate 44 0) = 0)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 24000 ∧ cyc ≤ 32000 ∧
      t.pc = SG_PC_pack_sig + 0x354#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRadList (smallDigitsOf p) := by
  set base := SG_PC_pack_sig
  -- A. 148^2 tail (d[179], d[180])
  have hstA := symRun_reloc psH148TailSym psIndepH148Tail (CodeAt.sub hc.ps 153 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psH148TailSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set s1 := psH148TailSym.res.st.toState s (psH148TailSym.res.pc.eval s + ((base + 0x264#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 160) := by
    rw [SymState.toState_pc]; dsimp only [psH148TailSym.res, E.eval]; exact bv_reloc_off base 0x264#64 0x101c#64 0x280#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Tail s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Tail s _
  set d179 := (smallDigitsOf p).getD 179 0
  set d180 := (smallDigitsOf p).getD 180 0
  have hd179 : d179 < 148 := by have h := smallDigitsOf_lt_rad hp 179 (by omega); rw [smallRadList_getD_val.2.2 179 (by omega) (by omega)] at h; exact h
  have hd180 : d180 < 148 := by have h := smallDigitsOf_lt_rad hp 180 (by omega); rw [smallRadList_getD_val.2.2 180 (by omega) (by omega)] at h; exact h
  have htv179 : tailVal p 179 = d180 * 148 + d179 := by
    rw [tailVal_step hp 179 (by decide), tailVal_step hp 180 (by decide), tailVal_181,
      smallRadList_getD_val.2.2 179 (by decide) (by decide), smallRadList_getD_val.2.2 180 (by decide) (by decide)]
    dsimp only [d179, d180]; ring
  obtain ⟨ls1, s2, hstM1, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
    ps_call_muladd hc 160 0xf81fe0ef#32 0x1fef80#21 rfl rfl (by decide) (148 ^ 2) (d180 * 148 + d179) (List.replicate 44 0)
      (by decide) (by omega) (by rw [hval0]; omega) s1 hs1pc
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH148TailSym.res, RegFile.get, E.eval]; decide))
      (by rw [SymState.toState_getReg]; dsimp only [psH148TailSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, show (ADDR_SMALL_DIGS + 1440#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 180) from by decide,
            show (ADDR_SMALL_DIGS + 1432#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 179) from by decide,
            hdg 180 (by decide), hdg 179 (by decide)]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
  have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x1800, 0x1960)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  -- B. 40 x 148^4 loop (d[19..178])
  have hstI1 := symRun_reloc psH148InitSym psIndepH148Init (CodeAt.sub hc.ps 161 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH148InitSym.res.st.toState s2 (psH148InitSym.res.pc.eval s2 + ((base + 0x284#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x290#64 := by
    rw [SymState.toState_pc]; dsimp only [psH148InitSym.res, E.eval]; exact bv_reloc_off base 0x284#64 0x100c#64 0x290#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH148Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨ls2, stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3, hs4ls, hs4val⟩ :=
    ps_h148_loop hc p hp 39 le_rfl ls1 s3 hs3pc
      (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
      (by rw [hs2val, hval0, Nat.zero_mul, Nat.zero_add, ← htv179])
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH148InitSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH148InitSym.res, RegFile.get, E.eval]; decide))
      ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  -- C. 3 x 176^3 loop (d[10..18])
  have hstI176 := symRun_reloc psH176InitSym psIndepH176Init (CodeAt.sub hc.ps 183 2 (by decide)) s4 hs4pc (by trivial)
  set s5 := psH176InitSym.res.st.toState s4 (psH176InitSym.res.pc.eval s4 + ((base + 0x2dc#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x2e4#64 := by
    rw [SymState.toState_pc]; dsimp only [psH176InitSym.res, E.eval]; exact bv_reloc_off base 0x2dc#64 0x1008#64 0x2e4#64 (by decide)
  have hs5pr4 : RegsPreserved [.x9, .x18] s4 s5 := regsPreserved_of_sym psPresH176Init s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemH176Init s4 _
  have hs5m : MemEqOutside [(0x1800, 0x1960)] s s5 := fun a ha => (hs5m4 a).trans (hs4m a ha)
  have hs5pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s5 := hs4pr.sgComp (hs5pr4.sgWeaken (by decide))
  obtain ⟨ls4, stC, cycC, s8, hstC, hstCLe, hcycCLe, hs8pc, hs8pr5, hs8m5, hs8ls, hs8val⟩ :=
    ps_h176_loop hc p hp 2 le_rfl ls2 s5 hs5pc
      (hdg.of_memEqOutside hs5m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs4ls.1, hs4ls.2.1, fun i hi => (hs5m4 _).trans (hs4ls.2.2 i hi)⟩
      hs4val
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH176InitSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH176InitSym.res, RegFile.get, E.eval]; decide))
      ((hs5pr .x19 (by decide)).trans h19)
  have hs8m : MemEqOutside [(0x1800, 0x1960)] s s8 := hs5m.trans hs8m5
  have hs8pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s8 := hs5pr.sgComp (hs8pr5.sgWeaken (by decide))
  -- D. 10 head radices loop (d[0..9])
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 202 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x328#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x334#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x328#64 0x100c#64 0x334#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1960)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s9 := hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨ls', stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9, htls', htval'⟩ :=
    ps_hhead_loop hc p hp 9 le_rfl ls4 s9 hs9pc
      (hro.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; decide))
      (hdg.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs8ls.1, hs8ls.2.1, fun i hi => (hs9m8 _).trans (hs8ls.2.2 i hi)⟩
      hs8val
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psHHeadIniSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psHHeadIniSym.res, RegFile.get, E.eval]; decide))
      ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨ls', _, _, t, (((((hstA.trans hstM1).trans hstI1).trans hstB).trans hstI176).trans hstC).trans (hstI2.trans hstE),
    by dsimp only [psH148TailSym.res, psH148InitSym.res, psH176InitSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH148TailSym.res, psH148InitSym.res, psH176InitSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9, htls', htval'⟩

private theorem ps_call_muladd_any {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) :
    ∃ t : MachineState,
      Steps image s 402 534 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm⟩ := muladdLimbs32_steps_any hc.mal s1 hs1pc
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a)⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (SG_PC_pack_sig + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega])
    rw [h4]; exact bv_ret_align hc.ps (idx + 1)
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; simp)
    rw [htpr r (fun h => hr (by revert h; cases r <;> decide)), hs1r r hr1]

private theorem ps_h148_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (j : Nat), j ≤ 39 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x290#64 →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 565 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2dc#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h19
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 152#64 := by decide
    have hstB := symRun_reloc psH148BodySym psIndepH148Body (CodeAt.sub hc.ps 164 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH148BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h19, h9, hptrEq]; decide)
    set s1 := psH148BodySym.res.st.toState s (psH148BodySym.res.pc.eval s + ((base + 0x290#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
      rw [SymState.toState_pc]; dsimp only [psH148BodySym.res, E.eval]; exact bv_reloc_off base 0x290#64 0x1040#64 0x2d0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 180 0xf31fe0ef#32 0x1fef30#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH148StepSym psIndepH148Step (CodeAt.sub hc.ps 181 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH148StepSym.res.st.toState s2 (psH148StepSym.res.pc.eval s2 + ((base + 0x2d4#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2dc#64 := by
      rw [SymState.toState_pc]; dsimp only [psH148StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2d4#64 0x1008#64 0x2dc#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH148Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Step s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega, by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ j' ih =>
    intro hj s hpc h9 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 19 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add, show 8 * idx + 8 * off = 8 * (idx + off) by omega])
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH148BodySym psIndepH148Body (CodeAt.sub hc.ps 164 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH148BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq, show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH148BodySym.res.st.toState s (psH148BodySym.res.pc.eval s + ((base + 0x290#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
      rw [SymState.toState_pc]; dsimp only [psH148BodySym.res, E.eval]; exact bv_reloc_off base 0x290#64 0x1040#64 0x2d0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 180 0xf31fe0ef#32 0x1fef30#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH148StepSym psIndepH148Step (CodeAt.sub hc.ps 181 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH148StepSym.res.st.toState s2 (psH148StepSym.res.pc.eval s2 + ((base + 0x2d4#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x290#64 := by
      rw [SymState.toState_pc]; dsimp only [psH148StepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2d4#64 0x0fbc#64 0x290#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH148Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psH148StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega, by dsimp only [psH148BodySym.res, psH148StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_h176_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (j : Nat), j ≤ 2 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x2e4#64 →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 565 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x328#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h19
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + ((((BitVec.ofNat 64 0 <<< ((1#64 : Word).toNat % 64)) + BitVec.ofNat 64 0) + 10#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 80#64 := by decide
    have hstB := symRun_reloc psH176BodySym psIndepH176Body (CodeAt.sub hc.ps 185 14 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH176BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h19, h9, hptrEq]; decide)
    set s1 := psH176BodySym.res.st.toState s (psH176BodySym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 199) := by
      rw [SymState.toState_pc]; dsimp only [psH176BodySym.res, E.eval]; exact bv_reloc_off base 0x2e4#64 0x1038#64 0x31c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH176Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH176Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 199 0xee5fe0ef#32 0x1feee4#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH176StepSym psIndepH176Step (CodeAt.sub hc.ps 200 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH176StepSym.res.st.toState s2 (psH176StepSym.res.pc.eval s2 + ((base + 0x320#64) - 0x1000#64))
    have htpc : t.pc = base + 0x328#64 := by
      rw [SymState.toState_pc]; dsimp only [psH176StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x320#64 0x1008#64 0x328#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH176Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH176Step s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega, by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ j' ih =>
    intro hj s hpc h9 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 10 + 3 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + ((((BitVec.ofNat 64 (j' + 1) <<< ((1#64 : Word).toNat % 64)) + BitVec.ofNat 64 (j' + 1)) + 10#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 2 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add, show 8 * idx + 8 * off = 8 * (idx + off) by omega])
    have hptrN : ∀ off : Nat, off ≤ 2 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH176BodySym psIndepH176Body (CodeAt.sub hc.ps 185 14 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH176BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega)⟩)
    set s1 := psH176BodySym.res.st.toState s (psH176BodySym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 199) := by
      rw [SymState.toState_pc]; dsimp only [psH176BodySym.res, E.eval]; exact bv_reloc_off base 0x2e4#64 0x1038#64 0x31c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH176Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH176Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 199 0xee5fe0ef#32 0x1feee4#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH176StepSym psIndepH176Step (CodeAt.sub hc.ps 200 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH176StepSym.res.st.toState s2 (psH176StepSym.res.pc.eval s2 + ((base + 0x320#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x2e4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH176StepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x320#64 0x0fc4#64 0x2e4#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH176Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH176Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psH176StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega, by dsimp only [psH176BodySym.res, psH176StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_hhead_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x334#64 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 550 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x354#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro k; induction k with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 205 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x334#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 210) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x334#64 0x1014#64 0x348#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 210 0xeb9fe0ef#32 0x1feeb8#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 211 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x34c#64) - 0x1000#64))
    have htpc : t.pc = base + 0x354#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x34c#64 0x1008#64 0x354#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ k' ih =>
    intro hk s hpc h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [show (3#64 : Word).toNat % 64 = 3 from rfl]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xffffb0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 205 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega), bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x334#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 210) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x334#64 0x1014#64 0x348#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 210 0xeb9fe0ef#32 0x1feeb8#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 211 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x34c#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x334#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x34c#64 0x0fe8#64 0x334#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

theorem ps_horner_steps_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x264#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 24000 ∧ cyc ≤ 32000 ∧
      t.pc = SG_PC_pack_sig + 0x354#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  set base := SG_PC_pack_sig
  have hstA := symRun_reloc psH148TailSym psIndepH148Tail (CodeAt.sub hc.ps 153 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psH148TailSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set s1 := psH148TailSym.res.st.toState s (psH148TailSym.res.pc.eval s + ((base + 0x264#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 160) := by
    rw [SymState.toState_pc]; dsimp only [psH148TailSym.res, E.eval]; exact bv_reloc_off base 0x264#64 0x101c#64 0x280#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH148Tail s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH148Tail s _
  obtain ⟨s2, hstM1, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 160 0xf81fe0ef#32 0x1fef80#21 rfl rfl (by decide) s1 hs1pc
  have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x1800, 0x1960)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hstI1 := symRun_reloc psH148InitSym psIndepH148Init (CodeAt.sub hc.ps 161 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH148InitSym.res.st.toState s2 (psH148InitSym.res.pc.eval s2 + ((base + 0x284#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x290#64 := by
    rw [SymState.toState_pc]; dsimp only [psH148InitSym.res, E.eval]; exact bv_reloc_off base 0x284#64 0x100c#64 0x290#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH148Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH148Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3⟩ := ps_h148_loop_any hc 39 le_rfl s3 hs3pc rfl ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  have hstI176 := symRun_reloc psH176InitSym psIndepH176Init (CodeAt.sub hc.ps 183 2 (by decide)) s4 hs4pc (by trivial)
  set s5 := psH176InitSym.res.st.toState s4 (psH176InitSym.res.pc.eval s4 + ((base + 0x2dc#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x2e4#64 := by
    rw [SymState.toState_pc]; dsimp only [psH176InitSym.res, E.eval]; exact bv_reloc_off base 0x2dc#64 0x1008#64 0x2e4#64 (by decide)
  have hs5pr4 : RegsPreserved [.x9, .x18] s4 s5 := regsPreserved_of_sym psPresH176Init s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemH176Init s4 _
  have hs5m : MemEqOutside [(0x1800, 0x1960)] s s5 := fun a ha => (hs5m4 a).trans (hs4m a ha)
  have hs5pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s5 := hs4pr.sgComp (hs5pr4.sgWeaken (by decide))
  obtain ⟨stC, cycC, s8, hstC, hstCLe, hcycCLe, hs8pc, hs8pr5, hs8m5⟩ := ps_h176_loop_any hc 2 le_rfl s5 hs5pc rfl ((hs5pr .x19 (by decide)).trans h19)
  have hs8m : MemEqOutside [(0x1800, 0x1960)] s s8 := hs5m.trans hs8m5
  have hs8pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s8 := hs5pr.sgComp (hs8pr5.sgWeaken (by decide))
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 202 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x328#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x334#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x328#64 0x100c#64 0x334#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1960)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s9 := hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9⟩ := ps_hhead_loop_any hc 9 le_rfl s9 hs9pc rfl rfl ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨_, _, t, (((((hstA.trans hstM1).trans hstI1).trans hstB).trans hstI176).trans hstC).trans (hstI2.trans hstE),
    by dsimp only [psH148TailSym.res, psH148InitSym.res, psH176InitSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH148TailSym.res, psH148InitSym.res, psH176InitSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner
