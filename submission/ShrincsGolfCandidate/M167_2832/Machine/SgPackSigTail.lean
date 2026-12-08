import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.SmallMix
import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

/-!
# `M167_2832` `pack_sig` Merkle-Digit Loop (`SgPackSigTail.lean`)

Pure facts about the digit list, the call of `muladd_limbs32`, and `ps_mix_spec` (`CODE_pack_sig[151..158]`): the
37 Merkle digits `180..144`, one at a time, radix 67.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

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
open ShrincsGolfCandidate.M167_2832.Machine.SmallMix

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Pure Mixed-Radix & `muladd_limbs32` Call Helper -/

theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

def tailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

theorem smallRadList_getD_val :
    (∀ k < 11, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 1248709) ∧
    (∀ k, 11 ≤ k → k < 16 → smallRadList.getD k 0 = 141) ∧
    (∀ k, 16 ≤ k → k < 144 → smallRadList.getD k 0 = 134) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 11 < 5 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 11 < 5 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 11 < 5) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 11 - 5 < 128 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 11 - 5 < 128 by omega, ↓reduceIte, Option.getD_some, HI_A]

theorem smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

theorem smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [smallDigitsOf_len hp]; exact hk)

theorem tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    tailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [smallDigitsOf_len hp]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

theorem tailVal_181 (p : ParsedSig) : tailVal p 181 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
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

/-- One `jal muladd_limbs32`. The value part is conditional, so the same lemma serves the untracked run. -/
theorem ps_call_muladd_cond {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcd : CodeAt image base code) (hmal : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (D carry : Nat) (ls : List Nat) (good : Prop)
    (hgood : good → D ≤ 2 ^ 32 ∧ carry < 2 ^ 32 ∧ FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44) ∧
      s.getReg .x10 = BitVec.ofNat 64 D ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ LimbsAt s ls) :
    ∃ t : MachineState,
      Steps image s 403 535 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (good → ∃ ls', LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry) := by
  have hjal := sg_jal hcd idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hret : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (base + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega])
    rw [h4]; exact bv_ret_align hcd (idx + 1)
  have hregs : ∀ t : MachineState, RegsPreserved [.x5, .x6, .x7, .x28, .x29] s1 t →
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t := fun t htpr r hr => by
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r hne1]
  by_cases hg : good
  · obtain ⟨hD, hcarry, hfit, ha0, ha1, hls⟩ := hgood hg
    obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec hmal D carry ls hD hcarry s1 hs1pc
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
    exact ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hret, hregs t htpr,
      fun a ha => (htm a ha).trans (hs1m a), fun _ => ⟨_, htls, hsp⟩⟩
  · obtain ⟨t, hst, htpc, htpr, htm⟩ := muladdLimbs32_steps_any hmal s1 hs1pc
    exact ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hret, hregs t htpr,
      fun a ha => (htm a ha).trans (hs1m a), fun h => absurd h hg⟩

/-! ### `CODE_pack_sig[151..158]` -/

private def pmInit : List (BitVec 32) := (CODE_pack_sig.drop 142).take 1
private def pmLd   : List (BitVec 32) := (CODE_pack_sig.drop 143).take 4
private def pmStep : List (BitVec 32) := (CODE_pack_sig.drop 148).take 2

shrincs_block pmInitSym := symRun {} pmInit 0x1000#64 3
shrincs_block pmLdSym   := symRun {} pmLd   0x1000#64 8
shrincs_block pmStepSym := symRun {} pmStep 0x1000#64 4

private theorem pmIndepInit : allPcIndep pmInit = true := rfl
private theorem pmIndepLd   : allPcIndep pmLd   = true := rfl
private theorem pmIndepStep : allPcIndep pmStep = true := rfl

private theorem pmPresInit : regFilePreserved [.x9] pmInitSym.res.st.regs = true := rfl
private theorem pmPresLd   : regFilePreserved [.x5, .x10, .x11] pmLdSym.res.st.regs = true := rfl
private theorem pmPresStep : regFilePreserved [.x9] pmStepSym.res.st.regs = true := rfl

private theorem pmMemInit : pmInitSym.res.st.mem = [] := rfl
private theorem pmMemLd   : pmLdSym.res.st.mem = [] := rfl
private theorem pmMemStep : pmStepSym.res.st.mem = [] := rfl

/-- What a tracked run knows before and after each digit. -/
def TailGood (p : ParsedSig) (k : Nat) (s : MachineState) : Prop :=
  Encodable p ∧ SmallDigsAt s p ∧ ∃ ls, LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p k

private theorem smallDigsAt_limbs {s t : MachineState} {p : ParsedSig} (h : SmallDigsAt s p)
    (hm : MemEqOutside [(0x1800, 0x1960)] s t) : SmallDigsAt t p :=
  h.of_memEqOutside hm (fun r hr => by simp at hr; subst hr; right; decide)

private theorem LimbsAt.of_memEq {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls)
    (hm : ∀ a, t.getMem a = s.getMem a) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _).trans (h.2.2 i hi)⟩

/-- Pass `[152..158]` for digit `144 + j`. -/
private theorem ps_mix_step {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (j : Nat) (hj : j < 37) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 143))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 j) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 409 541 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 0 < j then 143 else 150)) ∧
      t.getReg .x9 = BitVec.ofNat 64 j + 0xffffffffffffffff#64 ∧
      RegsPreserved (.x9 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p (144 + (j + 1)) s → TailGood p (144 + j) t) := by
  set base := SG_PC_pack_sig
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hrad := merkleRad_eq j hj
  -- `[152..155]` load the digit
  have hptr : ADDR_SMALL_DIGS + (BitVec.ofNat 64 j <<< ((3#64 : Word).toNat % 64)) + 1152#64 =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j)) := by
    rw [BitVec.add_assoc]; refine congrArg (ADDR_SMALL_DIGS + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hptrN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j))).toNat = 0x1a00 + 8 * (144 + j) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have hstL := symRun_reloc pmLdSym pmIndepLd (CodeAt.sub hc.ps 143 4 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, pmLdSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [h19, h9, hptr]
        exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
  set s3 := pmLdSym.res.st.toState s _ with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 147) := by
    simp only [hs3, SymState.toState_pc, pmLdSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hs3pr2 : RegsPreserved [.x5, .x10, .x11] s s3 := regsPreserved_of_sym pmPresLd s _
  have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3, SymState.memEq_of_nil pmMemLd]
  have htv : Encodable p → tailVal p (144 + j) =
      tailVal p (144 + (j + 1)) * 67 + (smallDigitsOf p).getD (144 + j) 0 := fun hp => by
    rw [tailVal_step hp (144 + j) (by omega), hrad, ← Nat.add_assoc, Nat.add_comm, Nat.mul_comm]
  obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p (144 + (j + 1)) s →
      LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p (144 + (j + 1)) := by
    by_cases hg : TailGood p (144 + (j + 1)) s
    · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hg⟩
  obtain ⟨s4, hstM, hs4pc, hs4pr3, hs4m3, hs4G⟩ :=
    ps_call_muladd_cond hc.ps hc.mal 147 0x8b0ff0ef#32 0x1ff0b0#21 rfl rfl (by decide) s3 hs3pc
      67 ((smallDigitsOf p).getD (144 + j) 0) ls (TailGood p (144 + (j + 1)) s) (fun hg => by
        obtain ⟨hl, hval⟩ := hls hg
        have hlt := smallDigitsOf_lt_rad hg.1 (144 + j) (by omega)
        rw [hrad] at hlt
        refine ⟨by omega, by omega, ?_, by rw [hs3, SymState.toState_getReg]; rfl, ?_, LimbsAt.of_memEq hl hs3m⟩
        · rw [hval, ← htv hg.1]; exact lt_trans (tailVal_lt hg.1 (144 + j) (by omega)) (by decide)
        · rw [hs3, SymState.toState_getReg]; dsimp only [pmLdSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, h9, hptr]
          exact hg.2.1 (144 + j) (by unfold SMALL_DIGITS; omega))
  have hs4pr : RegsPreserved callerClob s s4 :=
    (hs3pr2.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
  have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := fun a ha => (hs4m3 a ha).trans (hs3m a)
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 j := (hs4pr .x9 (by decide)).trans h9
  -- `[157..158]` next digit
  have hstS := symRun_reloc pmStepSym pmIndepStep (CodeAt.sub hc.ps 148 2 (by decide)) s4 hs4pc (by trivial)
  set t := pmStepSym.res.st.toState s4 _ with ht
  have htpr4 : RegsPreserved [.x9] s4 t := regsPreserved_of_sym pmPresStep s4 _
  have htm4 : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil pmMemStep s4 _
  have htm : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm4 a).trans (hs4m a ha)
  refine ⟨t, Steps.of_eq ((hstL.trans hstM).trans hstS) rfl rfl, ?_, ?_,
    (hs4pr.sgWeaken (by decide)).sgComp (htpr4.sgWeaken (by decide)), htm, fun hg => ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [pmStepSym.res]
    cases j with
    | zero =>
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs4_9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    | succ j' =>
      have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
        rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
          BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs4_9, hdec9]; exact bv_not_slt_zero (by omega)),
        if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [pmStepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs4_9]
  · obtain ⟨ls', hl', hv'⟩ := hs4G hg
    exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htm, ls', LimbsAt.of_memEq hl' htm4, by rw [hv', (hls hg).2, ← htv hg.1]⟩

/-- Loop `[152..158]`: digits `144 + j .. 144`. -/
private theorem ps_mix_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (j : Nat), j < 37 → ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 143) →
      s.getReg .x9 = BitVec.ofNat 64 j → s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (409 * (j + 1)) (541 * (j + 1)) t ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 150) ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        (TailGood p (144 + (j + 1)) s → TailGood p 144 t) := by
  intro j; induction j with
  | zero =>
    intro hj s hpc h9 h19
    obtain ⟨t, hst, htpc, _, htpr, htm, hG⟩ := ps_mix_step hc p 0 hj s hpc h9 h19
    exact ⟨t, hst, by simpa using htpc, htpr, htm, hG⟩
  | succ j ih =>
    intro hj s hpc h9 h19
    obtain ⟨u, hst, hupc, hu9, hupr, hum, hG⟩ := ps_mix_step hc p (j + 1) hj s hpc h9 h19
    have hdec9 : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
      rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from (bv_ofNat_add j 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨t, hst', htpc, htpr, htm, hG'⟩ := ih (by omega) u (by simpa using hupc)
      (hu9.trans hdec9) ((hupr .x19 (by decide)).trans h19)
    exact ⟨t, Steps.of_eq (hst.trans hst') (by omega) (by omega), htpc, hupr.sgComp htpr, hum.trans htm,
      fun h => hG' (hG h)⟩

/-- `CODE_pack_sig[151..158]`. The value part is conditional, so the same lemma serves the untracked run. -/
theorem ps_mix_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x238#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 15134 20018 t ∧
      t.pc = SG_PC_pack_sig + 0x258#64 ∧
      RegsPreserved (.x9 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p 181 s → TailGood p 144 t) := by
  have hstI := symRun_reloc pmInitSym pmIndepInit (CodeAt.sub hc.ps 142 1 (by decide)) s hpc (by trivial)
  set s1 := pmInitSym.res.st.toState s (pmInitSym.res.pc.eval s + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 142)) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 143) := by
    rw [SymState.toState_pc]; dsimp only [pmInitSym.res, E.eval]; decide
  have hs1pr : RegsPreserved [.x9] s s1 := regsPreserved_of_sym pmPresInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pmMemInit s _
  obtain ⟨t, hst, htpc, htpr, htm1, hG⟩ := ps_mix_loop hc p 36 (by decide) s1 hs1pc
    (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [pmInitSym.res, RegFile.get, E.eval]; decide))
    ((hs1pr .x19 (by simp)).trans h19)
  refine ⟨t, Steps.of_eq (hstI.trans hst) rfl rfl, htpc, (hs1pr.sgWeaken (by decide)).sgComp htpr,
    fun a ha => (htm1 a ha).trans (hs1m a), fun hg => ?_⟩
  obtain ⟨hp, hd, ls, hl, hv⟩ := hg
  exact hG ⟨hp, fun k hk => (hs1m _).trans (hd k hk), ls, LimbsAt.of_memEq hl hs1m, hv⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
