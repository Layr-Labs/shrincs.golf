import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

/-!
# `M167_2832` HT Sign Layer Tail Shard (`SgHtSignTail.lean`)

Proves the three pure-`Steps` tail routines of `ht_sign` (`CODE_ht_sign`):
- `hs_copy_auth_spec` (`165..182`): copies `SG_AUTH[1..H-1] → NARR[htMerkleNarrOff ly ..]`
- `hs_l3_auth_spec` (`185..203`): copies `L3_HEAP` auth `[1..7] → NARR[163..170]` (`l3Heap.authMid lf`)
- `hs_split_chains_spec` (`204..236`): splits `SG_CHAINS[0..L-1]` by `s1i = step1Idx ly wdigs`
  into `NARR[1+ly]` and `NARR[htChainNarrOff ly ..]`, matching `Scheme.splitStep1Chain`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem tail_xor_one_lt_even {x m : Nat} (hxm : x < 2 * m) : x ^^^ 1 < 2 * m := by
  have h : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_zero]
      by_cases hp : x % 2 = 0
      · simp [hp, Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]; omega
      · simp [hp, Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]; omega
    | succ k' =>
      have h1 : (1 : Nat).testBit (k' + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ]
      by_cases hp : x % 2 = 0
      · rw [if_pos hp, Nat.testBit_succ, show (x + 1) / 2 = x / 2 by omega]
      · rw [if_neg hp, Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega]
  rw [h]; split_ifs <;> omega

private theorem tail_bv_xor_one (x : Nat) (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor]

/-! ### Symbolic Blocks (`165..236`) -/

private def hsCaInit  : List (BitVec 32) := (CODE_ht_sign.drop 165).take 7
private def hsCaBody  : List (BitVec 32) := (CODE_ht_sign.drop 172).take 10
private def hsL3AInit : List (BitVec 32) := (CODE_ht_sign.drop 185).take 6
private def hsL3ABody : List (BitVec 32) := (CODE_ht_sign.drop 191).take 13
private def hsScSetup : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 0).take 12
private def hsScCopyA : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 12).take 8
private def hsScBrB   : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 20).take 2
private def hsScCopyB : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 22).take 8
private def hsScInit2 : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 30).take 4
private def hsScChk1  : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 34).take 1
private def hsScChk2  : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 35).take 1
private def hsScCopy  : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 36).take 9
private def hsScNext  : List (BitVec 32) := (CODE_SG_hs_split_chains2.drop 45).take 2

shrincs_block hsCaInitSym  := symRun {} hsCaInit  0x1000#64 10
shrincs_block hsCaBodySym  := symRun {} hsCaBody  0x1000#64 14
shrincs_block hsL3AInitSym := symRun {} hsL3AInit 0x1000#64 10
shrincs_block hsL3ABodySym := symRun {} hsL3ABody 0x1000#64 16
shrincs_block hsScSetupSym := symRun {} hsScSetup 0x1000#64 16
shrincs_block hsScCopyASym := symRun {} hsScCopyA 0x1000#64 12
shrincs_block hsScBrBSym   := symRun {} hsScBrB   0x1000#64 5
shrincs_block hsScCopyBSym := symRun {} hsScCopyB 0x1000#64 12
shrincs_block hsScInit2Sym := symRun {} hsScInit2 0x1000#64 8
shrincs_block hsScChk1Sym  := symRun {} hsScChk1  0x1000#64 4
shrincs_block hsScChk2Sym  := symRun {} hsScChk2  0x1000#64 4
shrincs_block hsScCopySym  := symRun {} hsScCopy  0x1000#64 12
shrincs_block hsScNextSym  := symRun {} hsScNext  0x1000#64 5

private theorem hsIndepCaInit  : allPcIndep hsCaInit  = true := rfl
private theorem hsIndepCaBody  : allPcIndep hsCaBody  = true := rfl
private theorem hsIndepL3AInit : allPcIndep hsL3AInit = true := rfl
private theorem hsIndepL3ABody : allPcIndep hsL3ABody = true := rfl
private theorem hsIndepScSetup : allPcIndep hsScSetup = true := rfl
private theorem hsIndepScCopyA : allPcIndep hsScCopyA = true := rfl
private theorem hsIndepScBrB   : allPcIndep hsScBrB   = true := rfl
private theorem hsIndepScCopyB : allPcIndep hsScCopyB = true := rfl
private theorem hsIndepScInit2 : allPcIndep hsScInit2 = true := rfl
private theorem hsIndepScChk1  : allPcIndep hsScChk1  = true := rfl
private theorem hsIndepScChk2  : allPcIndep hsScChk2  = true := rfl
private theorem hsIndepScCopy  : allPcIndep hsScCopy  = true := rfl
private theorem hsIndepScNext  : allPcIndep hsScNext  = true := rfl

private theorem hsPresCaInit  : regFilePreserved [.x5, .x6, .x7] hsCaInitSym.res.st.regs = true := rfl
private theorem hsPresCaBody  : regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30] hsCaBodySym.res.st.regs = true := rfl
private theorem hsPresL3AInit : regFilePreserved [.x5, .x6, .x7, .x28] hsL3AInitSym.res.st.regs = true := rfl
private theorem hsPresL3ABody : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] hsL3ABodySym.res.st.regs = true := rfl
private theorem hsPresScSetup : regFilePreserved [.x5, .x6, .x15, .x28, .x29, .x30, .x31] hsScSetupSym.res.st.regs = true := rfl
private theorem hsPresScCopyA : regFilePreserved [.x7, .x10, .x11, .x12] hsScCopyASym.res.st.regs = true := rfl
private theorem hsPresScBrB   : regFilePreserved [.x31] hsScBrBSym.res.st.regs = true := rfl
private theorem hsPresScCopyB : regFilePreserved [.x7, .x10, .x11, .x12] hsScCopyBSym.res.st.regs = true := rfl
private theorem hsPresScInit2 : regFilePreserved [.x7, .x29] hsScInit2Sym.res.st.regs = true := rfl
private theorem hsPresScChk1  : regFilePreserved [] hsScChk1Sym.res.st.regs = true := rfl
private theorem hsPresScChk2  : regFilePreserved [] hsScChk2Sym.res.st.regs = true := rfl
private theorem hsPresScCopy  : regFilePreserved [.x10, .x11, .x12, .x29, .x31] hsScCopySym.res.st.regs = true := rfl
private theorem hsPresScNext  : regFilePreserved [.x7] hsScNextSym.res.st.regs = true := rfl

private theorem hsMemCaInit  : hsCaInitSym.res.st.mem = [] := rfl
private theorem hsMemL3AInit : hsL3AInitSym.res.st.mem = [] := rfl
private theorem hsMemScSetup : hsScSetupSym.res.st.mem = [] := rfl
private theorem hsMemScBrB   : hsScBrBSym.res.st.mem = [] := rfl
private theorem hsMemScInit2 : hsScInit2Sym.res.st.mem = [] := rfl
private theorem hsMemScChk1  : hsScChk1Sym.res.st.mem = [] := rfl
private theorem hsMemScChk2  : hsScChk2Sym.res.st.mem = [] := rfl
private theorem hsMemScNext  : hsScNextSym.res.st.mem = [] := rfl

/-! ### Part 1: `hs_copy_auth_spec` (`165..182`) -/

private theorem bv_narr_off (idx off : Nat) (hidx : idx < 200) (hoff : off ≤ 16) :
    (ADDR_NARR + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega

private theorem bv_narr_shift (idx : Nat) (hidx : idx < 200) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]; omega

private theorem hs_ca_loop {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (H dstOff : Nat) (auth : List Node)
    (hH : 2 ≤ H ∧ H ≤ 10) (hdst : dstOff + H ≤ 180) (hauthLen : auth.length = H) :
    ∀ (rem k : Nat), k + rem = H → 1 ≤ k →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x2d8#64 else 0x2b0#64) →
        s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (k - 1))) →
        s.getReg .x6 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * k) →
        s.getReg .x7 = BitVec.ofNat 64 k →
        s.getReg .x8 = BitVec.ofNat 64 H →
        NodeArrayAt s ADDR_SG_AUTH H auth →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (k - 1) ((auth.drop 1).take (k - 1)) →
        ∃ t : MachineState,
          Steps image s (10 * rem) (10 * rem) t ∧
          t.pc = SG_PC_ht_sign + 0x2d8#64 ∧
          RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (k - 1)), 0x2000 + 32 * (dstOff + (H - 1)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (H - 1) (auth.drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_sign
  intro rem
  induction rem with
  | zero =>
    intro k hsum hk s hpc _ _ _ _ _ hacc
    have hkH : k = H := by omega
    subst hkH
    simp only [↓reduceIte, Nat.mul_zero] at hpc ⊢
    rw [List.take_of_length_le (by simp [hauthLen])] at hacc
    exact ⟨s, Steps.refl s, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro k hsum hk s hpc h5 h6 h7 h8 hauth hacc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hkLt : k < H := by omega
    have hsrcN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 off).toNat = 0x5c600 + 32 * k + off :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_AUTH]; omega
    have hdstN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (k - 1))) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (dstOff + (k - 1)) + off :=
      fun off ho => bv_narr_off (dstOff + (k - 1)) off (by omega) ho
    have hst := symRun_reloc hsCaBodySym hsIndepCaBody (CodeAt.sub hc 172 10 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, hsCaBodySym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, h6]
          refine ⟨bgsAccessValid8 (by rw [hdstN 16 (by omega)]; omega) (by rw [hdstN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hdstN 8 (by omega)]; omega) (by rw [hdstN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega)
                                  (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hsrcN 16 (by omega)]; omega) (by rw [hsrcN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hsrcN 8 (by omega)]; omega) (by rw [hsrcN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)
                                  (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)⟩)
    set s1 := hsCaBodySym.res.st.toState s (hsCaBodySym.res.pc.eval s + ((base + 0x2b0#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := regsPreserved_of_sym hsPresCaBody s _
    have hs1m : MemEqOutside [(0x2000 + 32 * (dstOff + (k - 1)), 0x2000 + 32 * (dstOff + (k - 1)) + 24)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsCaBodySym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [h5]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (
          dsimp only at h
          (first | rw [hdstN 16 (by omega)] at h | rw [hdstN 8 (by omega)] at h
                 | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)] at h)
          omega))
    have hk1_bv : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1pc : s1.pc = base + (if rem' = 0 then 0x2d8#64 else 0x2b0#64) := by
      rw [SymState.toState_pc]; dsimp only [hsCaBodySym.res]
      by_cases hr0 : rem' = 0
      · rw [if_pos hr0, sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7, h8, hk1_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : H < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2b0#64 0x1028#64 0x2d8#64 (by decide)
      · rw [if_neg hr0, sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7, h8, hk1_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : H < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2b0#64 0x1000#64 0x2b0#64 (by decide)
    have hndSrc := hauth.2 k hkLt
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (k - 1))))
    have hndDst : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (k - 1)))) (auth.getD k 0) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [SymState.toState_getMem]; dsimp only [hsCaBodySym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 16#64 (by decide); simpa using h),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 8#64 (by decide); simpa using h),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]
        dsimp only [E.eval, Addr.eval]; rw [h6]; exact hndSrc.1
      · rw [SymState.toState_getMem]; dsimp only [hsCaBodySym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; exact hne 8#64 16#64 (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5])]
        dsimp only [E.eval, Addr.eval]; rw [h6]; exact hndSrc.2.1
      · rw [SymState.toState_getMem]; dsimp only [hsCaBodySym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5])]
        dsimp only [E.eval, Addr.eval]; rw [h6]; exact hndSrc.2.2
    have htake_eq : (auth.drop 1).take k = (auth.drop 1).take (k - 1) ++ [auth.getD k 0] := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [List.take_succ_eq_append_getElem (by simp [hauthLen]; omega)]
      congr 1; simp [List.getD_eq_getElem?_getD, show auth[k]? = some auth[k] from List.getElem?_eq_getElem (by omega), ← hk1]
    have hacc1 : NodeArrayAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) k ((auth.drop 1).take k) := by
      rw [htake_eq]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs1m (by simp [ADDR_NARR]; omega) (fun r hr => by
          simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * (k - 1) = 32 * (dstOff + (k - 1)) by omega]
          exact hndDst))
    have h5' : s1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + k)) := by
      rw [SymState.toState_getReg]; dsimp only [hsCaBodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have h6' : s1.getReg .x6 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [hsCaBodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h6, BitVec.add_assoc, bv_ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
    have h7' : s1.getReg .x7 = BitVec.ofNat 64 (k + 1) := by
      rw [SymState.toState_getReg]; dsimp only [hsCaBodySym.res, RegFile.get, E.eval, BinOp.eval]; rw [h7, hk1_bv]
    have hauth1 : NodeArrayAt s1 ADDR_SG_AUTH H auth :=
      hauth.of_memEqOutside hs1m (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
        simp at hr; subst hr; left; simp [ADDR_SG_AUTH]; omega)
    obtain ⟨t, hstRec, htpc, htpr, htm, htArr⟩ :=
      ih (k + 1) (by omega) (by omega) s1 hs1pc (by simpa using h5') h6' h7' ((hs1pr .x8 (by simp)).trans h8) hauth1 (by simpa using hacc1)
    refine ⟨t, Steps.of_eq (hst.trans hstRec) (by dsimp only [hsCaBodySym.res]; omega) (by dsimp only [hsCaBodySym.res]; omega),
      htpc, hs1pr.sgComp htpr, ?_, htArr⟩
    exact (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))

theorem hs_copy_auth_spec {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (ly : Nat) (auth : List Node) (hly : ly < 3) (hauthLen : auth.length = htHeight ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x294#64)
    (hro : RodataAt s)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (htHeight ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hauth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly) auth) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 105 ∧ cyc ≤ 105 ∧
      t.pc = SG_PC_ht_sign + 0x330#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + htHeight ly - 1))] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (htHeight ly - 1) (auth.drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  have hH : 2 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hdst : htMerkleNarrOff ly + htHeight ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly (by omega)
  have hmeta120 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64).toNat = RODATA_LO + 128 * ly + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hstI := symRun_reloc hsCaInitSym hsIndepCaInit (CodeAt.sub hc 165 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsCaInitSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h27]; exact bgsAccessValid8 (by rw [hmeta120]; omega) (by rw [hmeta120]; omega))
  set s1 := hsCaInitSym.res.st.toState s (hsCaInitSym.res.pc.eval s + ((base + 0x294#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x2b0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsCaInitSym.res, E.eval]
    exact bv_reloc_off base 0x294#64 0x101c#64 0x2b0#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7] s s1 := regsPreserved_of_sym hsPresCaInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemCaInit s _
  obtain ⟨s2, hstL, hs2pc, hs2pr1, hs2m1, hs2Arr⟩ :=
    hs_ca_loop hc (htHeight ly) (htMerkleNarrOff ly) auth hH hdst hauthLen (htHeight ly - 1) 1 (by omega) le_rfl s1
      (by rw [if_neg (by omega)]; exact hs1pc)
      (by rw [SymState.toState_getReg]; dsimp only [hsCaInitSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sg_sh_5, h27, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          simpa using bv_narr_shift (htMerkleNarrOff ly) (by omega))
      (by rw [SymState.toState_getReg]; dsimp only [hsCaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; rfl)
      ((hs1pr .x8 (by simp)).trans h8)
      (hauth.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by simp [ADDR_SG_AUTH]; omega) (by simp))
      ⟨rfl, fun j hj => by omega⟩
  have hj := Steps.of_j (by rw [CodeAt.fetch_at hc 182 0x0580006f#32 rfl s2 (by rw [hs2pc])]; rfl)
  refine ⟨_, _, s2.setPC (s2.pc + signExtend21 0x58#21), (hstI.trans hstL).trans hj,
    by dsimp only [hsCaInitSym.res]; omega, by dsimp only [hsCaInitSym.res]; omega,
    by dsimp only [MachineState.setPC]; rw [hs2pc]; decide,
    fun r hr => by rw [MachineState.getReg_setPC, hs2pr1 r hr, hs1pr r (by revert hr; cases r <;> decide)],
    fun a ha => by
      rw [MachineState.getMem_setPC, hs2m1 a (fun r hr => by
        simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs1m a],
    hs2Arr.of_memEqOutside (ranges := []) (fun a _ => MachineState.getMem_setPC ..) (by simp [ADDR_NARR]; omega) (by simp)⟩

/-! ### Part 2: `hs_l3_auth_spec` (`185..203`) -/

private theorem hs_l3_auth_loop {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512) :
    ∀ (rem : Nat), rem ≤ 7 →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x330#64 else 0x2fc#64) →
        L3HeapInMem s l3Heap →
        s.getReg .x5 = BitVec.ofNat 64 (2 ^ (8 - (7 - rem)) + lf / 2 ^ (1 + (7 - rem))) →
        s.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (163 + (7 - rem))) →
        s.getReg .x7 = ADDR_L3_HEAP →
        s.getReg .x28 = BitVec.ofNat 64 rem →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) (7 - rem) ((l3Heap.authMid lf).take (7 - rem)) →
        ∃ t : MachineState,
          Steps image s (13 * rem) (13 * rem) t ∧
          t.pc = SG_PC_ht_sign + 0x330#64 ∧
          RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] s t ∧
          MemEqOutside [(0x2000 + 32 * (163 + (7 - rem)), 0x2000 + 32 * 170)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) 7 (l3Heap.authMid lf) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_sign
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ _ _ _ hacc
    simp only [Nat.sub_zero, ↓reduceIte, Nat.mul_zero] at hpc hacc ⊢
    rw [List.take_of_length_le (by simp [L3Heap.authMid])] at hacc
    exact ⟨s, Steps.refl s, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro hrem s hpc hl3 h5 h6 h7 h28 hacc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set j := 7 - (rem' + 1)
    set k := j + 1
    have hj7 : j < 7 := by omega
    have hk_eq : 1 + j = k := by omega
    have hpow_eq : 8 - j = 9 - k := by omega
    have hdiv_lt : lf / 2 ^ k < 2 ^ (9 - k) := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show k + (9 - k) = 9 by omega]; exact hlf
    have hpow_even : 2 ^ (9 - k) = 2 * 2 ^ (8 - k) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hidx_xor : (2 ^ (9 - k) + lf / 2 ^ k) ^^^ 1 = 2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1) := by
      apply Nat.eq_of_testBit_eq; intro b
      cases b with
      | zero =>
        rw [Nat.testBit_xor, hpow_even, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
          Nat.mul_add_mod, Nat.mul_add_mod, ← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_xor]
      | succ b' =>
        have h1 : (1 : Nat).testBit (b' + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
        have hdiv1 : (lf / 2 ^ k ^^^ 1) / 2 = (lf / 2 ^ k) / 2 := by
          apply Nat.eq_of_testBit_eq; intro m
          rw [← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor,
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ (m + 1)), Bool.xor_false]
        rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
          hpow_even, Nat.mul_add_div (by decide), Nat.mul_add_div (by decide), hdiv1]
    have hpow_le256 : 2 ^ (9 - k) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - k ≤ 8)
    have hidx_lt512 : 2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1) < 512 := by
      have : (lf / 2 ^ k) ^^^ 1 < 2 ^ (9 - k) := by rw [hpow_even] at hdiv_lt ⊢; exact tail_xor_one_lt_even hdiv_lt
      omega
    have h5_eq : s.getReg .x5 = BitVec.ofNat 64 (2 ^ (9 - k) + lf / 2 ^ k) := by
      rw [h5, hk_eq, hpow_eq]
    have hxor_bv : BitVec.ofNat 64 (2 ^ (9 - k) + lf / 2 ^ k) ^^^ 1#64 =
        BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) := by
      rw [tail_bv_xor_one _ (by omega), hidx_xor]
    have hsrcA : ∀ off : Nat, off ≤ 16 →
        (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) + BitVec.ofNat 64 (0x50000 + off) =
          ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) + BitVec.ofNat 64 off := by
      intro off ho; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]; omega
    have hsrcN : ∀ off : Nat, off ≤ 16 →
        (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) + BitVec.ofNat 64 off).toNat =
          0x50000 + 32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) + off :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
    have hdstN : ∀ off : Nat, off ≤ 16 →
        (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (163 + j) + off :=
      fun off ho => bv_narr_off (163 + j) off (by omega) ho
    have hst := symRun_reloc hsL3ABodySym hsIndepL3ABody (CodeAt.sub hc 191 13 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, hsL3ABodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sg_sh_5, h5_eq, h6, h7, hxor_bv]
          have h0 : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) =
              ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) := by
            rw [BitVec.add_comm]; simpa [ADDR_L3_HEAP] using hsrcA 0 (by omega)
          have h8 : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) + 8#64 =
              ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) + 8#64 := by rw [h0]
          have h16 : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) + 16#64 =
              ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) + 16#64 := by rw [h0]
          rw [h16, h8, h0]
          refine ⟨bgsAccessValid8 (by rw [hdstN 16 (by omega)]; omega) (by rw [hdstN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hdstN 8 (by omega)]; omega) (by rw [hdstN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega)
                                  (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hsrcN 16 (by omega)]; omega) (by rw [hsrcN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hsrcN 8 (by omega)]; omega) (by rw [hsrcN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)
                                  (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)⟩)
    set s1 := hsL3ABodySym.res.st.toState s (hsL3ABodySym.res.pc.eval s + ((base + 0x2fc#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] s s1 := regsPreserved_of_sym hsPresL3ABody s _
    have hs1m : MemEqOutside [(0x2000 + 32 * (163 + j), 0x2000 + 32 * (163 + j) + 24)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsL3ABodySym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [h6]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (
          dsimp only at h
          (first | rw [hdstN 16 (by omega)] at h | rw [hdstN 8 (by omega)] at h
                 | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)] at h)
          omega))
    have hdec_rem : BitVec.ofNat 64 (rem' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := by
      have h := bv_add_neg_const (BitVec.ofNat 64 (rem' + 1)) 0xffffffffffffffff#64 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.add_sub_cancel] at h; exact h
    have hs1pc : s1.pc = base + (if rem' = 0 then 0x330#64 else 0x2fc#64) := by
      rw [SymState.toState_pc]; dsimp only [hsL3ABodySym.res]
      by_cases hr0 : rem' = 0
      · rw [if_pos hr0, sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h28, hdec_rem, hr0]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2fc#64 0x1034#64 0x330#64 (by decide)
      · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hr0 this
        rw [if_neg hr0, sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h28, hdec_rem]; simp [hne0])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2fc#64 0x1000#64 0x2fc#64 (by decide)
    have hsrcNd : NodeAt s (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) :=
      (hl3.2 k (by omega)).2 _ (by rw [hpow_even] at hdiv_lt ⊢; exact tail_xor_one_lt_even hdiv_lt)
    have h0_eq : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) =
        ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) := by
      rw [BitVec.add_comm]; simpa [ADDR_L3_HEAP] using hsrcA 0 (by omega)
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)))
    have hndDst : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [SymState.toState_getMem]; dsimp only [hsL3ABodySym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h6]; have h := hne 0#64 16#64 (by decide); simpa using h),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h6]; have h := hne 0#64 8#64 (by decide); simpa using h),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h6, BitVec.add_zero])]
        dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, h5_eq, h7, hxor_bv, h0_eq]; exact hsrcNd.1
      · rw [SymState.toState_getMem]; dsimp only [hsL3ABodySym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h6]; exact hne 8#64 16#64 (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h6])]
        dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, h5_eq, h7, hxor_bv, h0_eq]; exact hsrcNd.2.1
      · rw [SymState.toState_getMem]; dsimp only [hsL3ABodySym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h6])]
        dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, h5_eq, h7, hxor_bv, h0_eq]; exact hsrcNd.2.2
    have htake_eq : (l3Heap.authMid lf).take (7 - rem') =
        (l3Heap.authMid lf).take j ++ [(l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0] := by
      have hj1 : 7 - rem' = j + 1 := by omega
      rw [hj1, List.take_succ_eq_append_getElem (by simp [L3Heap.authMid]; omega)]
      simp [L3Heap.authMid, k]
    have hacc1 : NodeArrayAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) (7 - rem') ((l3Heap.authMid lf).take (7 - rem')) := by
      rw [htake_eq, show 7 - rem' = j + 1 by omega]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs1m (by simp [ADDR_NARR]; omega) (fun r hr => by
          simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * 163 + 32 * j = 32 * (163 + j) by omega]
          exact hndDst))
    have h5' : s1.getReg .x5 = BitVec.ofNat 64 (2 ^ (8 - (7 - rem')) + lf / 2 ^ (1 + (7 - rem'))) := by
      rw [SymState.toState_getReg]; dsimp only [hsL3ABodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sg_sh_1, h5_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (by
          have h1 : 2 ^ (8 - (7 - rem')) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 - (7 - rem') ≤ 8)
          have h2 : lf / 2 ^ (1 + (7 - rem')) ≤ lf := Nat.div_le_self _ _
          omega)]
      rw [hpow_even, show 8 - (7 - rem') = 8 - k by omega, show 1 + (7 - rem') = k + 1 by omega,
        Nat.pow_one, Nat.mul_add_div (by decide), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have h6' : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (163 + (7 - rem'))) := by
      rw [SymState.toState_getReg]; dsimp only [hsL3ABodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h6, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have h28' : s1.getReg .x28 = BitVec.ofNat 64 rem' := by
      rw [SymState.toState_getReg]; dsimp only [hsL3ABodySym.res, RegFile.get, E.eval, BinOp.eval]; rw [h28, hdec_rem]
    have hl3_1 : L3HeapInMem s1 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
      ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs1m
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)⟩⟩
    obtain ⟨t, hstRec, htpc, htpr, htm, htArr⟩ :=
      ih (by omega) s1 hs1pc hl3_1 h5' h6' ((hs1pr .x7 (by simp)).trans h7) h28' hacc1
    refine ⟨t, Steps.of_eq (hst.trans hstRec) (by dsimp only [hsL3ABodySym.res]; omega) (by dsimp only [hsL3ABodySym.res]; omega),
      htpc, hs1pr.sgComp htpr, ?_, htArr⟩
    exact (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))

theorem hs_l3_auth_spec {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512) (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x2e4#64)
    (hl3 : L3HeapInMem s l3Heap)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t : MachineState,
      Steps image s 97 97 t ∧
      t.pc = SG_PC_ht_sign + 0x330#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s t ∧
      MemEqOutside [(0x2000 + 32 * 163, 0x2000 + 32 * 170)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) 7 (l3Heap.authMid lf) := by
  set base := SG_PC_ht_sign
  have hstI := symRun_reloc hsL3AInitSym hsIndepL3AInit (CodeAt.sub hc 185 6 (by decide)) s hpc (by trivial)
  set s1 := hsL3AInitSym.res.st.toState s (hsL3AInitSym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x2fc#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL3AInitSym.res, E.eval]
    exact bv_reloc_off base 0x2e4#64 0x1018#64 0x2fc#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := regsPreserved_of_sym hsPresL3AInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemL3AInit s _
  have hl3_1 : L3HeapInMem s1 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
    ⟨(hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).1,
     (hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).2.1,
     (hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).2.2⟩⟩⟩
  obtain ⟨t, hstL, htpc, htpr, htm, htArr⟩ :=
    hs_l3_auth_loop hc l3Heap lf hlf 7 le_rfl s1 (by simpa using hs1pc) hl3_1
      (by rw [SymState.toState_getReg]; dsimp only [hsL3AInitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sg_sh_1, h22]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
      (by rw [SymState.toState_getReg]; dsimp only [hsL3AInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      ⟨rfl, fun j hj => by omega⟩
  exact ⟨t, Steps.of_eq (hstI.trans hstL) (by dsimp only [hsL3AInitSym.res]) (by dsimp only [hsL3AInitSym.res]),
    htpc, (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
    fun a ha => (htm a ha).trans (hs1m a), htArr⟩

/-! ### Part 3: `hs_split_chains_spec` (`CODE_ht_sign[204]` → `CODE_SG_hs_split_chains2`) -/

private def splitPrefix (chs : List Node) (s1a s1b c : Nat) : List Node :=
  ((chs.take c).zipIdx).filterMap (fun (nd, i) => if i = s1a ∨ i = s1b then none else some nd)

private theorem splitPrefix_zero (chs : List Node) (s1a s1b : Nat) : splitPrefix chs s1a s1b 0 = [] := rfl

private theorem splitPrefix_full (ly : Nat) (wdigs : WotsDigits) (chs : List Node) (hlen : chs.length = htL ly) :
    splitPrefix chs (step1Idx ly wdigs) (step1Idx2 ly wdigs) (htL ly) = (splitStep1Chain ly wdigs chs).2 := by
  unfold splitPrefix splitStep1Chain; rw [← hlen, List.take_length]

private theorem splitPrefix_succ {chs : List Node} {s1a s1b c : Nat} (hc : c < chs.length) :
    splitPrefix chs s1a s1b (c + 1) =
      if c = s1a ∨ c = s1b then splitPrefix chs s1a s1b c else splitPrefix chs s1a s1b c ++ [chs.getD c 0] := by
  unfold splitPrefix
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.filterMap_append,
    List.length_take_of_le (Nat.le_of_lt hc)]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
  by_cases hEq : c = s1a ∨ c = s1b
  · simp [hEq]
  · simp [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private theorem splitPrefix_length {chs : List Node} {s1a s1b c : Nat}
    (hne : s1a ≠ s1b) (hc : c ≤ chs.length) :
    (splitPrefix chs s1a s1b c).length = c - (if s1a < c then 1 else 0) - (if s1b < c then 1 else 0) := by
  induction c with
  | zero => simp [splitPrefix_zero]
  | succ c' ih =>
    rw [splitPrefix_succ (by omega)]
    by_cases hEq : c' = s1a ∨ c' = s1b
    · rw [if_pos hEq, ih (by omega)]
      rcases hEq with rfl | rfl <;> split_ifs <;> omega
    · rw [if_neg hEq, List.length_append, List.length_singleton, ih (by omega)]
      split_ifs <;> omega

private theorem hs_sc_loop {image : Image} (hsp2 : CodeAt image SG_PC_hs_split_chains2 CODE_SG_hs_split_chains2)
    (L C s1a s1b dstOff : Nat) (chs : List Node)
    (hL : 2 ≤ L ∧ L ≤ 22) (hC : C = 1 + if s1b < L then 1 else 0)
    (hs1a : s1a < L) (hs1b : s1b ≤ L) (hne : s1a ≠ s1b)
    (hdst : dstOff + L ≤ 180) (hchsLen : chs.length = L) :
    ∀ (rem c : Nat), c + rem = L →
      ∀ (s : MachineState),
        s.pc = SG_PC_hs_split_chains2 + (if rem = 0 then 0xbc#64 else 0x88#64) →
        s.getReg .x6 = BitVec.ofNat 64 s1a →
        s.getReg .x15 = BitVec.ofNat 64 s1b →
        s.getReg .x7 = BitVec.ofNat 64 c →
        s.getReg .x25 = BitVec.ofNat 64 L →
        s.getReg .x28 = ADDR_SG_CHAINS →
        s.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix chs s1a s1b c).length)) →
        SgChainsInMem s chs →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix chs s1a s1b c).length (splitPrefix chs s1a s1b c) →
        ∃ st t,
          Steps image s st st t ∧ st ≤ 13 * rem ∧
          t.pc = SG_PC_hs_split_chains2 + 0xbc#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1a s1b c).length), 0x2000 + 32 * (dstOff + (L - C)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - C) (splitPrefix chs s1a s1b L) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_hs_split_chains2
  intro rem
  induction rem with
  | zero =>
    intro c hsum s hpc _ _ _ _ _ _ _ hacc
    have hcL : c = L := by omega
    subst c
    simp only [↓reduceIte, Nat.mul_zero] at hpc ⊢
    have hlen : (splitPrefix chs s1a s1b L).length = L - C := by
      rw [splitPrefix_length hne (by omega), if_pos hs1a, hC]; split_ifs <;> omega
    rw [hlen] at hacc
    exact ⟨0, s, Steps.refl s, le_rfl, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro c hsum s hpc h6 h15 h7 h25 h28 h29 hchs hacc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hcLt : c < L := by omega
    have hprefLen : (splitPrefix chs s1a s1b c).length = c - (if s1a < c then 1 else 0) - (if s1b < c then 1 else 0) :=
      splitPrefix_length hne (by omega)
    have hstChk1 := symRun_reloc hsScChk1Sym hsIndepScChk1 (CodeAt.sub hsp2 34 1 (by decide)) s hpc (by trivial)
    set s1 := hsScChk1Sym.res.st.toState s (hsScChk1Sym.res.pc.eval s + ((base + 0x88#64) - 0x1000#64))
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym hsPresScChk1 s _ r (by simp)
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemScChk1 s _
    have hc1_bv : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Helper for `hsScNext` (`45..46`) from `sPre` at `base + 0xb4`
    have hrunNext : ∀ (sPre : MachineState) (stPre : Nat),
        Steps image s stPre stPre sPre → stPre ≤ 11 →
        sPre.pc = base + 0xb4#64 →
        RegsPreserved [.x10, .x11, .x12, .x29, .x31] s sPre →
        MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1a s1b c).length),
                       0x2000 + 32 * (dstOff + (splitPrefix chs s1a s1b (c + 1)).length))] s sPre →
        sPre.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix chs s1a s1b (c + 1)).length)) →
        SgChainsInMem sPre chs →
        NodeArrayAt sPre (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix chs s1a s1b (c + 1)).length (splitPrefix chs s1a s1b (c + 1)) →
        ∃ st t, Steps image s st st t ∧ st ≤ 13 * (rem' + 1) ∧ t.pc = base + 0xbc#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1a s1b c).length), 0x2000 + 32 * (dstOff + (L - C)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - C) (splitPrefix chs s1a s1b L) := by
      intro sPre stPre hstPre hstPreLe hpcPre hprPre hmPre h29Pre hchsPre haccPre
      have hstN := symRun_reloc hsScNextSym hsIndepScNext (CodeAt.sub hsp2 45 2 (by decide)) sPre hpcPre (by trivial)
      set sN := hsScNextSym.res.st.toState sPre (hsScNextSym.res.pc.eval sPre + ((base + 0xb4#64) - 0x1000#64))
      have hsNpr : RegsPreserved [.x7] sPre sN := regsPreserved_of_sym hsPresScNext sPre _
      have hsNm : ∀ a, sN.getMem a = sPre.getMem a := SymState.memEq_of_nil hsMemScNext sPre _
      have h7Pre : sPre.getReg .x7 = BitVec.ofNat 64 c := (hprPre .x7 (by simp)).trans h7
      have h25Pre : sPre.getReg .x25 = BitVec.ofNat 64 L := (hprPre .x25 (by simp)).trans h25
      have hsNpc : sN.pc = base + (if rem' = 0 then 0xbc#64 else 0x88#64) := by
        rw [SymState.toState_pc]; dsimp only [hsScNextSym.res]
        by_cases hr0 : rem' = 0
        · rw [if_pos hr0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xb4#64 0x1008#64 0xbc#64 (by decide)
        · rw [if_neg hr0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xb4#64 0x0fd4#64 0x88#64 (by decide)
      have hlen1 : (splitPrefix chs s1a s1b (c + 1)).length ≤ L - C := by
        rw [splitPrefix_length hne (by omega), hC]; split_ifs <;> omega
      have hlen_le : (splitPrefix chs s1a s1b c).length ≤ (splitPrefix chs s1a s1b (c + 1)).length := by
        rw [splitPrefix_length hne (by omega), splitPrefix_length hne (by omega)]; split_ifs <;> omega
      obtain ⟨stR, t, hstR, hstRLe, htpc, htpr, htm, htArr⟩ :=
        ih (c + 1) (by omega) sN hsNpc
          ((hsNpr .x6 (by simp)).trans ((hprPre .x6 (by simp)).trans h6))
          ((hsNpr .x15 (by simp)).trans ((hprPre .x15 (by simp)).trans h15))
          (by rw [SymState.toState_getReg]; dsimp only [hsScNextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h7Pre, hc1_bv])
          ((hsNpr .x25 (by simp)).trans h25Pre)
          ((hsNpr .x28 (by simp)).trans ((hprPre .x28 (by simp)).trans h28))
          ((hsNpr .x29 (by simp)).trans h29Pre)
          (fun j hj => ⟨(hsNm _).trans (hchsPre j hj).1, (hsNm _).trans (hchsPre j hj).2.1, (hsNm _).trans (hchsPre j hj).2.2⟩)
          (haccPre.of_memEqOutside (ranges := []) (fun a _ => hsNm a) (by simp [ADDR_NARR]; omega) (by simp))
      have htm_pre : MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1a s1b (c + 1)).length), 0x2000 + 32 * (dstOff + (L - C)))] sPre t :=
        fun a ha => (htm a ha).trans (hsNm a)
      refine ⟨_, t, (hstPre.trans hstN).trans hstR, by dsimp only [hsScNextSym.res]; omega, htpc,
        ((hprPre.sgWeaken (by decide)).sgComp (hsNpr.sgWeaken (by decide))).sgComp htpr, ?_, htArr⟩
      exact (hmPre.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
        (htm_pre.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
    by_cases hEqa : c = s1a
    · -- Skip `c = s1a` (`beq` taken → `base + 0xb4`)
      have hs1pc : s1.pc = base + 0xb4#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScChk1Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h7, h6, hEqa]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x102c#64 0xb4#64 (by decide)
      have hspEq : splitPrefix chs s1a s1b (c + 1) = splitPrefix chs s1a s1b c := by
        rw [splitPrefix_succ (by omega), if_pos (Or.inl hEqa)]
      exact hrunNext s1 1 (Steps.of_eq hstChk1 (by dsimp only [hsScChk1Sym.res]) (by dsimp only [hsScChk1Sym.res])) (by omega)
        hs1pc (fun r _ => hs1r r) (fun a _ => hs1m a) (by rw [hspEq, hs1r, h29])
        (fun j hj => ⟨(hs1m _).trans (hchs j hj).1, (hs1m _).trans (hchs j hj).2.1, (hs1m _).trans (hchs j hj).2.2⟩)
        (by rw [hspEq]; exact hacc.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by simp [ADDR_NARR]; omega) (by simp))
    · -- Fall through to `beq t2, a5, hs2_next` (`35`)
      have hnea_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 s1a := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEqa this
      have hs1pc : s1.pc = base + 0x8c#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScChk1Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h7, h6]; simp [hnea_bv])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x1004#64 0x8c#64 (by decide)
      have hstChk2 := symRun_reloc hsScChk2Sym hsIndepScChk2 (CodeAt.sub hsp2 35 1 (by decide)) s1 hs1pc (by trivial)
      set s1b' := hsScChk2Sym.res.st.toState s1 (hsScChk2Sym.res.pc.eval s1 + ((base + 0x8c#64) - 0x1000#64))
      have hs1br : ∀ r, s1b'.getReg r = s.getReg r := fun r =>
        (regsPreserved_of_sym hsPresScChk2 s1 _ r (by simp)).trans (hs1r r)
      have hs1bm : ∀ a, s1b'.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil hsMemScChk2 s1 _ a).trans (hs1m a)
      by_cases hEqb : c = s1b
      · -- Skip `c = s1b` (`beq` taken → `base + 0xb4`)
        have hs1bpc : s1b'.pc = base + 0xb4#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScChk2Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h15, hEqb]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x8c#64 0x1028#64 0xb4#64 (by decide)
        have hspEq : splitPrefix chs s1a s1b (c + 1) = splitPrefix chs s1a s1b c := by
          rw [splitPrefix_succ (by omega), if_pos (Or.inr hEqb)]
        exact hrunNext s1b' 2 (Steps.of_eq (hstChk1.trans hstChk2)
            (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res]) (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res])) (by omega)
          hs1bpc (fun r _ => hs1br r) (fun a _ => hs1bm a) (by rw [hspEq, hs1br, h29])
          (fun j hj => ⟨(hs1bm _).trans (hchs j hj).1, (hs1bm _).trans (hchs j hj).2.1, (hs1bm _).trans (hchs j hj).2.2⟩)
          (by rw [hspEq]; exact hacc.of_memEqOutside (ranges := []) (fun a _ => hs1bm a) (by simp [ADDR_NARR]; omega) (by simp))
      · -- Copy `SG_CHAINS[c] → [t4]`, `t4 += 32` (`36..44`)
        have hneb_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 s1b := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEqb this
        have hs1bpc : s1b'.pc = base + 0x90#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScChk2Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h15]; simp [hneb_bv])]
          dsimp only [E.eval]; exact bv_reloc_off base 0x8c#64 0x1004#64 0x90#64 (by decide)
        set wLen := (splitPrefix chs s1a s1b c).length with hwLen
        have hwLen_lt : wLen < L - C := by
          rw [hprefLen, hC]; split_ifs <;> omega
        have hsrc0 : ADDR_SG_CHAINS + (BitVec.ofNat 64 c <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) :=
          bv_outptr_eq ADDR_SG_CHAINS c (by omega)
        have hsrcN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * c + off :=
          fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
        have hdstN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (dstOff + wLen) + off :=
          fun off ho => bv_narr_off (dstOff + wLen) off (by omega) ho
        have hstCp := symRun_reloc hsScCopySym hsIndepScCopy (CodeAt.sub hsp2 36 9 (by decide)) s1b' hs1bpc
          (by dsimp only [Result.obligs, Oblig.all, hsScCopySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [sg_sh_5, hs1br, hs1br, hs1br, h7, h28, h29, hsrc0]
              refine ⟨bgsAccessValid8 (by rw [hdstN 16 (by omega)]; omega) (by rw [hdstN 16 (by omega)]; omega),
                      bgsAccessValid8 (by rw [hdstN 8 (by omega)]; omega) (by rw [hdstN 8 (by omega)]; omega),
                      bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega)
                                      (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)]; omega),
                      bgsAccessValid8 (by rw [hsrcN 16 (by omega)]; omega) (by rw [hsrcN 16 (by omega)]; omega),
                      bgsAccessValid8 (by rw [hsrcN 8 (by omega)]; omega) (by rw [hsrcN 8 (by omega)]; omega),
                      bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)
                                      (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcN 0 (by omega)]; omega)⟩)
        set s2 := hsScCopySym.res.st.toState s1b' (hsScCopySym.res.pc.eval s1b' + ((base + 0x90#64) - 0x1000#64))
        have hs2pc : s2.pc = base + 0xb4#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScCopySym.res, E.eval]
          exact bv_reloc_off base 0x90#64 0x1024#64 0xb4#64 (by decide)
        have hs2pr1 : RegsPreserved [.x10, .x11, .x12, .x29, .x31] s1b' s2 := regsPreserved_of_sym hsPresScCopy s1b' _
        have hs2m1 : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s1b' s2 := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScCopySym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; intro heq; subst heq
            rcases ha _ (List.mem_cons_self ..) with h | h <;> (
              dsimp only at h
              (first | rw [hdstN 16 (by omega)] at h | rw [hdstN 8 (by omega)] at h
                     | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)] at h)
              omega))
        have hspSucc : splitPrefix chs s1a s1b (c + 1) = splitPrefix chs s1a s1b c ++ [chs.getD c 0] := by
          rw [splitPrefix_succ (by omega), if_neg (by intro h; rcases h with h | h; exact hEqa h; exact hEqb h)]
        have hlenSucc : (splitPrefix chs s1a s1b (c + 1)).length = wLen + 1 := by
          rw [hspSucc, List.length_append, List.length_singleton]
        have hsrcNd := hchs c (by omega)
        have hne_d := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)))
        have hndDst : NodeAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen))) (chs.getD c 0) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne_d 0#64 16#64 (by decide); simpa using h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne_d 0#64 8#64 (by decide); simpa using h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29, BitVec.add_zero])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.1
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; exact hne_d 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.1
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.2
        have hs2m : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s s2 :=
          fun a ha => (hs2m1 a ha).trans (hs1bm a)
        have hacc2 : NodeArrayAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (wLen + 1) (splitPrefix chs s1a s1b c ++ [chs.getD c 0]) :=
          nodeArrayAt_append
            (hacc.of_memEqOutside hs2m (by simp [ADDR_NARR]; omega) (fun r hr => by simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
            (nodeArrayAt_singleton (by
              rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * wLen = 32 * (dstOff + wLen) by omega]; exact hndDst))
        refine hrunNext s2 11 (Steps.of_eq ((hstChk1.trans hstChk2).trans hstCp)
            (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res, hsScCopySym.res])
            (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res, hsScCopySym.res])) le_rfl
          hs2pc (fun r hr => (hs2pr1 r hr).trans (hs1br r))
          (hs2m.sgWeaken (fun r hr => by simp at hr; subst hr; rw [hlenSucc]; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
          (by rw [SymState.toState_getReg]; dsimp only [hsScCopySym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs1br, h29, hlenSucc, BitVec.add_assoc, bv_ofNat_add, show 32 * (dstOff + wLen) + 32 = 32 * (dstOff + (wLen + 1)) by omega])
          (fun j hj => (hchs j hj).of_memEqOutside hs2m
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
          (by rw [hlenSucc, hspSucc]; exact hacc2)

theorem hs_split_chains_spec {image : Image}
    (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (hsp2 : CodeAt image SG_PC_hs_split_chains2 CODE_SG_hs_split_chains2)
    (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hly : ly < 4) (hchsLen : chs.length = htL ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x330#64)
    (hro : RodataAt s)
    (hs1a : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hs1b : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly wdigs))
    (hchs : SgChainsInMem s chs)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let (s1Nds, restChs) := splitStep1Chain ly wdigs chs
    ∃ st t,
      Steps image s st st t ∧ st ≤ 325 ∧
      t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * htStep1Off ly, 0x2000 + 32 * (htStep1Off ly + htC ly)),
                    (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - htC ly))] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly)) (htC ly) s1Nds ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - htC ly) restChs := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_hs_split_chains2
  set s1a := step1Idx ly wdigs
  set s1b := step1Idx2 ly wdigs
  have hs1aLt : s1a < htL ly := step1Idx_lt ly wdigs
  have hs1bLe : s1b ≤ htL ly := step1Idx2_le ly wdigs
  have hs1ne : s1a ≠ s1b := step1Idx_ne_step1Idx2 ly wdigs
  have hL : 2 ≤ htL ly ∧ htL ly ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hCeq : htC ly = 1 + if s1b < htL ly then 1 else 0 := by
    by_cases h2 : htC ly = 2
    · rw [h2, if_pos (step1Idx2_lt ly wdigs h2)]
    · have h1 : htC ly = 1 := by rcases htC_eq_one_or_two ly with h | h; exact h; exact absurd h h2
      rw [h1, if_neg (by have := step1Idx2_eq_htL ly wdigs h2; omega)]
  have hs1Off : htStep1Off ly + htC ly ≤ 8 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdst : 8 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hmeta112 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64).toNat = RODATA_LO + 128 * ly + 112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  -- 0. Jump from `CODE_ht_sign[204]` to `SG_PC_hs_split_chains2`
  have hj0 := Steps.of_j (by rw [CodeAt.fetch_at hc 204 0x3b10006f#32 rfl s (by rw [hpc])]; rfl)
  set s0 := s.setPC (s.pc + signExtend21 0xbb0#21)
  have hs0pc : s0.pc = base + 0#64 := by dsimp only [s0, MachineState.setPC]; rw [hpc]; decide
  have hs0r : ∀ r, s0.getReg r = s.getReg r := fun _ => MachineState.getReg_setPC ..
  have hs0m : ∀ a, s0.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC ..
  -- 1. Setup (`0..11`): load s1a, s1b, base addrs, step1 dst ptr
  have hs1a_mem : s0.getMem 0x1310#64 = BitVec.ofNat 64 s1a := by
    rw [hs0m, show (0x1310#64 : Word) = ADDR_WOTS_DIGS + 176#64 from by decide]; exact hs1a
  have hs1b_mem : s0.getMem 0x1318#64 = BitVec.ofNat 64 s1b := by
    rw [hs0m, show (0x1318#64 : Word) = ADDR_WOTS_DIGS + 184#64 from by decide]; exact hs1b
  have hstSet := symRun_reloc hsScSetupSym hsIndepScSetup (CodeAt.sub hsp2 0 12 (by decide)) s0 hs0pc (by trivial)
  set s1aSt := hsScSetupSym.res.st.toState s0 (hsScSetupSym.res.pc.eval s0 + ((base + 0#64) - 0x1000#64))
  have hs1aStpc : s1aSt.pc = base + 0x30#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScSetupSym.res, E.eval]
    exact bv_reloc_off base 0#64 0x1030#64 0x30#64 (by decide)
  have hs1aStpr : RegsPreserved [.x5, .x6, .x15, .x28, .x29, .x30, .x31] s0 s1aSt := regsPreserved_of_sym hsPresScSetup s0 _
  have hs1aStm : ∀ a, s1aSt.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hsMemScSetup s0 _ a).trans (hs0m a)
  have hs1aSt_6 : s1aSt.getReg .x6 = BitVec.ofNat 64 s1a := by
    rw [SymState.toState_getReg]; dsimp only [hsScSetupSym.res, RegFile.get, E.eval, Addr.eval]; exact hs1a_mem
  have hs1aSt_15 : s1aSt.getReg .x15 = BitVec.ofNat 64 s1b := by
    rw [SymState.toState_getReg]; dsimp only [hsScSetupSym.res, RegFile.get, E.eval, Addr.eval]; exact hs1b_mem
  have hs1aSt_28 : s1aSt.getReg .x28 = ADDR_SG_CHAINS := by rw [SymState.toState_getReg]; rfl
  have hs1aSt_30 : s1aSt.getReg .x30 = ADDR_NARR := by rw [SymState.toState_getReg]; rfl
  have hs1aSt_29 : s1aSt.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsScSetupSym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [hs0r, h20]
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  -- 2. Copy s1a (`12..19`)
  have hsrcA0 : ADDR_SG_CHAINS + (BitVec.ofNat 64 s1a <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1a) :=
    bv_outptr_eq ADDR_SG_CHAINS s1a (by omega)
  have hsrcAN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1a) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * s1a + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have hdstAN : ∀ off : Nat, off ≤ 48 → (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * htStep1Off ly + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hstCpA := symRun_reloc hsScCopyASym hsIndepScCopyA (CodeAt.sub hsp2 12 8 (by decide)) s1aSt hs1aStpc
    (by dsimp only [Result.obligs, Oblig.all, hsScCopyASym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, hs1aSt_6, hs1aSt_28, hs1aSt_29, hsrcA0]
        refine ⟨bgsAccessValid8 (by rw [hdstAN 16 (by omega)]; omega) (by rw [hdstAN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hdstAN 8 (by omega)]; omega) (by rw [hdstAN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstAN 0 (by omega)]; omega)
                                (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstAN 0 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsrcAN 16 (by omega)]; omega) (by rw [hsrcAN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsrcAN 8 (by omega)]; omega) (by rw [hsrcAN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcAN 0 (by omega)]; omega)
                                (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcAN 0 (by omega)]; omega)⟩)
  set s1bPre := hsScCopyASym.res.st.toState s1aSt (hsScCopyASym.res.pc.eval s1aSt + ((base + 0x30#64) - 0x1000#64))
  have hs1bPrepc : s1bPre.pc = base + 0x50#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScCopyASym.res, E.eval]
    exact bv_reloc_off base 0x30#64 0x1020#64 0x50#64 (by decide)
  have hs1bPrepr : RegsPreserved [.x7, .x10, .x11, .x12] s1aSt s1bPre := regsPreserved_of_sym hsPresScCopyA s1aSt _
  have hs1bPrem : MemEqOutside [(0x2000 + 32 * htStep1Off ly, 0x2000 + 32 * htStep1Off ly + 24)] s1aSt s1bPre := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScCopyASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hdstAN 16 (by omega)] at h | rw [hdstAN 8 (by omega)] at h
               | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstAN 0 (by omega)] at h)
        omega))
  have hs1aNd_src := hchs s1a (by omega)
  have hneA := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly))
  have hs1bPre_ndA : NodeAt s1bPre (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly)) (chs.getD s1a 0) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsScCopyASym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29]; have h := hneA 0#64 16#64 (by decide); simpa using h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29]; have h := hneA 0#64 8#64 (by decide); simpa using h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29, BitVec.add_zero])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1aSt_6, hs1aSt_28, hsrcA0, hs1aStm]; exact hs1aNd_src.1
    · rw [SymState.toState_getMem]; dsimp only [hsScCopyASym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29]; exact hneA 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1aSt_6, hs1aSt_28, hsrcA0, hs1aStm]; exact hs1aNd_src.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsScCopyASym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1aSt_29])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1aSt_6, hs1aSt_28, hsrcA0, hs1aStm]; exact hs1aNd_src.2.2
  -- 3. Branch on `ly == 2` (`20..21`) + optional copy s1b (`22..29`) → `base + 0x78`
  have hstBrB := symRun_reloc hsScBrBSym hsIndepScBrB (CodeAt.sub hsp2 20 2 (by decide)) s1bPre hs1bPrepc (by trivial)
  set sBr := hsScBrBSym.res.st.toState s1bPre (hsScBrBSym.res.pc.eval s1bPre + ((base + 0x50#64) - 0x1000#64))
  have hsBrpr : RegsPreserved [.x31] s1bPre sBr := regsPreserved_of_sym hsPresScBrB s1bPre _
  have hsBrm : ∀ a, sBr.getMem a = s1bPre.getMem a := SymState.memEq_of_nil hsMemScBrB s1bPre _
  have hs1bPre_20 : s1bPre.getReg .x20 = BitVec.ofNat 64 ly :=
    (hs1bPrepr .x20 (by simp)).trans ((hs1aStpr .x20 (by simp)).trans ((hs0r .x20).trans h20))
  have hs1bPre_6 : s1bPre.getReg .x6 = BitVec.ofNat 64 s1a := (hs1bPrepr .x6 (by simp)).trans hs1aSt_6
  have hs1bPre_15 : s1bPre.getReg .x15 = BitVec.ofNat 64 s1b := (hs1bPrepr .x15 (by simp)).trans hs1aSt_15
  have hs1bPre_28 : s1bPre.getReg .x28 = ADDR_SG_CHAINS := (hs1bPrepr .x28 (by simp)).trans hs1aSt_28
  have hs1bPre_29 : s1bPre.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly) := (hs1bPrepr .x29 (by simp)).trans hs1aSt_29
  have hs1bPre_30 : s1bPre.getReg .x30 = ADDR_NARR := (hs1bPrepr .x30 (by simp)).trans hs1aSt_30
  have hstep1Phase : ∃ st1 sPost1,
      Steps image s1bPre st1 st1 sPost1 ∧ st1 ≤ 10 ∧
      sPost1.pc = base + 0x78#64 ∧
      RegsPreserved [.x7, .x10, .x11, .x12, .x31] s1bPre sPost1 ∧
      MemEqOutside [(0x2000 + 32 * htStep1Off ly, 0x2000 + 32 * (htStep1Off ly + htC ly))] s sPost1 ∧
      NodeArrayAt sPost1 (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly)) (htC ly) (splitStep1Chain ly wdigs chs).1 := by
    by_cases hly2 : ly = 2
    · subst hly2
      have hsBrpc : sBr.pc = base + 0x78#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScBrBSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1bPre_20]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x50#64 0x1028#64 0x78#64 (by decide)
      refine ⟨_, sBr, hstBrB, by dsimp only [hsScBrBSym.res]; omega, hsBrpc,
        hsBrpr.sgWeaken (by decide),
        fun a ha => (hsBrm a).trans ((hs1bPrem a (fun r hr => by
          simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega)).trans (hs1aStm a)),
        ?_⟩
      unfold splitStep1Chain; dsimp only; simp only [htC, ↓reduceIte]
      exact nodeArrayAt_singleton ⟨(hsBrm _).trans hs1bPre_ndA.1, (hsBrm _).trans hs1bPre_ndA.2.1, (hsBrm _).trans hs1bPre_ndA.2.2⟩
    · have hC2 : htC ly = 2 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 3 by omega) with rfl | rfl | rfl <;> decide
      have hs1bLt : s1b < htL ly := step1Idx2_lt ly wdigs hC2
      have hne2 : BitVec.ofNat 64 ly ≠ 2#64 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 3 by omega) with rfl | rfl | rfl <;> decide
      have hsBrpc : sBr.pc = base + 0x58#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScBrBSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1bPre_20]; simp [hne2])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x50#64 0x1008#64 0x58#64 (by decide)
      have hsBr_15 : sBr.getReg .x15 = BitVec.ofNat 64 s1b := (hsBrpr .x15 (by simp)).trans hs1bPre_15
      have hsBr_28 : sBr.getReg .x28 = ADDR_SG_CHAINS := (hsBrpr .x28 (by simp)).trans hs1bPre_28
      have hsBr_29 : sBr.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly) := (hsBrpr .x29 (by simp)).trans hs1bPre_29
      have hsrcB0 : ADDR_SG_CHAINS + (BitVec.ofNat 64 s1b <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1b) :=
        bv_outptr_eq ADDR_SG_CHAINS s1b (by omega)
      have hsrcBN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1b) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * s1b + off :=
        fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
      have hstCpB := symRun_reloc hsScCopyBSym hsIndepScCopyB (CodeAt.sub hsp2 22 8 (by decide)) sBr hsBrpc
        (by dsimp only [Result.obligs, Oblig.all, hsScCopyBSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sg_sh_5, hsBr_15, hsBr_28, hsBr_29, hsrcB0]
            refine ⟨bgsAccessValid8 (by rw [hdstAN 48 (by omega)]; omega) (by rw [hdstAN 48 (by omega)]; omega),
                    bgsAccessValid8 (by rw [hdstAN 40 (by omega)]; omega) (by rw [hdstAN 40 (by omega)]; omega),
                    bgsAccessValid8 (by rw [hdstAN 32 (by omega)]; omega) (by rw [hdstAN 32 (by omega)]; omega),
                    bgsAccessValid8 (by rw [hsrcBN 16 (by omega)]; omega) (by rw [hsrcBN 16 (by omega)]; omega),
                    bgsAccessValid8 (by rw [hsrcBN 8 (by omega)]; omega) (by rw [hsrcBN 8 (by omega)]; omega),
                    bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcBN 0 (by omega)]; omega)
                                    (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hsrcBN 0 (by omega)]; omega)⟩)
      set sPost1 := hsScCopyBSym.res.st.toState sBr (hsScCopyBSym.res.pc.eval sBr + ((base + 0x58#64) - 0x1000#64))
      have hs1apc : sPost1.pc = base + 0x78#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScCopyBSym.res, E.eval]
        exact bv_reloc_off base 0x58#64 0x1020#64 0x78#64 (by decide)
      have hs1aprB : RegsPreserved [.x7, .x10, .x11, .x12] sBr sPost1 := regsPreserved_of_sym hsPresScCopyB sBr _
      have hs1amB : MemEqOutside [(0x2000 + 32 * htStep1Off ly + 32, 0x2000 + 32 * htStep1Off ly + 56)] sBr sPost1 := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScCopyBSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (
          dsimp only [Addr.eval, E.eval]; rw [hsBr_29]; intro heq; subst heq
          rcases ha _ (List.mem_cons_self ..) with h | h <;> (
            dsimp only at h
            (first | rw [hdstAN 48 (by omega)] at h | rw [hdstAN 40 (by omega)] at h | rw [hdstAN 32 (by omega)] at h)
            omega))
      have hs1bNd_src : NodeAt sBr (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1b)) (chs.getD s1b 0) :=
        ⟨(hsBrm _).trans ((hs1bPrem _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)).trans ((hs1aStm _).trans (hchs s1b (by omega)).1)),
         (hsBrm _).trans ((hs1bPrem _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)).trans ((hs1aStm _).trans (hchs s1b (by omega)).2.1)),
         (hsBrm _).trans ((hs1bPrem _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)).trans ((hs1aStm _).trans (hchs s1b (by omega)).2.2))⟩
      have hndB : NodeAt sPost1 (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly) + 32#64) (chs.getD s1b 0) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [SymState.toState_getMem]; dsimp only [hsScCopyBSym.res]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29]; exact hneA 32#64 48#64 (by decide)),
              sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29]; exact hneA 32#64 40#64 (by decide)),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29])]
          dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsBr_15, hsBr_28, hsrcB0]; exact hs1bNd_src.1
        · rw [SymState.toState_getMem]; dsimp only [hsScCopyBSym.res]
          rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29]; rw [BitVec.add_assoc, show (32#64 + 8#64 : Word) = 40#64 from rfl]; exact hneA 40#64 48#64 (by decide)),
              sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29, BitVec.add_assoc]; rfl)]
          dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsBr_15, hsBr_28, hsrcB0]; exact hs1bNd_src.2.1
        · rw [SymState.toState_getMem]; dsimp only [hsScCopyBSym.res]
          rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsBr_29, BitVec.add_assoc]; rfl)]
          dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsBr_15, hsBr_28, hsrcB0]; exact hs1bNd_src.2.2
      have hndA : NodeAt sPost1 (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly)) (chs.getD s1a 0) :=
        ⟨(hs1amB _ (fun r hr => by simp at hr; subst hr; left; have := hdstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)).trans ((hsBrm _).trans hs1bPre_ndA.1),
         (hs1amB _ (fun r hr => by simp at hr; subst hr; left; rw [hdstAN 8 (by omega)]; omega)).trans ((hsBrm _).trans hs1bPre_ndA.2.1),
         (hs1amB _ (fun r hr => by simp at hr; subst hr; left; rw [hdstAN 16 (by omega)]; omega)).trans ((hsBrm _).trans hs1bPre_ndA.2.2)⟩
      refine ⟨_, sPost1, hstBrB.trans hstCpB, by dsimp only [hsScBrBSym.res, hsScCopyBSym.res]; omega, hs1apc,
        (hsBrpr.sgWeaken (by decide)).sgComp (hs1aprB.sgWeaken (by decide)),
        fun a ha => (hs1amB a (fun r hr => by
          simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; rw [hC2] at h0; omega)).trans
          ((hsBrm a).trans ((hs1bPrem a (fun r hr => by
            simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; rw [hC2] at h0; omega)).trans (hs1aStm a))),
        ?_⟩
      unfold splitStep1Chain; dsimp only; rw [if_pos hC2, hC2]
      exact nodeArrayAt_append (nodeArrayAt_singleton hndA) (nodeArrayAt_singleton hndB)
  obtain ⟨st1, sPost1, hst1, hst1Le, hs1apc, hs1apr_b, hs1am_s, hs1a_s1Arr⟩ := hstep1Phase
  have hs1apr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x28, .x29, .x30, .x31] s sPost1 := fun r hr => by
    have h1 : r ∉ [.x7, .x10, .x11, .x12, .x31] := by revert hr; cases r <;> decide
    have h2 : r ∉ [.x7, .x10, .x11, .x12] := by revert hr; cases r <;> decide
    have h3 : r ∉ [.x5, .x6, .x15, .x28, .x29, .x30, .x31] := by revert hr; cases r <;> decide
    rw [hs1apr_b r h1, hs1bPrepr r h2, hs1aStpr r h3, hs0r r]
  have hs1a_6 : sPost1.getReg .x6 = BitVec.ofNat 64 s1a := (hs1apr_b .x6 (by simp)).trans hs1bPre_6
  have hs1a_15 : sPost1.getReg .x15 = BitVec.ofNat 64 s1b := (hs1apr_b .x15 (by simp)).trans hs1bPre_15
  have hs1a_27 : sPost1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs1apr .x27 (by simp)).trans h27
  have hs1a_28 : sPost1.getReg .x28 = ADDR_SG_CHAINS := (hs1apr_b .x28 (by simp)).trans hs1bPre_28
  have hs1a_30 : sPost1.getReg .x30 = ADDR_NARR := (hs1apr_b .x30 (by simp)).trans hs1bPre_30
  -- 4. Init chain loop (`30..33`)
  have hstI2 := symRun_reloc hsScInit2Sym hsIndepScInit2 (CodeAt.sub hsp2 30 4 (by decide)) sPost1 hs1apc
    (by dsimp only [Result.obligs, Oblig.all, hsScInit2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1a_27]; exact bgsAccessValid8 (by rw [hmeta112]; omega) (by rw [hmeta112]; omega))
  set s1 := hsScInit2Sym.res.st.toState sPost1 (hsScInit2Sym.res.pc.eval sPost1 + ((base + 0x78#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x88#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScInit2Sym.res, E.eval]
    exact bv_reloc_off base 0x78#64 0x1010#64 0x88#64 (by decide)
  have hs1pr2 : RegsPreserved [.x7, .x29] sPost1 s1 := regsPreserved_of_sym hsPresScInit2 sPost1 _
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x28, .x29, .x30, .x31] s s1 :=
    hs1apr.sgComp (hs1pr2.sgWeaken (by decide))
  have hs1m2 : ∀ a, s1.getMem a = sPost1.getMem a := SymState.memEq_of_nil hsMemScInit2 sPost1 _
  have hs1m : MemEqOutside [(0x2000 + 32 * htStep1Off ly, 0x2000 + 32 * (htStep1Off ly + htC ly))] s s1 :=
    fun a ha => (hs1m2 a).trans (hs1am_s a ha)
  have hs1_s1Arr : NodeArrayAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * htStep1Off ly)) (htC ly) (splitStep1Chain ly wdigs chs).1 :=
    hs1a_s1Arr.of_memEqOutside (ranges := []) (fun a _ => hs1m2 a) (by simp [ADDR_NARR]; omega) (by simp)
  have h29_s1 : s1.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsScInit2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, hs1a_27, hs1a_30, hs1am_s _ (fun r hr => by simp at hr; subst hr; right; rw [hmeta112]; omega),
      hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [BitVec.add_comm]; exact bv_narr_shift (htChainNarrOff ly) (by omega)
  -- 5. Copy non-step-1 chains (`34..46`)
  obtain ⟨stL, sL, hstL, hstLLe, hsLpc, hsLpr1, hsLm1, hsLArr⟩ :=
    hs_sc_loop hsp2 (htL ly) (htC ly) s1a s1b (htChainNarrOff ly) chs hL hCeq hs1aLt hs1bLe hs1ne hdst.2 hchsLen
      (htL ly) 0 (by omega) s1 (by rw [if_neg (by omega)]; exact hs1pc)
      ((hs1pr2 .x6 (by simp)).trans hs1a_6)
      ((hs1pr2 .x15 (by simp)).trans hs1a_15)
      (by rw [SymState.toState_getReg]; rfl)
      ((hs1pr .x25 (by simp)).trans h25)
      ((hs1pr2 .x28 (by simp)).trans hs1a_28)
      (by simpa [splitPrefix_zero] using h29_s1)
      (fun j hj => (hchs j hj).of_memEqOutside hs1m
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
      ⟨rfl, fun j hj => by simp [splitPrefix_zero] at hj⟩
  -- 6. Jump back to `SG_PC_ht_sign + 0x3b4#64` (`47`)
  have hj1 := Steps.of_j (by rw [CodeAt.fetch_at hsp2 47 0xc18ff06f#32 rfl sL (by rw [hsLpc])]; rfl)
  set t := sL.setPC (sL.pc + signExtend21 0x1ff418#21)
  have htpc : t.pc = SG_PC_ht_sign + 0x3b4#64 := by dsimp only [t, MachineState.setPC]; rw [hsLpc]; decide
  have htm_sL : ∀ a, t.getMem a = sL.getMem a := fun _ => MachineState.getMem_setPC ..
  rw [splitPrefix_full ly wdigs chs hchsLen] at hsLArr
  simp only [splitPrefix_zero, List.length_nil, Nat.add_zero] at hsLm1
  refine ⟨_, t, (((((hj0.trans hstSet).trans hstCpA).trans hst1).trans hstI2).trans hstL).trans hj1,
    by dsimp only [hsScSetupSym.res, hsScCopyASym.res, hsScInit2Sym.res]; omega, htpc,
    fun r hr => by rw [MachineState.getReg_setPC, hsLpr1 r (by revert hr; cases r <;> decide), hs1pr r hr],
    ?_, ?_, hsLArr.of_memEqOutside (ranges := []) (fun a _ => htm_sL a) (by simp [ADDR_NARR]; omega) (by simp)⟩
  · exact (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
      (fun a ha => (htm_sL a).trans (hsLm1 a (fun r hr => by
        simp at hr; subst hr; have h0 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); dsimp only at h0 ⊢; omega)))
  · exact (hs1_s1Arr.of_memEqOutside hsLm1 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)).of_memEqOutside
      (ranges := []) (fun a _ => htm_sL a) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (by simp)

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail
