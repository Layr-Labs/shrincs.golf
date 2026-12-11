import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

/-!
# `M167_2832` HT Sign Layer Tail Shard (`SgHtSignTail.lean`)

Proves the three pure-`Steps` tail routines of `ht_sign` (`CODE_ht_sign`):
- `hs_copy_auth_spec` (`165..182`): copies `SG_AUTH[1..H-1] → NARR[htMerkleNarrOff ly ..]`
- `hs_l3_auth_spec` (`185..203`): copies `L3_HEAP` auth `[1..7] → NARR[164..170]` (`l3Heap.authMid lf`)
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

private def hsCaInit  : List (BitVec 32) := (CODE_ht_sign.drop 159).take 7
private def hsCaBody  : List (BitVec 32) := (CODE_ht_sign.drop 166).take 10
private def hsL3AInit : List (BitVec 32) := (CODE_ht_sign.drop 179).take 6
private def hsL3ABody : List (BitVec 32) := (CODE_ht_sign.drop 185).take 13
private def hsScInit1  : List (BitVec 32) := (CODE_ht_sign.drop 198).take 17
private def hsScInit1b : List (BitVec 32) := (CODE_ht_sign.drop 215).take 11
private def hsScInit2  : List (BitVec 32) := (CODE_ht_sign.drop 226).take 4
private def hsScChk1   : List (BitVec 32) := (CODE_ht_sign.drop 230).take 1
private def hsScChk2   : List (BitVec 32) := (CODE_ht_sign.drop 231).take 1
private def hsScCopy   : List (BitVec 32) := (CODE_ht_sign.drop 232).take 9
private def hsScNext   : List (BitVec 32) := (CODE_ht_sign.drop 241).take 2

shrincs_block hsCaInitSym  := symRun {} hsCaInit  0x1000#64 10
shrincs_block hsCaBodySym  := symRun {} hsCaBody  0x1000#64 14
shrincs_block hsL3AInitSym := symRun {} hsL3AInit 0x1000#64 10
shrincs_block hsL3ABodySym := symRun {} hsL3ABody 0x1000#64 16
shrincs_block hsScInit1Sym  := symRun {} hsScInit1  0x1000#64 24
shrincs_block hsScInit1bSym := symRun {} hsScInit1b 0x1000#64 16
shrincs_block hsScInit2Sym  := symRun {} hsScInit2  0x1000#64 8
shrincs_block hsScChk1Sym   := symRun {} hsScChk1   0x1000#64 4
shrincs_block hsScChk2Sym   := symRun {} hsScChk2   0x1000#64 4
shrincs_block hsScCopySym   := symRun {} hsScCopy   0x1000#64 12
shrincs_block hsScNextSym   := symRun {} hsScNext   0x1000#64 5

private theorem hsIndepCaInit  : allPcIndep hsCaInit  = true := rfl
private theorem hsIndepCaBody  : allPcIndep hsCaBody  = true := rfl
private theorem hsIndepL3AInit : allPcIndep hsL3AInit = true := rfl
private theorem hsIndepL3ABody : allPcIndep hsL3ABody = true := rfl
private theorem hsIndepScInit1  : allPcIndep hsScInit1  = true := rfl
private theorem hsIndepScInit1b : allPcIndep hsScInit1b = true := rfl
private theorem hsIndepScInit2  : allPcIndep hsScInit2  = true := rfl
private theorem hsIndepScChk1   : allPcIndep hsScChk1   = true := rfl
private theorem hsIndepScChk2   : allPcIndep hsScChk2   = true := rfl
private theorem hsIndepScCopy   : allPcIndep hsScCopy   = true := rfl
private theorem hsIndepScNext   : allPcIndep hsScNext   = true := rfl

private theorem hsPresCaInit  : regFilePreserved [.x5, .x6, .x7] hsCaInitSym.res.st.regs = true := rfl
private theorem hsPresCaBody  : regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30] hsCaBodySym.res.st.regs = true := rfl
private theorem hsPresL3AInit : regFilePreserved [.x5, .x6, .x7, .x28] hsL3AInitSym.res.st.regs = true := rfl
private theorem hsPresL3ABody : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] hsL3ABodySym.res.st.regs = true := rfl
private theorem hsPresScInit1  : regFilePreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30] hsScInit1Sym.res.st.regs = true := rfl
private theorem hsPresScInit1b : regFilePreserved [.x7, .x10, .x11, .x12, .x29] hsScInit1bSym.res.st.regs = true := rfl
private theorem hsPresScInit2  : regFilePreserved [.x7, .x29] hsScInit2Sym.res.st.regs = true := rfl
private theorem hsPresScChk1   : regFilePreserved [] hsScChk1Sym.res.st.regs = true := rfl
private theorem hsPresScChk2   : regFilePreserved [] hsScChk2Sym.res.st.regs = true := rfl
private theorem hsPresScCopy   : regFilePreserved [.x10, .x11, .x12, .x29, .x31] hsScCopySym.res.st.regs = true := rfl
private theorem hsPresScNext   : regFilePreserved [.x7] hsScNextSym.res.st.regs = true := rfl

private theorem hsMemCaInit  : hsCaInitSym.res.st.mem = [] := rfl
private theorem hsMemL3AInit : hsL3AInitSym.res.st.mem = [] := rfl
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
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x2c0#64 else 0x298#64) →
        s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (k - 1))) →
        s.getReg .x6 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * k) →
        s.getReg .x7 = BitVec.ofNat 64 k →
        s.getReg .x8 = BitVec.ofNat 64 H →
        NodeArrayAt s ADDR_SG_AUTH H auth →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (k - 1) ((auth.drop 1).take (k - 1)) →
        ∃ t : MachineState,
          Steps image s (10 * rem) (10 * rem) t ∧
          t.pc = SG_PC_ht_sign + 0x2c0#64 ∧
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
    have hst := symRun_reloc hsCaBodySym hsIndepCaBody (CodeAt.sub hc 166 10 (by decide)) s hpc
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
    set s1 := hsCaBodySym.res.st.toState s (hsCaBodySym.res.pc.eval s + ((base + 0x298#64) - 0x1000#64))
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
    have hs1pc : s1.pc = base + (if rem' = 0 then 0x2c0#64 else 0x298#64) := by
      rw [SymState.toState_pc]; dsimp only [hsCaBodySym.res]
      by_cases hr0 : rem' = 0
      · rw [if_pos hr0, sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7, h8, hk1_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : H < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x298#64 0x1028#64 0x2c0#64 (by decide)
      · rw [if_neg hr0, sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7, h8, hk1_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : H < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x298#64 0x1000#64 0x298#64 (by decide)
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
    (hpc : s.pc = SG_PC_ht_sign + 0x27c#64)
    (hro : RodataAt s)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (htHeight ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hauth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly) auth) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 105 ∧ cyc ≤ 105 ∧
      t.pc = SG_PC_ht_sign + 0x318#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + htHeight ly - 1))] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (htHeight ly - 1) (auth.drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hH : 2 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hdst : htMerkleNarrOff ly + htHeight ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly (by omega)
  have hmeta120 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64).toNat = RODATA_LO + 128 * ly + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hstI := symRun_reloc hsCaInitSym hsIndepCaInit (CodeAt.sub hc 159 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsCaInitSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h27]; exact bgsAccessValid8 (by rw [hmeta120]; omega) (by rw [hmeta120]; omega))
  set s1 := hsCaInitSym.res.st.toState s (hsCaInitSym.res.pc.eval s + ((base + 0x27c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x298#64 := by
    rw [SymState.toState_pc]; dsimp only [hsCaInitSym.res, E.eval]
    exact bv_reloc_off base 0x27c#64 0x101c#64 0x298#64 (by decide)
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
  have hj := Steps.of_j (by rw [CodeAt.fetch_at hc 176 0x0580006f#32 rfl s2 (by rw [hs2pc])]; rfl)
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
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x318#64 else 0x2e4#64) →
        L3HeapInMem s l3Heap →
        s.getReg .x5 = BitVec.ofNat 64 (2 ^ (8 - (7 - rem)) + lf / 2 ^ (1 + (7 - rem))) →
        s.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (164 + (7 - rem))) →
        s.getReg .x7 = ADDR_L3_HEAP →
        s.getReg .x28 = BitVec.ofNat 64 rem →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) (7 - rem) ((l3Heap.authMid lf).take (7 - rem)) →
        ∃ t : MachineState,
          Steps image s (13 * rem) (13 * rem) t ∧
          t.pc = SG_PC_ht_sign + 0x318#64 ∧
          RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] s t ∧
          MemEqOutside [(0x2000 + 32 * (164 + (7 - rem)), 0x2000 + 32 * 171)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) 7 (l3Heap.authMid lf) := by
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
        (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (164 + j) + off :=
      fun off ho => bv_narr_off (164 + j) off (by omega) ho
    have hst := symRun_reloc hsL3ABodySym hsIndepL3ABody (CodeAt.sub hc 185 13 (by decide)) s hpc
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
    set s1 := hsL3ABodySym.res.st.toState s (hsL3ABodySym.res.pc.eval s + ((base + 0x2e4#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] s s1 := regsPreserved_of_sym hsPresL3ABody s _
    have hs1m : MemEqOutside [(0x2000 + 32 * (164 + j), 0x2000 + 32 * (164 + j) + 24)] s s1 := by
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
    have hs1pc : s1.pc = base + (if rem' = 0 then 0x318#64 else 0x2e4#64) := by
      rw [SymState.toState_pc]; dsimp only [hsL3ABodySym.res]
      by_cases hr0 : rem' = 0
      · rw [if_pos hr0, sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h28, hdec_rem, hr0]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2e4#64 0x1034#64 0x318#64 (by decide)
      · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hr0 this
        rw [if_neg hr0, sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h28, hdec_rem]; simp [hne0])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2e4#64 0x1000#64 0x2e4#64 (by decide)
    have hsrcNd : NodeAt s (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) :=
      (hl3.2 k (by omega)).2 _ (by rw [hpow_even] at hdiv_lt ⊢; exact tail_xor_one_lt_even hdiv_lt)
    have h0_eq : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) =
        ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) := by
      rw [BitVec.add_comm]; simpa [ADDR_L3_HEAP] using hsrcA 0 (by omega)
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j)))
    have hndDst : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j)))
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
    have hacc1 : NodeArrayAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) (7 - rem') ((l3Heap.authMid lf).take (7 - rem')) := by
      rw [htake_eq, show 7 - rem' = j + 1 by omega]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs1m (by simp [ADDR_NARR]; omega) (fun r hr => by
          simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * 164 + 32 * j = 32 * (164 + j) by omega]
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
    have h6' : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (164 + (7 - rem'))) := by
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
    (hpc : s.pc = SG_PC_ht_sign + 0x2cc#64)
    (hl3 : L3HeapInMem s l3Heap)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t : MachineState,
      Steps image s 97 97 t ∧
      t.pc = SG_PC_ht_sign + 0x318#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s t ∧
      MemEqOutside [(0x2000 + 32 * 164, 0x2000 + 32 * 171)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) 7 (l3Heap.authMid lf) := by
  set base := SG_PC_ht_sign
  have hstI := symRun_reloc hsL3AInitSym hsIndepL3AInit (CodeAt.sub hc 179 6 (by decide)) s hpc (by trivial)
  set s1 := hsL3AInitSym.res.st.toState s (hsL3AInitSym.res.pc.eval s + ((base + 0x2cc#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x2e4#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL3AInitSym.res, E.eval]
    exact bv_reloc_off base 0x2cc#64 0x1018#64 0x2e4#64 (by decide)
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

/-! ### Part 3: `hs_split_chains_spec` (`198..242`) -/

private def splitPrefix (chs : List Node) (s1i0 s1i1 c : Nat) : List Node :=
  ((chs.take c).zipIdx).filterMap (fun (nd, i) => if i = s1i0 ∨ i = s1i1 then none else some nd)

private theorem splitPrefix_zero (chs : List Node) (s1i0 s1i1 : Nat) : splitPrefix chs s1i0 s1i1 0 = [] := rfl

private theorem splitPrefix_full (ly : Nat) (wdigs : WotsDigits) (chs : List Node) (hlen : chs.length = htL ly) :
    splitPrefix chs (step1Idx ly wdigs) (step1Idx2 ly wdigs) (htL ly) = (splitStep1Chain ly wdigs chs).2.2 := by
  unfold splitPrefix splitStep1Chain; rw [← hlen, List.take_length]

private theorem splitPrefix_succ {chs : List Node} {s1i0 s1i1 c : Nat} (hc : c < chs.length) :
    splitPrefix chs s1i0 s1i1 (c + 1) =
      if c = s1i0 ∨ c = s1i1 then splitPrefix chs s1i0 s1i1 c else splitPrefix chs s1i0 s1i1 c ++ [chs.getD c 0] := by
  unfold splitPrefix
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.filterMap_append,
    List.length_take_of_le (Nat.le_of_lt hc)]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
  by_cases hEq : c = s1i0 ∨ c = s1i1
  · simp [hEq]
  · simp [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private theorem splitPrefix_length {chs : List Node} {s1i0 s1i1 c : Nat}
    (hne : s1i0 ≠ s1i1) (hc : c ≤ chs.length) :
    (splitPrefix chs s1i0 s1i1 c).length = c - (if s1i0 < c then 1 else 0) - (if s1i1 < c then 1 else 0) := by
  induction c with
  | zero => simp [splitPrefix_zero]
  | succ c' ih =>
    rw [splitPrefix_succ (by omega)]
    have hih := ih (by omega)
    by_cases h0 : c' = s1i0
    · subst h0
      have h1 : c' ≠ s1i1 := by omega
      rw [if_pos (Or.inl rfl), hih]
      by_cases hlt1 : s1i1 < c'
      · have hlt1' : s1i1 < c' + 1 := by omega
        simp only [lt_irrefl, Nat.lt_succ_self, hlt1, hlt1', ↓reduceIte]; omega
      · have hlt1' : ¬ (s1i1 < c' + 1) := by omega
        simp only [lt_irrefl, Nat.lt_succ_self, hlt1, hlt1', ↓reduceIte]; omega
    · by_cases h1 : c' = s1i1
      · subst h1
        rw [if_pos (Or.inr rfl), hih]
        by_cases hlt0 : s1i0 < c'
        · have hlt0' : s1i0 < c' + 1 := by omega
          simp only [lt_irrefl, Nat.lt_succ_self, hlt0, hlt0', ↓reduceIte]; omega
        · have hlt0' : ¬ (s1i0 < c' + 1) := by omega
          simp only [lt_irrefl, Nat.lt_succ_self, hlt0, hlt0', ↓reduceIte]; omega
      · rw [if_neg (by tauto), List.length_append, List.length_singleton, hih]
        have hlt0 : (s1i0 < c' + 1) ↔ (s1i0 < c') := by omega
        have hlt1 : (s1i1 < c' + 1) ↔ (s1i1 < c') := by omega
        have hsum : (if s1i0 < c' then 1 else 0) + (if s1i1 < c' then 1 else 0) ≤ c' := by
          split_ifs <;> omega
        simp only [hlt0, hlt1]; omega

private theorem hs_sc_loop {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (L s1i0 s1i1 dstOff : Nat) (chs : List Node)
    (hL : 2 ≤ L ∧ L ≤ 22) (hs1i0 : s1i0 < L) (hs1i1 : s1i1 < L) (hs1ne : s1i0 ≠ s1i1)
    (hdst : dstOff + L ≤ 180) (hchsLen : chs.length = L) :
    ∀ (rem c : Nat), c + rem = L →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x3cc#64 else 0x398#64) →
        s.getReg .x6 = BitVec.ofNat 64 s1i0 →
        s.getReg .x8 = BitVec.ofNat 64 s1i1 →
        s.getReg .x7 = BitVec.ofNat 64 c →
        s.getReg .x25 = BitVec.ofNat 64 L →
        s.getReg .x28 = ADDR_SG_CHAINS →
        s.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix chs s1i0 s1i1 c).length)) →
        SgChainsInMem s chs →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix chs s1i0 s1i1 c).length (splitPrefix chs s1i0 s1i1 c) →
        ∃ st t,
          Steps image s st st t ∧ st ≤ 13 * rem ∧
          t.pc = SG_PC_ht_sign + 0x3cc#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1i0 s1i1 c).length), 0x2000 + 32 * (dstOff + (L - 2)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - 2) (splitPrefix chs s1i0 s1i1 L) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_sign
  intro rem
  induction rem with
  | zero =>
    intro c hsum s hpc _ _ _ _ _ _ _ hacc
    have hcL : c = L := by omega
    subst c
    simp only [↓reduceIte, Nat.mul_zero] at hpc ⊢
    have hlen : (splitPrefix chs s1i0 s1i1 L).length = L - 2 := by
      rw [splitPrefix_length hs1ne (by omega), if_pos hs1i0, if_pos hs1i1]; omega
    rw [hlen] at hacc
    exact ⟨0, s, Steps.refl s, le_rfl, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro c hsum s hpc h6 h8 h7 h25 h28 h29 hchs hacc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hcLt : c < L := by omega
    have hprefLen : (splitPrefix chs s1i0 s1i1 c).length =
        c - (if s1i0 < c then 1 else 0) - (if s1i1 < c then 1 else 0) := splitPrefix_length hs1ne (by omega)
    have hstChk1 := symRun_reloc hsScChk1Sym hsIndepScChk1 (CodeAt.sub hc 230 1 (by decide)) s hpc (by trivial)
    set s1 := hsScChk1Sym.res.st.toState s (hsScChk1Sym.res.pc.eval s + ((base + 0x398#64) - 0x1000#64))
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym hsPresScChk1 s _ r (by simp)
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemScChk1 s _
    have hc1_bv : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Helper for `hsScNext` (`241..242`) from `sPre` at `base + 0x3c4`
    have hrunNext : ∀ (sPre : MachineState) (stPre : Nat),
        Steps image s stPre stPre sPre → stPre ≤ 11 →
        sPre.pc = base + 0x3c4#64 →
        RegsPreserved [.x10, .x11, .x12, .x29, .x31] s sPre →
        MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1i0 s1i1 c).length),
                       0x2000 + 32 * (dstOff + (splitPrefix chs s1i0 s1i1 (c + 1)).length))] s sPre →
        sPre.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix chs s1i0 s1i1 (c + 1)).length)) →
        SgChainsInMem sPre chs →
        NodeArrayAt sPre (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix chs s1i0 s1i1 (c + 1)).length (splitPrefix chs s1i0 s1i1 (c + 1)) →
        ∃ st t, Steps image s st st t ∧ st ≤ 13 * (rem' + 1) ∧ t.pc = base + 0x3cc#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1i0 s1i1 c).length), 0x2000 + 32 * (dstOff + (L - 2)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - 2) (splitPrefix chs s1i0 s1i1 L) := by
      intro sPre stPre hstPre hstPreLe hpcPre hprPre hmPre h29Pre hchsPre haccPre
      have hstN := symRun_reloc hsScNextSym hsIndepScNext (CodeAt.sub hc 241 2 (by decide)) sPre hpcPre (by trivial)
      set sN := hsScNextSym.res.st.toState sPre (hsScNextSym.res.pc.eval sPre + ((base + 0x3c4#64) - 0x1000#64))
      have hsNpr : RegsPreserved [.x7] sPre sN := regsPreserved_of_sym hsPresScNext sPre _
      have hsNm : ∀ a, sN.getMem a = sPre.getMem a := SymState.memEq_of_nil hsMemScNext sPre _
      have h7Pre : sPre.getReg .x7 = BitVec.ofNat 64 c := (hprPre .x7 (by simp)).trans h7
      have h25Pre : sPre.getReg .x25 = BitVec.ofNat 64 L := (hprPre .x25 (by simp)).trans h25
      have hsNpc : sN.pc = base + (if rem' = 0 then 0x3cc#64 else 0x398#64) := by
        rw [SymState.toState_pc]; dsimp only [hsScNextSym.res]
        by_cases hr0 : rem' = 0
        · rw [if_pos hr0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x3c4#64 0x1008#64 0x3cc#64 (by decide)
        · rw [if_neg hr0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x3c4#64 0x0fd4#64 0x398#64 (by decide)
      have hlen1 : (splitPrefix chs s1i0 s1i1 (c + 1)).length ≤ L - 2 := by
        rw [splitPrefix_length hs1ne (by omega)]; split_ifs <;> omega
      have hlen_le : (splitPrefix chs s1i0 s1i1 c).length ≤ (splitPrefix chs s1i0 s1i1 (c + 1)).length := by
        rw [splitPrefix_length hs1ne (by omega), splitPrefix_length hs1ne (by omega)]; split_ifs <;> omega
      obtain ⟨stR, t, hstR, hstRLe, htpc, htpr, htm, htArr⟩ :=
        ih (c + 1) (by omega) sN hsNpc
          ((hsNpr .x6 (by simp)).trans ((hprPre .x6 (by simp)).trans h6))
          ((hsNpr .x8 (by simp)).trans ((hprPre .x8 (by simp)).trans h8))
          (by rw [SymState.toState_getReg]; dsimp only [hsScNextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h7Pre, hc1_bv])
          ((hsNpr .x25 (by simp)).trans h25Pre)
          ((hsNpr .x28 (by simp)).trans ((hprPre .x28 (by simp)).trans h28))
          ((hsNpr .x29 (by simp)).trans h29Pre)
          (fun j hj => ⟨(hsNm _).trans (hchsPre j hj).1, (hsNm _).trans (hchsPre j hj).2.1, (hsNm _).trans (hchsPre j hj).2.2⟩)
          (haccPre.of_memEqOutside (ranges := []) (fun a _ => hsNm a) (by simp [ADDR_NARR]; omega) (by simp))
      have htm_pre : MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix chs s1i0 s1i1 (c + 1)).length), 0x2000 + 32 * (dstOff + (L - 2)))] sPre t :=
        fun a ha => (htm a ha).trans (hsNm a)
      refine ⟨_, t, (hstPre.trans hstN).trans hstR, by dsimp only [hsScNextSym.res]; omega, htpc,
        ((hprPre.sgWeaken (by decide)).sgComp (hsNpr.sgWeaken (by decide))).sgComp htpr, ?_, htArr⟩
      exact (hmPre.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
        (htm_pre.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
    by_cases hEq0 : c = s1i0
    · -- Skip `c = s1i0` (`beq` taken → `base + 0x3c4`)
      have hs1pc : s1.pc = base + 0x3c4#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScChk1Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h7, h6, hEq0]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x398#64 0x102c#64 0x3c4#64 (by decide)
      have hspEq : splitPrefix chs s1i0 s1i1 (c + 1) = splitPrefix chs s1i0 s1i1 c := by
        rw [splitPrefix_succ (by omega), if_pos (Or.inl hEq0)]
      exact hrunNext s1 1 (Steps.of_eq hstChk1 (by dsimp only [hsScChk1Sym.res]) (by dsimp only [hsScChk1Sym.res])) (by omega)
        hs1pc (fun r _ => hs1r r) (fun a _ => hs1m a) (by rw [hspEq, hs1r, h29])
        (fun j hj => ⟨(hs1m _).trans (hchs j hj).1, (hs1m _).trans (hchs j hj).2.1, (hs1m _).trans (hchs j hj).2.2⟩)
        (by rw [hspEq]; exact hacc.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by simp [ADDR_NARR]; omega) (by simp))
    · have hne0_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 s1i0 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEq0 this
      have hs1pc : s1.pc = base + 0x39c#64 := by
        rw [SymState.toState_pc]; dsimp only [hsScChk1Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h7, h6]; simp [hne0_bv])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x398#64 0x1004#64 0x39c#64 (by decide)
      have hstChk2 := symRun_reloc hsScChk2Sym hsIndepScChk2 (CodeAt.sub hc 231 1 (by decide)) s1 hs1pc (by trivial)
      set s1b := hsScChk2Sym.res.st.toState s1 (hsScChk2Sym.res.pc.eval s1 + ((base + 0x39c#64) - 0x1000#64))
      have hs1br : ∀ r, s1b.getReg r = s.getReg r := fun r =>
        (regsPreserved_of_sym hsPresScChk2 s1 _ r (by simp)).trans (hs1r r)
      have hs1bm : ∀ a, s1b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil hsMemScChk2 s1 _ a).trans (hs1m a)
      by_cases hEq1 : c = s1i1
      · -- Skip `c = s1i1` (`beq` taken → `base + 0x3c4`)
        have hs1bpc : s1b.pc = base + 0x3c4#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScChk2Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h8, hEq1]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x39c#64 0x1028#64 0x3c4#64 (by decide)
        have hspEq : splitPrefix chs s1i0 s1i1 (c + 1) = splitPrefix chs s1i0 s1i1 c := by
          rw [splitPrefix_succ (by omega), if_pos (Or.inr hEq1)]
        exact hrunNext s1b 2 (Steps.of_eq (hstChk1.trans hstChk2)
            (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res]) (by dsimp only [hsScChk1Sym.res, hsScChk2Sym.res])) (by omega)
          hs1bpc (fun r _ => hs1br r) (fun a _ => hs1bm a) (by rw [hspEq, hs1br, h29])
          (fun j hj => ⟨(hs1bm _).trans (hchs j hj).1, (hs1bm _).trans (hchs j hj).2.1, (hs1bm _).trans (hchs j hj).2.2⟩)
          (by rw [hspEq]; exact hacc.of_memEqOutside (ranges := []) (fun a _ => hs1bm a) (by simp [ADDR_NARR]; omega) (by simp))
      · -- Copy `SG_CHAINS[c] → [t4]`, `t4 += 32` (`232..240`)
        have hne1_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 s1i1 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEq1 this
        have hs1bpc : s1b.pc = base + 0x3a0#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScChk2Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h8]; simp [hne1_bv])]
          dsimp only [E.eval]; exact bv_reloc_off base 0x39c#64 0x1004#64 0x3a0#64 (by decide)
        set wLen := (splitPrefix chs s1i0 s1i1 c).length with hwLen
        have hwLen_lt : wLen < L - 2 := by rw [hprefLen]; split_ifs <;> omega
        have hsrc0 : ADDR_SG_CHAINS + (BitVec.ofNat 64 c <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) :=
          bv_outptr_eq ADDR_SG_CHAINS c (by omega)
        have hsrcN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * c + off :=
          fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
        have hdstN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (dstOff + wLen) + off :=
          fun off ho => bv_narr_off (dstOff + wLen) off (by omega) ho
        have hstCp := symRun_reloc hsScCopySym hsIndepScCopy (CodeAt.sub hc 232 9 (by decide)) s1b hs1bpc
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
        set s2 := hsScCopySym.res.st.toState s1b (hsScCopySym.res.pc.eval s1b + ((base + 0x3a0#64) - 0x1000#64))
        have hs2pc : s2.pc = base + 0x3c4#64 := by
          rw [SymState.toState_pc]; dsimp only [hsScCopySym.res, E.eval]
          exact bv_reloc_off base 0x3a0#64 0x1024#64 0x3c4#64 (by decide)
        have hs2pr1 : RegsPreserved [.x10, .x11, .x12, .x29, .x31] s1b s2 := regsPreserved_of_sym hsPresScCopy s1b _
        have hs2m1 : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s1b s2 := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScCopySym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; intro heq; subst heq
            rcases ha _ (List.mem_cons_self ..) with h | h <;> (
              dsimp only at h
              (first | rw [hdstN 16 (by omega)] at h | rw [hdstN 8 (by omega)] at h
                     | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)] at h)
              omega))
        have hspSucc : splitPrefix chs s1i0 s1i1 (c + 1) = splitPrefix chs s1i0 s1i1 c ++ [chs.getD c 0] := by
          rw [splitPrefix_succ (by omega), if_neg (by tauto)]
        have hlenSucc : (splitPrefix chs s1i0 s1i1 (c + 1)).length = wLen + 1 := by
          rw [hspSucc, List.length_append, List.length_singleton]
        have hsrcNd := hchs c (by omega)
        have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)))
        have hndDst : NodeAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen))) (chs.getD c 0) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne 0#64 16#64 (by decide); simpa using h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne 0#64 8#64 (by decide); simpa using h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29, BitVec.add_zero])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.1
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; exact hne 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.1
          · rw [SymState.toState_getMem]; dsimp only [hsScCopySym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.2
        have hs2m : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s s2 :=
          fun a ha => (hs2m1 a ha).trans (hs1bm a)
        have hacc2 : NodeArrayAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (wLen + 1) (splitPrefix chs s1i0 s1i1 c ++ [chs.getD c 0]) :=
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

theorem hs_split_chains_spec {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hly : ly < 4) (hchsLen : chs.length = htL ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x318#64)
    (hro : RodataAt s)
    (hs1i0 : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hs1i1 : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly wdigs))
    (hchs : SgChainsInMem s chs)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let (s1a, s1b, restChs) := splitStep1Chain ly wdigs chs
    ∃ st t,
      Steps image s st st t ∧ st ≤ 330 ∧
      t.pc = SG_PC_ht_sign + 0x3cc#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                    (0x2000 + 32 * (130 + ly), 0x2000 + 32 * (130 + ly) + 24),
                    (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 2))] s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1a ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly))) s1b ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 2) restChs := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set s1i0 := step1Idx ly wdigs
  set s1i1 := step1Idx2 ly wdigs
  have hs1i0Lt : s1i0 < htL ly := step1Idx_lt ly wdigs
  have hs1i1Lt : s1i1 < htL ly := step1Idx2_lt ly wdigs
  have hs1ne : s1i0 ≠ s1i1 := step1Idx_ne_step1Idx2 ly wdigs
  have hL : 2 ≤ htL ly ∧ htL ly ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdst : 5 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 2 ≤ 130 ∧ htChainNarrOff ly + htL ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hmeta112 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64).toNat = RODATA_LO + 128 * ly + 112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hs1Src : ∀ idx < htL ly, ∀ off : Nat, off ≤ 16 →
      (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (0x5c800 + off) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off := by
    intro idx hidx off ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_SG_CHAINS, Nat.shiftLeft_eq]; omega
  have hs1SrcN : ∀ idx < htL ly, ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * idx + off :=
    fun idx hidx off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have hs1DstA : ∀ off : Nat, off ≤ 16 →
      ((BitVec.ofNat 64 ly + 1#64) <<< 5) + BitVec.ofNat 64 (0x2000 + off) = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)) + BitVec.ofNat 64 off := by
    intro off ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]; omega
  have hs1DstAN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (1 + ly) + off :=
    fun off ho => bv_narr_off (1 + ly) off (by omega) ho
  have hs1DstB : ∀ off : Nat, off ≤ 16 →
      ((BitVec.ofNat 64 ly + 130#64) <<< 5) + BitVec.ofNat 64 (0x2000 + off) = ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) + BitVec.ofNat 64 off := by
    intro off ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]; omega
  have hs1DstBN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (130 + ly) + off :=
    fun off ho => bv_narr_off (130 + ly) off (by omega) ho
  have hs1i0_mem : s.getMem 0x1310#64 = BitVec.ofNat 64 s1i0 := by
    rw [show (0x1310#64 : Word) = ADDR_WOTS_DIGS + 176#64 from by decide]; exact hs1i0
  have hs1i1_mem : s.getMem 0x1318#64 = BitVec.ofNat 64 s1i1 := by
    rw [show (0x1318#64 : Word) = ADDR_WOTS_DIGS + 184#64 from by decide]; exact hs1i1
  have hs1DstA0 : ((BitVec.ofNat 64 ly + 1#64) <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)) := by
    have h := hs1DstA 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hs1DstB0 : ((BitVec.ofNat 64 ly + 130#64) <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) := by
    have h := hs1DstB 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hs1Src0 : (BitVec.ofNat 64 s1i0 <<< 5) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i0) := by
    have h := hs1Src s1i0 hs1i0Lt 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hs1Src1 : (BitVec.ofNat 64 s1i1 <<< 5) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) := by
    have h := hs1Src s1i1 hs1i1Lt 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  -- Block 1: `[198..214]` load `s1i0, s1i1`, copy `SG_CHAINS[s1i0] → NARR[1+ly]`
  have hstI1 := symRun_reloc hsScInit1Sym hsIndepScInit1 (CodeAt.sub hc 198 17 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsScInit1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, hs1i0_mem, h20, hs1DstA 16 (by omega), hs1DstA 8 (by omega), hs1DstA0,
          hs1Src s1i0 hs1i0Lt 16 (by omega), hs1Src s1i0 hs1i0Lt 8 (by omega), hs1Src0]
        exact ⟨bgsAccessValid8 (by rw [hs1DstAN 16 (by omega)]; omega) (by rw [hs1DstAN 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hs1DstAN 8 (by omega)]; omega) (by rw [hs1DstAN 8 (by omega)]; omega),
               bgsAccessValid8 (by have := hs1DstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)
                               (by have := hs1DstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega),
               bgsAccessValid8 (by rw [hs1SrcN s1i0 hs1i0Lt 16 (by omega)]; omega) (by rw [hs1SrcN s1i0 hs1i0Lt 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hs1SrcN s1i0 hs1i0Lt 8 (by omega)]; omega) (by rw [hs1SrcN s1i0 hs1i0Lt 8 (by omega)]; omega),
               bgsAccessValid8 (by have := hs1SrcN s1i0 hs1i0Lt 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)
                               (by have := hs1SrcN s1i0 hs1i0Lt 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)⟩)
  set s1a := hsScInit1Sym.res.st.toState s (hsScInit1Sym.res.pc.eval s + ((base + 0x318#64) - 0x1000#64))
  have hs1apc : s1a.pc = base + 0x35c#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScInit1Sym.res, E.eval]
    exact bv_reloc_off base 0x318#64 0x1044#64 0x35c#64 (by decide)
  have hs1apr : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30] s s1a := regsPreserved_of_sym hsPresScInit1 s _
  have hs1am : MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24)] s s1a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScInit1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20]
      (first | rw [hs1DstA 16 (by omega)] | rw [hs1DstA 8 (by omega)] | rw [hs1DstA0])
      intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hs1DstAN 16 (by omega)] at h | rw [hs1DstAN 8 (by omega)] at h
               | (have h0 := hs1DstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0; rw [h0] at h))
        omega))
  have hs1a_s1a : NodeAt s1a (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (chs.getD s1i0 0) := by
    have hsrcNd := hchs s1i0 (by omega)
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)))
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20, hs1DstA 16 (by omega)]; have h := hne 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20, hs1DstA 8 (by omega)]; have h := hne 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20]; exact hs1DstA0.symm)]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1i0_mem, hs1Src0]; exact hsrcNd.1
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20, hs1DstA 16 (by omega)]; exact hne 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20, hs1DstA 8 (by omega)])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1i0_mem, hs1Src s1i0 hs1i0Lt 8 (by omega)]; exact hsrcNd.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, h20, hs1DstA 16 (by omega)])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1i0_mem, hs1Src s1i0 hs1i0Lt 16 (by omega)]; exact hsrcNd.2.2
  have hs1a_6 : s1a.getReg .x6 = BitVec.ofNat 64 s1i0 := by
    rw [SymState.toState_getReg]; dsimp only [hsScInit1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hs1i0_mem
  have hs1a_8 : s1a.getReg .x8 = BitVec.ofNat 64 s1i1 := by
    rw [SymState.toState_getReg]; dsimp only [hsScInit1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hs1i1_mem
  have hs1a_20 : s1a.getReg .x20 = BitVec.ofNat 64 ly := (hs1apr .x20 (by simp)).trans h20
  have hs1a_28 : s1a.getReg .x28 = ADDR_SG_CHAINS := by rw [SymState.toState_getReg]; rfl
  have hs1a_30 : s1a.getReg .x30 = ADDR_NARR := by rw [SymState.toState_getReg]; rfl
  have hs1a_chs : SgChainsInMem s1a chs := fun j hj => (hchs j hj).of_memEqOutside hs1am
    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
  -- Block 1b: `[215..225]` copy `SG_CHAINS[s1i1] → NARR[130+ly]`
  have hstI1b := symRun_reloc hsScInit1bSym hsIndepScInit1b (CodeAt.sub hc 215 11 (by decide)) s1a hs1apc
    (by dsimp only [Result.obligs, Oblig.all, hsScInit1bSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, hs1a_8, hs1a_20, hs1a_28, hs1a_30, show (ADDR_NARR : Word) = 0x2000#64 from rfl,
          show (ADDR_SG_CHAINS : Word) = 0x5c800#64 from rfl,
          BitVec.add_comm 0x2000#64 _, BitVec.add_comm 0x5c800#64 _]
        have hd16 : (((BitVec.ofNat 64 ly + 130#64) <<< 5) + 0x2000#64) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) + 16#64 := by rw [hs1DstB0]
        have hd8  : (((BitVec.ofNat 64 ly + 130#64) <<< 5) + 0x2000#64) + 8#64  = ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) + 8#64  := by rw [hs1DstB0]
        have hs16 : ((BitVec.ofNat 64 s1i1 <<< 5) + 0x5c800#64) + 16#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) + 16#64 := by rw [hs1Src1]
        have hs8  : ((BitVec.ofNat 64 s1i1 <<< 5) + 0x5c800#64) + 8#64  = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) + 8#64  := by rw [hs1Src1]
        rw [hd16, hd8, hs1DstB0, hs16, hs8, hs1Src1]
        exact ⟨bgsAccessValid8 (by rw [hs1DstBN 16 (by omega)]; omega) (by rw [hs1DstBN 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hs1DstBN 8 (by omega)]; omega) (by rw [hs1DstBN 8 (by omega)]; omega),
               bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hs1DstBN 0 (by omega)]; omega)
                               (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hs1DstBN 0 (by omega)]; omega),
               bgsAccessValid8 (by rw [hs1SrcN s1i1 hs1i1Lt 16 (by omega)]; omega) (by rw [hs1SrcN s1i1 hs1i1Lt 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hs1SrcN s1i1 hs1i1Lt 8 (by omega)]; omega) (by rw [hs1SrcN s1i1 hs1i1Lt 8 (by omega)]; omega),
               bgsAccessValid8 (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hs1SrcN s1i1 hs1i1Lt 0 (by omega)]; omega)
                               (by rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hs1SrcN s1i1 hs1i1Lt 0 (by omega)]; omega)⟩)
  set s1b := hsScInit1bSym.res.st.toState s1a (hsScInit1bSym.res.pc.eval s1a + ((base + 0x35c#64) - 0x1000#64))
  have hs1bpc : s1b.pc = base + 0x388#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScInit1bSym.res, E.eval]
    exact bv_reloc_off base 0x35c#64 0x102c#64 0x388#64 (by decide)
  have hs1bpr : RegsPreserved [.x7, .x10, .x11, .x12, .x29] s1a s1b := regsPreserved_of_sym hsPresScInit1b s1a _
  have hs1bm : MemEqOutside [(0x2000 + 32 * (130 + ly), 0x2000 + 32 * (130 + ly) + 24)] s1a s1b := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsScInit1bSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [sg_sh_5, hs1a_20, hs1a_30, show (ADDR_NARR : Word) = 0x2000#64 from rfl, BitVec.add_comm 0x2000#64 _, hs1DstB0]
      intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hs1DstBN 16 (by omega)] at h | rw [hs1DstBN 8 (by omega)] at h
               | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hs1DstBN 0 (by omega)] at h)
        omega))
  have hs1b_s1b : NodeAt s1b (ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly))) (chs.getD s1i1 0) := by
    have hsrcNd := hs1a_chs s1i1 (by omega)
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)))
    have hdstEq : s1a.getReg .x30 + ((s1a.getReg .x20 + 130#64) <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly)) := by
      rw [hs1a_20, hs1a_30, show (ADDR_NARR : Word) = 0x2000#64 from rfl, BitVec.add_comm 0x2000#64 _, hs1DstB0]
    have hsrcEq : s1a.getReg .x28 + (s1a.getReg .x8 <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) := by
      rw [hs1a_8, hs1a_28, show (ADDR_SG_CHAINS : Word) = 0x5c800#64 from rfl, BitVec.add_comm 0x5c800#64 _, hs1Src1]
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1bSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq]; have h := hne 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq]; have h := hne 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq, BitVec.add_zero])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsrcEq]; try rw [BitVec.add_zero]
      exact hsrcNd.1
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1bSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq]; exact hne 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsrcEq]; exact hsrcNd.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsScInit1bSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hdstEq])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hsrcEq]; exact hsrcNd.2.2
  have hs1b_s1a : NodeAt s1b (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (chs.getD s1i0 0) :=
    hs1a_s1a.of_memEqOutside hs1bm
      (fun r hr => by simp at hr; subst hr; left; have := hs1DstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; rw [this]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [hs1DstAN 8 (by omega)]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [hs1DstAN 16 (by omega)]; omega)
  have hs1abm : MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                              (0x2000 + 32 * (130 + ly), 0x2000 + 32 * (130 + ly) + 24)] s s1b :=
    (hs1am.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
      (hs1bm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
  have hs1b_27 : s1b.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs1bpr .x27 (by simp)).trans ((hs1apr .x27 (by simp)).trans h27)
  have hs1b_30 : s1b.getReg .x30 = ADDR_NARR := (hs1bpr .x30 (by simp)).trans hs1a_30
  -- Block 2: `[226..229]` init `t4 = NARR[htChainNarrOff ly]`, `t2 = 0`
  have hstI2 := symRun_reloc hsScInit2Sym hsIndepScInit2 (CodeAt.sub hc 226 4 (by decide)) s1b hs1bpc
    (by dsimp only [Result.obligs, Oblig.all, hsScInit2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1b_27]; exact bgsAccessValid8 (by rw [hmeta112]; omega) (by rw [hmeta112]; omega))
  set s1 := hsScInit2Sym.res.st.toState s1b (hsScInit2Sym.res.pc.eval s1b + ((base + 0x388#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x398#64 := by
    rw [SymState.toState_pc]; dsimp only [hsScInit2Sym.res, E.eval]
    exact bv_reloc_off base 0x388#64 0x1010#64 0x398#64 (by decide)
  have hs1pr2 : RegsPreserved [.x7, .x29] s1b s1 := regsPreserved_of_sym hsPresScInit2 s1b _
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30] s s1 :=
    (hs1apr.sgComp (hs1bpr.sgWeaken (by decide))).sgComp (hs1pr2.sgWeaken (by decide))
  have hs1m2 : ∀ a, s1.getMem a = s1b.getMem a := SymState.memEq_of_nil hsMemScInit2 s1b _
  have hs1m : MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                            (0x2000 + 32 * (130 + ly), 0x2000 + 32 * (130 + ly) + 24)] s s1 :=
    fun a ha => (hs1m2 a).trans (hs1abm a ha)
  have hs1_s1a : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (chs.getD s1i0 0) :=
    ⟨(hs1m2 _).trans hs1b_s1a.1, (hs1m2 _).trans hs1b_s1a.2.1, (hs1m2 _).trans hs1b_s1a.2.2⟩
  have hs1_s1b : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (130 + ly))) (chs.getD s1i1 0) :=
    ⟨(hs1m2 _).trans hs1b_s1b.1, (hs1m2 _).trans hs1b_s1b.2.1, (hs1m2 _).trans hs1b_s1b.2.2⟩
  have h29_s1 : s1.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsScInit2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, hs1b_27, hs1b_30, hs1abm _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (right; rw [hmeta112]; omega)),
      hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [BitVec.add_comm]; exact bv_narr_shift (htChainNarrOff ly) (by omega)
  obtain ⟨stL, t, hstL, hstLLe, htpc, htpr1, htm1, htArr⟩ :=
    hs_sc_loop hc (htL ly) s1i0 s1i1 (htChainNarrOff ly) chs hL hs1i0Lt hs1i1Lt hs1ne hdst.2.2 hchsLen (htL ly) 0 (by omega) s1
      (by rw [if_neg (by omega)]; exact hs1pc)
      ((hs1pr2 .x6 (by simp)).trans ((hs1bpr .x6 (by simp)).trans hs1a_6))
      ((hs1pr2 .x8 (by simp)).trans ((hs1bpr .x8 (by simp)).trans hs1a_8))
      (by rw [SymState.toState_getReg]; rfl)
      ((hs1pr .x25 (by simp)).trans h25)
      ((hs1pr2 .x28 (by simp)).trans ((hs1bpr .x28 (by simp)).trans hs1a_28))
      (by simpa [splitPrefix_zero] using h29_s1)
      (fun j hj => (hchs j hj).of_memEqOutside hs1m
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)))
      ⟨rfl, fun j hj => by simp [splitPrefix_zero] at hj⟩
  rw [splitPrefix_full ly wdigs chs hchsLen] at htArr
  simp only [splitPrefix_zero, List.length_nil, Nat.add_zero] at htm1
  refine ⟨_, t, ((hstI1.trans hstI1b).trans hstI2).trans hstL,
    by dsimp only [hsScInit1Sym.res, hsScInit1bSym.res, hsScInit2Sym.res]; omega, htpc,
    (hs1pr.sgWeaken (by decide)).sgComp (htpr1.sgWeaken (by decide)), ?_, ?_, ?_, htArr⟩
  · exact (hs1m.sgWeaken (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
      (htm1.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩))
  · exact hs1_s1a.of_memEqOutside htm1
      (fun r hr => by simp at hr; subst hr; left; have := hs1DstAN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; rw [this]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [hs1DstAN 8 (by omega)]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [hs1DstAN 16 (by omega)]; omega)
  · exact hs1_s1b.of_memEqOutside htm1
      (fun r hr => by simp at hr; subst hr; right; have := hs1DstBN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; rw [this]; omega)
      (fun r hr => by simp at hr; subst hr; right; rw [hs1DstBN 8 (by omega)]; omega)
      (fun r hr => by simp at hr; subst hr; right; rw [hs1DstBN 16 (by omega)]; omega)

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail
