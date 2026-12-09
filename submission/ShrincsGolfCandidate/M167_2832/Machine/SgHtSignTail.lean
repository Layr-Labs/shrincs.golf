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

private theorem tail_bv_xor_one (x : Nat) (_hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor]

/-! ### Symbolic Blocks (`165..236`) -/

private def hsCaInit  : List (BitVec 32) := (CODE_ht_sign.drop 165).take 7
private def hsCaBody  : List (BitVec 32) := (CODE_ht_sign.drop 172).take 10
private def hsL3AInit : List (BitVec 32) := (CODE_ht_sign.drop 185).take 6
private def hsL3ABody : List (BitVec 32) := (CODE_ht_sign.drop 191).take 13
private def cpInit1 : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 0).take 19
private def cpInit2 : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 19).take 8
private def cpInit3 : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 27).take 4
private def cpChk0  : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 31).take 1
private def cpChk1  : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 32).take 1
private def cpCopy  : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 33).take 9
private def cpNext  : List (BitVec 32) := (CODE_ht_sg_copy_c2_SG.drop 42).take 2

shrincs_block hsCaInitSym  := symRun {} hsCaInit  0x1000#64 10
shrincs_block hsCaBodySym  := symRun {} hsCaBody  0x1000#64 14
shrincs_block hsL3AInitSym := symRun {} hsL3AInit 0x1000#64 10
shrincs_block hsL3ABodySym := symRun {} hsL3ABody 0x1000#64 16
shrincs_block cpInit1Sym   := symRun {} cpInit1   0x1000#64 24
shrincs_block cpInit2Sym   := symRun {} cpInit2   0x1000#64 12
shrincs_block cpInit3Sym   := symRun {} cpInit3   0x1000#64 8
shrincs_block cpChk0Sym    := symRun {} cpChk0    0x1000#64 4
shrincs_block cpChk1Sym    := symRun {} cpChk1    0x1000#64 4
shrincs_block cpCopySym    := symRun {} cpCopy    0x1000#64 12
shrincs_block cpNextSym    := symRun {} cpNext    0x1000#64 5

private theorem hsIndepCaInit  : allPcIndep hsCaInit  = true := rfl
private theorem hsIndepCaBody  : allPcIndep hsCaBody  = true := rfl
private theorem hsIndepL3AInit : allPcIndep hsL3AInit = true := rfl
private theorem hsIndepL3ABody : allPcIndep hsL3ABody = true := rfl
private theorem cpIndepInit1   : allPcIndep cpInit1   = true := rfl
private theorem cpIndepInit2   : allPcIndep cpInit2   = true := rfl
private theorem cpIndepInit3   : allPcIndep cpInit3   = true := rfl
private theorem cpIndepChk0    : allPcIndep cpChk0    = true := rfl
private theorem cpIndepChk1    : allPcIndep cpChk1    = true := rfl
private theorem cpIndepCopy    : allPcIndep cpCopy    = true := rfl
private theorem cpIndepNext    : allPcIndep cpNext    = true := rfl

private theorem hsPresCaInit  : regFilePreserved [.x5, .x6, .x7] hsCaInitSym.res.st.regs = true := rfl
private theorem hsPresCaBody  : regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30] hsCaBodySym.res.st.regs = true := rfl
private theorem hsPresL3AInit : regFilePreserved [.x5, .x6, .x7, .x28] hsL3AInitSym.res.st.regs = true := rfl
private theorem hsPresL3ABody : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x28, .x29] hsL3ABodySym.res.st.regs = true := rfl
private theorem cpPresInit1   : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] cpInit1Sym.res.st.regs = true := rfl
private theorem cpPresInit2   : regFilePreserved [.x7, .x10, .x11, .x12] cpInit2Sym.res.st.regs = true := rfl
private theorem cpPresInit3   : regFilePreserved [.x7, .x29] cpInit3Sym.res.st.regs = true := rfl
private theorem cpPresChk0    : regFilePreserved [] cpChk0Sym.res.st.regs = true := rfl
private theorem cpPresChk1    : regFilePreserved [] cpChk1Sym.res.st.regs = true := rfl
private theorem cpPresCopy    : regFilePreserved [.x10, .x11, .x12, .x29, .x31] cpCopySym.res.st.regs = true := rfl
private theorem cpPresNext    : regFilePreserved [.x7] cpNextSym.res.st.regs = true := rfl

private theorem hsMemCaInit  : hsCaInitSym.res.st.mem = [] := rfl
private theorem hsMemL3AInit : hsL3AInitSym.res.st.mem = [] := rfl
private theorem cpMemInit3   : cpInit3Sym.res.st.mem = [] := rfl
private theorem cpMemChk0    : cpChk0Sym.res.st.mem = [] := rfl
private theorem cpMemChk1    : cpChk1Sym.res.st.mem = [] := rfl
private theorem cpMemNext    : cpNextSym.res.st.mem = [] := rfl

/-! ### Part 1: `hs_copy_auth_spec` (`165..182`) -/

private theorem bv_narr_off (idx off : Nat) (hidx : idx < 200) (hoff : off ≤ 16) :
    (ADDR_NARR + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega

private theorem bv_narr_shift (idx : Nat) (_hidx : idx < 200) :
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
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h5]; have h := hne 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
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

private theorem tail_l3_sib_lt {lf k : Nat} (hlf : lf < 422) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    (lf / 2 ^ k) ^^^ 1 < l3LvlLen k := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tail_xor_one_lt_even (m := 106) (by omega)
  · exact tail_xor_one_lt_even (m := 53) (by omega)
  · exact tail_xor_one_lt_even (m := 27) (by omega)
  · exact tail_xor_one_lt_even (m := 14) (by omega)
  · exact tail_xor_one_lt_even (m := 7) (by omega)
  · exact tail_xor_one_lt_even (m := 4) (by omega)
  · exact tail_xor_one_lt_even (m := 2) (by omega)

private theorem hs_l3_auth_loop {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 422) :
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
      rw [← pow_add, show k + (9 - k) = 9 by omega]; omega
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
      (hl3.2 k (by omega)).2 _ (tail_l3_sib_lt hlf (by omega) (by omega))
    have h0_eq : ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) <<< 5) =
        ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1))) := by
      rw [BitVec.add_comm]; simpa [ADDR_L3_HEAP] using hsrcA 0 (by omega)
    have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)))
    have hndDst : NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [SymState.toState_getMem]; dsimp only [hsL3ABodySym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h6]; have h := hne 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h6]; have h := hne 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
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
      have hidxP : idx < 2 ^ (9 - lv) := lt_of_lt_of_le hidx (l3LvlLen_le_pow lv hlv)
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
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 422) (s : MachineState)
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

/-! ### Part 3: `hs_split_chains_spec` (`204..205` + `CODE_ht_sg_copy_c2_SG`) -/

private def splitPrefix2 (chs : List Node) (s1i0 s1i1 c : Nat) : List Node :=
  ((chs.take c).zipIdx).filterMap (fun (nd, i) => if i = s1i0 ∨ i = s1i1 then none else some nd)

private theorem splitPrefix2_zero (chs : List Node) (s1i0 s1i1 : Nat) :
    splitPrefix2 chs s1i0 s1i1 0 = [] := rfl

private theorem splitPrefix2_full (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hlen : chs.length = htL ly) :
    splitPrefix2 chs (step1Idx0 ly wdigs) (step1Idx1 ly wdigs) (htL ly) = (splitStep1Chain ly wdigs chs).2 := by
  unfold splitPrefix2 splitStep1Chain; rw [← hlen, List.take_length]

private theorem splitPrefix2_succ {chs : List Node} {s1i0 s1i1 c : Nat} (hc : c < chs.length) :
    splitPrefix2 chs s1i0 s1i1 (c + 1) =
      if c = s1i0 ∨ c = s1i1 then splitPrefix2 chs s1i0 s1i1 c
      else splitPrefix2 chs s1i0 s1i1 c ++ [chs.getD c 0] := by
  unfold splitPrefix2
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.filterMap_append,
    List.length_take_of_le (Nat.le_of_lt hc)]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
  by_cases hEq : c = s1i0 ∨ c = s1i1
  · simp [hEq]
  · simp [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private theorem splitPrefix2_length {chs : List Node} {s1i0 s1i1 c : Nat}
    (hs01 : s1i0 < s1i1) (hc : c ≤ chs.length) :
    (splitPrefix2 chs s1i0 s1i1 c).length =
      c - (if s1i0 < c then 1 else 0) - (if s1i1 < c then 1 else 0) := by
  induction c with
  | zero => simp [splitPrefix2_zero]
  | succ c' ih =>
    rw [splitPrefix2_succ (by omega)]
    by_cases hEq : c' = s1i0 ∨ c' = s1i1
    · rw [if_pos hEq, ih (by omega)]; rcases hEq with rfl | rfl <;> split_ifs <;> omega
    · rw [if_neg hEq, List.length_append, List.length_singleton, ih (by omega)]; split_ifs <;> omega

private theorem hs_cp_loop {image : Image}
    (hcp : CodeAt image SG_PC_ht_sg_copy_c2 CODE_ht_sg_copy_c2_SG)
    (L s1i0 s1i1 dstOff : Nat) (chs : List Node)
    (hL : 2 ≤ L ∧ L ≤ 22) (hs01 : s1i0 < s1i1) (hs1i1 : s1i1 < L)
    (hdst : dstOff + L ≤ 180) (hchsLen : chs.length = L) :
    ∀ (rem c : Nat), c + rem = L →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sg_copy_c2 + (if rem = 0 then 0xb0#64 else 0x7c#64) →
        s.getReg .x6  = BitVec.ofNat 64 s1i0 →
        s.getReg .x13 = BitVec.ofNat 64 s1i1 →
        s.getReg .x7  = BitVec.ofNat 64 c →
        s.getReg .x25 = BitVec.ofNat 64 L →
        s.getReg .x28 = ADDR_SG_CHAINS →
        s.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 c).length)) →
        SgChainsInMem s chs →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix2 chs s1i0 s1i1 c).length (splitPrefix2 chs s1i0 s1i1 c) →
        ∃ st t,
          Steps image s st st t ∧ st ≤ 13 * rem ∧
          t.pc = SG_PC_ht_sg_copy_c2 + 0xb0#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 c).length),
                         0x2000 + 32 * (dstOff + (L - 2)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - 2) (splitPrefix2 chs s1i0 s1i1 L) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set cbase := SG_PC_ht_sg_copy_c2
  intro rem
  induction rem with
  | zero =>
    intro c hsum s hpc _ _ _ _ _ _ _ hacc
    have hcL : c = L := by omega
    subst c
    simp only [↓reduceIte, Nat.mul_zero] at hpc ⊢
    have hlen : (splitPrefix2 chs s1i0 s1i1 L).length = L - 2 := by
      rw [splitPrefix2_length hs01 (by omega), if_pos (by omega), if_pos (by omega)]; omega
    rw [hlen] at hacc
    exact ⟨0, s, Steps.refl s, le_rfl, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro c hsum s hpc h6 h13 h7 h25 h28 h29 hchs hacc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hcLt : c < L := by omega
    have hprefLen : (splitPrefix2 chs s1i0 s1i1 c).length =
        c - (if s1i0 < c then 1 else 0) - (if s1i1 < c then 1 else 0) :=
      splitPrefix2_length hs01 (by omega)
    have hstC0 := symRun_reloc cpChk0Sym cpIndepChk0 (CodeAt.sub hcp 31 1 (by decide)) s hpc (by trivial)
    set s1 := cpChk0Sym.res.st.toState s (cpChk0Sym.res.pc.eval s + ((cbase + 0x7c#64) - 0x1000#64))
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym cpPresChk0 s _ r (by simp)
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cpMemChk0 s _
    have hc1_bv : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Helper for `cpNext` (`42..43`) from `sPre` at `cbase + 0xa8`
    have hrunNext : ∀ (sPre : MachineState) (stPre : Nat),
        Steps image s stPre stPre sPre → stPre ≤ 11 →
        sPre.pc = cbase + 0xa8#64 →
        RegsPreserved [.x10, .x11, .x12, .x29, .x31] s sPre →
        MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 c).length),
                       0x2000 + 32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 (c + 1)).length))] s sPre →
        sPre.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 (c + 1)).length)) →
        SgChainsInMem sPre chs →
        NodeArrayAt sPre (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (splitPrefix2 chs s1i0 s1i1 (c + 1)).length (splitPrefix2 chs s1i0 s1i1 (c + 1)) →
        ∃ st t, Steps image s st st t ∧ st ≤ 13 * (rem' + 1) ∧ t.pc = cbase + 0xb0#64 ∧
          RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 c).length),
                         0x2000 + 32 * (dstOff + (L - 2)))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - 2) (splitPrefix2 chs s1i0 s1i1 L) := by
      intro sPre stPre hstPre hstPreLe hpcPre hprPre hmPre h29Pre hchsPre haccPre
      have hstN := symRun_reloc cpNextSym cpIndepNext (CodeAt.sub hcp 42 2 (by decide)) sPre hpcPre (by trivial)
      set sN := cpNextSym.res.st.toState sPre (cpNextSym.res.pc.eval sPre + ((cbase + 0xa8#64) - 0x1000#64))
      have hsNpr : RegsPreserved [.x7] sPre sN := regsPreserved_of_sym cpPresNext sPre _
      have hsNm : ∀ a, sN.getMem a = sPre.getMem a := SymState.memEq_of_nil cpMemNext sPre _
      have h7Pre : sPre.getReg .x7 = BitVec.ofNat 64 c := (hprPre .x7 (by simp)).trans h7
      have h25Pre : sPre.getReg .x25 = BitVec.ofNat 64 L := (hprPre .x25 (by simp)).trans h25
      have hsNpc : sN.pc = cbase + (if rem' = 0 then 0xb0#64 else 0x7c#64) := by
        rw [SymState.toState_pc]; dsimp only [cpNextSym.res]
        by_cases hr0 : rem' = 0
        · rw [if_pos hr0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off cbase 0xa8#64 0x1008#64 0xb0#64 (by decide)
        · rw [if_neg hr0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h7Pre, h25Pre, hc1_bv]
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off cbase 0xa8#64 0x0fd4#64 0x7c#64 (by decide)
      have hsNpr_s : RegsPreserved [.x7, .x10, .x11, .x12, .x29, .x31] s sN :=
        (hprPre.sgWeaken (by decide)).sgComp (hsNpr.sgWeaken (by decide))
      have hlenMono : (splitPrefix2 chs s1i0 s1i1 c).length ≤ (splitPrefix2 chs s1i0 s1i1 (c + 1)).length := by
        rw [splitPrefix2_succ (by omega)]; split_ifs <;> simp
      have hlenLeL : (splitPrefix2 chs s1i0 s1i1 (c + 1)).length ≤ L - 2 := by
        rw [splitPrefix2_length hs01 (by omega)]; split_ifs <;> omega
      have hsNm_s : MemEqOutside [(0x2000 + 32 * (dstOff + (splitPrefix2 chs s1i0 s1i1 c).length),
                                   0x2000 + 32 * (dstOff + (L - 2)))] s sN := fun a ha => by
        rw [hsNm a]; exact hmPre a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h ⊢; omega))
      obtain ⟨stR, t, hstR, hstRle, htpc, htpr, htmR, htArr⟩ :=
        ih (c + 1) (by omega) sN hsNpc
          ((hsNpr_s .x6 (by decide)).trans h6) ((hsNpr_s .x13 (by decide)).trans h13)
          (by rw [SymState.toState_getReg]; dsimp only [cpNextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h7Pre, hc1_bv])
          ((hsNpr_s .x25 (by decide)).trans h25) ((hsNpr_s .x28 (by decide)).trans h28)
          ((hsNpr .x29 (by decide)).trans h29Pre)
          (fun j hj => ⟨(hsNm _).trans (hchsPre j hj).1, (hsNm _).trans (hchsPre j hj).2.1, (hsNm _).trans (hchsPre j hj).2.2⟩)
          ⟨haccPre.1, fun j hj => ⟨(hsNm _).trans (haccPre.2 j hj).1, (hsNm _).trans (haccPre.2 j hj).2.1, (hsNm _).trans (haccPre.2 j hj).2.2⟩⟩
      exact ⟨stPre + 2 + stR, t,
        Steps.of_eq ((hstPre.trans hstN).trans hstR) (by dsimp only [cpNextSym.res]) (by dsimp only [cpNextSym.res]),
        by omega, htpc, hsNpr_s.sgComp htpr,
        hsNm_s.trans (htmR.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), htArr⟩
    by_cases hEq0 : c = s1i0
    · -- Skip `c = s1i0`: `[31]` branches to `[42]` (`cbase + 0xa8`)
      have hs1pc : s1.pc = cbase + 0xa8#64 := by
        rw [SymState.toState_pc]; dsimp only [cpChk0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h7, h6, hEq0]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off cbase 0x7c#64 0x102c#64 0xa8#64 (by decide)
      have hspEq : splitPrefix2 chs s1i0 s1i1 (c + 1) = splitPrefix2 chs s1i0 s1i1 c := by
        rw [splitPrefix2_succ (by omega), if_pos (Or.inl hEq0)]
      exact hrunNext s1 1 (Steps.of_eq hstC0 rfl rfl)
        (by decide) hs1pc (fun r _ => hs1r r) (fun a _ => hs1m a)
        (by rw [hs1r, h29, hspEq])
        (fun j hj => ⟨(hs1m _).trans (hchs j hj).1, (hs1m _).trans (hchs j hj).2.1, (hs1m _).trans (hchs j hj).2.2⟩)
        (by rw [hspEq]; exact ⟨hacc.1, fun j hj => ⟨(hs1m _).trans (hacc.2 j hj).1, (hs1m _).trans (hacc.2 j hj).2.1, (hs1m _).trans (hacc.2 j hj).2.2⟩⟩)
    · -- `[31]` falls through to `[32]` (`cbase + 0x80`)
      have hs1pc : s1.pc = cbase + 0x80#64 := by
        rw [SymState.toState_pc]; dsimp only [cpChk0Sym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval]; rw [h7, h6]
          simp only [beq_eq_false_iff_ne]; intro heq
          have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega)]
        dsimp only [E.eval]; exact bv_reloc_off cbase 0x7c#64 0x1004#64 0x80#64 (by decide)
      have hstC1 := symRun_reloc cpChk1Sym cpIndepChk1 (CodeAt.sub hcp 32 1 (by decide)) s1 hs1pc (by trivial)
      set s1b := cpChk1Sym.res.st.toState s1 (cpChk1Sym.res.pc.eval s1 + ((cbase + 0x80#64) - 0x1000#64))
      have hs1br : ∀ r, s1b.getReg r = s.getReg r := fun r => (regsPreserved_of_sym cpPresChk1 s1 _ r (by simp)).trans (hs1r r)
      have hs1bm : ∀ a, s1b.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil cpMemChk1 s1 _ a).trans (hs1m a)
      by_cases hEq1 : c = s1i1
      · -- Skip `c = s1i1`: `[32]` branches to `[42]` (`cbase + 0xa8`)
        have hs1bpc : s1b.pc = cbase + 0xa8#64 := by
          rw [SymState.toState_pc]; dsimp only [cpChk1Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h13, hEq1]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off cbase 0x80#64 0x1028#64 0xa8#64 (by decide)
        have hspEq : splitPrefix2 chs s1i0 s1i1 (c + 1) = splitPrefix2 chs s1i0 s1i1 c := by
          rw [splitPrefix2_succ (by omega), if_pos (Or.inr hEq1)]
        exact hrunNext s1b 2 (Steps.of_eq (hstC0.trans hstC1)
            (by dsimp only [cpChk0Sym.res, cpChk1Sym.res]) (by dsimp only [cpChk0Sym.res, cpChk1Sym.res]))
          (by decide) hs1bpc (fun r _ => hs1br r) (fun a _ => hs1bm a)
          (by rw [hs1br, h29, hspEq])
          (fun j hj => ⟨(hs1bm _).trans (hchs j hj).1, (hs1bm _).trans (hchs j hj).2.1, (hs1bm _).trans (hchs j hj).2.2⟩)
          (by rw [hspEq]; exact ⟨hacc.1, fun j hj => ⟨(hs1bm _).trans (hacc.2 j hj).1, (hs1bm _).trans (hacc.2 j hj).2.1, (hs1bm _).trans (hacc.2 j hj).2.2⟩⟩)
      · -- Copy `chs[c]` (`33..41`): `[32]` falls through to `cbase + 0x84`
        have hs1bpc : s1b.pc = cbase + 0x84#64 := by
          rw [SymState.toState_pc]; dsimp only [cpChk1Sym.res]
          rw [sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, h7, h13]
            simp only [beq_eq_false_iff_ne]; intro heq
            have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega)]
          dsimp only [E.eval]; exact bv_reloc_off cbase 0x80#64 0x1004#64 0x84#64 (by decide)
        set wLen := (splitPrefix2 chs s1i0 s1i1 c).length
        have hwLenLt : wLen < L - 2 := by
          rw [hprefLen]; split_ifs <;> omega
        have hsrc0 : ADDR_SG_CHAINS + (BitVec.ofNat 64 c <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        have hsrcN : ∀ off : Nat, off ≤ 16 → (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * c + off :=
          fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
        have hdstN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (dstOff + wLen) + off :=
          fun off ho => bv_narr_off (dstOff + wLen) off (by omega) ho
        have hstCp := symRun_reloc cpCopySym cpIndepCopy (CodeAt.sub hcp 33 9 (by decide)) s1b hs1bpc
          (by dsimp only [Result.obligs, Oblig.all, cpCopySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [sg_sh_5, hs1br, hs1br, hs1br, h7, h28, h29, hsrc0]
              exact ⟨bgsAccessValid8 (by rw [hdstN 16 (by omega)]; omega) (by rw [hdstN 16 (by omega)]; omega),
                     bgsAccessValid8 (by rw [hdstN 8 (by omega)]; omega) (by rw [hdstN 8 (by omega)]; omega),
                     bgsAccessValid8 (by have h0 := hdstN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)
                                     (by have h0 := hdstN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega),
                     bgsAccessValid8 (by rw [hsrcN 16 (by omega)]; omega) (by rw [hsrcN 16 (by omega)]; omega),
                     bgsAccessValid8 (by rw [hsrcN 8 (by omega)]; omega) (by rw [hsrcN 8 (by omega)]; omega),
                     bgsAccessValid8 (by have h0 := hsrcN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)
                                     (by have h0 := hsrcN 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)⟩)
        set s2 := cpCopySym.res.st.toState s1b (cpCopySym.res.pc.eval s1b + ((cbase + 0x84#64) - 0x1000#64))
        have hs2pc : s2.pc = cbase + 0xa8#64 := by
          rw [SymState.toState_pc]; dsimp only [cpCopySym.res, E.eval]
          exact bv_reloc_off cbase 0x84#64 0x1024#64 0xa8#64 (by decide)
        have hs2pr1 : RegsPreserved [.x10, .x11, .x12, .x29, .x31] s1b s2 := regsPreserved_of_sym cpPresCopy s1b _
        have hs2m1 : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s1b s2 := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [cpCopySym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; intro heq; subst heq
            rcases ha _ (List.mem_cons_self ..) with h | h <;> (
              dsimp only at h
              (first | rw [hdstN 16 (by omega)] at h | rw [hdstN 8 (by omega)] at h
                     | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, hdstN 0 (by omega)] at h)
              omega))
        have hspSucc : splitPrefix2 chs s1i0 s1i1 (c + 1) = splitPrefix2 chs s1i0 s1i1 c ++ [chs.getD c 0] := by
          rw [splitPrefix2_succ (by omega), if_neg (by tauto)]
        have hlenSucc : (splitPrefix2 chs s1i0 s1i1 (c + 1)).length = wLen + 1 := by
          rw [hspSucc, List.length_append, List.length_singleton]
        have hsrcNd := hchs c (by omega)
        have hne := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)))
        have hndDst : NodeAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen))) (chs.getD c 0) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [cpCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; have h := hne 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29, BitVec.add_zero])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.1
          · rw [SymState.toState_getMem]; dsimp only [cpCopySym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29]; exact hne 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.1
          · rw [SymState.toState_getMem]; dsimp only [cpCopySym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1br, h29])]
            dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1br, hs1br, h7, h28, hsrc0, hs1bm]; exact hsrcNd.2.2
        have hs2m : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s s2 :=
          fun a ha => (hs2m1 a ha).trans (hs1bm a)
        have hacc2 : NodeArrayAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (wLen + 1) (splitPrefix2 chs s1i0 s1i1 c ++ [chs.getD c 0]) :=
          nodeArrayAt_append
            (hacc.of_memEqOutside hs2m (by simp [ADDR_NARR]; omega) (fun r hr => by simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
            (nodeArrayAt_singleton (by
              rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * wLen = 32 * (dstOff + wLen) by omega]; exact hndDst))
        refine hrunNext s2 11 (Steps.of_eq ((hstC0.trans hstC1).trans hstCp)
            (by dsimp only [cpChk0Sym.res, cpChk1Sym.res, cpCopySym.res])
            (by dsimp only [cpChk0Sym.res, cpChk1Sym.res, cpCopySym.res])) le_rfl
          hs2pc (fun r hr => (hs2pr1 r hr).trans (hs1br r))
          (hs2m.sgWeaken (fun r hr => by simp at hr; subst hr; rw [hlenSucc]; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
          (by rw [SymState.toState_getReg]; dsimp only [cpCopySym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs1br, h29, hlenSucc, BitVec.add_assoc, bv_ofNat_add, show 32 * (dstOff + wLen) + 32 = 32 * (dstOff + (wLen + 1)) by omega])
          (fun j hj => (hchs j hj).of_memEqOutside hs2m
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
          (by rw [hlenSucc, hspSucc]; exact hacc2)

private theorem hs_dec_jal_cp :
    decodeInstruction 0x1c5000ef#32 = some (.base (.JAL .x1 (0x9c4#21))) := rfl
private theorem hs_dec_j_237 :
    decodeInstruction 0x0800006f#32 = some (.base (.JAL .x0 (0x80#21))) := rfl

theorem hs_split_chains_spec {image : Image}
    (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (hcp : CodeAt image SG_PC_ht_sg_copy_c2 CODE_ht_sg_copy_c2_SG)
    (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hly : ly < 4) (hchsLen : chs.length = htL ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x330#64)
    (hro : RodataAt s)
    (hs1i0 : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly wdigs))
    (hs1i1 : s.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly wdigs))
    (hchs : SgChainsInMem s chs)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let ((s1a, s1b), restChs) := splitStep1Chain ly wdigs chs
    ∃ st t,
      Steps image s st st t ∧ st ≤ 340 ∧
      t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24),
                    (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 2))] s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) s1a ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) s1b ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 2) restChs := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  set cbase := SG_PC_ht_sg_copy_c2
  set s1i0 := step1Idx0 ly wdigs
  set s1i1 := step1Idx1 ly wdigs
  have hs01 : s1i0 < s1i1 := step1Idx0_lt_step1Idx1 ly wdigs
  have hs1i1Lt : s1i1 < htL ly := step1Idx1_lt ly wdigs
  have hs1i0Lt : s1i0 < htL ly := lt_trans hs01 hs1i1Lt
  have hL : 2 ≤ htL ly ∧ htL ly ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdst : 9 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  -- 1. `[204]` `jal ra, ht_sg_copy_c2`
  have hf204 : fetch image s = some (.base (.JAL .x1 0x9c4#21)) := by
    rw [CodeAt.fetch_at hc 204 0x1c5000ef#32 (by decide) s hpc, hs_dec_jal_cp]
  have hj204 := Steps.of_jal_ra hf204
  set s0 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x9c4#21) with hs0
  have hs0pc : s0.pc = cbase := by
    rw [hs0]; change s.pc + signExtend21 0x9c4#21 = _; rw [hpc]; decide
  have hs0_ra : s0.getReg .x1 &&& ~~~1#64 = base + 0x334#64 := by
    rw [hs0, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  have hs0r : ∀ r, r ≠ .x1 → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs0m : ∀ a, s0.getMem a = s.getMem a := fun a => by
    rw [hs0, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Helpers for addresses inside `CODE_ht_sg_copy_c2_SG`
  have hs1i0_mem : s0.getMem 0x1310#64 = BitVec.ofNat 64 s1i0 := by
    rw [hs0m, show (0x1310#64 : Word) = ADDR_WOTS_DIGS + 176#64 from by decide]; exact hs1i0
  have hs1i1_mem : s0.getMem 0x1318#64 = BitVec.ofNat 64 s1i1 := by
    rw [hs0m, show (0x1318#64 : Word) = ADDR_WOTS_DIGS + 184#64 from by decide]; exact hs1i1
  have hsh1 : (BitVec.ofNat 64 ly <<< 1) = BitVec.ofNat 64 (2 * ly) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hs1aDst : ∀ off : Nat, off ≤ 48 →
      (((BitVec.ofNat 64 ly <<< 1) + 1#64) <<< 5) + BitVec.ofNat 64 (0x2000 + off) =
        ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + BitVec.ofNat 64 off := by
    intro off ho; rw [hsh1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]; omega
  have hs1aDst0 : (((BitVec.ofNat 64 ly <<< 1) + 1#64) <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) := by
    simpa using hs1aDst 0 (by decide)
  have hs1aDstN : ∀ off : Nat, off ≤ 48 →
      (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (1 + 2 * ly) + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hs1bDstEq : ∀ off : Nat, off ≤ 16 →
      ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + BitVec.ofNat 64 (32 + off) =
        ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly)) + BitVec.ofNat 64 off := by
    intro off ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hsrcOf : ∀ (idx off : Nat), idx < 22 → off ≤ 16 →
      (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (0x5c800 + off) =
        ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off := by
    intro idx off hi ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_SG_CHAINS, Nat.shiftLeft_eq]; omega
  have hsrcN : ∀ (idx off : Nat), idx < 22 → off ≤ 16 →
      (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * idx + off :=
    fun idx off hi ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  -- 2. `cpInit1` (`[0..18]`): copy `chs[s1i0]` -> `NARR[1 + 2*ly]`
  have hstI1 := symRun_reloc cpInit1Sym cpIndepInit1 (CodeAt.sub hcp 0 19 (by decide)) s0 (by rw [hs0pc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, cpInit1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20, hs1i0_mem,
          hs1aDst0, hs1aDst 8 (by decide), hs1aDst 16 (by decide),
          show (BitVec.ofNat 64 s1i0 <<< 5) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i0) by simpa using hsrcOf s1i0 0 (by omega) (by decide),
          hsrcOf s1i0 8 (by omega) (by decide), hsrcOf s1i0 16 (by omega) (by decide)]
        exact ⟨bgsAccessValid8 (by rw [hs1aDstN 16 (by decide)]; omega) (by rw [hs1aDstN 16 (by decide)]; omega),
               bgsAccessValid8 (by rw [hs1aDstN 8 (by decide)]; omega) (by rw [hs1aDstN 8 (by decide)]; omega),
               bgsAccessValid8 (by have h0 := hs1aDstN 0 (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)
                               (by have h0 := hs1aDstN 0 (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega),
               bgsAccessValid8 (by rw [hsrcN s1i0 16 (by omega) (by decide)]; omega) (by rw [hsrcN s1i0 16 (by omega) (by decide)]; omega),
               bgsAccessValid8 (by rw [hsrcN s1i0 8 (by omega) (by decide)]; omega) (by rw [hsrcN s1i0 8 (by omega) (by decide)]; omega),
               bgsAccessValid8 (by have h0 := hsrcN s1i0 0 (by omega) (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)
                               (by have h0 := hsrcN s1i0 0 (by omega) (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)⟩)
  set s1a := cpInit1Sym.res.st.toState s0 (cpInit1Sym.res.pc.eval s0 + ((cbase + 0#64) - 0x1000#64))
  have hs1apc : s1a.pc = cbase + 0x4c#64 := by
    rw [SymState.toState_pc]; dsimp only [cpInit1Sym.res, E.eval]
    exact bv_reloc_off cbase 0#64 0x104c#64 0x4c#64 (by decide)
  have hs1apr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s0 s1a :=
    regsPreserved_of_sym cpPresInit1 s0 _
  have hs1am : MemEqOutside [(0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (1 + 2 * ly) + 24)] s0 s1a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [cpInit1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20]
      (first | rw [hs1aDst 16 (by decide)] | rw [hs1aDst 8 (by decide)] | rw [hs1aDst0])
      intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hs1aDstN 16 (by decide)] at h | rw [hs1aDstN 8 (by decide)] at h
               | (have h0 := hs1aDstN 0 (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0] at h))
        omega))
  have hne1a := sg_bv_add_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)))
  have hsrc0Nd := hchs s1i0 (by omega)
  have hnd1a : NodeAt s1a (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) (chs.getD s1i0 0) := by
    have hd0 : ((s0.getReg .x20 <<< ((1#64 : Word).toNat % 64)) + 1#64) <<< ((5#64 : Word).toNat % 64) + 0x2000#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) := by
      rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20, hs1aDst0]
    have hd8 : ((s0.getReg .x20 <<< ((1#64 : Word).toNat % 64)) + 1#64) <<< ((5#64 : Word).toNat % 64) + 0x2008#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + 8#64 := by
      rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20]; exact hs1aDst 8 (by decide)
    have hd16 : ((s0.getReg .x20 <<< ((1#64 : Word).toNat % 64)) + 1#64) <<< ((5#64 : Word).toNat % 64) + 0x2010#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + 16#64 := by
      rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20]; exact hs1aDst 16 (by decide)
    have hsrc0Addr : (s0.getMem 0x1310#64 <<< ((5#64 : Word).toNat % 64)) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i0) := by
      rw [sg_sh_5, hs1i0_mem]; simpa using hsrcOf s1i0 0 (by omega) (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [cpInit1Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd16]; have h := hne1a 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd8]; have h := hne1a 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd0])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [hsrc0Addr, hs0m]; exact hsrc0Nd.1
    · rw [SymState.toState_getMem]; dsimp only [cpInit1Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd16]; exact hne1a 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd8])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1i0_mem, hsrcOf s1i0 8 (by omega) (by decide), hs0m]; exact hsrc0Nd.2.1
    · rw [SymState.toState_getMem]; dsimp only [cpInit1Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hd16])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1i0_mem, hsrcOf s1i0 16 (by omega) (by decide), hs0m]; exact hsrc0Nd.2.2
  have hs1a_6 : s1a.getReg .x6 = BitVec.ofNat 64 s1i0 := by
    rw [SymState.toState_getReg]; dsimp only [cpInit1Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; exact hs1i0_mem
  have hs1a_13 : s1a.getReg .x13 = BitVec.ofNat 64 s1i1 := by
    rw [SymState.toState_getReg]; dsimp only [cpInit1Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; exact hs1i1_mem
  have hs1a_28 : s1a.getReg .x28 = ADDR_SG_CHAINS := rfl
  have hs1a_29 : s1a.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) := by
    rw [SymState.toState_getReg]; dsimp only [cpInit1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sg_sh_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0r .x20 (by decide), h20, hs1aDst0]
  have hs1a_30 : s1a.getReg .x30 = ADDR_NARR := rfl
  -- 3. `cpInit2` (`[19..26]`): copy `chs[s1i1]` -> `NARR[2 + 2*ly]` (`t4 + 32/40/48`)
  have hstI2 := symRun_reloc cpInit2Sym cpIndepInit2 (CodeAt.sub hcp 19 8 (by decide)) s1a hs1apc
    (by dsimp only [Result.obligs, Oblig.all, cpInit2Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, hs1a_13, hs1a_28, hs1a_29,
          show ADDR_SG_CHAINS + (BitVec.ofNat 64 s1i1 <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) by
            rw [BitVec.add_comm]; simpa [ADDR_SG_CHAINS] using hsrcOf s1i1 0 (by omega) (by decide)]
        exact ⟨bgsAccessValid8 (by rw [hs1aDstN 48 (by decide)]; omega) (by rw [hs1aDstN 48 (by decide)]; omega),
               bgsAccessValid8 (by rw [hs1aDstN 40 (by decide)]; omega) (by rw [hs1aDstN 40 (by decide)]; omega),
               bgsAccessValid8 (by rw [hs1aDstN 32 (by decide)]; omega) (by rw [hs1aDstN 32 (by decide)]; omega),
               bgsAccessValid8 (by rw [hsrcN s1i1 16 (by omega) (by decide)]; omega) (by rw [hsrcN s1i1 16 (by omega) (by decide)]; omega),
               bgsAccessValid8 (by rw [hsrcN s1i1 8 (by omega) (by decide)]; omega) (by rw [hsrcN s1i1 8 (by omega) (by decide)]; omega),
               bgsAccessValid8 (by have h0 := hsrcN s1i1 0 (by omega) (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)
                               (by have h0 := hsrcN s1i1 0 (by omega) (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h0 ⊢; rw [h0]; omega)⟩)
  set s1b := cpInit2Sym.res.st.toState s1a (cpInit2Sym.res.pc.eval s1a + ((cbase + 0x4c#64) - 0x1000#64))
  have hs1bpc : s1b.pc = cbase + 0x6c#64 := by
    rw [SymState.toState_pc]; dsimp only [cpInit2Sym.res, E.eval]
    exact bv_reloc_off cbase 0x4c#64 0x1020#64 0x6c#64 (by decide)
  have hs1bpr : RegsPreserved [.x7, .x10, .x11, .x12] s1a s1b := regsPreserved_of_sym cpPresInit2 s1a _
  have hs1bm : MemEqOutside [(0x2000 + 32 * (2 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24)] s1a s1b := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [cpInit2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs1a_29]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hs1aDstN 48 (by decide)] at h | rw [hs1aDstN 40 (by decide)] at h | rw [hs1aDstN 32 (by decide)] at h)
        omega))
  have hsrc1Nd := hchs s1i1 (by omega)
  have hsrc1_s1a : NodeAt s1a (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1)) (chs.getD s1i1 0) :=
    ⟨(hs1am _ (by intro r hr; simp at hr; subst hr; right; rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1)).toNat = 0x5c800 + 32 * s1i1 by have := hsrcN s1i1 0 (by omega) (by decide); simpa using this]; omega)).trans ((hs0m _).trans hsrc1Nd.1),
     (hs1am _ (by intro r hr; simp at hr; subst hr; right; rw [hsrcN s1i1 8 (by omega) (by decide)]; omega)).trans ((hs0m _).trans hsrc1Nd.2.1),
     (hs1am _ (by intro r hr; simp at hr; subst hr; right; rw [hsrcN s1i1 16 (by omega) (by decide)]; omega)).trans ((hs0m _).trans hsrc1Nd.2.2)⟩
  have hnd1b : NodeAt s1b (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) (chs.getD s1i1 0) := by
    have hsrc1Addr : ADDR_SG_CHAINS + (BitVec.ofNat 64 s1i1 <<< 5) = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i1) := by
      rw [BitVec.add_comm]; simpa [ADDR_SG_CHAINS] using hsrcOf s1i1 0 (by omega) (by decide)
    have hd32 : ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly)) = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + 32#64 := by
      simpa using (hs1bDstEq 0 (by decide)).symm
    have hd40 : ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + 40#64 :=
      (hs1bDstEq 8 (by decide)).symm
    have hd48 : ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly)) + 48#64 :=
      (hs1bDstEq 16 (by decide)).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hd32, SymState.toState_getMem]; dsimp only [cpInit2Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29]; exact hne1a 32#64 48#64 (by decide)),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29]; exact hne1a 32#64 40#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1a_13, hs1a_28, hsrc1Addr]; exact hsrc1_s1a.1
    · rw [hd40, SymState.toState_getMem]; dsimp only [cpInit2Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29]; exact hne1a 40#64 48#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1a_13, hs1a_28, hsrc1Addr]; exact hsrc1_s1a.2.1
    · rw [hd48, SymState.toState_getMem]; dsimp only [cpInit2Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1a_29])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sg_sh_5, hs1a_13, hs1a_28, hsrc1Addr]; exact hsrc1_s1a.2.2
  have hs1bm_s : MemEqOutside [(0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24)] s s1b := fun a ha => by
    have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0
    rw [hs1bm a (by intro r hr; simp at hr; subst hr; omega),
        hs1am a (by intro r hr; simp at hr; subst hr; omega), hs0m a]
  -- 4. `cpInit3` (`[27..30]`): load `c_off`, set `t4 = NARR + 32*c_off`, `t2 = 0`
  have hmeta := hro.htMeta ly hly
  have hmeta112 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64).toNat = RODATA_LO + 128 * ly + 112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hs1b_27 : s1b.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
    rw [hs1bpr .x27 (by decide), hs1apr .x27 (by decide), hs0r .x27 (by decide), h27]
  have hstI3 := symRun_reloc cpInit3Sym cpIndepInit3 (CodeAt.sub hcp 27 4 (by decide)) s1b hs1bpc
    (by dsimp only [Result.obligs, Oblig.all, cpInit3Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1b_27]; exact bgsAccessValid8 (by rw [hmeta112]; omega) (by rw [hmeta112]; omega))
  set s1 := cpInit3Sym.res.st.toState s1b (cpInit3Sym.res.pc.eval s1b + ((cbase + 0x6c#64) - 0x1000#64))
  have hs1pc : s1.pc = cbase + 0x7c#64 := by
    rw [SymState.toState_pc]; dsimp only [cpInit3Sym.res, E.eval]
    exact bv_reloc_off cbase 0x6c#64 0x1010#64 0x7c#64 (by decide)
  have hs1pr : RegsPreserved [.x7, .x29] s1b s1 := regsPreserved_of_sym cpPresInit3 s1b _
  have hs1m : ∀ a, s1.getMem a = s1b.getMem a := SymState.memEq_of_nil cpMemInit3 s1b _
  have hs1_29 : s1.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (htChainNarrOff ly + 0)) := by
    rw [SymState.toState_getReg]; dsimp only [cpInit3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, hs1bpr .x30 (by decide), hs1a_30, hs1b_27,
      hs1bm_s _ (by intro r hr; simp at hr; subst hr; right; rw [hmeta112]; omega),
      hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero, BitVec.add_comm]
    exact bv_narr_shift (htChainNarrOff ly) (by omega)
  have hs1m_s : MemEqOutside [(0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24)] s s1 :=
    fun a ha => (hs1m a).trans (hs1bm_s a ha)
  have hchs1 : SgChainsInMem s1 chs := fun j hj =>
    (hchs j hj).of_memEqOutside hs1m_s
      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
  -- 5. Loop `[31..43]` over all `htL ly` chains
  obtain ⟨stL, s2, hstL, hstLle, hs2pc, hs2pr, hs2m, hs2Arr⟩ :=
    hs_cp_loop hcp (htL ly) s1i0 s1i1 (htChainNarrOff ly) chs hL hs01 hs1i1Lt (by omega) hchsLen (htL ly) 0 (by omega) s1
      (by rw [if_neg (by omega)]; exact hs1pc)
      ((hs1pr .x6 (by decide)).trans ((hs1bpr .x6 (by decide)).trans hs1a_6))
      ((hs1pr .x13 (by decide)).trans ((hs1bpr .x13 (by decide)).trans hs1a_13))
      (by rw [SymState.toState_getReg]; rfl)
      ((hs1pr .x25 (by decide)).trans ((hs1bpr .x25 (by decide)).trans ((hs1apr .x25 (by decide)).trans ((hs0r .x25 (by decide)).trans h25))))
      ((hs1pr .x28 (by decide)).trans ((hs1bpr .x28 (by decide)).trans hs1a_28))
      (by simpa [splitPrefix2_zero] using hs1_29) hchs1 ⟨rfl, fun j hj => by rw [splitPrefix2_zero] at hj; exact absurd hj (Nat.not_lt_zero j)⟩
  -- 6. `[44]` `ret` to `base + 0x334`, then `[205]` `j` to `base + 0x3b4`
  have hs2_ra : s2.getReg .x1 &&& ~~~1#64 = base + 0x334#64 := by
    rw [hs2pr .x1 (by decide), hs1pr .x1 (by decide), hs1bpr .x1 (by decide), hs1apr .x1 (by decide)]; exact hs0_ra
  have hret := Steps.of_ret hcp 44 rfl s2 (by rw [hs2pc])
  set s3 := s2.setPC (s2.getReg .x1 &&& ~~~1#64) with hs3
  have hs3pc : s3.pc = base + 0x334#64 := hs2_ra
  have hf205 : fetch image s3 = some (.base (.JAL .x0 0x80#21)) := by
    rw [CodeAt.fetch_at hc 205 0x0800006f#32 (by decide) s3 hs3pc, hs_dec_j_237]
  have hs_step205 : ordinaryStep s3 (.base (.JAL .x0 0x80#21)) = some (s3.setPC (s3.pc + signExtend21 0x80#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hj205 : Steps image s3 1 1 (s3.setPC (s3.pc + signExtend21 0x80#21)) :=
    Steps.step hf205 hs_step205 (Steps.refl _)
  set t := s3.setPC (s3.pc + signExtend21 0x80#21) with ht
  have htpc : t.pc = base + 0x3b4#64 := by
    change s3.pc + signExtend21 0x80#21 = _; rw [hs3pc]; decide
  have ht_r : ∀ r, t.getReg r = s2.getReg r := fun r => by
    rw [ht, MachineState.getReg_setPC, hs3, MachineState.getReg_setPC]
  have ht_m : ∀ a, t.getMem a = s2.getMem a := fun a => by
    rw [ht, MachineState.getMem_setPC, hs3, MachineState.getMem_setPC]
  have hdisjS1 : ∀ a : Word, 0x2000 + 32 * (1 + 2 * ly) ≤ a.toNat → a.toNat < 0x2000 + 32 * (2 + 2 * ly) + 24 →
      s2.getMem a = s1.getMem a := fun a h1 h2 =>
    hs2m a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      simp only [splitPrefix2_zero, List.length_nil, Nat.add_zero]; left; omega)
  have hnd1a_t : NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) (chs.getD s1i0 0) := by
    have h1 := hs1aDstN 0 (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h1
    have h2 := hs1aDstN 8 (by decide); have h3 := hs1aDstN 16 (by decide)
    have hs1a_pres : ∀ a : Word, 0x2000 + 32 * (1 + 2 * ly) ≤ a.toNat → a.toNat < 0x2000 + 32 * (1 + 2 * ly) + 24 →
        s1.getMem a = s1a.getMem a := fun a ha1 ha2 => by
      rw [hs1m a, hs1bm a (by intro r hr; simp at hr; subst hr; left; omega)]
    exact ⟨by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1a_pres _ (by omega) (by omega)]; exact hnd1a.1,
           by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1a_pres _ (by omega) (by omega)]; exact hnd1a.2.1,
           by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1a_pres _ (by omega) (by omega)]; exact hnd1a.2.2⟩
  have hnd1b_t : NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) (chs.getD s1i1 0) := by
    have h1 := bv_narr_off (2 + 2 * ly) 0 (by omega) (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h1
    have h2 := bv_narr_off (2 + 2 * ly) 8 (by omega) (by decide); have h3 := bv_narr_off (2 + 2 * ly) 16 (by omega) (by decide)
    exact ⟨by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1m]; exact hnd1b.1,
           by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1m]; exact hnd1b.2.1,
           by rw [ht_m, hdisjS1 _ (by omega) (by omega), hs1m]; exact hnd1b.2.2⟩
  have hmemAll : MemEqOutside [(0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24),
                               (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 2))] s t := fun a ha => by
    rw [ht_m a, hs2m a (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      simp only [splitPrefix2_zero, List.length_nil, Nat.add_zero]
      have hB := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); dsimp only at hB ⊢; omega)]
    exact hs1m_s a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (List.mem_cons_self ..))
  have hregAll : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t := fun r hr => by
    rw [ht_r,
      hs2pr r (by intro h; apply hr; revert h; cases r <;> decide),
      hs1pr r (by intro h; apply hr; revert h; cases r <;> decide),
      hs1bpr r (by intro h; apply hr; revert h; cases r <;> decide),
      hs1apr r (by intro h; apply hr; revert h; cases r <;> decide),
      hs0r r (by intro h; apply hr; subst h; decide)]
  rw [splitPrefix2_full ly wdigs chs hchsLen] at hs2Arr
  refine ⟨1 + 19 + 8 + 4 + stL + 1 + 1, t,
    Steps.of_eq ((((((hj204.trans hstI1).trans hstI2).trans hstI3).trans hstL).trans hret).trans hj205)
      (by dsimp only [cpInit1Sym.res, cpInit2Sym.res, cpInit3Sym.res])
      (by dsimp only [cpInit1Sym.res, cpInit2Sym.res, cpInit3Sym.res]),
    by omega, htpc, hregAll, hmemAll, hnd1a_t, hnd1b_t,
    ⟨hs2Arr.1, fun j hj => ⟨(ht_m _).trans (hs2Arr.2 j hj).1, (ht_m _).trans (hs2Arr.2 j hj).2.1, (ht_m _).trans (hs2Arr.2 j hj).2.2⟩⟩⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail
