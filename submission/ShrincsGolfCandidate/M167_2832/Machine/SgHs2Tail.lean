import ShrincsGolfCandidate.M167_2832.Machine.SgHs2Auth0

/-!
# `M167_2832` HT Sign Layer Tail Shard, compact image (`SgHs2Tail.lean`)

Proves the three pure-`Steps` tail routines of `CODE_ht_sign2`:
- `hs2_copy_auth_spec` (`132..136`): `csk` with skip `0` copies `SG_AUTH[1..H-1] → NARR[htMerkleNarrOff ly ..]`
- `hs2_l3_auth_spec` (`160..174`): copies `L3_HEAP` auth `[1..7] → NARR[163..170]` with `cp3` (`l3Heap.authMid lf`)
- `hs2_split_chains_spec` (`137..151`): two `csk` calls split `SG_CHAINS[0..L-1]` by `s1i = step1Idx ly wdigs`
  into `NARR[1+ly]` and `NARR[htChainNarrOff ly ..]`, matching `Scheme.splitStep1Chain`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHs2Tail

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
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Code
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Auth0

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem t2_xor_one_lt_even {x m : Nat} (hxm : x < 2 * m) : x ^^^ 1 < 2 * m := by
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

private theorem t2_bv_xor_one (x : Nat) (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor]

/-! ### Symbolic Blocks -/

private def hsCa  : List (BitVec 32) := (CODE_ht_sign2.drop 131).take 4
private def hsSc1 : List (BitVec 32) := (CODE_ht_sign2.drop 136).take 9
private def hsSc2 : List (BitVec 32) := (CODE_ht_sign2.drop 146).take 4
private def hsL3I : List (BitVec 32) := (CODE_ht_sign2.drop 159).take 6
private def hsL3A : List (BitVec 32) := (CODE_ht_sign2.drop 165).take 3
private def hsL3B : List (BitVec 32) := (CODE_ht_sign2.drop 169).take 4

shrincs_block hsCaSym  := symRun {} hsCa  0x1000#64 7
shrincs_block hsSc1Sym := symRun {} hsSc1 0x1000#64 12
shrincs_block hsSc2Sym := symRun {} hsSc2 0x1000#64 7
shrincs_block hsL3ISym := symRun {} hsL3I 0x1000#64 9
shrincs_block hsL3ASym := symRun {} hsL3A 0x1000#64 6
shrincs_block hsL3BSym := symRun {} hsL3B 0x1000#64 7

private theorem hsIndepCa  : allPcIndep hsCa  = true := rfl
private theorem hsIndepSc1 : allPcIndep hsSc1 = true := rfl
private theorem hsIndepSc2 : allPcIndep hsSc2 = true := rfl
private theorem hsIndepL3I : allPcIndep hsL3I = true := rfl
private theorem hsIndepL3A : allPcIndep hsL3A = true := rfl
private theorem hsIndepL3B : allPcIndep hsL3B = true := rfl

private theorem hsPresCa  : regFilePreserved [.x5, .x6, .x13, .x14] hsCaSym.res.st.regs = true := rfl
private theorem hsPresSc1 : regFilePreserved [.x5, .x6, .x8, .x9, .x13, .x14] hsSc1Sym.res.st.regs = true := rfl
private theorem hsPresSc2 : regFilePreserved [.x5, .x6, .x13, .x14] hsSc2Sym.res.st.regs = true := rfl
private theorem hsPresL3I : regFilePreserved [.x5, .x8, .x9, .x18] hsL3ISym.res.st.regs = true := rfl
private theorem hsPresL3A : regFilePreserved [.x6] hsL3ASym.res.st.regs = true := rfl
private theorem hsPresL3B : regFilePreserved [.x5, .x8, .x18] hsL3BSym.res.st.regs = true := rfl

private theorem hsMemCa  : hsCaSym.res.st.mem = [] := rfl
private theorem hsMemSc1 : hsSc1Sym.res.st.mem = [] := rfl
private theorem hsMemSc2 : hsSc2Sym.res.st.mem = [] := rfl
private theorem hsMemL3I : hsL3ISym.res.st.mem = [] := rfl
private theorem hsMemL3A : hsL3ASym.res.st.mem = [] := rfl
private theorem hsMemL3B : hsL3BSym.res.st.mem = [] := rfl

/-! ### Calls of the skip-copy helper (`jal t5, csk`) -/

theorem hs2_call_csk {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : CODE_ht_sign2[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x30 off)))
    (htgt : SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + signExtend21 off = SG_PC_ht_sign + 0x2b8#64)
    (hret : (SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + 4#64) &&& ~~~1#64 =
      SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4))
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx))
    (nodes : List Node) (src : Word) (dstIdx skip cnt : Nat)
    (hlen : nodes.length = cnt) (hcnt1 : 1 ≤ cnt) (hdst : dstIdx + cnt ≤ 200)
    (hsrcAl : src.toNat % 8 = 0) (hsrcHi : src.toNat + 32 * cnt ≤ MEMORY_BYTES)
    (hsrcFar : 0x2000 + 32 * (dstIdx + cnt) ≤ src.toNat) (hskip : skip < 2 ^ 32)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 dstIdx) (h6 : s.getReg .x6 = src)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 skip) (h14 : s.getReg .x14 = BitVec.ofNat 64 cnt)
    (hsrc : NodeArrayAt s src cnt nodes) :
    ∃ st t, Steps image s st st t ∧ st ≤ 6 + 13 * cnt ∧
      t.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * dstIdx,
                     0x2000 + 32 * (dstIdx + (splitPrefix nodes skip cnt).length) - 8)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstIdx)) (splitPrefix nodes skip cnt).length
        (splitPrefix nodes skip cnt) := by
  have hj := Steps.of_jal' (rd := .x30) (off := off) (by rw [CodeAt.fetch_at hs idx w hw s hpc, hdec])
  have hr1 : ∀ r, r ≠ .x30 →
      ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hm1 : ∀ a, ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getMem a = s.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨st, t, hst, hstle, htpc, htr, htm, hArr⟩ := hs2_csk_spec (hs2_helperAt hs) (by decide) (by decide)
    nodes src dstIdx skip cnt hlen hcnt1 hdst hsrcAl hsrcHi hsrcFar hskip _
    (by dsimp only [MachineState.setPC]; rw [hpc, htgt])
    ((hr1 .x5 (by decide)).trans h5) ((hr1 .x6 (by decide)).trans h6)
    ((hr1 .x13 (by decide)).trans h13) ((hr1 .x14 (by decide)).trans h14)
    (hsrc.of_memEqOutside (ranges := []) (fun a _ => hm1 a) hsrcHi (by simp))
  refine ⟨_, t, hj.trans hst, by omega, ?_, ?_, ?_, hArr⟩
  · rw [htpc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; exact hret
  · intro r hr; rw [htr r (by revert hr; cases r <;> decide)]; exact hr1 r (by rintro rfl; exact hr (by decide))
  · intro a ha; rw [htm a ha, hm1]

/-! ### Part 1: `hs2_copy_auth_spec` (`132..136`) -/

theorem hs2_copy_auth_spec {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (ly : Nat) (auth : List Node) (hly : ly < 3) (hauthLen : auth.length = htHeight ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x20c#64)
    (hro : RodataAt s)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (htHeight ly))
    (h19 : s.getReg .x19 = ADDR_SG_AUTH)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hauth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly) auth) :
    ∃ st t,
      Steps image s st st t ∧ st ≤ 140 ∧
      t.pc = SG_PC_ht_sign + 0x220#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + htHeight ly - 1))] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (htHeight ly - 1) (auth.drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hA : ADDR_SG_AUTH.toNat = 0x5c600 := rfl
  have hH : 2 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hdst : htMerkleNarrOff ly + htHeight ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly (by omega)
  have hmeta120 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64).toNat = RODATA_LO + 128 * ly + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hstI := symRun_reloc hsCaSym hsIndepCa (CodeAt.sub hs 131 4 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsCaSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h27]; exact bgsAccessValid8 (by rw [hmeta120]; omega) (by rw [hmeta120]; omega))
  set s1 := hsCaSym.res.st.toState s (hsCaSym.res.pc.eval s + ((SG_PC_ht_sign + 0x20c#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 135) := by
    rw [SymState.toState_pc]; dsimp only [hsCaSym.res, E.eval]
    exact bv_reloc_off _ 0x20c#64 _ _ (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x13, .x14] s s1 := regsPreserved_of_sym hsPresCa s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemCa s _
  obtain ⟨st, t, hst, hstle, htpc, htr, htm, hArr⟩ :=
    hs2_call_csk hs 135 0x09c00f6f#32 0x9c#21 rfl rfl (by decide) (by decide) s1 hs1pc
      auth ADDR_SG_AUTH (htMerkleNarrOff ly) 0 (htHeight ly) hauthLen (by omega) (by omega)
      (by rw [hA]) (by rw [hA, hms]; omega) (by rw [hA]; omega) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [hsCaSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [h27, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
      (by rw [SymState.toState_getReg]; dsimp only [hsCaSym.res, RegFile.get, E.eval]; exact h19)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [hsCaSym.res, RegFile.get, E.eval]; exact h8)
      (hauth.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by rw [hA, hms]; omega) (by simp))
  rw [splitPrefix_skip0 auth _ hauthLen, List.length_drop, hauthLen] at htm hArr
  refine ⟨4 + st, t, Steps.of_eq (hstI.trans hst) (by dsimp only [hsCaSym.res]) (by dsimp only [hsCaSym.res]),
    by omega, by rw [htpc], ?_, ?_, hArr⟩
  · intro r hr
    rw [htr r (by revert hr; cases r <;> decide), hs1pr r (by revert hr; cases r <;> decide)]
  · intro a ha
    rw [htm a (fun r hr => by
      simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs1m a]

/-! ### Part 2: `hs2_l3_auth_spec` (`160..174`) -/

private theorem hs2_l3_auth_loop {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512) :
    ∀ (rem : Nat), rem ≤ 7 →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x2b4#64 else 0x294#64) →
        L3HeapInMem s l3Heap →
        s.getReg .x8 = BitVec.ofNat 64 (2 ^ (8 - (7 - rem)) + lf / 2 ^ (1 + (7 - rem))) →
        s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (163 + (7 - rem))) →
        s.getReg .x9 = ADDR_L3_HEAP →
        s.getReg .x18 = BitVec.ofNat 64 rem →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) (7 - rem) ((l3Heap.authMid lf).take (7 - rem)) →
        ∃ t : MachineState,
          Steps image s (15 * rem) (15 * rem) t ∧
          t.pc = SG_PC_ht_sign + 0x2b4#64 ∧
          RegsPreserved [.x5, .x6, .x8, .x10, .x11, .x12, .x18, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (163 + (7 - rem)), 0x2000 + 32 * 170)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) 7 (l3Heap.authMid lf) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ _ _ _ hacc
    simp only [Nat.sub_zero, ↓reduceIte, Nat.mul_zero] at hpc hacc ⊢
    rw [List.take_of_length_le (by simp [L3Heap.authMid])] at hacc
    exact ⟨s, Steps.refl s, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hacc⟩
  | succ rem' ih =>
    intro hrem s hpc hl3 h8 h5 h9 h18 hacc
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
    have hxlt : (lf / 2 ^ k) ^^^ 1 < 2 ^ (9 - k) := by
      rw [hpow_even] at hdiv_lt ⊢; exact t2_xor_one_lt_even hdiv_lt
    have hidx_lt512 : 2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1) < 512 := by omega
    have h8_eq : s.getReg .x8 = BitVec.ofNat 64 (2 ^ (9 - k) + lf / 2 ^ k) := by
      rw [h8, hk_eq, hpow_eq]
    have hxor_bv : BitVec.ofNat 64 (2 ^ (9 - k) + lf / 2 ^ k) ^^^ 1#64 =
        BitVec.ofNat 64 (2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)) := by
      rw [t2_bv_xor_one _ (by omega), hidx_xor]
    set I := 2 ^ (9 - k) + ((lf / 2 ^ k) ^^^ 1)
    have hsrcA : (BitVec.ofNat 64 I <<< 5) + ADDR_L3_HEAP = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * I) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]; omega
    have hsrcN : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * I)).toNat = 0x50000 + 32 * I := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j))).toNat = 0x2000 + 32 * (163 + j) :=
      hs2_narr_toNat (163 + j) (by omega)
    -- block A (`166..168`): `t1 = ((s0 ^ 1) << 5) + s1`
    have hstA := symRun_reloc hsL3ASym hsIndepL3A (CodeAt.sub hs 165 3 (by decide)) s hpc (by trivial)
    set sA := hsL3ASym.res.st.toState s (hsL3ASym.res.pc.eval s + ((SG_PC_ht_sign + 0x294#64) - 0x1000#64))
    have hsApc : sA.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 168) := by
      rw [SymState.toState_pc]; dsimp only [hsL3ASym.res, E.eval]
      exact bv_reloc_off _ 0x294#64 _ _ (by decide)
    have hsApr : RegsPreserved [.x6] s sA := regsPreserved_of_sym hsPresL3A s _
    have hsAm : ∀ a, sA.getMem a = s.getMem a := SymState.memEq_of_nil hsMemL3A s _
    have hsA6 : sA.getReg .x6 = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * I) := by
      rw [SymState.toState_getReg]; dsimp only [hsL3ASym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sg_sh_5, h8_eq, h9, hxor_bv]; exact hsrcA
    have hsrcNd : NodeAt s (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * I))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) :=
      (hl3.2 k (by omega)).2 _ hxlt
    -- `jal t6, cp3` (`169`)
    obtain ⟨tC, hstC, htCpc, htCpr, _, _, _, htCm, hd0, hd8, hd16⟩ :=
      hs2_call_cp3 hs 168 0x04400fef#32 0x44#21 rfl rfl (by decide) (by decide) sA hsApc
        (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * I)) (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j))) _ _ _
        ((hsApr .x5 (by simp)).trans h5) hsA6
        ((hsAm _).trans hsrcNd.1) ((hsAm _).trans hsrcNd.2.1) ((hsAm _).trans hsrcNd.2.2)
        (by rw [hsrcN, hms]; omega) (by rw [hsrcN]; omega) (by rw [hdstN, hms]; omega) (by rw [hdstN]; omega)
    rw [hdstN] at htCm
    have htCpc' : tC.pc = SG_PC_ht_sign + 0x2a4#64 := by rw [htCpc]
    have htC5 : tC.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)) :=
      (htCpr .x5 (by decide)).trans ((hsApr .x5 (by simp)).trans h5)
    have htC8 : tC.getReg .x8 = BitVec.ofNat 64 (2 ^ (9 - k) + lf / 2 ^ k) :=
      (htCpr .x8 (by decide)).trans ((hsApr .x8 (by simp)).trans h8_eq)
    have htC9 : tC.getReg .x9 = ADDR_L3_HEAP :=
      (htCpr .x9 (by decide)).trans ((hsApr .x9 (by simp)).trans h9)
    have htC18 : tC.getReg .x18 = BitVec.ofNat 64 (rem' + 1) :=
      (htCpr .x18 (by decide)).trans ((hsApr .x18 (by simp)).trans h18)
    -- block B (`170..173`): `s0 >>= 1; t0 += 32; s2 -= 1; bne`
    have hstB := symRun_reloc hsL3BSym hsIndepL3B (CodeAt.sub hs 169 4 (by decide)) tC htCpc' (by trivial)
    set sB := hsL3BSym.res.st.toState tC (hsL3BSym.res.pc.eval tC + ((SG_PC_ht_sign + 0x2a4#64) - 0x1000#64))
    have hsBpr : RegsPreserved [.x5, .x8, .x18] tC sB := regsPreserved_of_sym hsPresL3B tC _
    have hsBm : ∀ a, sB.getMem a = tC.getMem a := SymState.memEq_of_nil hsMemL3B tC _
    have hm : MemEqOutside [(0x2000 + 32 * (163 + j), 0x2000 + 32 * (163 + j) + 24)] s sB :=
      fun a ha => (hsBm a).trans ((htCm a ha).trans (hsAm a))
    have hdec_rem : BitVec.ofNat 64 (rem' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := by
      have h := bv_add_neg_const (BitVec.ofNat 64 (rem' + 1)) 0xffffffffffffffff#64 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.add_sub_cancel] at h; exact h
    have hsBpc : sB.pc = SG_PC_ht_sign + (if rem' = 0 then 0x2b4#64 else 0x294#64) := by
      rw [SymState.toState_pc]; dsimp only [hsL3BSym.res]
      by_cases hr0 : rem' = 0
      · rw [if_pos hr0, sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [htC18, hdec_rem, hr0]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off _ 0x2a4#64 0x1010#64 0x2b4#64 (by decide)
      · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hr0 this
        rw [if_neg hr0, sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [htC18, hdec_rem]; simp [hne0])]
        dsimp only [E.eval]; exact bv_reloc_off _ 0x2a4#64 0xff0#64 0x294#64 (by decide)
    have hndDst : NodeAt sB (ADDR_NARR + BitVec.ofNat 64 (32 * (163 + j)))
        ((l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0) :=
      ⟨(hsBm _).trans hd0, (hsBm _).trans hd8, (hsBm _).trans hd16⟩
    have htake_eq : (l3Heap.authMid lf).take (7 - rem') =
        (l3Heap.authMid lf).take j ++ [(l3Heap.level k).getD ((lf / 2 ^ k) ^^^ 1) 0] := by
      have hj1 : 7 - rem' = j + 1 := by omega
      rw [hj1, List.take_succ_eq_append_getElem (by simp [L3Heap.authMid]; omega)]
      simp [L3Heap.authMid, k]
    have hacc1 : NodeArrayAt sB (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) (7 - rem') ((l3Heap.authMid lf).take (7 - rem')) := by
      rw [htake_eq, show 7 - rem' = j + 1 by omega]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hm (by simp [ADDR_NARR]; omega) (fun r hr => by
          simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * 163 + 32 * j = 32 * (163 + j) by omega]
          exact hndDst))
    have h8' : sB.getReg .x8 = BitVec.ofNat 64 (2 ^ (8 - (7 - rem')) + lf / 2 ^ (1 + (7 - rem'))) := by
      rw [SymState.toState_getReg]; dsimp only [hsL3BSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sg_sh_1, htC8]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (by
          have h1 : 2 ^ (8 - (7 - rem')) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 - (7 - rem') ≤ 8)
          have h2 : lf / 2 ^ (1 + (7 - rem')) ≤ lf := Nat.div_le_self _ _
          omega)]
      rw [hpow_even, show 8 - (7 - rem') = 8 - k by omega, show 1 + (7 - rem') = k + 1 by omega,
        Nat.pow_one, Nat.mul_add_div (by decide), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have h5' : sB.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (163 + (7 - rem'))) := by
      rw [SymState.toState_getReg]; dsimp only [hsL3BSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [htC5, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have h9' : sB.getReg .x9 = ADDR_L3_HEAP := (hsBpr .x9 (by decide)).trans htC9
    have h18' : sB.getReg .x18 = BitVec.ofNat 64 rem' := by
      rw [SymState.toState_getReg]; dsimp only [hsL3BSym.res, RegFile.get, E.eval, BinOp.eval]; rw [htC18, hdec_rem]
    have hl3_1 : L3HeapInMem sB l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
      ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hm
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega)⟩⟩
    obtain ⟨t, hstRec, htpc, htpr, htm, htArr⟩ :=
      ih (by omega) sB hsBpc hl3_1 h8' h5' h9' h18' hacc1
    refine ⟨t, Steps.of_eq (((hstA.trans hstC).trans hstB).trans hstRec)
        (by dsimp only [hsL3ASym.res, hsL3BSym.res]; omega) (by dsimp only [hsL3ASym.res, hsL3BSym.res]; omega),
      htpc, ?_, ?_, htArr⟩
    · intro r hr
      rw [htpr r hr, hsBpr r (by revert hr; cases r <;> decide), htCpr r (by revert hr; cases r <;> decide),
        hsApr r (by revert hr; cases r <;> decide)]
    · intro a ha
      have h0 := ha _ (List.mem_cons_self ..)
      dsimp only at h0
      rw [htm a (fun r hr => by simp at hr; subst hr; dsimp only; omega),
        hm a (fun r hr => by simp at hr; subst hr; dsimp only; omega)]

theorem hs2_l3_auth_spec {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512) (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x27c#64)
    (hl3 : L3HeapInMem s l3Heap)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t : MachineState,
      Steps image s 112 112 t ∧
      t.pc = SG_PC_ht_sign + 0x220#64 ∧
      RegsPreserved [.x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * 163, 0x2000 + 32 * 170)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 163)) 7 (l3Heap.authMid lf) := by
  have hstI := symRun_reloc hsL3ISym hsIndepL3I (CodeAt.sub hs 159 6 (by decide)) s hpc (by trivial)
  set s1 := hsL3ISym.res.st.toState s (hsL3ISym.res.pc.eval s + ((SG_PC_ht_sign + 0x27c#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + 0x294#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL3ISym.res, E.eval]
    exact bv_reloc_off _ 0x27c#64 0x1018#64 0x294#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x8, .x9, .x18] s s1 := regsPreserved_of_sym hsPresL3I s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemL3I s _
  have hl3_1 : L3HeapInMem s1 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
    ⟨(hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).1,
     (hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).2.1,
     (hs1m _).trans ((hl3.2 lv hlv).2 idx hidx).2.2⟩⟩⟩
  obtain ⟨t, hstL, htpc, htpr, htm, htArr⟩ :=
    hs2_l3_auth_loop hs l3Heap lf hlf 7 le_rfl s1 (by simpa using hs1pc) hl3_1
      (by rw [SymState.toState_getReg]; dsimp only [hsL3ISym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sg_sh_1, h22]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
      (by rw [SymState.toState_getReg]; dsimp only [hsL3ISym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      ⟨rfl, fun j hj => by omega⟩
  have hj := Steps.of_j (by rw [CodeAt.fetch_at hs 173 0xf6dff06f#32 rfl t (by rw [htpc])]; rfl)
  refine ⟨_, Steps.of_eq ((hstI.trans hstL).trans hj) (by dsimp only [hsL3ISym.res] <;> omega)
      (by dsimp only [hsL3ISym.res] <;> omega),
    by dsimp only [MachineState.setPC]; rw [htpc]; decide, ?_, ?_, ?_⟩
  · intro r hr
    rw [MachineState.getReg_setPC, htpr r (by revert hr; cases r <;> decide), hs1pr r (by revert hr; cases r <;> decide)]
  · intro a ha
    rw [MachineState.getMem_setPC, htm a (fun r hr => by
      simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs1m a]
  · exact htArr.of_memEqOutside (ranges := []) (fun a _ => MachineState.getMem_setPC ..)
      (by simp [ADDR_NARR]; decide) (by simp)

/-! ### Part 3: `hs2_split_chains_spec` (`137..151`) -/

theorem hs2_split_chains_spec {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hly : ly < 4) (hchsLen : chs.length = htL ly)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x220#64)
    (hro : RodataAt s)
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hchs : SgChainsInMem s chs)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let (s1Nd, restChs) := splitStep1Chain ly wdigs chs
    ∃ st t,
      Steps image s st st t ∧ st ≤ 330 ∧
      t.pc = SG_PC_ht_sign + 0x25c#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                    (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1))] s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hC : ADDR_SG_CHAINS.toNat = 0x5c800 := rfl
  set s1i := step1Idx ly wdigs
  have hs1iLt : s1i < htL ly := step1Idx_lt ly wdigs
  have hL : 1 ≤ htL ly ∧ htL ly ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdst : 5 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hmeta112 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64).toNat = RODATA_LO + 128 * ly + 112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hs1i_mem : s.getMem 0x1310#64 = BitVec.ofNat 64 s1i := by
    rw [show (0x1310#64 : Word) = ADDR_WOTS_DIGS + 176#64 from by decide]; exact hs1i
  have hsrc1N : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i)).toNat = 0x5c800 + 32 * s1i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  -- block 1 (`137..145`)
  have hstI1 := symRun_reloc hsSc1Sym hsIndepSc1 (CodeAt.sub hs 136 9 (by decide)) s hpc (by trivial)
  set s1 := hsSc1Sym.res.st.toState s (hsSc1Sym.res.pc.eval s + ((SG_PC_ht_sign + 0x220#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 145) := by
    rw [SymState.toState_pc]; dsimp only [hsSc1Sym.res, E.eval]
    exact bv_reloc_off _ 0x220#64 _ _ (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x8, .x9, .x13, .x14] s s1 := regsPreserved_of_sym hsPresSc1 s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemSc1 s _
  have hs1_8 : s1.getReg .x8 = ADDR_SG_CHAINS := by rw [SymState.toState_getReg]; rfl
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 s1i := by
    rw [SymState.toState_getReg]; dsimp only [hsSc1Sym.res, RegFile.get, E.eval]; exact hs1i_mem
  have hnd1 : NodeAt s1 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i)) (chs.getD s1i 0) :=
    have h := hchs s1i (by omega)
    ⟨(hs1m _).trans h.1, (hs1m _).trans h.2.1, (hs1m _).trans h.2.2⟩
  -- first `jal t5, csk` (`146`): the step-1 node to `NARR[1+ly]`
  obtain ⟨st1, t1, hst1, hst1le, ht1pc, ht1r, ht1m, ht1Arr⟩ :=
    hs2_call_csk hs 145 0x07400f6f#32 0x74#21 rfl rfl (by decide) (by decide) s1 hs1pc
      [chs.getD s1i 0] (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * s1i)) (1 + ly) 1 1 rfl le_rfl (by omega)
      (by rw [hsrc1N]; omega) (by rw [hsrc1N, hms]; omega) (by rw [hsrc1N]; omega) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [hsSc1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [h20]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [SymState.toState_getReg]; dsimp only [hsSc1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sg_sh_5, hs1i_mem]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_SG_CHAINS, Nat.shiftLeft_eq]
          omega)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      (nodeArrayAt_singleton hnd1)
  rw [splitPrefix_single] at ht1m ht1Arr
  simp only [List.length_singleton] at ht1m ht1Arr
  have ht1pc' : t1.pc = SG_PC_ht_sign + 0x248#64 := by rw [ht1pc]
  have ht1_27 : t1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) :=
    (ht1r .x27 (by decide)).trans ((hs1pr .x27 (by decide)).trans h27)
  have ht1_m112 : t1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64) = BitVec.ofNat 64 (htChainNarrOff ly) := by
    rw [ht1m _ (fun r hr => by simp at hr; subst hr; right; rw [hmeta112]; omega), hs1m]
    exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- block 2 (`147..150`)
  have hstI2 := symRun_reloc hsSc2Sym hsIndepSc2 (CodeAt.sub hs 146 4 (by decide)) t1 ht1pc'
    (by dsimp only [Result.obligs, Oblig.all, hsSc2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [ht1_27]; exact bgsAccessValid8 (by rw [hmeta112]; omega) (by rw [hmeta112]; omega))
  set s2 := hsSc2Sym.res.st.toState t1 (hsSc2Sym.res.pc.eval t1 + ((SG_PC_ht_sign + 0x248#64) - 0x1000#64))
  have hs2pc : s2.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 150) := by
    rw [SymState.toState_pc]; dsimp only [hsSc2Sym.res, E.eval]
    exact bv_reloc_off _ 0x248#64 _ _ (by decide)
  have hs2pr : RegsPreserved [.x5, .x6, .x13, .x14] t1 s2 := regsPreserved_of_sym hsPresSc2 t1 _
  have hs2m : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil hsMemSc2 t1 _
  have hm_s_s2 : MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly + 1) - 8)] s s2 :=
    fun a ha => (hs2m a).trans ((ht1m a ha).trans (hs1m a))
  have hchsArr : NodeArrayAt s ADDR_SG_CHAINS (htL ly) chs :=
    ⟨hchsLen, fun i hi => hchs i (by omega)⟩
  -- second `jal t5, csk` (`151`): the other chains to `NARR[htChainNarrOff ly ..]`
  obtain ⟨st2, t, hst2, hst2le, htpc, htr, htm, htArr⟩ :=
    hs2_call_csk hs 150 0x06000f6f#32 0x60#21 rfl rfl (by decide) (by decide) s2 hs2pc
      chs ADDR_SG_CHAINS (htChainNarrOff ly) s1i (htL ly) hchsLen hL.1 (by omega)
      (by rw [hC]) (by rw [hC, hms]; omega) (by rw [hC]; omega) (by omega)
      (by rw [SymState.toState_getReg]; dsimp only [hsSc2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [ht1_27, ht1_m112])
      (by rw [SymState.toState_getReg]; dsimp only [hsSc2Sym.res, RegFile.get, E.eval]
          exact (ht1r .x8 (by decide)).trans hs1_8)
      (by rw [SymState.toState_getReg]; dsimp only [hsSc2Sym.res, RegFile.get, E.eval]
          exact (ht1r .x9 (by decide)).trans hs1_9)
      (by rw [SymState.toState_getReg]; dsimp only [hsSc2Sym.res, RegFile.get, E.eval]
          exact (ht1r .x25 (by decide)).trans ((hs1pr .x25 (by decide)).trans h25))
      (hchsArr.of_memEqOutside hm_s_s2 (by rw [hC, hms]; omega)
        (fun r hr => by simp at hr; subst hr; left; rw [hC]; omega))
  rw [splitPrefix_length (by omega), if_neg (by omega)] at htm htArr
  rw [splitPrefix_full ly wdigs chs hchsLen] at htArr
  have hnd : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) 1 [chs.getD s1i 0] :=
    (ht1Arr.of_memEqOutside (ranges := []) (fun a _ => hs2m a) (by rw [hs2_narr_toNat _ (by omega), hms]; omega)
      (by simp)).of_memEqOutside htm (by rw [hs2_narr_toNat _ (by omega), hms]; omega)
      (fun r hr => by simp at hr; subst hr; right; rw [hs2_narr_toNat _ (by omega)]; omega)
  have hnd0 := hnd.2 0 (by omega)
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hnd0
  refine ⟨9 + st1 + 4 + st2, t,
    Steps.of_eq (((hstI1.trans hst1).trans hstI2).trans hst2)
      (by dsimp only [hsSc1Sym.res, hsSc2Sym.res]) (by dsimp only [hsSc1Sym.res, hsSc2Sym.res]),
    by omega, by rw [htpc], ?_, ?_, hnd0, htArr⟩
  · intro r hr
    rw [htr r (by revert hr; cases r <;> decide), hs2pr r (by revert hr; cases r <;> decide),
      ht1r r (by revert hr; cases r <;> decide), hs1pr r (by revert hr; cases r <;> decide)]
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at h1 h2
    rw [htm a (fun r hr => by simp at hr; subst hr; dsimp only; omega), hm_s_s2 a (fun r hr => by
      simp at hr; subst hr; dsimp only; omega)]

end ShrincsGolfCandidate.M167_2832.Machine.SgHs2Tail
