import ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

/-!
# `Cubic3S` Keygen Subtree & Entry-to-Halt Refinement (`KeygenTree.lean`)
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.KeygenTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

set_option maxRecDepth 200000 in private theorem kg_w13  : (keygenCode.drop 13).take 1  = [0x364000ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w22  : (keygenCode.drop 22).take 1  = [0x00000073#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w254 : (keygenCode.drop 254).take 1 = [0x00000073#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w278 : (keygenCode.drop 278).take 1 = [0x00000073#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w291 : (keygenCode.drop 291).take 1 = [0xf0dff0ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w300 : (keygenCode.drop 300).take 1 = [0xee9ff0ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w318 : (keygenCode.drop 318).take 1 = [0xc5dff0ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w321 : (keygenCode.drop 321).take 1 = [0xb59ff0ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w324 : (keygenCode.drop 324).take 1 = [0x00008067#32] := rfl

private theorem kg_ret_324 (s : MachineState) (hpc : s.pc = 0x1510#64) :
    Steps keygenImage s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hsub := kg_code_sub (lo := 324) (len := 1) (by rw [keygenCode_length])
  rw [kg_w324] at hsub
  exact Steps.of_ret hsub 0 rfl s hpc

/-! ## 1. Stack-Offset Helpers (Zero-Heavy-Kernel Pattern) -/

private theorem sp_add_neg48 (sp : Word) :
    sp + 0xffffffffffffffd0#64 = sp - 48#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub,
    show (0xffffffffffffffd0#64 : Word).toNat = 2 ^ 64 - 48 from rfl,
    show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

private theorem sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (_hk1 : 1 ≤ k) (_hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  have := sp.isLt; omega

private theorem sp_sub48_add_off (sp : Word) (off k : Nat)
    (_hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := sp.isLt; omega

private theorem sp_sub48_add48_eq (sp : Word) :
    (sp - 48#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

private theorem hneSub {sp : Word} (hspLo : 64 ≤ sp.toNat) (a b : Nat)
    (ha : a ≤ 48) (hb : b ≤ 48) (hab : a ≠ b) :
    sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun heq => by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

private theorem hvalSub {sp : Word} (_hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (hspAl : sp.toNat % 8 = 0) (k : Nat) (hk1 : 8 ≤ k) (hk2 : k ≤ 48) (hal : k % 8 = 0) :
    accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at *; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem hvalSub0 {sp : Word} (hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (hspAl : sp.toNat % 8 = 0) (off : Nat) (hoff : off ≤ 40) (hal : off % 8 = 0) :
    accessValid ((sp - 48#64) + BitVec.ofNat 64 off) 8 = true := by
  rw [sp_sub48_add_off sp off (48 - off) (by omega) (by omega)]
  exact hvalSub hspLo hspHi hspAl (48 - off) (by omega) (by omega) (by omega)

/-! ## 2. Symbolic Blocks for `ht_sub` (`KG_PC_ht_sub = 0x1398#64`, `95` insns) -/

private def htsHeadBlk   : List (BitVec 32) := (KG_CODE_ht_sub.drop 0).take 1
private def htsLeafChk   : List (BitVec 32) := (KG_CODE_ht_sub.drop 1).take 1
private def htsPadPrfPre : List (BitVec 32) := (KG_CODE_ht_sub.drop 2).take 22
private def htsPadPk0    : List (BitVec 32) := (KG_CODE_ht_sub.drop 25).take 8
private def htsPadPk1    : List (BitVec 32) := (KG_CODE_ht_sub.drop 33).take 2
private def htsPadPk2    : List (BitVec 32) := (KG_CODE_ht_sub.drop 35).take 2
private def htsPadPk3    : List (BitVec 32) := (KG_CODE_ht_sub.drop 37).take 2
private def htsPadPk4    : List (BitVec 32) := (KG_CODE_ht_sub.drop 39).take 9
private def htsPadTail   : List (BitVec 32) := (KG_CODE_ht_sub.drop 49).take 3
private def htsRealLeaf  : List (BitVec 32) := (KG_CODE_ht_sub.drop 52).take 3
private def htsRecPreL   : List (BitVec 32) := (KG_CODE_ht_sub.drop 55).take 6
private def htsRecMid    : List (BitVec 32) := (KG_CODE_ht_sub.drop 62).take 8
private def htsRecMrgPre : List (BitVec 32) := (KG_CODE_ht_sub.drop 71).take 17
private def htsRecRedPre : List (BitVec 32) := (KG_CODE_ht_sub.drop 89).take 2
private def htsRecEpi    : List (BitVec 32) := (KG_CODE_ht_sub.drop 92).take 2

set_option maxRecDepth 100000 in shrincs_block htsHeadSym   := symRun {} htsHeadBlk   0x1398#64 3
set_option maxRecDepth 100000 in shrincs_block htsLeafChkS  := symRun {} htsLeafChk   0x139c#64 3
set_option maxRecDepth 100000 in shrincs_block htsPadPrfS   := symRun {} htsPadPrfPre 0x13a0#64 26
set_option maxRecDepth 100000 in shrincs_block htsPadPk0S   := symRun {} htsPadPk0    0x13fc#64 12
set_option maxRecDepth 100000 in shrincs_block htsPadPk1S   := symRun {} htsPadPk1    0x141c#64 4
set_option maxRecDepth 100000 in shrincs_block htsPadPk2S   := symRun {} htsPadPk2    0x1424#64 4
set_option maxRecDepth 100000 in shrincs_block htsPadPk3S   := symRun {} htsPadPk3    0x142c#64 4
set_option maxRecDepth 100000 in shrincs_block htsPadPk4S   := symRun {} htsPadPk4    0x1434#64 12
set_option maxRecDepth 100000 in shrincs_block htsPadTailS  := symRun {} htsPadTail   0x145c#64 6
set_option maxRecDepth 100000 in shrincs_block htsRealLeafS := symRun {} htsRealLeaf  0x1468#64 6
set_option maxRecDepth 100000 in shrincs_block htsRecPreLS  := symRun {} htsRecPreL   0x1474#64 10
set_option maxRecDepth 100000 in shrincs_block htsRecMidS   := symRun {} htsRecMid    0x1490#64 12
set_option maxRecDepth 100000 in shrincs_block htsRecMrgS   := symRun {} htsRecMrgPre 0x14b4#64 22
set_option maxRecDepth 100000 in shrincs_block htsRecRedS   := symRun {} htsRecRedPre 0x14fc#64 4
set_option maxRecDepth 100000 in shrincs_block htsRecEpiS   := symRun {} htsRecEpi    0x1508#64 4

private theorem htsHeadPres   : regFilePreserved kgClob htsHeadSym.res.st.regs   = true := rfl
private theorem htsLeafChkP   : regFilePreserved kgClob htsLeafChkS.res.st.regs  = true := rfl
private theorem htsPadPrfP    : regFilePreserved kgClob htsPadPrfS.res.st.regs   = true := rfl
private theorem htsPadPk0P    : regFilePreserved kgClob htsPadPk0S.res.st.regs   = true := rfl
private theorem htsPadPk1P    : regFilePreserved kgClob htsPadPk1S.res.st.regs   = true := rfl
private theorem htsPadPk2P    : regFilePreserved kgClob htsPadPk2S.res.st.regs   = true := rfl
private theorem htsPadPk3P    : regFilePreserved kgClob htsPadPk3S.res.st.regs   = true := rfl
private theorem htsPadPk4P    : regFilePreserved kgClob htsPadPk4S.res.st.regs   = true := rfl
private theorem htsPadTailP   : regFilePreserved kgClob htsPadTailS.res.st.regs  = true := rfl
private theorem htsRealLeafP  : regFilePreserved kgClob htsRealLeafS.res.st.regs = true := rfl
private theorem htsRecPreLP   : regFilePreserved (.x2 :: kgClob) htsRecPreLS.res.st.regs = true := rfl
private theorem htsRecMidP    : regFilePreserved kgClob htsRecMidS.res.st.regs   = true := rfl
private theorem htsRecMrgP    : regFilePreserved kgClob htsRecMrgS.res.st.regs   = true := rfl
private theorem htsRecRedP    : regFilePreserved kgClob htsRecRedS.res.st.regs   = true := rfl
private theorem htsRecEpiP    : regFilePreserved [.x1, .x2] htsRecEpiS.res.st.regs = true := rfl

private theorem htsHeadNil    : htsHeadSym.res.st.mem   = [] := rfl
private theorem htsLeafChkNil : htsLeafChkS.res.st.mem  = [] := rfl
private theorem htsPadTailNil : htsPadTailS.res.st.mem  = [] := rfl
private theorem htsRealLeafN  : htsRealLeafS.res.st.mem = [] := rfl
private theorem htsRecMrgNil  : htsRecMrgS.res.st.mem   = [] := rfl
private theorem htsRecRedNil  : htsRecRedS.res.st.mem   = [] := rfl
private theorem htsRecEpiNil  : htsRecEpiS.res.st.mem   = [] := rfl

/-! ## 3. Helper Lemmas for `ht_sub` (`EXT-PAD` Leaf, Prologue, Mid, Merge) -/

private theorem kg_hts_pad_pk_prep (base : Nat) (hbase : base < 512) (pAns : BitVec 256)
    (v1 : MachineState) (hv1pc : v1.pc = 0x13fc#64)
    (hv1_8 : v1.getReg .x8 = 3#64) (hv1_9 : v1.getReg .x9 = 0#64)
    (hv1_12 : v1.getReg .x12 = ADDR_HOUT) (hv1_31 : v1.getReg .x31 = BitVec.ofNat 64 base)
    (hwh : v1.getMem ADDR_HOUT = pAns.extractLsb' 0 64 ∧
           v1.getMem (ADDR_HOUT + 8#64) = pAns.extractLsb' 64 64 ∧
           v1.getMem (ADDR_HOUT + 16#64) = pAns.extractLsb' 128 64 ∧
           v1.getMem (ADDR_HOUT + 24#64) = pAns.extractLsb' 192 64) :
    ∃ v2 : MachineState,
      Steps keygenImage v1 23 23 v2 ∧
      v2.pc = 0x1458#64 ∧
      v2.getReg .x5 = 0#64 ∧
      v2.getReg .x10 = ADDR_HBUF ∧
      v2.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧
      v2.getReg .x12 = ADDR_HOUT ∧
      hashInput v2 = kgPadLeafQuery base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) ∧
      RegsPreserved kgClob v1 v2 ∧
      MemEqOutside [(0x1000, 0x1040)] v1 v2 := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hdisjH : ∀ a : Word, a.toNat = 0x1200 ∨ a.toNat = 0x1208 ∨ a.toNat = 0x1210 ∨ a.toNat = 0x1218 →
      ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro a ha r hr; simp at hr; subst hr; rcases ha with h | h | h | h <;> omega
  -- Step 0: [25..33)
  have hsub0 : CodeAt keygenImage 0x13fc#64 htsPadPk0 := kg_code_sub (lo := 255) (len := 8) (by rw [keygenCode_length]; decide)
  have hst0 : Steps keygenImage v1 8 8 (htsPadPk0S.res.st.toState v1 (htsPadPk0S.res.pc.eval v1)) :=
    Steps.of_eq (symRun_sound htsPadPk0S hsub0 v1 hv1pc trivial) rfl rfl
  set a0 := htsPadPk0S.res.st.toState v1 (htsPadPk0S.res.pc.eval v1) with ha0
  have ha0pc : a0.pc = 0x141c#64 := by simp only [ha0, SymState.toState_pc, htsPadPk0S.res, E.eval]
  have ha0_7 : a0.getReg .x7 = 0x1000#64 := by simp only [ha0, SymState.toState_getReg, htsPadPk0S.res, RegFile.get, E.eval]
  have ha0_12 : a0.getReg .x12 = ADDR_HOUT := by simp only [ha0, SymState.toState_getReg, htsPadPk0S.res, RegFile.get, E.eval, hv1_12]
  have hmem0 : MemEqOutside [(0x1000, 0x1040)] v1 a0 := SymState.memEqOutside v1 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [htsPadPk0S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
  have hregs0 : RegsPreserved kgClob v1 a0 := SymState.regsPreserved htsPadPk0P v1 _
  -- Step 1: [33..35)
  have hsub1 : CodeAt keygenImage 0x141c#64 htsPadPk1 := kg_code_sub (lo := 263) (len := 2) (by rw [keygenCode_length]; decide)
  have hobl1 : htsPadPk1S.res.obligs a0 := by
    simp only [Result.obligs, htsPadPk1S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha0_7, ha0_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst1 : Steps keygenImage a0 2 2 (htsPadPk1S.res.st.toState a0 (htsPadPk1S.res.pc.eval a0)) :=
    Steps.of_eq (symRun_sound htsPadPk1S hsub1 a0 ha0pc hobl1) rfl rfl
  set a1 := htsPadPk1S.res.st.toState a0 (htsPadPk1S.res.pc.eval a0) with ha1
  have ha1pc : a1.pc = 0x1424#64 := by simp only [ha1, SymState.toState_pc, htsPadPk1S.res, E.eval]
  have ha1_7 : a1.getReg .x7 = 0x1000#64 := by simp only [ha1, SymState.toState_getReg, htsPadPk1S.res, RegFile.get, E.eval, ha0_7]
  have ha1_12 : a1.getReg .x12 = ADDR_HOUT := by simp only [ha1, SymState.toState_getReg, htsPadPk1S.res, RegFile.get, E.eval, ha0_12]
  have hmem1 : MemEqOutside [(0x1000, 0x1040)] a0 a1 := SymState.memEqOutside a0 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [htsPadPk1S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha0_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs1 : RegsPreserved kgClob a0 a1 := SymState.regsPreserved htsPadPk1P a0 _
  -- Step 2: [35..37)
  have hsub2 : CodeAt keygenImage 0x1424#64 htsPadPk2 := kg_code_sub (lo := 265) (len := 2) (by rw [keygenCode_length]; decide)
  have hobl2 : htsPadPk2S.res.obligs a1 := by
    simp only [Result.obligs, htsPadPk2S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1_7, ha1_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst2 : Steps keygenImage a1 2 2 (htsPadPk2S.res.st.toState a1 (htsPadPk2S.res.pc.eval a1)) :=
    Steps.of_eq (symRun_sound htsPadPk2S hsub2 a1 ha1pc hobl2) rfl rfl
  set a2 := htsPadPk2S.res.st.toState a1 (htsPadPk2S.res.pc.eval a1) with ha2
  have ha2pc : a2.pc = 0x142c#64 := by simp only [ha2, SymState.toState_pc, htsPadPk2S.res, E.eval]
  have ha2_7 : a2.getReg .x7 = 0x1000#64 := by simp only [ha2, SymState.toState_getReg, htsPadPk2S.res, RegFile.get, E.eval, ha1_7]
  have ha2_12 : a2.getReg .x12 = ADDR_HOUT := by simp only [ha2, SymState.toState_getReg, htsPadPk2S.res, RegFile.get, E.eval, ha1_12]
  have hmem2 : MemEqOutside [(0x1000, 0x1040)] a1 a2 := SymState.memEqOutside a1 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [htsPadPk2S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha1_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs2 : RegsPreserved kgClob a1 a2 := SymState.regsPreserved htsPadPk2P a1 _
  -- Step 3: [37..39)
  have hsub3 : CodeAt keygenImage 0x142c#64 htsPadPk3 := kg_code_sub (lo := 267) (len := 2) (by rw [keygenCode_length]; decide)
  have hobl3 : htsPadPk3S.res.obligs a2 := by
    simp only [Result.obligs, htsPadPk3S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha2_7, ha2_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst3 : Steps keygenImage a2 2 2 (htsPadPk3S.res.st.toState a2 (htsPadPk3S.res.pc.eval a2)) :=
    Steps.of_eq (symRun_sound htsPadPk3S hsub3 a2 ha2pc hobl3) rfl rfl
  set a3 := htsPadPk3S.res.st.toState a2 (htsPadPk3S.res.pc.eval a2) with ha3
  have ha3pc : a3.pc = 0x1434#64 := by simp only [ha3, SymState.toState_pc, htsPadPk3S.res, E.eval]
  have ha3_7 : a3.getReg .x7 = 0x1000#64 := by simp only [ha3, SymState.toState_getReg, htsPadPk3S.res, RegFile.get, E.eval, ha2_7]
  have ha3_12 : a3.getReg .x12 = ADDR_HOUT := by simp only [ha3, SymState.toState_getReg, htsPadPk3S.res, RegFile.get, E.eval, ha2_12]
  have hmem3 : MemEqOutside [(0x1000, 0x1040)] a2 a3 := SymState.memEqOutside a2 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [htsPadPk3S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha2_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs3 : RegsPreserved kgClob a2 a3 := SymState.regsPreserved htsPadPk3P a2 _
  -- Step 4: [39..48)
  have hsub4 : CodeAt keygenImage 0x1434#64 htsPadPk4 := kg_code_sub (lo := 269) (len := 9) (by rw [keygenCode_length]; decide)
  have hobl4 : htsPadPk4S.res.obligs a3 := by
    simp only [Result.obligs, htsPadPk4S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha3_7, ha3_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst4 : Steps keygenImage a3 9 9 (htsPadPk4S.res.st.toState a3 (htsPadPk4S.res.pc.eval a3)) :=
    Steps.of_eq (symRun_sound htsPadPk4S hsub4 a3 ha3pc hobl4) rfl rfl
  set v2 := htsPadPk4S.res.st.toState a3 (htsPadPk4S.res.pc.eval a3) with hv2
  have hv2pc : v2.pc = 0x1458#64 := by simp only [hv2, SymState.toState_pc, htsPadPk4S.res, E.eval]
  have hv2_5 : v2.getReg .x5 = 0#64 := by simp only [hv2, SymState.toState_getReg, htsPadPk4S.res, RegFile.get, E.eval]
  have hv2_10 : v2.getReg .x10 = ADDR_HBUF := by simp only [hv2, SymState.toState_getReg, htsPadPk4S.res, RegFile.get, E.eval, ha3_7, ADDR_HBUF]
  have hv2_11 : v2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv2, SymState.toState_getReg, htsPadPk4S.res, RegFile.get, E.eval]
  have hv2_12 : v2.getReg .x12 = ADDR_HOUT := by simp only [hv2, SymState.toState_getReg, htsPadPk4S.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem4 : MemEqOutside [(0x1000, 0x1040)] a3 v2 := SymState.memEqOutside a3 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [htsPadPk4S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (simp only [Addr.eval, E.eval, ha3_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  have hregs4 : RegsPreserved kgClob a3 v2 := SymState.regsPreserved htsPadPk4P a3 _
  have hregsAll : RegsPreserved kgClob v1 v2 :=
    (((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
      hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)
  have hmemAll : MemEqOutside [(0x1000, 0x1040)] v1 v2 := fun a ha => by
    rw [hmem4 a ha, hmem3 a ha, hmem2 a ha, hmem1 a ha, hmem0 a ha]
  have h4k : ∀ a : Word, a ≠ 0x1028#64 → a ≠ 0x1030#64 → a ≠ 0x1038#64 → v2.getMem a = a3.getMem a := by
    intro a h1 h2 h3
    simp only [hv2, SymState.toState_getMem, htsPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
      show (0x1000#64 + 0x28#64 = 0x1028#64) from rfl, show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl,
      show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl, if_neg h3, if_neg h2, if_neg h1]
  have h3k : ∀ a : Word, a ≠ 0x1020#64 → a3.getMem a = a2.getMem a := by
    intro a h1
    simp only [ha3, SymState.toState_getMem, htsPadPk3S.res, memEval, Addr.eval, E.eval, ha2_7,
      show (0x1000#64 + 0x20#64 = 0x1020#64) from rfl, if_neg h1]
  have h2k : ∀ a : Word, a ≠ 0x1018#64 → a2.getMem a = a1.getMem a := by
    intro a h1
    simp only [ha2, SymState.toState_getMem, htsPadPk2S.res, memEval, Addr.eval, E.eval, ha1_7,
      show (0x1000#64 + 0x18#64 = 0x1018#64) from rfl, if_neg h1]
  have h1k : ∀ a : Word, a ≠ 0x1010#64 → a1.getMem a = a0.getMem a := by
    intro a h1
    simp only [ha1, SymState.toState_getMem, htsPadPk1S.res, memEval, Addr.eval, E.eval, ha0_7,
      show (0x1000#64 + 0x10#64 = 0x1010#64) from rfl, if_neg h1]
  have hex := extract256_lo_words pAns
  have hq2 : hashInput v2 = kgPadLeafQuery base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) := by
    rw [hashInput_eq_mkQuery v2 ADDR_HBUF 1 (by decide) hv2_10 hv2_11 (by decide) (by decide)]
    apply mkQuery_congr; intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide), h1k _ (by decide)]
      simp only [ha0, SymState.toState_getMem, htsPadPk0S.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv1_8, hv1_31, show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
        if_neg (by decide : (0x1000#64 : Word) ≠ 0x1008#64), ite_true]
      rw [kg_or_shift (by decide) (by decide) (by decide), kg_or_shift (by decide) (by decide) (by omega)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide), h1k _ (by decide)]
      simp only [ha0, SymState.toState_getMem, htsPadPk0S.res, memEval, Addr.eval, E.eval, hv1_9, ite_true]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide)]
      simp only [ha1, SymState.toState_getMem, htsPadPk1S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0_7, ha0_12,
        show (0x1000#64 + 0x10#64 = 0x1010#64) from rfl, ite_true]
      rw [hmem0 _ (hdisjH _ (Or.inl rfl)), hwh.1, hex.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide)]
      simp only [ha2, SymState.toState_getMem, htsPadPk2S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha1_7, ha1_12,
        show (0x1000#64 + 0x18#64 = 0x1018#64) from rfl, ite_true]
      rw [hmem1 _ (hdisjH _ (Or.inr (Or.inl rfl))), hmem0 _ (hdisjH _ (Or.inr (Or.inl rfl))), hwh.2.1, hex.2.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from rfl,
          h4k _ (by decide) (by decide) (by decide)]
      simp only [ha3, SymState.toState_getMem, htsPadPk3S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha2_7, ha2_12,
        show (0x1000#64 + 0x20#64 = 0x1020#64) from rfl, ite_true]
      rw [hmem2 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))), hmem1 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))),
          hmem0 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))), hwh.2.2.1, hex.2.2.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from rfl]
      simp only [hv2, SymState.toState_getMem, htsPadPk4S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha3_7, ha3_12,
        show (0x1000#64 + 0x28#64 = 0x1028#64) from rfl, show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl,
        show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl,
        if_neg (by decide : (0x1028#64 : Word) ≠ 0x1038#64),
        if_neg (by decide : (0x1028#64 : Word) ≠ 0x1030#64), ite_true]
      rw [hmem3 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))), hmem2 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))),
          hmem1 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))), hmem0 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))),
          hwh.2.2.2, hex.2.2.2]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from rfl]
      simp only [hv2, SymState.toState_getMem, htsPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
        show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl, show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl,
        if_neg (by decide : (0x1030#64 : Word) ≠ 0x1038#64), ite_true]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl]
      simp only [hv2, SymState.toState_getMem, htsPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
        show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl, ite_true]; rfl
  exact ⟨v2, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl,
    hv2pc, hv2_5, hv2_10, hv2_11, hv2_12, hq2, hregsAll, hmemAll⟩

private theorem kg_hts_leaf (skSeed : BitVec 128) (base : Nat) (hbase : base < 512)
    (sp : Word) (hspLo : 0x10000 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = KG_PC_ht_sub)
    (hsp : s.getReg .x2 = sp) (htr : KgTreeRegs s) (hsk : SkSeedAt s skSeed)
    (ha0 : s.getReg .x10 = 0#64) (ha1 : s.getReg .x11 = BitVec.ofNat 64 base) :
    SimRun keygenImage s (kgSubtree skSeed 0 base) (kgSubFuel 0)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (0 > 0 → t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
                 t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
        RegsPreserved kgClob s t ∧
        MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48, sp.toNat)] s t ∧
        c.blocks = kgSubBlocks 0 base) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hsubHead : CodeAt keygenImage 0x1398#64 htsHeadBlk := kg_code_sub (lo := 230) (len := 1) (by rw [keygenCode_length]; decide)
  have hstHead : Steps keygenImage s 1 1 (htsHeadSym.res.st.toState s (htsHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound htsHeadSym hsubHead s hpc trivial) rfl rfl
  set u0 := htsHeadSym.res.st.toState s (htsHeadSym.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x139c#64 := by
    simp only [hu0, SymState.toState_pc, htsHeadSym.res, E.eval, CmpOp.eval, ha0]; decide
  have hregs0 : RegsPreserved kgClob s u0 := SymState.regsPreserved htsHeadPres s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil htsHeadNil s _
  have hsubChk : CodeAt keygenImage 0x139c#64 htsLeafChk := kg_code_sub (lo := 231) (len := 1) (by rw [keygenCode_length]; decide)
  have hstChk : Steps keygenImage u0 1 1 (htsLeafChkS.res.st.toState u0 (htsLeafChkS.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound htsLeafChkS hsubChk u0 hu0pc trivial) rfl rfl
  set u1 := htsLeafChkS.res.st.toState u0 (htsLeafChkS.res.pc.eval u0) with hu1
  have hregs1 : RegsPreserved kgClob s u1 :=
    hregs0.trans (SymState.regsPreserved htsLeafChkP u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil htsLeafChkNil u0 _ a).trans (hmem0 a)
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 base := by
    simp only [hu0, SymState.toState_getReg, htsHeadSym.res, RegFile.get, E.eval, ha1]
  have hu0_18 : u0.getReg .x18 = 480#64 := (hregs0 .x18 (by decide)).trans htr.2.2.1
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 base := by
    simp only [hu1, SymState.toState_getReg, htsLeafChkS.res, RegFile.get, E.eval, hu0_11]
  have hu1tr : KgTreeRegs u1 :=
    kgTreeRegs_of_pres htr hregs1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1sk : SkSeedAt u1 skSeed := ⟨(hmem1 _).trans hsk.1, (hmem1 _).trans hsk.2⟩
  have hst01 : Steps keygenImage s 2 2 u1 := Steps.of_eq (hstHead.trans hstChk) rfl rfl
  by_cases hpad : base ≥ 480
  · simp only [kgSubtree, hpad, ↓reduceIte, kgSubBlocks, kgPadLeaf]
    have hu1pc : u1.pc = 0x13a0#64 := by
      simp only [hu1, SymState.toState_pc, htsLeafChkS.res, E.eval, CmpOp.eval, hu0_11, hu0_18]
      have hcmp : BitVec.ult (BitVec.ofNat 64 base) 480#64 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      simp [hcmp]
    have hsubP1 : CodeAt keygenImage 0x13a0#64 htsPadPrfPre := kg_code_sub (lo := 232) (len := 22) (by rw [keygenCode_length]; decide)
    have hstP1 : Steps keygenImage u1 22 22 (htsPadPrfS.res.st.toState u1 (htsPadPrfS.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound htsPadPrfS hsubP1 u1 hu1pc trivial) rfl rfl
    set v0 := htsPadPrfS.res.st.toState u1 (htsPadPrfS.res.pc.eval u1) with hv0
    have hv0pc : v0.pc = 0x13f8#64 := by simp only [hv0, SymState.toState_pc, htsPadPrfS.res, E.eval]
    have hregsP1 : RegsPreserved kgClob u1 v0 := SymState.regsPreserved htsPadPrfP u1 _
    have hmemP1 : MemEqOutside [(0x1000, 0x1040)] u1 v0 := SymState.memEqOutside u1 _ (by
      intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
      simp only [htsPadPrfS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hf_ec1 : fetch keygenImage v0 = some (.base .ECALL) :=
      kg_ecall_at (idx := 254) (by rw [keygenCode_length]; decide) kg_w254 v0 hv0pc
    have hv0_5 : v0.getReg .x5 = 0#64 := by simp only [hv0, SymState.toState_getReg, htsPadPrfS.res, RegFile.get, E.eval]
    have hv0_10 : v0.getReg .x10 = ADDR_HBUF := by simp only [hv0, SymState.toState_getReg, htsPadPrfS.res, RegFile.get, E.eval, ADDR_HBUF]
    have hv0_11 : v0.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv0, SymState.toState_getReg, htsPadPrfS.res, RegFile.get, E.eval]
    have hv0_12 : v0.getReg .x12 = ADDR_HOUT := by simp only [hv0, SymState.toState_getReg, htsPadPrfS.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv0_31 : v0.getReg .x31 = BitVec.ofNat 64 base := by
      simp only [hv0, SymState.toState_getReg, htsPadPrfS.res, RegFile.get, E.eval, hu1_11]
    have hhv1 : hashArgumentsValid v0 = true :=
      hashArgumentsValid_of v0 ADDR_HBUF ADDR_HOUT 1 hv0_10 hv0_11 hv0_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hq1 : hashInput v0 = kgWotsPrfQuery base 0 skSeed := by
      rw [hashInput_eq_mkQuery v0 ADDR_HBUF 1 (by decide) hv0_10 hv0_11 (by decide) (by decide)]
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hv0, htsPadPrfS.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 0) = 0x1000#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64) from rfl]
         repeat first | rw [if_pos rfl] | rw [if_neg (by decide)])
      · simp only [hu1tr.1, hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (12#64 : Word).toNat % 64 = 12 from rfl]
        rw [kg_or_shift (by decide) (by decide) (by decide), kg_or_shift (by decide) (by decide) (by omega)]; simp
      · exact hu1tr.2.1
      · exact hu1sk.1
      · exact hu1sk.2
      · rfl
      · rfl
      · rfl
      · rfl
    have hhash1 := SimRun.of_hash hf_ec1 hv0_5 hhv1 hq1
    have hrunPad := (SimRun.steps_then (hst01.trans hstP1) hhash1).bind
      (ideal₂ := fun pAns => do
        let pkAns ← HashSpec.query (kgPadLeafQuery base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128))
        pure (merkleNodeOf pkAns, (0 : BitVec 256)))
      (m₂ := 60)
      (P₂ := fun v1 _ _ t res c =>
        t.pc = v1.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved kgClob v1 t ∧
        MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48, sp.toNat)] v1 t ∧
        c.blocks = 1)
      (by
        intro v1 pAns c1 ⟨_, ⟨hv1eq, _⟩, _, _⟩ _
        subst hv1eq
        have hv1pc : (writeHash v0 pAns).pc = 0x13fc#64 := by change v0.pc + 4#64 = _; rw [hv0pc]; rfl
        have hwh1 := writeHash_getMem_eq v0 pAns; rw [hv0_12] at hwh1
        obtain ⟨v2, hstP2, hv2pc, hv2_5, hv2_10, hv2_11, hv2_12, hq2, hregsP2, hmemP2⟩ :=
          kg_hts_pad_pk_prep base hbase pAns (writeHash v0 pAns) hv1pc
            (by rw [writeHash_getReg, hregsP1 .x8 (by decide), hu1tr.1])
            (by rw [writeHash_getReg, hregsP1 .x9 (by decide), hu1tr.2.1])
            (by rw [writeHash_getReg, hv0_12])
            (by rw [writeHash_getReg, hv0_31]) hwh1
        have hf_ec2 : fetch keygenImage v2 = some (.base .ECALL) :=
          kg_ecall_at (idx := 278) (by rw [keygenCode_length]; decide) kg_w278 v2 hv2pc
        have hhv2 : hashArgumentsValid v2 = true :=
          hashArgumentsValid_of v2 ADDR_HBUF ADDR_HOUT 1 hv2_10 hv2_11 hv2_12 (by decide)
            (by decide) (by decide) (by decide) (by decide)
        have hhash2 := SimRun.of_hash hf_ec2 hv2_5 hhv2 hq2
        have hrun2 := (SimRun.steps_then hstP2 hhash2).bind
          (ideal₂ := fun pkAns => pure (merkleNodeOf pkAns, (0 : BitVec 256)))
          (m₂ := 25)
          (P₂ := fun v3 _ _ t res c3 =>
            t.pc = v2.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x14 = nodeLo0 res.1 ∧
            t.getReg .x15 = nodeLo1 res.1 ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            RegsPreserved kgClob v3 t ∧
            (∀ a, t.getMem a = v3.getMem a) ∧
            c3.blocks = 0)
          (by
            intro v3 pkAns c2 ⟨_, ⟨hv3eq, _⟩, _, _⟩ _
            subst hv3eq
            have hv3pc : (writeHash v2 pkAns).pc = 0x145c#64 := by change v2.pc + 4#64 = _; rw [hv2pc]; rfl
            have hsubTail : CodeAt keygenImage 0x145c#64 htsPadTail := kg_code_sub (lo := 279) (len := 3) (by rw [keygenCode_length]; decide)
            have hstTail : Steps keygenImage (writeHash v2 pkAns) 3 3
                (htsPadTailS.res.st.toState (writeHash v2 pkAns) (htsPadTailS.res.pc.eval (writeHash v2 pkAns))) :=
              Steps.of_eq (symRun_sound htsPadTailS hsubTail (writeHash v2 pkAns) hv3pc trivial) rfl rfl
            set v4 := htsPadTailS.res.st.toState (writeHash v2 pkAns) (htsPadTailS.res.pc.eval (writeHash v2 pkAns)) with hv4
            have hv4pc : v4.pc = KG_PC_hout_red := by
              simp only [hv4, SymState.toState_pc, htsPadTailS.res, E.eval, KG_PC_hout_red]
            have hmem4 : ∀ a, v4.getMem a = (writeHash v2 pkAns).getMem a := SymState.memEq_of_nil htsPadTailNil _ _
            have hwh2 := writeHash_getMem_eq v2 pkAns; rw [hv2_12] at hwh2
            have hv4_10 : v4.getReg .x10 = 120#64 := by simp only [hv4, SymState.toState_getReg, htsPadTailS.res, RegFile.get, E.eval]
            have hv4_11 : v4.getReg .x11 = 134#64 := by simp only [hv4, SymState.toState_getReg, htsPadTailS.res, RegFile.get, E.eval]
            obtain ⟨t, hstHR, htpc, ht14, ht15, ht16, hregsHR, hmemHR⟩ :=
              houtRed_merkle_spec codeAt_houtRed_keygen v4 hv4pc pkAns
                (by rw [hmem4]; exact hwh2.1) (by rw [hmem4]; exact hwh2.2.1) (by rw [hmem4]; exact hwh2.2.2.1)
                hv4_10 hv4_11
            have hregsTail : RegsPreserved kgClob (writeHash v2 pkAns) t := by
              have h34 : RegsPreserved kgClob (writeHash v2 pkAns) v4 := SymState.regsPreserved htsPadTailP (writeHash v2 pkAns) _
              have hsubHR : ∀ r, r ∈ houtRedClob → r ∈ kgClob := by decide
              intro r hr; rw [hregsHR r (fun hm => hr (hsubHR r hm)), h34 r hr]
            refine (SimRun.of_steps_val (merkleNodeOf pkAns, (0 : BitVec 256))
              (Steps.of_eq (hstTail.trans hstHR) rfl rfl)).conseq (by decide) ?_
            rintro t' y c3 ⟨rfl, rfl, rfl⟩ _
            refine ⟨by rw [htpc, (SymState.regsPreserved htsPadTailP _ _) .x1 (by decide), writeHash_getReg],
              ht14, ht15, ht16, hregsTail, fun a => (hmemHR a).trans (hmem4 a), rfl⟩)
        refine hrun2.conseq (by decide) ?_
        rintro t res c ⟨v3, pkAns, c2, c3, ⟨c0, ⟨hv3eq, hc0eq⟩, _, hc2eq⟩, _,
          ⟨htpc, ht14, ht15, ht16, hregsTail, hmemTail, hblk3⟩, _, hcEq⟩ _
        subst hv3eq hc0eq hc2eq hcEq
        have hregs2t : RegsPreserved kgClob (writeHash v0 pAns) t :=
          hregsP2.trans ((writeHash_regsPreserved kgClob v2 pkAns).trans hregsTail (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)
        refine ⟨by rw [htpc, hregsP2 .x1 (by decide)], ht14, ht15, ht16, hregs2t, ?_,
          by simp only [ExecCost.add, hblk3]; rfl⟩
        intro a ha
        have ha1 : ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; have := ha (0x1000, 0x1900) List.mem_cons_self; omega
        have haH := ha (0x1000, 0x1900) List.mem_cons_self
        have hwne2 : (writeHash v2 pkAns).getMem a = v2.getMem a :=
          writeHash_getMem_ne v2 pkAns a
            (by rw [hv2_12]; exact hne _ _ (by rw [show ADDR_HOUT.toNat = 0x1200 from rfl]; omega))
            (by rw [hv2_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 8#64).toNat = 0x1208 from rfl]; omega))
            (by rw [hv2_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 16#64).toNat = 0x1210 from rfl]; omega))
            (by rw [hv2_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 24#64).toNat = 0x1218 from rfl]; omega))
        rw [hmemTail a, hwne2, hmemP2 a ha1])
    refine hrunPad.conseq (by decide) ?_
    rintro t res c ⟨v1, pAns, c1, c2, ⟨c0, ⟨hv1eq, hc0eq⟩, _, hc1eq⟩, _,
      ⟨htpc, ht14, ht15, ht16, hregs2t, hmem2t, hblk2⟩, _, hcEq⟩ _
    subst hv1eq hc0eq hc1eq hcEq
    have hregsAll : RegsPreserved kgClob s t :=
      ((hregs1.trans hregsP1 (fun _ h => h) (fun _ h => h)).trans (writeHash_regsPreserved kgClob v0 pAns)
        (fun _ h => h) (fun _ h => h)).trans hregs2t (fun _ h => h) (fun _ h => h)
    refine ⟨by rw [htpc, writeHash_getReg, hregsP1 .x1 (by decide), hregs1 .x1 (by decide)],
      ht14, ht15, ht16, fun h0 => by omega, hregsAll, ?_, by simp only [ExecCost.add, hblk2]; rfl⟩
    intro a ha
    have ha1 : ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; have := ha (0x1000, 0x1900) List.mem_cons_self; omega
    have haH := ha (0x1000, 0x1900) List.mem_cons_self
    have hwne1 : (writeHash v0 pAns).getMem a = v0.getMem a :=
      writeHash_getMem_ne v0 pAns a
        (by rw [hv0_12]; exact hne _ _ (by rw [show ADDR_HOUT.toNat = 0x1200 from rfl]; omega))
        (by rw [hv0_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 8#64).toNat = 0x1208 from rfl]; omega))
        (by rw [hv0_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 16#64).toNat = 0x1210 from rfl]; omega))
        (by rw [hv0_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 24#64).toNat = 0x1218 from rfl]; omega))
    rw [hmem2t a ha, hwne1, hmemP1 a ha1, hmem1 a]
  · simp only [kgSubtree, hpad, ↓reduceIte, kgSubBlocks]
    have hbaseLt : base < 480 := by omega
    have hu1pc : u1.pc = 0x1468#64 := by
      simp only [hu1, SymState.toState_pc, htsLeafChkS.res, E.eval, CmpOp.eval, hu0_11, hu0_18]
      have hcmp : BitVec.ult (BitVec.ofNat 64 base) 480#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      simp [hcmp]
    have hsubRL : CodeAt keygenImage 0x1468#64 htsRealLeaf := kg_code_sub (lo := 282) (len := 3) (by rw [keygenCode_length]; decide)
    have hstRL : Steps keygenImage u1 3 3 (htsRealLeafS.res.st.toState u1 (htsRealLeafS.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound htsRealLeafS hsubRL u1 hu1pc trivial) rfl rfl
    set u2 := htsRealLeafS.res.st.toState u1 (htsRealLeafS.res.pc.eval u1) with hu2
    have hu2pc : u2.pc = KG_PC_ht_build_leaf := by
      simp only [hu2, SymState.toState_pc, htsRealLeafS.res, E.eval, KG_PC_ht_build_leaf]
    have hregs2 : RegsPreserved kgClob s u2 :=
      hregs1.trans (SymState.regsPreserved htsRealLeafP u1 _) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil htsRealLeafN u1 _ a).trans (hmem1 a)
    have hbl := kgHtBuildLeaf_spec skSeed base hbaseLt sp (by omega) hspHi hspAl u2 hu2pc
      ((hregs2 .x2 (by decide)).trans hsp)
      (kgTreeRegs_of_pres htr hregs2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨(hmem2 _).trans hsk.1, (hmem2 _).trans hsk.2⟩
      (by simp only [hu2, SymState.toState_getReg, htsRealLeafS.res, RegFile.get, E.eval, hu1_11])
    have hmap := (SimRun.steps_then (hst01.trans hstRL) hbl).bind
      (ideal₂ := fun nd => pure (nd, (0 : BitVec 256))) (m₂ := 0)
      (P₂ := fun t1 nd _ t res c => t = t1 ∧ res = (nd, (0 : BitVec 256)) ∧ c = ExecCost.zero)
      (fun t nd _ _ _ => SimRun.of_steps_val (nd, (0 : BitVec 256)) (Steps.refl t))
    refine hmap.conseq (by decide) ?_
    rintro t res c ⟨t1, nd, c1, c2, ⟨cL, ⟨htpc, ht14, ht15, ht16, htregs, htmem, htblk⟩, _, hc1⟩, _, ⟨rfl, rfl, rfl⟩, _, hc⟩ _
    subst hc1 hc
    refine ⟨by rw [htpc, hregs2 .x1 (by decide)], ht14, ht15, ht16, fun h0 => by omega,
      hregs2.trans htregs (fun _ h => h) (fun _ h => h),
      fun a ha => (htmem a (by simpa using ha)).trans (hmem2 a),
      by simp only [ExecCost.add, htblk]; rfl⟩

private theorem kg_hts_rec_pro (h base : Nat) (hh : h < 9) (hbase : base < 2 ^ (9 - (h + 1)))
    (sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = KG_PC_ht_sub)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (h + 1)) (ha1 : s.getReg .x11 = BitVec.ofNat 64 base) :
    ∃ u2 : MachineState,
      Steps keygenImage s 8 8 u2 ∧
      u2.pc = KG_PC_ht_sub ∧
      u2.getReg .x1 = 0x1490#64 ∧
      u2.getReg .x2 = sp - 48#64 ∧
      u2.getReg .x10 = BitVec.ofNat 64 h ∧
      u2.getReg .x11 = BitVec.ofNat 64 (2 * base) ∧
      u2.getMem (sp - 48#64) = s.getReg .x1 ∧
      u2.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) ∧
      u2.getMem (sp - 32#64) = BitVec.ofNat 64 base ∧
      RegsPreserved (.x1 :: .x2 :: kgClob) s u2 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] s u2 := by
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sp_add_neg sp _ 32 rfl (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sp_add_neg sp _ 40 rfl (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sp_add_neg48 sp
  have hsubHead : CodeAt keygenImage 0x1398#64 htsHeadBlk := kg_code_sub (lo := 230) (len := 1) (by rw [keygenCode_length]; decide)
  have hstHead : Steps keygenImage s 1 1 (htsHeadSym.res.st.toState s (htsHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound htsHeadSym hsubHead s hpc trivial) rfl rfl
  set u0 := htsHeadSym.res.st.toState s (htsHeadSym.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x1474#64 := by
    simp only [hu0, SymState.toState_pc, htsHeadSym.res, E.eval, CmpOp.eval, ha0]
    have hne0 : (BitVec.ofNat 64 (h + 1) != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    simp [hne0]
  have hregs0 : RegsPreserved kgClob s u0 := SymState.regsPreserved htsHeadPres s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil htsHeadNil s _
  have hu0sp : u0.getReg .x2 = sp := (hregs0 .x2 (by decide)).trans hsp
  have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 (h + 1) := by
    simp only [hu0, SymState.toState_getReg, htsHeadSym.res, RegFile.get, E.eval, ha0]
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 base := by
    simp only [hu0, SymState.toState_getReg, htsHeadSym.res, RegFile.get, E.eval, ha1]
  have hsubPreL : CodeAt keygenImage 0x1474#64 htsRecPreL := kg_code_sub (lo := 285) (len := 6) (by rw [keygenCode_length]; decide)
  have hoblPreL : htsRecPreLS.res.obligs u0 := by
    simp only [Result.obligs, htsRecPreLS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
    exact ⟨hvalSub (by omega) hspHi hspAl 32 (by decide) (by decide) (by decide),
           hvalSub (by omega) hspHi hspAl 40 (by decide) (by decide) (by decide),
           hvalSub (by omega) hspHi hspAl 48 (by decide) (by decide) (by decide)⟩
  have hstPreL : Steps keygenImage u0 6 6 (htsRecPreLS.res.st.toState u0 (htsRecPreLS.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound htsRecPreLS hsubPreL u0 hu0pc hoblPreL) rfl rfl
  set u1 := htsRecPreLS.res.st.toState u0 (htsRecPreLS.res.pc.eval u0) with hu1
  have hu1pc : u1.pc = 0x148c#64 := by simp only [hu1, SymState.toState_pc, htsRecPreLS.res, E.eval]
  have hregs1 : RegsPreserved (.x2 :: kgClob) s u1 :=
    (hregs0.mono (fun _ h => List.mem_cons_of_mem _ h)).trans (SymState.regsPreserved htsRecPreLP u0 _)
      (fun _ h => h) (fun _ h => h)
  have hmem01 : MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := SymState.memEqOutside u0 _ (by
    intro kv hkv addr had; have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [htsRecPreLS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  have hmem1 : MemEqOutside [(sp.toNat - 48, sp.toNat)] s u1 := fun a ha => (hmem01 a ha).trans (hmem0 a)
  have hjalL := kg_jal_at (idx := 291) (w := 0xf0dff0ef#32) (off := 0x1fff0c#21)
    (by rw [keygenCode_length]; decide) kg_w291 rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff0c#21) with hu2
  have hu2_reg : ∀ r : Reg, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hb512 : base < 512 := by
    have : 2 ^ (9 - (h + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨u2, Steps.of_eq ((hstHead.trans hstPreL).trans hjalL) rfl rfl,
    by change u1.pc + signExtend21 0x1fff0c#21 = KG_PC_ht_sub; rw [hu1pc, KG_PC_ht_sub]; decide,
    by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide,
    by rw [hu2_reg .x2 (by decide)]; simp only [hu1, SymState.toState_getReg, htsRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0sp, h48],
    by rw [hu2_reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, htsRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0_10]; exact bv_ofNat_add_neg1 (by omega),
    ?_, ?_, ?_, ?_, ?_, fun a ha => (hu2_mem a).trans (hmem1 a ha)⟩
  · rw [hu2_reg .x11 (by decide)]
    simp only [hu1, SymState.toState_getReg, htsRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0_11,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, htsRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
    rw [if_neg (hneSub (by omega) 48 32 (by decide) (by decide) (by decide)),
        if_neg (hneSub (by omega) 48 40 (by decide) (by decide) (by decide)), ite_true, hregs0 .x1 (by decide)]
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, htsRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_10, h32, h40, h48]
    rw [if_neg (hneSub (by omega) 40 32 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, htsRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_11, h32, h40, h48, ite_true]
  · intro r hr
    have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
    rw [hu2_reg r hr1, hregs1 r (fun m => hr (List.mem_cons_of_mem _ m))]

private theorem kg_hts_rec_mid (h base : Nat) (hh : h < 9) (hbase : base < 2 ^ (9 - (h + 1)))
    (resL : Node) (sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (hspAl : sp.toNat % 8 = 0)
    (u3 : MachineState) (hu3pc : u3.pc = 0x1490#64) (hu3sp : u3.getReg .x2 = sp - 48#64)
    (hu3_14 : u3.getReg .x14 = nodeLo0 resL) (hu3_15 : u3.getReg .x15 = nodeLo1 resL)
    (hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL))
    (hu3H : u3.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1))
    (hu3B : u3.getMem (sp - 32#64) = BitVec.ofNat 64 base) :
    ∃ u5 : MachineState,
      Steps keygenImage u3 9 9 u5 ∧
      u5.pc = KG_PC_ht_sub ∧
      u5.getReg .x1 = 0x14b4#64 ∧
      u5.getReg .x2 = sp - 48#64 ∧
      u5.getReg .x10 = BitVec.ofNat 64 h ∧
      u5.getReg .x11 = BitVec.ofNat 64 (2 * base + 1) ∧
      u5.getMem (sp - 24#64) = nodeLo0 resL ∧
      u5.getMem (sp - 16#64) = nodeLo1 resL ∧
      u5.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit resL) ∧
      RegsPreserved (.x1 :: kgClob) u3 u5 ∧
      MemEqOutside [(sp.toNat - 24, sp.toNat)] u3 u5 := by
  have hsubMid : CodeAt keygenImage 0x1490#64 htsRecMid := kg_code_sub (lo := 292) (len := 8) (by rw [keygenCode_length]; decide)
  have hoblMid : htsRecMidS.res.obligs u3 := by
    simp only [Result.obligs, htsRecMidS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3sp]
    exact ⟨hvalSub0 (by omega) hspHi hspAl 16 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 8  (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 40 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 32 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 24 (by decide) (by decide)⟩
  have hstMid : Steps keygenImage u3 8 8 (htsRecMidS.res.st.toState u3 (htsRecMidS.res.pc.eval u3)) :=
    Steps.of_eq (symRun_sound htsRecMidS hsubMid u3 hu3pc hoblMid) rfl rfl
  set u4 := htsRecMidS.res.st.toState u3 (htsRecMidS.res.pc.eval u3) with hu4
  have hu4pc : u4.pc = 0x14b0#64 := by simp only [hu4, SymState.toState_pc, htsRecMidS.res, E.eval]
  have hregs4 : RegsPreserved kgClob u3 u4 := SymState.regsPreserved htsRecMidP u3 _
  have hmem4 : MemEqOutside [(sp.toNat - 24, sp.toNat)] u3 u4 := SymState.memEqOutside u3 _ (by
    intro kv hkv addr had; have hdisj := had (sp.toNat - 24, sp.toNat) List.mem_cons_self
    simp only [htsRecMidS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hu3sp,
        sp_sub48_add_off sp 24 24 (by decide) (by decide),
        sp_sub48_add_off sp 32 16 (by decide) (by decide),
        sp_sub48_add_off sp 40 8  (by decide) (by decide)]
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  have hjalR := kg_jal_at (idx := 300) (w := 0xee9ff0ef#32) (off := 0x1ffee8#21)
    (by rw [keygenCode_length]; decide) kg_w300 rfl u4 hu4pc
  set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffee8#21) with hu5
  have hu5_reg : ∀ r : Reg, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := fun a => by
    rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hb512 : base < 512 := by
    have : 2 ^ (9 - (h + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨u5, Steps.of_eq (hstMid.trans hjalR) rfl rfl,
    by change u4.pc + signExtend21 0x1ffee8#21 = KG_PC_ht_sub; rw [hu4pc, KG_PC_ht_sub]; decide,
    by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide,
    by rw [hu5_reg .x2 (by decide), hregs4 .x2 (by decide), hu3sp],
    ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => (hu5_mem a).trans (hmem4 a ha)⟩
  · rw [hu5_reg .x10 (by decide)]
    simp only [hu4, SymState.toState_getReg, htsRecMidS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3sp,
      sp_sub48_add_off sp 8 40 (by decide) (by decide), hu3H]
    exact bv_ofNat_add_neg1 (by omega)
  · rw [hu5_reg .x11 (by decide)]
    simp only [hu4, SymState.toState_getReg, htsRecMidS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3sp,
      sp_sub48_add_off sp 16 32 (by decide) (by decide), hu3B, show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]; simp; omega
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, htsRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_14,
      sp_sub48_add_off sp 24 24 (by decide) (by decide),
      sp_sub48_add_off sp 32 16 (by decide) (by decide),
      sp_sub48_add_off sp 40 8  (by decide) (by decide)]
    rw [if_neg (hneSub (by omega) 24 8 (by decide) (by decide) (by decide)),
        if_neg (hneSub (by omega) 24 16 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, htsRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_15,
      sp_sub48_add_off sp 24 24 (by decide) (by decide),
      sp_sub48_add_off sp 32 16 (by decide) (by decide),
      sp_sub48_add_off sp 40 8  (by decide) (by decide)]
    rw [if_neg (hneSub (by omega) 16 8 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, htsRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_16,
      sp_sub48_add_off sp 40 8 (by decide) (by decide), ite_true]
  · intro r hr
    have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
    rw [hu5_reg r hr1, hregs4 r (fun m => hr (List.mem_cons_of_mem _ m))]

private theorem kg_hts_rec_merge (h base : Nat) (hh : h < 9) (hbase : base < 2 ^ (9 - (h + 1)))
    (resL resR : Node) (raVal sp : Word)
    (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (u6 : MachineState) (hu6pc : u6.pc = 0x14b4#64) (hu6sp : u6.getReg .x2 = sp - 48#64)
    (hu6tr : KgTreeRegs u6)
    (hu6_14 : u6.getReg .x14 = nodeLo0 resR) (hu6_15 : u6.getReg .x15 = nodeLo1 resR)
    (hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resR))
    (hu6Ra : u6.getMem (sp - 48#64) = raVal)
    (hu6H : u6.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1))
    (hu6B : u6.getMem (sp - 32#64) = BitVec.ofNat 64 base)
    (hu6L0 : u6.getMem (sp - 24#64) = nodeLo0 resL)
    (hu6L1 : u6.getMem (sp - 16#64) = nodeLo1 resL)
    (hu6L2 : u6.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit resL)) :
    SimRun keygenImage u6
      (do let ans ← HashSpec.query (kgHtNodeQuery h base resL resR)
          pure (merkleNodeOf ans, ans)) 80
      (fun t res c =>
        t.pc = raVal &&& ~~~1#64 ∧
        t.getReg .x1 = raVal ∧
        t.getReg .x2 = sp ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
         t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
        RegsPreserved (.x1 :: .x2 :: kgClob) u6 t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 t ∧
        c.blocks = 1) := by
  have hb256 : base < 256 := by
    have : 2 ^ (9 - (h + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsubMrg : CodeAt keygenImage 0x14b4#64 htsRecMrgPre := kg_code_sub (lo := 301) (len := 17) (by rw [keygenCode_length]; decide)
  have hoblMrg : htsRecMrgS.res.obligs u6 := by
    simp only [Result.obligs, htsRecMrgS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6sp]
    exact ⟨hvalSub0 (by omega) hspHi hspAl 16 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 8  (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 40 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 32 (by decide) (by decide),
           hvalSub0 (by omega) hspHi hspAl 24 (by decide) (by decide)⟩
  have hstMrg : Steps keygenImage u6 17 17 (htsRecMrgS.res.st.toState u6 (htsRecMrgS.res.pc.eval u6)) :=
    Steps.of_eq (symRun_sound htsRecMrgS hsubMrg u6 hu6pc hoblMrg) rfl rfl
  set u7 := htsRecMrgS.res.st.toState u6 (htsRecMrgS.res.pc.eval u6) with hu7
  have hu7pc : u7.pc = 0x14f8#64 := by simp only [hu7, SymState.toState_pc, htsRecMrgS.res, E.eval]
  have hregs7 : RegsPreserved kgClob u6 u7 := SymState.regsPreserved htsRecMrgP u6 _
  have hmem7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil htsRecMrgNil u6 _
  have hjalHP := kg_jal_at (idx := 318) (w := 0xc5dff0ef#32) (off := 0x1ffc5c#21)
    (by rw [keygenCode_length]; decide) kg_w318 rfl u7 hu7pc
  set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1ffc5c#21) with hu8
  have hu8_reg : ∀ r : Reg, r ≠ .x1 → u8.getReg r = u7.getReg r := fun r hr => by
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu8_mem : ∀ a, u8.getMem a = u6.getMem a := fun a => by
    rw [hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7 a]
  have hu8pc : u8.pc = KG_PC_hash_pair := by
    change u7.pc + signExtend21 0x1ffc5c#21 = KG_PC_hash_pair; rw [hu7pc, KG_PC_hash_pair]; decide
  have hu8_1 : u8.getReg .x1 = 0x14fc#64 := by
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
  have hu8_10 : u8.getReg .x10 = BitVec.ofNat 64 (9 + 3 * 2 ^ 8 + h * 2 ^ 12 + base * 2 ^ 16) := by
    rw [hu8_reg .x10 (by decide)]
    simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hu6sp, hu6tr.1,
      sp_sub48_add_off sp 8 40 (by decide) (by decide),
      sp_sub48_add_off sp 16 32 (by decide) (by decide),
      hu6H, hu6B,
      show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (16#64 : Word).toNat % 64 = 16 from rfl]
    rw [bv_ofNat_add_neg1 (by omega)]
    rw [kg_or_shift (by decide) (by decide) (by decide)]
    rw [kg_or_shift (by decide) (by decide) (by omega)]
    rw [kg_or_shift (by omega) (by decide) (by omega)]
  have hu8_11 : u8.getReg .x11 = BitVec.ofNat 64 0 := by
    rw [hu8_reg .x11 (by decide)]
    simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, hu6tr.2.1]
  have hhp := hashPair_spec codeAt_hashPair_keygen u8 hu8pc
    (9 + 3 * 2 ^ 8 + h * 2 ^ 12 + base * 2 ^ 16) 0 (by omega) resL resR hu8_10 hu8_11
    (by rw [hu8_reg .x14 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, sp_sub48_add_off sp 24 24 (by decide) (by decide), hu6L0])
    (by rw [hu8_reg .x15 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, sp_sub48_add_off sp 32 16 (by decide) (by decide), hu6L1])
    (by rw [hu8_reg .x16 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, sp_sub48_add_off sp 40 8 (by decide) (by decide), hu6L2])
    (by rw [hu8_reg .x28 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, hu6_14])
    (by rw [hu8_reg .x29 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, hu6_15])
    (by rw [hu8_reg .x30 (by decide)]; simp only [hu7, SymState.toState_getReg, htsRecMrgS.res, RegFile.get, E.eval, hu6_16])
  have hTail := (SimRun.steps_then (hstMrg.trans hjalHP) hhp).bind
    (ideal₂ := fun ans => pure (merkleNodeOf ans, ans)) (m₂ := 25)
    (P₂ := fun _ _ _ t res c3 =>
      t.pc = raVal &&& ~~~1#64 ∧
      t.getReg .x1 = raVal ∧
      t.getReg .x2 = sp ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      (t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
       t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
      RegsPreserved (.x1 :: .x2 :: kgClob) u6 t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 t ∧
      c3.blocks = 0)
    (by
      intro u9 ans cHP ⟨_, ⟨hu9pc, hu9h0, hu9h8, hu9h16, _, hregsHP, hmemHP, _⟩, _, _⟩ _
      have hu9pc' : u9.pc = 0x14fc#64 := by rw [hu9pc, hu8_1]; decide
      have hsubRed : CodeAt keygenImage 0x14fc#64 htsRecRedPre := kg_code_sub (lo := 319) (len := 2) (by rw [keygenCode_length]; decide)
      have hstRed : Steps keygenImage u9 2 2 (htsRecRedS.res.st.toState u9 (htsRecRedS.res.pc.eval u9)) :=
        Steps.of_eq (symRun_sound htsRecRedS hsubRed u9 hu9pc' trivial) rfl rfl
      set u10 := htsRecRedS.res.st.toState u9 (htsRecRedS.res.pc.eval u9) with hu10
      have hu10pc : u10.pc = 0x1504#64 := by simp only [hu10, SymState.toState_pc, htsRecRedS.res, E.eval]
      have hmem10 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil htsRecRedNil u9 _
      have hjalHR := kg_jal_at (idx := 321) (w := 0xb59ff0ef#32) (off := 0x1ffb58#21)
        (by rw [keygenCode_length]; decide) kg_w321 rfl u10 hu10pc
      set u11 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 0x1ffb58#21) with hu11
      have hu11_reg : ∀ r : Reg, r ≠ .x1 → u11.getReg r = u10.getReg r := fun r hr => by
        rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu11_mem : ∀ a, u11.getMem a = u9.getMem a := fun a => by
        rw [hu11, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10 a]
      have hu11pc : u11.pc = KG_PC_hout_red := by
        change u10.pc + signExtend21 0x1ffb58#21 = KG_PC_hout_red; rw [hu10pc, KG_PC_hout_red]; decide
      have hu11_1 : u11.getReg .x1 = 0x1508#64 := by
        rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu10pc]; decide
      obtain ⟨u12, hstHR, hu12pc, hu12_14, hu12_15, hu12_16, hregsHR, hmemHR⟩ :=
        houtRed_merkle_spec codeAt_houtRed_keygen u11 hu11pc ans
          (by rw [hu11_mem]; exact hu9h0) (by rw [hu11_mem]; exact hu9h8) (by rw [hu11_mem]; exact hu9h16)
          (by rw [hu11_reg .x10 (by decide)]; simp only [hu10, SymState.toState_getReg, htsRecRedS.res, RegFile.get, E.eval])
          (by rw [hu11_reg .x11 (by decide)]; simp only [hu10, SymState.toState_getReg, htsRecRedS.res, RegFile.get, E.eval])
      have hu12pc' : u12.pc = 0x1508#64 := by rw [hu12pc, hu11_1]; decide
      have hsubHP : ∀ r, r ∈ hashPairClob → r ∈ kgClob := by decide
      have hsubHR : ∀ r, r ∈ houtRedClob → r ∈ kgClob := by decide
      have hregs612 : RegsPreserved (.x1 :: kgClob) u6 u12 := by
        intro r hr
        have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
        have hrK : r ∉ kgClob := fun m => hr (List.mem_cons_of_mem _ m)
        rw [hregsHR r (fun hm => hrK (hsubHR r hm)), hu11_reg r hr1,
          SymState.regsPreserved htsRecRedP u9 _ r hrK, hregsHP r (fun hm => hrK (hsubHP r hm)),
          hu8_reg r hr1, hregs7 r hrK]
      have hu12sp : u12.getReg .x2 = sp - 48#64 := (hregs612 .x2 (by decide)).trans hu6sp
      have hmem612 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 u12 := fun a ha => by
        rw [hmemHR a, hu11_mem a, hmemHP a ha, hu8_mem a]
      have hu12Ra : u12.getMem (sp - 48#64) = raVal := by
        have hdisj : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
            (sp - 48#64).toNat < r.1 ∨ r.2 ≤ (sp - 48#64).toNat := by
          intro r hr; right; rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
          rcases List.mem_cons.mp hr with rfl | h1
          · omega
          · simp at h1; subst h1; omega
        exact (hmem612 _ hdisj).trans hu6Ra
      have hsubEpi : CodeAt keygenImage 0x1508#64 htsRecEpi := kg_code_sub (lo := 322) (len := 2) (by rw [keygenCode_length]; decide)
      have hoblEpi : htsRecEpiS.res.obligs u12 := by
        simp only [Result.obligs, htsRecEpiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu12sp, BitVec.add_zero]
        exact hvalSub (by omega) hspHi hspAl 48 (by decide) (by decide) (by decide)
      have hstEpi : Steps keygenImage u12 2 2 (htsRecEpiS.res.st.toState u12 (htsRecEpiS.res.pc.eval u12)) :=
        Steps.of_eq (symRun_sound htsRecEpiS hsubEpi u12 hu12pc' hoblEpi) rfl rfl
      set u13 := htsRecEpiS.res.st.toState u12 (htsRecEpiS.res.pc.eval u12) with hu13
      have hu13pc : u13.pc = 0x1510#64 := by simp only [hu13, SymState.toState_pc, htsRecEpiS.res, E.eval]
      have hret := kg_ret_324 u13 hu13pc
      have hregsEpi : RegsPreserved [.x1, .x2] u12 u13 := SymState.regsPreserved htsRecEpiP u12 _
      have hmemEpi : ∀ a, u13.getMem a = u12.getMem a := SymState.memEq_of_nil htsRecEpiNil u12 _
      have hstTail : Steps keygenImage u9 21 24 (u13.setPC (u13.getReg .x1 &&& ~~~1#64)) :=
        Steps.of_eq ((((hstRed.trans hjalHR).trans hstHR).trans hstEpi).trans hret) rfl rfl
      refine (SimRun.of_steps_val (merkleNodeOf ans, ans) hstTail).conseq (by decide) ?_
      rintro t res c3 ⟨rfl, rfl, rfl⟩ _
      have hu13_1 : u13.getReg .x1 = raVal := by
        simp only [hu13, SymState.toState_getReg, htsRecEpiS.res, RegFile.get, E.eval, Addr.eval, hu12sp, hu12Ra]
      have hu13_2 : u13.getReg .x2 = sp := by
        simp only [hu13, SymState.toState_getReg, htsRecEpiS.res, RegFile.get, E.eval, BinOp.eval, hu12sp, sp_sub48_add48_eq]
      refine ⟨by change u13.getReg .x1 &&& ~~~1#64 = _; rw [hu13_1],
        by rw [MachineState.getReg_setPC, hu13_1],
        by rw [MachineState.getReg_setPC, hu13_2],
        by rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hu12_14],
        by rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hu12_15],
        by rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hu12_16],
        ⟨by rw [MachineState.getMem_setPC, hmemEpi, hmemHR, hu11_mem]; exact hu9h0,
         by rw [MachineState.getMem_setPC, hmemEpi, hmemHR, hu11_mem]; exact hu9h8⟩,
        fun r hr => by
          rw [MachineState.getReg_setPC, hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl <;> exact hr (by simp)),
              hregs612 r (by
                intro hm
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact hr (by simp)
                · exact hr (by simp [hm']))],
        fun a ha => by rw [MachineState.getMem_setPC, hmemEpi a, hmem612 a ha],
        rfl⟩)
  refine hTail.conseq (by decide) ?_
  rintro t res c ⟨u9, ans, c1, c2, ⟨cHP, ⟨_, _, _, _, _, _, _, hchp⟩, _, hc1⟩, _,
    ⟨htpc, ht1, ht2, ht14, ht15, ht16, hthout, htregs, htmem, hblk2⟩, _, hc⟩ _
  subst hchp hc1 hc
  exact ⟨htpc, ht1, ht2, ht14, ht15, ht16, hthout, htregs, htmem, by simp only [ExecCost.add, hblk2]⟩

/-! ## 4. Main Recursive Theorem `kgHtSub_spec` -/

theorem kgHtSub_spec (skSeed : BitVec 128) (h : Nat) (hh : h ≤ 9) :
    ∀ (base : Nat) (hbase : base < 2 ^ (9 - h))
      (sp : Word) (hspLo : 0x10000 + 48 * (h + 1) ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
      (hspAl : sp.toNat % 8 = 0)
      (s : MachineState),
      s.pc = KG_PC_ht_sub →
      s.getReg .x2 = sp →
      KgTreeRegs s →
      SkSeedAt s skSeed →
      s.getReg .x10 = BitVec.ofNat 64 h →
      s.getReg .x11 = BitVec.ofNat 64 base →
      SimRun keygenImage s (kgSubtree skSeed h base) (kgSubFuel h)
        (fun t res c =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          (h > 0 → t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
                   t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
          RegsPreserved kgClob s t ∧
          MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48 * (h + 1), sp.toNat)] s t ∧
          c.blocks = kgSubBlocks h base) := by
  induction h with
  | zero =>
    intro base hbase sp hspLo hspHi hspAl s hpc hsp htr hsk ha0 ha1
    exact kg_hts_leaf skSeed base (by simpa using hbase) sp (by simpa using hspLo) hspHi hspAl s hpc hsp htr hsk ha0 ha1
  | succ h ih =>
    intro base hbase sp hspLo hspHi hspAl s hpc hsp htr hsk ha0 ha1
    have hpow : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ]; ring
    have hbaseL : 2 * base < 2 ^ (9 - h) := by omega
    have hbaseR : 2 * base + 1 < 2 ^ (9 - h) := by omega
    have hsp'Nat : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; omega
    have hsp'Lo : 0x10000 + 48 * (h + 1) ≤ (sp - 48#64).toNat := by omega
    have hsp'Hi : (sp - 48#64).toNat ≤ MEMORY_BYTES := by omega
    have hsp'Al : (sp - 48#64).toNat % 8 = 0 := by omega
    obtain ⟨u2, hstLpre, hu2pc, hu2_1, hu2sp, hu2_10, hu2_11, hu2Ra, hu2H, hu2B, hregs02, hmem02⟩ :=
      kg_hts_rec_pro h base (by omega) hbase sp (by omega) hspHi hspAl s hpc hsp ha0 ha1
    have hu2tr : KgTreeRegs u2 :=
      kgTreeRegs_of_pres htr hregs02 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu2sk : SkSeedAt u2 skSeed :=
      skSeedAt_of_frame hsk hmem02
        (by intro r hr; simp at hr; subst hr; simp; omega)
        (by intro r hr; simp at hr; subst hr; simp; omega)
    have hLeft := ih (by omega) (2 * base) hbaseL (sp - 48#64) hsp'Lo hsp'Hi hsp'Al u2
      hu2pc hu2sp hu2tr hu2sk hu2_10 hu2_11
    have hFrameDisj : ∀ k, 8 ≤ k → k ≤ 48 →
        ∀ r ∈ ([(0x1000, 0x1900), ((sp - 48#64).toNat - 48 * (h + 1), (sp - 48#64).toNat)] : List (Nat × Nat)),
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rcases List.mem_cons.mp hr with rfl | h1
      · omega
      · simp at h1; subst h1; omega
    have hAll := (SimRun.steps_then hstLpre hLeft).bind
      (ideal₂ := fun resL => do
        let (rt, _) ← kgSubtree skSeed h (2 * base + 1)
        let ans ← HashSpec.query (kgHtNodeQuery h base resL.1 rt)
        pure (merkleNodeOf ans, ans))
      (m₂ := kgSubFuel h + 150)
      (P₂ := fun _ _ _ t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
         t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
        RegsPreserved kgClob s t ∧
        MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48 * (h + 1 + 1), sp.toNat)] s t ∧
        c.blocks = kgSubBlocks h (2 * base + 1) + 1)
      (by
        intro u3 resL cL ⟨_, ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hregsL, hmemL, _⟩, _, _⟩ _
        have hu3pc' : u3.pc = 0x1490#64 := by rw [hu3pc, hu2_1]; decide
        have hu3sp : u3.getReg .x2 = sp - 48#64 := (hregsL .x2 (by decide)).trans hu2sp
        have hu3Ra : u3.getMem (sp - 48#64) = s.getReg .x1 := (hmemL _ (hFrameDisj 48 (by decide) (by decide))).trans hu2Ra
        have hu3H : u3.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) := (hmemL _ (hFrameDisj 40 (by decide) (by decide))).trans hu2H
        have hu3B : u3.getMem (sp - 32#64) = BitVec.ofNat 64 base := (hmemL _ (hFrameDisj 32 (by decide) (by decide))).trans hu2B
        obtain ⟨u5, hstMid, hu5pc, hu5_1, hu5sp, hu5_10, hu5_11, hu5L0, hu5L1, hu5L2, hregs35, hmem35⟩ :=
          kg_hts_rec_mid h base (by omega) hbase resL.1 sp (by omega) hspHi hspAl u3 hu3pc' hu3sp hu3_14 hu3_15 hu3_16 hu3H hu3B
        have hu5tr : KgTreeRegs u5 :=
          kgTreeRegs_of_pres hu2tr ((hregsL.mono (fun _ hm => List.mem_cons_of_mem _ hm)).trans hregs35 (fun _ h => h) (fun _ h => h))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu3sk : SkSeedAt u3 skSeed := skSeedAt_of_frame hu2sk hmemL
          (by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | h1
            · simp
            · simp at h1; subst h1; simp; omega)
          (by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | h1
            · simp
            · simp at h1; subst h1; simp; omega)
        have hu5sk : SkSeedAt u5 skSeed := skSeedAt_of_frame hu3sk hmem35
          (by intro r hr; simp at hr; subst hr; simp; omega)
          (by intro r hr; simp at hr; subst hr; simp; omega)
        have hRight := ih (by omega) (2 * base + 1) hbaseR (sp - 48#64) hsp'Lo hsp'Hi hsp'Al u5
          hu5pc hu5sp hu5tr hu5sk hu5_10 hu5_11
        have hRightAndMerge := (SimRun.steps_then hstMid hRight).bind
          (ideal₂ := fun resR => do
            let ans ← HashSpec.query (kgHtNodeQuery h base resL.1 resR.1)
            pure (merkleNodeOf ans, ans))
          (m₂ := 80)
          (P₂ := fun _ _ _ t res c =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x14 = nodeLo0 res.1 ∧
            t.getReg .x15 = nodeLo1 res.1 ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧
             t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64) ∧
            RegsPreserved kgClob s t ∧
            MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48 * (h + 1 + 1), sp.toNat)] s t ∧
            c.blocks = 1)
          (by
            intro u6 resR cR ⟨_, ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hregsR, hmemR, _⟩, _, _⟩ _
            have hu6pc' : u6.pc = 0x14b4#64 := by rw [hu6pc, hu5_1]; decide
            have hu6sp : u6.getReg .x2 = sp - 48#64 := (hregsR .x2 (by decide)).trans hu5sp
            have hu6tr : KgTreeRegs u6 :=
              kgTreeRegs_of_pres hu5tr hregsR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hDisjMid : ∀ k, 32 ≤ k → k ≤ 48 →
                ∀ r ∈ [(sp.toNat - 24, sp.toNat)],
                  (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
              intro k hk1 hk2 r hr; simp at hr; subst hr; left; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            have hu6Ra : u6.getMem (sp - 48#64) = s.getReg .x1 :=
              (hmemR _ (hFrameDisj 48 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 48 (by decide) (by decide))).trans hu3Ra)
            have hu6H : u6.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) :=
              (hmemR _ (hFrameDisj 40 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 40 (by decide) (by decide))).trans hu3H)
            have hu6B : u6.getMem (sp - 32#64) = BitVec.ofNat 64 base :=
              (hmemR _ (hFrameDisj 32 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 32 (by decide) (by decide))).trans hu3B)
            have hu6L0 : u6.getMem (sp - 24#64) = nodeLo0 resL.1 := (hmemR _ (hFrameDisj 24 (by decide) (by decide))).trans hu5L0
            have hu6L1 : u6.getMem (sp - 16#64) = nodeLo1 resL.1 := (hmemR _ (hFrameDisj 16 (by decide) (by decide))).trans hu5L1
            have hu6L2 : u6.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit resL.1) := (hmemR _ (hFrameDisj 8 (by decide) (by decide))).trans hu5L2
            refine (kg_hts_rec_merge h base (by omega) hbase resL.1 resR.1 (s.getReg .x1) sp (by omega) hspHi hspAl
              u6 hu6pc' hu6sp hu6tr hu6_14 hu6_15 hu6_16 hu6Ra hu6H hu6B hu6L0 hu6L1 hu6L2).conseq (le_refl _) ?_
            rintro t res c ⟨htpc, ht1, ht2, ht14, ht15, ht16, hthout, htregs, htmem, hblk⟩ _
            refine ⟨htpc, ht14, ht15, ht16, hthout, ?_, ?_, hblk⟩
            · intro r hr
              by_cases hr1 : r = .x1
              · subst hr1; exact ht1
              · by_cases hr2 : r = .x2
                · subst hr2; exact ht2.trans hsp.symm
                · have h12 : r ∉ (.x1 :: .x2 :: kgClob) := by simp [hr1, hr2, hr]
                  have h1 : r ∉ (.x1 :: kgClob) := by simp [hr1, hr]
                  rw [htregs r h12, hregsR r hr, hregs35 r h1, hregsL r hr, hregs02 r h12]
            · intro a ha
              have haHP : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; have := ha (0x1000, 0x1900) List.mem_cons_self
                rcases List.mem_cons.mp hr with rfl | h1
                · omega
                · simp at h1; subst h1; omega
              have haSub : ∀ r ∈ ([(0x1000, 0x1900), ((sp - 48#64).toNat - 48 * (h + 1), (sp - 48#64).toNat)] : List (Nat × Nat)),
                  a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha (0x1000, 0x1900) List.mem_cons_self
                · simp at h1; subst h1; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
              have haMid : ∀ r ∈ [(sp.toNat - 24, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
              have haPro : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
              rw [htmem a haHP, hmemR a haSub, hmem35 a haMid, hmemL a haSub, hmem02 a haPro])
        refine hRightAndMerge.conseq (by omega) ?_
        rintro t res c ⟨u6, resR, c1, c2, ⟨cR, ⟨_, _, _, _, _, _, _, hblkR⟩, _, hc1⟩, _,
          ⟨htpc, ht14, ht15, ht16, hthout, htregs, htmem, hblkM⟩, _, hc⟩ _
        subst hc1 hc
        exact ⟨htpc, ht14, ht15, ht16, hthout, htregs, htmem, by simp only [ExecCost.add, hblkR, hblkM]; omega⟩)
    refine hAll.conseq (by simp only [kgSubFuel]; omega) ?_
    rintro t res c ⟨u3, resL, c1, c2, ⟨cL, ⟨_, _, _, _, _, _, _, hblkL⟩, _, hc1⟩, _,
      ⟨htpc, ht14, ht15, ht16, hthout, htregs, htmem, hblkRM⟩, _, hc⟩ _
    subst hc1 hc
    exact ⟨htpc, ht14, ht15, ht16, fun _ => hthout, htregs, htmem,
      by simp only [ExecCost.add, kgSubBlocks, hblkL, hblkRM]; omega⟩

/-! ## 5. `keygenImage` Entry-to-Halt (`KG_PC_start = 0x1000#64`, `23` insns) -/

private def kgStartPre  : List (BitVec 32) := (KG_CODE_start.drop 0).take 13
private def kgStartPost : List (BitVec 32) := (KG_CODE_start.drop 14).take 8

set_option maxRecDepth 100000 in shrincs_block kgStartPreS  := symRun {} kgStartPre  0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block kgStartPostS := symRun {} kgStartPost 0x1038#64 12

def kgIdealLocal (skSeed : BitVec 128) : OracleComp HashSpec (Option PublicKey) := do
  let (_, rawRoot) ← kgSubtree skSeed 9 0
  pure (some (pkRootOf rawRoot))

theorem kgStart_spec (skSeed : BitVec 128) (s : MachineState)
    (hpc : s.pc = KG_PC_start) (hsp : s.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES)
    (hsk : SkSeedAt s skSeed) :
    SimRun keygenImage s (kgIdealLocal skSeed) (kgSubFuel 9 + 40)
      (fun t pkOpt c =>
        fetch keygenImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = 0#64 ∧
        pkOpt.isSome ∧
        (∀ pk, pkOpt = some pk →
          t.getMem ADDR_PK = pk.extractLsb' 0 64 ∧
          t.getMem (ADDR_PK + 8#64) = pk.extractLsb' 64 64) ∧
        c.blocks = 395135) := by
  have hsub0 : CodeAt keygenImage 0x1000#64 kgStartPre := kg_code_sub (lo := 0) (len := 13) (by rw [keygenCode_length]; decide)
  have hst0 : Steps keygenImage s 13 13 (kgStartPreS.res.st.toState s (kgStartPreS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound kgStartPreS hsub0 s hpc trivial) rfl rfl
  set u0 := kgStartPreS.res.st.toState s (kgStartPreS.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x1034#64 := by simp only [hu0, SymState.toState_pc, kgStartPreS.res, E.eval]
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil (rfl : kgStartPreS.res.st.mem = []) s _
  have hjal := kg_jal_at (idx := 13) (w := 0x364000ef#32) (off := 0x000364#21)
    (by rw [keygenCode_length]; decide) kg_w13 rfl u0 hu0pc
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x000364#21) with hu1
  have hu1_reg : ∀ r : Reg, r ≠ .x1 → u1.getReg r = u0.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1pc : u1.pc = KG_PC_ht_sub := by
    change u0.pc + signExtend21 0x000364#21 = KG_PC_ht_sub; rw [hu0pc, KG_PC_ht_sub]; decide
  have hu1_1 : u1.getReg .x1 = 0x1038#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
  have hu1sp : u1.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hu1_reg .x2 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval, hsp]
  have hu1tr : KgTreeRegs u1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu1_reg .x8 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
    · rw [hu1_reg .x9 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
    · rw [hu1_reg .x18 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
    · rw [hu1_reg .x19 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
    · rw [hu1_reg .x20 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
    · rw [hu1_reg .x21 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval]
  have hu1sk : SkSeedAt u1 skSeed :=
    ⟨by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0]; exact hsk.1,
     by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0]; exact hsk.2⟩
  have hsubTree := kgHtSub_spec skSeed 9 (le_refl _) 0 (by decide) (BitVec.ofNat 64 MEMORY_BYTES)
    (by simp [MEMORY_BYTES]) (by simp [MEMORY_BYTES]) (by simp [MEMORY_BYTES]) u1 hu1pc hu1sp hu1tr hu1sk
    (by rw [hu1_reg .x10 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval])
    (by rw [hu1_reg .x11 (by decide)]; simp only [hu0, SymState.toState_getReg, kgStartPreS.res, RegFile.get, E.eval])
  have hAll := (SimRun.steps_then (hst0.trans hjal) hsubTree).bind
    (ideal₂ := fun res => pure (some (pkRootOf res.2))) (m₂ := 15)
    (P₂ := fun _ _ _ t pkOpt c1 =>
      fetch keygenImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      pkOpt.isSome ∧
      (∀ pk, pkOpt = some pk →
        t.getMem ADDR_PK = pk.extractLsb' 0 64 ∧
        t.getMem (ADDR_PK + 8#64) = pk.extractLsb' 64 64) ∧
      c1.blocks = 0)
    (by
      intro u2 res cT ⟨_, ⟨hu2pc, _, _, _, hu2hout, _, _, _⟩, _, _⟩ _
      have hu2pc' : u2.pc = 0x1038#64 := by rw [hu2pc, hu1_1]; decide
      have hsub1 : CodeAt keygenImage 0x1038#64 kgStartPost := kg_code_sub (lo := 14) (len := 8) (by rw [keygenCode_length]; decide)
      have hst1 : Steps keygenImage u2 8 8 (kgStartPostS.res.st.toState u2 (kgStartPostS.res.pc.eval u2)) :=
        Steps.of_eq (symRun_sound kgStartPostS hsub1 u2 hu2pc' trivial) rfl rfl
      set t := kgStartPostS.res.st.toState u2 (kgStartPostS.res.pc.eval u2) with ht
      have htpc : t.pc = 0x1058#64 := by simp only [ht, SymState.toState_pc, kgStartPostS.res, E.eval]
      have hf_ec : fetch keygenImage t = some (.base .ECALL) :=
        kg_ecall_at (idx := 22) (by rw [keygenCode_length]; decide) kg_w22 t htpc
      have hho := hu2hout (by decide)
      have hex := extract256_lo_words res.2
      refine (SimRun.of_steps_val (some (pkRootOf res.2)) hst1).conseq (by decide) ?_
      rintro t' pkOpt c1 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hf_ec,
        by simp only [ht, SymState.toState_getReg, kgStartPostS.res, RegFile.get, E.eval],
        by simp only [ht, SymState.toState_getReg, kgStartPostS.res, RegFile.get, E.eval],
        rfl, ?_, rfl⟩
      intro pk hpk; injection hpk with hpk'; subst hpk'
      refine ⟨?_, ?_⟩
      · simp only [ht, SymState.toState_getMem, kgStartPostS.res, memEval, Addr.eval, E.eval, ADDR_PK, pkRootOf]
        rw [if_neg (by decide), ite_true, show (0x1200#64 : Word) = ADDR_HOUT from rfl, hho.1, hex.1]
      · simp only [ht, SymState.toState_getMem, kgStartPostS.res, memEval, Addr.eval, E.eval, ADDR_PK, pkRootOf,
          show (0#64 + 8#64 = 8#64) from rfl, ite_true, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hho.2, hex.2.1])
  refine hAll.conseq (by omega) ?_
  rintro t pkOpt c ⟨u2, res, c1, c2, ⟨cT, ⟨_, _, _, _, _, _, _, hblkT⟩, _, hc1⟩, _,
    ⟨hf, h5, h10, hsome, hpk, hblk1⟩, _, hc⟩ _
  subst hc1 hc
  exact ⟨hf, h5, h10, hsome, hpk, by simp only [ExecCost.add, hblkT, kgSubBlocks_top, hblk1]⟩

end ShrincsGolfCandidate.Cubic3S.Machine.KeygenTree
