import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,883 B` `init_tables` (`TablesAndCtrs.lean`)

Folded `init_tables` (`62` insns, shared between `signImage` and `verifyImage`, `284` steps, `434` cycles)
writes `ADDR_CCAP[0..5] = [5, 6, 7, 6, 5, 8]` (packed `0x080506070605` via a single `sd`) and loops over
`l = 0..3` to populate `ADDR_HT_PARAMS[l]` (stride `128 B`):
`(h, n, L, w, V) = (9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`,
`W0 = W1 = w^(L/2)` via a `mul` power loop, `(474·W1) mod 2^64`, `⌊474·W1 / 2^64⌋` via `mul`/`mulhu`,
`htMaxCtr`, `OB_l = 14 + htOthBase l`, `N_l = htN l`, `AB_l = 139 + htAuthBase l`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`62` insns) -/

/-- `ADDR_CCAP[0..5]` holds `bgsCap j` (`[5, 6, 7, 6, 5, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 6, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `474·W1`: `BitVec.ofNat 64` truncates). -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

private def itBlkPre     : List (BitVec 32) := (initTablesCode.drop 0).take 14
private def itBlkA       : List (BitVec 32) := (initTablesCode.drop 14).take 3
private def itBlkB0      : List (BitVec 32) := (initTablesCode.drop 17).take 6
private def itBlkB1      : List (BitVec 32) := (initTablesCode.drop 23).take 6
private def itBlkN01     : List (BitVec 32) := (initTablesCode.drop 30).take 3
private def itBlkN2      : List (BitVec 32) := (initTablesCode.drop 29).take 4
private def itBlkL3      : List (BitVec 32) := (initTablesCode.drop 33).take 1
private def itBlkPowInit : List (BitVec 32) := (initTablesCode.drop 34).take 2
private def itBlkPow     : List (BitVec 32) := (initTablesCode.drop 36).take 3
private def itBlkTail    : List (BitVec 32) := (initTablesCode.drop 39).take 22

shrincs_block itSymPre     := symRun {} itBlkPre 0x1000#64 16
shrincs_block itSymA       := symRun {} itBlkA 0x1000#64 5
shrincs_block itSymB0      := symRun {} itBlkB0 0x1000#64 8
shrincs_block itSymB1      := symRun {} itBlkB1 0x1000#64 8
shrincs_block itSymN01     := symRun {} itBlkN01 0x1000#64 5
shrincs_block itSymN2      := symRun {} itBlkN2 0x1000#64 6
shrincs_block itSymL3      := symRun {} itBlkL3 0x1000#64 3
shrincs_block itSymPowInit := symRun {} itBlkPowInit 0x1000#64 4
shrincs_block itSymPow     := symRun {} itBlkPow 0x1000#64 5
shrincs_block itSymTail    := symRun {} itBlkTail 0x1000#64 25

private theorem itIndepPre     : allPcIndep itBlkPre = true := rfl
private theorem itIndepA       : allPcIndep itBlkA = true := rfl
private theorem itIndepB0      : allPcIndep itBlkB0 = true := rfl
private theorem itIndepB1      : allPcIndep itBlkB1 = true := rfl
private theorem itIndepN01     : allPcIndep itBlkN01 = true := rfl
private theorem itIndepN2      : allPcIndep itBlkN2 = true := rfl
private theorem itIndepL3      : allPcIndep itBlkL3 = true := rfl
private theorem itIndepPowInit : allPcIndep itBlkPowInit = true := rfl
private theorem itIndepPow     : allPcIndep itBlkPow = true := rfl
private theorem itIndepTail    : allPcIndep itBlkTail = true := rfl

private theorem itPresPre     : regFilePreserved initTablesClob itSymPre.res.st.regs = true := rfl
private theorem itPresA       : regFilePreserved [.x7, .x28] itSymA.res.st.regs = true := rfl
private theorem itPresB0      : regFilePreserved [.x10, .x29, .x30, .x31] itSymB0.res.st.regs = true := rfl
private theorem itPresB1      : regFilePreserved [.x10, .x29, .x30, .x31] itSymB1.res.st.regs = true := rfl
private theorem itPresN01     : regFilePreserved [.x13] itSymN01.res.st.regs = true := rfl
private theorem itPresN2      : regFilePreserved [.x13, .x28] itSymN2.res.st.regs = true := rfl
private theorem itPresL3      : regFilePreserved [.x13] itSymL3.res.st.regs = true := rfl
private theorem itPresPowInit : regFilePreserved [.x11, .x12] itSymPowInit.res.st.regs = true := rfl
private theorem itPresPow     : regFilePreserved [.x11, .x12] itSymPow.res.st.regs = true := rfl
private theorem itPresTail    : regFilePreserved initTablesClob itSymTail.res.st.regs = true := rfl

private theorem itMemNilA       : itSymA.res.st.mem = [] := rfl
private theorem itMemNilB0      : itSymB0.res.st.mem = [] := rfl
private theorem itMemNilB1      : itSymB1.res.st.mem = [] := rfl
private theorem itMemNilN01     : itSymN01.res.st.mem = [] := rfl
private theorem itMemNilN2      : itSymN2.res.st.mem = [] := rfl
private theorem itMemNilL3      : itSymL3.res.st.mem = [] := rfl
private theorem itMemNilPowInit : itSymPowInit.res.st.mem = [] := rfl
private theorem itMemNilPow     : itSymPow.res.st.mem = [] := rfl

private theorem itOblPre (s : MachineState) : itSymPre.res.obligs s := by
  simp only [Result.obligs, itSymPre.res, Oblig.all]

private theorem itOutPre (s : MachineState) (pc : Word) :
    MemEqOutside [(0x1320, 0x1328)] s (itSymPre.res.st.toState s pc) := by
  intro a ha
  have h1 := ha (0x1320, 0x1328) (by simp)
  simp only [SymState.toState_getMem, itSymPre.res, memEval, Addr.eval, E.eval]
  have hne : a ≠ 0x1320#64 := fun h => by
    rw [h, show (0x1320#64 : Word).toNat = 0x1320 from rfl] at h1; omega
  simp [hne]

private theorem itCCapPre (s : MachineState) (pc : Word) :
    CCapTableAt (itSymPre.res.st.toState s pc) := by
  have hm : (itSymPre.res.st.toState s pc).getMem 0x1320#64 = 0x080506070605#64 := by
    simp [SymState.toState_getMem, itSymPre.res, memEval, Addr.eval, E.eval]
  intro j hj
  unfold MachineState.getByte
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [show alignToDword (ADDR_CCAP + _) = 0x1320#64 by decide, hm]
      decide

/-! ### Power loop (`36..38`: `mul a1, a1, t5; addi a2, a2, -1; bnez a2, it_p`) -/

private theorem itPow_step {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 36))
    (n : Nat) (hn : n + 1 < 2 ^ 64)
    (v w : Word) (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 (n + 1))
    (hx30 : s.getReg .x30 = w) :
    ∃ t : MachineState,
      Steps image s 3 6 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 39) else base + BitVec.ofNat 64 (4 * 36)) ∧
      t.getReg .x11 = v * w ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) itBlkPow := CodeAt.sub hcode 36 3 (by decide)
  have hst := symRun_reloc itSymPow itIndepPow hsub s hpc trivial
  set t := itSymPow.res.st.toState s (itSymPow.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
  have hx12_dec : s.getReg .x12 + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
    rw [hx12]; exact bv_ofNat_add_neg1 (by omega)
  have hnz : (BitVec.ofNat 64 n != 0#64) = decide (n ≠ 0) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; exact h0 ht
      rw [decide_eq_true h0, bne_iff_ne]; exact hne
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved itPresPow s _, SymState.memEq_of_nil itMemNilPow s _⟩
  · by_cases h0 : n = 0
    · subst h0
      rw [if_pos rfl]
      simp only [t, SymState.toState_pc, itSymPow.res, E.eval, CmpOp.eval, BinOp.eval, hx12_dec, hnz]
      rw [decide_eq_false (by simp), if_neg (by simp)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0xc#64
    · rw [if_neg h0]
      simp only [t, SymState.toState_pc, itSymPow.res, E.eval, CmpOp.eval, BinOp.eval, hx12_dec, hnz]
      rw [decide_eq_true h0, if_pos rfl]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0#64
      simp only [BitVec.add_zero] at hrel; exact hrel
  · simp only [t, SymState.toState_getReg, itSymPow.res, RegFile.get, E.eval, BinOp.eval, hx11, hx30]
  · simp only [t, SymState.toState_getReg, itSymPow.res, RegFile.get, E.eval, BinOp.eval, hx12_dec]

private theorem itPow_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) :
    ∀ n : Nat, ∀ s : MachineState, s.pc = base + BitVec.ofNat 64 (4 * 36) →
    n + 1 < 2 ^ 64 → ∀ v w : Word,
    s.getReg .x11 = v → s.getReg .x12 = BitVec.ofNat 64 (n + 1) → s.getReg .x30 = w →
    ∃ t : MachineState,
      Steps image s (3 * (n + 1)) (6 * (n + 1)) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 39) ∧
      t.getReg .x11 = v * w ^ (n + 1) ∧
      t.getReg .x12 = 0#64 ∧
      RegsPreserved [.x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro s hpc hn v w hx11 hx12 hx30
    obtain ⟨t, hst, htp, htx11, htx12, htr, htm⟩ := itPow_step hcode s hpc 0 hn v w hx11 hx12 hx30
    rw [if_pos rfl] at htp
    refine ⟨t, hst, htp, ?_, htx12, htr, htm⟩
    rw [htx11, pow_one]
  | succ m ih =>
    intro s hpc hn v w hx11 hx12 hx30
    obtain ⟨s1, hst1, hp1, h1x11, h1x12, h1r, h1m⟩ := itPow_step hcode s hpc (m + 1) hn v w hx11 hx12 hx30
    rw [if_neg (Nat.succ_ne_zero m)] at hp1
    have h1x30 : s1.getReg .x30 = w := by rw [h1r .x30 (by decide), hx30]
    obtain ⟨t, hst2, htp, htx11, htx12, htr, htm⟩ := ih s1 hp1 (by omega) (v * w) w h1x11 h1x12 h1x30
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htp, ?_, htx12,
      h1r.trans htr (by decide) (by decide), fun a => (htm a).trans (h1m a)⟩
    rw [htx11, mul_assoc, ← pow_succ']

/-! ### Per-layer `HT_PARAMS` loop step -/

private theorem itTail_step {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (l : Nat) (hl : l < 4)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 39))
    (hx5 : s.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 l)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (htHeight l))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (htL l))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (htW l))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (htV l))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (htW1 l))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (htN l))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase l))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase l))
    (hmul_lo : BitVec.ofNat 64 474 * BitVec.ofNat 64 (htW1 l) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l))
    (hmul_hi : rv64_mulhu 474#64 (BitVec.ofNat 64 (htW1 l)) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64))
    (hob_next : l + 1 < 4 → (14 + htOthBase l) + htL l - 1 = 14 + htOthBase (l + 1))
    (hab_next : l + 1 < 4 → (139 + htAuthBase l) + htHeight l = 139 + htAuthBase (l + 1)) :
    ∃ t : MachineState,
      Steps image s 22 28 t ∧
      t.pc = (if l + 1 < 4 then base + BitVec.ofNat 64 (4 * 14) else base + BitVec.ofNat 64 (4 * 61)) ∧
      (l + 1 < 4 →
        t.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * (l + 1)) ∧
        t.getReg .x6 = BitVec.ofNat 64 (l + 1) ∧
        t.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase (l + 1)) ∧
        t.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase (l + 1))) ∧
      (let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
       t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
       t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
       t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
       t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
       t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
       t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
       t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
       t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
       t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
       t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
       t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
       t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)) ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside [(0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1))] s t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) itBlkTail := CodeAt.sub hcode 39 22 (by decide)
  have hobl : itSymTail.res.obligs s := by
    simp only [Result.obligs, itSymTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl_cases with rfl | rfl | rfl | rfl <;> decide
  have hst := symRun_reloc itSymTail itIndepTail hsub s hpc hobl
  set t := itSymTail.res.st.toState s (itSymTail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 39) - 0x1000#64))
  have hslt : BitVec.slt (BitVec.ofNat 64 (l + 1)) 4#64 = decide (l + 1 < 4) := by
    rw [BitVec.slt]
    have h1 : (BitVec.ofNat 64 (l + 1)).toInt = l + 1 := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have h2 : (4#64 : Word).toInt = 4 := rfl
    rw [h1, h2]; simp [decide_eq_decide]; omega
  have hx6_add : s.getReg .x6 + 1#64 = BitVec.ofNat 64 (l + 1) := by
    rw [hx6, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hmem_out : MemEqOutside [(0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1))] s t := by
    intro a ha
    have h1 := ha (0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1)) (by simp)
    simp only [t, SymState.toState_getMem, itSymTail.res, memEval, Addr.eval, E.eval]
    have hne : ∀ (off : Word), off.toNat ≤ 104 → a ≠ s.getReg .x5 + off := fun off hoff h => by
      have htn := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, hx5, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
        BitVec.toNat_ofNat] at htn
      simp at h1; omega
    simp only [hne 0x68#64 (by decide), hne 0x50#64 (by decide), hne 0x48#64 (by decide),
      hne 0x40#64 (by decide), hne 0x38#64 (by decide), hne 0x30#64 (by decide),
      hne 0x28#64 (by decide), hne 0x20#64 (by decide), hne 0x18#64 (by decide),
      hne 0x10#64 (by decide), hne 0x08#64 (by decide), hne 0#64 (by decide), ↓reduceIte]
  have hmem_vals :
      let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
      t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
      t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
      t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
      t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
      t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
      t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
      t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
      t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
      t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
      t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
      t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
      t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l) := by
    have hw01 : htW0 l = htW1 l := by
      have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> rfl
    have hadd_cancel : ∀ (b o1 o2 : Word), (b + o1 = b + o2) ↔ (o1 = o2) :=
      fun _ _ _ => ⟨add_left_cancel, fun h => h ▸ rfl⟩
    have hadd_zero_l : ∀ (b o : Word), (b = b + o) ↔ (0#64 = o) :=
      fun b o => by simpa only [BitVec.add_zero] using hadd_cancel b 0#64 o
    simp only [t, SymState.toState_getMem, itSymTail.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx5, hx28, hx29, hx30, hx31, hx10, hx11, hx13, hx14, hx15,
      hadd_cancel, hadd_zero_l, hmul_lo, hmul_hi, hw01]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat first | exact rfl | rw [if_pos rfl] | (rw [if_neg]; swap; decide)
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_, hmem_vals, SymState.regsPreserved itPresTail s _, hmem_out⟩
  · by_cases hnext : l + 1 < 4
    · rw [if_pos hnext]
      simp only [t, SymState.toState_pc, itSymTail.res, E.eval, CmpOp.eval, BinOp.eval, hx6_add, hslt,
        hnext, decide_true, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 39)) 0xffffffffffffff9c#64
      rwa [show BitVec.ofNat 64 (4 * 39) + 0xffffffffffffff9c#64 = BitVec.ofNat 64 (4 * 14) by decide] at hrel
    · rw [if_neg hnext]
      simp only [t, SymState.toState_pc, itSymTail.res, E.eval, CmpOp.eval, BinOp.eval, hx6_add, hslt,
        hnext, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 39)) 0x58#64
      rwa [show BitVec.ofNat 64 (4 * 39) + 0x58#64 = BitVec.ofNat 64 (4 * 61) by decide] at hrel
  · intro hnext
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [t, SymState.toState_getReg, itSymTail.res, RegFile.get, E.eval, BinOp.eval, hx5,
        add_assoc]
      rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add,
        show 128 * l + 128 = 128 * (l + 1) by omega]
    · simp only [t, SymState.toState_getReg, itSymTail.res, RegFile.get, E.eval, BinOp.eval, hx6_add]
    · simp only [t, SymState.toState_getReg, itSymTail.res, RegFile.get, E.eval, BinOp.eval, hx14, hx29]
      have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases hl' with rfl | rfl | rfl <;> decide
    · simp only [t, SymState.toState_getReg, itSymTail.res, RegFile.get, E.eval, BinOp.eval, hx15, hx28,
        ← hab_next hnext, bv_ofNat_add]

private theorem itLayer_l01 {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (l : Nat) (hl : l < 2)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 14))
    (hx5 : s.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 l)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase l))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase l)) :
    ∃ t : MachineState,
      Steps image s 66 102 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * (l + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (l + 1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase (l + 1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase (l + 1)) ∧
      (let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
       t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
       t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
       t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
       t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
       t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
       t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
       t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
       t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
       t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
       t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
       t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
       t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)) ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside [(0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1))] s t := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) itBlkA := CodeAt.sub hcode 14 3 (by decide)
  have eA := symRun_reloc itSymA itIndepA hsubA s hpc trivial
  set s2 := itSymA.res.st.toState s (itSymA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hslt16 : BitVec.slt (BitVec.ofNat 64 l) 2#64 = true := by
    rw [BitVec.slt]
    have ha : (BitVec.ofNat 64 l).toInt = l := by rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have hb : (2#64 : Word).toInt = 2 := rfl
    rw [ha, hb]; simp; omega
  have p2 : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [s2, SymState.toState_pc, itSymA.res, E.eval, CmpOp.eval, hx6, hslt16, Bool.true_eq_false, ↓reduceIte]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0xc#64
    rwa [show BitVec.ofNat 64 (4 * 14) + 0xc#64 = BitVec.ofNat 64 (4 * 17) by decide] at hrel
  have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 l := by
    rw [SymState.regsPreserved itPresA s _ .x6 (by decide), hx6]
  have h2x28 : s2.getReg .x28 = 9#64 := by simp [s2, itSymA.res, RegFile.get, E.eval]
  have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) itBlkB0 := CodeAt.sub hcode 17 6 (by decide)
  have eB0 := symRun_reloc itSymB0 itIndepB0 hsubB0 s2 p2 trivial
  set s4 := itSymB0.res.st.toState s2 (itSymB0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have p4 : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [s4, SymState.toState_pc, itSymB0.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x34#64
    rwa [show BitVec.ofNat 64 (4 * 17) + 0x34#64 = BitVec.ofNat 64 (4 * 30) by decide] at hrel
  have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) itBlkN01 := CodeAt.sub hcode 30 3 (by decide)
  have eN := symRun_reloc itSymN01 itIndepN01 hsubN s4 p4 trivial
  set s6 := itSymN01.res.st.toState s4 (itSymN01.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have p6 : s6.pc = base + BitVec.ofNat 64 (4 * 34) := by
    simp only [s6, SymState.toState_pc, itSymN01.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0x10#64
    rwa [show BitVec.ofNat 64 (4 * 30) + 0x10#64 = BitVec.ofNat 64 (4 * 34) by decide] at hrel
  have hsubPI : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) itBlkPowInit := CodeAt.sub hcode 34 2 (by decide)
  have ePI := symRun_reloc itSymPowInit itIndepPowInit hsubPI s6 p6 trivial
  set s7 := itSymPowInit.res.st.toState s6 (itSymPowInit.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
  have p7 : s7.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s7, SymState.toState_pc, itSymPowInit.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 34)) 8#64
    rwa [show BitVec.ofNat 64 (4 * 34) + 8#64 = BitVec.ofNat 64 (4 * 36) by decide] at hrel
  have hr_pre7 : RegsPreserved initTablesClob s s7 :=
    ((((SymState.regsPreserved itPresA s _).mono (by decide)).trans
      ((SymState.regsPreserved itPresB0 s2 _).mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      ((SymState.regsPreserved itPresN01 s4 _).mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      ((SymState.regsPreserved itPresPowInit s6 _).mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm_pre7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil itMemNilPowInit s6 _ a, SymState.memEq_of_nil itMemNilN01 s4 _ a,
      SymState.memEq_of_nil itMemNilB0 s2 _ a, SymState.memEq_of_nil itMemNilA s _ a]
  have h7x5 : s7.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x5 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x5 (by decide),
      SymState.regsPreserved itPresB0 s2 _ .x5 (by decide),
      SymState.regsPreserved itPresA s _ .x5 (by decide), hx5]
  have h7x6 : s7.getReg .x6 = BitVec.ofNat 64 l := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x6 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x6 (by decide),
      SymState.regsPreserved itPresB0 s2 _ .x6 (by decide), h2x6]
  have h7x28 : s7.getReg .x28 = 9#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x28 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x28 (by decide),
      SymState.regsPreserved itPresB0 s2 _ .x28 (by decide), h2x28]
  have h7x29 : s7.getReg .x29 = 20#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x29 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x29 (by decide)]
    simp [s4, itSymB0.res, RegFile.get, E.eval]
  have h7x30 : s7.getReg .x30 = 65#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x30 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x30 (by decide)]
    simp [s4, itSymB0.res, RegFile.get, E.eval]
  have h7x31 : s7.getReg .x31 = 521#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x31 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x31 (by decide)]
    simp [s4, itSymB0.res, RegFile.get, E.eval]
  have h7x10 : s7.getReg .x10 = 0x126f57#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x10 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x10 (by decide)]
    simp [s4, itSymB0.res, RegFile.get, E.eval]
  have h7x13 : s7.getReg .x13 = 512#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x13 (by decide)]
    have h4x28 : s4.getReg .x28 = 9#64 := by
      rw [SymState.regsPreserved itPresB0 s2 _ .x28 (by decide), h2x28]
    simp [s6, itSymN01.res, RegFile.get, E.eval, BinOp.eval, h4x28]
  have h7x14 : s7.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x14 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x14 (by decide),
      SymState.regsPreserved itPresB0 s2 _ .x14 (by decide),
      SymState.regsPreserved itPresA s _ .x14 (by decide), hx14]
  have h7x15 : s7.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x15 (by decide),
      SymState.regsPreserved itPresN01 s4 _ .x15 (by decide),
      SymState.regsPreserved itPresB0 s2 _ .x15 (by decide),
      SymState.regsPreserved itPresA s _ .x15 (by decide), hx15]
  have h7x11 : s7.getReg .x11 = 1#64 := by simp [s7, itSymPowInit.res, RegFile.get, E.eval]
  have h7x12 : s7.getReg .x12 = BitVec.ofNat 64 (9 + 1) := by
    have h6x29 : s6.getReg .x29 = 20#64 := by
      rw [SymState.regsPreserved itPresN01 s4 _ .x29 (by decide)]
      simp [s4, itSymB0.res, RegFile.get, E.eval]
    simp [s7, itSymPowInit.res, RegFile.get, E.eval, BinOp.eval, h6x29]
  obtain ⟨s8, ePow, p8, h8x11, _, h8r, h8m⟩ :=
    itPow_spec hcode 9 s7 p7 (by decide) 1#64 65#64 h7x11 h7x12 h7x30
  have hl_cases : l = 0 ∨ l = 1 := by omega
  have hpow_val : (1#64 * (65#64 : Word) ^ (9 + 1)) = BitVec.ofNat 64 (htW1 l) := by
    rcases hl_cases with rfl | rfl <;> decide
  have hh_eq : 9#64 = BitVec.ofNat 64 (htHeight l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hL_eq : 20#64 = BitVec.ofNat 64 (htL l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hw_eq : 65#64 = BitVec.ofNat 64 (htW l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hV_eq : 521#64 = BitVec.ofNat 64 (htV l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hc_eq : 0x126f57#64 = BitVec.ofNat 64 (htMaxCtr l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hN_eq : 512#64 = BitVec.ofNat 64 (htN l) := by rcases hl_cases with rfl | rfl <;> rfl
  have hmul_lo : BitVec.ofNat 64 474 * BitVec.ofNat 64 (htW1 l) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) := by
    rcases hl_cases with rfl | rfl <;> decide
  have hmul_hi : rv64_mulhu 474#64 (BitVec.ofNat 64 (htW1 l)) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) := by
    rcases hl_cases with rfl | rfl <;> decide
  obtain ⟨t, eTail, p9, hregs_next, hvals, htr, htm⟩ :=
    itTail_step hcode l (by omega) s8 p8
      (by rw [h8r .x5 (by decide), h7x5]) (by rw [h8r .x6 (by decide), h7x6])
      (by rw [h8r .x28 (by decide), h7x28, hh_eq]) (by rw [h8r .x29 (by decide), h7x29, hL_eq])
      (by rw [h8r .x30 (by decide), h7x30, hw_eq]) (by rw [h8r .x31 (by decide), h7x31, hV_eq])
      (by rw [h8r .x10 (by decide), h7x10, hc_eq]) (by rw [h8x11, hpow_val])
      (by rw [h8r .x13 (by decide), h7x13, hN_eq]) (by rw [h8r .x14 (by decide), h7x14])
      (by rw [h8r .x15 (by decide), h7x15])
      hmul_lo hmul_hi (fun _ => by rcases hl_cases with rfl | rfl <;> rfl)
      (fun _ => by rcases hl_cases with rfl | rfl <;> rfl)
  rw [if_pos (by omega)] at p9
  obtain ⟨t5, t6, t14, t15⟩ := hregs_next (by omega)
  refine ⟨t, Steps.of_eq (((eA.trans eB0).trans (eN.trans ePI)).trans (ePow.trans eTail))
    (by simp only [itSymA.res, itSymB0.res, itSymN01.res, itSymPowInit.res])
    (by simp only [itSymA.res, itSymB0.res, itSymN01.res, itSymPowInit.res]),
    p9, t5, t6, t14, t15, hvals, ?_, ?_⟩
  · exact (hr_pre7.trans (h8r.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      htr (fun _ h => h) (fun _ h => h)
  · intro a ha; rw [htm a ha, h8m a, hm_pre7 a]

private theorem itLayer_l23 {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (l : Nat) (hl : l = 2 ∨ l = 3)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 14))
    (hx5 : s.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 l)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase l))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase l)) :
    ∃ t : MachineState,
      Steps image s (if l = 2 then 70 else 67) (if l = 2 then 109 else 106) t ∧
      t.pc = (if l + 1 < 4 then base + BitVec.ofNat 64 (4 * 14) else base + BitVec.ofNat 64 (4 * 61)) ∧
      (l + 1 < 4 →
        t.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * (l + 1)) ∧
        t.getReg .x6 = BitVec.ofNat 64 (l + 1) ∧
        t.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase (l + 1)) ∧
        t.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase (l + 1))) ∧
      (let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
       t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
       t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
       t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
       t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
       t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
       t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
       t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
       t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
       t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
       t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
       t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
       t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)) ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside [(0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1))] s t := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) itBlkA := CodeAt.sub hcode 14 3 (by decide)
  have eA := symRun_reloc itSymA itIndepA hsubA s hpc trivial
  set s2 := itSymA.res.st.toState s (itSymA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hslt16 : BitVec.slt (BitVec.ofNat 64 l) 2#64 = false := by
    rw [BitVec.slt]
    have ha : (BitVec.ofNat 64 l).toInt = l := by rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have hb : (2#64 : Word).toInt = 2 := rfl
    rw [ha, hb]; simp; omega
  have p2 : s2.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s2, SymState.toState_pc, itSymA.res, E.eval, CmpOp.eval, hx6, hslt16, ↓reduceIte]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x24#64
    rwa [show BitVec.ofNat 64 (4 * 14) + 0x24#64 = BitVec.ofNat 64 (4 * 23) by decide] at hrel
  have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 l := by
    rw [SymState.regsPreserved itPresA s _ .x6 (by decide), hx6]
  have h2x28 : s2.getReg .x28 = 9#64 := by simp [s2, itSymA.res, RegFile.get, E.eval]
  have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) itBlkB1 := CodeAt.sub hcode 23 6 (by decide)
  have eB1 := symRun_reloc itSymB1 itIndepB1 hsubB1 s2 p2 trivial
  set s4 := itSymB1.res.st.toState s2 (itSymB1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have h4x6 : s4.getReg .x6 = BitVec.ofNat 64 l := by
    rw [SymState.regsPreserved itPresB1 s2 _ .x6 (by decide), h2x6]
  have p4 : s4.pc = (if l = 2 then base + BitVec.ofNat 64 (4 * 29) else base + BitVec.ofNat 64 (4 * 33)) := by
    have hne : (BitVec.ofNat 64 l != 2#64) = decide (l ≠ 2) := by
      rcases hl with rfl | rfl <;> decide
    rcases hl with rfl | rfl
    · simp only [s4, SymState.toState_pc, itSymB1.res, E.eval, CmpOp.eval, h2x6, hne]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0x18#64
      rwa [show BitVec.ofNat 64 (4 * 23) + 0x18#64 = BitVec.ofNat 64 (4 * 29) by decide] at hrel
    · simp only [s4, SymState.toState_pc, itSymB1.res, E.eval, CmpOp.eval, h2x6, hne]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0x28#64
      rwa [show BitVec.ofNat 64 (4 * 23) + 0x28#64 = BitVec.ofNat 64 (4 * 33) by decide] at hrel
  have hmid : ∃ s6 : MachineState,
      Steps image s4 (if l = 2 then 4 else 1) (if l = 2 then 4 else 1) s6 ∧
      s6.pc = base + BitVec.ofNat 64 (4 * 34) ∧
      s6.getReg .x28 = BitVec.ofNat 64 (htHeight l) ∧
      s6.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x13, .x28] s4 s6 ∧
      (∀ a, s6.getMem a = s4.getMem a) := by
    rcases hl with rfl | rfl
    · rw [if_pos rfl] at p4
      have hsubN2 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) itBlkN2 := CodeAt.sub hcode 29 4 (by decide)
      have eN2 := symRun_reloc itSymN2 itIndepN2 hsubN2 s4 p4 trivial
      set s6 := itSymN2.res.st.toState s4 (itSymN2.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
      have p6 : s6.pc = base + BitVec.ofNat 64 (4 * 34) := by
        simp only [s6, SymState.toState_pc, itSymN2.res, E.eval]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 0x14#64
        rwa [show BitVec.ofNat 64 (4 * 29) + 0x14#64 = BitVec.ofNat 64 (4 * 34) by decide] at hrel
      refine ⟨s6, eN2, p6, ?_, ?_, SymState.regsPreserved itPresN2 s4 _, SymState.memEq_of_nil itMemNilN2 s4 _⟩
      · simp [s6, itSymN2.res, RegFile.get, E.eval, htHeight]
      · simp [s6, itSymN2.res, RegFile.get, E.eval, BinOp.eval, htN]
    · rw [if_neg (by decide)] at p4
      have hsubL3 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) itBlkL3 := CodeAt.sub hcode 33 1 (by decide)
      have eL3 := symRun_reloc itSymL3 itIndepL3 hsubL3 s4 p4 trivial
      set s6 := itSymL3.res.st.toState s4 (itSymL3.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
      have p6 : s6.pc = base + BitVec.ofNat 64 (4 * 34) := by
        simp only [s6, SymState.toState_pc, itSymL3.res, E.eval]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 33) + 4#64 = BitVec.ofNat 64 (4 * 34) by decide] at hrel
      refine ⟨s6, eL3, p6, ?_, ?_, (SymState.regsPreserved itPresL3 s4 _).mono (by decide),
        SymState.memEq_of_nil itMemNilL3 s4 _⟩
      · rw [SymState.regsPreserved itPresL3 s4 _ .x28 (by decide),
          SymState.regsPreserved itPresB1 s2 _ .x28 (by decide), h2x28]; rfl
      · simp [s6, itSymL3.res, RegFile.get, E.eval, htN]
  obtain ⟨s6, eMid, p6, h6x28, h6x13, h6r, h6m⟩ := hmid
  have hsubPI : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) itBlkPowInit := CodeAt.sub hcode 34 2 (by decide)
  have ePI := symRun_reloc itSymPowInit itIndepPowInit hsubPI s6 p6 trivial
  set s7 := itSymPowInit.res.st.toState s6 (itSymPowInit.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
  have p7 : s7.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s7, SymState.toState_pc, itSymPowInit.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 34)) 8#64
    rwa [show BitVec.ofNat 64 (4 * 34) + 8#64 = BitVec.ofNat 64 (4 * 36) by decide] at hrel
  have hr_pre7 : RegsPreserved initTablesClob s s7 :=
    ((((SymState.regsPreserved itPresA s _).mono (by decide)).trans
      ((SymState.regsPreserved itPresB1 s2 _).mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (h6r.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      ((SymState.regsPreserved itPresPowInit s6 _).mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm_pre7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil itMemNilPowInit s6 _ a, h6m a,
      SymState.memEq_of_nil itMemNilB1 s2 _ a, SymState.memEq_of_nil itMemNilA s _ a]
  have h7x5 : s7.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x5 (by decide), h6r .x5 (by decide),
      SymState.regsPreserved itPresB1 s2 _ .x5 (by decide),
      SymState.regsPreserved itPresA s _ .x5 (by decide), hx5]
  have h7x6 : s7.getReg .x6 = BitVec.ofNat 64 l := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x6 (by decide), h6r .x6 (by decide), h4x6]
  have h7x28 : s7.getReg .x28 = BitVec.ofNat 64 (htHeight l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x28 (by decide), h6x28]
  have h7x29 : s7.getReg .x29 = 22#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x29 (by decide), h6r .x29 (by decide)]
    simp [s4, itSymB1.res, RegFile.get, E.eval]
  have h7x30 : s7.getReg .x30 = 43#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x30 (by decide), h6r .x30 (by decide)]
    simp [s4, itSymB1.res, RegFile.get, E.eval]
  have h7x31 : s7.getReg .x31 = 402#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x31 (by decide), h6r .x31 (by decide)]
    simp [s4, itSymB1.res, RegFile.get, E.eval]
  have h7x10 : s7.getReg .x10 = 0x115871#64 := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x10 (by decide), h6r .x10 (by decide)]
    simp [s4, itSymB1.res, RegFile.get, E.eval]
  have h7x13 : s7.getReg .x13 = BitVec.ofNat 64 (htN l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x13 (by decide), h6x13]
  have h7x14 : s7.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x14 (by decide), h6r .x14 (by decide),
      SymState.regsPreserved itPresB1 s2 _ .x14 (by decide),
      SymState.regsPreserved itPresA s _ .x14 (by decide), hx14]
  have h7x15 : s7.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase l) := by
    rw [SymState.regsPreserved itPresPowInit s6 _ .x15 (by decide), h6r .x15 (by decide),
      SymState.regsPreserved itPresB1 s2 _ .x15 (by decide),
      SymState.regsPreserved itPresA s _ .x15 (by decide), hx15]
  have h7x11 : s7.getReg .x11 = 1#64 := by simp [s7, itSymPowInit.res, RegFile.get, E.eval]
  have h7x12 : s7.getReg .x12 = BitVec.ofNat 64 (10 + 1) := by
    have h6x29 : s6.getReg .x29 = 22#64 := by
      rw [h6r .x29 (by decide)]; simp [s4, itSymB1.res, RegFile.get, E.eval]
    simp [s7, itSymPowInit.res, RegFile.get, E.eval, BinOp.eval, h6x29]
  obtain ⟨s8, ePow, p8, h8x11, _, h8r, h8m⟩ :=
    itPow_spec hcode 10 s7 p7 (by decide) 1#64 43#64 h7x11 h7x12 h7x30
  have hpow_val : (1#64 * (43#64 : Word) ^ (10 + 1)) = BitVec.ofNat 64 (htW1 l) := by
    rcases hl with rfl | rfl <;> decide
  have hL_eq : 22#64 = BitVec.ofNat 64 (htL l) := by rcases hl with rfl | rfl <;> rfl
  have hw_eq : 43#64 = BitVec.ofNat 64 (htW l) := by rcases hl with rfl | rfl <;> rfl
  have hV_eq : 402#64 = BitVec.ofNat 64 (htV l) := by rcases hl with rfl | rfl <;> rfl
  have hc_eq : 0x115871#64 = BitVec.ofNat 64 (htMaxCtr l) := by rcases hl with rfl | rfl <;> rfl
  have hmul_lo : BitVec.ofNat 64 474 * BitVec.ofNat 64 (htW1 l) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) := by
    rcases hl with rfl | rfl <;> decide
  have hmul_hi : rv64_mulhu 474#64 (BitVec.ofNat 64 (htW1 l)) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) := by
    rcases hl with rfl | rfl <;> decide
  obtain ⟨t, eTail, p9, hregs_next, hvals, htr, htm⟩ :=
    itTail_step hcode l (by omega) s8 p8
      (by rw [h8r .x5 (by decide), h7x5]) (by rw [h8r .x6 (by decide), h7x6])
      (by rw [h8r .x28 (by decide), h7x28]) (by rw [h8r .x29 (by decide), h7x29, hL_eq])
      (by rw [h8r .x30 (by decide), h7x30, hw_eq]) (by rw [h8r .x31 (by decide), h7x31, hV_eq])
      (by rw [h8r .x10 (by decide), h7x10, hc_eq]) (by rw [h8x11, hpow_val])
      (by rw [h8r .x13 (by decide), h7x13]) (by rw [h8r .x14 (by decide), h7x14])
      (by rw [h8r .x15 (by decide), h7x15])
      hmul_lo hmul_hi (fun h => by rcases hl with rfl | rfl <;> [rfl; omega])
      (fun h => by rcases hl with rfl | rfl <;> [rfl; omega])
  refine ⟨t, Steps.of_eq (((eA.trans eB1).trans (eMid.trans ePI)).trans (ePow.trans eTail))
    (by simp only [itSymA.res, itSymB1.res, itSymPowInit.res]; rcases hl with rfl | rfl <;> rfl)
    (by simp only [itSymA.res, itSymB1.res, itSymPowInit.res]; rcases hl with rfl | rfl <;> rfl),
    p9, hregs_next, hvals, ?_, ?_⟩
  · exact (hr_pre7.trans (h8r.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      htr (fun _ h => h) (fun _ h => h)
  · intro a ha; rw [htm a ha, h8m a, hm_pre7 a]

theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 284 434 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubPre : CodeAt image base itBlkPre := by
    simpa [itBlkPre] using CodeAt.sub hcode 0 14 (by decide)
  have hstPre := symRun_reloc itSymPre itIndepPre hsubPre s hpc (itOblPre s)
  set s0 := itSymPre.res.st.toState s (itSymPre.res.pc.eval s + (base - 0x1000#64))
  have hp0 : s0.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [s0, SymState.toState_pc, itSymPre.res, E.eval]; exact bv_reloc_pc0 base 56#64
  have h0x5 : s0.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) := by
    simp [s0, itSymPre.res, RegFile.get, E.eval, ADDR_HT_PARAMS]
  have h0x6 : s0.getReg .x6 = BitVec.ofNat 64 0 := by
    simp [s0, itSymPre.res, RegFile.get, E.eval]
  have h0x14 : s0.getReg .x14 = BitVec.ofNat 64 (14 + htOthBase 0) := by
    simp [s0, itSymPre.res, RegFile.get, E.eval, htOthBase]
  have h0x15 : s0.getReg .x15 = BitVec.ofNat 64 (139 + htAuthBase 0) := by
    simp [s0, itSymPre.res, RegFile.get, E.eval, htAuthBase]
  have hccap0 : CCapTableAt s0 := itCCapPre s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a ha =>
    itOutPre s _ a (fun r hr => by simp at hr; subst hr; exact ha (0x1320, 0x1328) (by simp [initTablesMem]))
  -- 4 layers
  obtain ⟨s1, eL0, p1, h1x5, h1x6, h1x14, h1x15, hv0, hrL0, hmL0⟩ :=
    itLayer_l01 hcode 0 (by decide) s0 hp0 h0x5 h0x6 h0x14 h0x15
  obtain ⟨s2, eL1, p2, h2x5, h2x6, h2x14, h2x15, hv1, hrL1, hmL1⟩ :=
    itLayer_l01 hcode 1 (by decide) s1 p1 h1x5 h1x6 h1x14 h1x15
  obtain ⟨s3, eL2, p3, hnext2, hv2, hrL2, hmL2⟩ :=
    itLayer_l23 hcode 2 (Or.inl rfl) s2 p2 h2x5 h2x6 h2x14 h2x15
  simp only [show 2 + 1 < 4 by decide, ↓reduceIte] at eL2 p3
  obtain ⟨h3x5, h3x6, h3x14, h3x15⟩ := hnext2 (by decide)
  obtain ⟨s4, eL3, p4, _, hv3, hrL3, hmL3⟩ :=
    itLayer_l23 hcode 3 (Or.inr rfl) s3 p3 h3x5 h3x6 h3x14 h3x15
  simp only [show ¬((3 : Nat) = 2) by decide, show ¬(3 + 1 < 4) by decide, ↓reduceIte] at eL3 p4
  have hw61 : initTablesCode[61]? = some 0x00008067#32 := rfl
  have hstRet := Steps.of_ret hcode 61 hw61 s4 p4
  set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  have hr_all : RegsPreserved initTablesClob s t :=
    ((((((SymState.regsPreserved itPresPre s _).mono (by decide)).trans hrL0 (fun _ h => h) (fun _ h => h)).trans
      hrL1 (fun _ h => h) (fun _ h => h)).trans hrL2 (fun _ h => h) (fun _ h => h)).trans
      hrL3 (fun _ h => h) (fun _ h => h)).trans
      ((setPC_regsPreserved [] _ _).mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm_lift : ∀ l, l < 4 → ∀ {u v : MachineState},
      MemEqOutside [(0x2c00 + 128 * l, 0x2c00 + 128 * (l + 1))] u v → MemEqOutside initTablesMem u v :=
    fun l hl u v h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      have ha2 := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
      omega)
  have hm_all : MemEqOutside initTablesMem s t :=
    ((((hm0.trans (hm_lift 0 (by decide) hmL0)).trans (hm_lift 1 (by decide) hmL1)).trans
      (hm_lift 2 (by decide) hmL2)).trans (hm_lift 3 (by decide) hmL3)).trans
      (setPC_memEqOutside initTablesMem s4 _)
  have hpreserve : ∀ (lo hi : Nat) (u v : MachineState), MemEqOutside [(lo, hi)] u v →
      ∀ (a : Word), (a.toNat < lo ∨ hi ≤ a.toNat) → v.getMem a = u.getMem a :=
    fun lo hi u v h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩; exact ha)
  refine ⟨t, Steps.of_eq ((((hstPre.trans eL0).trans eL1).trans eL2).trans (eL3.trans hstRet))
    (by simp [itSymPre.res]) (by simp [itSymPre.res]),
    ?_, ?_, ?_, hr_all, hm_all⟩
  · change s4.getReg .x1 &&& ~~~1#64 = _
    have hx1_s4 : s4.getReg .x1 = s.getReg .x1 :=
      (hrL3 .x1 (by decide)).trans ((hrL2 .x1 (by decide)).trans
        ((hrL1 .x1 (by decide)).trans ((hrL0 .x1 (by decide)).trans
          (SymState.regsPreserved itPresPre s _ .x1 (by decide)))))
    rw [hx1_s4]
  · intro j hj
    have hnat : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat < 0x2c00 := by
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold MachineState.getByte
    rw [show t.getMem _ = s4.getMem _ from MachineState.getMem_setPC,
      hpreserve _ _ s3 s4 hmL3 _ (Or.inl (by omega)),
      hpreserve _ _ s2 s3 hmL2 _ (Or.inl (by omega)),
      hpreserve _ _ s1 s2 hmL1 _ (Or.inl (by omega)),
      hpreserve _ _ s0 s1 hmL0 _ (Or.inl (by omega))]
    exact hccap0 j hj
  · intro l hl
    have hkeep_slot : ∀ s_hi s_lo lo hi, MemEqOutside [(lo, hi)] s_lo s_hi →
        ∀ k, k ≤ 104 → 0x2c00 + 128 * l + k < lo ∨ hi ≤ 0x2c00 + 128 * l →
        s_hi.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
        s_lo.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := by
      intro s_hi s_lo lo hi hmem k hk hdisj
      apply hpreserve lo hi s_lo s_hi hmem
      rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl_cases with rfl | rfl | rfl | rfl
    · have hk : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) =
          s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) := fun k hk => by
        rw [show t.getMem _ = s4.getMem _ from MachineState.getMem_setPC,
          hkeep_slot s4 s3 _ _ hmL3 k hk (Or.inl (by omega)),
          hkeep_slot s3 s2 _ _ hmL2 k hk (Or.inl (by omega)),
          hkeep_slot s2 s1 _ _ hmL1 k hk (Or.inl (by omega))]
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv0
      exact ⟨by simpa using (hk 0 (by decide)).trans v0,
        (hk 8 (by decide)).trans v8, (hk 16 (by decide)).trans v16,
        (hk 24 (by decide)).trans v24, (hk 32 (by decide)).trans v32,
        (hk 40 (by decide)).trans v40, (hk 48 (by decide)).trans v48,
        (hk 56 (by decide)).trans v56, (hk 64 (by decide)).trans v64,
        (hk 72 (by decide)).trans v72, (hk 80 (by decide)).trans v80,
        (hk 104 (by decide)).trans v104⟩
    · have hk : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) =
          s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) := fun k hk => by
        rw [show t.getMem _ = s4.getMem _ from MachineState.getMem_setPC,
          hkeep_slot s4 s3 _ _ hmL3 k hk (Or.inl (by omega)),
          hkeep_slot s3 s2 _ _ hmL2 k hk (Or.inl (by omega))]
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv1
      exact ⟨by simpa using (hk 0 (by decide)).trans v0,
        (hk 8 (by decide)).trans v8, (hk 16 (by decide)).trans v16,
        (hk 24 (by decide)).trans v24, (hk 32 (by decide)).trans v32,
        (hk 40 (by decide)).trans v40, (hk 48 (by decide)).trans v48,
        (hk 56 (by decide)).trans v56, (hk 64 (by decide)).trans v64,
        (hk 72 (by decide)).trans v72, (hk 80 (by decide)).trans v80,
        (hk 104 (by decide)).trans v104⟩
    · have hk : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) =
          s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) := fun k hk => by
        rw [show t.getMem _ = s4.getMem _ from MachineState.getMem_setPC,
          hkeep_slot s4 s3 _ _ hmL3 k hk (Or.inl (by omega))]
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv2
      exact ⟨by simpa using (hk 0 (by decide)).trans v0,
        (hk 8 (by decide)).trans v8, (hk 16 (by decide)).trans v16,
        (hk 24 (by decide)).trans v24, (hk 32 (by decide)).trans v32,
        (hk 40 (by decide)).trans v40, (hk 48 (by decide)).trans v48,
        (hk 56 (by decide)).trans v56, (hk 64 (by decide)).trans v64,
        (hk 72 (by decide)).trans v72, (hk 80 (by decide)).trans v80,
        (hk 104 (by decide)).trans v104⟩
    · simpa only [t, MachineState.getMem_setPC] using hv3


/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
