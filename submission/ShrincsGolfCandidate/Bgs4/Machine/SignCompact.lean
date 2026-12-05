import ShrincsGolfCandidate.Bgs4.Machine.SigCodec
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Signer: the compaction stub after `pack_sig` (`SignCompact.lean`, digest carry, `2,895 B`)

`pack_sig` leaves the internal `2,899`-byte wire at `SIG = 80`. Word `290` (`0x1488`, right after
`call pack_sig`) is patched to `j 0x28f8`; the stub `compactCode` (sign words `1598..1621`) deletes wire bytes
`2340`, `2476`, `2612`, `2763` in place and halts:

```
0x28f8  lui t1,1; addi t1,t1,-1676; addi t0,t1,1; li t2,135; call L   # dst 2420, src 2421
0x290c  addi t0,t0,1; li t2,135; call L                               # skip wire byte 2476
0x2918  addi t0,t0,1; li t2,150; call L                               # skip wire byte 2612
0x2924  addi t0,t0,1; li t2,135; call L                               # skip wire byte 2763
0x2930  li t0,1; li a0,0; ecall                                       # halt (success)
0x293c  L: lbu t3,0(t0); sb t3,0(t1); addi t0,t0,1; addi t1,t1,1; addi t2,t2,-1; bnez t2,L; ret
```

The copy loop is `pack_sig`'s `WBUF → SIG` loop (same six words) plus `ret`. Copying forward with
`dst ≤ src` reads only bytes not yet written, so each segment moves bytes `[src, src + n)` of the state at its
start to `[dst, dst + n)` (`fwd_seg`). `compact_spec`: from `0x1488` the halting `ecall` is reached after exactly
`COMPACT_STEPS = 3,351` steps / `COMPACT_CYCLES = 3,351` cycles with `t0 = 1`, `a0 = 0` and
`readBuffer t 80 PUB_BYTES = PublicWire.compact sig` (no hypothesis on `sig`: the stub moves bytes, it does not
merge them). Only dwords in `[2416, 2984)` change.

All statements are over any image with the three code blocks in place (`CodeAt` hypotheses), so they hold for
the final `signImage` whatever else is placed around it (VAST3: words `1537..1597`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignCompact

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### Code -/

/-- Sign word `290` (`0x1488`, after `call pack_sig`): `j 0x28f8` (was `li t0, 1`). -/
def compactJump : List (BitVec 32) := [0x4700106f#32]

/-- Sign words `1598..1621` (`0x28f8..0x2958`). -/
def compactCode : List (BitVec 32) := [
  0x00001337#32, 0x97430313#32, 0x00130293#32, 0x08700393#32, 0x034000ef#32,
  0x00128293#32, 0x08700393#32, 0x028000ef#32,
  0x00128293#32, 0x09600393#32, 0x01c000ef#32,
  0x00128293#32, 0x08700393#32, 0x010000ef#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32,
  0x0002ce03#32, 0x01c30023#32, 0x00128293#32, 0x00130313#32, 0xfff38393#32, 0xfe0396e3#32,
  0x00008067#32]

theorem compactCode_length : compactCode.length = 24 := rfl

/-- The forward copy loop `L` (`0x293c`, stub words `17..23`). -/
def fwdCode : List (BitVec 32) := (compactCode.drop 17).take 7

shrincs_block cmpJmp := symRun {} compactJump 0x1000#64 4
shrincs_block cmpA := symRun {} ((compactCode.drop 0).take 4) 0x1000#64 8
shrincs_block cmpB := symRun {} ((compactCode.drop 5).take 2) 0x1000#64 6
shrincs_block cmpC := symRun {} ((compactCode.drop 8).take 2) 0x1000#64 6
shrincs_block cmpD := symRun {} ((compactCode.drop 11).take 2) 0x1000#64 6
shrincs_block cmpE := symRun {} ((compactCode.drop 14).take 2) 0x1000#64 6
shrincs_block fwdTail := symRun {} ((fwdCode.drop 2).take 4) 0x1000#64 8

theorem cmpJmpI : allPcIndep compactJump = true := rfl
theorem cmpAI : allPcIndep ((compactCode.drop 0).take 4) = true := rfl
theorem cmpBI : allPcIndep ((compactCode.drop 5).take 2) = true := rfl
theorem cmpCI : allPcIndep ((compactCode.drop 8).take 2) = true := rfl
theorem cmpDI : allPcIndep ((compactCode.drop 11).take 2) = true := rfl
theorem cmpEI : allPcIndep ((compactCode.drop 14).take 2) = true := rfl
theorem fwdTailI : allPcIndep ((fwdCode.drop 2).take 4) = true := rfl

theorem cmpJmpP : regFilePreserved [] cmpJmp.res.st.regs = true := rfl
theorem cmpAP : regFilePreserved [.x5, .x6, .x7] cmpA.res.st.regs = true := rfl
theorem cmpBP : regFilePreserved [.x5, .x7] cmpB.res.st.regs = true := rfl
theorem cmpCP : regFilePreserved [.x5, .x7] cmpC.res.st.regs = true := rfl
theorem cmpDP : regFilePreserved [.x5, .x7] cmpD.res.st.regs = true := rfl
theorem cmpEP : regFilePreserved [.x5, .x10] cmpE.res.st.regs = true := rfl
theorem fwdTailP : regFilePreserved [.x5, .x6, .x7] fwdTail.res.st.regs = true := rfl

theorem cmpJmpM : cmpJmp.res.st.mem = [] := rfl
theorem cmpAM : cmpA.res.st.mem = [] := rfl
theorem cmpBM : cmpB.res.st.mem = [] := rfl
theorem cmpCM : cmpC.res.st.mem = [] := rfl
theorem cmpDM : cmpD.res.st.mem = [] := rfl
theorem cmpEM : cmpE.res.st.mem = [] := rfl
theorem fwdTailM : fwdTail.res.st.mem = [] := rfl

/-! ### Byte helpers -/

theorem trunc8_zext8' (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

theorem ofNat_ne_of_ne {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : i ≠ j) :
    (BitVec.ofNat 64 i : Word) ≠ BitVec.ofNat 64 j := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at this; exact h this

/-! ### The forward copy loop -/

/-- Loop invariant after `k` of `n` bytes, relative to the state `b0` at loop entry. -/
structure FwdInv (b0 : MachineState) (src dst n k : Nat) (u : MachineState) : Prop where
  r5 : u.getReg .x5 = BitVec.ofNat 64 (src + k)
  r6 : u.getReg .x6 = BitVec.ofNat 64 (dst + k)
  r7 : u.getReg .x7 = BitVec.ofNat 64 (n - k)
  cp : ∀ j < k, u.getByte (BitVec.ofNat 64 (dst + j)) = b0.getByte (BitVec.ofNat 64 (src + j))
  bfr : ∀ a : Word, (a.toNat < dst ∨ dst + k ≤ a.toNat) → u.getByte a = b0.getByte a
  dfr : ∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → u.getMem a = b0.getMem a
  regs : RegsPreserved [.x5, .x6, .x7, .x28] b0 u

theorem fwd_iter {img : Image} (hcode : CodeAt img 0x293c#64 fwdCode) (b0 : MachineState)
    (src dst n k : Nat) (hsd : dst ≤ src) (hlo : 2416 ≤ dst) (hhi : src + n ≤ 2984) (hk : k < n)
    (u : MachineState) (hpc : u.pc = 0x293c#64) (hinv : FwdInv b0 src dst n k u) :
    ∃ v, Steps img u 6 6 v ∧ v.pc = (if k + 1 = n then 0x2954#64 else 0x293c#64) ∧
      FwdInv b0 src dst n (k + 1) v := by
  obtain ⟨h5, h6, h7, hcp, hbfr, hdfr, hregs⟩ := hinv
  have hA : (BitVec.ofNat 64 (src + k)).toNat = src + k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (dst + k)).toNat = dst + k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu hcode 0 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u (by rw [hpc]; decide)
    (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (src + k)) = b0.getByte (BitVec.ofNat 64 (src + k)) :=
    hbfr _ (Or.inr (by rw [hA]; omega))
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (dst + k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb hcode 1 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = b0.getByte (BitVec.ofNat 64 (src + k)) := by
    rw [hx28, trunc8_zext8', h5, hsrc]
  have hst3 := symRun_reloc fwdTail fwdTailI (CodeAt.sub hcode 2 4 (by decide)) u2 hpc2 trivial
  set v := fwdTail.res.st.toState u2 (fwdTail.res.pc.eval u2 + (0x293c#64 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
    with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved fwdTailP u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil fwdTailM u2 _
  have hk1bv : BitVec.ofNat 64 (n - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a =
      (u.setByte (BitVec.ofNat 64 (dst + k)) (b0.getByte (BitVec.ofNat 64 (src + k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [hv, SymState.toState_pc, fwdTail.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = n
    · rw [if_pos h0, show n - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (n - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this
        simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, fwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, fwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, fwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro j hj
    rw [getByte_congr hmem]
    by_cases hjk : j = k
    · subst hjk; rw [getByte_setByte_eq]
    · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne_of_ne (by omega) (by omega) (by omega))]
      exact hcp j (by omega)
  · intro a ha
    rw [getByte_congr hmem, getByte_setByte_ne _ _ _ _ (by intro he; rw [he, hB] at ha; omega)]
    exact hbfr a (by omega)
  · intro a ha
    rw [hmem, setByte_frame _ _ _ (lo := 2416) (hi := 2984) (by rw [hB]; omega) (by rw [hB]; omega)
      (by norm_num) (by norm_num) a ha]
    exact hdfr a ha
  · have h01 : RegsPreserved [.x5, .x6, .x7, .x28] b0 u1 := hregs.trans hr1 (by decide) (by decide)
    have h02 : RegsPreserved [.x5, .x6, .x7, .x28] b0 u2 := h01.trans hr2 (by decide) (by decide)
    exact h02.trans hr3 (by decide) (by decide)

theorem fwd_loop {img : Image} (hcode : CodeAt img 0x293c#64 fwdCode) (b0 : MachineState)
    (src dst n : Nat) (hsd : dst ≤ src) (hlo : 2416 ≤ dst) (hhi : src + n ≤ 2984) :
    ∀ m k, k + m = n → 1 ≤ m → ∀ u : MachineState, u.pc = 0x293c#64 → FwdInv b0 src dst n k u →
      ∃ v, Steps img u (6 * m) (6 * m) v ∧ v.pc = 0x2954#64 ∧ FwdInv b0 src dst n n v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := fwd_iter hcode b0 src dst n k hsd hlo hhi (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = n := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- **One forward segment** (loop entry to `ret`, `6 n + 1` steps): bytes `[src, src + n)` of the entry state are
    copied to `[dst, dst + n)`; every other byte, and every dword outside `[2416, 2984)`, is unchanged. -/
theorem fwd_seg {img : Image} (hcode : CodeAt img 0x293c#64 fwdCode) (src dst n : Nat) (hsd : dst ≤ src)
    (hlo : 2416 ≤ dst) (hhi : src + n ≤ 2984) (hn : 1 ≤ n)
    (u : MachineState) (hpc : u.pc = 0x293c#64) (h5 : u.getReg .x5 = BitVec.ofNat 64 src)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 dst) (h7 : u.getReg .x7 = BitVec.ofNat 64 n) :
    ∃ v, Steps img u (6 * n + 1) (6 * n + 1) v ∧ v.pc = u.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x5 = BitVec.ofNat 64 (src + n) ∧ v.getReg .x6 = BitVec.ofNat 64 (dst + n) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] u v ∧
      (∀ j < n, v.getByte (BitVec.ofNat 64 (dst + j)) = u.getByte (BitVec.ofNat 64 (src + j))) ∧
      (∀ a : Word, (a.toNat < dst ∨ dst + n ≤ a.toNat) → v.getByte a = u.getByte a) ∧
      (∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → v.getMem a = u.getMem a) := by
  have hinv0 : FwdInv u src dst n 0 u :=
    ⟨by simpa using h5, by simpa using h6, by simpa using h7, fun j hj => by omega, fun _ _ => rfl,
      fun _ _ => rfl, RegsPreserved.refl _ _⟩
  obtain ⟨v1, hs1, hpc1, hinv⟩ := fwd_loop hcode u src dst n hsd hlo hhi n 0 (by omega) hn u hpc hinv0
  have hret := Steps.of_ret hcode 6 rfl v1 (by rw [hpc1]; decide)
  have hra : v1.getReg .x1 = u.getReg .x1 := hinv.regs .x1 (by decide)
  refine ⟨_, Steps.of_eq (hs1.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v1.getReg .x1 &&& ~~~1#64 = _; rw [hra]
  · rw [MachineState.getReg_setPC]; exact hinv.r5
  · rw [MachineState.getReg_setPC]; exact hinv.r6
  · exact fun r hr => by rw [MachineState.getReg_setPC]; exact hinv.regs r hr
  · intro j hj; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hinv.cp j hj
  · intro a ha; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hinv.bfr a ha
  · intro a ha; rw [MachineState.getMem_setPC]; exact hinv.dfr a ha

/-! ### Placement -/

/-- The two placement facts on any image whose word `290` is the hook and whose words `1598..1621` are the stub
    (on the final `signImage`: `codeAt_of_code rfl rfl`). -/
theorem codeAt_of_code {img : Image} (h290 : (img.code.drop 290).take 1 = compactJump)
    (hstub : (img.code.drop 1598).take 24 = compactCode) :
    CodeAt img 0x1488#64 compactJump ∧ CodeAt img 0x28f8#64 compactCode :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) h290,
    CodeAt.of_take (by decide) (by decide) (by decide) hstub⟩

/-! ### The stub -/

def COMPACT_STEPS : Nat := 3351
def COMPACT_CYCLES : Nat := 3351

theorem codeAt_fwd {img : Image} (hcode : CodeAt img 0x28f8#64 compactCode) :
    CodeAt img 0x293c#64 fwdCode := by
  have h := CodeAt.sub hcode 17 7 (by decide)
  rwa [show (0x28f8#64 + BitVec.ofNat 64 (4 * 17) : Word) = 0x293c#64 by decide] at h

/-- **The jump at word `290` and the compaction stub.** From `0x1488` with the internal wire `sig` in the buffer at
    `SIG = 80`, the halting `ecall` (stub word `16`, `0x2938`) is reached after `COMPACT_STEPS` steps /
    `COMPACT_CYCLES` cycles with `t0 = 1`, `a0 = 0` and the transmitted signature `PublicWire.compact sig` in the
    first `PUB_BYTES` bytes of the buffer. Only dwords in `[2416, 2984)` change. -/
theorem compact_spec {img : Image} (hjmp : CodeAt img 0x1488#64 compactJump)
    (hcode : CodeAt img 0x28f8#64 compactCode)
    (t1 : MachineState) (hpc : t1.pc = 0x1488#64) (sig : Bytes S_BYTES) (hbuf : readBuffer t1 80 S_BYTES = sig) :
    ∃ t, Steps img t1 COMPACT_STEPS COMPACT_CYCLES t ∧ fetch img t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact sig ∧
      (∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → t.getMem a = t1.getMem a) := by
  have hL := codeAt_fwd hcode
  -- the jump
  have hstJ := symRun_reloc cmpJmp cmpJmpI hjmp t1 hpc trivial
  set sJ := cmpJmp.res.st.toState t1 (cmpJmp.res.pc.eval t1 + (0x1488#64 - 0x1000#64)) with hsJ
  have hmJ : ∀ a, sJ.getMem a = t1.getMem a := SymState.memEq_of_nil cmpJmpM t1 _
  have hpcJ : sJ.pc = 0x28f8#64 := by simp only [hsJ, SymState.toState_pc, cmpJmp.res, E.eval]; decide
  -- segment 1: dst 2420, src 2421, 135 bytes
  have hstA := symRun_reloc cmpA cmpAI (CodeAt.sub hcode 0 4 (by decide)) sJ (by rw [hpcJ]; decide) trivial
  set sA := cmpA.res.st.toState sJ (cmpA.res.pc.eval sJ + (0x28f8#64 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
    with hsA
  have hmA : ∀ a, sA.getMem a = sJ.getMem a := SymState.memEq_of_nil cmpAM sJ _
  have hpcA : sA.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 4) := by
    simp only [hsA, SymState.toState_pc, cmpA.res, E.eval]; decide
  have hA5 : sA.getReg .x5 = BitVec.ofNat 64 2421 := by
    simp only [hsA, SymState.toState_getReg, cmpA.res, RegFile.get, E.eval, BinOp.eval]
  have hA6 : sA.getReg .x6 = BitVec.ofNat 64 2420 := by
    simp only [hsA, SymState.toState_getReg, cmpA.res, RegFile.get, E.eval, BinOp.eval]
  have hA7 : sA.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsA, SymState.toState_getReg, cmpA.res, RegFile.get, E.eval, BinOp.eval]
  obtain ⟨sA1, hsA1, hpcA1, hraA1, hrA1, hmA1⟩ :=
    jal_call hcode 4 0x034000ef#32 _ rfl rfl 0x293c#64 (by decide) sA hpcA
  obtain ⟨s1, hs1, hpc1, h15, h16, hr1, hc1, hb1, hd1⟩ := fwd_seg hL 2421 2420 135 (by omega) (by omega)
    (by omega) (by omega) sA1 hpcA1 (by rw [hrA1 .x5 (by decide), hA5]) (by rw [hrA1 .x6 (by decide), hA6])
    (by rw [hrA1 .x7 (by decide), hA7])
  have hpc1' : s1.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 5) := by rw [hpc1, hraA1]; decide
  -- segment 2: dst 2555, src 2557, 135 bytes
  have hstB := symRun_reloc cmpB cmpBI (CodeAt.sub hcode 5 2 (by decide)) s1 hpc1' trivial
  set sB := cmpB.res.st.toState s1 (cmpB.res.pc.eval s1 + (0x28f8#64 + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    with hsB
  have hmB : ∀ a, sB.getMem a = s1.getMem a := SymState.memEq_of_nil cmpBM s1 _
  have hrB : RegsPreserved [.x5, .x7] s1 sB := SymState.regsPreserved cmpBP s1 _
  have hpcB : sB.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 7) := by
    simp only [hsB, SymState.toState_pc, cmpB.res, E.eval]; decide
  have hB5 : sB.getReg .x5 = BitVec.ofNat 64 2557 := by
    simp only [hsB, SymState.toState_getReg, cmpB.res, RegFile.get, E.eval, BinOp.eval, h15]; decide
  have hB7 : sB.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsB, SymState.toState_getReg, cmpB.res, RegFile.get, E.eval, BinOp.eval]
  obtain ⟨sB1, hsB1, hpcB1, hraB1, hrB1, hmB1⟩ :=
    jal_call hcode 7 0x028000ef#32 _ rfl rfl 0x293c#64 (by decide) sB hpcB
  obtain ⟨s2, hs2, hpc2, h25, h26, hr2, hc2, hb2, hd2⟩ := fwd_seg hL 2557 2555 135 (by omega) (by omega)
    (by omega) (by omega) sB1 hpcB1 (by rw [hrB1 .x5 (by decide), hB5])
    (by rw [hrB1 .x6 (by decide), hrB .x6 (by decide), h16])
    (by rw [hrB1 .x7 (by decide), hB7])
  have hpc2' : s2.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 8) := by rw [hpc2, hraB1]; decide
  -- segment 3: dst 2690, src 2693, 150 bytes
  have hstC := symRun_reloc cmpC cmpCI (CodeAt.sub hcode 8 2 (by decide)) s2 hpc2' trivial
  set sC := cmpC.res.st.toState s2 (cmpC.res.pc.eval s2 + (0x28f8#64 + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
    with hsC
  have hmC : ∀ a, sC.getMem a = s2.getMem a := SymState.memEq_of_nil cmpCM s2 _
  have hrC : RegsPreserved [.x5, .x7] s2 sC := SymState.regsPreserved cmpCP s2 _
  have hpcC : sC.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 10) := by
    simp only [hsC, SymState.toState_pc, cmpC.res, E.eval]; decide
  have hC5 : sC.getReg .x5 = BitVec.ofNat 64 2693 := by
    simp only [hsC, SymState.toState_getReg, cmpC.res, RegFile.get, E.eval, BinOp.eval, h25]; decide
  have hC7 : sC.getReg .x7 = BitVec.ofNat 64 150 := by
    simp only [hsC, SymState.toState_getReg, cmpC.res, RegFile.get, E.eval, BinOp.eval]
  obtain ⟨sC1, hsC1, hpcC1, hraC1, hrC1, hmC1⟩ :=
    jal_call hcode 10 0x01c000ef#32 _ rfl rfl 0x293c#64 (by decide) sC hpcC
  obtain ⟨s3, hs3, hpc3, h35, h36, hr3, hc3, hb3, hd3⟩ := fwd_seg hL 2693 2690 150 (by omega) (by omega)
    (by omega) (by omega) sC1 hpcC1 (by rw [hrC1 .x5 (by decide), hC5])
    (by rw [hrC1 .x6 (by decide), hrC .x6 (by decide), h26])
    (by rw [hrC1 .x7 (by decide), hC7])
  have hpc3' : s3.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 11) := by rw [hpc3, hraC1]; decide
  -- segment 4: dst 2840, src 2844, 135 bytes
  have hstD := symRun_reloc cmpD cmpDI (CodeAt.sub hcode 11 2 (by decide)) s3 hpc3' trivial
  set sD := cmpD.res.st.toState s3 (cmpD.res.pc.eval s3 + (0x28f8#64 + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    with hsD
  have hmD : ∀ a, sD.getMem a = s3.getMem a := SymState.memEq_of_nil cmpDM s3 _
  have hrD : RegsPreserved [.x5, .x7] s3 sD := SymState.regsPreserved cmpDP s3 _
  have hpcD : sD.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 13) := by
    simp only [hsD, SymState.toState_pc, cmpD.res, E.eval]; decide
  have hD5 : sD.getReg .x5 = BitVec.ofNat 64 2844 := by
    simp only [hsD, SymState.toState_getReg, cmpD.res, RegFile.get, E.eval, BinOp.eval, h35]; decide
  have hD7 : sD.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsD, SymState.toState_getReg, cmpD.res, RegFile.get, E.eval, BinOp.eval]
  obtain ⟨sD1, hsD1, hpcD1, hraD1, hrD1, hmD1⟩ :=
    jal_call hcode 13 0x010000ef#32 _ rfl rfl 0x293c#64 (by decide) sD hpcD
  obtain ⟨s4, hs4, hpc4, -, -, -, hc4, hb4, hd4⟩ := fwd_seg hL 2844 2840 135 (by omega) (by omega)
    (by omega) (by omega) sD1 hpcD1 (by rw [hrD1 .x5 (by decide), hD5])
    (by rw [hrD1 .x6 (by decide), hrD .x6 (by decide), h36])
    (by rw [hrD1 .x7 (by decide), hD7])
  have hpc4' : s4.pc = 0x28f8#64 + BitVec.ofNat 64 (4 * 14) := by rw [hpc4, hraD1]; decide
  -- `li t0, 1; li a0, 0`
  have hstE := symRun_reloc cmpE cmpEI (CodeAt.sub hcode 14 2 (by decide)) s4 hpc4' trivial
  set t := cmpE.res.st.toState s4 (cmpE.res.pc.eval s4 + (0x28f8#64 + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    with ht
  have hmE : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil cmpEM s4 _
  -- bytes, segment by segment (`Nat` addresses below `2984`)
  have g0 : ∀ a, sA1.getByte a = t1.getByte a := fun a => by
    rw [getByte_congr hmA1, getByte_congr hmA, getByte_congr hmJ]
  have e1 : ∀ a, sB1.getByte a = s1.getByte a := fun a => by rw [getByte_congr hmB1, getByte_congr hmB]
  have e2 : ∀ a, sC1.getByte a = s2.getByte a := fun a => by rw [getByte_congr hmC1, getByte_congr hmC]
  have e3 : ∀ a, sD1.getByte a = s3.getByte a := fun a => by rw [getByte_congr hmD1, getByte_congr hmD]
  have o1 : ∀ a, a < 2984 → (a < 2420 ∨ 2420 + 135 ≤ a) →
      s1.getByte (BitVec.ofNat 64 a) = t1.getByte (BitVec.ofNat 64 a) := fun a ha h => by
    rw [hb1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), g0]
  have o2 : ∀ a, a < 2984 → (a < 2555 ∨ 2555 + 135 ≤ a) →
      s2.getByte (BitVec.ofNat 64 a) = s1.getByte (BitVec.ofNat 64 a) := fun a ha h => by
    rw [hb2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), e1]
  have o3 : ∀ a, a < 2984 → (a < 2690 ∨ 2690 + 150 ≤ a) →
      s3.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := fun a ha h => by
    rw [hb3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), e2]
  have o4 : ∀ a, a < 2984 → (a < 2840 ∨ 2840 + 135 ≤ a) →
      s4.getByte (BitVec.ofNat 64 a) = s3.getByte (BitVec.ofNat 64 a) := fun a ha h => by
    rw [hb4 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), e3]
  have i1 : ∀ j < 135, s1.getByte (BitVec.ofNat 64 (2420 + j)) = t1.getByte (BitVec.ofNat 64 (2421 + j)) :=
    fun j hj => by rw [hc1 j hj, g0]
  have i2 : ∀ j < 135, s2.getByte (BitVec.ofNat 64 (2555 + j)) = s1.getByte (BitVec.ofNat 64 (2557 + j)) :=
    fun j hj => by rw [hc2 j hj, e1]
  have i3 : ∀ j < 150, s3.getByte (BitVec.ofNat 64 (2690 + j)) = s2.getByte (BitVec.ofNat 64 (2693 + j)) :=
    fun j hj => by rw [hc3 j hj, e2]
  have i4 : ∀ j < 135, s4.getByte (BitVec.ofNat 64 (2840 + j)) = s3.getByte (BitVec.ofNat 64 (2844 + j)) :=
    fun j hj => by rw [hc4 j hj, e3]
  have hbytes : ∀ j < PUB_BYTES, t.getByte (BitVec.ofNat 64 (80 + j)) =
      t1.getByte (BitVec.ofNat 64 (80 + (j + PublicWire.pubShift j))) := by
    intro j hj
    have hj' : j < 2895 := hj
    rw [getByte_congr hmE]
    by_cases r1 : j < 2340
    · have hps : PublicWire.pubShift j = 0 := by unfold PublicWire.pubShift; split_ifs <;> omega
      rw [hps, Nat.add_zero, o4 _ (by omega) (by omega), o3 _ (by omega) (by omega), o2 _ (by omega) (by omega),
        o1 _ (by omega) (by omega)]
    · by_cases r2 : j < 2475
      · have hps : PublicWire.pubShift j = 1 := by unfold PublicWire.pubShift; split_ifs <;> omega
        have h := i1 (j - 2340) (by omega)
        rw [show 2420 + (j - 2340) = 80 + j by omega, show 2421 + (j - 2340) = 80 + (j + 1) by omega] at h
        rw [hps, o4 _ (by omega) (by omega), o3 _ (by omega) (by omega), o2 _ (by omega) (by omega), h]
      · by_cases r3 : j < 2610
        · have hps : PublicWire.pubShift j = 2 := by unfold PublicWire.pubShift; split_ifs <;> omega
          have h := i2 (j - 2475) (by omega)
          rw [show 2555 + (j - 2475) = 80 + j by omega, show 2557 + (j - 2475) = 80 + (j + 2) by omega] at h
          rw [hps, o4 _ (by omega) (by omega), o3 _ (by omega) (by omega), h, o1 _ (by omega) (by omega)]
        · by_cases r4 : j < 2760
          · have hps : PublicWire.pubShift j = 3 := by unfold PublicWire.pubShift; split_ifs <;> omega
            have h := i3 (j - 2610) (by omega)
            rw [show 2690 + (j - 2610) = 80 + j by omega, show 2693 + (j - 2610) = 80 + (j + 3) by omega] at h
            rw [hps, o4 _ (by omega) (by omega), h, o2 _ (by omega) (by omega), o1 _ (by omega) (by omega)]
          · have hps : PublicWire.pubShift j = 4 := by unfold PublicWire.pubShift; split_ifs <;> omega
            have h := i4 (j - 2760) (by omega)
            rw [show 2840 + (j - 2760) = 80 + j by omega, show 2844 + (j - 2760) = 80 + (j + 4) by omega] at h
            rw [hps, h, o3 _ (by omega) (by omega), o2 _ (by omega) (by omega), o1 _ (by omega) (by omega)]
  refine ⟨t, Steps.of_eq (hstJ.trans (hstA.trans (hsA1.trans (hs1.trans (hstB.trans (hsB1.trans (hs2.trans
    (hstC.trans (hsC1.trans (hs3.trans (hstD.trans (hsD1.trans (hs4.trans hstE)))))))))))))
    (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at hcode 16 _ rfl _ (by simp only [ht, SymState.toState_pc, cmpE.res, E.eval]; decide),
      decode_ecall]
  · simp [ht, cmpE.res, RegFile.get, E.eval]
  · simp [ht, cmpE.res, RegFile.get, E.eval]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i < 23160 := by simpa [PUB_BYTES] using hi
    have h4 := PublicWire.pubShift_le (i / 8)
    rw [readBuffer_getLsbD t 80 PUB_BYTES i hi, PublicWire.compact_getLsbD _ _ hi, PublicWire.compactBit, ← hbuf,
      readBuffer_getLsbD t1 80 S_BYTES _ (by unfold S_BYTES; omega),
      show (i + 8 * PublicWire.pubShift (i / 8)) / 8 = i / 8 + PublicWire.pubShift (i / 8) by omega,
      show (i + 8 * PublicWire.pubShift (i / 8)) % 8 = i % 8 by omega, hbytes (i / 8) (by unfold PUB_BYTES; omega)]
  · intro a ha
    rw [hmE, hd4 a ha, hmD1, hmD, hd3 a ha, hmC1, hmC, hd2 a ha, hmB1, hmB, hd1 a ha, hmA1, hmA, hmJ]

end ShrincsGolfCandidate.Bgs4.Machine.SignCompact
