import ShrincsGolfCandidate.Bgs4.Machine.SignCompact

/-!
# Verifier: the widening stub before `init_tables` (`VerifyWiden.lean`, digest carry, `2,895 B`)

The contract loads the `2,895`-byte transmitted signature `w` at `SIG = 80`. Verify word `0` (`0x1000`, was
`call init_tables`) is patched to `j 0x2284`; the stub `widenCode` (verify words `1185..1212`) rebuilds the
internal wire `PublicWire.widen w` in place (zero bytes at `2340`, `2476`, `2612`, `2763`) and enters
`init_tables` with `ra = 0x1004`, exactly as the original word `0` did:

```
0x2284  lui t1,1; addi t1,t1,-1118; addi t0,t1,-4; li t2,135; call LB   # dst 2978, src 2974
0x2298  sb zero,0(t1); addi t1,t1,-1; li t2,150; call LB               # wire byte 2763 = 0
0x22a8  sb zero,0(t1); addi t1,t1,-1; li t2,135; call LB               # wire byte 2612 = 0
0x22b8  sb zero,0(t1); addi t1,t1,-1; li t2,135; call LB               # wire byte 2476 = 0
0x22c8  sb zero,0(t1); lui ra,1; addi ra,ra,4; j init_tables           # wire byte 2340 = 0
0x22d8  LB: lbu t3,0(t0); sb t3,0(t1); addi t0,t0,-1; addi t1,t1,-1; addi t2,t2,-1; bnez t2,LB; ret
```

Copying backward with `src ≤ dst` reads only bytes not yet written (`bwd_seg`). `widen_spec`: from `0x1000`
with the transmitted bytes at `SIG`, `init_tables` (`0x1524`) is reached after exactly `WIDEN_STEPS = 3,356`
steps / `WIDEN_CYCLES = 3,356` cycles with `ra = 0x1004`, `SigBytesAt t (PublicWire.widen w)`, all registers but
`ra, t0, t1, t2, t3` unchanged and every dword outside `[2416, 2984)` unchanged.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyWiden

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SignCompact

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### Code -/

/-- Verify word `0` (`0x1000`): `j 0x2284` (was `call init_tables`). -/
def widenJump : List (BitVec 32) := [0x2840106f#32]

/-- Verify words `1185..1212` (`0x2284..0x22f4`). -/
def widenCode : List (BitVec 32) := [
  0x00001337#32, 0xba230313#32, 0xffc30293#32, 0x08700393#32, 0x044000ef#32,
  0x00030023#32, 0xfff30313#32, 0x09600393#32, 0x034000ef#32,
  0x00030023#32, 0xfff30313#32, 0x08700393#32, 0x024000ef#32,
  0x00030023#32, 0xfff30313#32, 0x08700393#32, 0x014000ef#32,
  0x00030023#32, 0x000010b7#32, 0x00408093#32, 0xa50ff06f#32,
  0x0002ce03#32, 0x01c30023#32, 0xfff28293#32, 0xfff30313#32, 0xfff38393#32, 0xfe0396e3#32,
  0x00008067#32]

theorem widenCode_length : widenCode.length = 28 := rfl

/-- The backward copy loop `LB` (`0x22d8`, stub words `21..27`). -/
def bwdCode : List (BitVec 32) := (widenCode.drop 21).take 7

shrincs_block wdJmp := symRun {} widenJump 0x1000#64 4
shrincs_block wdA := symRun {} ((widenCode.drop 0).take 4) 0x1000#64 8
shrincs_block wdB := symRun {} ((widenCode.drop 6).take 2) 0x1000#64 6
shrincs_block wdC := symRun {} ((widenCode.drop 10).take 2) 0x1000#64 6
shrincs_block wdD := symRun {} ((widenCode.drop 14).take 2) 0x1000#64 6
shrincs_block wdE := symRun {} ((widenCode.drop 18).take 3) 0x1000#64 6
shrincs_block bwdTail := symRun {} ((bwdCode.drop 2).take 4) 0x1000#64 8

theorem wdJmpI : allPcIndep widenJump = true := rfl
theorem wdAI : allPcIndep ((widenCode.drop 0).take 4) = true := rfl
theorem wdBI : allPcIndep ((widenCode.drop 6).take 2) = true := rfl
theorem wdCI : allPcIndep ((widenCode.drop 10).take 2) = true := rfl
theorem wdDI : allPcIndep ((widenCode.drop 14).take 2) = true := rfl
theorem wdEI : allPcIndep ((widenCode.drop 18).take 3) = true := rfl
theorem bwdTailI : allPcIndep ((bwdCode.drop 2).take 4) = true := rfl

theorem wdJmpP : regFilePreserved [] wdJmp.res.st.regs = true := rfl
theorem wdAP : regFilePreserved [.x5, .x6, .x7] wdA.res.st.regs = true := rfl
theorem wdBP : regFilePreserved [.x6, .x7] wdB.res.st.regs = true := rfl
theorem wdCP : regFilePreserved [.x6, .x7] wdC.res.st.regs = true := rfl
theorem wdDP : regFilePreserved [.x6, .x7] wdD.res.st.regs = true := rfl
theorem wdEP : regFilePreserved [.x1] wdE.res.st.regs = true := rfl
theorem bwdTailP : regFilePreserved [.x5, .x6, .x7] bwdTail.res.st.regs = true := rfl

theorem wdJmpM : wdJmp.res.st.mem = [] := rfl
theorem wdAM : wdA.res.st.mem = [] := rfl
theorem wdBM : wdB.res.st.mem = [] := rfl
theorem wdCM : wdC.res.st.mem = [] := rfl
theorem wdDM : wdD.res.st.mem = [] := rfl
theorem wdEM : wdE.res.st.mem = [] := rfl
theorem bwdTailM : bwdTail.res.st.mem = [] := rfl

/-! ### The backward copy loop -/

/-- Loop invariant after `k` of `n` bytes (top addresses `src`, `dst`), relative to the state `b0` at entry. -/
structure BwdInv (b0 : MachineState) (src dst n k : Nat) (u : MachineState) : Prop where
  r5 : u.getReg .x5 = BitVec.ofNat 64 (src - k)
  r6 : u.getReg .x6 = BitVec.ofNat 64 (dst - k)
  r7 : u.getReg .x7 = BitVec.ofNat 64 (n - k)
  cp : ∀ j < k, u.getByte (BitVec.ofNat 64 (dst - j)) = b0.getByte (BitVec.ofNat 64 (src - j))
  bfr : ∀ a : Word, (a.toNat + k ≤ dst ∨ dst < a.toNat) → u.getByte a = b0.getByte a
  dfr : ∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → u.getMem a = b0.getMem a
  regs : RegsPreserved [.x5, .x6, .x7, .x28] b0 u

theorem bwd_iter {img : Image} (hcode : CodeAt img 0x22d8#64 bwdCode) (b0 : MachineState)
    (src dst n k : Nat) (hsd : src ≤ dst) (hns : n ≤ src) (hlo : 2416 + n ≤ dst + 1) (hhi : dst < 2984)
    (hk : k < n) (u : MachineState) (hpc : u.pc = 0x22d8#64) (hinv : BwdInv b0 src dst n k u) :
    ∃ v, Steps img u 6 6 v ∧ v.pc = (if k + 1 = n then 0x22f0#64 else 0x22d8#64) ∧
      BwdInv b0 src dst n (k + 1) v := by
  obtain ⟨h5, h6, h7, hcp, hbfr, hdfr, hregs⟩ := hinv
  have hA : (BitVec.ofNat 64 (src - k)).toNat = src - k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (dst - k)).toNat = dst - k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu hcode 0 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u (by rw [hpc]; decide)
    (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (src - k)) = b0.getByte (BitVec.ofNat 64 (src - k)) :=
    hbfr _ (Or.inl (by rw [hA]; omega))
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (dst - k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb hcode 1 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = b0.getByte (BitVec.ofNat 64 (src - k)) := by
    rw [hx28, trunc8_zext8', h5, hsrc]
  have hst3 := symRun_reloc bwdTail bwdTailI (CodeAt.sub hcode 2 4 (by decide)) u2 hpc2 trivial
  set v := bwdTail.res.st.toState u2 (bwdTail.res.pc.eval u2 + (0x22d8#64 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
    with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved bwdTailP u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil bwdTailM u2 _
  have hk1bv : BitVec.ofNat 64 (n - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hs1bv : BitVec.ofNat 64 (src - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (src - (k + 1)) := by
    rw [show src - k = (src - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hd1bv : BitVec.ofNat 64 (dst - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (dst - (k + 1)) := by
    rw [show dst - k = (dst - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a =
      (u.setByte (BitVec.ofNat 64 (dst - k)) (b0.getByte (BitVec.ofNat 64 (src - k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [hv, SymState.toState_pc, bwdTail.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = n
    · rw [if_pos h0, show n - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (n - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this
        simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, bwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5, hs1bv]
  · simp only [hv, SymState.toState_getReg, bwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6, hd1bv]
  · simp only [hv, SymState.toState_getReg, bwdTail.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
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

theorem bwd_loop {img : Image} (hcode : CodeAt img 0x22d8#64 bwdCode) (b0 : MachineState)
    (src dst n : Nat) (hsd : src ≤ dst) (hns : n ≤ src) (hlo : 2416 + n ≤ dst + 1) (hhi : dst < 2984) :
    ∀ m k, k + m = n → 1 ≤ m → ∀ u : MachineState, u.pc = 0x22d8#64 → BwdInv b0 src dst n k u →
      ∃ v, Steps img u (6 * m) (6 * m) v ∧ v.pc = 0x22f0#64 ∧ BwdInv b0 src dst n n v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := bwd_iter hcode b0 src dst n k hsd hns hlo hhi (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = n := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- **One backward segment** (loop entry to `ret`, `6 n + 1` steps): bytes `src, src - 1, …, src - n + 1` of the
    entry state are copied to `dst, dst - 1, …, dst - n + 1`; every other byte, and every dword outside
    `[2416, 2984)`, is unchanged. -/
theorem bwd_seg {img : Image} (hcode : CodeAt img 0x22d8#64 bwdCode) (src dst n : Nat) (hsd : src ≤ dst)
    (hns : n ≤ src) (hlo : 2416 + n ≤ dst + 1) (hhi : dst < 2984) (hn : 1 ≤ n)
    (u : MachineState) (hpc : u.pc = 0x22d8#64) (h5 : u.getReg .x5 = BitVec.ofNat 64 src)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 dst) (h7 : u.getReg .x7 = BitVec.ofNat 64 n) :
    ∃ v, Steps img u (6 * n + 1) (6 * n + 1) v ∧ v.pc = u.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x5 = BitVec.ofNat 64 (src - n) ∧ v.getReg .x6 = BitVec.ofNat 64 (dst - n) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] u v ∧
      (∀ j < n, v.getByte (BitVec.ofNat 64 (dst - j)) = u.getByte (BitVec.ofNat 64 (src - j))) ∧
      (∀ a : Word, (a.toNat + n ≤ dst ∨ dst < a.toNat) → v.getByte a = u.getByte a) ∧
      (∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → v.getMem a = u.getMem a) := by
  have hinv0 : BwdInv u src dst n 0 u :=
    ⟨by simpa using h5, by simpa using h6, by simpa using h7, fun j hj => by omega, fun _ _ => rfl,
      fun _ _ => rfl, RegsPreserved.refl _ _⟩
  obtain ⟨v1, hs1, hpc1, hinv⟩ := bwd_loop hcode u src dst n hsd hns hlo hhi n 0 (by omega) hn u hpc hinv0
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

/-- The two placement facts on any image whose word `0` is the hook and whose words `1185..1212` are the stub
    (on the final `verifyImage`: `codeAt_of_code rfl rfl`). -/
theorem codeAt_of_code {img : Image} (h0 : (img.code.drop 0).take 1 = widenJump)
    (hstub : (img.code.drop 1185).take 28 = widenCode) :
    CodeAt img 0x1000#64 widenJump ∧ CodeAt img 0x2284#64 widenCode :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) h0,
    CodeAt.of_take (by decide) (by decide) (by decide) hstub⟩

/-! ### The stub -/

def WIDEN_STEPS : Nat := 3356
def WIDEN_CYCLES : Nat := 3356

theorem codeAt_bwd {img : Image} (hcode : CodeAt img 0x2284#64 widenCode) :
    CodeAt img 0x22d8#64 bwdCode := by
  have h := CodeAt.sub hcode 21 7 (by decide)
  rwa [show (0x2284#64 + BitVec.ofNat 64 (4 * 21) : Word) = 0x22d8#64 by decide] at h

/-- `sb zero, 0(t1)` at stub word `idx`: one zero byte at `t1`. -/
theorem zero_store {img : Image} (hcode : CodeAt img 0x2284#64 widenCode) (idx : Nat)
    (hw : widenCode[idx]? = some 0x00030023#32) (u : MachineState)
    (hpc : u.pc = 0x2284#64 + BitVec.ofNat 64 (4 * idx)) (a : Nat) (ha : a < 2984)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 a) :
    ∃ v, Steps img u 1 1 v ∧ v.pc = 0x2284#64 + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [] u v ∧
      v.getByte (BitVec.ofNat 64 a) = 0#8 ∧
      (∀ b : Word, b.toNat ≠ a → v.getByte b = u.getByte b) ∧
      (∀ b : Word, (b.toNat < 2416 ∨ 2984 ≤ b.toNat) → 2416 ≤ a → v.getMem b = u.getMem b) := by
  have hse : u.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 a := by
    rw [h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hA : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨v, hs, hpcv, hm, hr⟩ := step_sb hcode idx 0x00030023#32 (rs1 := .x6) (rs2 := .x0) (off := 0#12)
    hw rfl u hpc (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hz : (u.getReg .x0).truncate 8 = 0#8 := rfl
  have hmem : ∀ b, v.getMem b = (u.setByte (BitVec.ofNat 64 a) 0#8).getMem b := by
    intro b; rw [hm, hse, hz]
  refine ⟨v, hs, hpcv, hr, ?_, ?_, ?_⟩
  · rw [getByte_congr hmem, getByte_setByte_eq]
  · intro b hb
    rw [getByte_congr hmem, getByte_setByte_ne _ _ _ _ (by intro he; rw [he, hA] at hb; exact hb rfl)]
  · intro b hb ha2
    rw [hmem, setByte_frame _ _ _ (lo := 2416) (hi := 2984) (by rw [hA]; omega) (by rw [hA]; omega)
      (by norm_num) (by norm_num) b hb]

/-- **The jump at word `0` and the widening stub.** From `0x1000` with the transmitted bytes of `w` at `SIG = 80`,
    `init_tables` (`0x1524`) is entered after `WIDEN_STEPS` steps / `WIDEN_CYCLES` cycles with `ra = 0x1004` and
    the internal wire `PublicWire.widen w` at `SIG` (`SigBytesAt`); registers other than `ra, t0, t1, t2, t3` and
    every dword outside `[2416, 2984)` are unchanged. -/
theorem widen_spec {img : Image} (hjmp : CodeAt img 0x1000#64 widenJump)
    (hcode : CodeAt img 0x2284#64 widenCode)
    (s : MachineState) (hpc : s.pc = 0x1000#64) (w : Bytes PUB_BYTES)
    (hw : ∀ j < PUB_BYTES, s.getByte (BitVec.ofNat 64 (80 + j)) = w.extractLsb' (8 * j) 8) :
    ∃ t, Steps img s WIDEN_STEPS WIDEN_CYCLES t ∧ t.pc = 0x1524#64 ∧ t.getReg .x1 = 0x1004#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28] s t ∧
      SigBytesAt t (PublicWire.widen w) ∧
      (∀ a : Word, (a.toNat < 2416 ∨ 2984 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  have hL := codeAt_bwd hcode
  -- the jump
  have hstJ := symRun_reloc wdJmp wdJmpI hjmp s hpc trivial
  set sJ := wdJmp.res.st.toState s (wdJmp.res.pc.eval s + (0x1000#64 - 0x1000#64)) with hsJ
  have hmJ : ∀ a, sJ.getMem a = s.getMem a := SymState.memEq_of_nil wdJmpM s _
  have hrJ : RegsPreserved [] s sJ := SymState.regsPreserved wdJmpP s _
  have hpcJ : sJ.pc = 0x2284#64 := by simp only [hsJ, SymState.toState_pc, wdJmp.res, E.eval]; decide
  -- segment 1: dst 2978, src 2974, 135 bytes
  have hstA := symRun_reloc wdA wdAI (CodeAt.sub hcode 0 4 (by decide)) sJ (by rw [hpcJ]; decide) trivial
  set sA := wdA.res.st.toState sJ (wdA.res.pc.eval sJ + (0x2284#64 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
    with hsA
  have hmA : ∀ a, sA.getMem a = sJ.getMem a := SymState.memEq_of_nil wdAM sJ _
  have hrA : RegsPreserved [.x5, .x6, .x7] sJ sA := SymState.regsPreserved wdAP sJ _
  have hpcA : sA.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 4) := by
    simp only [hsA, SymState.toState_pc, wdA.res, E.eval]; decide
  have hA5 : sA.getReg .x5 = BitVec.ofNat 64 2974 := by
    simp only [hsA, SymState.toState_getReg, wdA.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  have hA6 : sA.getReg .x6 = BitVec.ofNat 64 2978 := by
    simp only [hsA, SymState.toState_getReg, wdA.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  have hA7 : sA.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsA, SymState.toState_getReg, wdA.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  obtain ⟨sA1, hsA1, hpcA1, hraA1, hrA1, hmA1⟩ :=
    jal_call hcode 4 0x044000ef#32 _ rfl rfl 0x22d8#64 (by decide) sA hpcA
  obtain ⟨s1, hs1, hpc1, h15, h16, hr1, hc1, hb1, hd1⟩ := bwd_seg hL 2974 2978 135 (by omega) (by omega)
    (by omega) (by omega) (by omega) sA1 hpcA1 (by rw [hrA1 .x5 (by decide), hA5])
    (by rw [hrA1 .x6 (by decide), hA6]) (by rw [hrA1 .x7 (by decide), hA7])
  have hpc1' : s1.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 5) := by rw [hpc1, hraA1]; decide
  obtain ⟨z1, hz1, hpcz1, hrz1, z1z, z1o, z1d⟩ := zero_store hcode 5 rfl s1 hpc1' 2843 (by omega)
    (by rw [h16])
  -- segment 2: dst 2842, src 2839, 150 bytes
  have hstB := symRun_reloc wdB wdBI (CodeAt.sub hcode 6 2 (by decide)) z1 hpcz1 trivial
  set sB := wdB.res.st.toState z1 (wdB.res.pc.eval z1 + (0x2284#64 + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    with hsB
  have hmB : ∀ a, sB.getMem a = z1.getMem a := SymState.memEq_of_nil wdBM z1 _
  have hrB : RegsPreserved [.x6, .x7] z1 sB := SymState.regsPreserved wdBP z1 _
  have hpcB : sB.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 8) := by
    simp only [hsB, SymState.toState_pc, wdB.res, E.eval]; decide
  have hB6 : sB.getReg .x6 = BitVec.ofNat 64 2842 := by
    simp only [hsB, SymState.toState_getReg, wdB.res, RegFile.get, E.eval, BinOp.eval, hrz1 .x6 (by simp),
      h16] <;> decide
  have hB7 : sB.getReg .x7 = BitVec.ofNat 64 150 := by
    simp only [hsB, SymState.toState_getReg, wdB.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  obtain ⟨sB1, hsB1, hpcB1, hraB1, hrB1, hmB1⟩ :=
    jal_call hcode 8 0x034000ef#32 _ rfl rfl 0x22d8#64 (by decide) sB hpcB
  obtain ⟨s2, hs2, hpc2, h25, h26, hr2, hc2, hb2, hd2⟩ := bwd_seg hL 2839 2842 150 (by omega) (by omega)
    (by omega) (by omega) (by omega) sB1 hpcB1
    (by rw [hrB1 .x5 (by decide), hrB .x5 (by decide), hrz1 .x5 (by simp), h15])
    (by rw [hrB1 .x6 (by decide), hB6]) (by rw [hrB1 .x7 (by decide), hB7])
  have hpc2' : s2.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 9) := by rw [hpc2, hraB1]; decide
  obtain ⟨z2, hz2, hpcz2, hrz2, z2z, z2o, z2d⟩ := zero_store hcode 9 rfl s2 hpc2' 2692 (by omega)
    (by rw [h26])
  -- segment 3: dst 2691, src 2689, 135 bytes
  have hstC := symRun_reloc wdC wdCI (CodeAt.sub hcode 10 2 (by decide)) z2 hpcz2 trivial
  set sC := wdC.res.st.toState z2 (wdC.res.pc.eval z2 + (0x2284#64 + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    with hsC
  have hmC : ∀ a, sC.getMem a = z2.getMem a := SymState.memEq_of_nil wdCM z2 _
  have hrC : RegsPreserved [.x6, .x7] z2 sC := SymState.regsPreserved wdCP z2 _
  have hpcC : sC.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 12) := by
    simp only [hsC, SymState.toState_pc, wdC.res, E.eval]; decide
  have hC6 : sC.getReg .x6 = BitVec.ofNat 64 2691 := by
    simp only [hsC, SymState.toState_getReg, wdC.res, RegFile.get, E.eval, BinOp.eval, hrz2 .x6 (by simp),
      h26] <;> decide
  have hC7 : sC.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsC, SymState.toState_getReg, wdC.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  obtain ⟨sC1, hsC1, hpcC1, hraC1, hrC1, hmC1⟩ :=
    jal_call hcode 12 0x024000ef#32 _ rfl rfl 0x22d8#64 (by decide) sC hpcC
  obtain ⟨s3, hs3, hpc3, h35, h36, hr3, hc3, hb3, hd3⟩ := bwd_seg hL 2689 2691 135 (by omega) (by omega)
    (by omega) (by omega) (by omega) sC1 hpcC1
    (by rw [hrC1 .x5 (by decide), hrC .x5 (by decide), hrz2 .x5 (by simp), h25])
    (by rw [hrC1 .x6 (by decide), hC6]) (by rw [hrC1 .x7 (by decide), hC7])
  have hpc3' : s3.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 13) := by rw [hpc3, hraC1]; decide
  obtain ⟨z3, hz3, hpcz3, hrz3, z3z, z3o, z3d⟩ := zero_store hcode 13 rfl s3 hpc3' 2556 (by omega)
    (by rw [h36])
  -- segment 4: dst 2555, src 2554, 135 bytes
  have hstD := symRun_reloc wdD wdDI (CodeAt.sub hcode 14 2 (by decide)) z3 hpcz3 trivial
  set sD := wdD.res.st.toState z3 (wdD.res.pc.eval z3 + (0x2284#64 + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    with hsD
  have hmD : ∀ a, sD.getMem a = z3.getMem a := SymState.memEq_of_nil wdDM z3 _
  have hrD : RegsPreserved [.x6, .x7] z3 sD := SymState.regsPreserved wdDP z3 _
  have hpcD : sD.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 16) := by
    simp only [hsD, SymState.toState_pc, wdD.res, E.eval]; decide
  have hD6 : sD.getReg .x6 = BitVec.ofNat 64 2555 := by
    simp only [hsD, SymState.toState_getReg, wdD.res, RegFile.get, E.eval, BinOp.eval, hrz3 .x6 (by simp),
      h36] <;> decide
  have hD7 : sD.getReg .x7 = BitVec.ofNat 64 135 := by
    simp only [hsD, SymState.toState_getReg, wdD.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  obtain ⟨sD1, hsD1, hpcD1, hraD1, hrD1, hmD1⟩ :=
    jal_call hcode 16 0x014000ef#32 _ rfl rfl 0x22d8#64 (by decide) sD hpcD
  obtain ⟨s4, hs4, hpc4, -, h46, hr4, hc4, hb4, hd4⟩ := bwd_seg hL 2554 2555 135 (by omega) (by omega)
    (by omega) (by omega) (by omega) sD1 hpcD1
    (by rw [hrD1 .x5 (by decide), hrD .x5 (by decide), hrz3 .x5 (by simp), h35])
    (by rw [hrD1 .x6 (by decide), hD6]) (by rw [hrD1 .x7 (by decide), hD7])
  have hpc4' : s4.pc = 0x2284#64 + BitVec.ofNat 64 (4 * 17) := by rw [hpc4, hraD1]; decide
  obtain ⟨z4, hz4, hpcz4, hrz4, z4z, z4o, z4d⟩ := zero_store hcode 17 rfl s4 hpc4' 2420 (by omega)
    (by rw [h46])
  -- `lui ra, 1; addi ra, ra, 4; j init_tables`
  have hstE := symRun_reloc wdE wdEI (CodeAt.sub hcode 18 3 (by decide)) z4 hpcz4 trivial
  set t := wdE.res.st.toState z4 (wdE.res.pc.eval z4 + (0x2284#64 + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
    with ht
  have hmE : ∀ a, t.getMem a = z4.getMem a := SymState.memEq_of_nil wdEM z4 _
  have hrE : RegsPreserved [.x1] z4 t := SymState.regsPreserved wdEP z4 _
  -- bytes (`Nat` addresses below `2984`)
  have nat_ne : ∀ a b : Nat, a < 2984 → ((BitVec.ofNat 64 a : Word).toNat ≠ b ↔ a ≠ b) := fun a b ha => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
  have e1 : ∀ a, sB1.getByte a = z1.getByte a := fun a => by rw [getByte_congr hmB1, getByte_congr hmB]
  have e2 : ∀ a, sC1.getByte a = z2.getByte a := fun a => by rw [getByte_congr hmC1, getByte_congr hmC]
  have e3 : ∀ a, sD1.getByte a = z3.getByte a := fun a => by rw [getByte_congr hmD1, getByte_congr hmD]
  have e0 : ∀ a, sA1.getByte a = s.getByte a := fun a => by
    rw [getByte_congr hmA1, getByte_congr hmA, getByte_congr hmJ]
  -- collapsed frames: `t → z3`, `z3 → z2`, `z2 → z1`, `z1 → s`
  have F4 : ∀ a, a < 2984 → a ≠ 2420 → (a + 135 ≤ 2555 ∨ 2555 < a) →
      t.getByte (BitVec.ofNat 64 a) = z3.getByte (BitVec.ofNat 64 a) := fun a ha h0 h => by
    rw [getByte_congr hmE, z4o _ ((nat_ne a 2420 ha).mpr h0),
      hb4 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h), e3]
  have F3 : ∀ a, a < 2984 → a ≠ 2556 → (a + 135 ≤ 2691 ∨ 2691 < a) →
      z3.getByte (BitVec.ofNat 64 a) = z2.getByte (BitVec.ofNat 64 a) := fun a ha h0 h => by
    rw [z3o _ ((nat_ne a 2556 ha).mpr h0), hb3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h), e2]
  have F2 : ∀ a, a < 2984 → a ≠ 2692 → (a + 150 ≤ 2842 ∨ 2842 < a) →
      z2.getByte (BitVec.ofNat 64 a) = z1.getByte (BitVec.ofNat 64 a) := fun a ha h0 h => by
    rw [z2o _ ((nat_ne a 2692 ha).mpr h0), hb2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h), e1]
  have F1 : ∀ a, a < 2984 → a ≠ 2843 → (a + 135 ≤ 2978 ∨ 2978 < a) →
      z1.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := fun a ha h0 h => by
    rw [z1o _ ((nat_ne a 2843 ha).mpr h0), hb1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h), e0]
  -- moved bytes
  have I4 : ∀ j < 135, t.getByte (BitVec.ofNat 64 (2555 - j)) = z3.getByte (BitVec.ofNat 64 (2554 - j)) :=
    fun j hj => by
      rw [getByte_congr hmE, z4o _ ((nat_ne _ 2420 (by omega)).mpr (by omega)), hc4 j hj, e3]
  have I3 : ∀ j < 135, z3.getByte (BitVec.ofNat 64 (2691 - j)) = z2.getByte (BitVec.ofNat 64 (2689 - j)) :=
    fun j hj => by rw [z3o _ ((nat_ne _ 2556 (by omega)).mpr (by omega)), hc3 j hj, e2]
  have I2 : ∀ j < 150, z2.getByte (BitVec.ofNat 64 (2842 - j)) = z1.getByte (BitVec.ofNat 64 (2839 - j)) :=
    fun j hj => by rw [z2o _ ((nat_ne _ 2692 (by omega)).mpr (by omega)), hc2 j hj, e1]
  have I1 : ∀ j < 135, z1.getByte (BitVec.ofNat 64 (2978 - j)) = s.getByte (BitVec.ofNat 64 (2974 - j)) :=
    fun j hj => by rw [z1o _ ((nat_ne _ 2843 (by omega)).mpr (by omega)), hc1 j hj, e0]
  have hsig : SigBytesAt t (PublicWire.widen w) := by
    intro k hk
    have hk' : k < 2899 := hk
    rw [PublicWire.widen_byte w k hk]
    have hW : ∀ m, m < 2895 → s.getByte (BitVec.ofNat 64 (80 + m)) = w.extractLsb' (8 * m) 8 :=
      fun m hm => hw m hm
    by_cases q1 : k < 2340
    · have hh : ¬ PublicWire.isHole k := by unfold PublicWire.isHole; omega
      have hs0 : PublicWire.wireShift k = 0 := by unfold PublicWire.wireShift; split_ifs <;> omega
      rw [if_neg hh, hs0, Nat.sub_zero, F4 _ (by omega) (by omega) (by omega), F3 _ (by omega) (by omega) (by omega),
        F2 _ (by omega) (by omega) (by omega), F1 _ (by omega) (by omega) (by omega), hW k (by omega)]
    by_cases q2 : k = 2340
    · subst q2
      rw [if_pos (by unfold PublicWire.isHole; omega), getByte_congr hmE, show 80 + 2340 = 2420 from rfl, z4z]
    by_cases q3 : k < 2476
    · have hh : ¬ PublicWire.isHole k := by unfold PublicWire.isHole; omega
      have hs0 : PublicWire.wireShift k = 1 := by unfold PublicWire.wireShift; split_ifs <;> omega
      have h := I4 (2475 - k) (by omega)
      rw [show 2555 - (2475 - k) = 80 + k by omega, show 2554 - (2475 - k) = 80 + (k - 1) by omega] at h
      rw [if_neg hh, hs0, h, F3 _ (by omega) (by omega) (by omega), F2 _ (by omega) (by omega) (by omega),
        F1 _ (by omega) (by omega) (by omega), hW (k - 1) (by omega)]
    by_cases q4 : k = 2476
    · subst q4
      rw [if_pos (by unfold PublicWire.isHole; omega), F4 _ (by omega) (by omega) (by omega),
        show 80 + 2476 = 2556 from rfl, z3z]
    by_cases q5 : k < 2612
    · have hh : ¬ PublicWire.isHole k := by unfold PublicWire.isHole; omega
      have hs0 : PublicWire.wireShift k = 2 := by unfold PublicWire.wireShift; split_ifs <;> omega
      have h := I3 (2611 - k) (by omega)
      rw [show 2691 - (2611 - k) = 80 + k by omega, show 2689 - (2611 - k) = 80 + (k - 2) by omega] at h
      rw [if_neg hh, hs0, F4 _ (by omega) (by omega) (by omega), h, F2 _ (by omega) (by omega) (by omega),
        F1 _ (by omega) (by omega) (by omega), hW (k - 2) (by omega)]
    by_cases q6 : k = 2612
    · subst q6
      rw [if_pos (by unfold PublicWire.isHole; omega), F4 _ (by omega) (by omega) (by omega),
        F3 _ (by omega) (by omega) (by omega), show 80 + 2612 = 2692 from rfl, z2z]
    by_cases q7 : k < 2763
    · have hh : ¬ PublicWire.isHole k := by unfold PublicWire.isHole; omega
      have hs0 : PublicWire.wireShift k = 3 := by unfold PublicWire.wireShift; split_ifs <;> omega
      have h := I2 (2762 - k) (by omega)
      rw [show 2842 - (2762 - k) = 80 + k by omega, show 2839 - (2762 - k) = 80 + (k - 3) by omega] at h
      rw [if_neg hh, hs0, F4 _ (by omega) (by omega) (by omega), F3 _ (by omega) (by omega) (by omega), h,
        F1 _ (by omega) (by omega) (by omega), hW (k - 3) (by omega)]
    by_cases q8 : k = 2763
    · subst q8
      rw [if_pos (by unfold PublicWire.isHole; omega), F4 _ (by omega) (by omega) (by omega),
        F3 _ (by omega) (by omega) (by omega), F2 _ (by omega) (by omega) (by omega),
        show 80 + 2763 = 2843 from rfl, z1z]
    · have hh : ¬ PublicWire.isHole k := by unfold PublicWire.isHole; omega
      have hs0 : PublicWire.wireShift k = 4 := by unfold PublicWire.wireShift; split_ifs <;> omega
      have h := I1 (2898 - k) (by omega)
      rw [show 2978 - (2898 - k) = 80 + k by omega, show 2974 - (2898 - k) = 80 + (k - 4) by omega] at h
      rw [if_neg hh, hs0, F4 _ (by omega) (by omega) (by omega), F3 _ (by omega) (by omega) (by omega),
        F2 _ (by omega) (by omega) (by omega), h, hW (k - 4) (by omega)]
  refine ⟨t, Steps.of_eq (hstJ.trans (hstA.trans (hsA1.trans (hs1.trans (hz1.trans (hstB.trans (hsB1.trans (hs2.trans (hz2.trans (hstC.trans (hsC1.trans (hs3.trans (hz3.trans (hstD.trans (hsD1.trans (hs4.trans (hz4.trans hstE)))))))))))))))))
    (by decide) (by decide), ?_, ?_, ?_, hsig, ?_⟩
  · simp only [ht, SymState.toState_pc, wdE.res, E.eval]; decide
  · simp only [ht, SymState.toState_getReg, wdE.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  · intro r hr
    have hr' : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by simpa using hr
    obtain ⟨n1, n5, n6, n7, n28⟩ := hr'
    rw [hrE r (by simp [n1]), hrz4 r (by simp), hr4 r (by simp [n5, n6, n7, n28]), hrD1 r (by simp [n1]),
      hrD r (by simp [n6, n7]), hrz3 r (by simp), hr3 r (by simp [n5, n6, n7, n28]), hrC1 r (by simp [n1]),
      hrC r (by simp [n6, n7]), hrz2 r (by simp), hr2 r (by simp [n5, n6, n7, n28]), hrB1 r (by simp [n1]),
      hrB r (by simp [n6, n7]), hrz1 r (by simp), hr1 r (by simp [n5, n6, n7, n28]), hrA1 r (by simp [n1]),
      hrA r (by simp [n5, n6, n7]), hrJ r (by simp)]
  · intro a ha
    rw [hmE, z4d a ha (by norm_num), hd4 a ha, hmD1, hmD, z3d a ha (by norm_num), hd3 a ha, hmC1, hmC,
      z2d a ha (by norm_num), hd2 a ha, hmB1, hmB, z1d a ha (by norm_num), hd1 a ha, hmA1, hmA, hmJ]

/-- **The loader step for `VerifyProof`** (c312a783 pattern, base `verify_simRun_aux` hypotheses): from any state at
    `0x1000` with `sp = SEL_BASE`, the select table, the transmitted bytes at `SIG` and the public key / message dwords,
    `WIDEN_STEPS` steps reach `init_tables` with `ra = 0x1004` and the same facts on the internal wire
    `PublicWire.widen w` (`SigBytesAt`). -/
theorem widen_loader {img : Image} (hjmp : CodeAt img 0x1000#64 widenJump) (hcode : CodeAt img 0x2284#64 widenCode)
    (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = SEL_BASE) (hsel : SelTableAt s)
    (w : Bytes PUB_BYTES) (hw : ∀ j < PUB_BYTES, s.getByte (BitVec.ofNat 64 (80 + j)) = w.extractLsb' (8 * j) 8)
    (pk : PublicKey)
    (hpk : ∀ k < 2, s.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (msg : Message)
    (hmsg : ∀ k < 4, s.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) :
    ∃ sA, Steps img s WIDEN_STEPS WIDEN_CYCLES sA ∧ sA.pc = 0x1524#64 ∧ sA.getReg .x1 = 0x1004#64 ∧
      sA.getReg .x2 = SEL_BASE ∧ SelTableAt sA ∧ SigBytesAt sA (PublicWire.widen w) ∧
      (∀ k < 2, sA.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64) ∧
      (∀ k < 4, sA.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) := by
  obtain ⟨t, hst, hpcT, hra, hregs, hsig, hfar⟩ := widen_spec hjmp hcode s hpc w hw
  refine ⟨t, hst, hpcT, hra, by rw [hregs .x2 (by decide), hsp],
    hsel.of_getMem_eq (fun a ha => hfar a (Or.inr (by unfold SEL_LO at ha; omega))), hsig, ?_, ?_⟩
  · intro k hk
    rw [hfar _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_PK; omega)]; unfold LAYOUT_PK; omega))]
    exact hpk k hk
  · intro k hk
    rw [hfar _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_MSG; omega)]; unfold LAYOUT_MSG; omega))]
    exact hmsg k hk

/-- The contract's loader writes the transmitted signature bytewise at `SIG = 80` (the hypothesis of
    `widen_spec` for `initialState submission .verify (msg, pk, w)`, after the `setReg .x2`). -/
theorem loaded_bytes (X : MachineState) (w : Bytes PUB_BYTES) (sp : Word) :
    ∀ j < PUB_BYTES, ((X.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SIG) (bytes w)).setReg .x2 sp).getByte
      (BitVec.ofNat 64 (80 + j)) = w.extractLsb' (8 * j) 8 := by
  intro i hi
  change (MachineState.writeBytesAsWords X (BitVec.ofNat 64 LAYOUT_SIG) (bytes w)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ w (by decide) (by decide) i hi

end ShrincsGolfCandidate.Bgs4.Machine.VerifyWiden
