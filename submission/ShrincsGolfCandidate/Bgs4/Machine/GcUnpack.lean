import ShrincsGolfCandidate.Bgs4.Machine.SigUnpack

/-!
# Gate carry (`S = 2,880 B`): `unpack_sig` with the `105`-bit slot `40` (`GcUnpack.lean`)

`unpack_sig` walks wire nodes `0..178` (`addi s4, zero, 179`); word `128` (`j vf180`, was `li a0, 0`) jumps to the
appended stub `vf180` (verify words `1176..1190`, `0x2260`), which reads node `179` (Merkle slot `40` = `auth[3][8]`,
`105` raw bits on the wire) into `NARR[179] = gcSplice w 0`, where `w` is the decoded slot value (`decodeSig`), and
returns through `us_ret` with `a0 = 0`. `unpackSig_spec` (gate carry): on `decodeSig sig = some p` the `NARR` view is
`gcSpliceSig p 0`; the appended `vgate` stub (verify word `27`) later ORs the carried `H_msg` gate bits into
`NARR[179]`. Ported from the c681a42f `GcUnpack` (low-16 gate carry).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Wire node `179` (Merkle slot `40`, `105` raw bits) by the appended stub `vf180`

`vf180` reads `48` bits at `wirePos 179` into `a4 = bits << 16`, then `57` bits plus the hi digit into `a5` / `a6`,
writes `NARR[179]` and returns through `us_ret` with `a0 = 0`. So `NARR[179] = gcSplice w 0` for the decoded slot-`40`
value `w`. -/

/-- The gate-carry wire node: the decoded slot-`40` value `lo + d · 2^105` spliced with zero carried bits. -/
def wireNode180 (sig : Bytes S_BYTES) (V : Nat) : Node :=
  gcSplice (ofParts (sig.extractLsb' (wirePos 179) 105) (hdig V (hcount 179))) 0

theorem node105gc_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 128) :
    nodeLo0 (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0) = BitVec.ofNat 64 (sigWin sig pos 48) <<< 16 ∧
    nodeLo1 (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0) =
      BitVec.ofNat 64 (sigWin sig (pos + 48) 57) ||| (BitVec.ofNat 64 d <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0)) = BitVec.ofNat 64 d >>> 7 := by
  have hN := ofParts_toNat (H := 128) (by norm_num) (sig.extractLsb' pos 105) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 105 % 2 ^ 48 = sigWin sig pos 48 := (sigWin_split sig pos 48 57).1
  have s2 : sigWin sig pos 105 / 2 ^ 48 = sigWin sig (pos + 48) 57 := (sigWin_split sig pos 48 57).2
  have hw := sigWin_lt sig pos 105
  have hw48 := sigWin_lt sig pos 48
  have hw57 := sigWin_lt sig (pos + 48) 57
  have hG : (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0).toNat =
      (sigWin sig pos 105 + d * 2 ^ 105) * 2 ^ 16 := by
    unfold gcSplice GC_BITS
    rw [BitVec.toNat_ofNat, hN, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hG, bv_ofNat_shl, BitVec.toNat_ofNat, ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hG, bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw57),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hG]
    congr 1
    omega

/-- `unpack_sig` word `128`: `j vf180`. -/
def usB128j : List (BitVec 32) := (usLit.drop 128).take 1
shrincs_block usS128j := symRun {} usB128j 0x1000#64 5
theorem usI128j : allPcIndep usB128j = true := rfl
theorem usP128j : regFilePreserved [] usS128j.res.st.regs = true := rfl
theorem usM128j : usS128j.res.st.mem = [] := rfl

/-- The appended `vf180` stub (verify words `1176..1190`). -/
def vfLit : List (BitVec 32) := (verifyCode.drop 1176).take 15

abbrev VF : Word := 0x2260#64
abbrev pcV (k : Nat) : Word := VF + BitVec.ofNat 64 (4 * k)

set_option maxRecDepth 100000 in
theorem codeAt_vf : CodeAt verifyImage VF vfLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

def vfB0 : List (BitVec 32) := (vfLit.drop 0).take 2
shrincs_block vfS0 := symRun {} vfB0 0x1000#64 6
theorem vfI0 : allPcIndep vfB0 = true := rfl
theorem vfP0 : regFilePreserved [.x10, .x11] vfS0.res.st.regs = true := rfl
theorem vfM0 : vfS0.res.st.mem = [] := rfl
def vfB3 : List (BitVec 32) := (vfLit.drop 3).take 1
shrincs_block vfS3 := symRun {} vfB3 0x1000#64 5
theorem vfI3 : allPcIndep vfB3 = true := rfl
theorem vfP3 : regFilePreserved [.x14] vfS3.res.st.regs = true := rfl
theorem vfM3 : vfS3.res.st.mem = [] := rfl
def vfB4 : List (BitVec 32) := (vfLit.drop 4).take 2
shrincs_block vfS4 := symRun {} vfB4 0x1000#64 6
theorem vfI4 : allPcIndep vfB4 = true := rfl
theorem vfP4 : regFilePreserved [.x10, .x11] vfS4.res.st.regs = true := rfl
theorem vfM4 : vfS4.res.st.mem = [] := rfl
def vfB8 : List (BitVec 32) := (vfLit.drop 8).take 4
shrincs_block vfS8 := symRun {} vfB8 0x1000#64 8
theorem vfI8 : allPcIndep vfB8 = true := rfl
theorem vfP8 : regFilePreserved [.x6, .x10, .x15, .x16] vfS8.res.st.regs = true := rfl
theorem vfM8 : vfS8.res.st.mem = [] := rfl
def vfB13 : List (BitVec 32) := (vfLit.drop 13).take 2
shrincs_block vfS13 := symRun {} vfB13 0x1000#64 6
theorem vfI13 : allPcIndep vfB13 = true := rfl
theorem vfP13 : regFilePreserved [.x10] vfS13.res.st.regs = true := rfl
theorem vfM13 : vfS13.res.st.mem = [] := rfl

theorem pcV_toNat {k : Nat} (hk : k < 1000) : (pcV k).toNat = 0x2260 + 4 * k := by
  simp only [pcV, VF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem pcV_even {k : Nat} (hk : k < 1000) : pcV k &&& ~~~1#64 = pcV k :=
  and_not1_of_even (by rw [pcV_toNat hk]; omega)

theorem vf_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : vfLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 15)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23040) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcV (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem vf_call_wsn_raw (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : vfLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 15)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (v14 v15 v16 : Word)
    (h14 : u.getReg .x14 = v14) (h15 : u.getReg .x15 = v15) (h16 : u.getReg .x16 = v16) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcV (idx + 1) ∧
      v.getMem (narrW i 0) = v14 ∧ v.getMem (narrW i 8) = v15 ∧ v.getMem (narrW i 16) = v16 ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, m0, m8, m16, hother, hr1⟩ := writeSigNode_spec codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0])
  have hfar : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) →
      v.getMem a = u.getMem a := fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h8 : a ≠ narrW i 8 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h16' : a ≠ narrW i 16 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    exact (hother a h0 h8 h16').trans (hm0 a)
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)],
    by rw [m0, hr0 .x14 (by decide), h14], by rw [m8, hr0 .x15 (by decide), h15],
    by rw [m16, hr0 .x16 (by decide), h16], RegsPreserved.sigCat hr0 hr1, hfar, ?_⟩
  exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h8 : a ≠ narrW i 8 := fun h => by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h16' : a ≠ narrW i 16 := fun h => by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    exact hother a h0 h8 h16')

/-- Steps of the accept tail: `j vf180` (`1`) + `vf180` (`52`) + epilogue (`3`). -/
def US_TAIL : Nat := 56

set_option maxHeartbeats 1000000 in
/-- Accept tail from word `128` after the walk over nodes `0..178`: `vf180` writes `NARR[179] = wireNode180`, then
    the epilogue returns `a0 = 0`. -/
theorem us_tail180_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 128)
    (hinv : WalkInv s0 sig V 179 u) :
    ∃ t, Steps verifyImage u US_TAIL US_TAIL t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 t ∧
      MemEqOutside (usMem (s0.getReg .x2)) s0 t ∧ CtrsAt t V ∧
      (∀ k < 179, NarrAt t k (wireNode sig V k)) ∧ NarrAt t 179 (wireNode180 sig V) := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  -- w128: `j vf180`
  have hst0 := symRun_reloc usS128j usI128j (CodeAt.sub codeAt_us 128 1 (by decide)) u hpc trivial
  set u0 := usS128j.res.st.toState u (usS128j.res.pc.eval u + (pcU 128 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved usP128j u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM128j u _
  have hu0pc : u0.pc = pcV 0 := by simp only [hu0, SymState.toState_pc, usS128j.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- vf 0..1: `a0 = s2`, `a1 = 48`
  have hst1 := symRun_reloc vfS0 vfI0 (CodeAt.sub codeAt_vf 0 2 (by decide)) u0 hu0pc trivial
  set u1 := vfS0.res.st.toState u0 (vfS0.res.pc.eval u0 + (pcV 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10, .x11] u0 u1 := SymState.regsPreserved vfP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil vfM0 u0 _
  have hu1pc : u1.pc = pcV 2 := by simp only [hu1, SymState.toState_pc, vfS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have hu0x18 : u0.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := (hr0 .x18 (by decide)).trans h18
  -- vf 2: `get_bits(wirePos 179, 48)`
  obtain ⟨u2, hs2, hpc2, hx12a, hr2, hm2, hfr2⟩ := vf_call_getbits s0 hsp sig hsig 2 0xc99ff0ef#32 0x1ffc98#21
    rfl rfl (by decide) (by norm_num) u1 hu1pc hfr1 (wirePos 179) 48 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval, hu0x18])
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval] <;> try rfl)
  -- vf 3: `a4 = a2 << 16`
  have hst3 := symRun_reloc vfS3 vfI3 (CodeAt.sub codeAt_vf 3 1 (by decide)) u2 hpc2 trivial
  set u3 := vfS3.res.st.toState u2 (vfS3.res.pc.eval u2 + (pcV 3 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x14] u2 u3 := SymState.regsPreserved vfP3 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil vfM3 u2 _
  have hu3pc : u3.pc = pcV 4 := by simp only [hu3, SymState.toState_pc, vfS3.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x14]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 := by
    simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval, hx12a]
    rfl
  -- vf 4..5: `a0 = s2 + 48`, `a1 = 57`
  have hst4 := symRun_reloc vfS4 vfI4 (CodeAt.sub codeAt_vf 4 2 (by decide)) u3 hu3pc trivial
  set u4 := vfS4.res.st.toState u3 (vfS4.res.pc.eval u3 + (pcV 4 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved vfP4 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil vfM4 u3 _
  have hu4pc : u4.pc = pcV 6 := by simp only [hu4, SymState.toState_pc, vfS4.res, E.eval]; decide
  have hfr4 := hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have hr03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u3 :=
    ((RegsPreserved.sigCat hr1 hr2).sigCat hr3).mono (by decide)
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := (hr03 .x18 (by decide)).trans hu0x18
  -- vf 6: `get_bits(wirePos 179 + 48, 57)`
  obtain ⟨u5, hs5, hpc5, hx12b, hr5, hm5, hfr5⟩ := vf_call_getbits s0 hsp sig hsig 6 0xc89ff0ef#32 0x1ffc88#21
    rfl rfl (by decide) (by norm_num) u4 hu4pc hfr4 (wirePos 179 + 48) 57 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu4, SymState.toState_getReg, vfS4.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu4, SymState.toState_getReg, vfS4.res, RegFile.get, E.eval] <;> try rfl)
  have hr05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u5 :=
    ((hr03.sigCat hr4).sigCat hr5).mono (by decide)
  have hm05 : ∀ a, u5.getMem a = u0.getMem a := fun a =>
    (hm5 a).trans ((hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a))))
  have hu5x19 : u5.getReg .x19 = hidigA (hcount 179) := by
    rw [hr05 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  have hu5x14 : u5.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)
  -- vf 7: `lbu t0, 0(s3)` (the slot-`40` hi digit)
  obtain ⟨u6, hs6, hpc6, hx5, hr6, hm6⟩ := step_lbu codeAt_vf 7 0x0009c283#32 (rd := .x5) (rs := .x19)
    rfl rfl (by decide) u5 hpc5
    (by rw [hu5x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by decide), show hcount 179 = 178 from rfl]; unfold MEMORY_BYTES; omega) (by decide))
  have hfr6 := hfr5.step hsp (c := [.x5]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hd : u6.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount 179)) := by
    rw [hx5, hu5x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 _ _) (by norm_num)),
        getByte_congr hm05, getByte_congr hm0]
    exact hhd (hcount 179) (by decide)
  have hd128 : hdig V (hcount 179) < 128 := by
    have := hdig_lt V (hcount 179); unfold hiRad at this; rw [if_neg (by decide)] at this; omega
  -- vf 8..11: `t1 = t0 << 57`, `a5 = a2 | t1`, `a6 = t0 >> 7`, `a0 = s1`
  have hst7 := symRun_reloc vfS8 vfI8 (CodeAt.sub codeAt_vf 8 4 (by decide)) u6 hpc6 trivial
  set u7 := vfS8.res.st.toState u6 (vfS8.res.pc.eval u6 + (pcV 8 - 0x1000#64)) with hu7
  have hr7 : RegsPreserved [.x6, .x10, .x15, .x16] u6 u7 := SymState.regsPreserved vfP8 u6 _
  have hm7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil vfM8 u6 _
  have hu7pc : u7.pc = pcV 12 := by simp only [hu7, SymState.toState_pc, vfS8.res, E.eval]; decide
  have hfr7 := hfr6.step hsp (c := [.x6, .x10, .x15, .x16]) (by decide) (by decide) hr7 (fun a _ => hm7 a)
  have hu6x12 : u6.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) :=
    (hr6 .x12 (by decide)).trans hx12b
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 179 :=
    (hr6 .x9 (by decide)).trans ((hr05 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9))
  have hu7x15 : u7.getReg .x15 =
      BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) ||| (BitVec.ofNat 64 (hdig V (hcount 179)) <<< 57) := by
    simp only [hu7, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hu6x12, hd]
    rfl
  have hu7x16 : u7.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount 179)) >>> 7 := by
    simp only [hu7, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hd]
    rfl
  have hu7x10 : u7.getReg .x10 = BitVec.ofNat 64 179 := by
    simp only [hu7, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hu6x9] <;> try rfl
  have hu7x14 : u7.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans hu5x14)
  -- vf 12: `write_sig_node(179)`
  obtain ⟨u8, hs8, hpc8, w0, w8, w16, hr8, hfar8, hfr8⟩ := vf_call_wsn_raw s0 hsp 12 0x9e9ff0ef#32 0x1ff9e8#21
    rfl rfl (by decide) (by norm_num) u7 hu7pc hfr7 179 (by decide) hu7x10 _ _ _ hu7x14 hu7x15 hu7x16
  -- vf 13..14: `a0 = 0`, `j us_ret`
  have hst9 := symRun_reloc vfS13 vfI13 (CodeAt.sub codeAt_vf 13 2 (by decide)) u8 hpc8 trivial
  set u9 := vfS13.res.st.toState u8 (vfS13.res.pc.eval u8 + (pcV 13 - 0x1000#64)) with hu9
  have hr9 : RegsPreserved [.x10] u8 u9 := SymState.regsPreserved vfP13 u8 _
  have hm9 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil vfM13 u8 _
  have hu9pc : u9.pc = pcU 131 := by simp only [hu9, SymState.toState_pc, vfS13.res, E.eval]; decide
  have hfr9 := hfr8.step hsp (c := [.x10]) (by decide) (by decide) hr9 (fun a _ => hm9 a)
  have hu9x10 : u9.getReg .x10 = 0#64 := by
    simp only [hu9, SymState.toState_getReg, vfS13.res, RegFile.get, E.eval] <;> try rfl
  -- epilogue (`us_ret`, words `131..133`)
  obtain ⟨t, hs10, hpc10, hx10, hx1, hx2, hr10, hm10⟩ := us_epi s0 hsp u9 hfr9 usS119 usI119 (by decide) hu9pc
    (by simp only [usS119.res, E.eval]; decide)
    (by simp only [Result.obligs, usS119.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM119
  have hfar : ∀ a : Word, (a.toNat < 0x4660 ∨ 0x4678 ≤ a.toNat) → t.getMem a = u.getMem a := fun a ha => by
    rw [hm10, hm9, hfar8 a (by omega), hm7, hm6, hm05, hm0]
  refine ⟨t, Steps.of_eq ((((((((((hst0.trans hst1).trans hs2).trans hst3).trans hst4).trans hs5).trans hs6).trans
      hst7).trans hs8).trans hst9).trans hs10) rfl rfl, hpc10, ?_, hx1, hx2, hr10,
    fun a ha => (hm10 a).trans (hfr9.mem a ha), fun l hl => ?_, fun k hk => ?_, ?_⟩
  · rw [hx10]; simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval]; exact hu9x10
  · rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hsame : ∀ off < 24, t.getMem (narrW k off) = u.getMem (narrW k off) := fun off hoff =>
      hfar _ (Or.inl (by rw [narrW_toNat (by unfold N_NARR; omega) (by omega)]; omega))
    obtain ⟨e0, e8, e16⟩ := hn k hk
    exact ⟨(hsame 0 (by norm_num)).trans e0, (hsame 8 (by norm_num)).trans e8, (hsame 16 (by norm_num)).trans e16⟩
  · have hr := node105gc_regs sig (wirePos 179) (hdig V (hcount 179)) hd128
    have e0 : t.getMem (narrW 179 0) = u8.getMem (narrW 179 0) := by rw [hm10, hm9]
    have e8 : t.getMem (narrW 179 8) = u8.getMem (narrW 179 8) := by rw [hm10, hm9]
    have e16 : t.getMem (narrW 179 16) = u8.getMem (narrW 179 16) := by rw [hm10, hm9]
    unfold wireNode180
    exact ⟨by rw [e0, w0, hr.1], by rw [e8, w8, hr.2.1], by rw [e16, w16, hr.2.2]⟩

/-- `narrNodeOf` of a gate-carry splice: only node `179` (Merkle slot `40`) changes. -/
theorem narrNodeOf_gcSpliceSig (p : ParsedSig) (c i : Nat) :
    narrNodeOf (gcSpliceSig p c) i = if i = 179 then gcSplice (narrNodeOf p 179) c else narrNodeOf p i := by
  by_cases h180 : i = 179
  · subst h180; rw [if_pos rfl]; rfl
  · rw [if_neg h180]
    unfold narrNodeOf
    split_ifs with h1 h2 h3 h4 <;> try rfl
    simp only [gcSpliceSig]
    split_ifs with h5
    · exfalso; simp only [GC_SLOT] at h5; omega
    · rfl

/-- The decoded slot-`40` value from the wire (`105` raw bits at `wirePos 179` and SMALL hi digit `hcount 179`). -/
theorem decodeSig_node180 {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    narrNodeOf p 179 =
      ofParts (sig.extractLsb' (wirePos 179) 105) (hdig (sig.toNat % 2 ^ 1174) (hcount 179)) := by
  obtain ⟨ds, hds, hpad, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1174 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  have e : narrNodeOf p 179 = p.merkle ⟨40, by unfold MERKLE_SLOTS; omega⟩ := by
    unfold narrNodeOf; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  rw [e, hmk, if_pos (show (⟨40, by unfold MERKLE_SLOTS; omega⟩ : Fin MERKLE_SLOTS).val = GC_SLOT from rfl)]
  show ofParts (sig.extractLsb' 22934 105) ((FracCodec.decode smallRadices V).getD 182 0) = _
  rw [show (182 : Nat) = 4 + 178 from rfl, decode_small_hi V (by omega)]
  rfl

/-- Steps / cycles of `unpack_sig` on the accept path (gate carry: walk `0..178` + `vf180` tail; reject paths: pad
    `26 / 26`, `SMALL ≥ ∏` `18,844 / 31,006`). -/
def US_STEPS : Nat := 30346
def US_CYCLES : Nat := 42508

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (gate carry, verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAt t (gcSpliceSig p 0)` (node `179` holds the decoded
    slot-`40` value shifted up by the `16` carried bits) and `CTRS[1 + l] = p.ctrsHt l`, in exactly
    `30,346` steps / `42,508` cycles (always `≤`). Only `usMem sp` and `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (gcSpliceSig p 0) ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1174 with hV
  have hregs : ∀ v : MachineState, v.getReg .x1 = s.getReg .x1 → v.getReg .x2 = s.getReg .x2 →
      RegsPreserved usClob s v → RegsPreserved unpackSigClob s v := by
    intro v h1 h2 hr r hr'
    by_cases e1 : r = .x1
    · subst e1; exact h1
    · by_cases e2 : r = .x2
      · subst e2; exact h2
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
                       tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) sig hsig hsp
  by_cases hpad : sig.getLsbD 23039 = true
  · rw [if_pos hpad] at hpc0
    obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_ret_fail s hsp t0 hpc0 hfr0
    have hnone := decodeSig_pad hpad
    refine ⟨t, 26, 26, Steps.of_eq (hs0.trans hs1) rfl rfl, by unfold US_STEPS; norm_num,
      by unfold US_CYCLES; norm_num, hpc1, hregs t hx1 hx2 hr1, hmemF t0 t hfr0 hm1, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp
  · have hpad' : sig.getLsbD 23039 = false := by simpa using hpad
    rw [if_neg hpad] at hpc0
    obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
    have hV1174 : V < 2 ^ 1174 := Nat.mod_lt _ (by positivity)
    have hinv2 : CtrInv s V 0 t1 := by
      refine ⟨h9, ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, hl1, ?_⟩, fun k hk => by omega,
        hfr1⟩
      rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1174 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
      simp [ctrProd]
    obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
    obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hct5, hfr5⟩ :=
      us_chunks s hsp V t2 hpc2 hinv2'
    obtain ⟨t6, hs6, hpc6, hm6, hr6, hfr6⟩ := us_zq s hsp ls5 hlen5 t5 hpc5 hla5 hfr5
    have hzero : FracCodec.ofLimbs ls5 = 0 ↔ V < smallRadices.prod := by
      rw [hval5, Nat.div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exfalso; have := FracCodec.prod_pos smallRadices_pos; omega
        · exact h
      · intro h; exact Or.inr h
    by_cases hz : FracCodec.ofLimbs ls5 = 0
    · rw [if_pos hz] at hpc6
      obtain ⟨t7, hs7, hpc7, hinv7⟩ := us_walk s hsp sig hsig V t6 hpc6
        (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
      obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hmem8, hct8, hn8, h180⟩ :=
        us_tail180_ok s hsp sig hsig V t7 hpc7 hinv7
      have hlt := hzero.mp hz
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs8
      refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc8, hregs t hx1 hx2 hr8,
        hmem8, ?_, ?_⟩
      · intro hnone
        exfalso
        unfold decodeSig at hnone
        rw [if_pos hpad', extract0_toNat, ← hV] at hnone
        cases hd : FracCodec.decodeChecked smallRadices V with
        | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
        | some ds => rw [hd] at hnone; simp at hnone
      · intro p hp
        obtain ⟨_, _, hwire, hctrs⟩ := decodeSig_wire hp
        refine ⟨rfl, rfl, hx10, fun i hi => ?_, fun l => ?_⟩
        · rw [narrNodeOf_gcSpliceSig]
          by_cases h179 : i = 179
          · subst h179
            rw [if_pos rfl, decodeSig_node180 hp]
            exact h180
          · rw [if_neg h179, hwire i (by unfold N_NARR at hi; omega)]
            exact hn8 i (by unfold N_NARR at hi; omega)
        · rw [hct8 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
    · rw [if_neg hz] at hpc6
      obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
      have hnone : decodeSig sig = none := decodeSig_big hpad' (by
        have := mt hzero.mpr hz; omega)
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs8
      refine ⟨t, 18844, 31006, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
        hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
      intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (gcSpliceSig p 0) ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
