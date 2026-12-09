import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` Weighted-Rank Search Wrapper Proof (`W2826Search.lean`)

`CODE_cw_wsearch_body` (25 instructions, appended after the last routine of the sign and verify
images; word 25 of each image's copy is `jal zero, unrank_cw`). For all 3 shapes `sh < 3` it maps
a rank `r` to the index `i` with `cum i ≤ r < cum (i + 1)` by binary search over a `u16` cumulative
table in RODATA, writes `i` to `x11`, and falls through to the tail jump.
The search keeps `cum lo ≤ r < cum hi` and stops at `hi = lo + 1`, so the result is the LARGEST
`i` with `cum i ≤ r`; zero-weight entries are never returned.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.W2826Search

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Search body: words `0..24` of `cw_wsearch` (identical in the sign and verify images). -/
def CODE_cw_wsearch_body : List (BitVec 32) := [
  0x01000337#32, 0xb1830313#32, 0x13700e13#32, 0x00050e63#32, 0x27030313#32, 0x0a700e13#32, 0x00100293#32, 0x00550663#32,
  0x15030313#32, 0x08f00e13#32, 0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32,
  0x001e9f13#32, 0x01e30f33#32, 0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32,
  0x00038593#32
]

/-- Registers the search may write (a subset of `unrankCwClob`). -/
def wsClob : List Reg := [.x5, .x6, .x7, .x11, .x28, .x29, .x30, .x31]

/-- Table base for shape `sh < 3`: `DATA_BASE + 0x418` (r0, 312), `+ 0x688` (mid, 168), `+ 0x7d8` (r11, 144). -/
def wsTab (sh : Nat) : Word :=
  if sh = 0 then 0xfffb18#64 else if sh = 1 then 0xfffd88#64 else 0xfffed8#64

/-- Number of table intervals (`N`): 311 for shape 0, 167 for shape 1, 143 for shape 2. -/
def wsN (sh : Nat) : Nat :=
  if sh = 0 then 311 else if sh = 1 then 167 else 143

private def wsB0 : List (BitVec 32) := CODE_cw_wsearch_body.take 4
private def wsB1 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 4).take 4
private def wsB2 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 8).take 2
private def wsB3 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 10).take 2
private def wsL0 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 12).take 2
private def wsL1 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 14).take 4
private def wsL2 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 19).take 1
private def wsL3 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 20).take 2
private def wsL4 : List (BitVec 32) := (CODE_cw_wsearch_body.drop 22).take 2
private def wsF  : List (BitVec 32) := (CODE_cw_wsearch_body.drop 24).take 1

shrincs_block wsSym0 := symRun {} wsB0 0x1000#64 8
shrincs_block wsSym1 := symRun {} wsB1 0x1000#64 8
shrincs_block wsSym2 := symRun {} wsB2 0x1000#64 4
shrincs_block wsSym3 := symRun {} wsB3 0x1000#64 4
shrincs_block wsSymL0 := symRun {} wsL0 0x1000#64 4
shrincs_block wsSymL1 := symRun {} wsL1 0x1000#64 8
shrincs_block wsSymL2 := symRun {} wsL2 0x1000#64 4
shrincs_block wsSymL3 := symRun {} wsL3 0x1000#64 4
shrincs_block wsSymL4 := symRun {} wsL4 0x1000#64 4
shrincs_block wsSymF  := symRun {} wsF  0x1000#64 4

private theorem wsIndep0 : allPcIndep wsB0 = true := rfl
private theorem wsIndep1 : allPcIndep wsB1 = true := rfl
private theorem wsIndep2 : allPcIndep wsB2 = true := rfl
private theorem wsIndep3 : allPcIndep wsB3 = true := rfl
private theorem wsIndepL0 : allPcIndep wsL0 = true := rfl
private theorem wsIndepL1 : allPcIndep wsL1 = true := rfl
private theorem wsIndepL2 : allPcIndep wsL2 = true := rfl
private theorem wsIndepL3 : allPcIndep wsL3 = true := rfl
private theorem wsIndepL4 : allPcIndep wsL4 = true := rfl
private theorem wsIndepF  : allPcIndep wsF  = true := rfl

private theorem wsMem0 : wsSym0.res.st.mem = [] := rfl
private theorem wsMem1 : wsSym1.res.st.mem = [] := rfl
private theorem wsMem2 : wsSym2.res.st.mem = [] := rfl
private theorem wsMem3 : wsSym3.res.st.mem = [] := rfl
private theorem wsMemL0 : wsSymL0.res.st.mem = [] := rfl
private theorem wsMemL1 : wsSymL1.res.st.mem = [] := rfl
private theorem wsMemL2 : wsSymL2.res.st.mem = [] := rfl
private theorem wsMemL3 : wsSymL3.res.st.mem = [] := rfl
private theorem wsMemL4 : wsSymL4.res.st.mem = [] := rfl
private theorem wsMemF  : wsSymF.res.st.mem  = [] := rfl

private theorem wsPres0 : regFilePreserved [.x6, .x28] wsSym0.res.st.regs = true := rfl
private theorem wsPres1 : regFilePreserved [.x5, .x6, .x28] wsSym1.res.st.regs = true := rfl
private theorem wsPres2 : regFilePreserved [.x6, .x28] wsSym2.res.st.regs = true := rfl
private theorem wsPres3 : regFilePreserved [.x7, .x31] wsSym3.res.st.regs = true := rfl
private theorem wsPresL0 : regFilePreserved [.x29] wsSymL0.res.st.regs = true := rfl
private theorem wsPresL1 : regFilePreserved [.x29, .x30] wsSymL1.res.st.regs = true := rfl
private theorem wsPresL2 : regFilePreserved [] wsSymL2.res.st.regs = true := rfl
private theorem wsPresL3 : regFilePreserved [.x7] wsSymL3.res.st.regs = true := rfl
private theorem wsPresL4 : regFilePreserved [.x28] wsSymL4.res.st.regs = true := rfl
private theorem wsPresF  : regFilePreserved [.x11] wsSymF.res.st.regs = true := rfl

/-- One `lhu` step (zero-extended halfword load). -/
theorem Steps.of_lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem ws_shr1 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> (1 : Nat) = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

/-- Binary-search loop (`[12..23]`): from `cum lo ≤ r < cum hi`, `lo < hi ≤ N`, `hi - lo ≤ 2^kf`,
    reaches `found` (`[24]`) with `x7 = i`, `cum i ≤ r < cum (i+1)`, in at most `10 kf + 2` steps. -/
theorem ws_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_cw_wsearch_body)
    (tab : Word) (N : Nat) (cum : Nat → Nat) (r : Nat) (hr64 : r < 2 ^ 64) (hN : N < 2 ^ 32)
    (hval : ∀ k ≤ N, accessValid (tab + BitVec.ofNat 64 (2 * k)) 2 = true)
    (hcum16 : ∀ k ≤ N, cum k < 2 ^ 16) :
    ∀ (kf lo hi : Nat) (s : MachineState),
      lo < hi → hi ≤ N → hi - lo ≤ 2 ^ kf → cum lo ≤ r → r < cum hi →
      (∀ k ≤ N, (s.getHalfword (tab + BitVec.ofNat 64 (2 * k))).toNat = cum k) →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x6 = tab → s.getReg .x7 = BitVec.ofNat 64 lo → s.getReg .x28 = BitVec.ofNat 64 hi →
      s.getReg .x31 = 1#64 → s.getReg .x11 = BitVec.ofNat 64 r →
      ∃ t : MachineState, ∃ n : Nat, n ≤ 10 * kf + 2 ∧ Steps image s n n t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        (∃ i, lo ≤ i ∧ i < hi ∧ cum i ≤ r ∧ r < cum (i + 1) ∧ t.getReg .x7 = BitVec.ofNat 64 i) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro kf
  induction kf with
  | zero =>
    intro lo hi s hlh hhN hw hclo hrhi htab hpc h6 h7 h28 h31 h11
    have hone : hi = lo + 1 := by simp at hw; omega
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) wsL0 := by
      simpa [wsL0] using CodeAt.sub hcode 12 2 (by decide)
    have hst := symRun_reloc wsSymL0 wsIndepL0 hsub0 s hpc (by simp [Result.obligs, wsSymL0.res, Oblig.all])
    set u := wsSymL0.res.st.toState s _ with hu
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [hu, SymState.toState_pc, wsSymL0.res, E.eval, CmpOp.eval, RegFile.get, BinOp.eval, h7, h28, h31]
      rw [bv_ofNat_sub (by omega) (by omega), hone, show lo + 1 - lo = 1 by omega]
      exact bv_reloc_off base _ _ _ rfl
    have hp : RegsPreserved [.x29] s u := SymState.regsPreserved wsPresL0 s _
    refine ⟨u, _, by simp [wsSymL0.res], hst, hupc, ⟨lo, le_rfl, by omega, hclo, by rw [← hone]; exact hrhi, ?_⟩,
      hp.mono (by decide), SymState.memEq_of_nil wsMemL0 s _⟩
    rw [hp .x7 (by decide), h7]
  | succ kf ih =>
    intro lo hi s hlh hhN hw hclo hrhi htab hpc h6 h7 h28 h31 h11
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) wsL0 := by
      simpa [wsL0] using CodeAt.sub hcode 12 2 (by decide)
    have hst0 := symRun_reloc wsSymL0 wsIndepL0 hsub0 s hpc (by simp [Result.obligs, wsSymL0.res, Oblig.all])
    set u0 := wsSymL0.res.st.toState s _ with hu0
    have hp0 : RegsPreserved [.x29] s u0 := SymState.regsPreserved wsPresL0 s _
    have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil wsMemL0 s _
    have hsubw : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = BitVec.ofNat 64 (hi - lo) :=
      bv_ofNat_sub (by omega) (by omega)
    by_cases hone : hi - lo = 1
    · have hupc : u0.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [hu0, SymState.toState_pc, wsSymL0.res, E.eval, CmpOp.eval, RegFile.get, BinOp.eval, h7, h28, h31]
        rw [hsubw, hone]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨u0, _, by simp [wsSymL0.res], hst0, hupc,
        ⟨lo, le_rfl, by omega, hclo, by rw [show lo + 1 = hi by omega]; exact hrhi, ?_⟩,
        hp0.mono (by decide), hm0⟩
      rw [hp0 .x7 (by decide), h7]
    · have hne : BitVec.ofNat 64 (hi - lo) ≠ 1#64 := by
        intro h; apply hone
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
      have hupc0 : u0.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [hu0, SymState.toState_pc, wsSymL0.res, E.eval, CmpOp.eval, RegFile.get, BinOp.eval, h7, h28, h31]
        rw [hsubw, if_neg (by simpa using hne)]
        exact bv_reloc_off base _ _ _ rfl
      -- `[14..17]` mid and table address
      have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) wsL1 := by
        simpa [wsL1] using CodeAt.sub hcode 14 4 (by decide)
      have hst1 := symRun_reloc wsSymL1 wsIndepL1 hsub1 u0 hupc0 (by simp [Result.obligs, wsSymL1.res, Oblig.all])
      set u1 := wsSymL1.res.st.toState u0 _ with hu1
      have hp1 : RegsPreserved [.x29, .x30] u0 u1 := SymState.regsPreserved wsPresL1 u0 _
      have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wsMemL1, hm0]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [hu1, SymState.toState_pc, wsSymL1.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      set mid := (lo + hi) / 2 with hmid
      have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 lo := by rw [hp0 .x7 (by decide), h7]
      have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 hi := by rw [hp0 .x28 (by decide), h28]
      have hu0_6 : u0.getReg .x6 = tab := by rw [hp0 .x6 (by decide), h6]
      have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 mid := by
        simp only [hu1, SymState.toState_getReg, wsSymL1.res, RegFile.get, E.eval, BinOp.eval, hu0_7, hu0_28]
        rw [bv_ofNat_add, show (1#64 : Word).toNat % 64 = 1 from rfl, ws_shr1 _ (by omega)]
      have hu1_30 : u1.getReg .x30 = tab + BitVec.ofNat 64 (2 * mid) := by
        simp only [hu1, SymState.toState_getReg, wsSymL1.res, RegFile.get, E.eval, BinOp.eval, hu0_7, hu0_28, hu0_6]
        rw [bv_ofNat_add, show (1#64 : Word).toNat % 64 = 1 from rfl, ws_shr1 _ (by omega)]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      -- `[18]` lhu x30, 0(x30)
      have hf18 : fetch image u1 = some (.base (.LHU .x30 .x30 0#12)) := by
        rw [CodeAt.fetch_at hcode 18 0x000f5f03#32 rfl u1 hu1pc]; rfl
      have hmid_le : mid ≤ N := by omega
      have hv18 : accessValid (u1.getReg .x30 + signExtend12 0#12) 2 = true := by
        rw [hu1_30, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact hval mid hmid_le
      have hst18 := Steps.of_lhu hf18 hv18
      set u2 := (u1.setReg .x30 ((u1.getHalfword (u1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
      have hm2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
        rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hm1]
      have hp2 : RegsPreserved [.x30] u1 u2 := fun reg hreg => by
        rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp))]
      have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (cum mid) := by
        rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_30,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hh : (u1.getHalfword (tab + BitVec.ofNat 64 (2 * mid))).toNat = cum mid := by
          rw [← htab mid hmid_le]; simp only [MachineState.getHalfword, hm1]
        rw [hh]
      have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 r := by
        rw [hp2 .x11 (by decide), hp1 .x11 (by decide), hp0 .x11 (by decide), h11]
      -- `[19]` bltu x11, x30 -> gohi `[22]`
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wsL2 := by
        simpa [wsL2] using CodeAt.sub hcode 19 1 (by decide)
      have hst2 := symRun_reloc wsSymL2 wsIndepL2 hsub2 u2 hu2pc (by simp [Result.obligs, wsSymL2.res, Oblig.all])
      set u3 := wsSymL2.res.st.toState u2 _ with hu3
      have hp3 : RegsPreserved [] u2 u3 := SymState.regsPreserved wsPresL2 u2 _
      have hm3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wsMemL2, hm2]
      have hult : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (cum mid)) = decide (r < cum mid) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt (by have := hcum16 mid hmid_le; omega)]
      have hregs3 : ∀ reg, u3.getReg reg = u2.getReg reg := fun reg => hp3 reg (by simp)
      have hreach : ∀ (lo' hi' : Nat) (v : MachineState) (nv : Nat),
          Steps image s nv nv v → nv = 10 → v.pc = base + BitVec.ofNat 64 (4 * 12) →
          lo' < hi' → hi' ≤ N → hi' - lo' ≤ 2 ^ kf → cum lo' ≤ r → r < cum hi' → lo ≤ lo' → hi' ≤ hi →
          v.getReg .x6 = tab → v.getReg .x7 = BitVec.ofNat 64 lo' → v.getReg .x28 = BitVec.ofNat 64 hi' →
          v.getReg .x31 = 1#64 → v.getReg .x11 = BitVec.ofNat 64 r →
          RegsPreserved [.x7, .x28, .x29, .x30] s v → (∀ a, v.getMem a = s.getMem a) →
          ∃ t : MachineState, ∃ n : Nat, n ≤ 10 * (kf + 1) + 2 ∧ Steps image s n n t ∧
            t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
            (∃ i, lo ≤ i ∧ i < hi ∧ cum i ≤ r ∧ r < cum (i + 1) ∧ t.getReg .x7 = BitVec.ofNat 64 i) ∧
            RegsPreserved [.x7, .x28, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
        intro lo' hi' v nv hsv hnv hvpc hlh' hhN' hw' hclo' hrhi' hlo' hhi' hv6 hv7 hv28 hv31 hv11 hpv hmv
        obtain ⟨t, n, hn, hst, htpc, ⟨i, hi1, hi2, hi3, hi4, hi5⟩, hpt, hmt⟩ :=
          ih lo' hi' v hlh' hhN' hw' hclo' hrhi' (fun k hk => by rw [← htab k hk]; simp only [MachineState.getHalfword, hmv])
            hvpc hv6 hv7 hv28 hv31 hv11
        exact ⟨t, nv + n, by omega, hsv.trans hst, htpc, ⟨i, by omega, by omega, hi3, hi4, hi5⟩,
          hpv.trans hpt (fun _ h => h) (fun _ h => h), fun a => (hmt a).trans (hmv a)⟩
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      by_cases hlt : r < cum mid
      · -- gohi: hi := mid
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
          simp only [hu3, SymState.toState_pc, wsSymL2.res, E.eval, CmpOp.eval, RegFile.get, hu2_11, hu2_30, hult,
            decide_eq_true hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) wsL4 := by
          simpa [wsL4] using CodeAt.sub hcode 22 2 (by decide)
        have hst4 := symRun_reloc wsSymL4 wsIndepL4 hsub4 u3 hu3pc (by simp [Result.obligs, wsSymL4.res, Oblig.all])
        set u4 := wsSymL4.res.st.toState u3 _ with hu4
        have hp4 : RegsPreserved [.x28] u3 u4 := SymState.regsPreserved wsPresL4 u3 _
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu4, SymState.toState_pc, wsSymL4.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 mid := by
          simp only [hu4, SymState.toState_getReg, wsSymL4.res, RegFile.get, E.eval, BinOp.eval]
          rw [hregs3 .x29, hp2 .x29 (by decide), hu1_29]
        have hsteps : Steps image s 10 10 u4 :=
          Steps.of_eq (hst0.trans (hst1.trans (hst18.trans (hst2.trans hst4))))
            (by simp [wsSymL0.res, wsSymL1.res, wsSymL2.res, wsSymL4.res])
            (by simp [wsSymL0.res, wsSymL1.res, wsSymL2.res, wsSymL4.res])
        exact hreach lo mid u4 10 hsteps rfl hu4pc hmid_lo (by omega) (by omega) hclo hlt le_rfl (by omega)
          (by rw [hp4 .x6 (by decide), hregs3 .x6, hp2 .x6 (by decide), hp1 .x6 (by decide), hu0_6])
          (by rw [hp4 .x7 (by decide), hregs3 .x7, hp2 .x7 (by decide), hp1 .x7 (by decide), hu0_7])
          hu4_28
          (by rw [hp4 .x31 (by decide), hregs3 .x31, hp2 .x31 (by decide), hp1 .x31 (by decide), hp0 .x31 (by decide), h31])
          (by rw [hp4 .x11 (by decide), hregs3 .x11, hu2_11])
          (fun reg hreg => by
            rw [hp4 reg (fun h => hreg (by simp at h; subst h; simp)), hregs3 reg,
              hp2 reg (fun h => hreg (by simp at h; subst h; simp)), hp1 reg (fun h => hreg (by simp at h; rcases h with rfl | rfl <;> simp)),
              hp0 reg (fun h => hreg (by simp at h; subst h; simp))])
          (fun a => by rw [SymState.memEq_of_nil wsMemL4, hm3])
      · -- lo := mid
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 20) := by
          simp only [hu3, SymState.toState_pc, wsSymL2.res, E.eval, CmpOp.eval, RegFile.get, hu2_11, hu2_30, hult,
            decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) wsL3 := by
          simpa [wsL3] using CodeAt.sub hcode 20 2 (by decide)
        have hst3 := symRun_reloc wsSymL3 wsIndepL3 hsub3 u3 hu3pc (by simp [Result.obligs, wsSymL3.res, Oblig.all])
        set u4 := wsSymL3.res.st.toState u3 _ with hu4
        have hp4 : RegsPreserved [.x7] u3 u4 := SymState.regsPreserved wsPresL3 u3 _
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu4, SymState.toState_pc, wsSymL3.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 mid := by
          simp only [hu4, SymState.toState_getReg, wsSymL3.res, RegFile.get, E.eval, BinOp.eval]
          rw [hregs3 .x29, hp2 .x29 (by decide), hu1_29]
        have hsteps : Steps image s 10 10 u4 :=
          Steps.of_eq (hst0.trans (hst1.trans (hst18.trans (hst2.trans hst3))))
            (by simp [wsSymL0.res, wsSymL1.res, wsSymL2.res, wsSymL3.res])
            (by simp [wsSymL0.res, wsSymL1.res, wsSymL2.res, wsSymL3.res])
        exact hreach mid hi u4 10 hsteps rfl hu4pc hmid_hi hhN (by omega) (by omega) hrhi (by omega) le_rfl
          (by rw [hp4 .x6 (by decide), hregs3 .x6, hp2 .x6 (by decide), hp1 .x6 (by decide), hu0_6])
          hu4_7
          (by rw [hp4 .x28 (by decide), hregs3 .x28, hp2 .x28 (by decide), hp1 .x28 (by decide), hu0_28])
          (by rw [hp4 .x31 (by decide), hregs3 .x31, hp2 .x31 (by decide), hp1 .x31 (by decide), hp0 .x31 (by decide), h31])
          (by rw [hp4 .x11 (by decide), hregs3 .x11, hu2_11])
          (fun reg hreg => by
            rw [hp4 reg (fun h => hreg (by simp at h; subst h; simp)), hregs3 reg,
              hp2 reg (fun h => hreg (by simp at h; subst h; simp)), hp1 reg (fun h => hreg (by simp at h; rcases h with rfl | rfl <;> simp)),
              hp0 reg (fun h => hreg (by simp at h; subst h; simp))])
          (fun a => by rw [SymState.memEq_of_nil wsMemL3, hm3])

private theorem ws_tab_valid (sh : Nat) (hsh : sh < 3) (k : Nat) (hk : k ≤ wsN sh) :
    accessValid (wsTab sh + BitVec.ofNat 64 (2 * k)) 2 = true := by
  have hN : wsN sh ≤ 311 := by unfold wsN; split <;> (try split) <;> omega
  have hT : (wsTab sh).toNat ≤ 0xfffed8 ∧ (wsTab sh).toNat % 2 = 0 ∧ (wsTab sh).toNat + 2 * wsN sh + 2 ≤ 0x1000000 := by
    rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide
  have hadd : (wsTab sh + BitVec.ofNat 64 (2 * k)).toNat = (wsTab sh).toNat + 2 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_nat _ 2 (by rw [hadd]; unfold MEMORY_BYTES; omega) (by rw [hadd]; omega)

/-- Weighted-rank search (`[0..24]`, ending at the tail jump `[25]`), unified for all shapes `sh < 3`. -/
theorem cwWSearch_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_cw_wsearch_body)
    (cum : Nat → Nat → Nat)
    (s : MachineState) (hpc : s.pc = base)
    (sh r : Nat) (hsh : sh < 3) (hr64 : r < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 r)
    (htab : ∀ k ≤ wsN sh, (s.getHalfword (wsTab sh + BitVec.ofNat 64 (2 * k))).toNat = cum sh k)
    (hcum16 : ∀ k ≤ wsN sh, cum sh k < 2 ^ 16)
    (hcum0 : cum sh 0 = 0)
    (hrW : r < cum sh (wsN sh)) :
    ∃ t : MachineState, ∃ n : Nat, n ≤ 105 ∧ Steps image s n n t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
      (∃ i, i < wsN sh ∧ cum sh i ≤ r ∧ r < cum sh (i + 1) ∧ t.getReg .x11 = BitVec.ofNat 64 i) ∧
      RegsPreserved wsClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  -- `[0..3]`: x6 = TAB0, x28 = 311, branch on sh = 0 -> [10]
  have hsub0 : CodeAt image base wsB0 := by simpa [wsB0] using CodeAt.sub hcode 0 4 (by decide)
  have hst0 := symRun_reloc wsSym0 wsIndep0 hsub0 s hpc (by simp [Result.obligs, wsSym0.res, Oblig.all])
  set u0 := wsSym0.res.st.toState s _ with hu0
  have hp0 : RegsPreserved [.x6, .x28] s u0 := SymState.regsPreserved wsPres0 s _
  have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil wsMem0 s _
  have hu0_6 : u0.getReg .x6 = 0xfffb18#64 := by
    simp only [hu0, SymState.toState_getReg, wsSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu0_28 : u0.getReg .x28 = 311#64 := by
    simp only [hu0, SymState.toState_getReg, wsSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 sh := by rw [hp0 .x10 (by decide), ha0]
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 r := by rw [hp0 .x11 (by decide), ha1]
  -- reach the loop head `[12]` with x6 = wsTab sh, x28 = wsN sh, x7 = 0, x31 = 1
  have hhead : ∃ v : MachineState, ∃ nv : Nat, nv ≤ 12 ∧ Steps image s nv nv v ∧
      v.pc = base + BitVec.ofNat 64 (4 * 12) ∧ v.getReg .x6 = wsTab sh ∧
      v.getReg .x28 = BitVec.ofNat 64 (wsN sh) ∧ v.getReg .x7 = BitVec.ofNat 64 0 ∧
      v.getReg .x31 = 1#64 ∧ v.getReg .x11 = BitVec.ofNat 64 r ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x31] s v ∧ (∀ a, v.getMem a = s.getMem a) := by
    have hB3 : ∀ (w : MachineState) (nw : Nat), Steps image s nw nw w → nw ≤ 10 →
        w.pc = base + BitVec.ofNat 64 (4 * 10) → w.getReg .x6 = wsTab sh →
        w.getReg .x28 = BitVec.ofNat 64 (wsN sh) → w.getReg .x11 = BitVec.ofNat 64 r →
        RegsPreserved [.x5, .x6, .x28] s w → (∀ a, w.getMem a = s.getMem a) →
        ∃ v : MachineState, ∃ nv : Nat, nv ≤ 12 ∧ Steps image s nv nv v ∧
          v.pc = base + BitVec.ofNat 64 (4 * 12) ∧ v.getReg .x6 = wsTab sh ∧
          v.getReg .x28 = BitVec.ofNat 64 (wsN sh) ∧ v.getReg .x7 = BitVec.ofNat 64 0 ∧
          v.getReg .x31 = 1#64 ∧ v.getReg .x11 = BitVec.ofNat 64 r ∧
          RegsPreserved [.x5, .x6, .x7, .x28, .x31] s v ∧ (∀ a, v.getMem a = s.getMem a) := by
      intro w nw hsw hnw hwpc hw6 hw28 hw11 hpw hmw
      have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) wsB3 := by
        simpa [wsB3] using CodeAt.sub hcode 10 2 (by decide)
      have hst3 := symRun_reloc wsSym3 wsIndep3 hsub3 w hwpc (by simp [Result.obligs, wsSym3.res, Oblig.all])
      set v := wsSym3.res.st.toState w _ with hv
      have hp3 : RegsPreserved [.x7, .x31] w v := SymState.regsPreserved wsPres3 w _
      refine ⟨v, nw + 2, by omega, Steps.of_eq (hsw.trans hst3) (by simp [wsSym3.res]) (by simp [wsSym3.res]),
        ?_, by rw [hp3 .x6 (by decide), hw6], by rw [hp3 .x28 (by decide), hw28], ?_, ?_,
        by rw [hp3 .x11 (by decide), hw11],
        hpw.trans hp3 (by decide) (by decide),
        fun a => by rw [SymState.memEq_of_nil wsMem3, hmw]⟩
      · simp only [hv, SymState.toState_pc, wsSym3.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hv, SymState.toState_getReg, wsSym3.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [hv, SymState.toState_getReg, wsSym3.res, RegFile.get, E.eval, BinOp.eval]
    by_cases h0 : sh = 0
    · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu0, SymState.toState_pc, wsSym0.res, E.eval, CmpOp.eval, RegFile.get, ha0, h0]
        rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, if_pos rfl]
        exact bv_reloc_eq base _ _ rfl
      exact hB3 u0 4 (Steps.of_eq hst0 (by simp [wsSym0.res]) (by simp [wsSym0.res])) (by omega) hu0pc
        (by rw [hu0_6, h0]; rfl) (by rw [hu0_28, h0]; rfl) hu0_11 (hp0.mono (by decide)) hm0
    · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 4) := by
        have hne0 : (BitVec.ofNat 64 sh == 0#64) = false := by
          rcases (show sh = 1 ∨ sh = 2 by omega) with rfl | rfl <;> rfl
        simp only [hu0, SymState.toState_pc, wsSym0.res, E.eval, CmpOp.eval, RegFile.get, ha0, hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq base _ _ rfl
      -- `[4..7]`: x6 += 624, x28 = 167, x5 = 1, beq x10, x5 -> [10]
      have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) wsB1 := by
        simpa [wsB1] using CodeAt.sub hcode 4 4 (by decide)
      have hst1 := symRun_reloc wsSym1 wsIndep1 hsub1 u0 hu0pc (by simp [Result.obligs, wsSym1.res, Oblig.all])
      set u1 := wsSym1.res.st.toState u0 _ with hu1
      have hp1 : RegsPreserved [.x5, .x6, .x28] u0 u1 := SymState.regsPreserved wsPres1 u0 _
      have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wsMem1, hm0]
      have hu1_6 : u1.getReg .x6 = 0xfffd88#64 := by
        simp only [hu1, SymState.toState_getReg, wsSym1.res, RegFile.get, E.eval, BinOp.eval, hu0_6]; rfl
      have hu1_28 : u1.getReg .x28 = 167#64 := by
        simp only [hu1, SymState.toState_getReg, wsSym1.res, RegFile.get, E.eval, BinOp.eval]
      have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 r := by rw [hp1 .x11 (by decide), hu0_11]
      have hpre1 : RegsPreserved [.x5, .x6, .x28] s u1 := hp0.trans hp1 (by decide) (by decide)
      have hst01 : Steps image s 8 8 u1 :=
        Steps.of_eq (hst0.trans hst1) (by simp [wsSym0.res, wsSym1.res]) (by simp [wsSym0.res, wsSym1.res])
      by_cases h1 : sh = 1
      · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hu1, SymState.toState_pc, wsSym1.res, E.eval, CmpOp.eval, RegFile.get, BinOp.eval, hu0_10, h1]
          rw [show (BitVec.ofNat 64 1 == 1#64) = true from rfl, if_pos rfl]
          exact bv_reloc_off base _ _ _ rfl
        exact hB3 u1 8 hst01 (by omega) hu1pc (by rw [hu1_6, h1]; rfl) (by rw [hu1_28, h1]; rfl) hu1_11 hpre1 hm1
      · have hsh2 : sh = 2 := by omega
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 8) := by
          simp only [hu1, SymState.toState_pc, wsSym1.res, E.eval, CmpOp.eval, RegFile.get, BinOp.eval, hu0_10, hsh2]
          rw [show (BitVec.ofNat 64 2 == 1#64) = false from rfl, if_neg (by decide)]
          exact bv_reloc_off base _ _ _ rfl
        have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) wsB2 := by
          simpa [wsB2] using CodeAt.sub hcode 8 2 (by decide)
        have hst2 := symRun_reloc wsSym2 wsIndep2 hsub2 u1 hu1pc (by simp [Result.obligs, wsSym2.res, Oblig.all])
        set u2 := wsSym2.res.st.toState u1 _ with hu2
        have hp2 : RegsPreserved [.x6, .x28] u1 u2 := SymState.regsPreserved wsPres2 u1 _
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hu2, SymState.toState_pc, wsSym2.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        refine hB3 u2 10 (Steps.of_eq (hst01.trans hst2) (by simp [wsSym2.res]) (by simp [wsSym2.res])) le_rfl hu2pc
          ?_ ?_ (by rw [hp2 .x11 (by decide), hu1_11])
          (hpre1.trans hp2 (by decide) (by decide))
          (fun a => by rw [SymState.memEq_of_nil wsMem2, hm1])
        · simp only [hu2, SymState.toState_getReg, wsSym2.res, RegFile.get, E.eval, BinOp.eval, hu1_6, hsh2]; rfl
        · simp only [hu2, SymState.toState_getReg, wsSym2.res, RegFile.get, E.eval, BinOp.eval, hsh2]; rfl
  obtain ⟨v, nv, hnv, hsv, hvpc, hv6, hv28, hv7, hv31, hv11, hpv, hmv⟩ := hhead
  have hN : wsN sh ≤ 311 ∧ 0 < wsN sh := by unfold wsN; split <;> (try split) <;> omega
  obtain ⟨w, nw, hnw, hsw, hwpc, ⟨i, hi0, hiN, hci, hci1, hw7⟩, hpw, hmw⟩ :=
    ws_loop_spec hcode (wsTab sh) (wsN sh) (cum sh) r hr64 (by omega) (ws_tab_valid sh hsh)
      hcum16 9 0 (wsN sh) v hN.2 le_rfl (by omega) (by rw [hcum0]; omega) hrW
      (fun k hk => by rw [← htab k hk]; simp only [MachineState.getHalfword, hmv]) hvpc hv6
      hv7 hv28 hv31 hv11
  -- `[24]` a1 = t2
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) wsF := by
    simpa [wsF] using CodeAt.sub hcode 24 1 (by decide)
  have hstF := symRun_reloc wsSymF wsIndepF hsubF w hwpc (by simp [Result.obligs, wsSymF.res, Oblig.all])
  set t := wsSymF.res.st.toState w _ with ht
  have hpF : RegsPreserved [.x11] w t := SymState.regsPreserved wsPresF w _
  refine ⟨t, nv + nw + 1, by omega, Steps.of_eq ((hsv.trans hsw).trans hstF) (by simp [wsSymF.res]) (by simp [wsSymF.res]),
    ?_, ⟨i, hiN, hci, hci1, ?_⟩,
    (show RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w from hpv.trans hpw (by decide) (by decide)).trans hpF
      (by decide) (by decide),
    fun a => by rw [SymState.memEq_of_nil wsMemF, hmw, hmv]⟩
  · simp only [ht, SymState.toState_pc, wsSymF.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  · simp only [ht, SymState.toState_getReg, wsSymF.res, RegFile.get, E.eval, BinOp.eval, hw7]

end ShrincsGolfCandidate.M167_2832.Machine.W2826Search
