-- Modified 2026-12-22 (Yukon, P6e / Cut 1: paired-row 2-wide direct-to-out DP table builder `row2` at 0x2ab0..0x2b24 with early exit on zero; idea: public notes 43b83921, 14bfdedf)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
import ShrincsGolfCandidate.Match.Machine.VdpBulk

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

/-- Yukon P6e: `row2` computes two DP cells per iteration and stores each directly to both
`scratch (k+1)` and the packed output pointer `d` (advancing `x9` by `8 * span` up front). -/
def r2SetupCode : List (BitVec 32) := [
  0x01458633#32, 0x00058413#32, 0x00048813#32, 0x00351293#32, 0x005484b3#32,
  0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0xde068713#32, 0x00000793#32]
shrincs_block r2SetupBlock := symRun {} r2SetupCode 0x2ab0#64 11

def r2Calc0Code : List (BitVec 32) := [
  0x00043883#32, 0x00063283#32, 0x011787b3#32, 0x405787b3#32]
shrincs_block r2Calc0Block := symRun {} r2Calc0Code 0x2ad8#64 5

def r2St0Code : List (BitVec 32) := [0x00f6b023#32, 0x00f83023#32]
shrincs_block r2St0Block := symRun {} r2St0Code 0x2ae8#64 3

def r2Calc1Code : List (BitVec 32) := [
  0x00843883#32, 0x00863283#32, 0x011787b3#32, 0x405787b3#32]
shrincs_block r2Calc1Block := symRun {} r2Calc1Code 0x2af0#64 5

def r2St1Code : List (BitVec 32) := [0x00f6b423#32, 0x00f83423#32]
shrincs_block r2St1Block := symRun {} r2St1Code 0x2b00#64 3

def r2PairCode : List (BitVec 32) := r2Calc0Code ++ r2St0Code ++ r2Calc1Code ++ r2St1Code

def r2BeqCode : List (BitVec 32) := [0x00078c63#32]
shrincs_block r2BeqBlock := symRun {} r2BeqCode 0x2b08#64 2

def r2AdvCode : List (BitVec 32) := [
  0x01040413#32, 0x01060613#32, 0x01068693#32, 0x01080813#32, 0xfae41ee3#32]
shrincs_block r2AdvBlock := symRun {} r2AdvCode 0x2b0c#64 6

def r2RetCode : List (BitVec 32) := [0x00008067#32]
shrincs_block r2RetBlock := symRun {} r2RetCode 0x2b20#64 2

def runtimeCode : List (BitVec 32) :=
  r2SetupCode ++ r2PairCode ++ r2BeqCode ++ r2AdvCode ++ r2RetCode

theorem runtime_len : runtimeCode.length = 29 := rfl

structure Engine (im : Image) : Prop where
  setup : CodeAt im 0x2ab0 r2SetupCode
  c0 : CodeAt im 0x2ad8 r2Calc0Code
  s0 : CodeAt im 0x2ae8 r2St0Code
  c1 : CodeAt im 0x2af0 r2Calc1Code
  s1 : CodeAt im 0x2b00 r2St1Code
  beq : CodeAt im 0x2b08 r2BeqCode
  adv : CodeAt im 0x2b0c r2AdvCode
  ret : CodeAt im 0x2b20 r2RetCode

theorem engine {im : Image} (hc : CodeAt im 0x2ab0 runtimeCode) : Engine im :=
  ⟨CodeAt.sub hc 0 10 (by decide), CodeAt.sub hc 10 4 (by decide),
   CodeAt.sub hc 14 2 (by decide), CodeAt.sub hc 16 4 (by decide),
   CodeAt.sub hc 20 2 (by decide), CodeAt.sub hc 22 1 (by decide),
   CodeAt.sub hc 23 5 (by decide), CodeAt.sub hc 28 1 (by decide)⟩

def r2Used : List Reg := [.x5, .x8, .x9, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def r2Pairs (w p k : Nat) : Nat :=
  if dpDegree w p (k + 1) < 443 then (dpDegree w p (k + 1) + 3) / 2 else 222

def r2Cost (w p k : Nat) : Nat :=
  if dpDegree w p (k + 1) < 443 then 10 + 18 * ((dpDegree w p (k + 1) + 3) / 2 - 1) + 14
  else 10 + 18 * 222 + 1

theorem r2Pairs_bounds (w p k : Nat) : 1 ≤ r2Pairs w p k ∧ r2Pairs w p k ≤ 222 := by
  unfold r2Pairs; split_ifs <;> omega

theorem span_le_two_pairs {w p k : Nat} (_hw : 1 < w) (_hk : k < 11) (_hp : p ≤ 11)
    (h10 : w = 54 → k + 1 = 10 → 443 ≤ dpDegree w p (k + 1))
    (h11 : w = 43 → k + 1 = 11 → 399 ≤ 2 * r2Pairs w p (k + 1 - 1))
    (h11' : w ≠ 43 → k + 1 = 11 → 443 ≤ dpDegree w p (k + 1)) :
    dpSpan w p (k + 1) ≤ 2 * r2Pairs w p k := by
  unfold dpSpan
  by_cases e11 : k + 1 = 11
  · rw [if_pos e11]
    by_cases e43 : w = 43
    · rw [if_pos e43]; exact le_trans (min_le_right ..) (by simpa using h11 e43 e11)
    · rw [if_neg e43]; exact le_trans (min_le_right ..) (by unfold r2Pairs; rw [if_neg (by have := h11' e43 e11; omega)])
  · rw [if_neg e11]
    by_cases e54 : w = 54 ∧ k + 1 = 10
    · rw [if_pos e54]; exact le_trans (min_le_right ..) (by unfold r2Pairs; rw [if_neg (by have := h10 e54.1 e54.2; omega)])
    · rw [if_neg e54]
      unfold r2Pairs
      split_ifs with hlt
      · exact le_trans (min_le_right ..) (by omega)
      · exact min_le_left ..

theorem count_pos_le {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k sm, sm ≤ dpDegree w plain k → 0 < count w plain k sm
  | 0, sm, hs => by
    simp only [dpDegree, Nat.zero_mul, Nat.zero_sub] at hs
    obtain rfl : sm = 0 := by omega
    simp only [count, Nat.zero_sub, cntCut, ShrincsGolfCandidate.S2795.cntW]; simp
  | k + 1, sm, hs => by
    rw [degree_succ hw] at hs
    rw [count_succ]
    have hwd : 0 < widthAt w plain k := by unfold widthAt; split <;> omega
    let d := if sm ≤ dpDegree w plain k then 0 else sm - dpDegree w plain k
    have hd : d ∈ Finset.range (widthAt w plain k) := by
      simp only [Finset.mem_range]; dsimp [d]; split_ifs <;> omega
    have hterm : 0 < dc w plain k sm d := by
      rw [dc, if_pos (by dsimp [d]; split_ifs <;> omega)]
      exact count_pos_le hw plain k (sm - d) (by dsimp [d]; split_ifs <;> omega)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd)

private theorem bv_count_zero {w p k i : Nat} (h1 : 1 < w) (hw : w ≤ 54) (hk : k ≤ 11) :
    (W (count w p k i) == 0#64) = decide (dpDegree w p k < i) := by
  by_cases hi : dpDegree w p k < i
  · rw [count_outside h1 p k i hi, decide_eq_true hi]; rfl
  · have hp : 0 < count w p k i := count_pos_le h1 p k i (by omega)
    have hl : count w p k i < 2 ^ 64 := count_lt64 hw hk p i
    rw [decide_eq_false hi]
    have hne : W (count w p k i) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e
      rw [W, bv_ofNat_toNat_of_lt hl] at this; simp at this; omega
    simp [hne]

structure R2Regs (s : MachineState) (w p k d q : Nat) : Prop where
  x8 : s.getReg .x8 = W (scratch k + 16 * q)
  x12 : s.getReg .x12 = W (scratch k - 8 * widthAt w p k + 16 * q)
  x13 : s.getReg .x13 = W (scratch (k + 1) + 16 * q)
  x16 : s.getReg .x16 = W (d + 16 * q)
  x14 : s.getReg .x14 = W (scratch k + 3552)
  x15 : s.getReg .x15 = runVal w p k (2 * q)

private theorem plus8 (a : Nat) : W a + 8#64 = W (a + 8) := by
  unfold W; rw [BitVec.ofNat_add]

private theorem plus16 (a : Nat) : W a + 16#64 = W (a + 16) := by
  unfold W; rw [BitVec.ofNat_add]

private theorem r2_setup {im : Image} (he : Engine im) {s : MachineState} {w p k d sp : Nat}
    (hp : s.pc = 0x2ab0) (h11 : s.getReg .x11 = W (scratch k))
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W sp)
    (h20 : s.getReg .x20 = -W (8 * widthAt w p k))
    (lim : w ≤ 54) (hk : k < 11) (hsp : sp < 2 ^ 61) :
    ∃ u, Steps im s 10 10 u ∧ u.pc = 0x2ad8 ∧
      R2Regs u w p k d 0 ∧ u.getReg .x9 = W (d + 8 * sp) ∧
      u.getReg .x11 = W (scratch (k + 1)) ∧ RegsPreserved r2Used s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have st := symRun_sound r2SetupBlock he.setup s hp trivial
  let u := r2SetupBlock.res.toState s
  have wd_le : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
  have h12 : u.getReg .x12 = W (scratch k - 8 * widthAt w p k) := by
    change s.getReg .x11 + s.getReg .x20 = _
    rw [h11, h20, ← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub (by unfold scratch; omega) (by unfold scratch; omega)
  have hshl : (s.getReg .x10 <<< 3) = W (8 * sp) := by
    rw [h10]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : sp < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 8 * sp < 2 ^ 64), Nat.shiftLeft_eq]
    omega
  have hu9 : u.getReg .x9 = W (d + 8 * sp) := by
    change s.getReg .x9 + (s.getReg .x10 <<< 3) = _
    rw [h9, hshl]; unfold W; rw [BitVec.ofNat_add]
  have hu13 : u.getReg .x13 = W (scratch (k + 1)) := by
    change s.getReg .x11 + 4096#64 = _
    rw [h11]; unfold W
    rw [bv_ofNat_add (scratch k) 4096, show scratch k + 4096 = scratch (k + 1) by unfold scratch; omega]
  have hu14 : u.getReg .x14 = W (scratch k + 3552) := by
    simp only [u, Result.toState_getReg, r2SetupBlock.res, RegFile.get, E.eval, BinOp.eval, h11]
    unfold W; exact (BitVec.ofNat_add ..).symm
  have hu8 : u.getReg .x8 = W (scratch k + 16 * 0) := by
    change s.getReg .x11 = _; rw [h11, Nat.mul_zero, Nat.add_zero]
  have hu16 : u.getReg .x16 = W (d + 16 * 0) := by
    change s.getReg .x9 = _; rw [h9, Nat.mul_zero, Nat.add_zero]
  have hu12 : u.getReg .x12 = W (scratch k - 8 * widthAt w p k + 16 * 0) := by
    rw [h12, Nat.mul_zero, Nat.add_zero]
  have hu13' : u.getReg .x13 = W (scratch (k + 1) + 16 * 0) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hu13
  exact ⟨u, st, rfl, ⟨hu8, hu12, hu13', hu16, hu14, rfl⟩, hu9, hu13,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem r2_pair {im : Image} (he : Engine im) {s : MachineState} {w p k d q : Nat}
    (hp : s.pc = 0x2ad8) (r : R2Regs s w p k d q)
    (hrow : CellRow s w p k) (hpad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) (hq : q < 222)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) (dh : d + 16 * (q + 1) ≤ 0xffcf70) :
    ∃ u, Steps im s 12 12 u ∧ u.pc = 0x2b08 ∧
      u.getReg .x15 = W (count w p (k + 1) (2 * q + 1)) ∧
      RegsPreserved [.x5, .x15, .x17] s u ∧
      u.getMem (W (scratch (k + 1) + 16 * q)) = W (count w p (k + 1) (2 * q)) ∧
      u.getMem (W (scratch (k + 1) + 16 * q + 8)) = W (count w p (k + 1) (2 * q + 1)) ∧
      u.getMem (W (d + 16 * q)) = W (count w p (k + 1) (2 * q)) ∧
      u.getMem (W (d + 16 * q + 8)) = W (count w p (k + 1) (2 * q + 1)) ∧
      MemEqOutside [(scratch (k + 1) + 16 * q, scratch (k + 1) + 16 * (q + 1)),
        (d + 16 * q, d + 16 * (q + 1))] s u := by
  have wd_le : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have d8 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) : W a ≠ W b := by
    intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; omega
  have av (a : Nat) (ha : a % 8 = 0) (hb : a + 8 ≤ MEMORY_BYTES) : accessValid (W a) 8 = true :=
    accessValid_of_nat _ 8 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- Cell 0: calc + store
  have obC0 : r2Calc0Block.res.obligs s := by
    simp only [Result.obligs, r2Calc0Block.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      r.x8, r.x12, BitVec.add_zero]
    exact ⟨av _ (by unfold scratch; omega) (by unfold scratch; omega),
      av _ (by unfold scratch; omega) (by unfold scratch; omega)⟩
  have sc0 := symRun_sound r2Calc0Block he.c0 s hp obC0
  let u1 := r2Calc0Block.res.toState s
  have u1r : RegsPreserved [.x5, .x15, .x17] s u1 := SymState.regsPreserved rfl s _
  have u1m : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have w0 := window hrow hpad hw lim hk (2 * q) (by omega)
  have v0 : u1.getReg .x15 = W (count w p (k + 1) (2 * q)) := by
    simp only [u1, Result.toState_getReg, r2Calc0Block.res, RegFile.get, E.eval, BinOp.eval,
      r.x15, r.x8, r.x12]
    rw [show scratch k + 16 * q = scratch k + 8 * (2 * q) by omega,
      show scratch k - 8 * widthAt w p k + 16 * q = scratch k - 8 * widthAt w p k + 8 * (2 * q) by omega]
    exact w0
  have u1_13 : u1.getReg .x13 = W (scratch (k + 1) + 16 * q) := (u1r .x13 (by decide)).trans r.x13
  have u1_16 : u1.getReg .x16 = W (d + 16 * q) := (u1r .x16 (by decide)).trans r.x16
  have obS0 : r2St0Block.res.obligs u1 := by
    simp only [Result.obligs, r2St0Block.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      u1_13, u1_16, BitVec.add_zero]
    exact ⟨av _ (by omega) (by omega), av _ (by unfold scratch; omega) (by unfold scratch; omega)⟩
  have ss0 := symRun_sound r2St0Block he.s0 u1 rfl obS0
  let u2 := r2St0Block.res.toState u1
  have u2r : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a : Word, u2.getMem a =
      if a = W (d + 16 * q) then W (count w p (k + 1) (2 * q))
      else if a = W (scratch (k + 1) + 16 * q) then W (count w p (k + 1) (2 * q))
      else s.getMem a := by
    intro a
    simp only [u2, Result.toState_getMem, r2St0Block.res, memEval, Addr.eval, E.eval,
      u1_13, u1_16, BitVec.add_zero, v0, u1m]
  have u2_out : ∀ a : Word, (a.toNat < scratch (k + 1) + 16 * q ∨ scratch (k + 1) + 16 * q + 8 ≤ a.toNat) →
      (a.toNat < d + 16 * q ∨ d + 16 * q + 8 ≤ a.toNat) → u2.getMem a = s.getMem a := by
    intro a ha hb
    rw [m2, if_neg (fun e => by rw [e, W, bv_ofNat_toNat_of_lt (by omega)] at hb; omega),
      if_neg (fun e => by rw [e, W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)] at ha; omega)]
  -- Cell 1: calc + store
  have u2_8 : u2.getReg .x8 = W (scratch k + 16 * q) := (u2r .x8 (by decide)).trans ((u1r .x8 (by decide)).trans r.x8)
  have u2_12 : u2.getReg .x12 = W (scratch k - 8 * widthAt w p k + 16 * q) := (u2r .x12 (by decide)).trans ((u1r .x12 (by decide)).trans r.x12)
  have u2_13 : u2.getReg .x13 = W (scratch (k + 1) + 16 * q) := (u2r .x13 (by decide)).trans u1_13
  have u2_16 : u2.getReg .x16 = W (d + 16 * q) := (u2r .x16 (by decide)).trans u1_16
  have obC1 : r2Calc1Block.res.obligs u2 := by
    simp only [Result.obligs, r2Calc1Block.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      u2_8, u2_12, plus8]
    exact ⟨av _ (by unfold scratch; omega) (by unfold scratch; omega),
      av _ (by unfold scratch; omega) (by unfold scratch; omega)⟩
  have sc1 := symRun_sound r2Calc1Block he.c1 u2 rfl obC1
  let u3 := r2Calc1Block.res.toState u2
  have u3r : RegsPreserved [.x5, .x15, .x17] u2 u3 := SymState.regsPreserved rfl u2 _
  have u3m : ∀ a, u3.getMem a = u2.getMem a := fun _ => rfl
  have w1 := window hrow hpad hw lim hk (2 * q + 1) (by omega)
  have v1 : u3.getReg .x15 = W (count w p (k + 1) (2 * q + 1)) := by
    change u2.getReg .x15 + u2.getMem (u2.getReg .x8 + 8#64) - u2.getMem (u2.getReg .x12 + 8#64) = _
    rw [(u2r .x15 (by decide)).trans v0, u2_8, u2_12, plus8, plus8]
    rw [u2_out _ (by rw [W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)]; unfold scratch; omega)
        (by rw [W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)]; unfold scratch; omega),
      u2_out _ (by rw [W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)]; unfold scratch; omega)
        (by rw [W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)]; unfold scratch; omega)]
    rw [show scratch k + 16 * q + 8 = scratch k + 8 * (2 * q + 1) by omega,
      show scratch k - 8 * widthAt w p k + 16 * q + 8 = scratch k - 8 * widthAt w p k + 8 * (2 * q + 1) by omega]
    exact w1
  have u3_13 : u3.getReg .x13 = W (scratch (k + 1) + 16 * q) := (u3r .x13 (by decide)).trans u2_13
  have u3_16 : u3.getReg .x16 = W (d + 16 * q) := (u3r .x16 (by decide)).trans u2_16
  have obS1 : r2St1Block.res.obligs u3 := by
    simp only [Result.obligs, r2St1Block.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      u3_13, u3_16, plus8]
    exact ⟨av _ (by omega) (by omega), av _ (by unfold scratch; omega) (by unfold scratch; omega)⟩
  have ss1 := symRun_sound r2St1Block he.s1 u3 rfl obS1
  let u := r2St1Block.res.toState u3
  have m4 : ∀ a : Word, u.getMem a =
      if a = W (d + 16 * q + 8) then W (count w p (k + 1) (2 * q + 1))
      else if a = W (scratch (k + 1) + 16 * q + 8) then W (count w p (k + 1) (2 * q + 1))
      else u2.getMem a := by
    intro a
    simp only [u, Result.toState_getMem, r2St1Block.res, memEval, Addr.eval, E.eval,
      u3_13, u3_16, plus8, v1, u3m]
  have hpres : RegsPreserved [.x5, .x15, .x17] s u :=
    ((u1r.trans (u2r.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans u3r (fun _ h => h) (fun _ h => h)).trans
      ((SymState.regsPreserved rfl u3 _ : RegsPreserved [] u3 u).mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨u, Steps.of_eq (((sc0.trans ss0).trans sc1).trans ss1) rfl rfl, rfl, v1, hpres, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m4, if_neg (d8 _ _ (by unfold scratch; omega) (by omega) (by unfold scratch; omega)),
      if_neg (d8 _ _ (by unfold scratch; omega) (by unfold scratch; omega) (by omega)),
      m2, if_neg (d8 _ _ (by unfold scratch; omega) (by omega) (by unfold scratch; omega)), if_pos rfl]
  · rw [m4, if_neg (d8 _ _ (by unfold scratch; omega) (by omega) (by unfold scratch; omega)), if_pos rfl]
  · rw [m4, if_neg (d8 _ _ (by omega) (by omega) (by omega)),
      if_neg (d8 _ _ (by omega) (by unfold scratch; omega) (by unfold scratch; omega)),
      m2, if_pos rfl]
  · rw [m4, if_pos rfl]
  · intro a ha
    simp only [List.forall_mem_cons] at ha
    rw [m4, if_neg (fun e => by rw [e, W, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      if_neg (fun e => by rw [e, W, bv_ofNat_toNat_of_lt (by unfold scratch; omega)] at ha; omega)]
    exact u2_out a (by omega) (by omega)

private theorem r2_loop {im : Image} (he : Engine im) {w p k d : Nat}
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (hsp : dpSpan w p (k + 1) ≤ 2 * r2Pairs w p k)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) :
    ∀ rem q (s : MachineState), 1 ≤ rem → q + rem = r2Pairs w p k →
      s.pc = 0x2ad8 → R2Regs s w p k d q →
      CellRow s w p k → Pad s →
      d + 16 * (q + rem) ≤ 0xffcf70 →
      (∀ i < 2 * q, s.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) ∧
        s.getMem (W (d + 8 * i)) = W (count w p (k + 1) i)) →
      (∀ i, 2 * (q + rem) ≤ i → i < 444 → s.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i)) →
      ∃ t cyc, cyc = (if dpDegree w p (k + 1) < 443 then 18 * (rem - 1) + 14 else 18 * rem + 1) ∧
        Steps im s cyc cyc t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
        t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x9 = s.getReg .x9 ∧
        RegsPreserved r2Used s t ∧
        CellRow t w p (k + 1) ∧
        (∀ i < dpSpan w p (k + 1), t.getMem (W (d + 8 * i)) = W (count w p (k + 1) i)) ∧
        MemEqOutside [(scratch (k + 1) + 16 * q, scratch (k + 1) + 16 * (q + rem)),
          (d + 16 * q, d + 16 * (q + rem))] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have wd_le : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro q s _ hsum hp r hrow hpad hd hprev htail
    have hpb := r2Pairs_bounds w p k
    have hq : q < 222 := by omega
    obtain ⟨u, su, up, u15, ur, us0, us1, ud0, ud1, um⟩ :=
      r2_pair he hp r hrow hpad hw lim hk hq ad dl (by omega)
    have sb := symRun_sound r2BeqBlock he.beq u up trivial
    let v := r2BeqBlock.res.toState u
    have vr : RegsPreserved [] u v := SymState.regsPreserved rfl u _
    have vm : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
    have hbeq : (u.getReg .x15 == 0#64) = decide (dpDegree w p (k + 1) < 2 * q + 1) := by
      rw [u15]; exact bv_count_zero hw lim (by omega)
    have hstop : decide (dpDegree w p (k + 1) < 2 * q + 1) = decide (rem = 0 ∧ dpDegree w p (k + 1) < 443) := by
      unfold r2Pairs at hsum
      split_ifs at hsum with hlt
      · by_cases hr0 : rem = 0
        · rw [hr0]; simp only [true_and, hlt, decide_true]; apply decide_eq_true; omega
        · rw [decide_eq_false (by omega : ¬(rem = 0 ∧ _))]; apply decide_eq_false; omega
      · rw [decide_eq_false (by omega : ¬(_ ∧ dpDegree w p (k + 1) < 443))]
        apply decide_eq_false; omega
    have hvp : v.pc = if rem = 0 ∧ dpDegree w p (k + 1) < 443 then 0x2b20 else 0x2b0c := by
      change (if (u.getReg .x15 == 0#64) = true then 0x2b20#64 else 0x2b0c#64) = _
      rw [hbeq, hstop]; simp only [decide_eq_true_eq]; split_ifs <;> rfl
    have hpres_v : RegsPreserved r2Used s v :=
      (ur.mono (by decide)).trans (vr.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hv11 : v.getReg .x11 = s.getReg .x11 := (vr .x11 (by decide)).trans (ur .x11 (by decide))
    have hv9 : v.getReg .x9 = s.getReg .x9 := (vr .x9 (by decide)).trans (ur .x9 (by decide))
    have hcell_pair : ∀ i, i = 2 * q ∨ i = 2 * q + 1 →
        v.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) := by
      intro i hi; rcases hi with rfl | rfl
      · simpa [vm, show 8 * (2 * q) = 16 * q by omega] using us0
      · simpa [vm, show 8 * (2 * q + 1) = 16 * q + 8 by omega, Nat.add_assoc] using us1
    have hout_pair : ∀ i, i = 2 * q ∨ i = 2 * q + 1 →
        v.getMem (W (d + 8 * i)) = W (count w p (k + 1) i) := by
      intro i hi; rcases hi with rfl | rfl
      · simpa [vm, show 8 * (2 * q) = 16 * q by omega] using ud0
      · simpa [vm, show 8 * (2 * q + 1) = 16 * q + 8 by omega, Nat.add_assoc] using ud1
    by_cases hcond : rem = 0 ∧ dpDegree w p (k + 1) < 443
    · obtain ⟨rfl, hlt⟩ := hcond
      rw [if_pos ⟨rfl, hlt⟩] at hvp
      have sr := symRun_sound r2RetBlock he.ret v hvp trivial
      let t := r2RetBlock.res.toState v
      have tp : t.pc = s.getReg .x1 &&& ~~~1#64 := by
        change v.getReg .x1 &&& ~~~1#64 = _
        rw [hpres_v .x1 (by decide)]
      have tr_ret : RegsPreserved [] v t := SymState.regsPreserved rfl v _
      refine ⟨t, 14, by rw [if_pos hlt], Steps.of_eq ((su.trans sb).trans sr) rfl rfl, tp,
        (tr_ret .x11 (by decide)).trans hv11, (tr_ret .x9 (by decide)).trans hv9,
        hpres_v.trans (tr_ret.mono (by decide)) (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
        · exact hcell_pair i h1
        · by_cases hltq : i < 2 * q
          · exact (um _ (by
              simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch (k + 1) + 8 * i) (by unfold scratch; omega)]
              exact ⟨.inl (by omega), .inl (by unfold scratch; omega), by simp⟩)).trans (hprev i hltq).1
          · exact (um _ (by
              simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch (k + 1) + 8 * i) (by unfold scratch; omega)]
              exact ⟨.inr (by omega), .inl (by unfold scratch; omega), by simp⟩)).trans (htail i (by omega) hi)
      · intro i hi
        have : i < 2 * q + 2 := by omega
        by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
        · exact hout_pair i h1
        · exact (um _ (by
            simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := d + 8 * i) (by omega)]
            exact ⟨.inr (by unfold scratch; omega), .inl (by omega), by simp⟩)).trans (hprev i (by omega)).2
      · intro a ha; exact um a ha
    · rw [if_neg hcond] at hvp
      have sa := symRun_sound r2AdvBlock he.adv v hvp trivial
      let y := r2AdvBlock.res.toState v
      have yr : RegsPreserved [.x8, .x12, .x13, .x16] v y := SymState.regsPreserved rfl v _
      have ym : ∀ a, y.getMem a = v.getMem a := fun _ => rfl
      have hpres_y : RegsPreserved r2Used s y :=
        hpres_v.trans (yr.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hy11 : y.getReg .x11 = s.getReg .x11 := (yr .x11 (by decide)).trans hv11
      have hy9 : y.getReg .x9 = s.getReg .x9 := (yr .x9 (by decide)).trans hv9
      have hy8 : y.getReg .x8 = W (scratch k + 16 * (q + 1)) := by
        change v.getReg .x8 + 16#64 = _
        rw [(vr .x8 (by decide)).trans (ur .x8 (by decide)), r.x8, plus16]; exact congrArg W (by omega)
      have hy12 : y.getReg .x12 = W (scratch k - 8 * widthAt w p k + 16 * (q + 1)) := by
        change v.getReg .x12 + 16#64 = _
        rw [(vr .x12 (by decide)).trans (ur .x12 (by decide)), r.x12, plus16]; exact congrArg W (by omega)
      have hy13 : y.getReg .x13 = W (scratch (k + 1) + 16 * (q + 1)) := by
        change v.getReg .x13 + 16#64 = _
        rw [(vr .x13 (by decide)).trans (ur .x13 (by decide)), r.x13, plus16]; exact congrArg W (by omega)
      have hy16 : y.getReg .x16 = W (d + 16 * (q + 1)) := by
        change v.getReg .x16 + 16#64 = _
        rw [(vr .x16 (by decide)).trans (ur .x16 (by decide)), r.x16, plus16]; exact congrArg W (by omega)
      have hy14 : y.getReg .x14 = W (scratch k + 3552) :=
        (yr .x14 (by decide)).trans ((vr .x14 (by decide)).trans ((ur .x14 (by decide)).trans r.x14))
      have hy15 : y.getReg .x15 = runVal w p k (2 * (q + 1)) := by
        rw [yr .x15 (by decide)]; exact u15
      have hne_end : (v.getReg .x8 + 16#64 != v.getReg .x14) = decide (q + 1 < 222) := by
        have h1 : v.getReg .x8 + 16#64 = W (scratch k + 16 * (q + 1)) := hy8
        rw [h1, show v.getReg .x14 = W (scratch k + 3552) from (vr .x14 (by decide)).trans ((ur .x14 (by decide)).trans r.x14)]
        by_cases hltq : q + 1 < 222
        · rw [decide_eq_true hltq, bne_iff_ne]
          intro e; have := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by unfold scratch; omega), bv_ofNat_toNat_of_lt (by unfold scratch; omega)] at this
          omega
        · have heq : q + 1 = 222 := by omega
          rw [decide_eq_false hltq, heq, show scratch k + 16 * 222 = scratch k + 3552 by omega, bne_self_eq_false]
      by_cases hr0 : rem = 0
      · subst hr0
        have hge : ¬(dpDegree w p (k + 1) < 443) := fun h => hcond ⟨rfl, h⟩
        have hq221 : q = 221 := by unfold r2Pairs at hsum; rw [if_neg hge] at hsum; omega
        have hyp : y.pc = 0x2b20 := by
          change (if (v.getReg .x8 + 16#64 != v.getReg .x14) = true then 0x2ad8#64 else 0x2b20#64) = _
          rw [hne_end, decide_eq_false (by omega)]; rfl
        have sr := symRun_sound r2RetBlock he.ret y hyp trivial
        let t := r2RetBlock.res.toState y
        have tp : t.pc = s.getReg .x1 &&& ~~~1#64 := by
          change y.getReg .x1 &&& ~~~1#64 = _
          rw [hpres_y .x1 (by decide)]
        have tr_ret : RegsPreserved [] y t := SymState.regsPreserved rfl y _
        refine ⟨t, 19, by rw [if_neg hge], Steps.of_eq (((su.trans sb).trans sa).trans sr) rfl rfl, tp,
          (tr_ret .x11 (by decide)).trans hy11, (tr_ret .x9 (by decide)).trans hy9,
          hpres_y.trans (tr_ret.mono (by decide)) (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
        · intro i hi
          by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
          · exact hcell_pair i h1
          · exact (um _ (by
              simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch (k + 1) + 8 * i) (by unfold scratch; omega)]
              exact ⟨.inl (by omega), .inl (by unfold scratch; omega), by simp⟩)).trans (hprev i (by omega)).1
        · intro i hi
          by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
          · exact hout_pair i h1
          · exact (um _ (by
              simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := d + 8 * i) (by omega)]
              exact ⟨.inr (by unfold scratch; omega), .inl (by omega), by simp⟩)).trans (hprev i (by omega)).2
        · intro a ha; exact um a ha
      · have hltq : q + 1 < 222 := by omega
        have hyp : y.pc = 0x2ad8 := by
          change (if (v.getReg .x8 + 16#64 != v.getReg .x14) = true then 0x2ad8#64 else 0x2b20#64) = _
          rw [hne_end, decide_eq_true hltq]; rfl
        have hrow_y : CellRow y w p k := fun i hi => by
          rw [ym, vm, um _ (by
            simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch k + 8 * i) (by unfold scratch; omega)]
            exact ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
          exact hrow i hi
        have hpad_y : Pad y := fun j hj l hl1 hl2 => by
          rw [ym, vm, um _ (by
            simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch j - 8 * l) (by unfold scratch; omega)]
            exact ⟨by unfold scratch; omega, by unfold scratch; omega, by simp⟩)]
          exact hpad j hj l hl1 hl2
        have htail_y : ∀ i, 2 * (q + 1 + rem) ≤ i → i < 444 →
            y.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) := fun i h1 h2 => by
          rw [ym, vm, um _ (by
            simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch (k + 1) + 8 * i) (by unfold scratch; omega)]
            exact ⟨.inr (by omega), .inl (by unfold scratch; omega), by simp⟩)]
          exact htail i (by omega) h2
        have hprev_y : ∀ i < 2 * (q + 1), y.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) ∧
            y.getMem (W (d + 8 * i)) = W (count w p (k + 1) i) := fun i hi => by
          by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
          · exact ⟨by rw [ym]; exact hcell_pair i h1, by rw [ym]; exact hout_pair i h1⟩
          · exact ⟨by
              rw [ym, vm, um _ (by
                simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch (k + 1) + 8 * i) (by unfold scratch; omega)]
                exact ⟨.inl (by omega), .inl (by unfold scratch; omega), by simp⟩)]
              exact (hprev i (by omega)).1,
            by
              rw [ym, vm, um _ (by
                simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := d + 8 * i) (by omega)]
                exact ⟨.inr (by unfold scratch; omega), .inl (by omega), by simp⟩)]
              exact (hprev i (by omega)).2⟩
        obtain ⟨t, cyc', hcyc', st', tp', t11', t9', tr', tcell, tout, tm'⟩ :=
          ih (q + 1) y (by omega) (by omega) hyp ⟨hy8, hy12, hy13, hy16, hy14, hy15⟩
            hrow_y hpad_y (by omega) hprev_y htail_y
        have htot : 12 + 1 + 5 + cyc' =
            if dpDegree w p (k + 1) < 443 then 18 * (rem + 1 - 1) + 14 else 18 * (rem + 1) + 1 := by
          rw [hcyc']; split_ifs <;> omega
        refine ⟨t, _, rfl, Steps.of_eq ((((su.trans sb).trans sa).trans st')) htot htot, ?_,
          t11'.trans hy11, t9'.trans hy9,
          hpres_y.trans tr' (fun _ h => h) (fun _ h => h), tcell, ?_, ?_⟩
        · rw [tp', hpres_y .x1 (by decide)]
        · intro i hi
          by_cases h1 : i = 2 * q ∨ i = 2 * q + 1
          · have hd_lt : d + 8 * i < 2 ^ 64 := by rcases h1 with rfl | rfl <;> omega
            rw [tm' _ (by
              simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt hd_lt]
              rcases h1 with rfl | rfl <;> exact ⟨.inr (by unfold scratch; omega), .inl (by omega), by simp⟩)]
            exact hout_pair i h1
          · exact tout i hi
        · intro a ha
          simp only [List.forall_mem_cons] at ha
          refine (tm' a ?_).trans (um a ?_)
          · simp only [List.forall_mem_cons]
            exact ⟨ha.1.imp_left (fun h => by omega) |>.imp_right (fun h => by omega),
              ha.2.1.imp_left (fun h => by omega) |>.imp_right (fun h => by omega), by simp⟩
          · simp only [List.forall_mem_cons]
            exact ⟨ha.1.imp_right (fun h => by omega), ha.2.1.imp_right (fun h => by omega), by simp⟩

theorem row2_run {im : Image} (he : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2ab0) (h11 : s.getReg .x11 = W (scratch k))
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W (dpSpan w p (k + 1)))
    (h20 : s.getReg .x20 = -W (8 * widthAt w p k))
    (hrow : CellRow s w p k) (hpad : Pad s)
    (htail : ∀ i, 2 * r2Pairs w p k ≤ i → i < 444 →
      s.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (hsp' : dpSpan w p (k + 1) ≤ 2 * r2Pairs w p k)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) (hd : d + 16 * r2Pairs w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (r2Cost w p k) (r2Cost w p k) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x11 = W (scratch (k + 1)) ∧
      t.getReg .x9 = W (d + 8 * dpSpan w p (k + 1)) ∧
      RegsPreserved r2Used s t ∧
      CellRow t w p (k + 1) ∧ Pad t ∧ DataAt (segment w p (k + 1)) d t ∧
      MemEqOutside [(scratch (k + 1), scratch (k + 1) + 3552), (d, d + 16 * r2Pairs w p k)] s t := by
  have hsp := (spanBounds w p (k + 1)).2
  obtain ⟨u, su, up, ur, u9, u11, upr, um⟩ := r2_setup he hp h11 h9 h10 h20 lim hk (by omega)
  have hpb := r2Pairs_bounds w p k
  have hrow_u : CellRow u w p k := fun i hi => (um _).trans (hrow i hi)
  have hpad_u : Pad u := fun j hj l hl1 hl2 => (um _).trans (hpad j hj l hl1 hl2)
  have htail_u : ∀ i, 2 * (0 + r2Pairs w p k) ≤ i → i < 444 →
      u.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) := fun i h1 h2 =>
    (um _).trans (htail i (by omega) h2)
  obtain ⟨t, cyc, hcyc, st, tp, t11, t9, tr, tcell, tout, tm⟩ :=
    r2_loop he hw lim hk hsp' ad dl (r2Pairs w p k) 0 u hpb.1 (by omega) up ur hrow_u hpad_u
      (by omega) (fun _ h => absurd h (Nat.not_lt_zero _)) htail_u
  have htot : 10 + cyc = r2Cost w p k := by
    rw [hcyc]; unfold r2Cost r2Pairs; split_ifs <;> omega
  have hmem_out : MemEqOutside [(scratch (k + 1), scratch (k + 1) + 3552), (d, d + 16 * r2Pairs w p k)] s t := by
    intro a ha
    simp only [List.forall_mem_cons] at ha
    have := tm a (by
      simp only [List.forall_mem_cons, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      exact ⟨ha.1.imp_right (by omega), ha.2.1, by simp⟩)
    exact this.trans (um a)
  have hpad_t : Pad t := fun j hj l hl1 hl2 => by
    have := hmem_out (W (scratch j - 8 * l)) (by
      simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch j - 8 * l) (by unfold scratch; omega)]
      exact ⟨by unfold scratch; omega, by unfold scratch; omega, by simp⟩)
    exact this.trans (hpad j hj l hl1 hl2)
  refine ⟨t, Steps.of_eq (su.trans st) htot htot, ?_, t11.trans u11,
    t9.trans u9, upr.trans tr (fun _ h => h) (fun _ h => h),
    tcell, hpad_t, emit_segment hw tout, hmem_out⟩
  rw [tp, upr .x1 (by decide)]

end ShrincsGolfCandidate.S2769.Machine.Vdp
