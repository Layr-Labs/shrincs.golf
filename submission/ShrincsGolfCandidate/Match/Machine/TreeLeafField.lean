-- PiHiker, modified 2026-12-15. Integrate the 47-word multiplier from @yukonautominer PR 965.
-- Source 9104a4ce8f5657418a32eeebb9b418de6f3e3477, Layr-Labs/shrincs.golf (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # `mulmod`: multiplication modulo `P_F = 135 * 2 ^ 121 - 7` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Arithmetic -/

theorem sltu_toNat (x y : Word) : (if BitVec.ult x y = true then (1 : Word) else 0).toNat = if x.toNat < y.toNat then 1 else 0 := by
  simp only [BitVec.ult, decide_eq_true_eq]; split <;> rfl

/-- `(u << 7) | (h >> 57)`. -/
theorem or57 (u h : Word) (hu : u.toNat < 2 ^ 33) : (u <<< 7 ||| h >>> 57).toNat = u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57 := by
  have hh : h.toNat / 2 ^ 57 < 2 ^ 7 := by have := h.isLt; omega
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : u.toNat * 2 ^ 7 < 2 ^ 64), Nat.or_comm, h1, Nat.add_comm]

/-- `h | (u << 57)` for `h < 2 ^ 57`. -/
theorem or57' (u h : Word) (hh : h.toNat < 2 ^ 57) : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := by
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat % 128) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h1]
  congr 1; omega

/-- Quotient and remainder from the estimate `q = H / 135 + 1`, where `H = V / 2 ^ 121` and `S = (H % 135) 2 ^ 121 + V % 2 ^ 121 + 7 * q`. -/
theorem mm_math (V : Nat) (hV : V < P_F * 2 ^ 32) :
    let H := V / 2 ^ 121
    let S := H % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (H / 135 + 1)
    H < 2 ^ 40 ∧ S / 2 ^ 121 ≤ 135 ∧
    (S / 2 ^ 121 < 135 → V / P_F = H / 135 ∧ V % P_F = S - 7) ∧
    (¬ S / 2 ^ 121 < 135 → V / P_F = H / 135 + 1 ∧ V % P_F = S - 135 * 2 ^ 121) := by
  intro H S
  have key : ∀ q r, r < P_F → V = P_F * q + r → V / P_F = q ∧ V % P_F = r := fun q r hr h =>
    (Nat.div_mod_unique (by norm_num [P_F])).mpr ⟨by rw [h]; ring, hr⟩
  have hH : H < 2 ^ 40 := by simp only [H]; simp only [P_F] at hV; omega
  refine ⟨hH, by simp only [S, H] at *; omega, fun h => key _ _ ?_ ?_, fun h => key _ _ ?_ ?_⟩ <;> clear key <;>
    simp only [S, H, P_F] at * <;> omega

/-! ### The four blocks -/

private def mmA : List (BitVec 32) := mulmodC.take 16
private def mmB : List (BitVec 32) := (mulmodC.drop 16).take 7
private def mmC : List (BitVec 32) := (mulmodC.drop 23).take 11
private def mmD : List (BitVec 32) := (mulmodC.drop 34).take 15
shrincs_block mmSymA := symRun {} mmA 0x1000#64 30
shrincs_block mmSymB := symRun {} mmB 0x1000#64 30
shrincs_block mmSymC := symRun {} mmC 0x1000#64 30
shrincs_block mmSymD := symRun {} mmD 0x1000#64 30

def mulmodClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x29, .x30, .x31]

set_option maxHeartbeats 600000 in
theorem mmA_val (a b c x d e f : Word) (hc : c.toNat ≤ 1) (hf : f.toNat ≤ 1) (hx : x.toNat ≤ 2 ^ 32) (s : MachineState)
    (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h12 : s.getReg .x12 = c) (h13 : s.getReg .x13 = x)
    (h14 : s.getReg .x14 = d) (h15 : s.getReg .x15 = e) (h16 : s.getReg .x16 = f) (pc : Word) :
    let V := (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) * x.toNat + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat)
    let t := mmSymA.res.st.toState s pc
    (t.getReg .x5).toNat = V % 2 ^ 64 ∧ (t.getReg .x6).toNat = V / 2 ^ 64 % 2 ^ 64 ∧ (t.getReg .x28).toNat = V / 2 ^ 128 := by
  intro V t
  simp only [t, SymState.toState_getReg, mmSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h11, h12, h13, h14, h15, h16]
  have hV : V = a.toNat * x.toNat + 2 ^ 64 * (b.toNat * x.toNat) + 2 ^ 128 * (c.toNat * x.toNat) + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat) := by
    simp only [V]; ring
  have hp0 : a.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := a.isLt; omega) hx
  have hp1 : b.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := b.isLt; omega) hx
  have hp2 : c.toNat * x.toNat ≤ 1 * 2 ^ 32 := Nat.mul_le_mul hc hx
  have e1 : (a * x).toNat = a.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul a x
  have e2 : (b * x).toNat = b.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul b x
  have e3 : (c * x).toNat = c.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul c x
  have e4 := rv64_mulhu_toNat a x
  have e5 := rv64_mulhu_toNat b x
  clear_value V
  generalize a.toNat * x.toNat = p0 at *
  generalize b.toNat * x.toNat = p1 at *
  generalize c.toNat * x.toNat = p2 at *
  generalize a * x = A at *
  generalize b * x = B at *
  generalize c * x = C at *
  generalize rv64_mulhu a x = Ah at *
  generalize rv64_mulhu b x = Bh at *
  have g1 := BitVec.toNat_add A d
  generalize A + d = u1 at *
  have g2 := sltu_toNat u1 d
  generalize (if u1.ult d = true then (1 : Word) else 0) = k1 at *
  have g3 := BitVec.toNat_add Ah k1
  generalize Ah + k1 = u2 at *
  have g4 := BitVec.toNat_add u2 B
  generalize u2 + B = u3 at *
  have g5 := sltu_toNat u3 B
  generalize (if u3.ult B = true then (1 : Word) else 0) = k2 at *
  have g6 := BitVec.toNat_add u3 e
  generalize u3 + e = u4 at *
  have g7 := sltu_toNat u4 e
  generalize (if u4.ult e = true then (1 : Word) else 0) = k3 at *
  simp only [BitVec.toNat_add]
  have := d.isLt; have := e.isLt
  clear h10 h11 h12 h13 h14 h15 h16
  split_ifs at g2 g5 g7 <;> omega

theorem mmB_val (u h : Word) (hu : u.toNat < 2 ^ 33) (s : MachineState) (h6 : s.getReg .x6 = h) (h28 : s.getReg .x28 = u) (pc : Word) :
    let H := u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57
    let t := mmSymB.res.st.toState s pc
    (t.getReg .x28).toNat = H % 135 ∧ (t.getReg .x17).toNat = H / 135 + 1 ∧ t.getReg .x30 = 135#64 := by
  intro H t
  simp only [t, SymState.toState_getReg, mmSymB.res, RegFile.get, E.eval, BinOp.eval, h6, h28]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hO : (u <<< 7 ||| h >>> 57).toNat = H := or57 u h hu
  have hH : H < 2 ^ 40 := by simp only [H]; omega
  rw [BitVec.toNat_add, rv64_remu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide), hO]
  refine ⟨rfl, ?_, trivial⟩
  change (H / 135 + 1) % 2 ^ 64 = _
  omega

theorem mmC_val (u h w q : Word) (hu : u.toNat < 135) (hq : q.toNat ≤ 2 ^ 40) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (pc : Word) :
    let S := u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat
    let t := mmSymC.res.st.toState s pc
    (t.getReg .x5).toNat = S % 2 ^ 64 ∧ (t.getReg .x6).toNat = S / 2 ^ 64 % 2 ^ 57 ∧ (t.getReg .x28).toNat = S / 2 ^ 121 := by
  intro S t
  simp only [t, SymState.toState_getReg, mmSymC.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hm : (q * 7#64).toNat = 7 * q.toNat := by
    rw [BitVec.toNat_mul, show (7#64 : Word).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  generalize q * 7#64 = Q at *
  have g1 := BitVec.toNat_add w Q
  generalize w + Q = w1 at *
  have g2 := sltu_toNat w1 Q
  generalize (if w1.ult Q = true then (1 : Word) else 0) = k at *
  have g3 : (h <<< 7 >>> 7).toNat = h.toNat % 2 ^ 57 := bv_shl_shr_toNat h 7 (by decide)
  generalize h <<< 7 >>> 7 = h1 at *
  have g4 := BitVec.toNat_add h1 k
  generalize h1 + k = h2 at *
  have g5 : (h2 <<< 7 >>> 7).toNat = h2.toNat % 2 ^ 57 := bv_shl_shr_toNat h2 7 (by decide)
  rw [g5, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hSv : S = u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat := rfl
  clear_value S
  have := w.isLt
  clear h5 h6 h28 h17 g5 hs
  have hw1 := w1.isLt
  have k1 : h2.toNat ≤ 2 ^ 57 := by split_ifs at g2 <;> omega
  have k2 : S = u.toNat * 2 ^ 121 + h2.toNat * 2 ^ 64 + w1.toNat := by split_ifs at g2 <;> omega
  have k3 : S / 2 ^ 64 = u.toNat * 2 ^ 57 + h2.toNat := by omega
  have k4 : S / 2 ^ 121 = S / 2 ^ 64 / 2 ^ 57 := by clear * -; omega
  clear g1 g2 g3 g4 hSv
  rw [k4, k3]
  refine ⟨by omega, by omega, by omega⟩

theorem mmD_val (S : Nat) (u h w q : Word) (hS : S / 2 ^ 121 ≤ 135) (hS2 : 7 ≤ S) (hq : 1 ≤ q.toNat) (hu : u.toNat = S / 2 ^ 121)
    (hh : h.toNat = S / 2 ^ 64 % 2 ^ 57) (hw : w.toNat = S % 2 ^ 64) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (h30 : s.getReg .x30 = 135#64) (pc : Word) :
    let T := if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121
    let t := mmSymD.res.st.toState s pc
    NatRegs t .x10 .x11 .x12 T ∧ (t.getReg .x17).toNat = if S / 2 ^ 121 < 135 then q.toNat - 1 else q.toNat := by
  intro T t
  simp only [NatRegs, t, SymState.toState_getReg, mmSymD.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17, h30]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hlt : u.ult 135#64 = decide (S / 2 ^ 121 < 135) := by rw [BitVec.ult, hu]; rfl
  have hSw := w.isLt
  clear h5 h6 h28 h17 h30
  have hcl : S = w.toNat + 2 ^ 64 * h.toNat + 2 ^ 121 * u.toNat := by omega
  by_cases hc : S / 2 ^ 121 < 135
  · have hT : T = S - 7 := if_pos hc
    simp only [hlt, hc, decide_true, if_true]
    rw [show ((1 : Word) + 18446744073709551615#64 &&& 135#64) = 0#64 from rfl, show ((0#64 - 1 : Word) &&& 7#64) = 7#64 from rfl, BitVec.sub_zero]
    have g1 := sltu_toNat w 7#64
    generalize (if w.ult 7#64 = true then (1 : Word) else 0) = k at *
    have g2 : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := or57' u h (by omega)
    generalize h ||| u <<< 57 = X at *
    have g3 := sltu_toNat X k
    generalize (if X.ult k = true then (1 : Word) else 0) = k2 at *
    clear_value T; clear hlt
    rw [show (7#64 : Word).toNat = 7 from rfl] at g1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show (7#64 : Word).toNat = 7 from rfl, BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; split_ifs at g1 <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      split_ifs at g1 g3 <;> omega
    · rw [BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]; have := q.isLt; omega
  · have hT : T = S - 135 * 2 ^ 121 := if_neg hc
    have hu140 : u = 135#64 := BitVec.eq_of_toNat_eq (by rw [hu]; change _ = 135; omega)
    have hun : u.toNat = 135 := by rw [hu140]; rfl
    simp only [hlt, hc, decide_false, if_false, Bool.false_eq_true]
    rw [show ((0 : Word) + 18446744073709551615#64 &&& 135#64) = 135#64 from rfl, show ((0#64 - 0 : Word) &&& 7#64) = 0#64 from rfl, hu140,
      show (135#64 - 135#64 : Word) = 0#64 from rfl, show (0#64 : Word) <<< 57 = 0#64 from rfl, show (0#64 : Word) >>> 7 = 0#64 from rfl,
      BitVec.or_zero, BitVec.sub_zero]
    have k0 : ∀ y : Word, (if y.ult 0#64 = true then (1 : Word) else 0) = 0#64 := fun y => if_neg (by simp [BitVec.ult])
    rw [k0, k0, BitVec.sub_zero]
    clear_value T
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; change 0 = _; omega
    · exact congrArg BitVec.toNat (BitVec.sub_zero q)

private theorem mmIndA : allPcIndep mmA = true := rfl
private theorem mmIndB : allPcIndep mmB = true := rfl
private theorem mmIndC : allPcIndep mmC = true := rfl
private theorem mmIndD : allPcIndep mmD = true := rfl

/-- `mulmod`: `acc * x + c` modulo `P_F`, and the quotient. 50 instructions, 74 cycles. With `x = 2 ^ 32` it is one step of a long division. -/
theorem mulmod_spec {image : Image} {b : Word} (hc : CodeAt image b mulmodC) (s : MachineState) (hpc : s.pc = b) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 50 74 t ∧ Ret s t mulmodClob [] ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have hV : acc * x + c < P_F * 2 ^ 32 := by
    rcases Nat.lt_or_ge x (2 ^ 32) with h | h
    · have := Nat.mul_le_mul (show acc ≤ P_F - 1 by omega) (show x ≤ 2 ^ 32 - 1 by omega)
      simp only [P_F] at *; omega
    · obtain rfl : x = 2 ^ 32 := le_antisymm hx h
      have := hcx rfl; simp only [P_F] at *; omega
  obtain ⟨hH, hS, hm1, hm2⟩ := mm_math _ hV
  have n3 : ∀ y < 2 ^ 129, (BitVec.ofNat 64 y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (y / 2 ^ 64)).toNat + 2 ^ 128 * (BitVec.ofNat 64 (y / 2 ^ 128)).toNat = y ∧
      (BitVec.ofNat 64 (y / 2 ^ 128)).toNat ≤ 1 := fun y hy => by simp only [BitVec.toNat_ofNat]; omega
  have na := n3 acc (by omega)
  have nc := n3 c (by omega)
  have nx : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  -- A: the product
  have s1 := symRun_reloc mmSymA mmIndA (by have h := CodeAt.sub hc 0 16 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by simp [Result.obligs, mmSymA.res, Oblig.all])
  have v1 := mmA_val _ _ _ _ _ _ _ na.2 nc.2 (by rw [nx]; exact hx) s ha.1 ha.2.1 ha.2.2 h13 hcr.1 hcr.2.1 hcr.2.2 (mmSymA.res.pc.eval s + (b - 0x1000#64))
  simp only [na.1, nc.1, nx] at v1
  have r1 : RegsPreserved mulmodClob s (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := mmSymA.res.st) rfl s (mmSymA.res.pc.eval s + (b - 0x1000#64))
  have p1 : (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))).pc = b + BitVec.ofNat 64 (4 * 16) := bv_reloc_eq b _ _ rfl
  generalize mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64)) = t1 at *
  generalize hVd : acc * x + c = V at *
  -- B: the quotient estimate
  have s2 := symRun_reloc mmSymB mmIndB (CodeAt.sub hc 16 7 (by decide)) t1 p1 (by simp [Result.obligs, mmSymB.res, Oblig.all])
  generalize hq2 : mmSymB.res.pc.eval t1 + (b + BitVec.ofNat 64 (4 * 16) - 0x1000#64) = q2 at *
  have v2 := mmB_val _ _ (by rw [v1.2.2]; simp only [P_F] at hV; omega) t1 rfl rfl q2
  have r2 : RegsPreserved mulmodClob t1 (mmSymB.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
  have w2 : (mmSymB.res.st.toState t1 q2).getReg .x5 = t1.getReg .x5 ∧ (mmSymB.res.st.toState t1 q2).getReg .x6 = t1.getReg .x6 := ⟨rfl, rfl⟩
  have m2 := SymState.memEq_of_nil (st := mmSymB.res.st) rfl t1 q2
  have p2 : (mmSymB.res.st.toState t1 q2).pc = b + BitVec.ofNat 64 (4 * 23) := hq2.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymB.res, E.eval]))
  generalize mmSymB.res.st.toState t1 q2 = t2 at *
  have hHv : (t1.getReg .x28).toNat * 2 ^ 7 + (t1.getReg .x6).toNat / 2 ^ 57 = V / 2 ^ 121 := by rw [v1.2.2, v1.2.1]; clear * -; omega
  simp only [hHv] at v2
  -- C: the correction sum
  have s3 := symRun_reloc mmSymC mmIndC (CodeAt.sub hc 23 11 (by decide)) t2 p2 (by simp [Result.obligs, mmSymC.res, Oblig.all])
  generalize hq3 : mmSymC.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64) = q3 at *
  have v3 := mmC_val _ _ _ _ (by rw [v2.1]; exact Nat.mod_lt _ (by decide)) (by rw [v2.2.1]; omega) t2 rfl rfl rfl rfl q3
  have r3 : RegsPreserved mulmodClob t2 (mmSymC.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have w3 : (mmSymC.res.st.toState t2 q3).getReg .x17 = t2.getReg .x17 ∧ (mmSymC.res.st.toState t2 q3).getReg .x30 = t2.getReg .x30 := ⟨rfl, rfl⟩
  have m3 := SymState.memEq_of_nil (st := mmSymC.res.st) rfl t2 q3
  have p3 : (mmSymC.res.st.toState t2 q3).pc = b + BitVec.ofNat 64 (4 * 34) := hq3.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymC.res, E.eval]))
  generalize mmSymC.res.st.toState t2 q3 = t3 at *
  have hSv : (t2.getReg .x28).toNat * 2 ^ 121 + ((t2.getReg .x5).toNat + 2 ^ 64 * ((t2.getReg .x6).toNat % 2 ^ 57)) + 7 * (t2.getReg .x17).toNat =
      V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) := by
    rw [w2.1, w2.2, v2.1, v2.2.1, v1.1, v1.2.1, show V % 2 ^ 121 = V % 2 ^ 64 + 2 ^ 64 * (V / 2 ^ 64 % 2 ^ 64 % 2 ^ 57) by clear * -; omega]
  obtain ⟨S, hSd⟩ : ∃ S, V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) = S := ⟨_, rfl⟩
  rw [hSd] at hS hm1 hm2 hSv
  simp only [hSv] at v3
  -- D: the final subtraction
  have s4 := symRun_reloc mmSymD mmIndD (CodeAt.sub hc 34 15 (by decide)) t3 p3 (by simp [Result.obligs, mmSymD.res, Oblig.all])
  generalize hq4 : mmSymD.res.pc.eval t3 + (b + BitVec.ofNat 64 (4 * 34) - 0x1000#64) = q4 at *
  have v4 := mmD_val S _ _ _ _ hS (by rw [← hSd]; clear * -; omega) (by rw [w3.1, v2.2.1]; clear * -; omega) v3.2.2 v3.2.1 v3.1 t3 rfl rfl rfl rfl
    (w3.2.trans v2.2.2) q4
  have r4 : RegsPreserved mulmodClob t3 (mmSymD.res.st.toState t3 q4) := SymState.regsPreserved rfl t3 _
  have m4 := SymState.memEq_of_nil (st := mmSymD.res.st) rfl t3 q4
  have p4 : (mmSymD.res.st.toState t3 q4).pc = b + BitVec.ofNat 64 (4 * 49) := hq4.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymD.res, E.eval]))
  generalize mmSymD.res.st.toState t3 q4 = t4 at *
  have s5 := Steps.of_ret hc 49 rfl t4 p4
  have hid : ∀ r ∈ mulmodClob, r ∈ mulmodClob := fun _ h => h
  have hr := ((r1.trans r2 hid hid).trans r3 hid hid).trans r4 hid hid
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5 |>.of_eq rfl rfl, ⟨?_, fun r h => MachineState.getReg_setPC.trans (hr r h), fun a _ => ?_⟩, ?_, ?_⟩
  · change t4.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · exact (((m4 a).trans (m3 a)).trans (m2 a)).trans (m1 a)
  · have hT : (if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121) = V % P_F := by
      split_ifs with h
      · exact (hm1 h).2.symm
      · exact (hm2 h).2.symm
    have h4 := v4.1
    simp only [hT] at h4
    simpa only [NatRegs, MachineState.getReg_setPC] using h4
  · have hlt : V / P_F < 2 ^ 64 := lt_of_lt_of_le (Nat.div_lt_of_lt_mul hV) (by decide)
    rw [MachineState.getReg_setPC]
    apply BitVec.eq_of_toNat_eq
    rw [v4.2, w3.1, v2.2.1, bv_ofNat_toNat_of_lt hlt]
    split_ifs with h
    · rw [(hm1 h).1]; rfl
    · exact (hm2 h).1.symm

/-- `mulmod` with a 10-instruction correction block (the bit-57 carry is the carry out of `(h << 7) + (c << 7)`) and
a 13-instruction final block (the mask `-(u < 135)` selects both `u` and the subtrahend `7`). -/
def mulmodC2 : List (BitVec 32) := mulmodC.take 23 ++ [
  0x00700f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x007f9f93#32, 0x01f30333#32, 0x01f33fb3#32,
  0x01fe0e33#32, 0x00735313#32,
  0x01ee3fb3#32, 0x41f888b3#32, 0x41f00fb3#32, 0x01fe7e33#32, 0x007fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32,
  0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]

def mmC2 : List (BitVec 32) := (mulmodC2.drop 23).take 10
shrincs_block mmSymC2 := symRun {} mmC2 0x1000#64 30

theorem mmC2_val (u h w q : Word) (hu : u.toNat < 135) (hq : q.toNat ≤ 2 ^ 40) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (pc : Word) :
    let S := u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat
    let t := mmSymC2.res.st.toState s pc
    (t.getReg .x5).toNat = S % 2 ^ 64 ∧ (t.getReg .x6).toNat = S / 2 ^ 64 % 2 ^ 57 ∧ (t.getReg .x28).toNat = S / 2 ^ 121 := by
  intro S t
  simp only [t, SymState.toState_getReg, mmSymC2.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17]
  have hs : ((7#64 : Word).toNat % 64) = 7 := by decide
  rw [hs]
  have hm : (q * 7#64).toNat = 7 * q.toNat := by
    rw [BitVec.toNat_mul, show (7#64 : Word).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  generalize q * 7#64 = Q at *
  have g1 := BitVec.toNat_add w Q
  generalize w + Q = w1 at *
  have g2 := sltu_toNat w1 Q
  generalize (if w1.ult Q = true then (1 : Word) else 0) = k at *
  have hk : k.toNat ≤ 1 := by split_ifs at g2 <;> omega
  have g3 : (h <<< 7).toNat = h.toNat % 2 ^ 57 * 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have g3k : (k <<< 7).toNat = k.toNat * 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  generalize h <<< 7 = hs7 at *
  generalize k <<< 7 = k7 at *
  have g4 := BitVec.toNat_add hs7 k7
  generalize hs7 + k7 = h2 at *
  have g5 := sltu_toNat h2 k7
  generalize (if h2.ult k7 = true then (1 : Word) else 0) = k2 at *
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hSv : S = u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat := rfl
  clear_value S
  have := w.isLt
  have hw1 := w1.isLt
  have hh2 := h2.isLt
  clear h5 h6 h28 h17 hs
  have k1 : w.toNat + 7 * q.toNat = w1.toNat + 2 ^ 64 * k.toNat := by split_ifs at g2 <;> omega
  have k3a : hs7.toNat + k7.toNat = h2.toNat + 2 ^ 64 * k2.toNat ∧ k2.toNat ≤ 1 := by
    rw [g4] at g5 ⊢; split_ifs at g5 <;> simp only [g5] <;> omega
  have k3 : h.toNat % 2 ^ 57 + k.toNat = h2.toNat / 2 ^ 7 + 2 ^ 57 * k2.toNat ∧ k2.toNat ≤ 1 := by
    omega
  have hd57 : h2.toNat / 2 ^ 7 < 2 ^ 57 := by omega
  clear g1 g2 g3 g3k g4 g5 k3a
  generalize h2.toNat / 2 ^ 7 = d at *
  generalize h.toNat % 2 ^ 57 = hm at *
  subst hSv
  have e1 : (u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * hm) + 7 * q.toNat) =
      (u.toNat + k2.toNat) * 2 ^ 121 + d * 2 ^ 64 + w1.toNat := by
    have : u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * hm) + 7 * q.toNat = u.toNat * 2 ^ 121 + 2 ^ 64 * (hm + k.toNat) + w1.toNat := by
      rw [Nat.mul_add]; omega
    rw [this, k3.1]; ring
  rw [e1, show (u.toNat + k2.toNat) * 2 ^ 121 + d * 2 ^ 64 + w1.toNat = w1.toNat + 2 ^ 64 * ((u.toNat + k2.toNat) * 2 ^ 57 + d) by ring]
  generalize hA : (u.toNat + k2.toNat) * 2 ^ 57 + d = A
  have hdiv : (w1.toNat + 2 ^ 64 * A) / 2 ^ 64 = A := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hw1, Nat.zero_add]
  have hmod : (w1.toNat + 2 ^ 64 * A) % 2 ^ 64 = w1.toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw1]
  have hA57 : A / 2 ^ 57 = u.toNat + k2.toNat := by
    rw [← hA, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hd57, Nat.zero_add]
  have hAm : A % 2 ^ 57 = d := by
    rw [← hA, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd57]
  refine ⟨hmod.symm, by rw [hdiv, hAm], ?_⟩
  rw [show (2 : Nat) ^ 121 = 2 ^ 64 * 2 ^ 57 by norm_num, ← Nat.div_div_eq_div_mul, hdiv, hA57]
  have := k3.2; omega

def mmD2 : List (BitVec 32) := (mulmodC2.drop 33).take 13
shrincs_block mmSymD2 := symRun {} mmD2 0x1000#64 30

theorem mmD2_val (S : Nat) (u h w q : Word) (hS : S / 2 ^ 121 ≤ 135) (hS2 : 7 ≤ S) (hq : 1 ≤ q.toNat) (hu : u.toNat = S / 2 ^ 121)
    (hh : h.toNat = S / 2 ^ 64 % 2 ^ 57) (hw : w.toNat = S % 2 ^ 64) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (h30 : s.getReg .x30 = 135#64) (pc : Word) :
    let T := if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121
    let t := mmSymD2.res.st.toState s pc
    NatRegs t .x10 .x11 .x12 T ∧ (t.getReg .x17).toNat = if S / 2 ^ 121 < 135 then q.toNat - 1 else q.toNat := by
  intro T t
  simp only [NatRegs, t, SymState.toState_getReg, mmSymD2.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17, h30]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hlt : u.ult 135#64 = decide (S / 2 ^ 121 < 135) := by rw [BitVec.ult, hu]; rfl
  have hSw := w.isLt
  clear h5 h6 h28 h17 h30
  have hcl : S = w.toNat + 2 ^ 64 * h.toNat + 2 ^ 121 * u.toNat := by omega
  by_cases hc : S / 2 ^ 121 < 135
  · have hT : T = S - 7 := if_pos hc
    simp only [hlt, hc, decide_true, if_true]
    rw [show (0#64 - 1 : Word) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes,
      show (BitVec.allOnes 64 &&& 7#64 : Word) = 7#64 from by decide]
    have g1 := sltu_toNat w 7#64
    generalize (if w.ult 7#64 = true then (1 : Word) else 0) = k at *
    have g2 : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := or57' u h (by omega)
    generalize h ||| u <<< 57 = X at *
    have g3 := sltu_toNat X k
    generalize (if X.ult k = true then (1 : Word) else 0) = k2 at *
    clear_value T; clear hlt
    rw [show (7#64 : Word).toNat = 7 from rfl] at g1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show (7#64 : Word).toNat = 7 from rfl, BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; split_ifs at g1 <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      split_ifs at g1 g3 <;> omega
    · rw [BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]; have := q.isLt; omega
  · have hT : T = S - 135 * 2 ^ 121 := if_neg hc
    have hun : u.toNat = 135 := by omega
    simp only [hlt, hc, decide_false, if_false, Bool.false_eq_true]
    rw [show (0#64 - 0 : Word) = 0#64 from rfl, BitVec.and_zero, show (0#64 &&& 7#64 : Word) = 0#64 from rfl,
      show (0#64 : Word) <<< 57 = 0#64 from rfl, show (0#64 : Word) >>> 7 = 0#64 from rfl,
      BitVec.or_zero, BitVec.sub_zero]
    have k0 : ∀ y : Word, (if y.ult 0#64 = true then (1 : Word) else 0) = 0#64 := fun y => if_neg (by simp [BitVec.ult])
    rw [k0, k0, BitVec.sub_zero, BitVec.sub_zero]
    clear_value T
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [hT]; omega
    · exact congrArg BitVec.toNat (BitVec.sub_zero q)

/-- `mulmod`: `acc * x + c` modulo `P_F`, and the quotient. 47 instructions, 71 cycles. With `x = 2 ^ 32` it is one step of a long division. -/
theorem mulmod_spec2 {image : Image} {b : Word} (hc : CodeAt image b mulmodC2) (s : MachineState) (hpc : s.pc = b) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 47 71 t ∧ Ret s t mulmodClob [] ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have hV : acc * x + c < P_F * 2 ^ 32 := by
    rcases Nat.lt_or_ge x (2 ^ 32) with h | h
    · have := Nat.mul_le_mul (show acc ≤ P_F - 1 by omega) (show x ≤ 2 ^ 32 - 1 by omega)
      simp only [P_F] at *; omega
    · obtain rfl : x = 2 ^ 32 := le_antisymm hx h
      have := hcx rfl; simp only [P_F] at *; omega
  obtain ⟨hH, hS, hm1, hm2⟩ := mm_math _ hV
  have n3 : ∀ y < 2 ^ 129, (BitVec.ofNat 64 y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (y / 2 ^ 64)).toNat + 2 ^ 128 * (BitVec.ofNat 64 (y / 2 ^ 128)).toNat = y ∧
      (BitVec.ofNat 64 (y / 2 ^ 128)).toNat ≤ 1 := fun y hy => by simp only [BitVec.toNat_ofNat]; omega
  have na := n3 acc (by omega)
  have nc := n3 c (by omega)
  have nx : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  -- A: the product
  have eA : (mulmodC2.drop 0).take 16 = mulmodC.take 16 := by decide
  have eB : (mulmodC2.drop 16).take 7 = (mulmodC.drop 16).take 7 := by decide
  have hcA : CodeAt image b (mulmodC.take 16) := by
    have h := CodeAt.sub hc 0 16 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b, eA] at h
  have hcB : CodeAt image (b + BitVec.ofNat 64 (4 * 16)) ((mulmodC.drop 16).take 7) := by
    have h := CodeAt.sub hc 16 7 (by decide); rwa [eB] at h
  have s1 := symRun_reloc mmSymA rfl hcA s hpc (by simp [Result.obligs, mmSymA.res, Oblig.all])
  have v1 := mmA_val _ _ _ _ _ _ _ na.2 nc.2 (by rw [nx]; exact hx) s ha.1 ha.2.1 ha.2.2 h13 hcr.1 hcr.2.1 hcr.2.2 (mmSymA.res.pc.eval s + (b - 0x1000#64))
  simp only [na.1, nc.1, nx] at v1
  have r1 : RegsPreserved mulmodClob s (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := mmSymA.res.st) rfl s (mmSymA.res.pc.eval s + (b - 0x1000#64))
  have p1 : (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))).pc = b + BitVec.ofNat 64 (4 * 16) := bv_reloc_eq b _ _ rfl
  generalize mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64)) = t1 at *
  generalize hVd : acc * x + c = V at *
  -- B: the quotient estimate
  have s2 := symRun_reloc mmSymB rfl hcB t1 p1 (by simp [Result.obligs, mmSymB.res, Oblig.all])
  generalize hq2 : mmSymB.res.pc.eval t1 + (b + BitVec.ofNat 64 (4 * 16) - 0x1000#64) = q2 at *
  have v2 := mmB_val _ _ (by rw [v1.2.2]; simp only [P_F] at hV; omega) t1 rfl rfl q2
  have r2 : RegsPreserved mulmodClob t1 (mmSymB.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
  have w2 : (mmSymB.res.st.toState t1 q2).getReg .x5 = t1.getReg .x5 ∧ (mmSymB.res.st.toState t1 q2).getReg .x6 = t1.getReg .x6 := ⟨rfl, rfl⟩
  have m2 := SymState.memEq_of_nil (st := mmSymB.res.st) rfl t1 q2
  have p2 : (mmSymB.res.st.toState t1 q2).pc = b + BitVec.ofNat 64 (4 * 23) := hq2.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymB.res, E.eval]))
  generalize mmSymB.res.st.toState t1 q2 = t2 at *
  have hHv : (t1.getReg .x28).toNat * 2 ^ 7 + (t1.getReg .x6).toNat / 2 ^ 57 = V / 2 ^ 121 := by rw [v1.2.2, v1.2.1]; clear * -; omega
  simp only [hHv] at v2
  -- C: the correction sum
  have s3 := symRun_reloc mmSymC2 rfl (CodeAt.sub hc 23 10 (by decide)) t2 p2 (by simp [Result.obligs, mmSymC2.res, Oblig.all])
  generalize hq3 : mmSymC2.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64) = q3 at *
  have v3 := mmC2_val _ _ _ _ (by rw [v2.1]; exact Nat.mod_lt _ (by decide)) (by rw [v2.2.1]; omega) t2 rfl rfl rfl rfl q3
  have r3 : RegsPreserved mulmodClob t2 (mmSymC2.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have w3 : (mmSymC2.res.st.toState t2 q3).getReg .x17 = t2.getReg .x17 ∧ (mmSymC2.res.st.toState t2 q3).getReg .x30 = t2.getReg .x30 := ⟨rfl, rfl⟩
  have m3 := SymState.memEq_of_nil (st := mmSymC2.res.st) rfl t2 q3
  have p3 : (mmSymC2.res.st.toState t2 q3).pc = b + BitVec.ofNat 64 (4 * 33) := hq3.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymC2.res, E.eval]))
  generalize mmSymC2.res.st.toState t2 q3 = t3 at *
  have hSv : (t2.getReg .x28).toNat * 2 ^ 121 + ((t2.getReg .x5).toNat + 2 ^ 64 * ((t2.getReg .x6).toNat % 2 ^ 57)) + 7 * (t2.getReg .x17).toNat =
      V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) := by
    rw [w2.1, w2.2, v2.1, v2.2.1, v1.1, v1.2.1, show V % 2 ^ 121 = V % 2 ^ 64 + 2 ^ 64 * (V / 2 ^ 64 % 2 ^ 64 % 2 ^ 57) by clear * -; omega]
  obtain ⟨S, hSd⟩ : ∃ S, V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) = S := ⟨_, rfl⟩
  rw [hSd] at hS hm1 hm2 hSv
  simp only [hSv] at v3
  -- D: the final subtraction
  have s4 := symRun_reloc mmSymD2 rfl (CodeAt.sub hc 33 13 (by decide)) t3 p3 (by simp [Result.obligs, mmSymD2.res, Oblig.all])
  generalize hq4 : mmSymD2.res.pc.eval t3 + (b + BitVec.ofNat 64 (4 * 33) - 0x1000#64) = q4 at *
  have v4 := mmD2_val S _ _ _ _ hS (by rw [← hSd]; clear * -; omega) (by rw [w3.1, v2.2.1]; clear * -; omega) v3.2.2 v3.2.1 v3.1 t3 rfl rfl rfl rfl
    (w3.2.trans v2.2.2) q4
  have r4 : RegsPreserved mulmodClob t3 (mmSymD2.res.st.toState t3 q4) := SymState.regsPreserved rfl t3 _
  have m4 := SymState.memEq_of_nil (st := mmSymD2.res.st) rfl t3 q4
  have p4 : (mmSymD2.res.st.toState t3 q4).pc = b + BitVec.ofNat 64 (4 * 46) := hq4.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymD2.res, E.eval]))
  generalize mmSymD2.res.st.toState t3 q4 = t4 at *
  have s5 := Steps.of_ret hc 46 rfl t4 p4
  have hid : ∀ r ∈ mulmodClob, r ∈ mulmodClob := fun _ h => h
  have hr := ((r1.trans r2 hid hid).trans r3 hid hid).trans r4 hid hid
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5 |>.of_eq rfl rfl, ⟨?_, fun r h => MachineState.getReg_setPC.trans (hr r h), fun a _ => ?_⟩, ?_, ?_⟩
  · change t4.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · exact (((m4 a).trans (m3 a)).trans (m2 a)).trans (m1 a)
  · have hT : (if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121) = V % P_F := by
      split_ifs with h
      · exact (hm1 h).2.symm
      · exact (hm2 h).2.symm
    have h4 := v4.1
    simp only [hT] at h4
    simpa only [NatRegs, MachineState.getReg_setPC] using h4
  · have hlt : V / P_F < 2 ^ 64 := lt_of_lt_of_le (Nat.div_lt_of_lt_mul hV) (by decide)
    rw [MachineState.getReg_setPC]
    apply BitVec.eq_of_toNat_eq
    rw [v4.2, w3.1, v2.2.1, bv_ofNat_toNat_of_lt hlt]
    split_ifs with h
    · rw [(hm1 h).1]; rfl
    · exact (hm2 h).1.symm

/-! ### Forward differences for the round-14 seeds

A pair is low limb first. Carry tests below compare the sum to its first
operand, as in the unsigned RV64 additions. -/
namespace SeedD

abbrev Pair := Word × Word
def val (p : Pair) : Nat := p.1.toNat + 2^64 * p.2.toNat
def carry (x y : Word) : Word := if (x+y).ult x then 1 else 0
def keep (p : Pair) : Bool := p.2 != 0xffffffffffffffff#64 || p.1.ult 0xffffffffffffff61#64

theorem keep_iff (p : Pair) : keep p = true ↔ val p < P_D := by
  unfold keep val P_D
  simp only [Bool.or_eq_true, bne_iff_ne, BitVec.ult, decide_eq_true_eq,
    ne_eq, ← BitVec.toNat_inj, BitVec.reduceToNat]
  have := p.2.isLt
  omega

theorem carry_eq (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat ∧ (carry x y).toNat ≤ 1 := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [carry, BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split <;> simp only [show (1 : Word).toNat = 1 from rfl, show (0 : Word).toNat = 0 from rfl] <;> omega

def add (p q : Pair) : Pair :=
  let lo := p.1 + q.1
  let u := p.2 + q.2
  let t := carry p.1 q.1
  let hi := u + t
  let ov := carry p.2 q.2 ||| carry u t
  if ov != 0#64 || !keep (lo,hi) then (lo + 159, hi + carry lo 159) else (lo,hi)

theorem val_lt (p : Pair) : val p < 2^128 := by
  have := p.1.isLt
  have := p.2.isLt
  unfold val
  omega

theorem sum_eq (p q : Pair) :
    let t := carry p.1 q.1
    let u := p.2 + q.2
    let ov := carry p.2 q.2 ||| carry u t
    val (p.1 + q.1, u + t) + (if ov ≠ 0#64 then 2^128 else 0) = val p + val q := by
  dsimp only [val]
  obtain ⟨hl,ht⟩ := carry_eq p.1 q.1
  obtain ⟨hu,ha⟩ := carry_eq p.2 q.2
  obtain ⟨hh,hb⟩ := carry_eq (p.2 + q.2) (carry p.1 q.1)
  have := p.2.isLt
  have := q.2.isLt
  simp only [ne_eq, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, BitVec.reduceToNat]
  split <;> omega

theorem fold_eq (p : Pair) :
    val (p.1 + 159, p.2 + carry p.1 159) = (val p + 159) % 2^128 := by
  have hc := (carry_eq p.1 159).1
  have h := val_lt (p.1 + 159, p.2 + carry p.1 159)
  simp only [val, BitVec.toNat_add, BitVec.reduceToNat] at hc h ⊢
  omega

theorem add_eq {p q : Pair} (hp : val p < P_D) (hq : val q < P_D) :
    val (add p q) = (val p + val q) % P_D := by
  have e := sum_eq p q
  unfold add
  dsimp only at e ⊢
  generalize p.1 + q.1 = lo, p.2 + q.2 + carry p.1 q.1 = hi at e ⊢
  have bound := val_lt (lo,hi)
  by_cases h : val p + val q < P_D
  · rw [Nat.mod_eq_of_lt h]
    split at e
    · unfold P_D at h; omega
    · rename_i h0
      have hk := (keep_iff (lo,hi)).mpr (by omega)
      simp only [hk, Bool.not_true, Bool.or_false, bne_iff_ne, h0, if_false]
      omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hr : val (lo+159,hi+carry lo 159) = (val (lo,hi) + 159) % 2^128 := fold_eq (lo,hi)
    split at e
    · rename_i hov
      simp only [Bool.or_eq_true, bne_iff_ne, if_pos (Or.inl hov), hr]
      unfold P_D at *
      omega
    · have hk : keep (lo,hi) = false := Bool.eq_false_iff.mpr (by simp only [ne_eq, keep_iff]; omega)
      simp only [hk, Bool.not_false, Bool.or_true, if_true, hr]
      unfold P_D at *
      omega

def limbs (x : BitVec 128) : Pair :=
  (BitVec.ofNat 64 x.toNat, BitVec.ofNat 64 (x.toNat / 2^64))

theorem val_limbs (x : BitVec 128) : val (limbs x) = x.toNat := by
  have := x.isLt
  simp only [limbs, val, BitVec.toNat_ofNat]
  omega

def halves (xs : List (BitVec 256)) : List Pair :=
  xs.flatMap fun a => [limbs (a.extractLsb' 0 128), limbs (a.extractLsb' 128 128)]

def compact (xs : List (BitVec 256)) : List Pair :=
  let ds := (halves xs).filter keep
  ds ++ List.replicate (2 * D_CALLS - ds.length) (0,0)

theorem compact_eq (xs : List (BitVec 256)) : (compact xs).map val = seedDiffs xs := by
  have eq : ((halves xs).filter keep).map val =
      (xs.flatMap fun a => [(a.extractLsb' 0 128).toNat, (a.extractLsb' 128 128).toNat]).filter (· < P_D) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      unfold halves at *
      simp only [List.flatMap_cons, List.filter_append, List.map_append, ih]
      simp [List.filter_cons, keep_iff, val_limbs, apply_ite (List.map val)]
  have len := congrArg List.length eq
  rw [List.length_map] at len
  unfold compact seedDiffs
  dsimp only
  rw [List.map_append, List.map_replicate, eq, len]
  rfl

theorem compact_lt (xs : List (BitVec 256)) : ∀ p ∈ compact xs, val p < P_D := by
  intro p hp
  rcases List.mem_append.mp hp with hf | hz
  · exact (keep_iff p).mp (List.mem_filter.mp hf).2
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    decide

theorem halves_length (xs : List (BitVec 256)) : (halves xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold halves at *
    rw [List.flatMap_cons, List.length_append, List.length_cons (a := a), ih]
    simp; omega

theorem compact_len (xs : List (BitVec 256)) (h : xs.length = D_CALLS) :
    (compact xs).length = 126 := by
  have hn := halves_length xs
  have := List.length_filter_le keep (halves xs)
  unfold compact
  dsimp only
  rw [List.length_append, List.length_replicate]
  unfold D_CALLS at *
  omega

/-- Each new low pair uses the old pair immediately to its right. -/
def update : List Pair → List Pair
  | [] => []
  | [p] => [p]
  | p :: q :: ps => add p q :: update (q :: ps)

theorem update_eq : ∀ ps : List Pair, (∀ p ∈ ps, val p < P_D) →
    (update ps).map val = diffStep (ps.map val) ∧ (∀ p ∈ update ps, val p < P_D)
  | [], h => ⟨rfl,h⟩
  | [_], h => ⟨rfl,h⟩
  | p :: q :: ps, h => by
    obtain ⟨he,hb⟩ := update_eq (q :: ps) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := add_eq (h p (by simp)) (h q (by simp))
    rw [update, List.map_cons, he, ha]
    refine ⟨rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ha]; exact Nat.mod_lt _ (by decide)
    · exact hb _ hx

def outputs : Nat → List Pair → List Node
  | 0, _ => []
  | 1, ps => [seedNode (BitVec.ofNat 128 (val (ps.headD (0,0))))]
  | n+2, ps => seedNode (BitVec.ofNat 128 (val (ps.headD (0,0)))) :: outputs (n+1) (update ps)

theorem outputs_eq : ∀ n ps, (∀ p ∈ ps, val p < P_D) →
    outputs n ps = seedRow n (ps.map val)
  | 0, _, _ => rfl
  | 1, ps, _ => by cases ps <;> rfl
  | n+2, ps, h => by
    obtain ⟨he,hb⟩ := update_eq ps h
    rw [outputs, seedRow, outputs_eq (n+1) _ hb, he]
    cases ps <;> rfl

theorem seeds (xs : List (BitVec 256)) (n : Nat) :
    outputs n (compact xs) = seedRow n (seedDiffs xs) := by
  rw [outputs_eq _ _ (compact_lt xs), compact_eq]

/-! ### RV64 compaction and difference loops -/

open ShrincsGolfCandidate.S2769.Machine.Sr

def ltBit (x y : Word) : Word := if x.ult y then 1 else 0
def flag (lo hi : Word) : Word :=
  ltBit lo 0xffffffffffffff61#64 ||| ltBit hi 0xffffffffffffffff#64

theorem flag_eq (lo hi : Word) : flag lo hi = if keep (lo,hi) then 1 else 0 := by
  have he : hi.ult 0xffffffffffffffff#64 = true ↔ hi ≠ 0xffffffffffffffff#64 := by
    simp only [BitVec.ult, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.reduceToNat]
    have := hi.isLt
    omega
  simp only [flag, ltBit, keep, Bool.or_eq_true, bne_iff_ne, he]
  split_ifs <;> first | rfl | tauto

def rawAdd (p q : Pair) : Pair :=
  let lo := p.1 + q.1
  let u := p.2 + q.2
  let t := carry p.1 q.1
  let hi := u + t
  let ov := carry p.2 q.2 ||| carry u t
  let w := (0#64 - (ov ||| (flag lo hi ^^^ 1#64))) &&& 159#64
  (lo + w, hi + carry lo w)

theorem rawAdd_eq (p q : Pair) : rawAdd p q = add p q := by
  have hb (x y : Word) : carry x y = 0#64 ∨ carry x y = 1#64 := by
    unfold carry
    split <;> decide
  have hc (x : Word) : carry x 0#64 = 0#64 := by simp [carry, BitVec.ult]
  unfold rawAdd add
  dsimp only
  rw [flag_eq]
  generalize p.1 + q.1 = lo
  generalize carry p.1 q.1 = t
  generalize p.2 + q.2 + t = hi
  rcases hb p.2 q.2 with h | h <;> rw [h] <;>
    rcases hb (p.2+q.2) t with k | k <;> rw [k] <;>
    cases hk : keep (lo,hi) <;> simp [hc]

shrincs_block dAdd := symRun {} ((CODE_SG_seed_d.drop 56).take 17) 0x1000#64 17
theorem add_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 56) :
    ∃ t, Stp signImage SG_PC_seed_d 17 73 [.x5,.x6,.x7,.x28,.x29,.x30] s t ∧
      (t.getReg .x7,t.getReg .x29) = add (s.getReg .x14,s.getReg .x15) (s.getReg .x16,s.getReg .x17) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc dAdd rfl (CodeAt.sub codeAt_SG_seed_d 56 17 (by decide)) s hp (by trivial),
    ?_, SymState.regsPreserved rfl s _⟩, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [dAdd.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [← rawAdd_eq]
    rfl

def readPair (s : MachineState) (a : Word) : Pair := (s.getMem a,s.getMem (a+8#64))
def storePair (s t : MachineState) (a : Word) (p : Pair) : Prop :=
  ∀ x, t.getMem x = if x = a+8#64 then p.2 else if x = a then p.1 else s.getMem x

abbrev changes : List Reg := [.x5,.x6,.x7,.x10,.x14,.x15,.x16,.x17,.x28,.x29,.x30]

shrincs_block dRead := symRun {} ((CODE_SG_seed_d.drop 52).take 4) 0x1000#64 4
theorem read_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 52)
    (h0 : Ok (s.getReg .x10)) (h8 : Ok (s.getReg .x10 + 8#64))
    (h16 : Ok (s.getReg .x10 + 16#64)) (h24 : Ok (s.getReg .x10 + 24#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 4 56 [.x14,.x15,.x16,.x17] s t ∧
      (t.getReg .x14,t.getReg .x15) = readPair s (s.getReg .x10) ∧
      (t.getReg .x16,t.getReg .x17) = readPair s (s.getReg .x10+16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc dRead rfl (CodeAt.sub codeAt_SG_seed_d 52 4 (by decide)) s hp (by
    simp only [Result.obligs, dRead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h24,h16,h8,h0⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [dRead.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rfl
  · unfold readPair
    rw [BitVec.add_assoc]
    rfl

shrincs_block dStore := symRun {} ((CODE_SG_seed_d.drop 73).take 4) 0x1000#64 4
theorem store_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 73)
    (h0 : Ok (s.getReg .x10)) (h8 : Ok (s.getReg .x10 + 8#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 4 (if s.getReg .x10+16#64 = s.getReg .x11 then 77 else 52) [.x10] s t ∧
      t.getReg .x10 = s.getReg .x10+16#64 ∧ storePair s t (s.getReg .x10) (s.getReg .x7,s.getReg .x29) := by
  refine ⟨_, ⟨symRun_reloc dStore rfl (CodeAt.sub codeAt_SG_seed_d 73 4 (by decide)) s hp (by
    simp only [Result.obligs, dStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8,h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, fun a => by
      simp only [SymState.toState_getMem, dStore.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [dStore.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem pair_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 52)
    (h0 : Ok (s.getReg .x10)) (h8 : Ok (s.getReg .x10 + 8#64))
    (h16 : Ok (s.getReg .x10 + 16#64)) (h24 : Ok (s.getReg .x10 + 24#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 25 (if s.getReg .x10+16#64 = s.getReg .x11 then 77 else 52) changes s t ∧
      t.getReg .x10 = s.getReg .x10+16#64 ∧ storePair s t (s.getReg .x10)
        (add (readPair s (s.getReg .x10)) (readPair s (s.getReg .x10+16#64))) := by
  obtain ⟨u,h,p,q,m⟩ := read_step s hp h0 h8 h16 h24
  obtain ⟨v,k,r,n⟩ := add_step u h.pc
  have x := (k.keep .x10).trans (h.keep .x10)
  have y := (k.keep .x11).trans (h.keep .x11)
  obtain ⟨t,l,j,z⟩ := store_step v k.pc (by rwa [x]) (by rwa [x])
  rw [p,q] at r
  rw [x,y] at l
  rw [x] at j
  rw [x,r] at z
  exact ⟨t,(h.trans k changes).trans l changes,j,fun a => by rw [z,n,m]⟩

abbrev ptr (n : Nat) := BitVec.ofNat 64 n

def Cells (s : MachineState) (a : Nat) : List Pair → Prop
  | [] => True
  | p :: ps => readPair s (ptr a) = p ∧ Cells s (a+16) ps

def Outside (s t : MachineState) (a b : Nat) : Prop :=
  ∀ x : Word, x.toNat < a ∨ b ≤ x.toNat → t.getMem x = s.getMem x

theorem Cells.frame {s t : MachineState} {ps : List Pair} {a : Nat}
    (h : Cells s a ps) (hl : a+16*ps.length ≤ MEMORY_BYTES)
    (he : ∀ x : Word, a ≤ x.toNat → x.toNat < a+16*ps.length → t.getMem x = s.getMem x) :
    Cells t a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    rw [Cells] at h ⊢
    rw [List.length_cons] at hl he
    have e0 : (ptr a).toNat = a := tn (by omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [ad8]; exact tn (by omega)
    exact ⟨by unfold readPair; rw [he _ (by omega) (by omega), he (ptr a+8#64) (by omega) (by omega)]; exact h.1,
      ih h.2 (by omega) (fun x l u => he x (by omega) (by omega))⟩

theorem storePair.out {s t : MachineState} {p : Pair} {a : Nat}
    (h : storePair s t (ptr a) p) (ha : a+16 ≤ MEMORY_BYTES) :
    readPair t (ptr a) = p ∧ Outside s t a (a+16) := by
  have e0 : (ptr a).toNat = a := tn (by omega)
  have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [ad8]; exact tn (by omega)
  have ne : ptr a ≠ ptr a + 8#64 := by intro e; rw [e] at e0; omega
  constructor
  · unfold readPair
    rw [h,h,if_neg ne,if_pos rfl,if_pos rfl]
  · intro x hx
    rw [h,if_neg (show x ≠ ptr a + 8#64 by rintro rfl; omega),
      if_neg (show x ≠ ptr a by rintro rfl; omega)]

theorem update_step {s : MachineState} {a : Nat} {p q : Pair} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d 52) (hx : s.getReg .x10 = ptr a)
    (hy : s.getReg .x11 = ptr (a+16*(ps.length+1)))
    (ha : a % 8 = 0) (hl : a+16*(ps.length+2) ≤ MEMORY_BYTES)
    (hc : Cells s a (p :: q :: ps)) :
    ∃ t, Stp signImage SG_PC_seed_d (25*(ps.length+1)) 77 changes s t ∧
      Cells t a (update (p :: q :: ps)) ∧ Outside s t a (a+16*(ps.length+1)) := by
  induction ps generalizing s a p q <;> (
    obtain ⟨u,h,k,w⟩ := pair_step s hp
      (by rw [hx]; exact ok ha (by omega))
      (by rw [hx,ad8]; exact ok (by omega) (by omega))
      (by rw [hx,ad8]; exact ok (by omega) (by omega))
      (by rw [hx,ad8]; exact ok (by omega) (by omega))
    rw [Cells] at hc
    rw [hx,ad8,hy] at h
    rw [hx,ad8] at k
    rw [hx,ad8,hc.1,(show readPair s (ptr (a+16)) = q from (Cells.eq_2 .. ▸ hc.2).1)] at w
    obtain ⟨r,o⟩ := w.out (by omega)
    have tail := hc.2.frame (t := u) (by rw [List.length_cons]; omega)
      (fun x l _ => o x (Or.inr l))
    rw [update])
  case nil =>
    simp only [List.length_nil, if_true] at h
    exact ⟨u,h,⟨r,tail⟩,o⟩
  case cons b ps ih =>
    rw [List.length_cons] at hl hy h ⊢
    have ne := ne' (x := a+16) (y := a+16*(ps.length+1+1)) (by omega) (by omega) (by omega)
    rw [if_neg ne] at h
    obtain ⟨t,j,c,f⟩ := ih h.pc k ((h.keep .x11).trans (hy.trans (congrArg ptr (by omega))))
      (by omega) (by omega) tail
    have step := h.trans j changes
    rw [show 25 + 25*(ps.length+1) = 25*(ps.length+1+1) by omega] at step
    refine ⟨t,step,⟨?_,c⟩,fun x l => (f x (by omega)).trans (o x (by omega))⟩
    have e0 : (ptr a).toNat = a := tn (by omega)
    have e8 : (ptr a + 8#64).toNat = a+8 := by rw [ad8]; exact tn (by omega)
    unfold readPair
    rw [f (ptr a) (by omega),f (ptr a+8#64) (by omega)]
    exact r

abbrev rowChanges : List Reg := [.x5,.x6,.x7,.x10,.x12,.x14,.x15,.x16,.x17,.x28,.x29,.x30]

shrincs_block dEmit := symRun {} ((CODE_SG_seed_d.drop 45).take 7) 0x1000#64 7
theorem emit_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 45)
    (h0 : Ok (s.getReg .x12)) (h8 : Ok (s.getReg .x12 + 8#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 7 (if s.getReg .x12+16#64 = s.getReg .x13 then 78 else 52)
      [.x10,.x12,.x14,.x15] s t ∧ t.getReg .x10 = 0x610000#64 ∧
      t.getReg .x12 = s.getReg .x12+16#64 ∧ storePair s t (s.getReg .x12) (readPair s 0x610000#64) := by
  refine ⟨_, ⟨symRun_reloc dEmit rfl (CodeAt.sub codeAt_SG_seed_d 45 7 (by decide)) s hp (by
    simp only [Result.obligs, dEmit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8,h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl,rfl,fun a => by
      simp only [SymState.toState_getMem, dEmit.res, memEval, Addr.eval, E.eval, BitVec.add_zero,readPair]
      rfl⟩
  rw [SymState.toState_pc]; dsimp only [dEmit.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block dBack := symRun {} ((CODE_SG_seed_d.drop 77).take 1) 0x1000#64 1
theorem back_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 77) :
    ∃ t, Stp signImage SG_PC_seed_d 1 45 [] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  refine ⟨_, ⟨symRun_reloc dBack rfl (CodeAt.sub codeAt_SG_seed_d 77 1 (by decide)) s hp (by trivial),
    ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [dBack.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

def Nodes (s : MachineState) (a : Nat) : List Node → Prop
  | [] => True
  | p :: ps => seedNode (BitVec.ofNat 128 (val (readPair s (ptr a)))) = p ∧ Nodes s (a+16) ps

theorem update_length (ps : List Pair) : (update ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => rw [update,List.length_cons,ih,List.length_cons]; rfl

def RowFrame (s t : MachineState) (a b : Nat) : Prop :=
  ∀ x : Word, (x.toNat < 0x610000 ∨ 0x6107e0 ≤ x.toNat) →
    (x.toNat < a ∨ b ≤ x.toNat) → t.getMem x = s.getMem x

theorem emit_loop {s : MachineState} {a n : Nat} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d 45) (hx : s.getReg .x11 = 0x6107d0#64)
    (hy : s.getReg .x12 = ptr a) (hz : s.getReg .x13 = ptr (a+16*(n+1)))
    (ha : a % 8 = 0) (lo : 0x611000 ≤ a) (hi : a+16*(n+1) ≤ MEMORY_BYTES)
    (len : ps.length = 126) (hc : Cells s 0x610000 ps) :
    ∃ t, Stp signImage SG_PC_seed_d (7+3133*n) 78 rowChanges s t ∧
      Nodes t a (outputs (n+1) ps) ∧ RowFrame s t a (a+16*(n+1)) := by
  induction n generalizing s a ps <;> (
    obtain ⟨p,q,l,rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with
      | nil => simp at len
      | cons p ps =>
        cases ps with
        | nil => simp at len
        | cons q l => exact ⟨p,q,l,rfl⟩
    obtain ⟨u,h,i,j,m⟩ := emit_step s hp (by rw [hy]; exact ok ha (by omega))
      (by rw [hy,ad8]; exact ok (by omega) (by omega))
    rw [hy,hz,ad8] at h
    rw [hy,ad8] at j
    rw [Cells] at hc
    rw [hy,hc.1] at m
    obtain ⟨r,o⟩ := m.out (by omega)
    rw [outputs])
  case zero =>
    simp only [if_true] at h
    exact ⟨u,⟨h.run,h.pc,h.regs.mono (by decide)⟩,
      ⟨by rw [r]; rfl,trivial⟩,fun x _ g => o x g⟩
  case succ n ih =>
    have ne := ne' (x := a+16) (y := a+16*(n+1+1)) (by omega) (by omega) (by omega)
    rw [if_neg ne] at h
    have H : Cells u 0x610000 (p::q::l) :=
      Cells.frame (s := s) ⟨hc.1,hc.2⟩ (by rw [len]; decide)
        (fun x _ b => o x (Or.inl (by rw [len] at b; omega)))
    have ll : l.length = 124 := by simp only [List.length_cons] at len; omega
    obtain ⟨v,k,c,f⟩ := update_step h.pc i (by rw [h.keep .x11,hx,ll]) (by decide)
      (by rw [ll]; decide) H
    rw [ll] at k f
    obtain ⟨w,z,mm⟩ := back_step v k.pc
    have len' := (update_length _).trans len
    obtain ⟨t,tj,tc,tf⟩ := ih z.pc (by rw [z.keep .x11,k.keep .x11,h.keep .x11,hx])
      (by rw [z.keep .x12,k.keep .x12,j]) (by
        rw [z.keep .x13,k.keep .x13,h.keep .x13,hz,show a+16*(n+1+1) = a+16+16*(n+1) by omega])
      (by omega) (by omega) (by omega) len' (c.frame (by rw [len']; decide) (fun x _ _ => mm x))
    have step := ((h.trans k rowChanges).trans z rowChanges).trans tj rowChanges
    rw [show 7+25*(124+1)+1+(7+3133*n) = 7+3133*(n+1) by omega] at step
    refine ⟨t,step,⟨?_,tc⟩,fun x g b => (tf x g (by omega)).trans
      ((mm x).trans ((f x (by omega)).trans (o x (by omega))))⟩
    have e0 : (ptr a).toNat = a := tn (by omega)
    have e8 : (ptr a + 8#64).toNat = a+8 := by rw [ad8]; exact tn (by omega)
    have e : readPair t (ptr a) = p := by
      unfold readPair
      rw [tf (ptr a) (by omega) (by omega),tf (ptr a+8#64) (by omega) (by omega),
        mm,mm,f (ptr a) (by omega),f (ptr a+8#64) (by omega)]
      exact r
    rw [e]
    rfl

abbrev allChanges : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30]

shrincs_block dInit := symRun {} ((CODE_SG_seed_d.drop 41).take 4) 0x1000#64 4
theorem init_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 41) :
    ∃ t, Stp signImage SG_PC_seed_d 4 45 [.x11,.x12,.x13] s t ∧
      t.getReg .x11 = 0x6107d0#64 ∧ t.getReg .x12 = 0x611000#64 ∧ t.getReg .x13 = 0x619000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc dInit rfl (CodeAt.sub codeAt_SG_seed_d 41 4 (by decide)) s hp (by trivial),
    ?_, SymState.regsPreserved rfl s _⟩, rfl,rfl,rfl,SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [dInit.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Starting with the compacted answers, emit all 2048 nodes, stopping before ret. -/
theorem row_step {s : MachineState} {xs : List (BitVec 256)}
    (hp : s.pc = ad SG_PC_seed_d 41) (hx : xs.length = D_CALLS)
    (hc : Cells s 0x610000 (compact xs)) :
    ∃ t, Stp signImage SG_PC_seed_d (4+7+3133*2047) 78 allChanges s t ∧
      Nodes t 0x611000 (seedRow 2048 (seedDiffs xs)) ∧ RowFrame s t 0x611000 0x619000 := by
  obtain ⟨u,h,i,j,k,m⟩ := init_step s hp
  have len := compact_len xs hx
  obtain ⟨t,z,c,f⟩ := emit_loop (a := 0x611000) (n := 2047) h.pc i j k (by decide) (by decide)
    (by decide) len (hc.frame (by rw [len]; decide) (fun x _ _ => m x))
  rw [seeds] at c
  exact ⟨t,h.trans z allChanges,c,fun x l b => (f x l b).trans (m x)⟩

abbrev filterChanges : List Reg := [.x10,.x11,.x14,.x15,.x16,.x17]

shrincs_block dFilter := symRun {} ((CODE_SG_seed_d.drop 25).take 11) 0x1000#64 11
theorem filter_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 25)
    (h0 : Ok (s.getReg .x10)) (h8 : Ok (s.getReg .x10 + 8#64))
    (j0 : Ok (s.getReg .x11)) (j8 : Ok (s.getReg .x11 + 8#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 11 (if s.getReg .x10+16#64 = s.getReg .x13 then 36 else 25)
        filterChanges s t ∧
      t.getReg .x10 = s.getReg .x10+16#64 ∧
      t.getReg .x11 = s.getReg .x11 + (if keep (readPair s (s.getReg .x10)) then 16#64 else 0#64) ∧
      storePair s t (s.getReg .x11) (readPair s (s.getReg .x10)) := by
  refine ⟨_, ⟨symRun_reloc dFilter rfl (CodeAt.sub codeAt_SG_seed_d 25 11 (by decide)) s hp (by
    simp only [Result.obligs, dFilter.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨j8,j0,h8,h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl,?_,fun a => by
      simp only [SymState.toState_getMem, dFilter.res, memEval, Addr.eval, E.eval, BitVec.add_zero,readPair]; rfl⟩
  · rw [SymState.toState_pc]; dsimp only [dFilter.res, E.eval]; exact pcF (by sr_c) rfl rfl
  · have eq (lo hi : Word) : flag lo hi <<< 4 = if keep (lo,hi) then 16#64 else 0#64 := by
      rw [flag_eq]
      split <;> rfl
    unfold readPair
    rw [← eq]
    rfl

shrincs_block dPad := symRun {} ((CODE_SG_seed_d.drop 37).take 4) 0x1000#64 4
theorem pad_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 37)
    (h0 : Ok (s.getReg .x11)) (h8 : Ok (s.getReg .x11 + 8#64)) :
    ∃ t, Stp signImage SG_PC_seed_d 4 (if s.getReg .x11+16#64 = s.getReg .x13 then 41 else 37)
      [.x11] s t ∧ t.getReg .x11 = s.getReg .x11+16#64 ∧ storePair s t (s.getReg .x11) (0,0) := by
  refine ⟨_, ⟨symRun_reloc dPad rfl (CodeAt.sub codeAt_SG_seed_d 37 4 (by decide)) s hp (by
    simp only [Result.obligs, dPad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8,h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl,fun a => by
      simp only [SymState.toState_getMem, dPad.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [dPad.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block dCheck := symRun {} ((CODE_SG_seed_d.drop 36).take 1) 0x1000#64 1
theorem check_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 36) :
    ∃ t, Stp signImage SG_PC_seed_d 1 (if s.getReg .x11 = s.getReg .x13 then 41 else 37) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc dCheck rfl (CodeAt.sub codeAt_SG_seed_d 36 1 (by decide)) s hp (by trivial),
    ?_, SymState.regsPreserved rfl s _⟩,SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [dCheck.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem Outside.front {s t : MachineState} {a b : Nat} (h : Outside s t (a+16) b)
    (hi : a+16 ≤ MEMORY_BYTES) : readPair t (ptr a) = readPair s (ptr a) := by
  have e0 : (ptr a).toNat = a := tn (by omega)
  have e8 : (ptr a + 8#64).toNat = a+8 := by rw [ad8]; exact tn (by omega)
  unfold readPair
  rw [h (ptr a) (by omega),h (ptr a+8#64) (by omega)]

theorem pad_loop {s : MachineState} {a n : Nat}
    (hp : s.pc = ad SG_PC_seed_d 37) (hy : s.getReg .x11 = ptr a)
    (hz : s.getReg .x13 = ptr (a+16*(n+1))) (ha : a % 8 = 0)
    (hi : a+16*(n+1) ≤ MEMORY_BYTES) :
    ∃ t, Stp signImage SG_PC_seed_d (4*(n+1)) 41 [.x11] s t ∧
      Cells t a (List.replicate (n+1) (0,0)) ∧ Outside s t a (a+16*(n+1)) := by
  induction n generalizing s a <;> (
    obtain ⟨u,h,i,m⟩ := pad_step s hp (by rw [hy]; exact ok ha (by omega))
      (by rw [hy,ad8]; exact ok (by omega) (by omega))
    rw [hy,hz,ad8] at h
    rw [hy,ad8] at i
    rw [hy] at m
    obtain ⟨r,o⟩ := m.out (by omega)
    rw [List.replicate_succ])
  case zero =>
    simp only [if_true] at h
    exact ⟨u,h,⟨r,trivial⟩,o⟩
  case succ n ih =>
    have ne := ne' (x := a+16) (y := a+16*(n+1+1)) (by omega) (by omega) (by omega)
    rw [if_neg ne] at h
    obtain ⟨t,z,c,f⟩ := ih h.pc i (by rw [h.keep .x13,hz,show a+16*(n+1+1) = a+16+16*(n+1) by omega])
      (by omega) (by omega)
    have step := h.trans z [.x11]
    rw [show 4+4*(n+1) = 4*(n+1+1) by omega] at step
    exact ⟨t,step,⟨(f.front (by omega)).trans r,c⟩,fun x g => (f x (by omega)).trans (o x (by omega))⟩

theorem pad_start {s : MachineState} {a n : Nat}
    (hp : s.pc = ad SG_PC_seed_d 36) (hy : s.getReg .x11 = ptr a)
    (hz : s.getReg .x13 = ptr (a+16*n)) (ha : a % 8 = 0)
    (hi : a+16*n ≤ MEMORY_BYTES) :
    ∃ t, Stp signImage SG_PC_seed_d (1+4*n) 41 filterChanges s t ∧
      Cells t a (List.replicate n (0,0)) ∧ Outside s t a (a+16*n) := by
  obtain ⟨u,h,m⟩ := check_step s hp
  rw [hy,hz] at h
  cases n with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,if_true] at h
    exact ⟨u,⟨h.run,h.pc,h.regs.mono (by decide)⟩,trivial,fun x _ => m x⟩
  | succ n =>
    have ne := ne' (x := a) (y := a+16*(n+1)) (by omega) hi (by omega)
    rw [if_neg ne] at h
    obtain ⟨t,z,c,f⟩ := pad_loop h.pc ((h.keep .x11).trans hy) ((h.keep .x13).trans hz) ha hi
    exact ⟨t,h.trans z filterChanges,c,fun x g => (f x g).trans (m x)⟩

/-- The output cursor never overtakes unread input. A rejected pair can be
written speculatively since padding overwrites every unused cell. -/
theorem compact_loop {s : MachineState} {a b n : Nat} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d (if ps = [] then 36 else 25))
    (hx : s.getReg .x10 = ptr a) (hy : s.getReg .x11 = ptr b)
    (hz : s.getReg .x13 = ptr (b+16*n)) (ha : a % 8 = 0) (hb : b % 8 = 0)
    (lo : b ≤ a) (he : a+16*ps.length = b+16*n) (hi : b+16*n ≤ MEMORY_BYTES)
    (hc : Cells s a ps) :
    ∃ t, Stp signImage SG_PC_seed_d (11*ps.length+1+4*(n-(ps.filter keep).length)) 41 filterChanges s t ∧
      Cells t b (ps.filter keep ++ List.replicate (n-(ps.filter keep).length) (0,0)) ∧
      Outside s t b (b+16*n) := by
  induction ps generalizing s a b n with
  | nil =>
    simp only [if_true] at hp
    simpa using pad_start hp hy hz hb hi
  | cons p ps ih =>
    simp only [List.length_cons] at he ⊢
    simp only [List.cons_ne_nil,if_false] at hp
    obtain ⟨u,h,i,j,m⟩ := filter_step s hp
      (by rw [hx]; exact ok ha (by omega)) (by rw [hx,ad8]; exact ok (by omega) (by omega))
      (by rw [hy]; exact ok hb (by omega)) (by rw [hy,ad8]; exact ok (by omega) (by omega))
    rw [Cells] at hc
    rw [hx,hz,ad8] at h
    rw [hx,ad8] at i
    rw [hy,hx,hc.1] at j m
    obtain ⟨r,o⟩ := m.out (by omega)
    have tail := hc.2.frame (t := u) (by omega) (fun x l _ => o x (Or.inr (by omega)))
    have pc : u.pc = ad SG_PC_seed_d (if ps = [] then 36 else 25) := by
      rw [h.pc]
      by_cases e : ps = []
      · subst ps
        simp only [List.length_nil] at he
        rw [show b+16*n = a+16 by omega,if_pos rfl,if_pos rfl]
      · have := List.length_pos_iff.mpr e
        have ne := ne' (x := a+16) (y := b+16*n) (by omega) hi (by omega)
        rw [if_neg ne,if_neg e]
    have hn := List.length_filter_le keep ps
    cases hk : keep p with
    | false =>
      simp only [hk, Bool.false_eq_true, if_false, BitVec.add_zero] at j
      obtain ⟨t,z,c,f⟩ := ih pc i j ((h.keep .x13).trans hz) (by omega) hb (by omega) (by omega) hi tail
      have step := h.trans z filterChanges
      simp only [List.filter_cons,hk,Bool.false_eq_true,if_false]
      exact ⟨t,by convert step using 1; omega,c,fun x g => (f x g).trans (o x (by omega))⟩
    | true =>
      simp only [hk,if_true,ad8] at j
      have e : b+16*n = b+16+16*(n-1) := by omega
      obtain ⟨t,z,c,f⟩ := ih (n := n-1) pc i j (by rw [h.keep .x13,hz,← e])
        (by omega) (by omega) (by omega) (by omega) (by omega) tail
      have step := h.trans z filterChanges
      simp only [List.filter_cons,hk,if_true,List.length_cons,List.cons_append]
      rw [show n-((ps.filter keep).length+1) = n-1-(ps.filter keep).length by omega]
      exact ⟨t,by convert step using 1; omega,⟨(f.front (by omega)).trans r,c⟩,
        fun x g => (f x (by omega)).trans (o x (by omega))⟩

shrincs_block dStart := symRun {} ((CODE_SG_seed_d.drop 23).take 2) 0x1000#64 2
theorem start_step (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 23) :
    ∃ t, Stp signImage SG_PC_seed_d 2 25 [.x10,.x11] s t ∧
      t.getReg .x10 = 0x610000#64 ∧ t.getReg .x11 = 0x610000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc dStart rfl (CodeAt.sub codeAt_SG_seed_d 23 2 (by decide)) s hp (by trivial),
    ?_, SymState.regsPreserved rfl s _⟩, rfl,rfl,SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [dStart.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Entire deterministic suffix after the last PRF loop branch, including ret. -/
theorem finish {s : MachineState} {xs : List (BitVec 256)}
    (hp : s.pc = ad SG_PC_seed_d 23) (he : s.getReg .x13 = 0x6107e0#64)
    (hx : xs.length = D_CALLS) (hc : Cells s 0x610000 (halves xs)) :
    ∃ t k, Steps signImage s k k t ∧ k ≤ 6420000 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved allChanges s t ∧ Nodes t 0x611000 (seedRow 2048 (seedDiffs xs)) ∧
      RowFrame s t 0x611000 0x619000 := by
  obtain ⟨u,h,i,j,m⟩ := start_step s hp
  have hn : (halves xs).length = 126 := by rw [halves_length,hx]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hn; contradiction
  obtain ⟨v,z,c,f⟩ := compact_loop (a := 0x610000) (b := 0x610000) (n := 126) (ps := halves xs)
    (by rw [if_neg hne]; exact h.pc) i j ((h.keep .x13).trans he) (by decide) (by decide)
    le_rfl (by rw [hn]) (by decide) (hc.frame (by rw [hn]; decide) (fun x _ _ => m x))
  obtain ⟨w,l,ns,o⟩ := row_step z.pc hx c
  have st := (h.trans z allChanges).trans l allChanges
  refine ⟨_,_,st.run.trans (Steps.of_ret codeAt_SG_seed_d 78 rfl _ st.pc),?_,?_,?_,ns,?_⟩
  · rw [hn]
    omega
  · change w.getReg .x1 &&& ~~~1#64 = _
    rw [st.keep .x1]
  · intro x g
    rw [MachineState.getReg_setPC, st.keep x g]
  · intro x g b
    exact (o x g b).trans ((f x g).trans (m x))

end SeedD

end ShrincsGolfCandidate.S2769.Machine
