import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.VmHybrid
import ShrincsGolfCandidate.Match.BudCode

/-! # `ht_sign`: tools and arithmetic that do not depend on the image -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

/-! ### Costs and runs -/

theorem cost_add {a b : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (h' : Cost b K' B') : Cost (a.add b) (K + K') (B + B') := by
  unfold Cost ExecCost.add at *; constructor <;> simp only [Nat.mul_add] <;> omega
theorem cost_mono {a : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (hK : K ≤ K') (hB : B ≤ B') : Cost a K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem cost_pre {c : ExecCost} {K B k cyc : Nat} (h : Cost c K B) : Cost ((ExecCost.mk k cyc 0 0).add c) (cyc + K) B :=
  ⟨by have := h.1; simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using h.2⟩

/-- Straight-line cold steps, then a hybrid run. -/
theorem srun {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : SafeSteps coldSignImage s k cyc t)
    (hr : HybridSimRun t ideal m (fun u a c => Q u a ((ExecCost.mk (28 * k) (28 * k) 0 0).add c))) (hm : 28 * k + m ≤ m') : HybridSimRun s ideal m' Q :=
  (HybridSimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line cold steps that end the computation. -/
theorem sdone {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : SafeSteps coldSignImage s k cyc t) (hq : Q t v ⟨28 * k, 28 * k, 0, 0⟩) (hm : 28 * k ≤ m) : HybridSimRun s (pure v) m Q :=
  (HybridSimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)

theorem acc8 {a : Word} {k : Nat} (h8 : a.toNat % 8 = 0) (hk : k % 8 = 0) (hhi : a.toNat + k + 8 ≤ 2 ^ 24)
    (hs : a.toNat + k < VM_LO ∨ VM_HI ≤ a.toNat + k := by dsimp only [VM_LO, VM_HI] at *; omega) :
    safeAccessValid (a + BitVec.ofNat 64 k) 8 = true := by
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact safeAccessValid_of_nat _ 8 (by rw [e]; exact hhi) (by rw [e]; omega) (by unfold SafeWord; rw [e]; exact hs)

theorem addN {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt h]

/-! ### The metadata row of a layer -/

structure MetaV (s : MachineState) (m : Word) (l : Nat) : Prop where
  h : s.getMem m = BitVec.ofNat 64 (htHeight l)
  n : s.getMem (m + 8#64) = BitVec.ofNat 64 (htN l)
  off : s.getMem (m + 16#64) = BitVec.ofNat 64 (htBitOffset l)
  L : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l)
  w : s.getMem (m + 32#64) = BitVec.ofNat 64 (htW l)
  T : s.getMem (m + 48#64) = BitVec.ofNat 64 (htCarryT l)
  cap : s.getMem (m + 56#64) = BitVec.ofNat 64 (if l = 0 then mTop 4 else mTop (l - 1))
  lim : s.getMem (m + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  N0 : s.getMem (m + 72#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  N1 : s.getMem (m + 80#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  ba : s.getMem (m + 88#64) = BitVec.ofNat 64 (htBarrettM l)
  deep : s.getMem (m + 104#64) = BitVec.ofNat 64 (htDeep l)
  chn : s.getMem (m + 112#64) = BitVec.ofNat 64 (slotA (1 + htChainOff l))

theorem metaV {s : MachineState} {m : Word} {l : Nat} (hl : l < 4) (h : MetaAt s m l) : MetaV s m l :=
  ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (h.get hl (i := 0) (by decide)), h.get hl (i := 1) (by decide), h.get hl (i := 2) (by decide), h.get hl (i := 3) (by decide),
    h.get hl (i := 4) (by decide), h.get hl (i := 6) (by decide), h.get hl (i := 7) (by decide), h.get hl (i := 8) (by decide),
    h.get hl (i := 9) (by decide), h.get hl (i := 10) (by decide), h.get hl (i := 11) (by decide), h.get hl (i := 13) (by decide), h.get hl (i := 14) (by decide)⟩

/-! ### Numbers of a layer -/

theorem nums {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 54 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 17 ∧ htMaxCtr l < 2 ^ 24 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 2 ^ 80 ≤ N_HTX l ∧ N_HTX l < 2 ^ 128 ∧ htN l ≤ 992 := by
  interval_cases l <;> decide +kernel

/-! ### Header and answer of a counter hash -/

theorem hib_lt (x : Node) : nodeHiBit x < 2 := by unfold nodeHiBit; split <;> decide

def wHdr (l lf : Nat) (a b : Node) : Nat := TAG_H_WOTS + l * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49

theorem wHdr_or (l lf ctr : Nat) (a b : Node) (hl : l < 4) (hlf : lf < 1024) (hc : ctr < 2 ^ 24) :
    BitVec.ofNat 64 (wHdr l lf a b) ||| (BitVec.ofNat 64 ctr <<< 24) = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
      (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have ha := hib_lt a
  have hb := hib_lt b
  obtain ⟨x, hx⟩ : ∃ x, x = TAG_H_WOTS + l * 2 ^ 8 + lf * 2 ^ 12 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = nodeHiBit a + nodeHiBit b * 2 := ⟨_, rfl⟩
  have hxl : x < 2 ^ 24 := by rw [hx]; unfold TAG_H_WOTS; omega
  have e1 : wHdr l lf a b = x + y * 2 ^ 48 := by rw [wHdr, hx, hy]; ring
  have e2 : TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 =
      x + ctr * 2 ^ 24 + y * 2 ^ 48 := by
    rw [hx, hy, Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt hc]; ring
  rw [e1, e2]
  have hy4 : y < 4 := by omega
  clear e1 e2 hx hy ha hb
  have ex : BitVec.ofNat 64 (x + y * 2 ^ 48) = BitVec.ofNat 64 x ||| BitVec.ofNat 64 y <<< 48 := (bv_or_shift_eq_add (by omega) (by omega) (by omega)).symm
  have ey : BitVec.ofNat 64 (x + ctr * 2 ^ 24 + y * 2 ^ 48) = BitVec.ofNat 64 x ||| BitVec.ofNat 64 ctr <<< 24 ||| BitVec.ofNat 64 y <<< 48 := by
    rw [← bv_or_shift_eq_add (by omega) (by omega) (by omega), ← bv_or_shift_eq_add hxl (by omega) (by omega)]
  rw [ex, ey, BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 y <<< 48)]

theorem hWotsX_words (ans : BitVec 256) : hWotsX ans =
    (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 + ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- What the code tests. -/
theorem decode_eq {l : Nat} (hl : l < 4) (tgt : Nat) (ans : BitVec 256) : decodeHWotsTarget l tgt ans =
    if hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l ∧ hWotsX ans / N_HTX l % htCarryT l = tgt then some (unrankWots l (hWotsX ans % N_HTX l)) else none := by
  have hN : 0 < N_HTX l := by have := nums hl; omega
  unfold decodeHWotsTarget decodeHWots
  by_cases h : hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l
  · simp only [if_pos ((Nat.div_lt_iff_lt_mul hN).mp h), h, true_and]
  · simp only [if_neg (fun h' => h ((Nat.div_lt_iff_lt_mul hN).mpr h')), h, false_and, if_false]

end ShrincsGolfCandidate.S2769.Machine.HtS
