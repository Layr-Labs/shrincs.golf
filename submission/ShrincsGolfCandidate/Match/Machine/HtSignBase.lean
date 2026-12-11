import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.HtSignNum

/-! # Code blocks of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks of `ht_sign` at their place in the sign program -/

/-- Address of instruction `i` of `ht_sign`. -/
abbrev hsP (i : Nat) : Word := SG_PC_ht_sign + BitVec.ofNat 64 (4 * i)
abbrev hsC (i n : Nat) : List (BitVec 32) := (CODE_ht_sign.drop i).take n

theorem hs_steps (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

theorem hs_stepsGP (i n : Nat) {r : Result} (h : symRunAux {} (hsC i n) (hsP i) 60 σGP = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (h3 : s.getReg .x3 = 0x1000#64) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc h3 ho

theorem hs_stepsAGP (i n : Nat) {r : Result} (h : symRunAux { noAlias := true } (hsC i n) (hsP i) 60 σGP = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (h3 : s.getReg .x3 = 0x1000#64) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc h3 ho

shrincs_block hlB := symRun {} CODE_hs_leaf SG_PC_hs_leaf 60
shrincs_block huB := symRun { noAlias := true } CODE_hs_ub SG_PC_hs_ub 60

private theorem hdr_or_all : ∀ l < 4, ∀ lf < 1024,
    BitVec.ofNat 64 (l * 2 ^ 8) ||| 4#64 ||| BitVec.ofNat 64 (lf * 2 ^ 12) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) := by
  decide +kernel

private theorem base_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

private theorem base_accN0 {a : Nat} (h8 : a % 8 = 0) (hi : a + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hi) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem base_xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

private theorem base_ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

/-- Shared tail-call helper `CODE_hs_leaf`: prepares `ht_leaf` arguments for sibling leaf `lf ^^^ 1` and jumps to `SG_PC_ht_leaf` (preserving `ra`). -/
theorem hs_leaf_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_leaf) (hl : l < 4) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = 0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = 0x4700#64 ∧ RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, symRun_sound hlB codeAt_SG_hs_leaf s hpc ?_, by simp only [Result.toState_pc, hlB.res, E.eval], rfl |>.trans h20, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hlB.res, h27, hR, bv_ofNat_add, and_true]
    exact ⟨base_accN0 (by omega) (by omega), base_accN0 (by omega) (by omega)⟩
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hlB.res, h22]
    exact base_xor1N (by omega)
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hlB.res, h27, hR, bv_ofNat_add] at m3 ⊢
    exact m3
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hlB.res, h27, hR, bv_ofNat_add, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [show 16775792 + 128 * l + 32 = RODATA_LO + 128 * l + 32 from rfl, m4, hW, base_ofNat_dec (by omega)]; rfl

/-- Shared leaf helper `CODE_hs_ub`: populates the `UB` struct at `0x4900` and returns to `ra`. -/
theorem hs_ub_run {s : MachineState} {l tr lf cr cap : Nat} (hpc : s.pc = SG_PC_hs_ub) (hl : l < 4) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h12 : s.getReg .x12 = BitVec.ofNat 64 cr)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l + 56)) = BitVec.ofNat 64 cap) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (BitVec.ofNat 64 0x4900) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) ∧
      t.getMem (BitVec.ofNat 64 0x4908) = BitVec.ofNat 64 tr ∧
      t.getMem (BitVec.ofNat 64 0x4930) = 0#64 ∧
      t.getMem (BitVec.ofNat 64 0x4938) = 0#64 ∧
      t.getMem (BitVec.ofNat 64 0x4960) = BitVec.ofNat 64 cr ∧
      t.getMem (BitVec.ofNat 64 0x4968) = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧
      t.getMem (BitVec.ofNat 64 0x4970) = BitVec.ofNat 64 cap ∧
      t.getMem (BitVec.ofNat 64 0x4978) = BitVec.ofNat 64 SKIP_K ∧
      t.getMem (BitVec.ofNat 64 0x4990) = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0x4900, 0x4998)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have r8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have r12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have e8 := bv_shl_ofNat_eq l 8 (by decide) (by omega)
  have e12 := bv_shl_ofNat_eq lf 12 (by decide) (by omega)
  have eh := hdr_or_all l hl lf hlf
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * l + 56) = BitVec.ofNat 64 n) = False :=
    fun n hn => eq_false (base_ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * l + 56)) = False :=
    fun n hn => eq_false (base_ofNat_ne (by omega) (by omega) (by omega))
  have ac : accessValid (BitVec.ofNat 64 (16775792 + 128 * l + 56)) 8 = true := base_accN0 (by omega) (by omega)
  have hs := symRun_sound huB codeAt_SG_hs_ub s hpc (by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, memEval, huB.res,
      h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, bv_ofNat_add, BitVec.add_zero, and_true]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by simp only [Result.toState_pc, huB.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun a ha => ?_⟩
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res, h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]; simp [SKIP_K]
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x4998 → a ≠ BitVec.ofNat 64 n := by
      rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega
    simp only [Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, huB.res,
      h20, h21, h22, h27, h12, r8, r12, e8, e12, eh, hm, bv_ofNat_add, BitVec.add_zero]
    simp [k]

end ShrincsGolfCandidate.S2769.Machine.HtS
