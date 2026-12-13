import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb
import ShrincsGolfCandidate.Match.Machine.FtsSign

/-! # `hs_pre0`: the sibling leaf of layer 0 and the block `UB`, then `bgs_sign` (`Pre0Spec` from `BgsSpec`)

The routine keeps `ra`, `s4`, `s5`, `s6`, `s11` in a frame of 48 bytes, makes the coefficients of the group of the sibling leaf of layer 0 (`hs_coefs`, to
`0x6400`), the leaf (`ht_leaf`), keeps it at `ADDR_AUTH0`, divides it by the carry radix (`divmod_128_64`), writes `UB` and enters `bgs_sign` with the frame
popped. -/

namespace ShrincsGolfCandidate.S2769.Machine.Pre0P

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb
open ShrincsGolfCandidate.S2769.Machine.SgTreeHyb ShrincsGolfCandidate.S2769.Machine.FtsSignP

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def PRE_CYC_HYB : Nat := 420000

def Pre0SpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest), s.pc = SG_PC_hs_pre0 → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackMS s 320 → (s.getReg .x2).toNat ≤ RO_MS →
    HybRun s (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f))
      (PRE_CYC_HYB + BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + (PRE_BL + BG_BL_HYB)) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog),
        (0x4000, 0x41a0), (0x4500, 0x4540), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xd0100), (MS_STATE, MS_TAB_END), stk s 320] ∧
      Cost c (PRE_CYC_HYB + BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4) (PRE_BL + BG_BL_HYB) ∧
      r.1.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InLeaf 0 r.1.nd ∧ NodeAt t ADDR_AUTH0 r.1.nd ∧ CoefAt t 0x6400#64 r.1.coefs ∧
      match r.2 with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

abbrev pP (i : Nat) : Word := SG_PC_hs_pre0 + BitVec.ofNat 64 (4 * i)
abbrev pC (i n : Nat) : List (BitVec 32) := (CODE_hs_pre0.drop i).take n

shrincs_block q0 := symRun {} (pC 0 1) (pP 0) 60
shrincs_block q1 := symRun {} (pC 1 5) (pP 1) 60
shrincs_block q2 := symRun {} (pC 6 11) (pP 6) 60
shrincs_block q3 := symRun {} (pC 17 10) (pP 17) 60
shrincs_block q4 := symRun {} (pC 27 4) (pP 27) 60
shrincs_block q5 := symRun {} (pC 31 2) (pP 31) 60
shrincs_block q6 := symRun {} (pC 33 10) (pP 33) 60
shrincs_block q7 := symRun {} (pC 43 5) (pP 43) 60
shrincs_block q8 := symRun {} (pC 48 7) (pP 48) 60
shrincs_block hc5 := symRun {} (CODE_hs_coefs.take 6) SG_PC_hs_coefs 60

macro "pev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligsSafe, Oblig.allSafe,
    Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem p_steps (i n : Nat) {r : Result} (h : symRun {} (pC i n) (pP i) 60 = some r) (hin : i + n ≤ CODE_hs_pre0.length) (s : MachineState)
    (hpc : s.pc = pP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (pC i n) (pP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (pP i) (pC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_hs_pre0 i n hin) s hpc ho hcs hcold

theorem ret_pP {i : Nat} (hi : i < 55) : pP i &&& ~~~1#64 = pP i := by
  apply bv_and_not_one_of_even; rw [pP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_PC_hs_pre0, BitVec.toNat_ofNat]; omega

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem coef_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a < 2 ^ 32)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 808 ≤ rng.1) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · rw [← BitVec.ofNat_add]; exact HtS.node_frame hm (by rw [BitVec.ofNat_add]; exact h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, HtS.ofN (by omega)]; omega

theorem hdr0 : ∀ lf < 1024, BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (4 + lf * 2 ^ 12) := by decide +kernel

/-! ### The blocks -/


theorem accS_hi {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hlo : VM_HI ≤ a) (hhi : a + k + 8 ≤ 2 ^ 24) :
    safeAccessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true := by
  have h1 : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := HtS.ofN (by omega)
  exact av8_hi (by rw [h1]; omega) (by rw [h1]; omega) (by rw [h1]; unfold MEMORY_BYTES; omega)

theorem accS_hi0 {a : Nat} (h8 : a % 8 = 0) (hlo : VM_HI ≤ a) (hhi : a + 8 ≤ 2 ^ 24) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  av8_hi (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)

theorem accS_lo {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hhi : a + k + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have h1 : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := HtS.ofN (by omega)
  exact av8_lo (by rw [h1]; omega) (by rw [h1]; omega)

theorem q0_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 0) (hF : F + 48 < 2 ^ 64) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 48)) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = pP 1 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ RegsPreserved [.x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, p_steps 0 1 q0 (by decide) s hpc (by simp [Result.obligsSafe, q0.res, Oblig.allSafe]), by simp only [Result.toState_pc, q0.res, E.eval] <;> decide, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  pev [q0.res, h2]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem q1_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 1) (hF8 : F % 8 = 0) (hlo : VM_HI ≤ F) (hFM : F + 48 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pP 6 ∧ t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x20 ∧
      t.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x21 ∧ t.getMem (BitVec.ofNat 64 (F + 24)) = s.getReg .x22 ∧ t.getMem (BitVec.ofNat 64 (F + 32)) = s.getReg .x27 ∧
      RegsPreserved [] s t ∧ MemEqOutside [(F, F + 48)] s t := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → BitVec.ofNat 64 F ≠ BitVec.ofNat 64 (F + j) := fun j h0 hj => ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → BitVec.ofNat 64 (F + j) ≠ BitVec.ofNat 64 F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_, p_steps 1 5 q1 (by decide) s hpc ?_, by simp only [Result.toState_pc, q1.res, E.eval] <;> decide, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    memOne (by omega) fun a ha => ?_⟩
  all_goals pev [q1.res, h2]
  · exact ⟨accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega)⟩
  iterate 5 (· simp [q, q0, qq])
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)),
      if_neg (ha F (by omega) (by omega))]


theorem q2_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = pP 6) (hro : RodataAt s) (hgd : DigestInMem s gd) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = pP 17 ∧ t.getReg .x20 = BitVec.ofNat 64 (0 : Nat) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) ∧
      t.getReg .x14 = 0x6400#64 ∧ RegsPreserved [.x1, .x5, .x7, .x14, .x20, .x21, .x22, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r0 : s.getMem (BitVec.ofNat 64 RODATA_LO) = BitVec.ofNat 64 9 := (hro 0 (by decide)).trans (by decide)
  have g0 := hgd.pos
  have g1 := hgd.leaf 0 (by decide)
  have hp : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
    have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  simp only [ADDR_POS, bv_ofNat_add] at g0 g1
  refine ⟨_, p_steps 6 11 q2 (by decide) s hpc (by simp [Result.obligsSafe, q2.res, Oblig.allSafe]), by simp only [Result.toState_pc, q2.res, E.eval] <;> decide, rfl, rfl, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [q2.res]
    have r0' : s.getMem 16775792#64 = 9#64 := r0
    rw [g0, r0', show (9#64 : Word).toNat % 64 = 9 from rfl, bv_shr_ofNat_eq _ _ (by omega)]; rfl
  · pev [q2.res]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at g1
    exact g1

theorem q3_run {s : MachineState} {tree lf : Nat} (hpc : s.pc = pP 17) (hlf : lf < 1024) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = pP 27 ∧ t.getReg .x10 = BitVec.ofNat 64 0 ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = BitVec.ofNat 64 0 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW 0 - 1) ∧
      t.getReg .x16 = 0x6400#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  refine ⟨_, p_steps 17 10 q3 (by decide) s hpc ?_, by simp only [Result.toState_pc, q3.res, E.eval], rfl, rfl, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [q3.res, h27]; exact ⟨accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega)⟩
  · pev [q3.res, h22]; exact xor1N (by omega)
  · pev [q3.res, h27, m3]
  · simp only [hR, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at m4
    simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, q3.res, h27, hR, Nat.mul_zero, Nat.add_zero, bv_ofNat_add, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
      Nat.reduceAdd]
    rw [m4, show htW 0 = 53 + 1 from rfl, ofNat_dec (by omega)]

theorem q4_run {s : MachineState} {nd : Node} (hpc : s.pc = pP 27) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = pP 31 ∧ NodeAt t ADDR_AUTH0 nd ∧ RegsPreserved [.x5] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  refine ⟨_, p_steps 27 4 q4 (by decide) s hpc (by simp [Result.obligsSafe, q4.res, Oblig.allSafe]), by simp only [Result.toState_pc, q4.res, E.eval] <;> decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals pev [q4.res, hn.1, hn.2.1, hn.2.2]
  iterate 3 (· first | rfl | simp [ADDR_AUTH0])
  · exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem q5_run {s : MachineState} (hpc : s.pc = pP 31) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = pP 33 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT 0) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have m := mv.T
  simp only [bv_ofNat_add] at m
  refine ⟨_, p_steps 31 2 q5 (by decide) s hpc ?_, by simp only [Result.toState_pc, q5.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [q5.res, h27]; exact accS_hi0 (by unfold RODATA_LO; omega) (by unfold VM_HI RODATA_LO; omega) (by unfold RODATA_LO; omega)
  · pev [q5.res, h27, m]

theorem q6_run {s : MachineState} {tree lf cr : Nat} (hpc : s.pc = pP 33) (hlf : lf < 1024) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h12 : s.getReg .x12 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = pP 43 ∧ t.getReg .x5 = BitVec.ofNat 64 ADDR_UB ∧ t.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12) ∧
      t.getMem (ubA 8) = BitVec.ofNat 64 tree ∧ t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧ t.getMem (ubA 96) = BitVec.ofNat 64 cr ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(ADDR_UB, ADDR_UB + 112)] s t := by
  refine ⟨_, p_steps 33 10 q6 (by decide) s hpc (by simp [Result.obligsSafe, q6.res, Oblig.allSafe]), by simp only [Result.toState_pc, q6.res, E.eval] <;> decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals pev [q6.res, h21, h22, h12, h27, ubA]
  all_goals simp only [ADDR_UB, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, show (12#64 : Word).toNat % 64 = 12 from rfl]
  · simp [hdr0 lf hlf]
  iterate 5 (· simp)
  · have hA : ADDR_UB = 18688 := rfl
    rw [if_neg (ha 18792 (by omega) (by omega)), if_neg (ha 18784 (by omega) (by omega)), if_neg (ha 18744 (by omega) (by omega)), if_neg (ha 18736 (by omega) (by omega)),
      if_neg (ha 18696 (by omega) (by omega)), if_neg (ha 18688 (by omega) (by omega))]

theorem q7_run {s : MachineState} (hpc : s.pc = pP 43) (h5 : s.getReg .x5 = BitVec.ofNat 64 ADDR_UB) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0))
    (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pP 48 ∧ t.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4) ∧ t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧
      t.getMem (ubA 144) = 0#64 ∧ RegsPreserved [.x6] s t ∧ MemEqOutside [(ADDR_UB + 112, ADDR_UB + 152)] s t := by
  have m := mv.cap
  simp only [bv_ofNat_add, if_pos] at m
  refine ⟨_, p_steps 43 5 q7 (by decide) s hpc ?_, by simp only [Result.toState_pc, q7.res, E.eval] <;> decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun a ha => ?_⟩
  have hR : RODATA_LO = 16775792 := rfl
  simp only [hR, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at m h27
  all_goals pev [q7.res, h5, h27, m, ubA]
  all_goals simp only [ADDR_UB, Nat.reduceAdd]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [safeAccessValid, accessValid, safeWordBool, VM_LO, VM_HI, MEMORY_BYTES]; decide)
  iterate 3 (· simp)
  · have hA : ADDR_UB = 18688 := rfl
    rw [if_neg (ha 18832 (by omega) (by omega)), if_neg (ha 18808 (by omega) (by omega)), if_neg (ha 18800 (by omega) (by omega))]

theorem q8_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 48) (hF8 : F % 8 = 0) (hlo : VM_HI ≤ F) (hFM : F + 48 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = SG_PC_bgs_sign ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 48) ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧
      t.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 8)) ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 16)) ∧ t.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 24)) ∧
      t.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 32)) ∧ RegsPreserved [.x1, .x2, .x20, .x21, .x22, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, p_steps 48 7 q8 (by decide) s hpc ?_, by simp only [Result.toState_pc, q8.res, E.eval] <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  all_goals pev [q8.res, h2]
  exact ⟨accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega), accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega)⟩


/-- The six words of `hs_coefs`, before the field routine (as `HtS.b8_run`). -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 6 9 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 12) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 6) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 6 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_cold_sound hc5 hc s hpc ?_ (by decide) (by decide), by simp only [Result.toState_pc, hc5.res, E.eval] <;> decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [hc5.res, h27]; exact accS_hi0 (by omega) (by (try unfold VM_HI at *); (try unfold RODATA_LO at *); omega) (by (try unfold RODATA_LO at *); omega)
  · pev [hc5.res, h22]; exact rv64_divu_ofNat lf 12 (by omega) (by decide) (by decide)
  · pev [hc5.res, h27, m1]

/-! ### What the routine keeps -/

macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])

/-- A range that leaves the inputs alone. -/
def Free (r : Nat × Nat) : Prop := 0x20 ≤ r.1 ∧ r.2 ≤ RO_MS ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

structure Inp (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  ms : MsTabs s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h

theorem Inp.frame {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Inp s seed gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Inp t seed gd := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), fun k hk i hi => ?_, ?_, ⟨?_, ?_⟩, fun l hl k hk x hx => ?_⟩
  · have := (hr r hrm).2.1; omega
  · rw [← h.ms k hk i hi, e]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.1; omega
  · refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · have hd : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
    have hV : htV l ≤ 445 := by interval_cases l <;> decide
    rw [← h.dp l hl k hk x hx]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.2; omega

/-- The metadata row stays where nothing is written. -/
theorem mv_keep {rs : List (Nat × Nat)} {s t : MachineState} (h : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ RODATA_LO) : HtS.MetaV t (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have k : ∀ n, n < 128 → t.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) :=
    fun n hn => by rw [bv_ofNat_add]; exact fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  have k0 := k 0 (by decide)
  rw [BitVec.add_zero] at k0
  exact ⟨k0.trans h.h, (k 8 (by decide)).trans h.n, (k 16 (by decide)).trans h.off, (k 24 (by decide)).trans h.L, (k 32 (by decide)).trans h.w, (k 48 (by decide)).trans h.T,
    (k 56 (by decide)).trans h.cap, (k 64 (by decide)).trans h.lim, (k 72 (by decide)).trans h.N0, (k 80 (by decide)).trans h.N1, (k 88 (by decide)).trans h.ba,
    (k 104 (by decide)).trans h.deep, (k 112 (by decide)).trans h.chn⟩

theorem sbind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : HybRun s p m₁ P)
    (hf : ∀ t a c, P t a c → HybRun t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : HybRun s (p >>= f) m Q :=
  (HybRun.bind h (m₂ := m₂) (P₂ := fun _ _ c u b c' => Q u b (c.add c')) fun t a c hp _ => hf t a c hp).conseq hm
    (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem hsrunP {s t : MachineState} {α : Type} {p : OracleComp HashSpec α} {k cyc m₁ m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : ColdSteps s k cyc t) (hr : HybRun t p m₁ (fun u a c => ∀ c0 : ExecCost, c0.cycles ≤ 23 * k + cyc → c0.blocks = 0 → P u a (c0.add c)))
    (hm : 24 * k + m₁ ≤ m) : HybRun s p m P :=
  (HybRun.steps_then hs hr).conseq (by omega) (by rintro _ _ _ ⟨c0, c1, _, hc0, hb0, _, h, _, rfl⟩ _; exact h c0 (by omega) hb0)

theorem cost_pre_hyb {c0 c : ExecCost} {K0 K B : Nat} (hc0 : c0.cycles ≤ K0) (hb0 : c0.blocks = 0) (hc : Cost c K B) :
    Cost (c0.add c) (K0 + K) B :=
  ⟨by simp only [ExecCost.add, hb0, Nat.zero_add]; have := hc.1; omega,
   by simp only [ExecCost.add, hb0, Nat.zero_add]; exact hc.2⟩

/-- Registers that the routine changes before `bgs_sign`, with those that it restores. -/
def Lc : List Reg := callerClob ++ [.x2, .x20, .x21, .x22, .x27]

theorem sib0_eq (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) :
    (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) =
      (coefsM seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 12) >>= fun co => htLeafM 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] >>= fun x =>
        (fun f => ((⟨gd.pos.leafAt 0 ^^^ 1, co, x.1⟩ : Pre), f)) <$> ftsOfferU fullUP seed gd x.1) := by
  simp only [sibM, if_neg (show (0 : Nat) ≠ 3 by decide), bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

theorem pre0_spec_hyb (BG : BgsSpecHyb) : Pre0SpecHyb := by
  intro s seed t3 gd hpc hro hms hgd hseed hdp hsp hspR
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hB : MS_TAB_END = 14495744 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hA : ADDR_UB = 0x4900 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, F + 48 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 48) := BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hF.symm)
  have hF8 : F % 8 = 0 := by omega
  have I0 : Inp s seed gd := ⟨hro, hms, hgd, hseed, hdp⟩
  have hlf : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hxN : gd.pos.leafAt 0 ^^^ 1 < htN 0 := Nat.xor_lt_two_pow (n := 9) hlf (by decide)
  -- the frame and the arguments of `hs_coefs`
  obtain ⟨u0, s0, p0, x0, r0, m0⟩ := q0_run hpc (by omega) h2
  obtain ⟨u1, s1, p1, w0, w8, w16, w24, w32, r1, m1⟩ := q1_run p0 hF8 (by omega) (by omega) x0
  have I1 : Inp u1 seed gd := (I0.frame (rs := []) (fun a _ => m0 a) (by simp)).frame m1 (by rng; unfold Free; simp only; omega)
  obtain ⟨u2, s2, p2, a1, a20, a27, a21, a22, a14, r2, m2⟩ := q2_run p1 I1.ro I1.gd
  have mv2 : HtS.MetaV u2 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 := HtS.metaV (by decide) ((I1.frame (rs := []) (fun a _ => m2 a) (by simp)).ro.meta (by decide))
  obtain ⟨u3, s3, p3, b10, b11, b12, b13, r3, m3⟩ := b8_run p2 (by decide) (by omega) a20 a21 a22 a27 mv2
  have x2u3 : (u3.getReg .x2).toNat = F := by rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), x0, bv_ofNat_toNat_of_lt (by omega)]
  have I3 : Inp u3 seed gd := (I1.frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) (by simp))
  have C := coefs_hyb u3 p3 seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 12) 0x6400#64 (by decide)
    (by have : htN 0 = 512 := rfl; unfold nGrps; omega) (Or.inr (Or.inr rfl)) ⟨by rw [x2u3]; exact hF8, by rw [x2u3]; omega, by rw [x2u3]; omega⟩ I3.seed b10 b11 b12 b13 ((r3 _ (by decide)).trans a14)
  rw [sib0_eq]
  refine hsrunP (((s0.trans s1).trans s2).trans s3) (m₁ := COEFS_STEPS_HYB + (10 * 25 + HTLEAF_STEPS_HYB 0 + (6 * 25 + 17500 + 22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB))))
    (sbind C (m₂ := 10 * 25 + HTLEAF_STEPS_HYB 0 + (6 * 25 + 17500 + 22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB))) ?_ le_rfl)
    (by unfold PRE_CYC_HYB PRE_BL COEFS_STEPS_HYB HTLEAF_STEPS_HYB; simp only [↓reduceIte]; omega)
  rintro v1 co c1 ⟨⟨pv1, rv1, mv1⟩, hco, -, k1⟩
  rw [r3 _ (by decide), a1, ret_pP (by decide)] at pv1
  rw [stk, x2u3, show (0x6400#64 : Word).toNat = 0x6400 from rfl] at mv1
  have g21 : v1.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a21)
  have g22 : v1.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a22)
  have g27 : v1.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a27)
  have x2v1 : (v1.getReg .x2).toNat = F := by rw [rv1 _ (by decide), x2u3]
  have mvv1 := mv_keep (mv_keep (rs := []) mv2 (fun a _ => m3 a) (by simp)) mv1 (by rng; omega)
  obtain ⟨v2, s4, p4, c1x, c10, c11, c12, c13, c14, c15, c16, r4, m4⟩ := q3_run pv1 (by omega) g21 g22 g27 mvv1
  have x2v2 : (v2.getReg .x2).toNat = F := by rw [r4 _ (by decide), x2v1]
  have L := htLeaf_low_hyb v2 p4 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] 0x6400#64 0 (by decide) hxN (Or.inr (Or.inr rfl))
    (coef_frame (a := 0x6400) (rs := []) (fun a _ => m4 a) hco (by decide) (by simp)) (fun c => by simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; decide)
    (Or.inl rfl) ⟨by rw [x2v2]; exact hF8, by rw [x2v2]; omega, by rw [x2v2]; omega⟩ c10 c11 c12 c13 c14 c15 c16
  refine hsrunP s4 (m₁ := HTLEAF_STEPS_HYB 0 + (6 * 25 + 17500 + 22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB)))
    (sbind L (m₂ := 6 * 25 + 17500 + 22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB)) ?_ le_rfl) (by omega)
  rintro v3 ⟨nd, mid⟩ c2 ⟨⟨pv3, rv3, mv3⟩, hn3, hm3, -, k2⟩
  rw [c1x, ret_pP (by decide)] at pv3
  simp only [if_true, stk, x2v2] at mv3
  have x2v3 : v3.getReg .x2 = BitVec.ofNat 64 F := by rw [rv3 _ (by decide), r4 _ (by decide), rv1 _ (by decide), r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), x0]
  have mvv3 := mv_keep (mv_keep (rs := []) mvv1 (fun a _ => m4 a) (by simp)) mv3 (by rng; omega)
  obtain ⟨v4, s5, p5, n5, r5, m5⟩ := q4_run pv3 hn3
  obtain ⟨v5, s6, p6, d1, d12, r6, m6⟩ := q5_run p5 ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27)))
    (mv_keep mvv3 m5 (by rng; omega))
  have hn : InMerkle nd := hm3.inMerkle
  have D := hyb_divmod_128_64 v5 p6 (nodeLo0 nd) (nodeLo1 nd)
    (htCarryT 0) (by decide) (by decide) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.1)) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.2.1)) d12
  rw [← pure_bind () (fun _ => (fun f => ((⟨gd.pos.leafAt 0 ^^^ 1, co, nd⟩ : Pre), f)) <$> ftsOfferU fullUP seed gd nd)]
  refine hsrunP (s5.trans s6) (m₁ := 17500 + (22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB)))
    (sbind D (m₂ := 22 * 25 + (BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB)) ?_ le_rfl) (by omega)
  rintro v6 _ cd ⟨hcdc, hcdb, _, e10, e11, e12, p7, r7, m7_o⟩
  have m7 : ∀ a, v6.getMem a = v5.getMem a := fun a => m7_o a (by simp)
  have kd : Cost cd 17500 0 := ⟨by rw [hcdb, Nat.mul_zero, Nat.zero_add]; exact hcdc, by omega⟩
  rw [d1, ret_pP (by decide)] at p7
  rw [node_val hn] at e12
  have q21 : v6.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g21))))
  have q22 : v6.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g22))))
  have q27 : v6.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27))))
  have q2 : v6.getReg .x2 = BitVec.ofNat 64 F := (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans x2v3))
  obtain ⟨v7, s8, p8, y5, o0, o8, o48, o56, o96, o104, r8, m8⟩ := q6_run (cr := (auth0Strip 0 nd).2) p7 (by omega) q21 q22 e12 q27
  have mvv7 := mv_keep (mv_keep (rs := []) (mv_keep mvv3 m5 (by rng; omega)) (fun a _ => (m7 a).trans (m6 a)) (by simp)) m8 (by rng; omega)
  obtain ⟨v8, s9, p9, o112, o120, o144, r9, m9⟩ := q7_run p8 y5 ((r8 _ (by decide)).trans q27) mvv7
  obtain ⟨v9, s10, p10, y2, y1, y20, y21, y22, y27, r10, m10⟩ := q8_run p9 hF8 (by omega) (by omega) ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans q2))
  have x2v9N : (v9.getReg .x2).toNat = F + 48 := by rw [y2, bv_ofNat_toNat_of_lt (by omega)]
  have MW : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 152), (F - 160, F)] u1 v8 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m9 a (by rng; omega), m8 a (by rng; omega), m7, m6, m5 a (by rng; omega), mv3 a (by rng; omega), m4, mv1 a (by rng; omega), m3, m2]
  have MS : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 152), (F - 160, F + 48)] s v9 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m10, MW a (by rng; omega), m1 a (by rng; omega), m0]
  have I9 : Inp v9 seed gd := I0.frame MS (by rng; unfold Free; simp only; omega)
  have fF : ∀ k, k < 48 → v9.getMem (BitVec.ofNat 64 (F + k)) = u1.getMem (BitVec.ofNat 64 (F + k)) := fun k hk =>
    (m10 _).trans (fr MW (by omega) (by rng; omega))
  have kU : ∀ i, i < 112 → v9.getMem (ubA i) = v7.getMem (ubA i) := fun i hi => by
    unfold ubA; exact (m10 _).trans (fr m9 (by omega) (by rng; omega))
  have UB : UBFAt v9 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 nd).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :=
    ⟨(kU 0 (by decide)).trans o0, (kU 8 (by decide)).trans o8, (kU 48 (by decide)).trans o48, (kU 56 (by decide)).trans o56, (kU 96 (by decide)).trans o96,
      (kU 104 (by decide)).trans o104, (m10 _).trans o112, (m10 _).trans o120, (m10 _).trans o144⟩
  have UP : Up0At v9 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :=
    ⟨I9.ro.meta (by decide), by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, by rw [x2v9N, bv_ofNat_toNat_of_lt (by omega)]; omega,
      by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, I9.dp 0 (by decide)⟩
  have B := BG v9 seed gd nd (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) p10 I9.ro I9.ms I9.gd I9.seed UB UP
    ⟨by rw [x2v9N]; omega, by rw [x2v9N]; omega, by rw [x2v9N]; omega⟩ (by rw [x2v9N]; omega)
  refine hsrunP ((s8.trans s9).trans s10) (m₁ := BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4 + BG_BL_HYB)
    ((B.map (fun f => ((⟨gd.pos.leafAt 0 ^^^ 1, co, nd⟩ : Pre), f))).conseq le_rfl ?_) (by omega)
  rintro t r c ⟨f, ⟨⟨pt, rt, mt⟩, kt, hv⟩, rfl⟩ _ c8 hc8 hb8 c5 hc5 hb5 c4 hc4 hb4 c0 hc0 hb0
  have RL : RegsPreserved Lc s v8 := by
    have e : ∀ {c : List Reg} {a b : MachineState}, RegsPreserved c a b → (∀ r ∈ c, r ∈ Lc) → RegsPreserved Lc a b := fun h hc => h.mono hc
    refine (e r0 (by decide)).trans ((e r1 (by decide)).trans ((e r2 (by decide)).trans ((e r3 (by decide)).trans ((e rv1 (by decide)).trans ((e r4 (by decide)).trans
      ((e rv3 (by decide)).trans ((e r5 (by decide)).trans ((e r6 (by decide)).trans ((e r7 (by decide)).trans ((e r8 (by decide)).trans (e r9 (by decide))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have RU : RegsPreserved callerClob s v9 := fun r hr => by
    by_cases hx : r ∈ [Reg.x2, .x20, .x21, .x22, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [y2, h2]
      · rw [y20, ← Nat.add_zero F, fr MW (by omega) (by rng; omega), w8, r0 _ (by decide)]
      · rw [y21, fr MW (by omega) (by rng; omega), w16, r0 _ (by decide)]
      · rw [y22, fr MW (by omega) (by rng; omega), w24, r0 _ (by decide)]
      · rw [y27, fr MW (by omega) (by rng; omega), w32, r0 _ (by decide)]
    · have hx' : r ∉ [Reg.x1, .x2, .x20, .x21, .x22, .x27] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rintro (rfl | h)
        · exact hr (by decide)
        · exact hx h
      rw [r10 r hx', RL r (by simp only [Lc, List.mem_append]; exact fun h => h.elim hr hx)]
  have tF : ∀ a : Word, (∀ rng ∈ [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
      (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xd0100), (MS_STATE, MS_TAB_END), (F + 48 - 272, F + 48)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      t.getMem a = v9.getMem a := fun a ha => mt a (by simp only [stk, x2v9N]; exact ha)
  have MC : MemEqOutside [(4096, 4192), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F), (4960, 4984), (ADDR_UB, ADDR_UB + 152)] v1 v8 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m9 a (by rng; omega), m8 a (by rng; omega), m7, m6, m5 a (by rng; omega), mv3 a (by rng; omega), m4]
  have M4 : MemEqOutside [(ADDR_UB, ADDR_UB + 152)] v4 v8 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m9 a (by rng; omega), m8 a (by rng; omega), m7, m6]
  have hs : slotA 0 = 0x2000 ∧ slotA 47 = 0x2000 + 32 * 47 := ⟨rfl, rfl⟩
  have hu : mnodeA 0 = 0x30a0 ∧ mnodeA gd.pos.uLog = 0x30a0 + 32 * gd.pos.uLog := ⟨rfl, rfl⟩
  have hU : gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega
  have hMS : MS_STATE = 0x110000 := rfl
  refine ⟨⟨?_, RU.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩, ?_, rfl, hm3, ?_, ?_, hv⟩
  · rw [pt, y1, fr MW (by omega) (by rng; omega), w0, r0 _ (by decide)]
  · simp only [stk, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [tF a (by rng; omega), MS a (by rng; omega)]
  · exact HtS.cost_mono (cost_pre_hyb hc0 hb0 (HtS.cost_add k1 (cost_pre_hyb hc4 hb4 (HtS.cost_add k2 (cost_pre_hyb hc5 hb5 (HtS.cost_add kd (cost_pre_hyb hc8 hb8 kt)))))))
      (by unfold PRE_CYC_HYB COEFS_CYC_HYB HTLEAF_CYC_HYB; simp only [↓reduceIte]; omega) (by unfold PRE_BL; have := TreeT.dblN_le 0; omega)
  · have n8 : NodeAt v8 (BitVec.ofNat 64 0x1360) nd := HtS.node_frame M4 n5 (by omega) (by rng; omega)
    exact HtS.node_frame (fun a ha => tF a ha) (HtS.node_frame (rs := []) (fun a _ => m10 a) n8 (by omega) (by simp)) (by omega) (by rng; omega)
  · exact coef_frame (a := 0x6400) (fun a ha => tF a ha) (coef_frame (a := 0x6400) (rs := []) (fun a _ => m10 a) (coef_frame (a := 0x6400) MC hco (by decide) (by rng; omega))
      (by decide) (by simp)) (by decide) (by rng; omega)

end ShrincsGolfCandidate.S2769.Machine.Pre0P
