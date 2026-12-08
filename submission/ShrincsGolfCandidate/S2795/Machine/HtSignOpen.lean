import ShrincsGolfCandidate.S2795.Machine.HtSignBase
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.S2795.Machine.FieldRun

/-! # Lane S3: `ht_open3` -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev hoP (i : Nat) : Word := SG_PC_ht_open3 + BitVec.ofNat 64 (4 * i)
abbrev hoC (i n : Nat) : List (BitVec 32) := (CODE_ht_open3.drop i).take n

theorem ho_steps (i n : Nat) {r : Result} (h : symRun {} (hoC i n) (hoP i) 60 = some r) (hin : i + n ≤ CODE_ht_open3.length) (s : MachineState)
    (hpc : s.pc = hoP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_open3 i n hin) s hpc ho

shrincs_block o1 := symRun {} (hoC 0 8) (hoP 0) 60
shrincs_block o2 := symRun {} (hoC 8 8) (hoP 8) 60
shrincs_block o3 := symRun {} (hoC 16 16) (hoP 16) 60
shrincs_block o4 := symRun {} (hoC 32 7) (hoP 32) 60
shrincs_block o5 := symRun {} (hoC 39 6) (hoP 39) 60

/-! ### Frames -/

theorem ofN {a k : Nat} (h : a + k < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt h]
theorem accN {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hhi : a + k + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true :=
  acc8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8) hk (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hhi)
theorem accN0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a) 8 = true := by
  simpa using accN (k := 0) h8 rfl hhi

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (hm : MemEqOutside rs s t) (h : NodeAt s (BitVec.ofNat 64 a) nd)
    (ha : a + 24 < 2 ^ 64) (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 24 ≤ rng.1) : NodeAt t (BitVec.ofNat 64 a) nd := by
  refine NodeAt.of_memEqOutside hm h (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) <;> have := hr r h
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN (by omega)]; omega
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN (by omega)]; omega

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {n : Nat} (hm : MemEqOutside rs s t) (h : WDigs s ds n) (hn : n ≤ 22)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x1260 ∨ 0x1310 ≤ rng.1) : WDigs t ds n := fun c hc => (hm _ fun r hrm => by
  have := hr r hrm; rw [ofN (a := 0x1260) (by omega)]; omega).trans (h c hc)

theorem coefB_frame {rs : List (Nat × Nat)} {s t : MachineState} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s ADDR_COEF_B cs)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x4300 ∨ 0x4428 ≤ rng.1) : CoefAt t ADDR_COEF_B cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · have e : ADDR_COEF_B + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (0x4300 + 32 * i) := (BitVec.ofNat_add ..).symm
    rw [e]; exact node_frame hm (e ▸ h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, ofN (a := 0x4300) (by omega)]; omega

/-! ### Blocks -/

theorem ret_hsP {i : Nat} (hi : i < 1000) : hsP i &&& ~~~1#64 = hsP i := by
  apply bv_and_not_one_of_even; rw [hsP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_PC_ht_sign, BitVec.toNat_ofNat]; omega

theorem o1_run (s : MachineState) (hpc : s.pc = SG_PC_ht_open3) (F : Nat) (hF8 : F % 8 = 0) (hhi : F + 64 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 64)) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = hoP 8 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x21 = 0#64 ∧ t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 F + 8#64) = s.getReg .x8 ∧
      t.getMem (BitVec.ofNat 64 F + 16#64) = s.getReg .x9 ∧ t.getMem (BitVec.ofNat 64 F + 48#64) = s.getReg .x21 ∧
      RegsPreserved [.x2, .x8, .x9, .x21] s t ∧ MemEqOutside [(F, F + 64)] s t := by
  have e0 : BitVec.ofNat 64 (F + 64) + 18446744073709551552#64 = BitVec.ofNat 64 F := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 64 + 18446744073709551552#64 = 0#64 by decide, BitVec.add_zero]
  have e8 : BitVec.ofNat 64 (F + 64) + 18446744073709551560#64 = BitVec.ofNat 64 F + 8#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 64 + 18446744073709551560#64 = 8#64 by decide]
  have e16 : BitVec.ofNat 64 (F + 64) + 18446744073709551568#64 = BitVec.ofNat 64 F + 16#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 64 + 18446744073709551568#64 = 16#64 by decide]
  have e48 : BitVec.ofNat 64 (F + 64) + 18446744073709551600#64 = BitVec.ofNat 64 F + 48#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 64 + 18446744073709551600#64 = 48#64 by decide]
  have st := ho_steps 0 8 o1 (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, o1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e0, e8, e16, e48]
    simp only [accN0 hF8 (by omega), accN (k := 8) hF8 rfl (by omega), accN (k := 16) hF8 rfl (by omega), accN (k := 48) hF8 rfl (by omega), and_true])
  refine ⟨_, st, by simp only [Result.toState_pc, o1.res, E.eval]; decide, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · simp only [Result.toState_getReg, o1.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  all_goals simp only [Result.toState_getMem, o1.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e8, e16, e48]
  · simp
  · simp
  · simp
  · simp
  · intro a ha
    have ha := ha _ List.mem_cons_self
    have k : ∀ n : Nat, n < 64 → a ≠ BitVec.ofNat 64 F + BitVec.ofNat 64 n := by rintro n hn rfl; rw [ofN (by omega)] at ha; omega
    have k0 : a ≠ BitVec.ofNat 64 F := by simpa using k 0 (by decide)
    simp only [Result.toState_getMem, o1.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e8, e16, e48]
    rw [if_neg (k 48 (by decide)), if_neg (k 16 (by decide)), if_neg (k 8 (by decide)), if_neg k0]

theorem o2_run (s : MachineState) (hpc : s.pc = hoP 8) (lf c : Nat) (hlf : lf < 1024) (hc : c < 22) (h8 : s.getReg .x8 = BitVec.ofNat 64 lf) (h21 : s.getReg .x21 = BitVec.ofNat 64 c) :
    ∃ t, Steps signImage s 8 11 t ∧ t.pc = SG_PC_mulmod + FIELD_poly_at ∧ t.getReg .x1 = hoP 16 ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 4) + c + 1) ∧ t.getReg .x11 = ADDR_COEF_B ∧
      RegsPreserved [.x1, .x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ho_steps 8 8 o2 (by decide) s hpc (by simp [Result.obligs, o2.res, Oblig.all]), by simp only [Result.toState_pc, o2.res, E.eval]; decide, rfl, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have e : BitVec.ofNat 64 lf &&& 3#64 = BitVec.ofNat 64 (lf % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (n := lf) (by omega), bv_ofNat_toNat_of_lt (n := lf % 4) (by omega)]; exact Nat.and_two_pow_sub_one_eq_mod lf 2
  simp only [Result.toState_getReg, o2.res, RegFile.get, E.eval, BinOp.eval, h8, h21, e]
  rw [L_MAX, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_comm]

theorem o3_run (s : MachineState) (hpc : s.pc = hoP 16) (lf c d : Nat) (hlf : lf < 1024) (hc : c < 22) (hd : d < 43) (h8 : s.getReg .x8 = BitVec.ofNat 64 lf)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 c) (hm : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = hoP 32 ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 ∧
      t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = BitVec.ofNat 64 (42 - d) ∧ t.getReg .x17 = 0#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e3 : BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (8 * c) := by rw [bv_shl_ofNat_eq c 3 (by decide) (by omega)]; congr 1; omega
  have ea : 4704#64 + BitVec.ofNat 64 (8 * c) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := rfl
  have ea' : BitVec.ofNat 64 (8 * c) + 4704#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := BitVec.add_comm _ _
  refine ⟨_, ho_steps 16 16 o3 (by decide) s hpc ?_, by simp only [Result.toState_pc, o3.res, E.eval], rfl, ?_, rfl, rfl, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, o3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h21, show (3#64 : Word).toNat % 64 = 3 from rfl, e3, ea', ea]
    simp only [accN (a := 0x1260) (k := 8 * c) rfl (by omega) (by omega), and_true]
  · simp only [Result.toState_getReg, o3.res, RegFile.get, E.eval, BinOp.eval, h21, h8]
    exact packHdr0_fHt 3 lf c (by decide) (by omega) (by omega)
  · simp only [Result.toState_getReg, o3.res, RegFile.get, E.eval, BinOp.eval, h21, show (3#64 : Word).toNat % 64 = 3 from rfl, e3, ea', ea, hm]
    exact bv_ofNat_sub (a := 42) (by omega) (by decide)

theorem o4_run (s : MachineState) (hpc : s.pc = hoP 32) (A c : Nat) (hA8 : A % 8 = 0) (hA : A + 32 ≤ 2 ^ 24) (hc : c < 22) (nd : Node) (h9 : s.getReg .x9 = BitVec.ofNat 64 A)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 c) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = (if c + 1 < 22 then hoP 8 else hoP 39) ∧ t.getReg .x9 = BitVec.ofNat 64 (A + 32) ∧ t.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
      NodeAt t (BitVec.ofNat 64 A) nd ∧ RegsPreserved [.x5, .x9, .x21] s t ∧ MemEqOutside [(A, A + 32)] s t := by
  have e1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add ..).symm
  refine ⟨_, ho_steps 32 7 o4 (by decide) s hpc ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl s _, ?_⟩
  · simp only [Result.obligs, o4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, BitVec.add_zero]
    simp only [accN0 hA8 (by omega), accN (k := 8) hA8 rfl (by omega), accN (k := 16) hA8 rfl (by omega), and_true]
  · simp only [Result.toState_pc, o4.res, E.eval, CmpOp.eval, BinOp.eval, h21, e1, bv_ult_eq, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), decide_eq_true_eq,
      show (22#64 : Word).toNat = 22 from rfl]
    by_cases h : c + 1 < 22
    · rw [if_pos h, if_pos h]; decide
    · rw [if_neg h, if_neg h]; decide
  · simp only [Result.toState_getReg, o4.res, RegFile.get, E.eval, BinOp.eval, h9]; exact (BitVec.ofNat_add ..).symm
  · simp only [Result.toState_getReg, o4.res, RegFile.get, E.eval, BinOp.eval, h21, e1]
  · simp only [Result.toState_getMem, o4.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, BitVec.add_zero]; simp [hn.1]
  · simp only [Result.toState_getMem, o4.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, BitVec.add_zero]; simp [hn.2.1]
  · simp only [Result.toState_getMem, o4.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, BitVec.add_zero]; simp [hn.2.2]
  · intro a ha
    have ha := ha _ List.mem_cons_self
    have k : ∀ n : Nat, n < 32 → a ≠ BitVec.ofNat 64 A + BitVec.ofNat 64 n := by rintro n hn rfl; rw [ofN (by omega)] at ha; omega
    have k0 : a ≠ BitVec.ofNat 64 A := by simpa using k 0 (by decide)
    simp only [Result.toState_getMem, o4.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, BitVec.add_zero]
    rw [if_neg (k 16 (by decide)), if_neg (k 8 (by decide)), if_neg k0]

theorem o5_run (s : MachineState) (hpc : s.pc = hoP 39) (F : Nat) (hF8 : F % 8 = 0) (hhi : F + 64 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 64) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 F + 8#64) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 F + 16#64) ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 F + 48#64) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ho_steps 39 6 o5 (by decide) s hpc ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, o5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, BitVec.add_zero]
    simp only [accN0 hF8 (by omega), accN (k := 8) hF8 rfl (by omega), accN (k := 16) hF8 rfl (by omega), accN (k := 48) hF8 rfl (by omega), and_true]
  · simp only [Result.toState_pc, o5.res, E.eval, BinOp.eval, h2, BitVec.add_zero]; rfl
  all_goals simp only [Result.toState_getReg, o5.res, RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_zero]
  exact (BitVec.ofNat_add ..).symm

/-! ### The loop -/

theorem cost_chain {c : ExecCost} {n : Nat} (h1 : c.cycles ≤ 26 + (21 + ORACLE_QUERY_RISCV_CYCLES) * n) (h2 : c.blocks = n) : Cost c (26 + 21 * n) n := by
  unfold Cost; rw [h2]; simp only [ORACLE_QUERY_RISCV_CYCLES] at *; omega

def oClob : List Reg := .x9 :: .x21 :: callerClob
def oR (F A : Nat) : List (Nat × Nat) := [(0x1000, 0x1060), (A, A + 704), (F - 32, F)]

/-- Before chain `c`. -/
structure OI (s0 : MachineState) (F A lf c : Nat) (xs : List Node) (s : MachineState) : Prop where
  pc : s.pc = if c < 22 then hoP 8 else hoP 39
  x2 : s.getReg .x2 = BitVec.ofNat 64 F
  x8 : s.getReg .x8 = BitVec.ofNat 64 lf
  x9 : s.getReg .x9 = BitVec.ofNat 64 (A + 32 * c)
  x21 : s.getReg .x21 = BitVec.ofNat 64 c
  len : xs.length = c
  nd : ∀ i < c, NodeAt s (BitVec.ofNat 64 (A + 32 * i)) (xs.getD i 0)
  regs : RegsPreserved oClob s0 s
  mem : MemEqOutside (oR F A) s0 s

theorem chain_step {s0 : MachineState} {F A lf c : Nat} {xs : List Node} {s : MachineState} {cs ds : List Nat} (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F ≤ 2 ^ 24)
    (hA8 : A % 8 = 0) (hAlo : 0x2000 ≤ A) (hAhi : A + 704 ≤ 0x4000) (hlf : lf < 1024) (hcs : CoefAt s0 ADDR_COEF_B cs) (hw : WDigs s0 ds 22) (hds : ∀ c, ds.getD c 0 < 43)
    (hc : c < 22) (h : OI s0 F A lf c xs s) : SimRun signImage s (htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf cs lf c)) 1455
      (fun t r k => OI s0 F A lf (c + 1) (xs ++ [r]) t ∧ Cost k 1702 42) := by
  have hd := hds c
  have pc := h.pc; rw [if_pos hc] at pc
  obtain ⟨t1, s1, p1, v1, v10, v11, r1, m1⟩ := o2_run s pc lf c hlf hc h.x8 h.x21
  have hx2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  have M1 : MemEqOutside (oR F A) s0 t1 := fun a ha => (m1 a).trans (h.mem a ha)
  obtain ⟨t2, j2, c2, hj2, hc2, s2, n2, p2, r2, m2⟩ := polyAt_spec fieldAt_SG t1 p1 (L_MAX * (lf % 4) + c + 1) ADDR_COEF_B cs (by unfold L_MAX; omega) (Or.inr rfl)
    (coefB_frame M1 hcs (by simp only [oR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega))
    (by unfold StackOK MEMORY_BYTES; rw [hx2]; omega) v10 v11
  rw [v1, show hoP 16 &&& ~~~1#64 = hoP 16 by decide] at p2
  have M2 : MemEqOutside (oR F A) s0 t2 := M1.trans (m2.mono fun a ha => by
    simp only [oR, stk, hx2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)
  have R2 : RegsPreserved callerClob s t2 := (r1.mono (by decide)).trans r2 (fun _ h => h) (fun _ h => h)
  obtain ⟨t3, s3, p3, v1', v13, v14, v15, v16, v17, r3, m3⟩ := o3_run t2 p2 lf c (ds.getD c 0) hlf hc hd ((R2 _ (by decide)).trans h.x8) ((R2 _ (by decide)).trans h.x21)
    (wdigs_frame M2 hw le_rfl (by simp only [oR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) c hc)
  have M3 : MemEqOutside (oR F A) s0 t3 := fun a ha => (m3 a).trans (M2 a ha)
  have R3 : RegsPreserved callerClob s t3 := R2.trans r3 (fun _ h => h) (by decide)
  have hr := runChain_spec codeAt_SG_run_chain t3 p3 KIND_F_HT 3 lf c 0 0 (42 - ds.getD c 0) false (startOf cs lf c) (by omega) ((r3 _ (by decide)).trans n2.1)
    ((r3 _ (by decide)).trans n2.2.1) ((r3 _ (by decide)).trans n2.2.2) v13 v14 v15 v16 v17
  rw [chainIdeal_eq_htChainM] at hr
  refine srun ((s1.trans s2).trans s3) (m := 26 + 19 * (42 - ds.getD c 0) + 7) (hr.then_steps_var (M := 7) ?_) (by omega)
  rintro t4 r k ⟨p4, w10, w11, w12, r4, m4, _, k4, b4, _⟩ _
  rw [v1', show hoP 32 &&& ~~~1#64 = hoP 32 by decide] at p4
  have R4 : RegsPreserved callerClob s t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside (oR F A) s0 t4 := M3.trans (m4.mono fun a ha => by
    simp only [oR, hashBufRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)
  obtain ⟨t5, s5, p5, w9, w21, n5, r5, m5⟩ := o4_run t4 p4 (A + 32 * c) c (by omega) (by omega) hc r ((R4 _ (by decide)).trans h.x9) ((R4 _ (by decide)).trans h.x21) ⟨w10, w11, w12⟩
  -- memory from `s` to `t5`, for the nodes that are already there
  have Ms : MemEqOutside [(0x1000, 0x1060), (F - 32, F), (A + 32 * c, A + 32 * c + 32)] s t5 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m5 a (by simpa using ha.2.2), m4 a (by simpa [hashBufRange] using ha.1), m3, m2 a (by simpa [stk, hx2] using ha.2.1), m1]
  refine ⟨7, 7, t5, le_rfl, s5, ⟨p5, ?_, ?_, w9, w21, by simp [h.len], fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · rw [r5 _ (by decide), R4 _ (by decide), h.x2]
  · rw [r5 _ (by decide), R4 _ (by decide), h.x8]
  · by_cases hic : i < c
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h.len]; exact hic), ← List.getD_eq_getElem?_getD]
      exact node_frame Ms (h.nd i hic) (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    · obtain rfl : i = c := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.len]), h.len, Nat.sub_self]; exact n5
  · exact (h.regs.trans (R4.mono (c₂ := oClob) (by decide)) (fun _ h => h) (fun _ h => h)).trans r5 (fun _ h => h) (by decide)
  · exact M4.trans (m5.mono fun a ha => by simp only [oR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)
  · have := cost_add (cost_chain k4 b4) (show Cost ⟨7, 7, 0, 0⟩ 7 0 from ⟨by simp, le_rfl⟩)
    exact cost_mono (cost_pre this) (by omega) (by omega)

theorem open_run (s : MachineState) (hpc : s.pc = SG_PC_ht_open3) (lf : Nat) (cs ds : List Nat) (hlf : lf < htN 3) (hcs : CoefAt s ADDR_COEF_B cs)
    (hds : ∀ c, ds.getD c 0 < htW 3) (hw : WDigs s ds (htL 3)) (hsp : StackOK s 96) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3))) :
    SimRun signImage s (seqM (fun c => htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf cs lf c)) (htL 3) 0) 42000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (slotA (1 + htChainOff 3), slotA 133), stk s 96] ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.getD c 0)) ∧ Cost c 40000 924) := by
  obtain ⟨h8, hlo, hhi⟩ := hsp
  unfold MEMORY_BYTES at hhi
  have hlf' : lf < 423 := hlf
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 64 := ⟨(s.getReg .x2).toNat - 64, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 64) := by rw [← hF]; simp
  obtain ⟨A, hA⟩ : ∃ A, slotA (1 + htChainOff 3) = A := ⟨_, rfl⟩
  have hAv : A = 0x2de0 := hA.symm.trans (by decide)
  have hAe : slotA 133 = A + 704 := by rw [hAv]; decide
  obtain ⟨t1, s1, p1, v2, v8, v9, v21, e0, e8, e16, e48, r1, m1⟩ := o1_run s hpc F (by omega) (by omega) h2
  have k1 : ∀ lo hi, (hi ≤ F ∨ F + 64 ≤ lo) → ∀ rng ∈ [(F, F + 64)], rng.2 ≤ lo ∨ hi ≤ rng.1 := by simp; omega
  have hcs1 : CoefAt t1 ADDR_COEF_B cs := coefB_frame m1 hcs (k1 _ _ (by omega))
  have hw1 : WDigs t1 ds 22 := wdigs_frame m1 hw le_rfl (k1 _ _ (by omega))
  have I0 : OI t1 F A lf 0 [] t1 := ⟨p1, v2, v8.trans ha0, by rw [v9, ha1, hA]; rfl, v21, rfl, fun i hi => absurd hi (by omega), RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  have loop := TreeT.seqM_run (image := signImage) (I := OI t1 F A lf) (n := 22) (m := 1455) (K := 1702) (B := 42)
    (f := fun c => htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf cs lf c))
    (fun c xs u hc hu => chain_step (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcs1 hw1 hds hc hu) 22 0 [] t1 rfl I0
  refine srun s1 (m := 22 * 1455 + 6) (loop.then_steps_var (M := 6) ?_) (by omega)
  rintro t r c ⟨hI, hk⟩ _
  rw [List.nil_append] at hI
  have hp := hI.pc; rw [if_neg (by omega)] at hp
  have hsv : ∀ n : Nat, n < 64 → t.getMem (BitVec.ofNat 64 F + BitVec.ofNat 64 n) = t1.getMem (BitVec.ofNat 64 F + BitVec.ofNat 64 n) := fun n hn => hI.mem _ (by
    rw [ofN (by omega)]; simp only [oR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  obtain ⟨u, s5, p5, w1, w2, w8, w9, w21, r5, m5⟩ := o5_run t hp F (by omega) (by omega) hI.x2
  have f0 : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by have := hsv 0 (by decide); rw [BitVec.add_zero] at this; rw [this, e0]
  refine ⟨6, 6, u, le_rfl, s5, ⟨by rw [p5, f0], fun q hq => ?_, fun a ha => ?_⟩, fun i hi => ?_, ?_⟩
  · by_cases h1 : q = .x2
    · rw [h1, w2, h2]
    by_cases h2 : q = .x8
    · rw [h2, w8]; exact (hsv 8 (by decide)).trans e8
    by_cases h3 : q = .x9
    · rw [h3, w9]; exact (hsv 16 (by decide)).trans e16
    by_cases h4 : q = .x21
    · rw [h4, w21]; exact (hsv 48 (by decide)).trans e48
    have h5 : q ≠ .x1 := by rintro rfl; exact hq (by decide)
    rw [r5 q (by simp [h1, h2, h3, h4, h5]), hI.regs q (by simp only [oClob, List.mem_cons, h3, h4, false_or]; exact hq), r1 q (by simp [h1, h2, h3, h4])]
  · rw [hA, hAe] at ha
    simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m5, hI.mem a (by simp only [oR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
      m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · have := node_frame (rs := []) (t := u) (fun a _ => m5 a) (hI.nd i hi) (by have : i < 22 := hi; omega) (by simp)
    rwa [← hA, show slotA (1 + htChainOff 3) + 32 * i = slotA (1 + htChainOff 3 + i) by unfold slotA; ring] at this
  · exact cost_mono (cost_pre (cost_add hk (show Cost ⟨6, 6, 0, 0⟩ 6 0 from ⟨by simp, le_rfl⟩))) (by omega) (by omega)

end ShrincsGolfCandidate.S2795.Machine.HtS
