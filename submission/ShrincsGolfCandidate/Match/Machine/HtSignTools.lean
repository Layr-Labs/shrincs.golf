import ShrincsGolfCandidate.Match.Machine.HtSignSearch
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

/-! # `ht_open3` -/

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

/-- Field routines in the sign image. -/
theorem fieldSG : FieldAt signImage SG_PC_mulmod := by
  refine ⟨?_, codeAt_SG_coefs, codeAt_SG_poly_at⟩
  have e : CODE_mulmod = mulmodC := by decide +kernel
  exact e ▸ codeAt_SG_mulmod

abbrev hoP (i : Nat) : Word := SG_PC_ht_open3 + BitVec.ofNat 64 (4 * i)
abbrev hoC (i n : Nat) : List (BitVec 32) := (CODE_ht_open3.drop i).take n

theorem ho_steps (i n : Nat) {r : Result} (h : symRun {} (hoC i n) (hoP i) 60 = some r) (hin : i + n ≤ CODE_ht_open3.length) (s : MachineState)
    (hpc : s.pc = hoP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_open3 i n hin) s hpc ho

theorem ho_steps_cold (i n : Nat) {r : Result} (h : symRun {} (hoC i n) (hoP i) 60 = some r) (hin : i + n ≤ CODE_ht_open3.length) (s : MachineState)
    (hpc : s.pc = hoP i) (ho : r.obligsSafe s)
    (hcs : VmSafe.symRunConstSafe {} (hoC i n) (hoP i) 60 SymState.init = true := by decide)
    (hcold : HybridSafe.coldRangeBool (hoP i) (hoC i n).length = true := by decide) :
    HybridSafe.ColdSteps s r.steps r.cycles (r.toState s) :=
  HybridSafe.symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_open3 i n hin) s hpc ho hcs hcold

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

theorem coefB_frame {rs : List (Nat × Nat)} {s t : MachineState} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s coefBufB cs)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x6000 ∨ 0x6328 ≤ rng.1) : CoefAt t coefBufB cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · have e : coefBufB + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (0x6000 + 32 * i) := (BitVec.ofNat_add ..).symm
    rw [e]; exact node_frame hm (e ▸ h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, ofN (a := 0x6000) (by omega)]; omega

/-! ### Blocks -/

theorem ret_hsP {i : Nat} (hi : i < 1000) : hsP i &&& ~~~1#64 = hsP i := by
  apply bv_and_not_one_of_even; rw [hsP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_PC_ht_sign, BitVec.toNat_ofNat]; omega

shrincs_block lowCheck := symRun {} (CODE_open_pad.take 2) SG_PC_open_pad 60
shrincs_block lowJump := symRun {} ((CODE_open_pad.drop 2).take 1) (SG_PC_open_pad + 8#64) 60

theorem lowRoute {l : Nat} (hl : l < 3) : TreeT.FullRoute signImage entSG l := by
  intro s hp h8
  obtain ⟨t, st, pt, rt, r, m⟩ := ShrincsGolfCandidate.S2795.Machine.TreeT.call_step treeAt_SG.ht_leaf_c3 s hp
  have t8 := (r .x8 (by decide)).trans h8
  have a : Steps signImage t 2 2 (lowCheck.res.toState t) :=
    symRun_sound lowCheck (CodeAt.sub codeAt_SG_open_pad 0 2 (by decide)) t pt trivial
  have p : (lowCheck.res.toState t).pc = SG_PC_open_pad + 8#64 := by
    interval_cases l <;> simp only [Result.toState_pc, lowCheck.res, E.eval, CmpOp.eval, t8] <;> decide
  have b : Steps signImage (lowCheck.res.toState t) 1 1 (lowJump.res.toState (lowCheck.res.toState t)) :=
    symRun_sound lowJump (CodeAt.sub codeAt_SG_open_pad 2 1 (by decide)) _ p trivial
  have r1 : RegsPreserved [.x5] t (lowCheck.res.toState t) := SymState.regsPreserved rfl t _
  have r2 : RegsPreserved [] (lowCheck.res.toState t) (lowJump.res.toState (lowCheck.res.toState t)) := SymState.regsPreserved rfl _ _
  refine ⟨_, 4, le_rfl, (st.trans a).trans b, rfl, ?_, (r.trans r1 (c := [.x1,.x5]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide), m⟩
  rw [r2 .x1 (by decide), r1 .x1 (by decide), rt]

end ShrincsGolfCandidate.S2769.Machine.HtS
