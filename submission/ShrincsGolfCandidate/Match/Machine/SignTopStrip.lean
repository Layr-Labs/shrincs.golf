import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.SgColdLib

namespace ShrincsGolfCandidate.S2769.Machine.SgTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgColdLib
set_option maxRecDepth 12000

abbrev PC_SG_strip : BitVec 64 := 0x4524#64
theorem codeAt_SG_strip : CodeAt signImage PC_SG_strip CODE_SG_strip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3401).take 7 = CODE_SG_strip := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 3401)


shrincs_block stripIn := symRun {} ((CODE_SG_strip.drop 0).take 4) (PC_SG_strip + BitVec.ofNat 64 (4*0)) 60
shrincs_block stripOut := symRun {} ((CODE_SG_strip.drop 4).take 3) (PC_SG_strip + BitVec.ofNat 64 (4*4)) 60

/-- The wrapper keeps the caller's return address in x17 across divmod. -/
theorem strip_run (s : MachineState) (hp : s.pc = PC_SG_strip) {x : Nat} (hx : x < 2 ^ 128)
    (h0 : s.getReg .x10 = BitVec.ofNat 64 x) (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64))
    (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 655 ∧ cyc ≤ 667 ∧ Steps signImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (x / PK_R / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / PK_R / HMSG_T / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (x / PK_R % HMSG_T) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : Steps signImage s 4 7 (stripIn.res.toState s) :=
    symRun_sound stripIn (CodeAt.sub codeAt_SG_strip 0 4 (by decide)) s hp trivial
  have r : RegsPreserved callerClob s (stripIn.res.toState s) := SymState.regsPreserved rfl _ _
  have ra : (stripIn.res.toState s).getReg .x17 = s.getReg .x1 := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval]
  have d : (stripIn.res.toState s).getReg .x12 = BitVec.ofNat 64 (5 * HMSG_T) := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval,BinOp.eval,h2]; decide
  obtain ⟨t,k,cy,hk,hc,b,p,q0,q1,q2,g,m⟩ :=
    S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 (stripIn.res.toState s)
      rfl _ _ (5 * HMSG_T) (by decide) (by decide) h0 h1 d
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by
    simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  have p' : t.pc = PC_SG_strip + BitVec.ofNat 64 (4*4) := p.trans (by change 0x4534#64 &&& ~~~1#64 = _; decide)
  have c : Steps signImage t 3 6 (stripOut.res.toState t) :=
    symRun_sound stripOut (CodeAt.sub codeAt_SG_strip 4 3 (by decide)) t p' trivial
  have f : RegsPreserved [.x5,.x12] t (stripOut.res.toState t) := SymState.regsPreserved rfl _ _
  have u : x / (5 * HMSG_T) = x / PK_R / HMSG_T := (Nat.div_div_eq_div_mul ..).symm
  have v : x % (5 * HMSG_T) / 5 = x / PK_R % HMSG_T := by unfold HMSG_T PK_R; omega
  rw [u] at q0 q1
  refine ⟨_,_,_,?_,?_,(a.trans b).trans c,?_,(f _ (by decide)).trans (q0.trans (BitVec.eq_of_toNat_eq (by simp))),
    (f _ (by decide)).trans q1,?_,(r.trans g (fun _ h => h) (by decide)).trans f (fun _ h => h) (by decide),m⟩
  · omega
  · omega
  · have eq := (g .x17 (by decide)).trans ra
    simp only [Result.toState_pc,stripOut.res,E.eval,BinOp.eval,eq]; rfl
  · rw [← v]
    simp only [Result.toState_getReg,stripOut.res,RegFile.get,E.eval,BinOp.eval,q2]
    exact rv64_divu_ofNat _ 5 (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide) (by decide)

theorem strip_run_cold (s : MachineState) (hp : s.pc = PC_SG_strip) {x : Nat} (hx : x < 2 ^ 128)
    (h0 : s.getReg .x10 = BitVec.ofNat 64 x) (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64))
    (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 655 ∧ cyc ≤ 667 ∧ ColdSteps s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (x / PK_R / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / PK_R / HMSG_T / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (x / PK_R % HMSG_T) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : ColdSteps s 4 7 (stripIn.res.toState s) :=
    symRun_cold_sound stripIn (CodeAt.sub codeAt_SG_strip 0 4 (by decide)) s hp (by simp [Result.obligsSafe, stripIn.res, Oblig.allSafe])
  have r : RegsPreserved callerClob s (stripIn.res.toState s) := SymState.regsPreserved rfl _ _
  have ra : (stripIn.res.toState s).getReg .x17 = s.getReg .x1 := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval]
  have d : (stripIn.res.toState s).getReg .x12 = BitVec.ofNat 64 (5 * HMSG_T) := by
    simp only [Result.toState_getReg,stripIn.res,RegFile.get,E.eval,BinOp.eval,h2]; decide
  obtain ⟨t,k,cy,hk,hc,b,p,q0,q1,q2,g,m⟩ :=
    divmod128_64_cold (stripIn.res.toState s) rfl _ _ (5 * HMSG_T) (by decide) (by decide) h0 h1 d
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by
    simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  have p' : t.pc = PC_SG_strip + BitVec.ofNat 64 (4*4) := p.trans (by change 0x4534#64 &&& ~~~1#64 = _; decide)
  have c : ColdSteps t 3 6 (stripOut.res.toState t) :=
    symRun_cold_sound stripOut (CodeAt.sub codeAt_SG_strip 4 3 (by decide)) t p' (by simp [Result.obligsSafe, stripOut.res, Oblig.allSafe])
  have f : RegsPreserved [.x5,.x12] t (stripOut.res.toState t) := SymState.regsPreserved rfl _ _
  have u : x / (5 * HMSG_T) = x / PK_R / HMSG_T := (Nat.div_div_eq_div_mul ..).symm
  have v : x % (5 * HMSG_T) / 5 = x / PK_R % HMSG_T := by unfold HMSG_T PK_R; omega
  rw [u] at q0 q1
  refine ⟨_,_,_,?_,?_,(a.trans b).trans c,?_,(f _ (by decide)).trans (q0.trans (BitVec.eq_of_toNat_eq (by simp))),
    (f _ (by decide)).trans q1,?_,(r.trans g (fun _ h => h) (by decide)).trans f (fun _ h => h) (by decide),m⟩
  · omega
  · omega
  · have eq := (g .x17 (by decide)).trans ra
    simp only [Result.toState_pc,stripOut.res,E.eval,BinOp.eval,eq]; rfl
  · rw [← v]
    simp only [Result.toState_getReg,stripOut.res,RegFile.get,E.eval,BinOp.eval,q2]
    exact rv64_divu_ofNat _ 5 (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.SgTop
