import ShrincsGolfCandidate.V3.CarryVerifyAuthStep

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block zeroLo := symRunAux {} (Images.verifyCode.drop 749) 0x1bb4 1 SymState.init
shrincs_block zeroHi := symRunAux {} (Images.verifyCode.drop 750) 0x1bb8 1 SymState.init
shrincs_block skipHash := pathRun {} image 0x1ba0 8 0x1bbc SymState.init

theorem xmss_promote {s : MachineState} {layer : Fin 4} {height index ptr : Nat}
    {tree : Word} {node : Node} (head : XmssHead s layer height index ptr tree node)
    (hh : height ≤ htH layer) (hp : 0 < height) (hi : index < 1024)
    (absent : ¬ (index ^^^ 1) < xmssLevelCount (htN layer) (height - 1))
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    ∃ k t, k ≤ 21 ∧ Steps image s k (k+3) t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if CarryAuth.read s height ptr = (0, 0) then
        XmssHead t layer (height + 1) (index / 2) (ptr + 16) tree node else t.pc = 0x1c8c := by
  let b := xmssBranch.res.toState s
  let r := CarryAuth.fused.res.toState b
  have read_eq : r = CarryAuth.state b := CarryAuth.fused_eq b
  let u := zeroLo.res.toState r
  let v := zeroHi.res.toState u
  let t := skipHash.res.toState v
  have go : b.pc = 0x1ce8 := (xmssBranch_pc head (by omega)).trans (if_pos hh)
  have auth : Steps image b 10 13 r := read_eq.symm ▸ CarryAuth.steps b go ptr head.ptrReg align bound
  have path := (xmssBranch_path s head.pc).trans auth
  have target : r.pc = 0x1bb4 := by rw [read_eq]; exact (xmss_auth_pc head hi).trans (if_neg absent)
  have lp : Steps image r 1 1 u := block_steps zeroLo
    (codeAt_drop image 0x1bb4 749 rfl (by decide)) trivial (init_entry r target)
  let sib := CarryAuth.read s height ptr
  have lo : r.getReg .x28 = sib.1 := by rw [read_eq]; exact CarryAuth.low (xmssBranch.res.toState s) height ptr (hh.trans_lt (by fin_cases layer <;> decide)) head.heightReg head.ptrReg
  have hhg : u.getReg .x29 = sib.2 := by change r.getReg .x29 = _; rw [read_eq]; exact CarryAuth.high (xmssBranch.res.toState s) height ptr head.ptrReg
  have lpc : u.pc = if sib.1 = 0 then 0x1bb8 else 0x1c8c := by
    change (if r.getReg .x28 != 0 then (0x1c8c : Word) else 0x1bb8) = _
    rw [lo]
    by_cases h : sib.1 = 0 <;> simp [h]
  by_cases zl : sib.1 = 0
  · have rp : Steps image u 1 1 v := block_steps zeroHi
      (codeAt_drop image 0x1bb8 750 rfl (by decide)) trivial (init_entry u (lpc.trans (if_pos zl)))
    have rpc : v.pc = if sib.2 = 0 then 0x1bbc else 0x1c8c := by
      change (if u.getReg .x29 != 0 then (0x1c8c : Word) else 0x1bbc) = _
      rw [hhg]
      by_cases h : sib.2 = 0 <;> simp [h]
    by_cases zh : sib.2 = 0
    · have eq : sib = (0, 0) := Prod.ext zl zh
      have tail : Steps image v 7 7 t := path_steps skipHash trivial (init_entry v (rpc.trans (if_pos zh)))
      refine ⟨20, t, by decide, (path.trans (lp.trans rp)).trans tail, fun _ => rfl, ?_⟩
      rw [if_pos eq]
      refine ⟨rfl, head.source, head.dest, head.layerReg, ?_, ?_, head.heightLimit, ?_, ?_,
        head.treeReg, head.low, head.high⟩
      · change s.getReg .x22 + BitVec.ofNat 64 1 = _
        rw [head.heightReg, ofNat64_add]
      · change (s.getReg .x19 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
        rw [head.countReg]
        exact xmss_count_advance layer height hp
      · change s.getReg .x26 >>> (1 : Nat) = _
        rw [head.indexReg, shr_one _ (lt_trans hi (by decide))]
      · change s.getReg .x21 + BitVec.ofNat 64 16 = _
        rw [head.ptrReg, ofNat64_add]
    · have nz : sib ≠ (0, 0) := fun h => zh (congrArg Prod.snd h)
      exact ⟨13, v, by decide, path.trans (lp.trans rp), fun _ => rfl,
        (if_neg nz).symm ▸ rpc.trans (if_neg zh)⟩
  · have nz : sib ≠ (0, 0) := fun h => zl (congrArg Prod.fst h)
    exact ⟨12, u, by decide, path.trans lp, fun _ => rfl,
      (if_neg nz).symm ▸ lpc.trans (if_neg zl)⟩


end ShrincsGolfCandidate.V3.VerifyHt
