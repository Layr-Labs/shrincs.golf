-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.WotsDpUnrank
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
namespace Survive
def WotsTablesAt (s:MachineState) (l:Fin 4):Prop :=
  DpStored (dpBytes (htW l) (htCut l) 11) (wotsLeftBase l) s ∧
  DpStored (dpBytes (htW l) 0 (htRight l)) (wotsRightBase l) s
theorem unrankWots_sg_spec {image:Image} (hW:WotsAtSg image 0x1994#64) (s:MachineState) (hpc:s.pc = 0x1994#64 + WOTS_unrank_wots) (l rk:Nat) (m:Word)
    (hl:l < 4) (hrk:rk < N_HTX l) (hm:WotsMetaAt s m ⟨l,hl⟩) (hm8:m.toNat % 8 = 0) (hmlo:(s.getReg .x2).toNat ≤ m.toNat)
    (hmhi:m.toNat + 128 ≤ MEMORY_BYTES) (hlo:(s.getReg .x2).toNat ≤ RO_FOLD_ODD)
    (hdp:WotsTablesAt s ⟨l,hl⟩) (hsp:StackOK s 48)
    (ha0:s.getReg .x10 = m) (ha1:s.getReg .x11 = BitVec.ofNat 64 rk) (ha2:s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) (link : s.getReg .x1 = 0x18f8) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l):=by
  have H:1 < htW l ∧ htCut l ≤ 11 ∧ htV l < 444:=by interval_cases l <;> decide
  have LH (j:Fin 4):(11 = 11 ∨ 11 = 10 ∧ htW j.val = 54) ∧ (htW j.val = 43 → htV j.val ≤ 398) ∧
      (wotsLeftBase j = RO_DP_43_CUT2 → htW j.val = 43 ∧ 11 - htCut j.val = 9):=by
    fin_cases j <;> decide
  have RH (j:Fin 4):(htRight j.val = 11 ∨ htRight j.val = 10 ∧ htW j.val = 54) ∧ (htW j.val = 43 → htV j.val ≤ 398) ∧
      (wotsRightBase j = RO_DP_43_CUT2 → htW j.val = 43 ∧ htRight j.val - 0 = 9):=by
    fin_cases j <;> decide
  obtain ⟨t,k,c,hk,hc,z⟩:=WDp.unrank_run_sg hW s (hpc.trans (by decide)) l rk m hl hrk hm hm8 hmlo hmhi hlo
    (WDp.table_of_bytes hdp.1 H.1 H.2.1 H.2.2 (LH ⟨l,hl⟩))
    (WDp.table_of_bytes hdp.2 H.1 (Nat.zero_le _) H.2.2 (RH ⟨l,hl⟩)) hsp ha0 ha1 ha2 link
  have up:716 + 34 * htL l + 25 * htV l ≤ 13500:=by interval_cases l <;> decide
  exact ⟨t,k,c,by omega,hc.trans up,z⟩
end Survive
end ShrincsGolfCandidate.S2769.Machine
