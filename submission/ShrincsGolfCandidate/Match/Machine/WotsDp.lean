import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.WotsDpUnrank
set_option debug.skipKernelTC true

/-! # Lane W: counting tables and word decoding (sign and verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

namespace Survive

/-- The signer can supply just the two embedded sections used at this layer. -/
def WotsTablesAt (s : MachineState) (l : Fin 4) : Prop :=
  DataAt (dpBytes (htW l) (htCut l) 11) (wotsLeftBase l) s ∧
  DataAt (dpBytes (htW l) 0 (htRight l)) (wotsRightBase l) s

/-- `unrank_wots` (with `unrank_half` and `divmod_128_64`): the word of number `rk`. -/
theorem unrankWots_spec {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : WotsMetaAt s m ⟨l,hl⟩) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hlo : (s.getReg .x2).toNat ≤ RO_FOLD_ODD)
    (hdp : WotsTablesAt s ⟨l,hl⟩) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have H : 1 < htW l ∧ htCut l ≤ 11 ∧ htV l < 512 := by interval_cases l <;> decide
  obtain ⟨t, k, cyc, hk, hc, st, ret, dg⟩ := WDp.unrank_run hW s hpc l rk m hl hrk hm hm8 hmlo hmhi hlo
    (WDp.table_of_bytes hdp.1 H.1 H.2.1 H.2.2)
    (WDp.table_of_bytes hdp.2 H.1 (Nat.zero_le _) H.2.2) hsp ha0 ha1 ha2
  have hk' : WDp.unrankK l ≤ 13000 := by interval_cases l <;> decide
  have hc' : WDp.unrankCyc l ≤ 13500 := by interval_cases l <;> decide
  exact ⟨t, k, cyc, hk.trans hk', hc.trans hc', st, ret, dg⟩

/-- The verifier calls the relocatable routine with the installed descriptor and tables. -/
theorem verify_unrank (s : MachineState) (hpc : s.pc = VF_PC_unrank_wots) (l : Fin 4) (rk : Nat)
    (hrk : rk < N_HTX l) (hro : RodataAt s) (hlo : (s.getReg .x2).toNat ≤ RO_FOLD_ODD)
    (hsp : StackOK s 48) (ha0 : s.getReg .x10 = wotsMetaAddress l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ WDp.unrankK l.val ∧ cyc ≤ WDp.unrankCyc l.val ∧ Steps verifyImage s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧ WDigs t (unrankWots l rk) (htL l) := by
  have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
      (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
  have HW : 1 < htW l.val ∧ htCut l.val ≤ 11 ∧ htV l.val < 512 := by have := l.isLt; interval_cases l.val <;> decide
  exact WDp.unrank_run wotsAt_VF s hpc l.val rk _ l.isLt hrk (hro.wotsMeta l) H.1
    (hlo.trans H.2.1) H.2.2 hlo
    (WDp.table_of_bytes (hro.wotsTables l).1 HW.1 HW.2.1 HW.2.2)
    (WDp.table_of_bytes (hro.wotsTables l).2 HW.1 (Nat.zero_le _) HW.2.2) hsp ha0 ha1 ha2

end Survive
end ShrincsGolfCandidate.S2769.Machine
