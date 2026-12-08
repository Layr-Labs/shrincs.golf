import ShrincsGolfCandidate.S2795.Machine.TreeAll
import ShrincsGolfCandidate.S2795.Machine.WotsDp
import ShrincsGolfCandidate.S2795.Machine.HtSignAll

/-! # Lane S3: `ht_open3` and `ht_sign` -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `ht_open3`: the chains of a leaf of layer 3, up to the opened values only. -/
theorem htOpen3_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_open3) (lf : Nat) (cs ds : List Nat) (hlf : lf < htN 3) (hcs : CoefAt s ADDR_COEF_B cs)
    (hds : ∀ c, ds.getD c 0 < htW 3) (hw : WDigs s ds (htL 3)) (hsp : StackOK s 96) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3))) :
    SimRun signImage s (seqM (fun c => htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf cs lf c)) (htL 3) 0) 42000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (slotA (1 + htChainOff 3), slotA 133), stk s 96] ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.getD c 0)) ∧ Cost c 40000 924) := HtS.open_run s hpc lf cs ds hlf hcs hds hw hsp ha0 ha1

/-- `ht_sign`: the four layers. On success the memory holds everything that the layers add to the signature. -/
theorem htSign_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_sign) (seed : BitVec 128) (lv3 : List (List Node)) (gd : GoodDigest) (msg : Node × Node)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hlv : HeapAt s ADDR_L3_HEAP 3 lv3)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 464) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun signImage s (signLayersM seed lv3 gd.pos 4 0 msg) 510000000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780),
        (slotA 47, slotA 133), (mnodeA gd.pos.sh, mnodeA 2), (mnodeA 6, mnodeA 37), (0x4000, 0x40a0), (0x4100, 0x4428), (0x100000, 0x110000), stk s 464] ∧
      Cost c 500000000 7600000 ∧
      match r with
      | .inl l => l < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 l
      | .inr os => t.getReg .x10 = -1 ∧ os.length = 4 ∧ ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩)) := HtS.sign_run s hpc seed lv3 gd msg hro hgd hseed hlv hdp hsp hhi hL hR

end ShrincsGolfCandidate.S2795.Machine.Specs
