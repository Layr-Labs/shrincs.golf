import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBase
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
shrincs_block cfg0_0:=pathRun {} Images.signImage 0x2190 7 0x2178 (Pre 0)
shrincs_block cfg0_1:=pathRun {} Images.signImage 0x21b8 11 0x2190 (cfg0_0.res.st)
shrincs_block cfg0_2:=pathRun {} Images.signImage 0x21e4 10 0x21b8 (cfg0_1.res.st)
shrincs_block cfg0_3:=pathRun {} Images.signImage 0x2208 10 0x21e4 (cfg0_2.res.st)
shrincs_block cfg0_4:=pathRun {} Images.signImage 0x2228 9 0x2208 (cfg0_3.res.st)
shrincs_block cfg0_5:=pathRun {} Images.signImage 0x2250 11 0x2228 (cfg0_4.res.st)
shrincs_block cfg0_6:=pathRun {} Images.signImage 0x2278 11 0x2250 (cfg0_5.res.st)
shrincs_block cfg0_7:=pathRun {} Images.signImage 0x22a0 11 0x2278 (cfg0_6.res.st)
shrincs_block cfg0_8:=pathRun {} Images.signImage 0x231c 5 0x22a0 (cfg0_7.res.st)
theorem split0 (t:MachineState) (e:(Pre 0).toState t 0x2178=t):Steps Images.signImage t 76 76 (cfg0_8.res.toState t):=by
  have p0:=path_steps cfg0_0 (s:=t) trivial e
  have p1:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_1 (fun a ha=>False.elim (by simpa only [cfg0_1.res,List.not_mem_nil] using ha))).1
  have p2:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_2 (fun a ha=>False.elim (by simpa only [cfg0_2.res,List.not_mem_nil] using ha))).1
  have p3:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_3 (fun a ha=>False.elim (by simpa only [cfg0_3.res,List.not_mem_nil] using ha))).1
  have p4:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_4 (fun a ha=>False.elim (by simpa only [cfg0_4.res,List.not_mem_nil] using ha))).1
  have p5:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_5 (fun a ha=>False.elim (by simpa only [cfg0_5.res,List.not_mem_nil] using ha))).1
  have p6:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_6 (fun a ha=>False.elim (by simpa only [cfg0_6.res,List.not_mem_nil] using ha))).1
  have p7:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_7 (fun a ha=>False.elim (by simpa only [cfg0_7.res,List.not_mem_nil] using ha))).1
  have p8:=(pathRun_sound _ _ _ t _ _ _ _ cfg0_8 (fun a ha=>False.elim (by simpa only [cfg0_8.res,List.not_mem_nil] using ha))).1
  exact ((((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8)
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
