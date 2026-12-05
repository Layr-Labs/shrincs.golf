import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBase
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
shrincs_block cfg3_0:=pathRun {} Images.signImage 0x2190 7 0x2178 (Pre 3)
shrincs_block cfg3_1:=pathRun {} Images.signImage 0x21b8 11 0x2190 (cfg3_0.res.st)
shrincs_block cfg3_2:=pathRun {} Images.signImage 0x21e4 10 0x21b8 (cfg3_1.res.st)
shrincs_block cfg3_3:=pathRun {} Images.signImage 0x2208 10 0x21e4 (cfg3_2.res.st)
shrincs_block cfg3_4:=pathRun {} Images.signImage 0x2228 9 0x2208 (cfg3_3.res.st)
shrincs_block cfg3_5:=pathRun {} Images.signImage 0x2250 11 0x2228 (cfg3_4.res.st)
shrincs_block cfg3_6:=pathRun {} Images.signImage 0x2278 11 0x2250 (cfg3_5.res.st)
shrincs_block cfg3_7:=pathRun {} Images.signImage 0x22a0 11 0x2278 (cfg3_6.res.st)
shrincs_block cfg3_8:=pathRun {} Images.signImage 0x231c 5 0x22a0 (cfg3_7.res.st)
theorem split3 (t:MachineState) (e:(Pre 3).toState t 0x2178=t):Steps Images.signImage t 76 76 (cfg3_8.res.toState t):=by
  have p0:=path_steps cfg3_0 (s:=t) trivial e
  have p1:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_1 (fun a ha=>False.elim (by simpa only [cfg3_1.res,List.not_mem_nil] using ha))).1
  have p2:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_2 (fun a ha=>False.elim (by simpa only [cfg3_2.res,List.not_mem_nil] using ha))).1
  have p3:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_3 (fun a ha=>False.elim (by simpa only [cfg3_3.res,List.not_mem_nil] using ha))).1
  have p4:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_4 (fun a ha=>False.elim (by simpa only [cfg3_4.res,List.not_mem_nil] using ha))).1
  have p5:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_5 (fun a ha=>False.elim (by simpa only [cfg3_5.res,List.not_mem_nil] using ha))).1
  have p6:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_6 (fun a ha=>False.elim (by simpa only [cfg3_6.res,List.not_mem_nil] using ha))).1
  have p7:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_7 (fun a ha=>False.elim (by simpa only [cfg3_7.res,List.not_mem_nil] using ha))).1
  have p8:=(pathRun_sound _ _ _ t _ _ _ _ cfg3_8 (fun a ha=>False.elim (by simpa only [cfg3_8.res,List.not_mem_nil] using ha))).1
  exact ((((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8)
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
