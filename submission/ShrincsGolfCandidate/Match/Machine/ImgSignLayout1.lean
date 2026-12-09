import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_sg_start : CodeAt signImage SG_PC_sg_start CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 197 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 197 (signImage.code.drop 0)

theorem codeAt_SG_ms_far : CodeAt signImage SG_PC_ms_far CODE_SG_ms_far := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 197).take 4 = CODE_SG_ms_far := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 197)

theorem codeAt_SG_ms_go : CodeAt signImage SG_PC_ms_go CODE_ms_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 201).take 16 = CODE_ms_go := by decide +kernel
  exact h ▸ List.take_prefix 16 (signImage.code.drop 201)

theorem codeAt_SG_ms_search : CodeAt signImage SG_PC_ms_search CODE_ms_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 217).take 361 = CODE_ms_search := by decide +kernel
  exact h ▸ List.take_prefix 361 (signImage.code.drop 217)

theorem codeAt_SG_ms_base : CodeAt signImage SG_PC_ms_base CODE_ms_base := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 578).take 5 = CODE_ms_base := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 578)

theorem codeAt_SG_ms_kids : CodeAt signImage SG_PC_ms_kids CODE_ms_kids := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 583).take 15 = CODE_ms_kids := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 583)

theorem codeAt_SG_ms_hjoin : CodeAt signImage SG_PC_ms_hjoin CODE_ms_hjoin := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 598).take 15 = CODE_ms_hjoin := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 598)

theorem codeAt_SG_ms_htip : CodeAt signImage SG_PC_ms_htip CODE_ms_htip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 613).take 24 = CODE_ms_htip := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 613)

theorem codeAt_SG_ms_append : CodeAt signImage SG_PC_ms_append CODE_ms_append := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 637).take 14 = CODE_ms_append := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 637)

theorem codeAt_SG_ms_link : CodeAt signImage SG_PC_ms_link CODE_ms_link := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 651).take 33 = CODE_ms_link := by decide +kernel
  exact h ▸ List.take_prefix 33 (signImage.code.drop 651)

theorem codeAt_SG_ms_mark : CodeAt signImage SG_PC_ms_mark CODE_ms_mark := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 684).take 28 = CODE_ms_mark := by decide +kernel
  exact h ▸ List.take_prefix 28 (signImage.code.drop 684)

end ShrincsGolfCandidate.S2769.Machine
