import ShrincsGolfCandidate.Merge080
import ShrincsGolfCandidate.Merge081
import ShrincsGolfCandidate.Merge082

-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheckCPart2 ====
section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace ClaudeWCT.W9.Machine.Sign
private theorem component_okF_8 : okF 8 = true := by decide +kernel
private theorem component_okC_8 : okC 8 = true := by decide +kernel
private theorem component_okQ_8 : okQ 8 = true := by decide +kernel
private theorem component_okS_8 : okS 8 = true := by decide +kernel
private theorem component_okChk_8 : okChk 8 = true := by decide +kernel
private theorem component_okStp_8 : okStp 8 = true := by decide +kernel
private theorem component_okLc_8 : okLc 8 = true := by decide +kernel
private theorem component_okTail_8 : okTail 8 = true := by decide +kernel
theorem okCoord_8 : okCoord 8 = true := by
  simp only [okCoord, component_okF_8, component_okC_8, component_okQ_8, component_okS_8, component_okChk_8, component_okStp_8, component_okLc_8, component_okTail_8, Bool.true_and]
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedReuse
private theorem component_z_8 : ShrincsGolfCandidate.T3M.Verify.optBeq (runZ 8) (expZ 8) = true := by decide +kernel
private theorem component_okC_8 : okC 8 = true := by decide +kernel
private theorem component_okQ_8 : okQ 8 = true := by decide +kernel
private theorem component_okS_8 : okS 8 = true := by decide +kernel
private theorem component_okChk_8 : okChk 8 = true := by decide +kernel
private theorem component_okStp_8 : okStp 8 = true := by decide +kernel
private theorem component_okLc_8 : okLc 8 = true := by decide +kernel
theorem okCoord_8 : okCoord 8 = true := by
  simp only [okCoord, component_z_8, component_okC_8, component_okQ_8, component_okS_8, component_okChk_8, component_okStp_8, component_okLc_8, Bool.true_and]
end ClaudeWCT.W9.Machine.Sign.SharedReuse
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheckC ====
section

namespace ClaudeWCT.W9.Machine.Sign
set_option maxRecDepth 100000
end ClaudeWCT.W9.Machine.Sign
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheck ====
section

namespace ClaudeWCT.W9.Machine.Sign
open ShrincsGolfCandidate.T3M.Verify
theorem okCoord_all {c : Nat} (hc : c < 9) : okCoord c = true := by
  match c, hc with
  | 0, _ => exact okCoord_0
  | 1, _ => exact okCoord_1
  | 2, _ => exact okCoord_2
  | 3, _ => exact okCoord_3
  | 4, _ => exact okCoord_4
  | 5, _ => exact okCoord_5
  | 6, _ => exact okCoord_6
  | 7, _ => exact okCoord_7
  | 8, _ => exact okCoord_8
theorem okCoord_parts {c : Nat} (hc : c < 9) :
    okF c = true ∧ okC c = true ∧ okQ c = true ∧ okS c = true ∧ okChk c = true ∧ okStp c = true ∧
      okLc c = true ∧ okTail c = true := by
  have h := okCoord_all hc
  simp only [okCoord, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem runF_eq {c : Nat} (hc : c < 9) : runF c = some (expF c) := by
  have h := (okCoord_parts hc).1
  simp only [okF, Bool.and_eq_true] at h
  exact optBeq_eq h.1
theorem runZ_eq {c : Nat} (hc : c < 9) : runZ c = some (expZ c) := by
  have h := (okCoord_parts hc).1
  simp only [okF, Bool.and_eq_true] at h
  exact optBeq_eq h.2
theorem runCL_eq {c : Nat} (hc : c < 9) (b : Bool) : runCL c b = some (expCL c b) := by
  have h := (okCoord_parts hc).2.1
  simp only [okC, Bool.and_eq_true] at h
  cases b
  · exact optBeq_eq h.2
  · exact optBeq_eq h.1
theorem runQ_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runQ c i = some (expQ c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.1 i (List.mem_range.mpr hi))
theorem runS_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runS c i = some (expS c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.1 i (List.mem_range.mpr hi))
theorem runChk_eq {c i s v : Nat} (hc : c < 9) (hi : i < 6) (hs : s < 5) (hv : v < 3) :
    runChk c i s v = some (expChk c i s v) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.1 i
    (List.mem_range.mpr hi)) s (List.mem_range.mpr hs)) v (List.mem_range.mpr hv))
theorem runStp_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStp c i s) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.1 i (List.mem_range.mpr hi)) s
    (List.mem_range'_1.mpr ⟨hs1, by omega⟩))
theorem runLc_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runLc c i = some (expLc c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.2.1 i (List.mem_range.mpr hi))
theorem okTail_parts {c : Nat} (hc : c < 9) :
    optBeq (runL c) (expL c) = true ∧ optBeq (runT c true) (expT c true) = true ∧
      optBeq (runT c false) (expT c false) = true ∧ optBeq (runN c) (expN c) = true ∧
      optBeq (runNT c 0 true) (expNT c 0 true) = true ∧
      optBeq (runNT c (if c = 0 then 0 else 2) false) (expNT c (if c = 0 then 0 else 2) false) = true ∧
      optBeq (runNT c 1 true) (expNT c 1 true) = true ∧
      optBeq (runR0 c) (expR0 c) = true ∧ ((List.range 7).all fun l => optBeq (runPC c l) (expPC c l)) = true := by
  have h := (okCoord_parts hc).2.2.2.2.2.2.2
  simp only [okTail, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
theorem runL_eq {c : Nat} (hc : c < 9) : runL c = some (expL c) := optBeq_eq (okTail_parts hc).1
theorem runT_eq {c : Nat} (hc : c < 9) (b : Bool) : runT c b = some (expT c b) := by
  cases b
  · exact optBeq_eq (okTail_parts hc).2.2.1
  · exact optBeq_eq (okTail_parts hc).2.1
theorem runN_eq {c : Nat} (hc : c < 9) : runN c = some (expN c) := optBeq_eq (okTail_parts hc).2.2.2.1
theorem runNT_eq0 {c : Nat} (hc : c < 9) : runNT c 0 true = some (expNT c 0 true) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.1
theorem runNT_eqX {c : Nat} (hc : c < 9) :
    runNT c (if c = 0 then 0 else 2) false = some (expNT c (if c = 0 then 0 else 2) false) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.2.1
theorem runNT_eq1 {c : Nat} (hc : c < 9) : runNT c 1 true = some (expNT c 1 true) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.2.2.1
theorem runR0_eq {c : Nat} (hc : c < 9) : runR0 c = some (expR0 c) := optBeq_eq (okTail_parts hc).2.2.2.2.2.2.2.1
theorem runPC_eq {c l : Nat} (hc : c < 9) (hl : l < 7) : runPC c l = some (expPC c l) :=
  optBeq_eq (List.all_eq_true.mp (okTail_parts hc).2.2.2.2.2.2.2.2 l (List.mem_range.mpr hl))
theorem okGlobal_parts : optBeq runSK expSK = true ∧ optBeq runFor expFor = true ∧ optBeq runJ expJ = true ∧
    okHorn = true := by
  have h := okGlobal_ok
  simp only [okGlobal, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem okHorn_parts : optBeq runH0 expH0 = true ∧ optBeq runHK expHK = true ∧
    (∀ b1 b2, optBeq (runHB b1 b2) (expHB b1 b2) = true) ∧ ∀ b, optBeq (runHF b) (expHF b) = true := by
  have h := okGlobal_parts.2.2.2
  simp only [okHorn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, fun b1 b2 => ?_, fun b => ?_⟩
  · cases b1 <;> cases b2
    · exact h6
    · exact h5
    · exact h4
    · exact h3
  · cases b
    · exact h8
    · exact h7
theorem runH0_eq : runH0 = some expH0 := optBeq_eq okHorn_parts.1
theorem runHK_eq : runHK = some expHK := optBeq_eq okHorn_parts.2.1
theorem runHB_eq (b1 b2 : Bool) : runHB b1 b2 = some (expHB b1 b2) := optBeq_eq (okHorn_parts.2.2.1 b1 b2)
theorem runHF_eq (b : Bool) : runHF b = some (expHF b) := optBeq_eq (okHorn_parts.2.2.2 b)
theorem runSK_eq : runSK = some expSK := optBeq_eq okGlobal_parts.1
theorem runFor_eq : runFor = some expFor := optBeq_eq okGlobal_parts.2.1
theorem runJ_eq : runJ = some expJ := optBeq_eq okGlobal_parts.2.2.1
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
open ShrincsGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
theorem leaf_run0 : runLeaf 0 = some (expected 0) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run1 : runLeaf 1 = some (expected 1) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run2 : runLeaf 2 = some (expected 2) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run3 : runLeaf 3 = some (expected 3) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run4 : runLeaf 4 = some (expected 4) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run5 : runLeaf 5 = some (expected 5) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run6 : runLeaf 6 = some (expected 6) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run7 : runLeaf 7 = some (expected 7) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run8 : runLeaf 8 = some (expected 8) := by
  apply optBeq_eq
  decide +kernel
theorem leaf_run {c : Nat} (hc:c<9) : runLeaf c = some (expected c) := by
  match c,hc with
  | 0,_ => exact leaf_run0
  | 1,_ => exact leaf_run1
  | 2,_ => exact leaf_run2
  | 3,_ => exact leaf_run3
  | 4,_ => exact leaf_run4
  | 5,_ => exact leaf_run5
  | 6,_ => exact leaf_run6
  | 7,_ => exact leaf_run7
  | 8,_ => exact leaf_run8
end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedReuse
open ShrincsGolfCandidate.T3M.Verify
theorem okCoord_all {c : Nat} (hc : c < 9) : okCoord c = true := by
  match c, hc with
  | 0, _ => exact okCoord_0
  | 1, _ => exact okCoord_1
  | 2, _ => exact okCoord_2
  | 3, _ => exact okCoord_3
  | 4, _ => exact okCoord_4
  | 5, _ => exact okCoord_5
  | 6, _ => exact okCoord_6
  | 7, _ => exact okCoord_7
  | 8, _ => exact okCoord_8
theorem okCoord_parts {c : Nat} (hc : c<9) :
  optBeq (runZ c) (expZ c) = true ∧ okC c=true ∧ okQ c=true ∧ okS c=true ∧
  okChk c=true ∧ okStp c=true ∧ okLc c=true := by
  have h := okCoord_all hc
  simp only [okCoord, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hz,hc⟩,hq⟩,hs⟩,hch⟩,hst⟩,hl⟩
  exact ⟨hz,hc,hq,hs,hch,hst,hl⟩
theorem runZ_eq {c : Nat} (hc : c<9) : runZ c = some (expZ c) := optBeq_eq (okCoord_parts hc).1
theorem runCL_eq {c : Nat} (hc : c < 9) (b : Bool) : runCL c b = some (expCL c b) := by
  have h := (okCoord_parts hc).2.1
  simp only [okC, Bool.and_eq_true] at h
  cases b
  · exact optBeq_eq h.2
  · exact optBeq_eq h.1
theorem runQ_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runQ c i = some (expQ c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.1 i (List.mem_range.mpr hi))
theorem runS_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runS c i = some (expS c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.1 i (List.mem_range.mpr hi))
theorem runChk_eq {c i s v : Nat} (hc : c < 9) (hi : i < 6) (hs : s < 5) (hv : v < 3) :
    runChk c i s v = some (expChk c i s v) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.1 i
    (List.mem_range.mpr hi)) s (List.mem_range.mpr hs)) v (List.mem_range.mpr hv))
theorem okStp_at {c i s : Nat} (hc : c < 9) (hi : i < 6) (hs1 : 1 ≤ s) (hs : s < 5) :
    (if WCT9.ftsIsG i then optBeq (runStp c i s) (expStpG c i s) && optBeq (runPostG c i s) (expPostG c i s)
      else optBeq (runStp c i s) (expStp c i s)) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.1 i (List.mem_range.mpr hi)) s
    (List.mem_range'_1.mpr ⟨hs1, by omega⟩)
theorem runStp_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hG : WCT9.ftsIsG i = false) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStp c i s) := by
  have h := okStp_at hc hi hs1 hs
  rw [hG, if_neg (by decide)] at h
  exact optBeq_eq h
theorem runStpG_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hG : WCT9.ftsIsG i = true) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStpG c i s) ∧ runPostG c i s = some (expPostG c i s) := by
  have h := okStp_at hc hi hs1 hs
  rw [hG, if_pos rfl, Bool.and_eq_true] at h
  exact ⟨optBeq_eq h.1, optBeq_eq h.2⟩
set_option maxRecDepth 100000 in
theorem lwu_wordW : ∀ c, c < 9 → coordLookW c (lwuI c) = some 0x000e6c83 := by decide +kernel
theorem runLc_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runLc c i = some (expLc c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.2 i (List.mem_range.mpr hi))
theorem okHorn_parts : optBeq runH0 expH0 = true ∧ optBeq runHK expHK = true ∧
    (∀ b1 b2, optBeq (runHB b1 b2) (expHB b1 b2) = true) ∧ ∀ b, optBeq (runHF b) (expHF b) = true := by
  have h := okHorn_ok
  simp only [okHorn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, fun b1 b2 => ?_, fun b => ?_⟩
  · cases b1 <;> cases b2
    · exact h6
    · exact h5
    · exact h4
    · exact h3
  · cases b
    · exact h8
    · exact h7
theorem runH0_eq : runH0 = some expH0 := optBeq_eq okHorn_parts.1
theorem runHK_eq : runHK = some expHK := optBeq_eq okHorn_parts.2.1
theorem runHB_eq (b1 b2 : Bool) : runHB b1 b2 = some (expHB b1 b2) := optBeq_eq (okHorn_parts.2.2.1 b1 b2)
theorem runHF_eq (b : Bool) : runHF b = some (expHF b) := optBeq_eq (okHorn_parts.2.2.2 b)
end ClaudeWCT.W9.Machine.Sign.SharedReuse


set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace ClaudeWCT.W9.Machine.Sign.SharedNode
open ShrincsGolfCandidate.T3M.Verify
theorem node_run_0 : ∀ mode,mode<3 → optBeq (runNode 0 mode) (expected 0 mode)=true := by decide +kernel
theorem node_run_1 : ∀ mode,mode<3 → optBeq (runNode 1 mode) (expected 1 mode)=true := by decide +kernel
theorem node_run_2 : ∀ mode,mode<3 → optBeq (runNode 2 mode) (expected 2 mode)=true := by decide +kernel
theorem node_run_3 : ∀ mode,mode<3 → optBeq (runNode 3 mode) (expected 3 mode)=true := by decide +kernel
theorem node_run_4 : ∀ mode,mode<3 → optBeq (runNode 4 mode) (expected 4 mode)=true := by decide +kernel
theorem node_run_5 : ∀ mode,mode<3 → optBeq (runNode 5 mode) (expected 5 mode)=true := by decide +kernel
theorem node_run_6 : ∀ mode,mode<3 → optBeq (runNode 6 mode) (expected 6 mode)=true := by decide +kernel
theorem node_run_7 : ∀ mode,mode<3 → optBeq (runNode 7 mode) (expected 7 mode)=true := by decide +kernel
theorem node_run_8 : ∀ mode,mode<3 → optBeq (runNode 8 mode) (expected 8 mode)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedNode

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem hook_run : ∀c,c<9 → optBeq (runHook c) (expectedHook c)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedNext
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem next_run_0 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 0 mode odd) (expected 0 mode odd)=true := by decide +kernel
theorem next_run_1 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 1 mode odd) (expected 1 mode odd)=true := by decide +kernel
theorem next_run_2 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 2 mode odd) (expected 2 mode odd)=true := by decide +kernel
theorem next_run_3 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 3 mode odd) (expected 3 mode odd)=true := by decide +kernel
theorem next_run_4 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 4 mode odd) (expected 4 mode odd)=true := by decide +kernel
theorem next_run_5 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 5 mode odd) (expected 5 mode odd)=true := by decide +kernel
theorem next_run_6 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 6 mode odd) (expected 6 mode odd)=true := by decide +kernel
theorem next_run_7 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 7 mode odd) (expected 7 mode odd)=true := by decide +kernel
theorem next_run_8 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 8 mode odd) (expected 8 mode odd)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedNext

namespace ClaudeWCT.W9.Machine.Sign.SharedTail
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem tail_run_0 : ∀ k,k<4 → ∀ back,optBeq (runTail 0 k back) (expected 0 k back)=true := by decide +kernel
theorem tail_run_1 : ∀ k,k<4 → ∀ back,optBeq (runTail 1 k back) (expected 1 k back)=true := by decide +kernel
theorem tail_run_2 : ∀ k,k<4 → ∀ back,optBeq (runTail 2 k back) (expected 2 k back)=true := by decide +kernel
theorem tail_run_3 : ∀ k,k<4 → ∀ back,optBeq (runTail 3 k back) (expected 3 k back)=true := by decide +kernel
theorem tail_run_4 : ∀ k,k<4 → ∀ back,optBeq (runTail 4 k back) (expected 4 k back)=true := by decide +kernel
theorem tail_run_5 : ∀ k,k<4 → ∀ back,optBeq (runTail 5 k back) (expected 5 k back)=true := by decide +kernel
theorem tail_run_6 : ∀ k,k<4 → ∀ back,optBeq (runTail 6 k back) (expected 6 k back)=true := by decide +kernel
theorem tail_run_7 : ∀ k,k<4 → ∀ back,optBeq (runTail 7 k back) (expected 7 k back)=true := by decide +kernel
theorem tail_run_8 : ∀ k,k<4 → ∀ back,optBeq (runTail 8 k back) (expected 8 k back)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedTail

namespace ClaudeWCT.W9.Machine.Sign.SharedFinish
open ShrincsGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem finish_run_0 : optBeq (runFinish 0) (expected 0)=true := by decide +kernel
theorem finish_run_1 : optBeq (runFinish 1) (expected 1)=true := by decide +kernel
theorem finish_run_2 : optBeq (runFinish 2) (expected 2)=true := by decide +kernel
theorem finish_run_3 : optBeq (runFinish 3) (expected 3)=true := by decide +kernel
theorem finish_run_4 : optBeq (runFinish 4) (expected 4)=true := by decide +kernel
theorem finish_run_5 : optBeq (runFinish 5) (expected 5)=true := by decide +kernel
theorem finish_run_6 : optBeq (runFinish 6) (expected 6)=true := by decide +kernel
theorem finish_run_7 : optBeq (runFinish 7) (expected 7)=true := by decide +kernel
theorem finish_run_8 : optBeq (runFinish 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedFinish

namespace ClaudeWCT.W9.Machine.Sign.SharedPath
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem path_run_0 : ∀ level,level<levels 0 → optBeq (runPath 0 level) (expected 0 level)=true := by decide +kernel
theorem path_run_1 : ∀ level,level<levels 1 → optBeq (runPath 1 level) (expected 1 level)=true := by decide +kernel
theorem path_run_2 : ∀ level,level<levels 2 → optBeq (runPath 2 level) (expected 2 level)=true := by decide +kernel
theorem path_run_3 : ∀ level,level<levels 3 → optBeq (runPath 3 level) (expected 3 level)=true := by decide +kernel
theorem path_run_4 : ∀ level,level<levels 4 → optBeq (runPath 4 level) (expected 4 level)=true := by decide +kernel
theorem path_run_5 : ∀ level,level<levels 5 → optBeq (runPath 5 level) (expected 5 level)=true := by decide +kernel
theorem path_run_6 : ∀ level,level<levels 6 → optBeq (runPath 6 level) (expected 6 level)=true := by decide +kernel
theorem path_run_7 : ∀ level,level<levels 7 → optBeq (runPath 7 level) (expected 7 level)=true := by decide +kernel
theorem path_run_8 : ∀ level,level<levels 8 → optBeq (runPath 8 level) (expected 8 level)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedPath

namespace ClaudeWCT.W9.Machine.Sign.SharedEnd
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem end_run_0 : optBeq (runEnd 0) (expected 0)=true := by decide +kernel
theorem end_run_1 : optBeq (runEnd 1) (expected 1)=true := by decide +kernel
theorem end_run_2 : optBeq (runEnd 2) (expected 2)=true := by decide +kernel
theorem end_run_3 : optBeq (runEnd 3) (expected 3)=true := by decide +kernel
theorem end_run_4 : optBeq (runEnd 4) (expected 4)=true := by decide +kernel
theorem end_run_5 : optBeq (runEnd 5) (expected 5)=true := by decide +kernel
theorem end_run_6 : optBeq (runEnd 6) (expected 6)=true := by decide +kernel
theorem end_run_7 : optBeq (runEnd 7) (expected 7)=true := by decide +kernel
theorem end_run_8 : optBeq (runEnd 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedEnd

namespace ClaudeWCT.W9.Machine.Sign.SharedField
open ShrincsGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem field_run_0 : optBeq (runField 0) (expected 0)=true := by decide +kernel
theorem field_run_1 : optBeq (runField 1) (expected 1)=true := by decide +kernel
theorem field_run_2 : optBeq (runField 2) (expected 2)=true := by decide +kernel
theorem field_run_3 : optBeq (runField 3) (expected 3)=true := by decide +kernel
theorem field_run_4 : optBeq (runField 4) (expected 4)=true := by decide +kernel
theorem field_run_5 : optBeq (runField 5) (expected 5)=true := by decide +kernel
theorem field_run_6 : optBeq (runField 6) (expected 6)=true := by decide +kernel
theorem field_run_7 : optBeq (runField 7) (expected 7)=true := by decide +kernel
theorem field_run_8 : optBeq (runField 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedField

namespace ClaudeWCT.W9.Machine.Sign.SharedDigest
open ShrincsGolfCandidate.Legacy ShrincsGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Rv
open ShrincsGolfCandidate.T3M ShrincsGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def globalCheck (m : Bool) : Bool :=
  optBeq (run (look m) [trial m+3,fail m] (trial m) [.br false]) (expectedHead m false) &&
  optBeq (run (look m) [trial m+3,fail m] (trial m) [.br true]) (expectedHead m true) &&
  optBeq (run (look m) [] (trial m+3) []) (expectedTrial m) &&
  optBeq (run (look m) [next m,base m+21] (base m+15) [.br false]) (expectedGate m false) &&
  optBeq (run (look m) [next m,base m+21] (base m+15) [.br true]) (expectedGate m true) &&
  optBeq (run (look m) [firstField m] (base m+21) []) (expectedInit m) &&
  optBeq (run (look m) [next m,accepted m] (cap m) [.br false]) (expectedCap m false) &&
  optBeq (run (look m) [next m,accepted m] (cap m) [.br true]) (expectedCap m true) &&
  optBeq (run (look m) [trial m] (next m) []) (expectedNext m)
def fieldCheck (m : Bool) (k : Nat) : Bool :=
  optBeq (run (look m) [next m,field m k+5] (field m k) [.br false]) (expectedRank m k false) &&
  optBeq (run (look m) [next m,field m k+5] (field m k) [.br true]) (expectedRank m k true) &&
  optBeq (run (look m) [rankLoad m k] (field m k+5) []) (expectedRankAddr m k) &&
  optBeq (run (look m) [corrLoad m k] (rankLoad m k+1) []) (expectedCorrPrep m k) &&
  optBeq (run (look m) [field m (k+1)] (corrLoad m k+1) []) (expectedSum m k) &&
  (look m (rankLoad m k)==some (rankLbuWord m)) &&
  (look m (corrLoad m k)==some (corrLbuWord m k))
theorem global_sign : globalCheck false=true := by decide +kernel
theorem global_expand : globalCheck true=true := by decide +kernel
theorem fields_sign : (List.range 9).all (fieldCheck false)=true := by decide +kernel
theorem fields_expand : (List.range 9).all (fieldCheck true)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedDigest
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsBase ====
section

namespace ClaudeWCT.W9.Machine.Sign
open ShrincsGolfCandidate.Legacy ShrincsGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Rv
open ShrincsGolfCandidate.T3M ShrincsGolfCandidate.T3M.Verify
section pres
variable (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool) (k : Nat)
  (brs : List Br) (s : MachineState)
theorem pres_pc : ((pres regs mem obl pc ec k brs).toState s).pc = pcOf pc := rfl
theorem pres_getReg (x : Reg) :
    ((pres regs mem obl pc ec k brs).toState s).getReg x = ((regsOf regs).get x).eval s :=
  SymState.toState_getReg _ _ _ _
theorem pres_getMem (a : Word) : ((pres regs mem obl pc ec k brs).toState s).getMem a = memEval s mem a := rfl
theorem pres_steps : (pres regs mem obl pc ec k brs).steps = k := rfl
theorem pres_cycles : (pres regs mem obl pc ec k brs).cycles = k := rfl
theorem pres_ecall : (pres regs mem obl pc ec k brs).ecall = ec := rfl
theorem pres_obl : (pres regs mem obl pc ec k brs).st.obl = obl := rfl
theorem pres_brs : (pres regs mem obl pc ec k brs).brs = brs := rfl
theorem pres2_getMem (cyc : Nat) (a : Word) : ((pres2 regs mem obl pc ec k cyc brs).toState s).getMem a = memEval s mem a := rfl
theorem pres2_getReg (cyc : Nat) (x : Reg) :
    ((pres2 regs mem obl pc ec k cyc brs).toState s).getReg x = ((regsOf regs).get x).eval s :=
  SymState.toState_getReg _ _ _ _
end pres
theorem foldl_set_get_ne (l : List (Reg × E)) (x : Reg) (h : ∀ p ∈ l, p.1 ≠ x) :
    ∀ rf : RegFile, (l.foldl (fun rf p => rf.set p.1 p.2) rf).get x = rf.get x := by
  induction l with
  | nil => intro rf; rfl
  | cons p l ih =>
    intro rf
    simp only [List.foldl_cons]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), RegFile.get_set_ne _ _ (fun he => h p (by simp) he.symm)]
theorem regsOf_get_ne (l : List (Reg × E)) (x : Reg) (h : ∀ p ∈ l, p.1 ≠ x) :
    (regsOf l).get x = RegFile.init.get x := foldl_set_get_ne l x h _
theorem pres_regsExcept (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool) (k : Nat)
    (brs : List Br) (s : MachineState) :
    RegsExcept s ((pres regs mem obl pc ec k brs).toState s) (regs.map Prod.fst) := by
  intro x hx
  rw [pres_getReg, regsOf_get_ne _ _ (fun p hp he => hx (List.mem_map.mpr ⟨p, hp, he⟩)), RegFile.init_get_eval]
theorem pres2_regsExcept (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool)
    (k cyc : Nat) (brs : List Br) (s : MachineState) :
    RegsExcept s ((pres2 regs mem obl pc ec k cyc brs).toState s) (regs.map Prod.fst) := by
  intro x hx
  rw [pres2_getReg, regsOf_get_ne _ _ (fun p hp he => hx (List.mem_map.mpr ⟨p, hp, he⟩)), RegFile.init_get_eval]
theorem memEval_mwc (s : MachineState) (a A : Nat) (e : E) (ws : SymMem) (hA : A < 2 ^ 64) (ha : a < 2 ^ 64) :
    memEval s (mwc a e :: ws) (BitVec.ofNat 64 A) = if A = a then e.eval s else memEval s ws (BitVec.ofNat 64 A) :=
  memEval_cons_ofNat s a A e ws hA ha
theorem memEval_nil' (s : MachineState) (a : Word) : memEval s [] a = s.getMem a := rfl
set_option maxRecDepth 100000 in
theorem pathIdx_eq : ∀ sel, sel < 128 → ∀ l, l < 7 → (sel + 128) / 2 ^ l ^^^ 1 = 2 ^ (7 - l) + (sel / 2 ^ l ^^^ 1) := by
  decide +kernel
theorem ofNat_or_hi (lo hi : Nat) (hlo : lo < 2 ^ 32) :
    BitVec.ofNat 64 (hi * 2 ^ 32) ||| BitVec.ofNat 64 lo = BitVec.ofNat 64 (lo + 2 ^ 32 * hi) := by
  rw [ofNat_or_add lo hi 32 hlo]; congr 1; ring
theorem eval_bin (s : MachineState) (op : BinOp) (a b : E) : (E.bin op a b).eval s = op.eval (a.eval s) (b.eval s) :=
  rfl
theorem eval_cE (s : MachineState) (n : Nat) : (cE n).eval s = BitVec.ofNat 64 n := rfl
theorem binop_sll (x : Word) (k : Nat) (hk : k < 64) : BinOp.eval .sll x (BitVec.ofNat 64 k) = x <<< k := by
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
theorem binop_srl (x : Word) (k : Nat) (hk : k < 64) : BinOp.eval .srl x (BitVec.ofNat 64 k) = x >>> k := by
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
theorem ofNat_shl_lt (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := ofNat_shl a k
theorem eval_w1E (s : MachineState) {j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hidx : index < 2 ^ 32) :
    w1E.eval s = BitVec.ofNat 64 (index + 2 ^ 32 * j) := by
  show BinOp.eval .or (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 32)) (s.getReg .x22) = _
  rw [binop_sll _ _ (by norm_num), h18, h22, ofNat_shl]
  exact ofNat_or_hi index j hidx
theorem ofNat_and_one (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 1 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt hx, toNat_ofNat_lt (by norm_num), toNat_ofNat_lt (by omega),
    Nat.and_one_is_mod]
theorem eval_dE (s : MachineState) {w : Nat} (i : Nat) (h25 : s.getReg .x25 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64)
    (hi : 3 * i < 64) (hd : w / 8 ^ i % 8 ≤ 4) : (dE i).eval s = BitVec.ofNat 64 (4 - w / 8 ^ i % 8) := by
  show BinOp.eval .sub (BitVec.ofNat 64 4) (BinOp.eval .and (BinOp.eval .srl (s.getReg .x25)
    (BitVec.ofNat 64 (3 * i))) (BitVec.ofNat 64 7)) = _
  rw [binop_srl _ _ hi, h25]
  apply BitVec.eq_of_toNat_eq
  have h8 : (8 : Nat) ^ i = 2 ^ (3 * i) := by rw [pow_mul]; norm_num
  simp only [BinOp.eval, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hw, ← h8]
  have e : w / 8 ^ i &&& 7 = w / 8 ^ i % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (show 7 < 2 ^ 64 by norm_num), e]
  omega
theorem eval_x18p1 (s : MachineState) {j : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    x18p1.eval s = BitVec.ofNat 64 (j + 1) := by
  show s.getReg .x18 + BitVec.ofNat 64 1 = _
  rw [h18, ofNat_add_ofNat]
theorem eval_x18m1 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hh : 1 ≤ h)
    (hh' : h < 2 ^ 64) : x18m1.eval s = BitVec.ofNat 64 (h - 1) := by
  show s.getReg .x18 + BitVec.ofNat 64 (2 ^ 64 - 1) = _
  rw [h18, ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega
theorem eval_sll_reg (s : MachineState) {x : Reg} {a : Nat} (hx : s.getReg x = BitVec.ofNat 64 a) (k : Nat)
    (hk : k < 64) : (E.bin .sll (.reg x) (cE k)).eval s = BitVec.ofNat 64 (a * 2 ^ k) := by
  show BinOp.eval .sll (s.getReg x) (BitVec.ofNat 64 k) = _
  rw [binop_sll _ _ hk, hx, ofNat_shl]
theorem eval_sh5 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) :
    sh5.eval s = BitVec.ofNat 64 (32 * h) := by
  rw [sh5, eval_sll_reg s h18 5 (by norm_num)]; congr 1; ring
theorem eval_sh4 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) :
    sh4.eval s = BitVec.ofNat 64 (16 * h) := by
  rw [sh4, eval_sll_reg s h18 4 (by norm_num)]; congr 1; ring
theorem eval_heapLeafE (s : MachineState) {j : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    heapLeafE.eval s = BitVec.ofNat 64 (16 * (j + 128)) := by
  show BinOp.eval .sll (s.getReg .x18 + BitVec.ofNat 64 128) (BitVec.ofNat 64 4) = _
  rw [binop_sll _ _ (by norm_num), h18, ofNat_add_ofNat, ofNat_shl,
    show (j + 128) * 2 ^ 4 = 16 * (j + 128) by ring]
theorem eval_pathE (s : MachineState) {sel : Nat} (h24 : s.getReg .x24 = BitVec.ofNat 64 sel) (hsel : sel < 128)
    (l : Nat) (hl : l < 7) : (pathE l).eval s = BitVec.ofNat 64 (16 * (2 ^ (7 - l) + (sel / 2 ^ l ^^^ 1))) := by
  show BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .srl (s.getReg .x24 + BitVec.ofNat 64 128) (BitVec.ofNat 64 l))
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4) = _
  rw [binop_sll _ _ (by norm_num), binop_srl _ _ (by omega), h24, ofNat_add_ofNat,
    ofNat_shr _ _ (by omega)]
  simp only [BinOp.eval]
  rw [show BitVec.ofNat 64 ((sel + 128) / 2 ^ l) ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 ((sel + 128) / 2 ^ l ^^^ 1) by
    apply BitVec.eq_of_toNat_eq
    have h1 : (sel + 128) / 2 ^ l < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have h2 : (sel + 128) / 2 ^ l ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow h1 (by norm_num)
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2],
    pathIdx_eq sel hsel l hl, ofNat_shl]
  congr 1; ring
theorem chainK_lt (c i : Nat) (hc : c < 9) (hi : i < 6) : chainK c i < 2 ^ 20 := by unfold chainK; omega
theorem eval_qE (s : MachineState) {c i j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hj : j < 128) (hk : chainK c i < 2 ^ 20) :
    (qE c i).eval s = BitVec.ofNat 64 (index * 2 ^ 27 + j * 2 ^ 20 + chainK c i) := by
  show BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
    (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (BitVec.ofNat 64 (chainK c i)) = _
  rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h18, h22, ofNat_shl, ofNat_shl]
  simp only [BinOp.eval]
  rw [ofNat_or_add (j * 2 ^ 20) index 27 (by omega),
    show index * 2 ^ 27 + j * 2 ^ 20 = (index * 2 ^ 7 + j) * 2 ^ 20 by ring,
    ofNat_or_add (chainK c i) (index * 2 ^ 7 + j) 20 hk]
theorem nodeK_lt (c : Nat) (hc : c < 9) : nodeK c < 2 ^ 32 := by unfold nodeK; omega
theorem eval_nodeHiE (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hh : h < 128) :
    nodeHiE.eval s = BitVec.ofNat 64 (if 8 ≤ h then 0 else h) := by
  show BinOp.eval .mul (BinOp.eval .sltu (s.getReg .x18) (BitVec.ofNat 64 8)) (s.getReg .x18) = _
  rw [h18]
  simp only [BinOp.eval]
  have hu : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 8) = decide (h < 8) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by norm_num)]
  rw [hu]
  by_cases h8 : h < 8
  · have : ¬ 8 ≤ h := by omega
    simp [h8, this]
  · have : 8 ≤ h := by omega
    simp [h8, this]
theorem eval_nodeLoE (s : MachineState) {c index : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (hc : c < 9) (_hidx : index < 2 ^ 31) :
    (nodeLoE c).eval s = BitVec.ofNat 64 (nodeLo7 c index) := by
  unfold nodeLoE nodeLo7
  show BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
    (BitVec.ofNat 64 (65536 * (c + 1)))) (BitVec.ofNat 64 1537) = _
  rw [binop_sll _ _ (by norm_num), h22, ofNat_shl]
  simp only [BinOp.eval]
  rw [ofNat_or_disjoint (65536 * (c + 1)) (index * 2 ^ 27) 27 (by omega) (by omega),
    ofNat_or_disjoint 1537 (index * 2 ^ 27 + 65536 * (c + 1)) 16 (by norm_num) (by omega)]
  exact congrArg (BitVec.ofNat 64) (by ring)
/-- Packed FTS node low word: `nodeLo7 - h` for heaps `8..127`, `nodeLo7` below. -/
def nodeLoN (c index h : Nat) : Nat := if 8 ≤ h then nodeLo7 c index - h else nodeLo7 c index
theorem eval_nodeLoNE (s : MachineState) {c index h : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hc : c < 9) (hidx : index < 2 ^ 31) (hh : h < 128) :
    (nodeLoNE c).eval s = BitVec.ofNat 64 (nodeLoN c index h) := by
  show BinOp.eval .add ((nodeLoE c).eval s) (BinOp.eval .sub (nodeHiE.eval s) (s.getReg .x18)) = _
  rw [eval_nodeLoE s h22 hc hidx, eval_nodeHiE s h18 hh, h18]
  simp only [BinOp.eval]
  have hlo : 1537 ≤ nodeLo7 c index ∧ nodeLo7 c index < 2 ^ 64 := by unfold nodeLo7; omega
  unfold nodeLoN
  apply BitVec.eq_of_toNat_eq
  by_cases h8 : 8 ≤ h
  · rw [if_pos h8, if_pos h8]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlo.2, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show nodeLo7 c index - h < 2 ^ 64 by omega)]
    omega
  · rw [if_neg h8, if_neg h8]
    simp only [BitVec.sub_self, BitVec.add_zero]
theorem eval_leafLoE (s : MachineState) {c index j : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (hc : c < 9) (hj : j < 128) :
    (leafLoE c).eval s = BitVec.ofNat 64 (leafLo7 c index j) := by
  unfold leafLoE leafLo7
  by_cases h0 : c = 0
  · subst h0
    rw [if_pos rfl]
    show BinOp.eval .or (BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
      (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (BitVec.ofNat 64 65536)) (BitVec.ofNat 64 1537) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h22, h18, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval]
    rw [ofNat_or_disjoint (j * 2 ^ 20) (index * 2 ^ 27) 27 (by omega) (by omega),
      ofNat_or_disjoint 65536 (index * 2 ^ 27 + j * 2 ^ 20) 20 (by omega) (by omega),
      ofNat_or_disjoint 1537 (index * 2 ^ 27 + j * 2 ^ 20 + 65536) 16 (by omega) (by omega)]
    congr 1; ring
  · rw [if_neg h0]
    show BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
      (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (BitVec.ofNat 64 (1537 + 65536 * (c + 1))) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h22, h18, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval]
    rw [ofNat_or_disjoint (j * 2 ^ 20) (index * 2 ^ 27) 27 (by omega) (by omega),
      ofNat_or_disjoint (1537 + 65536 * (c + 1)) (index * 2 ^ 27 + j * 2 ^ 20) 20 (by omega) (by omega)]
    congr 1; ring
theorem replaceByte_toNat8 (w : BitVec 64) (pos : Nat) (hp : pos < 8) (b : BitVec 8) :
    (replaceByte w pos b).toNat =
      w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) := by
  have hb := b.isLt
  have hw := w.isLt
  have hlt : w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) < 2 ^ 64 := by
    have h1 : w.toNat % 2 ^ (8 * pos) < 2 ^ (8 * pos) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) + w.toNat % 2 ^ (8 * pos + 8) = w.toNat := Nat.div_add_mod _ _
    have h3 : 2 ^ (8 * pos + 8) = 2 ^ (8 * pos) * 256 := by rw [Nat.pow_add]
    have h4 : w.toNat % 2 ^ (8 * pos) ≤ w.toNat % 2 ^ (8 * pos + 8) := by
      rw [h3, Nat.mod_mul]; omega
    have h5 : 2 ^ (8 * pos) * b.toNat + w.toNat % 2 ^ (8 * pos) < 2 ^ (8 * pos + 8) := by
      have := Nat.mul_le_mul_left (2 ^ (8 * pos)) (show b.toNat ≤ 255 by omega)
      rw [h3]; omega
    have h6 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) ≤ w.toNat := by omega
    have h7 : 2 ^ (8 * pos + 8) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    have h8 : w.toNat / 2 ^ (8 * pos + 8) < 2 ^ 64 / 2 ^ (8 * pos + 8) := by
      apply Nat.div_lt_div_of_lt_of_dvd h7 hw
    have h9 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8) + 1) ≤ 2 ^ 64 := by
      have := Nat.mul_le_mul_left (2 ^ (8 * pos + 8)) (show w.toNat / 2 ^ (8 * pos + 8) + 1 ≤ 2 ^ 64 / 2 ^ (8 * pos + 8) by omega)
      rwa [Nat.mul_div_cancel' h7] at this
    rw [Nat.mul_add, Nat.mul_one] at h9
    omega
  have key : replaceByte w pos b = BitVec.ofNat 64
      (w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8))) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold replaceByte
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    have e : w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) =
        2 ^ (8 * pos) * (2 ^ 8 * (w.toNat / 2 ^ (8 * pos + 8)) + b.toNat) + w.toNat % 2 ^ (8 * pos) := by
      rw [Nat.pow_add]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [← BitVec.testBit_toNat]
    by_cases h1 : j < 8 * pos
    · simp [h1, show j < pos * 8 by omega]
    · by_cases h2 : j - 8 * pos < 8
      · have : Nat.testBit 255 (j - pos * 8) = true := by
          have : j - pos * 8 < 8 := by omega
          interval_cases (j - pos * 8) <;> decide
        simp [h1, show ¬ j < pos * 8 by omega, show j - pos * 8 < 64 by omega, this,
          show j - 8 * pos = j - pos * 8 by omega]
        intro h; omega
      · have : Nat.testBit 255 (j - pos * 8) = false := by
          apply Nat.testBit_lt_two_pow
          exact lt_of_lt_of_le (show 255 < 2 ^ 8 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hb' : b.toNat.testBit (j - pos * 8) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h1, h2, show ¬ j < pos * 8 by omega, this, hb', show j - 8 * pos - 8 + (8 * pos + 8) = j by omega]
  rw [key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
open OracleComp ShrincsGolfCandidate.Legacy ShrincsGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Rv
open ShrincsGolfCandidate.T3M ShrincsGolfCandidate.T3M.Verify
open ShrincsGolfCandidate.T3 (Digest)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def physical (c j : Nat) : Nat := if first c then j else j/2+64*(j%2)
def padBase (c j : Nat) : Nat := if c%2=1 then 0x67000+64*(c/2)+32*(j%2) else FORW+32*c
def PadAt (c j : Nat) (pad : Digest) (s : MachineState) : Prop :=
  if c=0 then pad=0 else DigAt s (padBase c j) pad

theorem branchShift_eval (s : MachineState) {j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (k : Nat) (hk:k<64) :
    (branchShift k).eval s = BitVec.ofNat 64 ((j%2)*2^k) := by
  unfold branchShift branchE
  change BinOp.eval .sll (BinOp.eval .and (s.getReg .x18) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 k) = _
  rw [binop_sll _ _ hk, h18]
  change (BitVec.ofNat 64 j &&& BitVec.ofNat 64 1) <<< k = _
  rw [ofNat_and_one j (by omega),ofNat_shl]

theorem physicalE_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) :
    (physicalE c).eval s = BitVec.ofNat 64 (physical c j) := by
  unfold physicalE physical
  split
  · exact h18
  · rw [eval_bin, branchShift_eval s hj h18 6 (by decide)]
    change ((E.bin .srl (.reg .x18) (cE 1)).eval s) + BitVec.ofNat 64 ((j%2)*2^6) = _
    rw [eval_bin,eval_cE]
    change BinOp.eval .srl (s.getReg .x18) (BitVec.ofNat 64 1) + _ = _
    rw [binop_srl _ _ (by decide),h18,ofNat_shr _ _ (by omega),ofNat_add_ofNat]
    congr 1
    norm_num
    omega

theorem outOffset_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) :
    (outOffset c).eval s = BitVec.ofNat 64 (16*(128+physical c j)) := by
  unfold outOffset
  rw [eval_bin,eval_cE,binop_sll _ _ (by decide),eval_bin,physicalE_eval s hj h18,eval_cE]
  change (BitVec.ofNat 64 (physical c j)+BitVec.ofNat 64 128) <<< 4 = _
  rw [ofNat_add_ofNat,ofNat_shl]
  congr 1
  ring

theorem padAddr_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (off : Nat) :
    (padAddr c off).eval s = BitVec.ofNat 64 (padBase c j+off) := by
  unfold padAddr padBase
  split
  · rw [eval_bin,branchShift_eval s hj h18 5 (by decide),eval_cE]
    change BitVec.ofNat 64 ((j%2)*2^5)+BitVec.ofNat 64 (0x67000+64*(c/2)+off) = _
    rw [ofNat_add_ofNat]
    congr 1
    ring
  · rfl

theorem padLoad_eval (s : MachineState) {c j : Nat} {pad : Digest} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (hp:PadAt c j pad s) :
    (padLoad c 0).eval s=pad.extractLsb' 0 64 ∧ (padLoad c 8).eval s=pad.extractLsb' 64 64 := by
  unfold PadAt at hp
  unfold padLoad
  by_cases h0:c=0
  · simp only [if_pos h0] at hp ⊢
    subst pad
    exact ⟨rfl,rfl⟩
  · simp only [if_neg h0] at hp ⊢
    change s.getMem ((padAddr c 0).eval s) = _ ∧ s.getMem ((padAddr c 8).eval s) = _
    rw [padAddr_eval s hj h18,padAddr_eval s hj h18,Nat.add_zero]
    exact hp

theorem headerE_eval (s : MachineState) {c j index : Nat}
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (h22:s.getReg .x22=BitVec.ofNat 64 index) :
    (headerE c).eval s = BitVec.ofNat 64 (leafLo7 c index j) := by
  unfold headerE
  rw [eval_bin,eval_bin,eval_sll_reg s h22 27 (by decide),eval_sll_reg s h18 20 (by decide),eval_cE]
  change (BitVec.ofNat 64 (index*2^27)+BitVec.ofNat 64 (j*2^20))+BitVec.ofNat 64 (1537+65536*(c+1)) = _
  rw [ofNat_add_ofNat,ofNat_add_ofNat]
  congr 1
  unfold leafLo7
  ring

end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedNode
open ShrincsGolfCandidate.Legacy ShrincsGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Rv
open ShrincsGolfCandidate.T3M ShrincsGolfCandidate.T3M.Verify
open ShrincsGolfCandidate.T3 (Digest)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def mode (h : Nat) : Nat := if 8≤h then 0 else if 4≤h then 1 else 2
theorem mode_lt (h : Nat) : mode h<3 := by unfold mode;split_ifs <;> omega
theorem mode_one {h : Nat} (hm:mode h=1) : 4≤h ∧ h<8 := by unfold mode at hm;split_ifs at hm <;> omega

def padBase (c h : Nat) : Nat := if c%2=1 then 0x67000+64*(c/2)+16+32*(h/2-2) else FORW+32*c+16
def PadAt (c h : Nat) (pad : Digest) (s : MachineState) : Prop :=
  if mode h=1 ∧ c≠0 then DigAt s (padBase c h) pad else pad=0

theorem loE_eval (s : MachineState) {c index : Nat} (h22:s.getReg .x22=BitVec.ofNat 64 index) :
    (loE c).eval s=BitVec.ofNat 64 (nodeLo7 c index) := by
  unfold loE
  rw[eval_bin,eval_bin,eval_cE,binop_sll _ _ (by decide)]
  change ((s.getReg .x22) <<< 27)+BitVec.ofNat 64 (1537+65536*(c+1))=_
  rw[h22,ofNat_shl,ofNat_add_ofNat]
  congr 1
  unfold nodeLo7
  ring

theorem hdrLo_eval (s : MachineState) {c index h : Nat}
    (h22:s.getReg .x22=BitVec.ofNat 64 index) (h18:s.getReg .x18=BitVec.ofNat 64 h)
    (hc:c<9) (hi:index<2^31) (hh:h<128) :
    (hdrLo c (mode h)).eval s=BitVec.ofNat 64 (nodeLoN c index h) := by
  by_cases h8:8≤h
  · have hm:mode h=0:=by simp only[mode,if_pos h8]
    rw[hdrLo,if_pos hm,nodeLoN,if_pos h8,eval_bin,loE_eval s h22]
    change BitVec.ofNat 64 (nodeLo7 c index)-s.getReg .x18=_
    rw[h18]
    have hlo:1537≤nodeLo7 c index ∧ nodeLo7 c index<2^64:=by unfold nodeLo7;omega
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  · have hm:mode h≠0:=by unfold mode;split_ifs <;> omega
    rw[hdrLo,if_neg hm,nodeLoN,if_neg h8]
    exact loE_eval s h22

theorem hdrHi_eval (s : MachineState) {h : Nat} (h18:s.getReg .x18=BitVec.ofNat 64 h) :
    (hdrHi (mode h)).eval s=BitVec.ofNat 64 (if 8≤h then 0 else h) := by
  by_cases h8:8≤h
  · have hm:mode h=0:=by simp only[mode,if_pos h8]
    rw[hdrHi,if_pos hm,if_pos h8]
    rfl
  · have hm:mode h≠0:=by unfold mode;split_ifs <;> omega
    rw[hdrHi,if_neg hm,if_neg h8]
    exact h18

theorem padShift_eval (s : MachineState) {h : Nat} (h4:4≤h) (h8:h<8)
    (h18:s.getReg .x18=BitVec.ofNat 64 h) : padShift.eval s=BitVec.ofNat 64 (32*(h/2-2)) := by
  unfold padShift
  rw[eval_bin,eval_cE,binop_sll _ _ (by decide),eval_bin,eval_bin,eval_cE,binop_srl _ _ (by decide)]
  change (((s.getReg .x18 >>> 1)+BitVec.ofNat 64 (2^64-2)) <<< 5)=_
  rw[h18,ofNat_shr _ _ (by omega),ofNat_add_ofNat]
  have he:BitVec.ofNat 64 (h/2+(2^64-2))=BitVec.ofNat 64 (h/2-2):=by
    apply BitVec.eq_of_toNat_eq
    simp only[BitVec.toNat_ofNat]
    omega
  change (BitVec.ofNat 64 (h/2+(2^64-2)) <<< 5)=_
  rw[he,ofNat_shl]
  congr 1
  ring

theorem padAddr_eval (s : MachineState) {c h : Nat} (h4:4≤h) (h8:h<8)
    (h18:s.getReg .x18=BitVec.ofNat 64 h) (off : Nat) :
    (padAddr c off).eval s=BitVec.ofNat 64 (padBase c h+off) := by
  unfold padAddr padBase
  split
  · rw[eval_bin,padShift_eval s h4 h8 h18,eval_cE]
    change BitVec.ofNat 64 (32*(h/2-2))+BitVec.ofNat 64 (0x67000+64*(c/2)+16+off)=_
    rw[ofNat_add_ofNat]
    congr 1
    ring
  · rfl

theorem padWord_eval (s : MachineState) {c h : Nat} {pad : Digest}
    (h18:s.getReg .x18=BitVec.ofNat 64 h) (hp:PadAt c h pad s) :
    (padWord c (mode h) 0).eval s=pad.extractLsb' 0 64 ∧
    (padWord c (mode h) 8).eval s=pad.extractLsb' 64 64 := by
  unfold PadAt at hp
  unfold padWord
  split_ifs at hp ⊢ with hm
  · have hh:=mode_one hm.1
    change s.getMem ((padAddr c 0).eval s)=_ ∧ s.getMem ((padAddr c 8).eval s)=_
    rw[padAddr_eval s hh.1 hh.2 h18,padAddr_eval s hh.1 hh.2 h18,Nat.add_zero]
    exact hp
  · subst pad
    exact ⟨rfl,rfl⟩
end ClaudeWCT.W9.Machine.Sign.SharedNode
end
