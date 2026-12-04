import ShrincsGolfCandidate.Bgs4.Machine.WidthHookGraph
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthProject
set_option maxRecDepth 45000
set_option maxHeartbeats 2000000
def verifyLocation (k : Fin 6) : Location := ⟨WidthImages.verifyImage,
  BitVec.ofNat 64 (11404+648*k.val), ([0x11ac,0x12fc,0x13d0,0x1b3c,0x1c8c,0x1d54] : List Word).getD k.val 0⟩

private theorem verify_code_tag (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 4) 0 255 0 (loc (verifyLocation k) 28) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind0 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 28) 8 15 0 (loc (verifyLocation k) 172) (loc (verifyLocation k) 52) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind1 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 52) 8 15 1 (loc (verifyLocation k) 616) (loc (verifyLocation k) 76) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind2 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 76) 8 15 2 (loc (verifyLocation k) 316) (loc (verifyLocation k) 100) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind3 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 100) 8 15 3 (loc (verifyLocation k) 412) (loc (verifyLocation k) 124) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind5 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 124) 8 15 5 (loc (verifyLocation k) 532) (loc (verifyLocation k) 148) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_kind6 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 148) 8 15 6 (loc (verifyLocation k) 556) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_f_odd (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 172) 33 1 1 (loc (verifyLocation k) 196) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_fl0 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 196) 12 15 0 (loc (verifyLocation k) 268) (loc (verifyLocation k) 220) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_fl1 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 220) 12 15 1 (loc (verifyLocation k) 268) (loc (verifyLocation k) 244) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_fl2 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 244) 12 15 2 (loc (verifyLocation k) 292) (loc (verifyLocation k) 616) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_f35 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 268) 33 127 35 (loc (verifyLocation k) 604) (loc (verifyLocation k) 616) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_f65 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 292) 33 127 65 (loc (verifyLocation k) 604) (loc (verifyLocation k) 616) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_h_odd (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 316) 28 1 1 (loc (verifyLocation k) 340) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_hl3 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 340) 12 15 3 (loc (verifyLocation k) 364) (loc (verifyLocation k) 388) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_h7 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 364) 28 31 7 (loc (verifyLocation k) 604) (loc (verifyLocation k) 616) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_h9 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 388) 28 31 9 (loc (verifyLocation k) 604) (loc (verifyLocation k) 616) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_g1 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 412) 28 31 1 (loc (verifyLocation k) 484) (loc (verifyLocation k) 436) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_g3 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 436) 28 31 3 (loc (verifyLocation k) 484) (loc (verifyLocation k) 460) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_g6 (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 460) 28 31 6 (loc (verifyLocation k) 484) (loc (verifyLocation k) 508) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_godd (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 484) 33 1 1 (loc (verifyLocation k) 616) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_geven (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 508) 33 1 0 (loc (verifyLocation k) 616) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_bnode (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 532) 28 1 0 (loc (verifyLocation k) 616) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_mtop (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 556) 28 31 5 (loc (verifyLocation k) 604) (loc (verifyLocation k) 580) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_code_modd (k : Fin 6) : TestCode (verifyLocation k).im (loc (verifyLocation k) 580) 28 1 1 (loc (verifyLocation k) 616) (loc (verifyLocation k) 604) := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem verify_jump_in (k : Fin 6) : Op (verifyLocation k).im ((verifyLocation k).entry) (.jal .x0 ((verifyLocation k).start - (verifyLocation k).entry)) := by
  fin_cases k <;> exact rfl
private theorem verify_check_in (k : Fin 6) : Op (verifyLocation k).im ((verifyLocation k).start) (.branch .ne .x5 .x0 644) := by
  fin_cases k <;> exact rfl
private theorem verify_zero_w (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 604) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem verify_wide_back (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 612) (.jal .x0 (((verifyLocation k).entry+4)-loc (verifyLocation k) 612)) := by
  fin_cases k <;> exact rfl
private theorem verify_zero_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 616) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem verify_load_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 624) (.load .d .x5 .x12 16) := by
  fin_cases k <;> exact rfl
private theorem verify_mask_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 628) (.alu .x5 .and (.reg .x5) (.imm (~~~1#64))) := by
  fin_cases k <;> exact rfl
private theorem verify_store_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 632) (.store .d .x12 .x5 16) := by
  fin_cases k <;> exact rfl
private theorem verify_reset_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 636) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem verify_back_n (k : Fin 6) : Op (verifyLocation k).im (loc (verifyLocation k) 640) (.jal .x0 (((verifyLocation k).entry+4)-loc (verifyLocation k) 640)) := by
  fin_cases k <;> exact rfl
instance verifyCode (k : Fin 6) : Code (verifyLocation k) where
  code_tag := verify_code_tag k
  code_kind0 := verify_code_kind0 k
  code_kind1 := verify_code_kind1 k
  code_kind2 := verify_code_kind2 k
  code_kind3 := verify_code_kind3 k
  code_kind5 := verify_code_kind5 k
  code_kind6 := verify_code_kind6 k
  code_f_odd := verify_code_f_odd k
  code_fl0 := verify_code_fl0 k
  code_fl1 := verify_code_fl1 k
  code_fl2 := verify_code_fl2 k
  code_f35 := verify_code_f35 k
  code_f65 := verify_code_f65 k
  code_h_odd := verify_code_h_odd k
  code_hl3 := verify_code_hl3 k
  code_h7 := verify_code_h7 k
  code_h9 := verify_code_h9 k
  code_g1 := verify_code_g1 k
  code_g3 := verify_code_g3 k
  code_g6 := verify_code_g6 k
  code_godd := verify_code_godd k
  code_geven := verify_code_geven k
  code_bnode := verify_code_bnode k
  code_mtop := verify_code_mtop k
  code_modd := verify_code_modd k
  jump_in := verify_jump_in k
  check_in := verify_check_in k
  zero_w := verify_zero_w k
  wide_back := verify_wide_back k
  zero_n := verify_zero_n k
  load_n := verify_load_n k
  mask_n := verify_mask_n k
  store_n := verify_store_n k
  reset_n := verify_reset_n k
  back_n := verify_back_n k
  hashOp b s hs := by
    unfold fetch;rw [hs]; fin_cases k <;> cases b <;> rfl
#print axioms verifyCode
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
