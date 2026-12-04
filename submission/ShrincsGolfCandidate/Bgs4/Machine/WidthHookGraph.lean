import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectHook
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthProject
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
structure Location where
  im : Image
  start : Word
  entry : Word

def loc (j : Location) (off : Nat) : Word := j.start + BitVec.ofNat 64 off
def leafPc (j : Location) (b : Bool) : Word := if b then loc j 616 else loc j 604
def hookHash (j : Location) (b : Bool) : Word := if b then loc j 620 else loc j 608

class Code (j : Location) : Prop where
  code_tag : TestCode j.im (loc j 4) 0 255 0 (loc j 28) (loc j 604)
  code_kind0 : TestCode j.im (loc j 28) 8 15 0 (loc j 172) (loc j 52)
  code_kind1 : TestCode j.im (loc j 52) 8 15 1 (loc j 616) (loc j 76)
  code_kind2 : TestCode j.im (loc j 76) 8 15 2 (loc j 316) (loc j 100)
  code_kind3 : TestCode j.im (loc j 100) 8 15 3 (loc j 412) (loc j 124)
  code_kind5 : TestCode j.im (loc j 124) 8 15 5 (loc j 532) (loc j 148)
  code_kind6 : TestCode j.im (loc j 148) 8 15 6 (loc j 556) (loc j 604)
  code_f_odd : TestCode j.im (loc j 172) 33 1 1 (loc j 196) (loc j 604)
  code_fl0 : TestCode j.im (loc j 196) 12 15 0 (loc j 268) (loc j 220)
  code_fl1 : TestCode j.im (loc j 220) 12 15 1 (loc j 268) (loc j 244)
  code_fl2 : TestCode j.im (loc j 244) 12 15 2 (loc j 292) (loc j 616)
  code_f35 : TestCode j.im (loc j 268) 33 127 35 (loc j 604) (loc j 616)
  code_f65 : TestCode j.im (loc j 292) 33 127 65 (loc j 604) (loc j 616)
  code_h_odd : TestCode j.im (loc j 316) 28 1 1 (loc j 340) (loc j 604)
  code_hl3 : TestCode j.im (loc j 340) 12 15 3 (loc j 364) (loc j 388)
  code_h7 : TestCode j.im (loc j 364) 28 31 7 (loc j 604) (loc j 616)
  code_h9 : TestCode j.im (loc j 388) 28 31 9 (loc j 604) (loc j 616)
  code_g1 : TestCode j.im (loc j 412) 28 31 1 (loc j 484) (loc j 436)
  code_g3 : TestCode j.im (loc j 436) 28 31 3 (loc j 484) (loc j 460)
  code_g6 : TestCode j.im (loc j 460) 28 31 6 (loc j 484) (loc j 508)
  code_godd : TestCode j.im (loc j 484) 33 1 1 (loc j 616) (loc j 604)
  code_geven : TestCode j.im (loc j 508) 33 1 0 (loc j 616) (loc j 604)
  code_bnode : TestCode j.im (loc j 532) 28 1 0 (loc j 616) (loc j 604)
  code_mtop : TestCode j.im (loc j 556) 28 31 5 (loc j 604) (loc j 580)
  code_modd : TestCode j.im (loc j 580) 28 1 1 (loc j 616) (loc j 604)
  jump_in : Op j.im (j.entry) (.jal .x0 (j.start - j.entry))
  check_in : Op j.im (j.start) (.branch .ne .x5 .x0 644)
  zero_w : Op j.im (loc j 604) (.alu .x5 .add (.reg .x0) (.imm 0))
  wide_back : Op j.im (loc j 612) (.jal .x0 ((j.entry+4)-loc j 612))
  zero_n : Op j.im (loc j 616) (.alu .x5 .add (.reg .x0) (.imm 0))
  load_n : Op j.im (loc j 624) (.load .d .x5 .x12 16)
  mask_n : Op j.im (loc j 628) (.alu .x5 .and (.reg .x5) (.imm (~~~1#64)))
  store_n : Op j.im (loc j 632) (.store .d .x12 .x5 16)
  reset_n : Op j.im (loc j 636) (.alu .x5 .add (.reg .x0) (.imm 0))
  back_n : Op j.im (loc j 640) (.jal .x0 ((j.entry+4)-loc j 640))
  hashOp (b : Bool) (s : MachineState) (hs : s.pc = hookHash j b) : fetch j.im s=some (.base .ECALL)

private theorem route_wide (j : Location) [Code j] (s : MachineState) (_ : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 604) (leafPc j (d_wide (s.getMem (s.getReg .x10)))) 0 := route_done j.im s (loc j 604)
private theorem route_narrow (j : Location) [Code j] (s : MachineState) (_ : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 616) (leafPc j (d_narrow (s.getMem (s.getReg .x10)))) 0 := route_done j.im s (loc j 616)
theorem route_modd (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 580) (leafPc j (d_modd (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_modd (j:=j)) _ _ (route_narrow j s ready) (route_wide j s ready)
theorem route_mtop (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 556) (leafPc j (d_mtop (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (Code.code_mtop (j:=j)) _ _ (route_wide j s ready) (route_modd j s ready)
theorem route_bnode (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 532) (leafPc j (d_bnode (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_bnode (j:=j)) _ _ (route_narrow j s ready) (route_wide j s ready)
theorem route_geven (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 508) (leafPc j (d_geven (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_geven (j:=j)) _ _ (route_narrow j s ready) (route_wide j s ready)
theorem route_godd (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 484) (leafPc j (d_godd (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_godd (j:=j)) _ _ (route_narrow j s ready) (route_wide j s ready)
theorem route_g6 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 460) (leafPc j (d_g6 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (Code.code_g6 (j:=j)) _ _ (route_godd j s ready) (route_geven j s ready)
theorem route_g3 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 436) (leafPc j (d_g3 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (Code.code_g3 (j:=j)) _ _ (route_godd j s ready) (route_g6 j s ready)
theorem route_g1 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 412) (leafPc j (d_g1 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (Code.code_g1 (j:=j)) _ _ (route_godd j s ready) (route_g3 j s ready)
theorem route_h9 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 388) (leafPc j (d_h9 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_h9 (j:=j)) _ _ (route_wide j s ready) (route_narrow j s ready)
theorem route_h7 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 364) (leafPc j (d_h7 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_h7 (j:=j)) _ _ (route_wide j s ready) (route_narrow j s ready)
theorem route_hl3 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 340) (leafPc j (d_hl3 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (Code.code_hl3 (j:=j)) _ _ (route_h7 j s ready) (route_h9 j s ready)
theorem route_h_odd (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 316) (leafPc j (d_h_odd (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (Code.code_h_odd (j:=j)) _ _ (route_hl3 j s ready) (route_wide j s ready)
theorem route_f65 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 292) (leafPc j (d_f65 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_f65 (j:=j)) _ _ (route_wide j s ready) (route_narrow j s ready)
theorem route_f35 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 268) (leafPc j (d_f35 (s.getMem (s.getReg .x10)))) 6 :=
  route_next (top := leafPc j) ready (Code.code_f35 (j:=j)) _ _ (route_wide j s ready) (route_narrow j s ready)
theorem route_fl2 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 244) (leafPc j (d_fl2 (s.getMem (s.getReg .x10)))) 12 :=
  route_next (top := leafPc j) ready (Code.code_fl2 (j:=j)) _ _ (route_f65 j s ready) (route_narrow j s ready)
theorem route_fl1 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 220) (leafPc j (d_fl1 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (Code.code_fl1 (j:=j)) _ _ (route_f35 j s ready) (route_fl2 j s ready)
theorem route_fl0 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 196) (leafPc j (d_fl0 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (Code.code_fl0 (j:=j)) _ _ (route_f35 j s ready) (route_fl1 j s ready)
theorem route_f_odd (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 172) (leafPc j (d_f_odd (s.getMem (s.getReg .x10)))) 30 :=
  route_next (top := leafPc j) ready (Code.code_f_odd (j:=j)) _ _ (route_fl0 j s ready) (route_wide j s ready)
theorem route_kind6 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 148) (leafPc j (d_kind6 (s.getMem (s.getReg .x10)))) 18 :=
  route_next (top := leafPc j) ready (Code.code_kind6 (j:=j)) _ _ (route_mtop j s ready) (route_wide j s ready)
theorem route_kind5 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 124) (leafPc j (d_kind5 (s.getMem (s.getReg .x10)))) 24 :=
  route_next (top := leafPc j) ready (Code.code_kind5 (j:=j)) _ _ (route_bnode j s ready) (route_kind6 j s ready)
theorem route_kind3 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 100) (leafPc j (d_kind3 (s.getMem (s.getReg .x10)))) 30 :=
  route_next (top := leafPc j) ready (Code.code_kind3 (j:=j)) _ _ (route_g1 j s ready) (route_kind5 j s ready)
theorem route_kind2 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 76) (leafPc j (d_kind2 (s.getMem (s.getReg .x10)))) 36 :=
  route_next (top := leafPc j) ready (Code.code_kind2 (j:=j)) _ _ (route_h_odd j s ready) (route_kind3 j s ready)
theorem route_kind1 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 52) (leafPc j (d_kind1 (s.getMem (s.getReg .x10)))) 42 :=
  route_next (top := leafPc j) ready (Code.code_kind1 (j:=j)) _ _ (route_narrow j s ready) (route_kind2 j s ready)
theorem route_kind0 (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 28) (leafPc j (d_kind0 (s.getMem (s.getReg .x10)))) 48 :=
  route_next (top := leafPc j) ready (Code.code_kind0 (j:=j)) _ _ (route_f_odd j s ready) (route_kind1 j s ready)
theorem route_tag (j : Location) [Code j] (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) :
    Route j.im s (loc j 4) (leafPc j (d_tag (s.getMem (s.getReg .x10)))) 54 :=
  route_next (top := leafPc j) ready (Code.code_tag (j:=j)) _ _ (route_kind0 j s ready) (route_wide j s ready)
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
