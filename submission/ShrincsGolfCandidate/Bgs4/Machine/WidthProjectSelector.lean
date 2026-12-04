import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectGraph
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectField
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base Wire
private theorem field_tag_0 (x : Word) : testValue x 0 255 0=0 ↔ x.toNat / 1 % 256=0 :=
  field_value x _ _ _ 0 8 0 rfl rfl rfl
private theorem field_kind_0 (x : Word) : testValue x 8 15 0=0 ↔ x.toNat / 256 % 16=0 :=
  field_value x _ _ _ 8 4 0 rfl rfl rfl
private theorem field_kind_1 (x : Word) : testValue x 8 15 1=0 ↔ x.toNat / 256 % 16=1 :=
  field_value x _ _ _ 8 4 1 rfl rfl rfl
private theorem field_kind_2 (x : Word) : testValue x 8 15 2=0 ↔ x.toNat / 256 % 16=2 :=
  field_value x _ _ _ 8 4 2 rfl rfl rfl
private theorem field_kind_3 (x : Word) : testValue x 8 15 3=0 ↔ x.toNat / 256 % 16=3 :=
  field_value x _ _ _ 8 4 3 rfl rfl rfl
private theorem field_kind_5 (x : Word) : testValue x 8 15 5=0 ↔ x.toNat / 256 % 16=5 :=
  field_value x _ _ _ 8 4 5 rfl rfl rfl
private theorem field_kind_6 (x : Word) : testValue x 8 15 6=0 ↔ x.toNat / 256 % 16=6 :=
  field_value x _ _ _ 8 4 6 rfl rfl rfl
private theorem field_stepOdd_1 (x : Word) : testValue x 33 1 1=0 ↔ x.toNat / 8589934592 % 2=1 :=
  field_value x _ _ _ 33 1 1 rfl rfl rfl
private theorem field_layer_0 (x : Word) : testValue x 12 15 0=0 ↔ x.toNat / 4096 % 16=0 :=
  field_value x _ _ _ 12 4 0 rfl rfl rfl
private theorem field_layer_1 (x : Word) : testValue x 12 15 1=0 ↔ x.toNat / 4096 % 16=1 :=
  field_value x _ _ _ 12 4 1 rfl rfl rfl
private theorem field_layer_2 (x : Word) : testValue x 12 15 2=0 ↔ x.toNat / 4096 % 16=2 :=
  field_value x _ _ _ 12 4 2 rfl rfl rfl
private theorem field_step_35 (x : Word) : testValue x 33 127 35=0 ↔ x.toNat / 8589934592 % 128=35 :=
  field_value x _ _ _ 33 7 35 rfl rfl rfl
private theorem field_step_65 (x : Word) : testValue x 33 127 65=0 ↔ x.toNat / 8589934592 % 128=65 :=
  field_value x _ _ _ 33 7 65 rfl rfl rfl
private theorem field_depthOdd_1 (x : Word) : testValue x 28 1 1=0 ↔ x.toNat / 268435456 % 2=1 :=
  field_value x _ _ _ 28 1 1 rfl rfl rfl
private theorem field_layer_3 (x : Word) : testValue x 12 15 3=0 ↔ x.toNat / 4096 % 16=3 :=
  field_value x _ _ _ 12 4 3 rfl rfl rfl
private theorem field_depth_7 (x : Word) : testValue x 28 31 7=0 ↔ x.toNat / 268435456 % 32=7 :=
  field_value x _ _ _ 28 5 7 rfl rfl rfl
private theorem field_depth_9 (x : Word) : testValue x 28 31 9=0 ↔ x.toNat / 268435456 % 32=9 :=
  field_value x _ _ _ 28 5 9 rfl rfl rfl
private theorem field_depth_1 (x : Word) : testValue x 28 31 1=0 ↔ x.toNat / 268435456 % 32=1 :=
  field_value x _ _ _ 28 5 1 rfl rfl rfl
private theorem field_depth_3 (x : Word) : testValue x 28 31 3=0 ↔ x.toNat / 268435456 % 32=3 :=
  field_value x _ _ _ 28 5 3 rfl rfl rfl
private theorem field_depth_6 (x : Word) : testValue x 28 31 6=0 ↔ x.toNat / 268435456 % 32=6 :=
  field_value x _ _ _ 28 5 6 rfl rfl rfl
private theorem field_stepOdd_0 (x : Word) : testValue x 33 1 0=0 ↔ x.toNat / 8589934592 % 2=0 :=
  field_value x _ _ _ 33 1 0 rfl rfl rfl
private theorem field_depthOdd_0 (x : Word) : testValue x 28 1 0=0 ↔ x.toNat / 268435456 % 2=0 :=
  field_value x _ _ _ 28 1 0 rfl rfl rfl
private theorem field_depth_5 (x : Word) : testValue x 28 31 5=0 ↔ x.toNat / 268435456 % 32=5 :=
  field_value x _ _ _ 28 5 5 rfl rfl rfl
private theorem guard_bit (d : Nat) (hd : d<32) :
    (74/2^d)%2=if d=1 ∨ d=3 ∨ d=6 then 1 else 0 := by interval_cases d <;> decide
set_option maxHeartbeats 2500000 in
theorem d_tag_spec (x : Word) : d_tag x=true ↔
    x.toNat%256=0 ∧ WidthNativeHeader.branches (x.toNat/256%16) (x.toNat/4096%16)
      (x.toNat/2^28%32) (x.toNat/2^33%128) := by
  simp only [d_tag,d_kind0,d_kind1,d_kind2,d_kind3,d_kind5,d_kind6,d_f_odd,d_fl0,d_fl1,d_fl2,d_f35,d_f65,d_h_odd,d_hl3,d_h7,d_h9,d_g1,d_g3,d_g6,d_godd,d_geven,d_bnode,d_mtop,d_modd,d_narrow,d_wide,field_tag_0,field_kind_0,field_kind_1,field_kind_2,field_kind_3,field_kind_5,field_kind_6,field_stepOdd_1,field_layer_0,field_layer_1,field_layer_2,field_step_35,field_step_65,field_depthOdd_1,field_layer_3,field_depth_7,field_depth_9,field_depth_1,field_depth_3,field_depth_6,field_stepOdd_0,field_depthOdd_0,field_depth_5,Nat.div_one]
  generalize x.toNat = w
  generalize e: w/256%16=k
  generalize l: w/4096%16=j
  generalize d: w/268435456%32=dep
  generalize a: w/8589934592%128=ecc
  have ek : k<16 := e ▸ Nat.mod_lt _ (by decide)
  have ed : dep<32 := d ▸ Nat.mod_lt _ (by decide)
  have de : w/268435456%2=dep%2 := by omega
  have ee : w/8589934592%2=ecc%2 := by omega
  have pk : w/2^28%32=dep := d
  have pe : w/2^33%128=ecc := a
  rw [de,ee]
  have g := guard_bit dep ed
  by_cases htag : w%256=0
  · simp only [htag,if_true,true_and]
    clear e l d a de ee pk pe htag x w
    interval_cases k <;> norm_num [WidthNativeHeader.branches,g] <;>
      split_ifs <;> simp_all <;> omega
  · simp [htag]
theorem classified (s : MachineState) (hv : hashArgumentsValid s=true) :
    d_tag (s.getMem (s.getReg .x10))=true ↔ cut (hashInput s) := by
  obtain ⟨hd,ht,_,_⟩ := hdr_facts s hv
  rw [d_tag_spec,cut,WidthNativeHeader.test,hd,ht];rfl
#print axioms classified
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
