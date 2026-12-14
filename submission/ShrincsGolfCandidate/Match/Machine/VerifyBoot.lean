import ShrincsGolfCandidate.Match.Machine.DataBoot

section -- VfInit
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffdf0 bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 0xfffdf0#64 := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial state of the verifier: boot stream at `0xfffdf0`, inputs in place, zeros below `RO_R0`. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffdf0#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      BootAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt 0xfffdf0 bootData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 0xfffdf0#64).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2835 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2755 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), boot_data_at.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · unfold RO_R0 at h'
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffdf0 517 _ _ boot_len (by decide) (by omega)

end ShrincsGolfCandidate.S2769.Machine
end -- VfInit

section -- VfBoot
namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem rowRecipeAt : CodeAt verifyImage 0x1000#64 verifyCode :=
  ⟨by decide, by decide, by decide +kernel, List.prefix_rfl⟩

private def rowRecipeBootExitWords : List (BitVec 32) := [0x4f018113#32, 0xd35fe06f#32]
shrincs_block rowRecipeBootExit := symRun {} rowRecipeBootExitWords 0x2c94#64 40

private theorem rowRecipeBootAt : CodeAt verifyImage 0x2b9c#64 MtExpand.fullBootWords := by
  have cut := CodeAt.sub rowRecipeAt 1767 62 (by decide +kernel)
  have words : (verifyCode.drop 1767).take 62 = MtExpand.fullBootWords := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeBootExitAt : CodeAt verifyImage 0x2c94#64 rowRecipeBootExitWords := by
  have cut := CodeAt.sub rowRecipeAt 1829 2 (by decide +kernel)
  have words : (verifyCode.drop 1829).take 2 = rowRecipeBootExitWords := by decide +kernel
  rwa [words] at cut

/-- The relocated boot jumps to unpacking (`13,222` cycles). -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x2b9c#64) (hsp : s.getReg .x2 = 0xfffdf0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 13222 13222 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x1 = s.getReg .x1 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  obtain ⟨u, hboot, upc, u3, u4, uTabs, umem, ureg⟩ := MtExpand.run_boot rowRecipeBootAt s hpc hsp hin
  have hx := symRun_sound rowRecipeBootExit rowRecipeBootExitAt u (upc.trans (by decide)) trivial
  set t := rowRecipeBootExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  refine ⟨t, Steps.of_eq (hboot.trans hx) rfl rfl, rfl, ?_, (tr .x1 (by decide)).trans (ureg .x1 (by decide)),
    uTabs.of_getMem_eq fun a _ => tm a, fun a ha => (tm a).trans (umem a (.inl ha))⟩
  change u.getReg .x3 + 0x4f0#64 = BitVec.ofNat 64 RO_R0
  rw [u3]; decide

end ShrincsGolfCandidate.S2769.Machine.Rodec
end -- VfBoot

