-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.FoldGen

/-! # Keygen boot image with a generated fold table (`S54BootKg`, link A2)

`bootKgImage oldKg` keeps the A1 keygen code (`kgBootCode` at `0x3338`) and appends
`FoldGen.kgGenCode` at `0x36d8`; word 0 jumps there. The data is `book 3 ++ FoldGen.kgDesc`
(`896 B` at `0xfffc80`): the generator moves the book down to `0xfff690`, writes
`paddedFoldTable (row91 3)` at `0xfff9f0` and jumps to the A1 boot code. `kg_boot_run` has the
same conclusion as `BootNtt.kg_boot_run` (bounds `1125000` steps, `1370000` cycles).
Kernel-checked: no kernel-skip option in this file. -/

namespace ShrincsGolfCandidate.S2769.Machine.BootKg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.BootNtt
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def bootKgImage (oldKg : Image) : Image :=
  ⟨(0x6d80206f#32 :: oldKg.code.tail) ++ (kgBootCode ++ FoldGen.kgGenCode),
   Sr.Packed.Setup.book 3 ++ FoldGen.kgDesc⟩

theorem data_length : (Sr.Packed.Setup.book 3 ++ FoldGen.kgDesc).length = 896 := by
  rw [List.length_append, Sr.Packed.Setup.top_bounds.2.2.2, FoldGen.kgDesc_length]

theorem bootKgImage_byteSize {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    (bootKgImage oldKg).byteSize = 11004 := by
  unfold bootKgImage Image.byteSize
  have htail : oldKg.code.tail.length = 2253 := by rw [List.length_tail, hcode]
  have hlen : ((0x6d80206f#32 :: oldKg.code.tail) ++ (kgBootCode ++ FoldGen.kgGenCode)).length = 2527 := by
    rw [List.length_append, List.length_cons, htail, List.length_append, kgBootCode_length,
      FoldGen.kgGenCode_length]
  rw [hlen, data_length]

theorem bootKgImage_dataBase (oldKg : Image) : dataBase (bootKgImage oldKg) = 0xfffc80 := by
  unfold dataBase
  change 16 * ((MEMORY_BYTES - (Sr.Packed.Setup.book 3 ++ FoldGen.kgDesc).length) / 16) = _
  rw [data_length]; rfl

theorem bootKgImage_code_eq {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    ∀ i, 1 ≤ i → i < oldKg.code.length → (bootKgImage oldKg).code[i]? = oldKg.code[i]? := by
  intro i hi1 hlt
  unfold bootKgImage
  rw [List.getElem?_append_left (by simp only [List.length_cons, List.length_tail]; omega)]
  cases i with
  | zero => omega
  | succ k =>
    match oldKg with
    | ⟨[], _⟩ => simp at hcode
    | ⟨_ :: _, _⟩ => rfl

theorem kg_boot_run (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (himg : sub.image .keygen = bootKgImage (Survive.Keygen.program Survive.Keygen.continuation)) :
    let im := bootKgImage (Survive.Keygen.program Survive.Keygen.continuation)
    let s := initialState sub .keygen sk
    ∃ a k cyc, k ≤ 1125000 ∧ cyc ≤ 1370000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 a ∧
      DataAt (Sr.Packed.Setup.book 3) 0xfff690 a ∧
      Survive.Keygen.zeroPairs a ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  intro im s
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hold_len : (Survive.Keygen.program Survive.Keygen.continuation).code.length = 2254 :=
    Survive.Keygen.keygen_extent.1
  have him_db : dataBase im = 0xfffc80 := bootKgImage_dataBase _
  have him_data : im.data = Sr.Packed.Setup.book 3 ++ FoldGen.kgDesc := rfl
  have hblen : (Sr.Packed.Setup.book 3).length = 864 := Sr.Packed.Setup.top_bounds.2.2.2
  have him_bound : dataBase im + im.data.length = MEMORY_BYTES := by
    rw [him_db, him_data, data_length]; rfl
  obtain ⟨hpc0, hsp0, hdata0, hpairs0, hlo0, hhi0⟩ :=
    Survive.Keygen.read_initial sub sk hk himg him_bound (by rw [him_db]; decide)
  rw [him_db] at hsp0 hdata0
  -- entry: jump to the generator at 0x36d8
  have hc0 : CodeAt im 0x1000#64 [0x6d80206f#32] :=
    ⟨by decide, by decide, by decide, ⟨_, rfl⟩⟩
  have hf0 : fetch im s = some (.base (.JAL .x0 0x26d8#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x6d80206f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0x26d8#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0x36d8#64 := by
    dsimp only [s1]; change s.pc + signExtend21 0x26d8#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  have hcBoot : CodeAt im 0x3338#64 kgBootCode := by
    apply CodeAt.of_append (pre := 0x6d80206f#32 :: (Survive.Keygen.program Survive.Keygen.continuation).code.tail)
      (post := FoldGen.kgGenCode)
    · rfl
    · rw [List.length_cons, List.length_tail, hold_len]; rfl
    · rw [List.length_cons, List.length_tail, hold_len, kgBootCode_length]; decide
  have hcGen : CodeAt im 0x36d8#64 FoldGen.kgGenCode := by
    apply CodeAt.of_append (pre := (0x6d80206f#32 :: (Survive.Keygen.program Survive.Keygen.continuation).code.tail) ++
      kgBootCode) (post := [])
    · simp [im, bootKgImage]
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBootCode_length]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBootCode_length,
        FoldGen.kgGenCode_length]; decide
  have hD : DataAt FoldGen.kgDesc 0xffffe0 s1 := by
    have h := FoldGen.dataAt_drop (by rw [← him_data]; exact hdata0) (by rw [hblen])
    rw [hblen] at h
    intro i hi
    rw [hs1_mem]; exact h i hi
  obtain ⟨g, hrunG, hg_pc, hg_book, hg_tab, hg_lo⟩ := FoldGen.kg_gen_run hcGen s1 hs1_pc
    (by rw [MachineState.getReg_setPC]; exact hsp0) hD
  -- the A1 NTT synthesizer and cleanup
  have hcNtt' : CodeAt im 0x3338#64 (nttSynthCode 0xfe4b30) := by
    have hsub := CodeAt.sub hcBoot 0 199 (by rw [kgBootCode_length]; decide)
    have htake : (kgBootCode.drop 0).take 199 = nttSynthCode 0xfe4b30 := rfl
    rw [BitVec.add_zero, htake] at hsub
    exact hsub
  obtain ⟨u, st_n, cyc_n, hst_n, hcyc_n, hrun_n, hu_pc, _, hu_ntt, hu_out⟩ :=
    ntt_synth_run (Or.inl rfl) hcNtt' (by decide) (by decide) hg_pc
  have hcClean : CodeAt im 0x3654#64 kgCleanupCode := by
    have hsub := CodeAt.sub hcBoot 199 33 (by rw [kgBootCode_length])
    have heqpc : (0x3338#64 : Word) + W (4 * 199) = 0x3654#64 := rfl
    have htake : (kgBootCode.drop 199).take 33 = kgCleanupCode := rfl
    rw [heqpc, htake] at hsub; exact hsub
  let a := kgCleanupBlock.res.toState u
  have hrunC : Steps im u 33 33 a :=
    symRun_sound kgCleanupBlock hcClean u (by rw [hu_pc]; rfl) (by simp [Result.obligs, kgCleanupBlock.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = W 0xfe4b30 := by
    simp only [a, Result.toState_getReg, kgCleanupBlock.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u.getMem p := SymState.memEq_of_nil (st := kgCleanupBlock.res.st) rfl u _
  have hu_mem_hi : ∀ p : Word, 0xfff690 ≤ p.toNat → u.getMem p = g.getMem p := fun p hp =>
    hu_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
  have hu_mem_lo : ∀ p : Word, p.toNat < 0xfe4b30 → u.getMem p = s.getMem p := fun p hp => by
    rw [hu_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hg_lo p (by omega), hs1_mem]
  refine ⟨a, 1 + 5934 + st_n + 33, 1 + 8202 + cyc_n + 33, by omega, by omega,
    ((hrun0.trans hrunG).trans hrun_n).trans hrunC, ha_pc, ha_x2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [ha_mem]; exact hu_ntt i hi
  · intro i hi
    have hb : 0xfff9f0 + 8 * i < 2 ^ 64 := by
      have : (paddedFoldTable (row91 3)).length = 1552 := Survive.Keygen.table_size
      omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega)]
    exact hg_tab i hi
  · intro i hi
    rw [hblen] at hi
    have hb : 0xfff690 + 8 * i < 2 ^ 64 := by omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega), hg_book i (by omega), hs1_mem,
      hdata0 i (by rw [him_data, List.length_append, hblen]; omega), him_data,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · intro n hn hne
    rw [ha_mem, hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]; omega)]
    exact hpairs0 n hn hne
  · rw [ha_mem, hu_mem_lo 16 (by decide)]; exact hlo0
  · rw [ha_mem, hu_mem_lo 24 (by decide)]; exact hhi0

end ShrincsGolfCandidate.S2769.Machine.BootKg
