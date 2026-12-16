-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.S54BootKgLz

/-! # Keygen boot image with a generated fold table (`S54BootKg`, link A2)

`bootKgImage oldKg` keeps the A1 keygen code (`kgBootCode` at `0x3338`) and appends
`BootKgLz.kgGen2Code` at `0x36d8`; word 0 jumps there. The data is `BootKgLz.kgData`
(`496 B` at `0xfffe10`): a byte-lane LZ stream for `book 3`, then `FoldGen.kgDesc`. The boot code
decodes the book to `0xfff690`, writes `paddedFoldTable (row91 3)` at `0xfff9f0` and jumps to the
A1 boot code. `kg_boot_run` has the same conclusion as `BootNtt.kg_boot_run` with bounds
`1135000` steps, `1380000` cycles.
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

/-- `sp = 0xfe4b30`, `j 0x13dc`.  No other register is reset: `kg_boot_run` states nothing about them. -/
def kgClean2Code : List (BitVec 32) := [0x00fe5137#32, 0xb3010113#32, 0xd81fd06f#32]

def kgBoot2Code : List (BitVec 32) := nttSynthCode 0xfe4b30 ++ kgClean2Code

theorem kgBoot2Code_length : kgBoot2Code.length = 202 := rfl

shrincs_block kgClean2Block := symRun {} kgClean2Code 0x3654#64 3

def bootKgImage (oldKg : Image) : Image :=
  ⟨(0x6600206f#32 :: oldKg.code.tail) ++ (kgBoot2Code ++ BootKgLz.kgGen2Code), BootKgLz.kgData⟩

theorem data_length : BootKgLz.kgData.length = 496 := BootKgLz.kgData_length

theorem bootKgImage_byteSize {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    (bootKgImage oldKg).byteSize = 10580 := by
  unfold bootKgImage Image.byteSize
  have htail : oldKg.code.tail.length = 2253 := by rw [List.length_tail, hcode]
  have hlen : ((0x6600206f#32 :: oldKg.code.tail) ++ (kgBoot2Code ++ BootKgLz.kgGen2Code)).length = 2521 := by
    rw [List.length_append, List.length_cons, htail, List.length_append, kgBoot2Code_length,
      BootKgLz.kgGen2Code_length]
  rw [hlen, data_length]

theorem bootKgImage_dataBase (oldKg : Image) : dataBase (bootKgImage oldKg) = 0xfffe10 := by
  unfold dataBase
  change 16 * ((MEMORY_BYTES - BootKgLz.kgData.length) / 16) = _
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
    ∃ a k cyc, k ≤ 1135000 ∧ cyc ≤ 1380000 ∧ Steps im s k cyc a ∧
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
  have him_db : dataBase im = 0xfffe10 := bootKgImage_dataBase _
  have him_data : im.data = BootKgLz.kgData := rfl
  have him_bound : dataBase im + im.data.length = MEMORY_BYTES := by
    rw [him_db, him_data, data_length]; rfl
  obtain ⟨hpc0, hsp0, hdata0, hpairs0, hlo0, hhi0⟩ :=
    Survive.Keygen.read_initial sub sk hk himg him_bound (by rw [him_db]; decide)
  rw [him_db] at hsp0 hdata0
  -- entry: jump to the generator at 0x3660
  have hc0 : CodeAt im 0x1000#64 [0x6600206f#32] :=
    ⟨by decide, by decide, by decide, ⟨_, rfl⟩⟩
  have hf0 : fetch im s = some (.base (.JAL .x0 0x2660#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x6600206f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0x2660#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0x3660#64 := by
    dsimp only [s1]; change s.pc + signExtend21 0x2660#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  have hcBoot : CodeAt im 0x3338#64 kgBoot2Code := by
    apply CodeAt.of_append (pre := 0x6600206f#32 :: (Survive.Keygen.program Survive.Keygen.continuation).code.tail)
      (post := BootKgLz.kgGen2Code)
    · rfl
    · rw [List.length_cons, List.length_tail, hold_len]; rfl
    · rw [List.length_cons, List.length_tail, hold_len, kgBoot2Code_length]; decide
  have hcGen : CodeAt im 0x3660#64 BootKgLz.kgGen2Code := by
    apply CodeAt.of_append (pre := (0x6600206f#32 :: (Survive.Keygen.program Survive.Keygen.continuation).code.tail) ++
      kgBoot2Code) (post := [])
    · simp [im, bootKgImage]
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBoot2Code_length]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBoot2Code_length,
        BootKgLz.kgGen2Code_length]; decide
  have hD : DataAt BootKgLz.kgData 0xfffe10 s1 := by
    intro i hi
    rw [hs1_mem]; exact hdata0 i hi
  obtain ⟨g, hrunG, hg_pc, hg_book, hg_tab, hg_lo⟩ := BootKgLz.kg_lz_gen_run hcGen s1 hs1_pc
    (by rw [MachineState.getReg_setPC]; exact hsp0) hD
  -- the A1 NTT synthesizer and cleanup
  have hcNtt' : CodeAt im 0x3338#64 (nttSynthCode 0xfe4b30) := by
    have hsub := CodeAt.sub hcBoot 0 199 (by rw [kgBoot2Code_length]; decide)
    have htake : (kgBoot2Code.drop 0).take 199 = nttSynthCode 0xfe4b30 := rfl
    rw [BitVec.add_zero, htake] at hsub
    exact hsub
  obtain ⟨u, st_n, cyc_n, hst_n, hcyc_n, hrun_n, hu_pc, _, hu_ntt, hu_out⟩ :=
    ntt_synth_run (Or.inl rfl) hcNtt' (by decide) (by decide) hg_pc
  have hcClean : CodeAt im 0x3654#64 kgClean2Code := by
    have hsub := CodeAt.sub hcBoot 199 3 (by rw [kgBoot2Code_length])
    have heqpc : (0x3338#64 : Word) + W (4 * 199) = 0x3654#64 := rfl
    have htake : (kgBoot2Code.drop 199).take 3 = kgClean2Code := rfl
    rw [heqpc, htake] at hsub; exact hsub
  let a := kgClean2Block.res.toState u
  have hrunC : Steps im u 3 3 a :=
    symRun_sound kgClean2Block hcClean u (by rw [hu_pc]; rfl) (by simp [Result.obligs, kgClean2Block.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = W 0xfe4b30 := by
    simp only [a, Result.toState_getReg, kgClean2Block.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u.getMem p := SymState.memEq_of_nil (st := kgClean2Block.res.st) rfl u _
  have hu_mem_hi : ∀ p : Word, 0xfff690 ≤ p.toNat → u.getMem p = g.getMem p := fun p hp =>
    hu_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
  have hu_mem_lo : ∀ p : Word, p.toNat < 0xfe4b30 → u.getMem p = s.getMem p := fun p hp => by
    rw [hu_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hg_lo p (by omega), hs1_mem]
  refine ⟨a, 1 + 12018 + st_n + 3, 1 + 14286 + cyc_n + 3, by omega, by omega,
    ((hrun0.trans hrunG).trans hrun_n).trans hrunC, ha_pc, ha_x2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [ha_mem]; exact hu_ntt i hi
  · intro i hi
    have hb : 0xfff9f0 + 8 * i < 2 ^ 64 := by
      have : (paddedFoldTable (row91 3)).length = 1552 := Survive.Keygen.table_size
      omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega)]
    exact hg_tab i hi
  · intro i hi
    rw [Sr.Packed.Setup.top_bounds.2.2.2] at hi
    have hb : 0xfff690 + 8 * i < 2 ^ 64 := by omega
    rw [ha_mem, hu_mem_hi _ (by rw [bv_ofNat_toNat_of_lt hb]; omega)]
    exact hg_book i (by rw [Sr.Packed.Setup.top_bounds.2.2.2]; omega)
  · intro n hn hne
    rw [ha_mem, hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]; omega)]
    exact hpairs0 n hn hne
  · rw [ha_mem, hu_mem_lo 16 (by decide)]; exact hlo0
  · rw [ha_mem, hu_mem_lo 24 (by decide)]; exact hhi0

end ShrincsGolfCandidate.S2769.Machine.BootKg
