import ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
import ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon

/-!
# `M167_2832` Packed-RODATA Initial State & Subroutine Unpacker (`GolfInitMem.lean`)

Provides generic initial-memory lemmas for any submission using `m167Layout` and
`rodataPack` (`Riscv.dataBase = PACK_DATA_BASE = 0xfffeb0`):
- `verify_pack_init_mem`: establishes `pc = 0x1000`, `sp = PACK_DATA_BASE`, `PackLoadedAt`,
  `raw`, `pk`, `msg`, `getMem 0x1038 = 0`, `getMem 0x1350 = 0`, and zeroed `[0x10000, 0x40000)`.
- `sign_pack_init_mem`: establishes `pc = 0x1000`, `sp = PACK_DATA_BASE`, `a0 = 0`,
  `PackLoadedAt`, `SkPrfInMem`, `SkSeedInMem`, `MsgInMem`, and zeroed `[0x50, RODATA_LO)`.
- `CODE_rodata_unpack_sub`: 25-instruction (`100 B`) callable `CODE_rodata_unpack ++ [ret]`
  with exact specification `rodataUnpackSub_spec` (`4,685` steps / `4,685` cycles).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Shared `SkPrfInMem` and `writeBytesAsWords` Helpers -/

def SkPrfInMem (s : MachineState) (skPrf : BitVec 128) : Prop :=
  s.getMem 0x0#64 = skPrf.extractLsb' 0 64 ∧
  s.getMem 0x8#64 = skPrf.extractLsb' 64 64

theorem skPrfInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {skPrf : BitVec 128}
    (h : SkPrfInMem s skPrf) (hm : MemEqOutside rs s t) (hdisj : ∀ r ∈ rs, 0x10 ≤ r.1) :
    SkPrfInMem t skPrf :=
  ⟨(hm 0x0#64 (fun r hr => Or.inl (by have := hdisj r hr; simp; omega))).trans h.1,
   (hm 0x8#64 (fun r hr => Or.inl (by have := hdisj r hr; simp; omega))).trans h.2⟩

private theorem pc_writeBytesAsWords_local (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

private theorem getReg_writeBytesAsWords_local (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem dataBase_rodataPack (code : List (BitVec 32)) :
    Riscv.dataBase ⟨code, rodataPack⟩ = PACK_DATA_BASE.toNat := by
  unfold Riscv.dataBase
  rw [rodataPack_length]
  decide

/-! ### 2. Callable 25-Insn RODATA Unpacker (`CODE_rodata_unpack ++ [ret]`) -/

def CODE_rodata_unpack_sub : List (BitVec 32) :=
  CODE_rodata_unpack ++ [0x00008067#32]

theorem CODE_rodata_unpack_sub_length : CODE_rodata_unpack_sub.length = 25 := by decide

theorem rodataUnpackSub_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rodata_unpack_sub)
    (s : MachineState)
    (hpc : s.pc = base)
    (hsp : s.getReg .x2 = PACK_DATA_BASE)
    (hpack : PackLoadedAt s) :
    ∃ t : MachineState,
      Steps image s (UNPACK_STEPS + 1) (UNPACK_CYCLES + 1) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = DATA_BASE ∧
      RodataAt t ∧
      RegsPreserved unpackClob s t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  have hcodeU : CodeAt image base CODE_rodata_unpack := by
    have h := CodeAt.sub hcode 0 24 (by decide)
    have htake : (CODE_rodata_unpack_sub.drop 0).take 24 = CODE_rodata_unpack := by decide
    simpa only [htake, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] using h
  obtain ⟨u, hstU, hu_pc, hu_sp, hu_ro, hu_reg, hu_mem⟩ :=
    rodataUnpack_spec hcodeU s hpc hsp hpack
  have hret_elem : CODE_rodata_unpack_sub[24]? = some 0x00008067#32 := by decide
  have hstRet := Steps.of_ret hcode 24 hret_elem u (by simpa [CODE_rodata_unpack_length] using hu_pc)
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64) with ht
  have hu_ra : u.getReg .x1 = s.getReg .x1 := hu_reg .x1 (by decide)
  refine ⟨t, hstU.trans hstRet, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht, MachineState.setPC, hu_ra]
  · simp only [ht, MachineState.getReg_setPC, hu_sp]
  · intro i hi
    have hgm : ∀ a, t.getMem a = u.getMem a := fun _ => by simp [ht, MachineState.getMem_setPC]
    unfold MachineState.getByte; rw [hgm]; exact hu_ro i hi
  · intro r hr
    simp only [ht, MachineState.getReg_setPC]
    exact hu_reg r hr
  · intro a ha
    simp only [ht, MachineState.getMem_setPC]
    exact hu_mem a ha

/-! ### 3. Verify Initial Memory (`rodataPack`) -/

theorem verify_pack_init_mem (sub : Submission)
    (hsizes : sub.sizes = m167Sizes)
    (hlay : sub.layout = m167Layout)
    (hdata : (sub.image .verify).data = rodataPack)
    (msg : Message) (pk : PublicKey) (raw : Sig) :
    let inp : Input sub.sizes .verify := hsizes ▸ (msg, pk, raw)
    let s0 := initialState sub .verify inp
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = PACK_DATA_BASE ∧
    PackLoadedAt s0 ∧
    readBuffer s0 80 S_BYTES = raw ∧
    s0.getMem 0x20#64 = pk.extractLsb' 0 64 ∧
    s0.getMem 0x28#64 = pk.extractLsb' 64 64 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 ∧
    s0.getMem 0xb58#64 = 0#64 ∧
    s0.getMem 0x1038#64 = 0#64 ∧
    s0.getMem 0x1350#64 = 0#64 ∧
    (∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s0.getMem a = 0#64) := by
  cases sub with
  | mk sizes layout image =>
    dsimp only at hsizes hlay hdata
    subst hsizes; subst hlay
    dsimp only
    set s0 := initialState ⟨m167Sizes, m167Layout, image⟩ .verify (msg, pk, raw) with hs0
    have hdb : BitVec.ofNat 64 (Riscv.dataBase (image .verify)) = PACK_DATA_BASE := by
      unfold Riscv.dataBase; rw [hdata, rodataPack_length]; decide
    have hfold : s0 = ((((Riscv.initialMachine.writeBytesAsWords PACK_DATA_BASE rodataPack).writeBytesAsWords
        48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
        80#64 (bytes raw)).setReg .x2 PACK_DATA_BASE := by
      unfold s0 initialState
      simp only [hdb, hdata, inputBuffers, m167Layout, List.foldl]
    set sA := Riscv.initialMachine.writeBytesAsWords PACK_DATA_BASE rodataPack
    set sB := sA.writeBytesAsWords 48#64 (bytes msg)
    set sC := sB.writeBytesAsWords 32#64 (bytes pk)
    set sD := sC.writeBytesAsWords 80#64 (bytes raw)
    have hs0_eq : s0 = sD.setReg .x2 PACK_DATA_BASE := hfold
    have hpc0 : s0.pc = 0x1000#64 := by
      rw [hs0_eq]; change sD.pc = 0x1000#64
      simp only [sD, sC, sB, sA, pc_writeBytesAsWords_local]; rfl
    have hpkL : PackLoadedAt s0 := by
      rw [hs0_eq]
      have h1 : PackLoadedAt sA := PackLoadedAt.of_writeBytesAsWords
      have h2 : PackLoadedAt sB := h1.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes, RODATA_LO])
      have h3 : PackLoadedAt sC := h2.writeBytesAsWords_below 32#64 (bytes pk) (by simp [bytes, RODATA_LO])
      have h4 : PackLoadedAt sD := h3.writeBytesAsWords_below 80#64 (bytes raw) (by simp [bytes, RODATA_LO, S_BYTES])
      exact h4.setReg .x2 PACK_DATA_BASE
    have hraw0 : readBuffer s0 80 S_BYTES = raw := by
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      rw [readBuffer_getLsbD s0 80 S_BYTES bit hbit]
      have hbyte : s0.getByte (BitVec.ofNat 64 (80 + bit / 8)) = raw.extractLsb' (8 * (bit / 8)) 8 := by
        rw [hs0_eq]; change sD.getByte (BitVec.ofNat 64 (80 + bit / 8)) = _
        have := getByte_writeBytesAsWords_bytes sC 80#64 raw (by decide) (by decide) (bit / 8)
          (by unfold S_BYTES at hbit ⊢; omega)
        simpa only [show (80#64 : Word) + BitVec.ofNat 64 (bit / 8) = BitVec.ofNat 64 (80 + bit / 8) by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold S_BYTES at hbit; omega] using this
      rw [hbyte, BitVec.getLsbD_extractLsb']
      simp only [show bit % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (bit / 8) + bit % 8 = bit by omega]
    have hmemCD : ∀ a : Word, a.toNat < 80 → s0.getMem a = sC.getMem a := fun a ha => by
      rw [hs0_eq]; change sD.getMem a = sC.getMem a
      exact getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a fun k hk heq => by
        have := congrArg BitVec.toNat heq
        simp only [bytes, List.length_map, List.length_range, S_BYTES] at hk
        rw [BitVec.toNat_add, show (80#64 : Word).toNat = 80 from rfl,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
        omega
    have hmemBC : ∀ a : Word, 48 ≤ a.toNat → a.toNat < 80 → sC.getMem a = sB.getMem a := fun a h1 h2 =>
      getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a fun k hk heq => by
        have := congrArg BitVec.toNat heq
        simp only [bytes, List.length_map, List.length_range] at hk
        rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
        omega
    have hpk_b : ∀ i < 16, sC.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
      fun i hi => getByte_writeBytesAsWords_bytes sB 32#64 pk (by decide) (by decide) i hi
    have hmsg_b : ∀ i < 32, sB.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
      fun i hi => getByte_writeBytesAsWords_bytes sA 48#64 msg (by decide) (by decide) i hi
    have hzeroRange : ∀ a : Word, 0xb58 ≤ a.toNat → a.toNat < RODATA_LO → s0.getMem a = 0#64 := fun a h1 h2 => by
      rw [hs0_eq]; change sD.getMem a = 0#64
      rw [getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a (fun k hk heq => by
        have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range, S_BYTES] at hk
        rw [BitVec.toNat_add, show (80#64 : Word).toNat = 80 from rfl,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
      rw [getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a (fun k hk heq => by
        have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range] at hk
        rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
      rw [getMem_writeBytesAsWords_ne sA 48#64 (bytes msg) a (fun k hk heq => by
        have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range] at hk
        rw [BitVec.toNat_add, show (48#64 : Word).toNat = 48 from rfl,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
      rw [getMem_writeBytesAsWords_ne Riscv.initialMachine PACK_DATA_BASE rodataPack a (fun k hk heq => by
        have := congrArg BitVec.toNat heq; rw [rodataPack_length] at hk
        rw [BitVec.toNat_add, PACK_DATA_BASE_toNat,
          bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)] at this
        dsimp only [RODATA_LO, PACK_OFFSET] at h2 this ⊢
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega)]
      rfl
    refine ⟨hpc0, by rw [hs0_eq]; exact MachineState.getReg_setReg_eq (by decide), hpkL, hraw0,
      ?_, ?_, ?_, ?_, ?_, ?_,
      hzeroRange 0xb58#64 (by decide) (by decide),
      hzeroRange 0x1038#64 (by decide) (by decide),
      hzeroRange 0x1350#64 (by decide) (by decide),
      fun a h1 h2 => hzeroRange a (by omega) (by unfold RODATA_LO; omega)⟩
    · rw [hmemCD 0x20#64 (by decide)]
      simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 0 (by decide)
    · rw [hmemCD 0x28#64 (by decide)]
      simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 1 (by decide)
    · rw [hmemCD 0x30#64 (by decide), hmemBC 0x30#64 (by decide) (by decide)]
      simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide)
    · rw [hmemCD 0x38#64 (by decide), hmemBC 0x38#64 (by decide) (by decide)]
      simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide)
    · rw [hmemCD 0x40#64 (by decide), hmemBC 0x40#64 (by decide) (by decide)]
      simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide)
    · rw [hmemCD 0x48#64 (by decide), hmemBC 0x48#64 (by decide) (by decide)]
      simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide)

/-! ### 4. Sign Initial Memory (`rodataPack`) -/

theorem sign_pack_init_mem (sub : Submission)
    (hsizes : sub.sizes = m167Sizes)
    (hlay : sub.layout = m167Layout)
    (hdata : (sub.image .sign).data = rodataPack)
    (sk : SecretKey) (msg : Message) :
    let inp : Input sub.sizes .sign := hsizes ▸ (sk, msg)
    let s0 := initialState sub .sign inp
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = PACK_DATA_BASE ∧
    s0.getReg .x10 = 0#64 ∧
    PackLoadedAt s0 ∧
    SkPrfInMem s0 (skPrfOf sk) ∧
    SkSeedInMem s0 (skSeedOf sk) ∧
    MsgInMem s0 msg ∧
    (∀ a : Word, 0x50 ≤ a.toNat → a.toNat < RODATA_LO → s0.getMem a = 0#64) := by
  cases sub with
  | mk sizes layout image =>
    dsimp only at hsizes hlay hdata
    subst hsizes; subst hlay
    dsimp only
    set s0 := initialState ⟨m167Sizes, m167Layout, image⟩ .sign (sk, msg) with hs0
    have hdb : BitVec.ofNat 64 (Riscv.dataBase (image .sign)) = PACK_DATA_BASE := by
      unfold Riscv.dataBase; rw [hdata, rodataPack_length]; decide
    have hfold : s0 = (((Riscv.initialMachine.writeBytesAsWords PACK_DATA_BASE rodataPack).writeBytesAsWords
        0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 PACK_DATA_BASE := by
      unfold s0 initialState
      simp only [hdb, hdata, inputBuffers, m167Layout, List.foldl]
    set sA := Riscv.initialMachine.writeBytesAsWords PACK_DATA_BASE rodataPack
    set sB := sA.writeBytesAsWords 0#64 (bytes sk)
    set sC := sB.writeBytesAsWords 48#64 (bytes msg)
    have hs0_eq : s0 = sC.setReg .x2 PACK_DATA_BASE := hfold
    have hpc0 : s0.pc = 0x1000#64 := by
      rw [hs0_eq]; change sC.pc = 0x1000#64
      simp only [sC, sB, sA, pc_writeBytesAsWords_local]; rfl
    have ha0 : s0.getReg .x10 = 0#64 := by
      rw [hs0_eq, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [sC, sB, sA, getReg_writeBytesAsWords_local]; rfl
    have hpkL : PackLoadedAt s0 := by
      rw [hs0_eq]
      have h1 : PackLoadedAt sA := PackLoadedAt.of_writeBytesAsWords
      have h2 : PackLoadedAt sB := h1.writeBytesAsWords_below 0#64 (bytes sk) (by simp [bytes, RODATA_LO])
      have h3 : PackLoadedAt sC := h2.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes, RODATA_LO])
      exact h3.setReg .x2 PACK_DATA_BASE
    have hsk_b : ∀ i < 32, s0.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := fun i hi => by
      rw [hs0_eq]; unfold MachineState.getByte; rw [MachineState.getMem_setReg]
      rw [getMem_writeBytesAsWords_ne sB 48#64 (bytes msg) _ (fun k hk heq => by
        have hml : (bytes msg).length = 32 := by simp [bytes]
        rw [hml] at hk
        have h1 := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_add] at h1
        simp only [BitVec.toNat_ofNat] at h1; omega)]
      exact getByte_writeBytesAsWords_bytes sA 0#64 sk (by decide) (by decide) i hi
    have hskPrf : SkPrfInMem s0 (skPrfOf sk) := by
      have hw0 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hsk_b 0 (by decide)
      have hw1 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hsk_b 1 (by decide)
      rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x0#64 from by decide] at hw0
      rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x8#64 from by decide] at hw1
      refine ⟨hw0.trans ?_, hw1.trans ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]
    have hskSeed : SkSeedInMem s0 (skSeedOf sk) := by
      have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hsk_b 2 (by decide)
      have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hsk_b 3 (by decide)
      rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 from by decide] at hw2
      rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 from by decide] at hw3
      refine ⟨hw2.trans ?_, hw3.trans ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
    have hmsg : MsgInMem s0 msg := by
      have hb : ∀ i < 32, s0.getByte (0x30#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 := fun i hi => by
        rw [hs0_eq]; unfold MachineState.getByte; rw [MachineState.getMem_setReg]
        exact getByte_writeBytesAsWords_bytes sB 48#64 msg (by decide) (by decide) i hi
      have hw0 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 0 (by decide)
      have hw1 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 1 (by decide)
      have hw2 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 2 (by decide)
      have hw3 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 3 (by decide)
      rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x30#64 from by decide] at hw0
      rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x38#64 from by decide] at hw1
      rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x40#64 from by decide] at hw2
      rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x48#64 from by decide] at hw3
      exact ⟨hw0, hw1, hw2, hw3⟩
    have hzero : ∀ a : Word, 0x50 ≤ a.toNat → a.toNat < RODATA_LO → s0.getMem a = 0#64 := fun a hlo hhi => by
      rw [hs0_eq, MachineState.getMem_setReg]
      have hskL : (bytes sk).length = 32 := by simp [bytes]
      have hmsgL : (bytes msg).length = 32 := by simp [bytes]
      rw [getMem_writeBytesAsWords_ne sB 48#64 (bytes msg) a (fun k hk heq => by
          rw [hmsgL] at hk; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega),
        getMem_writeBytesAsWords_ne sA 0#64 (bytes sk) a (fun k hk heq => by
          rw [hskL] at hk; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega),
        getMem_writeBytesAsWords_ne Riscv.initialMachine PACK_DATA_BASE rodataPack a (fun k hk heq => by
          rw [rodataPack_length] at hk; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, PACK_DATA_BASE_toNat,
            bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)] at h1
          dsimp only [RODATA_LO, PACK_OFFSET] at hhi h1 ⊢
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega)]
      rfl
    exact ⟨hpc0, by rw [hs0_eq]; exact MachineState.getReg_setReg_eq (by decide), ha0,
      hpkL, hskPrf, hskSeed, hmsg, hzero⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem
