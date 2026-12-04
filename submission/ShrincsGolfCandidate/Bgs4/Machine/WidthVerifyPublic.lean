import ShrincsGolfCandidate.Bgs4.Machine.WidthInitControl
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.WidthWire
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyPublic
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base SigMem Wire WidthImages
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 30000
private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES
private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem image_matches : WidthInit.Matches verifyImage := by
  intro j
  have eq : (verifyImage.code.drop 1549).take 120=(WidthInit.image.code.drop 1549).take 120 := rfl
  have step := congrArg (fun l : List (BitVec 32) => l[j.val]?) eq
  simpa [List.getElem?_take,List.getElem?_drop,j.isLt] using step

theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes 2989) :
    initialState submission .verify (msg, pk, sig) =
      (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  have hdb : Riscv.dataBase verifyImage = MEMORY_BYTES := by decide
  have hdata : verifyImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]
  rfl

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes 2989) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes 2989) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes 2989)
    (i : Nat) (hi : i < 2989) :
    (initialState submission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) =
      sig.extractLsb' (8 * i) 8 := by
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes 2989)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes 2989)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega


def SigBytes (s : MachineState) (sig : WidthWire.Short) : Prop :=
  ∀ i<2989, s.getByte (BitVec.ofNat 64 (80+i))=sig.extractLsb' (8*i) 8

private theorem tailBit (sig : WidthWire.Short) (i : Nat) (hi : i<232) :
    ((WidthWire.short sig).2.2 ++ (WidthWire.short sig).2.1).getLsbD i=sig.getLsbD (23680+i) := by
  obtain ⟨⟨pre,h,c⟩,rfl⟩ := WidthWire.short.symm.surjective sig
  simp only [Equiv.apply_symm_apply]
  change (c ++ h).getLsbD i = ((c ++ h) ++ pre).getLsbD (23680+i)
  rw [BitVec.getLsbD_append (x:=c ++ h) (y:=pre)]
  simp [show ¬23680+i<23680 by omega]

theorem public_load (sig : WidthWire.Short) (s : MachineState) (bytes : SigBytes s sig) (a : Fin 4) :
    s.getMem (3040#64+BitVec.ofNat 64 (8*a.val)) =
      (WidthInit.wireWords ((s.getMem 3064).extractLsb' 40 24) (WidthWire.short sig).2.2 (WidthWire.short sig).2.1).extractLsb' (64*a.val) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have pos := a.isLt
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  let t := 64*a.val+i
  by_cases hsmall : t<232
  · have hb := bytes (2960+8*a.val+i/8) (by dsimp [t] at hsmall;omega)
    have hm := getByte_aligned_eq s 3040#64 (by decide) a.val (i/8) (by omega) (by change 3040+8*a.val+i/8<2^64;omega)
    have ha : (3040#64).toNat+(8*a.val+i/8) = 80+(2960+8*a.val+i/8) := by change 3040+_=80+_;omega
    rw [ha,hb] at hm
    have hh := congrArg (fun x : BitVec 8 => x.getLsbD (i%8)) hm
    have hr : i%8<8 := by omega
    have word : (s.getMem (3040#64+BitVec.ofNat 64 (8*a.val))).getLsbD i = sig.getLsbD (23680+t) := by
      simpa only [BitVec.getLsbD_extractLsb',extractByte_getLsbD,hr,decide_true,Bool.true_and,
        show i/8*8+i%8=i by omega,show 8*(2960+8*a.val+i/8)+i%8=23680+t by dsimp [t];omega] using hh.symm
    rw [word,←tailBit sig t hsmall]
    change _=(((s.getMem 3064).extractLsb' 40 24 ++ (WidthWire.short sig).2.2) ++ (WidthWire.short sig).2.1).getLsbD t
    simp only [BitVec.getLsbD_append]
    split <;> rename_i h
    · rfl
    · rw [if_pos (show t-119 < 113 by omega)]
  · have ax : a.val=3 := by dsimp [t] at hsmall;omega
    have ui : 40 ≤ i := by dsimp [t] at hsmall;omega
    simp only [ax]
    change (s.getMem 3064).getLsbD i =
      ((((s.getMem 3064).extractLsb' 40 24 ++ (WidthWire.short sig).2.2) ++ (WidthWire.short sig).2.1)).getLsbD (192+i)
    rw [BitVec.getLsbD_append (x:=(s.getMem 3064).extractLsb' 40 24 ++ (WidthWire.short sig).2.2) (y:=(WidthWire.short sig).2.1),
      if_neg (show ¬192+i<119 by omega),BitVec.getLsbD_append (x:=(s.getMem 3064).extractLsb' 40 24) (y:=(WidthWire.short sig).2.2),
      if_neg (show ¬192+i-119<113 by omega),BitVec.getLsbD_extractLsb']
    simp only [show 192+i-119-113<24 by omega,decide_true,Bool.true_and,show 40+(192+i-119-113)=i by omega]

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyPublic
