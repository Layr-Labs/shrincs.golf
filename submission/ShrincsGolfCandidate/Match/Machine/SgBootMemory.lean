-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
-- PiHiker. Adapted under Apache-2.0 from Layr-Labs/shrincs.golf
-- d214ec10b9b2640224ca982d610ecea10110aec0 (#920, @prasincs).
-- Adjusted the boot proof for the shorter signed image.
import ShrincsGolfCandidate.Match.Machine.SgBootLoop

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 6. Zeroing the packed boot blob `[SG_VM_DATA_BASE, 0xfffd60)` -/

theorem sg_step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = SG_BLOB_DWORDS) {h : MachineState},
      h.pc = SG_PV 96 →
      h.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = 0xfffd60#64 →
      ∃ h', Steps emuSignImage h (3 * n) (3 * n) h' ∧
        h'.pc = SG_PV 99 ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hsp ht0
    have hv : accessValid (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
    have hobl : b_sg_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_sg_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
      exact hv
    have st1 := sgVmBlk b_sg_zero_blob (by decide) h hpc hobl
    set h1 := b_sg_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_sg_zero_blob.res, memEval, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = SG_BLOB_DWORDS - 1 := by unfold SG_BLOB_DWORDS at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 99 := by
        simp only [h1, Result.toState_pc, b_sg_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_sg_zero_blob.res]) (by dsimp only [b_sg_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1))) 0xfffd60#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 96 := by
        simp only [h1, Result.toState_pc, b_sg_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_sp ((h1_reg .x18 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_sg_zero_blob.res]; omega) (by dsimp only [b_sg_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1 + j))
      · rw [if_pos hex]
        rcases hex with ⟨j, hj, rfl⟩
        rw [if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `sg_boot_unpack` -/

abbrev SG_BLOB_PAD : Nat := 8 * SG_BLOB_DWORDS

theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

theorem writeBytesAsWords_sgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 83, a ≠ 0xfffd60#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xfffd60#64 sgData).getMem a = s.getMem a := by
  have hlen : sgData.length = 661 := by decide +kernel
  have hsplit : sgData = sgData.take 656 ++ sgData.drop 656 := (List.take_append_drop 656 sgData).symm
  have hdrop_len : (sgData.drop 656).length = 5 := by simp [hlen]
  obtain ⟨b0, b1, b2, b3, b4, hdrop⟩ :
      ∃ b0 b1 b2 b3 b4, sgData.drop 656 = [b0, b1, b2, b3, b4] := by
    match hd : sgData.drop 656 with
    | [b0, b1, b2, b3, b4] => exact ⟨b0, b1, b2, b3, b4, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [hd] at hdrop_len
  rw [hsplit, writeBytesAsWords_append_mul8 82 s 0xfffd60#64 (sgData.take 656) (sgData.drop 656) (by simp [hlen]),
      hdrop, MachineState.writeBytesAsWords]
  simp only [List.take, List.drop, writeBytesAsWords_nil]
  rw [setMem_getMem_ne _ _ (hne 82 (by omega))]
  exact writeBytesAsWords_mem_only 82 s 0xfffd60#64 (sgData.take 656) a (by simp [hlen])
    (fun j hj => hne j (by omega))

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]

theorem getMem_emuSgInit_vs_natSgInit (sk : SecretKey) (msg : Message) (a : Word)
    (hnotblob : ∀ j < SG_BLOB_DWORDS, a ≠ BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) :
    (emuSgInit sk msg).getMem a = (natSgInit sk msg).getMem a := by
  unfold emuSgInit natSgInit
  rw [MachineState.getMem_setReg, MachineState.getMem_setReg]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_congr_mem
  rw [emuSign_dataBase, dataBase_sign]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem a =
         (initialMachine.writeBytesAsWords 0xfffd60#64 sgData).getMem a
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = 0xfffd60#64 := by decide
  rw [hbase_eq, show SG_BLOB_PAD = 3952 from rfl, vmSgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
    (vmSgData.take SG_BLOB_PAD) a (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

theorem getMem_natSgInit_blob_zero (sk : SecretKey) (msg : Message) (j : Nat) (hj : j < SG_BLOB_DWORDS) :
    (natSgInit sk msg).getMem (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) signImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_sign]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  change (initialMachine.writeBytesAsWords 0xfffd60#64 sgData).getMem (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_sgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rfl

theorem getMem_emuSgInit_vm_zero (sk : SecretKey) (msg : Message) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuSgInit sk msg).getMem a = 0#64 := by
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a = 0#64
  rw [emuSign_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem a = 0#64
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = 0xfffd60#64 := by decide
  rw [hbase_eq, show SG_BLOB_PAD = 3952 from rfl, vmSgData_tail]
  rw [writeBytesAsWords_sgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take 3952) a (by simp [vmSgData_len, SG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, VM_LO, VM_HI, SG_BLOB_DWORDS] at hi ha hto; omega)]
  rfl

theorem getMem_emuSgInit_pre0 (sk : SecretKey) (msg : Message) :
    (emuSgInit sk msg).getMem 0xfcfff8#64 = 0#64 := by
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem 0xfcfff8#64 = 0#64
  rw [emuSign_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem 0xfcfff8#64 = 0#64
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = 0xfffd60#64 := by decide
  rw [hbase_eq, show SG_BLOB_PAD = 3952 from rfl, vmSgData_tail]
  rw [writeBytesAsWords_sgData_mem_only _ 0xfcfff8#64 (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)]
  rw [writeBytesAsWords_mem_only SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take 3952) 0xfcfff8#64 (by simp [vmSgData_len, SG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hi hto; omega)]
  rfl

theorem sg_blobAt_emuSgInit (sk : SecretKey) (msg : Message) : SgBlobAt (emuSgInit sk msg) := by
  intro k hk
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getByte
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) = vmSgData[k]'hk
  rw [emuSign_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto
    rw [vmSgData_len] at hk; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto
    rw [vmSgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData
    (by decide) (by rw [vmSgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (SG_VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
    rw [vmSgData_len] at hk; omega
  rw [heq] at hb
  exact hb

end ShrincsGolfCandidate.S2769.Machine.SgVm
