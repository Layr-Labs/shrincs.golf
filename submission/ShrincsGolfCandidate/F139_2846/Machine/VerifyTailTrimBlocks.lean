import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailPop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrimBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

set_option maxRecDepth 8000

private def prepareCode := verify_block_28d0.drop 1
private def addressCode := verify_block_28e0.take 3
private def testCode := verify_block_28e0.drop 4
private def countCode := verify_block_28f4.drop 1

shrincs_block prepare := symRun {} prepareCode 0x28d4#64 4
shrincs_block address := symRun {} addressCode 0x28e0#64 4
shrincs_block test := symRun {} testCode 0x28f0#64 2
shrincs_block count := symRun {} countCode 0x28f8#64 4

private theorem codeAtPrepare : CodeAt verifyImage 0x28d4#64 prepareCode :=
  verify_codeAt_slice 1589 3 (by rw [verifyCode_length]; decide)
private theorem codeAtAddress : CodeAt verifyImage 0x28e0#64 addressCode :=
  verify_codeAt_slice 1592 3 (by rw [verifyCode_length]; decide)
private theorem codeAtTest : CodeAt verifyImage 0x28f0#64 testCode :=
  verify_codeAt_slice 1596 1 (by rw [verifyCode_length]; decide)
private theorem codeAtCount : CodeAt verifyImage 0x28f8#64 countCode :=
  verify_codeAt_slice 1598 3 (by rw [verifyCode_length]; decide)

abbrev clobbers : List Reg := [.x12, .x14, .x15, .x16]

private theorem extendCount (n : Nat) (hn : n ≤ 44) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem pcOfTest (n : Nat) (hn : n ≤ 44) :
    (if (BitVec.ofNat 64 n).ult 2#64 = true then 0x2904#64 else 0x28e0#64) =
      (if n < 2 then 0x2904#64 else 0x28e0#64) := by
  have he : (BitVec.ofNat 64 n).ult 2#64 = true ↔ n < 2 := by
    simp only [BitVec.ult, decide_eq_true_eq]
    change (BitVec.ofNat 64 n).toNat < (2#64 : Word).toNat ↔ _
    rw [bv_ofNat_toNat_of_lt (by omega)]
    rfl
  simp only [he]

theorem start (s : MachineState) (p : Word) (n : Nat) (hn : n ≤ 44)
    (hpc : s.pc = 0x28d0#64) (hp : s.getReg .x11 = p) (hv : accessValid p 4 = true)
    (hc : s.getWord32 p = BitVec.ofNat 32 n) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = (if n < 2 then 0x2904#64 else 0x28e0#64) ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧
      t.getReg .x14 = BitVec.ofNat 64 n - 1#64 ∧ t.getReg .x15 = 2#64 ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let u := (s.setReg .x12 ((s.getWord32 p).zeroExtend 64)).setPC 0x28d4#64
  have hsu : Steps verifyImage s 1 1 u := by
    have hf : fetch verifyImage s = some (.base (.LWU .x12 .x11 0#12)) :=
      (CodeAt.fetch_at codeAt_verify_block_28d0 0 _ rfl s hpc).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (show classify (.base (.LWU .x12 .x11 0#12)) =
      some (.load .wu .x12 .x11 0#64) from rfl)]
    simp [Micro.exec, LoadKind.read, LoadKind.width, hp, hv, hpc, u]
  have hu : u.getReg .x12 = BitVec.ofNat 64 n := by
    change (s.getWord32 p).zeroExtend 64 = _
    rw [hc, extendCount n hn]
  let t := prepare.res.toState u
  have hut := symRun_sound prepare codeAtPrepare u rfl (by simp [Result.obligs, prepare.res, Oblig.all])
  refine ⟨t, hsu.trans hut, ?_, hu, ?_, rfl, rfl, ?_⟩
  · simpa only [t, prepare.res, Result.toState, SymState.toState, E.eval, CmpOp.eval, hu]
      using pcOfTest n hn
  · change u.getReg .x12 + (-1#64) = _
    rw [hu, BitVec.sub_eq_add_neg]
  · intro r hr
    have htu : t.getReg r = u.getReg r :=
      SymState.regsPreserved (st := prepare.res.st) (clob := clobbers) rfl u _ r hr
    rw [htu]
    simp only [u, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x12 r _ (fun he => hr (by simp [← he, clobbers]))

private theorem limbPtr (base n : Nat) (hn : 0 < n) (hmax : n ≤ 44) :
    BitVec.ofNat 64 base + ((BitVec.ofNat 64 n - 1#64) <<< 32 >>> 30) =
      limbAddr (base + 4 * n) 0 := by
  rw [← show BitVec.ofNat 64 1 = 1#64 from rfl, bv_ofNat_sub (by omega) (by omega)]
  have he : ((BitVec.ofNat 64 (n - 1)) <<< 32 >>> 30) = BitVec.ofNat 64 (4 * (n - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [he, bv_ofNat_add]
  unfold limbAddr
  congr 1
  omega

theorem readTop (s : MachineState) (base : Nat) (a : BitVec 32) (rest : List (BitVec 32))
    (hpc : s.pc = 0x28e0#64) (hn : (a :: rest).length ≤ 44)
    (hb : base + 4 * (a :: rest).length ≤ MEMORY_BYTES) (hal : base % 4 = 0)
    (hp : s.getReg .x10 = BitVec.ofNat 64 base)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (a :: rest).length - 1#64)
    (hd : LimbsAt s (base + 4 * (a :: rest).length) (a :: rest)) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if a = 0#32 then 0x28f4#64 else 0x2904#64) ∧
      t.mem = s.mem ∧ RegsPreserved [.x16] s t := by
  let p := limbAddr (base + 4 * (a :: rest).length) 0
  have hpN := limb_nat _ 0 hb
  have hv := accessValid_of_nat p 4 (by change p.toNat + 4 ≤ _; rw [hpN]; simp only [List.length_cons] at *; omega)
    (limb_aligned _ 0 hb (by omega) (by simp [List.length_cons]; omega))
  let u := address.res.toState s
  have hsu := symRun_sound address codeAtAddress s hpc (by simp [Result.obligs, address.res, Oblig.all])
  have hu : u.getReg .x16 = p := by
    change s.getReg .x10 + (((s.getReg .x14 <<< 32) >>> 30)) = p
    rw [hp, h14]
    exact limbPtr base _ (by simp) hn
  let v := (u.setReg .x16 ((u.getWord32 p).signExtend 64)).setPC 0x28f0#64
  have huv : Steps verifyImage u 1 1 v := by
    have hf : fetch verifyImage u = some (.base (.LW .x16 .x16 0#12)) :=
      (CodeAt.fetch_at codeAt_verify_block_28e0 3 _ rfl u rfl).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (show classify (.base (.LW .x16 .x16 0#12)) =
      some (.load .w .x16 .x16 0#64) from rfl)]
    simp [Micro.exec, LoadKind.read, LoadKind.width, hu, hv, v, show u.pc = 0x28ec#64 by rfl]
  let t := test.res.toState v
  have hvt := symRun_sound test codeAtTest v rfl (by simp [Result.obligs, test.res, Oblig.all])
  have ha : u.getWord32 p = a := hd ⟨0, by simp⟩
  refine ⟨t, (hsu.trans huv).trans hvt, ?_, rfl, ?_⟩
  · have hv16 : v.getReg .x16 = a.signExtend 64 := congrArg (fun w : BitVec 32 => w.signExtend 64) ha
    have he : a.signExtend 64 = 0#64 ↔ a = 0#32 := by
      constructor
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD i) h
        change (a.signExtend 64).getLsbD i = (0#64 : Word).getLsbD i at hb
        rw [BitVec.getLsbD_signExtend] at hb
        simpa [hi, show i < 64 by omega] using hb
      · rintro rfl
        rfl
    simp [t, test.res, E.eval, CmpOp.eval, hv16, he]
  · intro r hr
    have htv : t.getReg r = v.getReg r :=
      SymState.regsPreserved (st := test.res.st) (clob := [.x16]) rfl v _ r hr
    have hvu : v.getReg r = u.getReg r := by
      simp only [v, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne u .x16 r _ (fun he => hr (by simp [← he]))
    exact htv.trans (hvu.trans (SymState.regsPreserved (st := address.res.st) rfl s _ r hr))

/-- Dropping the leading zero stores the decremented count and leaves each
    other halfword slot intact. -/
theorem removeTop (s : MachineState) (p : Word) (n : Nat) (hn : n ≤ 44)
    (hpc : s.pc = 0x28f4#64) (hp : s.getReg .x11 = p) (hv : accessValid p 4 = true)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (n + 1))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 n) (h15 : s.getReg .x15 = 2#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = (if n < 2 then 0x2904#64 else 0x28e0#64) ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧ t.getReg .x14 = BitVec.ofNat 64 n - 1#64 ∧
      t.mem = (s.setWord32 p (BitVec.ofNat 32 n)).mem ∧ RegsPreserved [.x12, .x14] s t := by
  let u := (s.setWord32 p ((s.getReg .x14).truncate 32)).setPC 0x28f8#64
  have hsu : Steps verifyImage s 1 1 u := by
    have hf : fetch verifyImage s = some (.base (.SW .x11 .x14 0#12)) :=
      (CodeAt.fetch_at codeAt_verify_block_28f4 0 _ rfl s hpc).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (show classify (.base (.SW .x11 .x14 0#12)) =
      some (.store .w .x11 .x14 0#64) from rfl)]
    simp [Micro.exec, StoreKind.write, StoreKind.width, hp, hv, hpc, u]
  let t := count.res.toState u
  have hut := symRun_sound count codeAtCount u rfl (by simp [Result.obligs, count.res, Oblig.all])
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 (n + 1) := h12
  have hu14 : u.getReg .x14 = BitVec.ofNat 64 n := h14
  have hu15 : u.getReg .x15 = 2#64 := h15
  have ht12 : t.getReg .x12 = BitVec.ofNat 64 n := by
    change u.getReg .x12 + (-1#64) = _
    rw [hu12]
    exact bv_add_neg_one (by omega)
  refine ⟨t, hsu.trans hut, ?_, ht12, ?_, ?_, ?_⟩
  · change (if !(t.getReg .x12).ult (u.getReg .x15) then 0x28e0#64 else 0x2904#64) = _
    rw [hu15, ht12]
    simpa only [Bool.not_eq_true', Bool.eq_false_iff, ite_not] using pcOfTest n hn
  · change u.getReg .x14 + (-1#64) = _
    rw [hu14, BitVec.sub_eq_add_neg]
  · change u.mem = _
    change (s.setWord32 p ((s.getReg .x14).truncate 32)).mem = _
    have he : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [h14, he]
  · intro r hr
    exact SymState.regsPreserved (st := count.res.st) (clob := [.x12, .x14]) rfl u _ r hr

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrimBlocks
