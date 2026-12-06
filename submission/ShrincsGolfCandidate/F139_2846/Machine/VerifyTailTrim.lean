import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailValue
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrimBlocks

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrim

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

set_option maxRecDepth 8000

open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrimBlocks

shrincs_block ret := symRun {} verify_block_2904 0x2904#64 3

private structure Trimming (s : MachineState) (base : Nat) (p : Word)
    (digits : List (BitVec 32)) : Prop where
  pc : s.pc = (if digits.length < 2 then 0x2904#64 else 0x28e0#64)
  limbs : s.getReg .x10 = BitVec.ofNat 64 base
  ptr : s.getReg .x11 = p
  lenReg : s.getReg .x12 = BitVec.ofNat 64 digits.length
  prev : s.getReg .x14 = BitVec.ofNat 64 digits.length - 1#64
  two : s.getReg .x15 = 2#64
  lenMem : s.getWord32 p = BitVec.ofNat 32 digits.length
  data : LimbsAt s (base + 4 * digits.length) digits

private theorem loop (base : Nat) (p : Word) (digits : List (BitVec 32))
    (hn : digits.length ≤ 44) (hb : base + 4 * digits.length ≤ MEMORY_BYTES)
    (hal : base % 4 = 0) (hpa : p.toNat % 4 = 0) (hv : accessValid p 4 = true)
    (hsep : p.toNat < base ∨ base + 4 * digits.length ≤ p.toNat)
    (s : MachineState) (hs : Trimming s base p digits) :
    ∃ k t, k ≤ 9 * (digits.length - (TailLimbs.trim digits).length) + 5 ∧ Steps verifyImage s k k t ∧ t.pc = 0x2904#64 ∧
      t.getWord32 p = BitVec.ofNat 32 (TailLimbs.trim digits).length ∧
      LimbsAt t (base + 4 * (TailLimbs.trim digits).length) (TailLimbs.trim digits) ∧
      RegsPreserved clobbers s t ∧
      (∀ a : Word, a.toNat % 4 = 0 → a ≠ p → t.getWord32 a = s.getWord32 a) ∧
      (∀ a : Word, a ≠ alignToDword p → t.getMem a = s.getMem a) := by
  induction digits generalizing s with
  | nil =>
    exact ⟨0, s, Nat.zero_le _, Steps.refl s, hs.pc, hs.lenMem, hs.data, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨0, s, Nat.zero_le _, Steps.refl s, hs.pc, hs.lenMem, hs.data, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
    | cons b rest =>
      let ds := b :: rest
      have hpc : s.pc = 0x28e0#64 := by simpa [List.length_cons] using hs.pc
      obtain ⟨u, hsu, huPc, huMem, huReg⟩ := readTop s base a ds hpc hn hb hal hs.limbs hs.prev hs.data
      have huW (x : Word) : u.getWord32 x = s.getWord32 x := by
        simp only [MachineState.getWord32, MachineState.getMem, huMem]
      by_cases ha : a = 0#32
      · rw [if_pos ha] at huPc
        have h14 : u.getReg .x14 = BitVec.ofNat 64 ds.length := by
          rw [huReg _ (by decide), hs.prev]
          change BitVec.ofNat 64 (ds.length + 1) - 1#64 = _
          rw [BitVec.sub_eq_add_neg]
          exact bv_add_neg_one (by have : ds.length + 1 ≤ 44 := hn; omega)
        have hn' : ds.length ≤ 44 := by have : ds.length + 1 ≤ 44 := hn; omega
        obtain ⟨v, huv, hvPc, hv12, hv14, hvMem, hvReg⟩ :=
          removeTop u p ds.length hn' huPc ((huReg _ (by decide)).trans hs.ptr) hv
            ((huReg _ (by decide)).trans hs.lenReg) h14 ((huReg _ (by decide)).trans hs.two)
        have hvW (x : Word) (hx : x.toNat % 4 = 0) (hne : x ≠ p) :
            v.getWord32 x = s.getWord32 x := (word32_other u v p _ hvMem x hx hpa hne).trans (huW x)
        have hb' : base + 4 * ds.length ≤ MEMORY_BYTES := by
          have : base + 4 * (ds.length + 1) ≤ MEMORY_BYTES := hb
          omega
        have hvData : LimbsAt v (base + 4 * ds.length) ds := by
          intro i
          have hi := i.isLt
          let x := limbAddr (base + 4 * ds.length) i.val
          have hx := limb_nat _ i.val hb'
          have hx' : x.toNat = base + 4 * ds.length - 4 * (i.val + 1) := hx
          have hne : x ≠ p := by
            intro he
            rw [← he, hx'] at hsep
            rcases hsep with h | h
            · omega
            · change base + 4 * (ds.length + 1) ≤ base + 4 * ds.length - 4 * (i.val + 1) at h
              omega
          change v.getWord32 x = _
          rw [hvW x (limb_aligned _ _ hb' (by omega) (by omega)) hne]
          have he : x = limbAddr (base + 4 * (a :: ds).length) (i.val + 1) := by
            unfold x limbAddr
            simp only [List.length_cons]
            congr 1
            omega
          rw [he]
          exact hs.data ⟨i.val + 1, show i.val + 1 < ds.length + 1 by omega⟩
        have hvPres : RegsPreserved clobbers s v :=
          huReg.trans hvReg (by intro r h; simp [clobbers] at h ⊢; tauto) (by intro r h; simp [clobbers] at h ⊢; tauto)
        have hvState : Trimming v base p ds := ⟨hvPc,
          hvPres _ (by decide) |>.trans hs.limbs, hvPres _ (by decide) |>.trans hs.ptr, hv12, hv14,
          ((hvReg _ (by decide : (.x15 : Reg) ∉ ([.x12, .x14] : List Reg)) :
              v.getReg .x15 = u.getReg .x15)).trans ((huReg _ (by decide)).trans hs.two),
          word32_same u v p _ hvMem, hvData⟩
        have hsep' : p.toNat < base ∨ base + 4 * ds.length ≤ p.toNat := by
          have : p.toNat < base ∨ base + 4 * (ds.length + 1) ≤ p.toNat := hsep
          omega
        obtain ⟨k, t, hk, hvt, htPc, htLen, htData, htReg, htWord, htMem⟩ :=
          ih hn' hb' hsep' v hvState
        simp only [TailLimbs.trim, ha, if_true]
        refine ⟨9 + k, t, ?_, (hsu.trans huv).trans hvt, htPc, htLen, htData,
          hvPres.trans htReg (fun _ h => h) (fun _ h => h),
          fun x hx hne => (htWord x hx hne).trans (hvW x hx hne), ?_⟩
        · change 9 + k ≤ 9 * (ds.length + 1 - (TailLimbs.trim ds).length) + 5
          change k ≤ 9 * (ds.length - (TailLimbs.trim ds).length) + 5 at hk
          have htrim := VerifyTailValue.trim_length_le ds
          omega
        · intro x hx
          rw [htMem x hx]
          change v.mem x = s.mem x
          rw [hvMem]
          exact (MachineState.getMem_setMem_ne hx).trans (congrFun huMem x)
      · rw [if_neg ha] at huPc
        simp only [TailLimbs.trim, ha, if_false]
        refine ⟨5, u, by simp, hsu, huPc, (huW p).trans hs.lenMem,
          fun i => (huW _).trans (hs.data i), ?_, fun x _ _ => huW x, fun x _ => congrFun huMem x⟩
        apply huReg.mono
        intro r hr
        simp [clobbers] at hr ⊢
        tauto

/-- Finish the tail divisor, discarding zero high limbs and preserving the
    remainder and every word32 other than the count. -/
theorem finish (s : MachineState) (base : Nat) (p : Word) (digits : List (BitVec 32))
    (returnPC : Word) (hn : digits.length ≤ 44) (hb : base + 4 * digits.length ≤ MEMORY_BYTES)
    (hal : base % 4 = 0) (hpa : p.toNat % 4 = 0) (hv : accessValid p 4 = true)
    (hsep : p.toNat < base ∨ base + 4 * digits.length ≤ p.toNat)
    (hpc : s.pc = 0x28d0#64) (hret : s.getReg .x1 = returnPC)
    (hretAlign : returnPC &&& ~~~1#64 = returnPC)
    (hbase : s.getReg .x10 = BitVec.ofNat 64 base) (hp : s.getReg .x11 = p)
    (hc : s.getWord32 p = BitVec.ofNat 32 digits.length)
    (hd : LimbsAt s (base + 4 * digits.length) digits) :
    ∃ k t, k ≤ 9 * (digits.length - (TailLimbs.trim digits).length) + 11 ∧ Steps verifyImage s k k t ∧ t.pc = returnPC ∧
      t.getReg .x10 = s.getReg .x13 ∧ t.getWord32 p = BitVec.ofNat 32 (TailLimbs.trim digits).length ∧
      LimbsAt t (base + 4 * (TailLimbs.trim digits).length) (TailLimbs.trim digits) ∧
      RegsPreserved (.x10 :: clobbers) s t ∧
      (∀ a : Word, a.toNat % 4 = 0 → a ≠ p → t.getWord32 a = s.getWord32 a) ∧
      (∀ a : Word, a ≠ alignToDword p → t.getMem a = s.getMem a) := by
  obtain ⟨u, hsu, huPc, huLen, huPrev, huTwo, huMem, huReg⟩ :=
    start s p digits.length hn hpc hp hv hc
  have huW (x : Word) : u.getWord32 x = s.getWord32 x := by
    simp only [MachineState.getWord32, MachineState.getMem, huMem]
  have hu : Trimming u base p digits :=
    ⟨huPc, (huReg _ (by decide)).trans hbase, (huReg _ (by decide)).trans hp, huLen,
      huPrev, huTwo, (huW _).trans hc, fun i => (huW _).trans (hd i)⟩
  obtain ⟨k, v, hk, huv, hvPc, hvCount, hvLimbs, hvReg, hvWord, hvMem⟩ := loop base p digits hn hb hal hpa hv hsep u hu
  let t := ret.res.toState v
  have hvt := symRun_sound ret codeAt_verify_block_2904 v hvPc (by simp [Result.obligs, ret.res, Oblig.all])
  refine ⟨4 + k + 2, t, by omega, (hsu.trans huv).trans hvt, ?_, ?_, hvCount, hvLimbs,
    ?_, fun x hx hne => (hvWord x hx hne).trans (huW x),
    fun x hx => (hvMem x hx).trans (congrFun huMem x)⟩
  · change v.getReg .x1 &&& ~~~1#64 = returnPC
    rw [hvReg _ (by decide), huReg _ (by decide), hret, hretAlign]
  · change v.getReg .x13 = s.getReg .x13
    rw [hvReg _ (by decide), huReg _ (by decide)]
  · have hLast : RegsPreserved (.x10 :: clobbers) v t :=
      SymState.regsPreserved (st := ret.res.st) rfl v _
    exact (huReg.trans hvReg (fun _ h => h) (fun _ h => h)).trans hLast
      (fun _ hr => List.mem_cons_of_mem _ hr) (fun _ h => h)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrim
