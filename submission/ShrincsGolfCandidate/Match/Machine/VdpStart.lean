-- Modified 2026-12-25: C15+C16 unpacker (op table + 17-word interpreter + 8-word stub) on Paired2753.
import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.BootPack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
namespace Survive
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

private def stubCut (k n : Nat) : List (BitVec 32) := (stubCode.drop k).take n

private theorem codeAt_stubCut (k n : Nat) (h : k + n ≤ 8) (p : Word)
    (hp : 0x2354#64 + BitVec.ofNat 64 (4 * k) = p) : CodeAt verifyImage p (stubCut k n) := by
  have hc := CodeAt.sub codeAt_stub k n h
  rwa [hp] at hc

shrincs_block stubHead := symRun {} (stubCut 0 2) 0x2354#64 2
shrincs_block stubBody := symRun {} (stubCut 2 5) 0x235c#64 5
shrincs_block stubJump := symRun {} (stubCut 7 1) 0x2370#64 1
shrincs_block shortEntry := symRun {} [0x354010ef#32] VF_PC_vf_start 1

private theorem stub_body (s : MachineState) (k : Nat) (hk : k < 8)
    (hpc : s.pc = 0x235c#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffbb0 + 8 * k))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * k)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 7 then 0x2370#64 else 0x235c#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffbb0 + 8 * (k + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * (k + 1)) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0xfc0 + 8 * k) then
        s.getMem (BitVec.ofNat 64 (0xfffbb0 + 8 * k)) else s.getMem a := by
  have a2 : s.getReg .x2 + 0#64 = BitVec.ofNat 64 (0xfffbb0 + 8 * k) := by rw [BitVec.add_zero, h2]
  have a28 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (0xfc0 + 8 * k) := by rw [BitVec.add_zero, h28]
  have hobl : stubBody.res.obligs s := by
    simp only [Result.obligs, stubBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a2, a28]
    exact ⟨accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega),
      accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  let t := stubBody.res.toState s
  have ht : Steps verifyImage s 5 5 t := symRun_sound stubBody (codeAt_stubCut 2 5 (by decide) _ (by decide)) s hpc hobl
  have b2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffbb0 + 8 * (k + 1)) := by
    change s.getReg .x2 + 8#64 = _
    rw [h2, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  have b28 : t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * (k + 1)) := by
    change s.getReg .x28 + 8#64 = _
    rw [h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  refine ⟨t, ht, ?_, b2, b28, SymState.regsPreserved rfl s _, ?_⟩
  · change (if (s.getReg .x28 + 8#64 != s.getReg .x6) = true then 0x235c#64 else 0x2370#64) = _
    rw [h28, h6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    by_cases h7 : k = 7
    · rw [if_pos h7, h7]; rfl
    · rw [if_neg h7, if_pos]
      rw [bne_iff_ne]
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      change _ = 4096 at h'
      omega
  · intro a
    simp only [t, Result.toState_getMem, stubBody.res, memEval, Addr.eval, E.eval, a28, h2]

private theorem stub_loop (s : MachineState) (hpc : s.pc = 0x235c#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffbb0 + 8 * 0))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * 0)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∀ k ≤ 8, ∃ t, Steps verifyImage s (5 * k) (5 * k) t ∧
      t.pc = (if k = 8 then 0x2370#64 else 0x235c#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffbb0 + 8 * k) ∧ t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * k) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧ MemEqOutside [(0xfc0, 0x1000)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0xfffbb0 + 8 * i)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by rw [if_neg (by decide)]; exact hpc, h2, h28, fun _ _ => rfl,
      MemEqOutside.refl _ s, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hst, hp, h2u, h28u, hreg, hm, hl⟩ := ih (by omega)
    rw [if_neg (by omega)] at hp
    obtain ⟨t, hst', hp', h2t, h28t, hreg', hmem⟩ :=
      stub_body u k (by omega) hp h2u h28u ((hreg .x6 (by decide)).trans h6)
    have hsrc (j : Nat) (hj : j < 8) : u.getMem (BitVec.ofNat 64 (0xfffbb0 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0xfffbb0 + 8 * j)) := by
      apply hm
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      refine .inr ?_
      show 0x1000 ≤ (BitVec.ofNat 64 (0xfffbb0 + 8 * j)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hm' : MemEqOutside [(0xfc0, 0x1000)] u t := by
      intro a ha
      have hout : a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat := ha _ List.mem_cons_self
      rw [hmem, if_neg]
      intro he
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, h2t, h28t,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), hm.trans hm', ?_⟩
    · rw [hp']
      by_cases h7 : k = 7
      · rw [if_pos h7, if_pos (by omega)]
      · rw [if_neg h7, if_neg (by omega)]
    · intro i hi
      rw [hmem]
      by_cases he : i = k
      · rw [he, if_pos rfl, hsrc k (by omega)]
      · have hne : BitVec.ofNat 64 (0xfc0 + 8 * i) ≠ BitVec.ofNat 64 (0xfc0 + 8 * k) := by
          intro e
          have h' := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega
        rw [if_neg hne]
        exact hl i (by omega)

private theorem tableDisk_words : ∀ i : Fin 8,
    bytesToWordLE ((tableDisk.drop (8 * i.val)).take 8) = opWords.getD i.val 0 := by
  decide +kernel

theorem stub_run (s : MachineState) (hpc : s.pc = 0x2354#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 0xfffbb0)
    (hd : DataAt tableDisk 0xfffbb0 s) :
    ∃ t, Steps verifyImage s 43 43 t ∧ t.pc = 0x28d8#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffbf0 ∧
      RegsPreserved [.x2, .x6, .x7, .x28] s t ∧ MemEqOutside [(0xfc0, 0x1000)] s t ∧ TableAt t := by
  let u := stubHead.res.toState s
  have hu : Steps verifyImage s 2 2 u := symRun_sound stubHead (codeAt_stubCut 0 2 (by decide) _ (by decide)) s hpc trivial
  have hru : RegsPreserved [.x6, .x28] s u := SymState.regsPreserved rfl s _
  obtain ⟨v, hsv, hpv, h2v, _, hrv, hmv, hlv⟩ := stub_loop u rfl ((hru .x2 (by decide)).trans h2) rfl rfl 8 le_rfl
  rw [if_pos rfl] at hpv
  let t := stubJump.res.toState v
  have ht : Steps verifyImage v 1 1 t := symRun_sound stubJump (codeAt_stubCut 7 1 (by decide) _ (by decide)) v hpv trivial
  have hrt : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  refine ⟨t, ((hu.trans hsv).trans ht).of_eq rfl rfl, rfl, (hrt .x2 (by decide)).trans h2v,
    (hru.trans (c := [.x2, .x6, .x7, .x28]) hrv (by decide) (by decide)).trans hrt (fun _ h => h) (by decide),
    fun a ha => (show t.getMem a = v.getMem a from rfl).trans (hmv a ha), ?_⟩
  intro i hi
  change v.getMem _ = _
  rw [hlv i hi]
  change s.getMem _ = _
  rw [hd i (by rw [tableDisk_length]; omega)]
  exact tableDisk_words ⟨i, hi⟩

private theorem handoff_eq : handoff = BootPack.vfHandoffCode := by decide +kernel
private theorem hole_eq : vfHoleCode = BootPack.vfHoleCode := by decide +kernel
private theorem bootExt_eq : verifyBootExt = BootPack.vfBootExtCode := by decide +kernel
private theorem disk_eq : verifyDisk = tableDisk ++ BootPack.vfDiskPacked := by
  apply congrArg (tableDisk ++ ·); decide +kernel

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 99907 105037 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1008#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      TableAt t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → (a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) → t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩ := verify_init msg pk sig
  have hcH : CodeAt verifyImage 0x28d8#64 BootPack.vfHandoffCode := handoff_eq ▸ codeAt_startup
  have hcHole : CodeAt verifyImage 0x24a4#64 BootPack.vfHoleCode := hole_eq ▸ codeAt_vfHole
  have hcX : CodeAt verifyImage 0x34d4#64 BootPack.vfBootExtCode := bootExt_eq ▸ codeAt_verifyBootExt
  have hcV1 : CodeAt verifyImage 0x30c8#64 (RankBoot.vsgHead ++ [0x2c00006f#32] ++ BootPack.vfBuildAllDpHi2) := by
    have hb : bootWords.length = 366 := by decide +kernel
    have hs := CodeAt.sub codeAt_boot 107 114 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 107) = 0x30c8#64 := by decide
    have hslice : (bootWords.drop 107).take 114 = RankBoot.vsgHead ++ [0x2c00006f#32] ++ BootPack.vfBuildAllDpHi2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcV2 : CodeAt verifyImage 0x2b50#64 (BootPack.copyWordsCode ++ BootPack.vfExitCode) := by
    have hh : helperWords.length = 200 := helperWords_length
    have hs := CodeAt.sub codeAt_helpers 101 12 (by rw [hh]; decide)
    have hpc' : (0x29bc#64 : Word) + BitVec.ofNat 64 (4 * 101) = 0x2b50#64 := by decide
    have hslice : (helperWords.drop 101).take 12 = BootPack.copyWordsCode ++ BootPack.vfExitCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hdisk' : DataAt (tableDisk ++ BootPack.vfDiskPacked) 0xfffbb0 (initialState vfSub .verify (msg, pk, sig)) :=
    disk_eq ▸ hdisk
  obtain ⟨dtab, dvf⟩ := DpBoot.split_data hdisk' (b := 0xfffbf0) (by rw [tableDisk_length]) (by rw [tableDisk_length])
  let s0 := initialState vfSub .verify (msg, pk, sig)
  let u0 := shortEntry.res.toState s0
  have hu0 : Steps verifyImage s0 1 1 u0 := symRun_sound shortEntry codeAt_entry s0 hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s0.getMem q := SymState.memEq_of_nil rfl s0 _
  have hu0_2 : u0.getReg .x2 = BitVec.ofNat 64 0xfffbb0 := hsp
  have hu0_dtab : DataAt tableDisk 0xfffbb0 u0 := fun i hi => (hu0_m _).trans (dtab i hi)
  obtain ⟨u1, hu1, hu1_pc, hu1_2, _, hu1_mem, hu1_tab⟩ := stub_run u0 rfl hu0_2 hu0_dtab
  have hu1_dvf : DataAt BootPack.vfDiskPacked 0xfffbf0 u1 := fun i hi => by
    have hm : u1.getMem (BitVec.ofNat 64 (0xfffbf0 + 8 * i)) = u0.getMem (BitVec.ofNat 64 (0xfffbf0 + 8 * i)) :=
      hu1_mem _ (by simp; rw [BootPack.vfDiskPacked_len] at hi; omega)
    exact hm.trans ((hu0_m _).trans (dvf i hi))
  have hu1_zero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffbb0 → u1.getMem a = 0#64 := fun a ha hb => by
    have hm : u1.getMem a = u0.getMem a := hu1_mem a (by simp; omega)
    rw [hm, hu0_m]
    exact hzero a (by omega) (by unfold vfDiskBase; omega)
  obtain ⟨t, hst, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPack.verifyBoot_core hcH hcHole hcX hcV1 hcV2 hu1_pc hu1_2 hu1_dvf hu1_zero
  have htab : TableAt t := fun i hi => by
    have hm : t.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = u1.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) :=
      hmem _ (by simp; omega)
    exact hm.trans (hu1_tab i hi)
  have hlow : ∀ a : Word, a.toNat < 0xfe9cc0 → (a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) → t.getMem a = s0.getMem a :=
    fun a ha ho => (hmem a (by simp; omega)).trans ((hu1_mem a (by simp; exact ho)).trans (hu0_m a))
  have hpk' : PkInMem t pk :=
    ⟨(hlow _ (by decide) (by decide)).trans hpk.1, (hlow _ (by decide) (by decide)).trans hpk.2⟩
  have hmsg' : MsgInMem t msg := fun i hi =>
    (hlow _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hmsg i hi)
  have hsig' : readBuffer t 80 2753 = sig := by
    rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [readBuffer_getLsbD _ _ _ _ hk, readBuffer_getLsbD _ _ _ _ hk]
    have hbyte : t.getByte (BitVec.ofNat 64 (80 + k / 8)) =
        s0.getByte (BitVec.ofNat 64 (80 + k / 8)) := by
      unfold MachineState.getByte
      congr 1
      apply hlow
      · have ha : (alignToDword (BitVec.ofNat 64 (80 + k / 8))).toNat ≤ (BitVec.ofNat 64 (80 + k / 8)).toNat := by
          unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
      · left
        have ha : (alignToDword (BitVec.ofNat 64 (80 + k / 8))).toNat ≤ (BitVec.ofNat 64 (80 + k / 8)).toNat := by
          unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [hbyte]
  exact ⟨t, ((hu0.trans hu1).trans hst).of_eq rfl rfl, htpc, htra, htsp, hpk', hmsg', hsig', hro, hpool, htab,
    fun a lo hi ho => (hlow a (by omega) ho).trans (hzero a lo (by unfold vfDiskBase; omega))⟩
end Survive
end ShrincsGolfCandidate.S2769.Machine
