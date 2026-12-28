-- Wave 3B-2b verifier startup (9,753 B): C15+C16 unpacker + RankVf + FoldGenVf on Paired2753.
import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.BootPackVf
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
    (hp : 0x220c#64 + BitVec.ofNat 64 (4 * k) = p) : CodeAt verifyImage p (stubCut k n) := by
  have hc := CodeAt.sub codeAt_stub k n h
  rwa [hp] at hc

shrincs_block stubHead := symRun {} (stubCut 0 2) 0x220c#64 2
shrincs_block stubBody := symRun {} (stubCut 2 5) 0x2214#64 5
shrincs_block stubJump := symRun {} (stubCut 7 1) 0x2228#64 1
shrincs_block shortEntry := symRun {} [0x20c010ef#32] VF_PC_vf_start 1

private theorem stub_body (s : MachineState) (k : Nat) (hk : k < 14)
    (hpc : s.pc = 0x2214#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 8 * k))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * k)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 13 then 0x2228#64 else 0x2214#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 8 * (k + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * (k + 1)) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0xf90 + 8 * k) then
        s.getMem (BitVec.ofNat 64 (0xfffc10 + 8 * k)) else s.getMem a := by
  have a2 : s.getReg .x2 + 0#64 = BitVec.ofNat 64 (0xfffc10 + 8 * k) := by rw [BitVec.add_zero, h2]
  have a28 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (0xf90 + 8 * k) := by rw [BitVec.add_zero, h28]
  have hobl : stubBody.res.obligs s := by
    simp only [Result.obligs, stubBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a2, a28]
    exact ⟨accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega),
      accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  let t := stubBody.res.toState s
  have ht : Steps verifyImage s 5 5 t := symRun_sound stubBody (codeAt_stubCut 2 5 (by decide) _ (by decide)) s hpc hobl
  have b2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 8 * (k + 1)) := by
    change s.getReg .x2 + 8#64 = _
    rw [h2, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  have b28 : t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * (k + 1)) := by
    change s.getReg .x28 + 8#64 = _
    rw [h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  refine ⟨t, ht, ?_, b2, b28, SymState.regsPreserved rfl s _, ?_⟩
  · change (if (s.getReg .x28 + 8#64 != s.getReg .x6) = true then 0x2214#64 else 0x2228#64) = _
    rw [h28, h6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    by_cases h13 : k = 13
    · rw [if_pos h13, h13]; rfl
    · rw [if_neg h13, if_pos]
      rw [bne_iff_ne]
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      change _ = 4096 at h'
      omega
  · intro a
    simp only [t, Result.toState_getMem, stubBody.res, memEval, Addr.eval, E.eval, a28, h2]

private theorem stub_loop (s : MachineState) (hpc : s.pc = 0x2214#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 8 * 0))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * 0)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∀ k ≤ 14, ∃ t, Steps verifyImage s (5 * k) (5 * k) t ∧
      t.pc = (if k = 14 then 0x2228#64 else 0x2214#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 8 * k) ∧ t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * k) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧ MemEqOutside [(0xf90, 0x1000)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0xfffc10 + 8 * i)) := by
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
    have hsrc (j : Nat) (hj : j < 14) : u.getMem (BitVec.ofNat 64 (0xfffc10 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0xfffc10 + 8 * j)) := by
      apply hm
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      refine .inr ?_
      show 0x1000 ≤ (BitVec.ofNat 64 (0xfffc10 + 8 * j)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hm' : MemEqOutside [(0xf90, 0x1000)] u t := by
      intro a ha
      have hout : a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat := ha _ List.mem_cons_self
      rw [hmem, if_neg]
      intro he
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, h2t, h28t,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), hm.trans hm', ?_⟩
    · rw [hp']
      by_cases h13 : k = 13
      · rw [if_pos h13, if_pos (by omega)]
      · rw [if_neg h13, if_neg (by omega)]
    · intro i hi
      rw [hmem]
      by_cases he : i = k
      · rw [he, if_pos rfl, hsrc k (by omega)]
      · have hne : BitVec.ofNat 64 (0xf90 + 8 * i) ≠ BitVec.ofNat 64 (0xf90 + 8 * k) := by
          intro e
          have h' := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega
        rw [if_neg hne]
        exact hl i (by omega)

private theorem tableDisk_words : ∀ i : Fin 8,
    bytesToWordLE ((tableDisk.drop (8 * i.val)).take 8) = opWords.getD i.val 0 := by
  decide +kernel

theorem stub_run (s : MachineState) (hpc : s.pc = 0x220c#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 0xfffc10)
    (hpd : DataAt pathDisk 0xfffc10 s) (hd : DataAt tableDisk 0xfffc40 s) :
    ∃ t, Steps verifyImage s 73 73 t ∧ t.pc = 0x2574#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffc80 ∧
      RegsPreserved [.x2, .x6, .x7, .x28] s t ∧ MemEqOutside [(0xf90, 0x1000)] s t ∧
      DataAt pathDisk 0xf90 t ∧ TableAt t := by
  let u := stubHead.res.toState s
  have hu : Steps verifyImage s 2 2 u := symRun_sound stubHead (codeAt_stubCut 0 2 (by decide) _ (by decide)) s hpc trivial
  have hru : RegsPreserved [.x6, .x28] s u := SymState.regsPreserved rfl s _
  obtain ⟨v, hsv, hpv, h2v, _, hrv, hmv, hlv⟩ := stub_loop u rfl ((hru .x2 (by decide)).trans h2) rfl rfl 14 le_rfl
  rw [if_pos rfl] at hpv
  let t := stubJump.res.toState v
  have ht : Steps verifyImage v 1 1 t := symRun_sound stubJump (codeAt_stubCut 7 1 (by decide) _ (by decide)) v hpv trivial
  have hrt : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  refine ⟨t, ((hu.trans hsv).trans ht).of_eq rfl rfl, rfl, (hrt .x2 (by decide)).trans h2v,
    (hru.trans (c := [.x2, .x6, .x7, .x28]) hrv (by decide) (by decide)).trans hrt (fun _ h => h) (by decide),
    fun a ha => (show t.getMem a = v.getMem a from rfl).trans (hmv a ha), ?_, ?_⟩
  · intro i hi
    have hi6 : i < 6 := by rw [pathDisk_length] at hi; omega
    change v.getMem _ = _
    rw [hlv i (by omega)]
    change s.getMem _ = _
    exact hpd i hi
  · intro i hi
    change v.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = _
    rw [show (0xfc0 + 8 * i) = 0xf90 + 8 * (6 + i) by omega, hlv (6 + i) (by omega)]
    change s.getMem (BitVec.ofNat 64 (0xfffc10 + 8 * (6 + i))) = _
    rw [show 0xfffc10 + 8 * (6 + i) = 0xfffc40 + 8 * i by omega, hd i (by rw [tableDisk_length]; omega)]
    exact tableDisk_words ⟨i, hi⟩

private theorem disk_eq : verifyDisk = pathDisk ++ (tableDisk ++ BootPackVf.vfDiskPacked2) := by
  unfold verifyDisk; rw [List.append_assoc]
  apply congrArg (pathDisk ++ ·); apply congrArg (tableDisk ++ ·); decide +kernel

theorem verify_startup (msg : Message) (pk : PublicKey) (sig : BitVec (2753 * 8)) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 108453 113583 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧
      DataAt PairedDisk.pool 0xfe9cc0 t ∧ DataAt pathDisk 0xf90 t ∧ TableAt t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe9cc0 → (a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat) →
        t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩ := verify_init msg pk sig
  have hs251c : slot251cWords.length = 55 := slot251cWords_length
  have hh : helperWords.length = 144 := helperWords_length
  have hb : bootWords.length = 153 := by decide +kernel
  have he : extWords.length = 108 := extWords_length
  have hr : routineWords.length = 1025 := routineWords_length
  have hf : foldWords.length = 170 := foldWords_length
  have hent : entryWords.length = 49 := by decide +kernel
  have hcFG : CodeAt verifyImage 0x2574#64 BootPackVf.vfFoldGlueCode2 := by
    have hs := CodeAt.sub codeAt_slot251c 22 13 (by rw [hs251c]; decide)
    have hpc' : (0x251c#64 : Word) + BitVec.ofNat 64 (4 * 22) = 0x2574#64 := by decide
    have hslice : (slot251cWords.drop 22).take 13 = BootPackVf.vfFoldGlueCode2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcFT : CodeAt verifyImage 0x2a44#64 FoldGenVf.tabCodeV := codeAt_tab
  have hcPN1 : CodeAt verifyImage 0x25a8#64 BootPackVf.poolNibPart1 := by
    have hs := CodeAt.sub codeAt_slot251c 35 17 (by rw [hs251c]; decide)
    have hpc' : (0x251c#64 : Word) + BitVec.ofNat 64 (4 * 35) = 0x25a8#64 := by decide
    have hslice : (slot251cWords.drop 35).take 17 = BootPackVf.poolNibPart1 := by decide +kernel
    rw [hpc', hslice] at hs; exact hs
  have hcPNT7 : CodeAt verifyImage 0x2e2c#64 BootPackVf.poolNibTail7 := by
    have hs := CodeAt.sub codeAt_ext 58 7 (by rw [he]; decide)
    have hpc' : (0x2d44#64 : Word) + BitVec.ofNat 64 (4 * 58) = 0x2e2c#64 := by decide
    have hslice : (extWords.drop 58).take 7 = BootPackVf.poolNibTail7 := by decide +kernel
    rw [hpc', hslice] at hs; exact hs
  have hcPNM4 : CodeAt verifyImage 0x2cb8#64 BootPackVf.poolNibMid4 := by
    have hs := CodeAt.sub codeAt_boot 118 4 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 118) = 0x2cb8#64 := by decide
    have hslice : (bootWords.drop 118).take 4 = BootPackVf.poolNibMid4 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcPNE2 : CodeAt verifyImage 0x2514#64 BootPackVf.poolNibEnd2 := by
    have hs := CodeAt.sub codeAt_pathDeep 83 2 (by rw [code_pathDeep_length])
    have hpc' : VF_PC_path_slots + BitVec.ofNat 64 (4 * 83) = 0x2514#64 := by decide
    have hslice : (CODE_pathDeep.drop 83).take 2 = BootPackVf.poolNibEnd2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcVM : CodeAt verifyImage 0x2b70#64 BootPackVf.vfMainCode2 := by
    have hs := CodeAt.sub codeAt_boot 36 9 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 36) = 0x2b70#64 := by decide
    have hslice : (bootWords.drop 36).take 9 = BootPackVf.vfMainCode2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcCopy : CodeAt verifyImage 0x1fa0#64 BootPack.copyWordsCode := by
    have hs := CodeAt.sub codeAt_routines 951 9 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 951) = 0x1fa0#64 := by decide
    have hslice : (routineWords.drop 951).take 9 = BootPack.copyWordsCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcRow : CodeAt verifyImage 0x2d44#64 BootPackVf.dpRowVf := by
    have hs := CodeAt.sub codeAt_ext 0 49 (by rw [he]; decide)
    have hpc' : (0x2d44#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x2d44#64 := by decide
    have hslice : (extWords.drop 0).take 49 = BootPackVf.dpRowVf := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcChain : CodeAt verifyImage 0x2ae0#64 BootPackVf.dpChainCode2 := by
    have hs := CodeAt.sub codeAt_boot 0 22 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = 0x2ae0#64 := by decide
    have hslice : (bootWords.drop 0).take 22 = BootPackVf.dpChainCode2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcTB : CodeAt verifyImage 0x2b38#64 BootPackVf.buildAllDpTailBlock := by
    have hs := CodeAt.sub codeAt_boot 22 4 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 22) = 0x2b38#64 := by decide
    have hslice : (bootWords.drop 22).take 4 = BootPackVf.buildAllDpTailBlock := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcEnd3 : CodeAt verifyImage 0x2b48#64 BootPackVf.bdpEnd3 := by
    have hs := CodeAt.sub codeAt_boot 26 3 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 26) = 0x2b48#64 := by decide
    have hslice : (bootWords.drop 26).take 3 = BootPackVf.bdpEnd3 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcMid : CodeAt verifyImage 0x2b54#64 BootPackVf.buildAllDpMid := by
    have hs := CodeAt.sub codeAt_boot 29 7 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 29) = 0x2b54#64 := by decide
    have hslice : (bootWords.drop 29).take 7 = BootPackVf.buildAllDpMid := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH0 : CodeAt verifyImage 0x183c#64 BootPackVf.bdpH0 := by
    have hs := CodeAt.sub codeAt_routines 478 4 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 478) = 0x183c#64 := by decide
    have hslice : (routineWords.drop 478).take 4 = BootPackVf.bdpH0 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH1b : CodeAt verifyImage 0x18c0#64 BootPackVf.bdpH1 := by
    have hs := CodeAt.sub codeAt_routines 511 4 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 511) = 0x18c0#64 := by decide
    have hslice : (routineWords.drop 511).take 4 = BootPackVf.bdpH1 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH2b : CodeAt verifyImage 0x1c2c#64 BootPackVf.bdpH2 := by
    have hs := CodeAt.sub codeAt_routines 730 4 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 730) = 0x1c2c#64 := by decide
    have hslice : (routineWords.drop 730).take 4 = BootPackVf.bdpH2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH1 : CodeAt verifyImage 0x2764#64 BootPackVf.buildAllDpH1 := by
    have hs := CodeAt.sub codeAt_helpers 91 11 (by rw [hh]; decide)
    have hpc' : (0x25f8#64 : Word) + BitVec.ofNat 64 (4 * 91) = 0x2764#64 := by decide
    have hslice : (helperWords.drop 91).take 11 = BootPackVf.buildAllDpH1 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH4 : CodeAt verifyImage 0x25ec#64 BootPackVf.buildAllDpH4 := by
    have hs := CodeAt.sub codeAt_slot251c 52 3 (by rw [hs251c])
    have hpc' : (0x251c#64 : Word) + BitVec.ofNat 64 (4 * 52) = 0x25ec#64 := by decide
    have hslice : (slot251cWords.drop 52).take 3 = BootPackVf.buildAllDpH4 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH2 : CodeAt verifyImage 0x13f0#64 BootPackVf.buildAllDpH2 := by
    have hs := CodeAt.sub codeAt_routines 203 8 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 203) = 0x13f0#64 := by decide
    have hslice : (routineWords.drop 203).take 8 = BootPackVf.buildAllDpH2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcT : CodeAt verifyImage 0x27b4#64 BootPackVf.buildAllDpTail2 := by
    have hs := CodeAt.sub codeAt_helpers 111 6 (by rw [hh]; decide)
    have hpc' : (0x25f8#64 : Word) + BitVec.ofNat 64 (4 * 111) = 0x27b4#64 := by decide
    have hslice : (helperWords.drop 111).take 6 = BootPackVf.buildAllDpTail2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcVsg : CodeAt verifyImage 0x2b94#64 RankVf.vsgCode := by
    have hs := CodeAt.sub codeAt_boot 45 73 (by rw [hb]; decide)
    have hpc' : VF_PC_boot + BitVec.ofNat 64 (4 * 45) = 0x2b94#64 := by decide
    have hslice : (bootWords.drop 45).take 73 = RankVf.vsgCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcM : CodeAt verifyImage 0x1e94#64 RankVf.Tail.vmidCode := by
    have hs := CodeAt.sub codeAt_routines 884 12 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 884) = 0x1e94#64 := by decide
    have hslice : (routineWords.drop 884).take 12 = RankVf.Tail.vmidCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcE : CodeAt verifyImage 0x20a8#64 RankVf.Tail.vendCode := by
    have hs := CodeAt.sub codeAt_routines 1017 7 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 1017) = 0x20a8#64 := by decide
    have hslice : (routineWords.drop 1017).take 7 = RankVf.Tail.vendCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcEa : CodeAt verifyImage 0x2838#64 RankVf.Tail.vearlyCode := by
    have hs := CodeAt.sub codeAt_fold 0 5 (by rw [hf]; decide)
    have hpc' : VF_PC_fold + BitVec.ofNat 64 (4 * 0) = 0x2838#64 := by decide
    have hslice : (foldWords.drop 0).take 5 = RankVf.Tail.vearlyCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcLa : CodeAt verifyImage 0x2aa8#64 RankVf.Tail.vlateCode := by
    have hs := CodeAt.sub codeAt_fold 156 14 (by rw [hf])
    have hpc' : VF_PC_fold + BitVec.ofNat 64 (4 * 156) = 0x2aa8#64 := by decide
    have hslice : (foldWords.drop 156).take 14 = RankVf.Tail.vlateCode := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcH : CodeAt verifyImage 0x1078#64 RankVf.Tail.headH := by
    have hs := CodeAt.sub codeAt_entryWords 30 6 (by rw [hent]; decide)
    have hpc' : VF_PC_vf_start + BitVec.ofNat 64 (4 * 30) = 0x1078#64 := by decide
    have hslice : (entryWords.drop 30).take 6 = RankVf.Tail.headH := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcA : CodeAt verifyImage 0x1b98#64 RankVf.Tail.patchA := by
    have hs := CodeAt.sub codeAt_routines 693 4 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 693) = 0x1b98#64 := by decide
    have hslice : (routineWords.drop 693).take 4 = RankVf.Tail.patchA := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcB' : CodeAt verifyImage 0x1410#64 RankVf.Tail.patchB := by
    have hs := CodeAt.sub codeAt_routines 211 2 (by rw [hr]; decide)
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 211) = 0x1410#64 := by decide
    have hslice : (routineWords.drop 211).take 2 = RankVf.Tail.patchB := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcRJ : CodeAt verifyImage 0x20c4#64 [0x6e00006f#32] := by
    have hs := CodeAt.sub codeAt_routines 1024 1 (by rw [hr])
    have hpc' : VF_PC_routines + BitVec.ofNat 64 (4 * 1024) = 0x20c4#64 := by decide
    have hslice : (routineWords.drop 1024).take 1 = [0x6e00006f#32] := by decide +kernel
    rwa [hpc', hslice] at hs
  have hcEX : CodeAt verifyImage 0x27a4#64 BootPackVf.vfExitCode2 := by
    have hs := CodeAt.sub codeAt_helpers 107 4 (by rw [hh]; decide)
    have hpc' : (0x25f8#64 : Word) + BitVec.ofNat 64 (4 * 107) = 0x27a4#64 := by decide
    have hslice : (helperWords.drop 107).take 4 = BootPackVf.vfExitCode2 := by decide +kernel
    rwa [hpc', hslice] at hs
  have hdisk' : DataAt (pathDisk ++ (tableDisk ++ BootPackVf.vfDiskPacked2)) 0xfffc10 (initialState vfSub .verify (msg, pk, sig)) :=
    disk_eq ▸ hdisk
  obtain ⟨dpath, drest⟩ := DpBoot.split_data hdisk' (b := 0xfffc40) (by rw [pathDisk_length]) (by rw [pathDisk_length])
  obtain ⟨dtab, dvf⟩ := DpBoot.split_data drest (b := 0xfffc80) (by rw [tableDisk_length]) (by rw [tableDisk_length])
  let s0 := initialState vfSub .verify (msg, pk, sig)
  let u0 := shortEntry.res.toState s0
  have hu0 : Steps verifyImage s0 1 1 u0 := symRun_sound shortEntry codeAt_entry s0 hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s0.getMem q := SymState.memEq_of_nil rfl s0 _
  have hu0_2 : u0.getReg .x2 = BitVec.ofNat 64 0xfffc10 := hsp
  have hu0_dpath : DataAt pathDisk 0xfffc10 u0 := fun i hi => (hu0_m _).trans (dpath i hi)
  have hu0_dtab : DataAt tableDisk 0xfffc40 u0 := fun i hi => (hu0_m _).trans (dtab i hi)
  obtain ⟨u1, hu1, hu1_pc, hu1_2, _, hu1_mem, hu1_path, hu1_tab⟩ := stub_run u0 rfl hu0_2 hu0_dpath hu0_dtab
  have hu1_dvf : DataAt BootPackVf.vfDiskPacked2 0xfffc80 u1 := fun i hi => by
    have hm : u1.getMem (BitVec.ofNat 64 (0xfffc80 + 8 * i)) = u0.getMem (BitVec.ofNat 64 (0xfffc80 + 8 * i)) :=
      hu1_mem _ (by simp; rw [BootPackVf.vfDiskPacked2_len] at hi; omega)
    exact hm.trans ((hu0_m _).trans (dvf i hi))
  have hu1_zero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffc10 → u1.getMem a = 0#64 := fun a ha hb => by
    have hm : u1.getMem a = u0.getMem a := hu1_mem a (by simp; omega)
    rw [hm, hu0_m]
    exact hzero a (by omega) (by unfold vfDiskBase; omega)
  obtain ⟨t, hst, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPackVf.verifyBoot_core2 hcFG hcFT hcPN1 hcPNT7 hcPNM4 hcPNE2 hcVM hcCopy hcRow hcChain hcTB hcEnd3 hcMid hcH0 hcH1b hcH2b hcH1 hcH4 hcH2 hcT hcVsg hcM hcE hcEa hcLa hcH hcA hcB' hcRJ hcEX hu1_pc hu1_2 hu1_dvf hu1_zero
  have hpath : DataAt pathDisk 0xf90 t := fun i hi => by
    have hi6 : i < 6 := by rw [pathDisk_length] at hi; omega
    have hm : t.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) = u1.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) :=
      hmem _ (by simp; omega)
    exact hm.trans (hu1_path i hi)
  have htab : TableAt t := fun i hi => by
    have hm : t.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = u1.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) :=
      hmem _ (by simp; omega)
    exact hm.trans (hu1_tab i hi)
  have hlow : ∀ a : Word, a.toNat < 0xfe9cc0 → (a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat) → t.getMem a = s0.getMem a :=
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
  exact ⟨t, ((hu0.trans hu1).trans hst).of_eq rfl rfl, htpc, htra, htsp, hpk', hmsg', hsig', hro, hpool, hpath, htab,
    fun a lo hi ho => (hlow a (by omega) ho).trans (hzero a lo (by unfold vfDiskBase; omega))⟩
end Survive
end ShrincsGolfCandidate.S2769.Machine
