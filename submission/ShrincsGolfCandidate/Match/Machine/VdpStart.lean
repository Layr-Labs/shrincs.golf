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
private def stubCut (k n:Nat):List (BitVec 32):=(stubCode.drop k).take n
private theorem codeAt_stubCut (k n:Nat) (h:k + n ≤ 7) (p:Word)
    (hp:0x21b4#64 + BitVec.ofNat 64 (4 * k) = p):CodeAt verifyImage p (stubCut k n):=by
  have hc:=CodeAt.sub codeAt_stub k n h
  rwa [hp] at hc
shrincs_block stubHead:=symRun {} (stubCut 0 2) 0x21b4#64 2
shrincs_block stubBody:=symRun {} (stubCut 2 5) 0x21bc#64 5
shrincs_block shortEntry:=symRun {} [0x1b4010ef#32] VF_PC_vf_start 1
private theorem stub_body (s:MachineState) (k:Nat) (hk:k < 14)
    (hpc:s.pc = 0x21bc#64) (h2:s.getReg .x2 = BitVec.ofNat 64 (0xfffc40 + 8 * k))
    (h28:s.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * k)) (h6:s.getReg .x3 = 0x1000#64) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 13 then 0x21d0#64 else 0x21bc#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc40 + 8 * (k + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * (k + 1)) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0xf90 + 8 * k) then
        s.getMem (BitVec.ofNat 64 (0xfffc40 + 8 * k)) else s.getMem a:=by
  have a2:s.getReg .x2 + 0#64 = BitVec.ofNat 64 (0xfffc40 + 8 * k):=by rw [BitVec.add_zero, h2]
  have a28:s.getReg .x28 + 0#64 = BitVec.ofNat 64 (0xf90 + 8 * k):=by rw [BitVec.add_zero, h28]
  have hobl:stubBody.res.obligs s:=by
    simp only [Result.obligs, stubBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a2, a28]
    exact ⟨accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega),
      accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  let t:=stubBody.res.toState s
  have ht:Steps verifyImage s 5 5 t:=symRun_sound stubBody (codeAt_stubCut 2 5 (by decide) _ (by decide)) s hpc hobl
  have b2:t.getReg .x2 = BitVec.ofNat 64 (0xfffc40 + 8 * (k + 1)):=by
    change s.getReg .x2 + 8#64 = _
    rw [h2, show (8#64:Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  have b28:t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * (k + 1)):=by
    change s.getReg .x28 + 8#64 = _
    rw [h28, show (8#64:Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  refine ⟨t, ht, ?_, b2, b28, SymState.regsPreserved rfl s _, ?_⟩
  · change (if (s.getReg .x28 + 8#64 != s.getReg .x3) = true then 0x21bc#64 else 0x21d0#64) = _
    rw [h28, h6, show (8#64:Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    by_cases h13:k = 13
    · rw [if_pos h13, h13]; rfl
    · rw [if_neg h13, if_pos]
      rw [bne_iff_ne]
      intro e
      have h':=congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      change _ = 4096 at h'
      omega
  · intro a
    simp only [t, Result.toState_getMem, stubBody.res, memEval, Addr.eval, E.eval, a28, h2]
private theorem stub_loop (s:MachineState) (hpc:s.pc = 0x21bc#64)
    (h2:s.getReg .x2 = BitVec.ofNat 64 (0xfffc40 + 8 * 0))
    (h28:s.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * 0)) (h6:s.getReg .x3 = 0x1000#64) :
    ∀ k ≤ 14, ∃ t, Steps verifyImage s (5 * k) (5 * k) t ∧
      t.pc = (if k = 14 then 0x21d0#64 else 0x21bc#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc40 + 8 * k) ∧ t.getReg .x28 = BitVec.ofNat 64 (0xf90 + 8 * k) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧ MemEqOutside [(0xf90, 0x1000)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0xfffc40 + 8 * i)):=by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by rw [if_neg (by decide)]; exact hpc, h2, h28, fun _ _ => rfl,
      MemEqOutside.refl _ s, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hst, hp, h2u, h28u, hreg, hm, hl⟩:=ih (by omega)
    rw [if_neg (by omega)] at hp
    obtain ⟨t, hst', hp', h2t, h28t, hreg', hmem⟩ :=
      stub_body u k (by omega) hp h2u h28u ((hreg .x3 (by decide)).trans h6)
    have hsrc (j:Nat) (hj:j < 14):u.getMem (BitVec.ofNat 64 (0xfffc40 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0xfffc40 + 8 * j)):=by
      apply hm
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      refine .inr ?_
      show 0x1000 ≤ (BitVec.ofNat 64 (0xfffc40 + 8 * j)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hm':MemEqOutside [(0xf90, 0x1000)] u t:=by
      intro a ha
      have hout:a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat:=ha _ List.mem_cons_self
      rw [hmem, if_neg]
      intro he
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, h2t, h28t,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), hm.trans hm', ?_⟩
    · rw [hp']
      by_cases h13:k = 13
      · rw [if_pos h13, if_pos (by omega)]
      · rw [if_neg h13, if_neg (by omega)]
    · intro i hi
      rw [hmem]
      by_cases he:i = k
      · rw [he, if_pos rfl, hsrc k (by omega)]
      · have hne:BitVec.ofNat 64 (0xf90 + 8 * i) ≠ BitVec.ofNat 64 (0xf90 + 8 * k):=by
          intro e
          have h':=congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega
        rw [if_neg hne]
        exact hl i (by omega)
private theorem tableDisk_words : ∀ i:Fin 8,
    bytesToWordLE ((tableDisk.drop (8 * i.val)).take 8) = opWords.getD i.val 0:=by
  decide +kernel
theorem stub_run (s:MachineState) (hpc:s.pc = 0x21b4#64) (h2:s.getReg .x2 = BitVec.ofNat 64 0xfffc40)
    (hpd:DataAt pathDisk 0xfffc40 s) (hd:DataAt tableDisk 0xfffc70 s) :
    ∃ t, Steps verifyImage s 72 72 t ∧ t.pc = 0x21d0#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffcb0 ∧
      t.getReg .x3 = 0x1000#64 ∧ MemEqOutside [(0xf90, 0x1000)] s t ∧
      DataAt pathDisk 0xf90 t ∧ TableAt t:=by
  let u:=stubHead.res.toState s
  have hu:Steps verifyImage s 2 2 u:=symRun_sound stubHead (codeAt_stubCut 0 2 (by decide) _ (by decide)) s hpc trivial
  have hru:RegsPreserved [.x3, .x28] s u:=SymState.regsPreserved rfl s _
  obtain ⟨v, hsv, hpv, h2v, _, hrv, hmv, hlv⟩:=stub_loop u rfl ((hru .x2 (by decide)).trans h2) rfl rfl 14 le_rfl
  rw [if_pos rfl] at hpv
  refine ⟨v, hu.trans hsv, hpv, h2v, (hrv .x3 (by decide)).trans (show u.getReg .x3 = 0x1000#64 from rfl), hmv, ?_, ?_⟩
  · intro i hi
    have hi6:i < 6:=by rw [pathDisk_length] at hi; omega
    change v.getMem _ = _
    rw [hlv i (by omega)]
    change s.getMem _ = _
    exact hpd i hi
  · intro i hi
    change v.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = _
    rw [show (0xfc0 + 8 * i) = 0xf90 + 8 * (6 + i) by omega, hlv (6 + i) (by omega)]
    change s.getMem (BitVec.ofNat 64 (0xfffc40 + 8 * (6 + i))) = _
    rw [show 0xfffc40 + 8 * (6 + i) = 0xfffc70 + 8 * i by omega, hd i (by rw [tableDisk_length]; omega)]
    exact tableDisk_words ⟨i, hi⟩
private theorem disk_eq:verifyDisk = pathDisk ++ (tableDisk ++ BootPackVf.vfDiskPacked2):=by
  unfold verifyDisk; rw [List.append_assoc]
  apply congrArg (pathDisk ++ ·); apply congrArg (tableDisk ++ ·); decide +kernel
theorem verify_startup (msg:Message) (pk:PublicKey) (sig:BitVec (2753 * 8)) :
    let s:=initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 108342 110907 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1010#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      t.getReg .x3 = 0x1000#64 ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ VfRodataAt t ∧
      DataAt PairedDisk.pool 0xfe9cc0 t ∧ DataAt pathDisk 0xf90 t ∧ TableAt t ∧
      (∀ i:Nat, 8 ≤ i → i < 64 → (t.getMem 2832#64).getLsbD i = false) ∧
      ∀ a:Word, 2833 ≤ a.toNat → a.toNat < 0xfe9cc0 → (a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat) →
        t.getMem a = 0:=by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hdisk, hzero⟩:=verify_init msg pk sig
  have hcFG:CodeAt verifyImage 0x21d0#64 BootPackVf.vfFoldGlueCode2 :=
    vfCut 1140 12 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcFT:CodeAt verifyImage 0x2128#64 FoldGenVf.tabCodeV :=
    vfCut 1098 26 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcVM:CodeAt verifyImage 0x22b0#64 BootPackVf.vfMainCode2 :=
    vfCut 1196 11 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcCopy:CodeAt verifyImage 0x2190#64 BootPack.copyWordsCode :=
    vfCut 1124 9 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcRow:CodeAt verifyImage 0x27a0#64 BootPackVf.dpRowVf :=
    vfCut 1512 48 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcChain:CodeAt verifyImage 0x17bc#64 BootPackVf.dpChainCode2 :=
    vfCut 495 21 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcTB:CodeAt verifyImage 0x2274#64 BootPackVf.buildAllDpTailBlock :=
    vfCut 1181 3 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcEnd3:CodeAt verifyImage 0x2220#64 BootPackVf.bdpEnd3 :=
    vfCut 1160 3 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcMid:CodeAt verifyImage 0x222c#64 BootPackVf.buildAllDpMid :=
    vfCut 1163 6 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH0:CodeAt verifyImage 0x2200#64 BootPackVf.bdpH0 :=
    vfCut 1152 3 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH1b:CodeAt verifyImage 0x220c#64 BootPackVf.bdpH1 :=
    vfCut 1155 3 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH2b:CodeAt verifyImage 0x2218#64 BootPackVf.bdpH2 :=
    vfCut 1158 2 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH1:CodeAt verifyImage 0x2244#64 BootPackVf.buildAllDpH1 :=
    vfCut 1169 10 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH4:CodeAt verifyImage 0x226c#64 BootPackVf.buildAllDpH4 :=
    vfCut 1179 2 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcH2:CodeAt verifyImage 0x2280#64 BootPackVf.buildAllDpH2 :=
    vfCut 1184 7 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcT:CodeAt verifyImage 0x229c#64 BootPackVf.buildAllDpTail2 :=
    vfCut 1191 5 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcVsg:CodeAt verifyImage 0x22dc#64 RankVf.vsgCode :=
    vfCut 1207 64 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcEa:CodeAt verifyImage 0x23dc#64 RankVf.CwGen.vend :=
    vfCut 1271 5 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcLa:CodeAt verifyImage 0x23f0#64 RankVf.Tail.vlateCode :=
    vfCut 1276 22 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hcEX:CodeAt verifyImage 0x2448#64 BootPackVf.vfExitCode2 :=
    vfCut 1298 2 (by rw [verifyCode_length] <;> decide) (by decide +kernel)
  have hdisk':DataAt (pathDisk ++ (tableDisk ++ BootPackVf.vfDiskPacked2)) 0xfffc40 (initialState vfSub .verify (msg, pk, sig)) :=
    disk_eq ▸ hdisk
  obtain ⟨dpath, drest⟩:=DpBoot.split_data hdisk' (b:=0xfffc70) (by rw [pathDisk_length]) (by rw [pathDisk_length])
  obtain ⟨dtab, dvf⟩:=DpBoot.split_data drest (b:=0xfffcb0) (by rw [tableDisk_length]) (by rw [tableDisk_length])
  let s0:=initialState vfSub .verify (msg, pk, sig)
  let u0:=shortEntry.res.toState s0
  have hu0:Steps verifyImage s0 1 1 u0:=symRun_sound shortEntry codeAt_entry s0 hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s0.getMem q:=SymState.memEq_of_nil rfl s0 _
  have hu0_2:u0.getReg .x2 = BitVec.ofNat 64 0xfffc40:=hsp
  have hu0_dpath:DataAt pathDisk 0xfffc40 u0:=fun i hi => (hu0_m _).trans (dpath i hi)
  have hu0_dtab:DataAt tableDisk 0xfffc70 u0:=fun i hi => (hu0_m _).trans (dtab i hi)
  obtain ⟨u1, hu1, hu1_pc, hu1_2, h3, hu1_mem, hu1_path, hu1_tab⟩:=stub_run u0 rfl hu0_2 hu0_dpath hu0_dtab
  have hu1_dvf:DataAt BootPackVf.vfDiskPacked2 0xfffcb0 u1:=fun i hi => by
    have hm:u1.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * i)) = u0.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * i)) :=
      hu1_mem _ (by simp; rw [BootPackVf.vfDiskPacked2_len] at hi; omega)
    exact hm.trans ((hu0_m _).trans (dvf i hi))
  have hu1_zero : ∀ a:Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffc40 → u1.getMem a = 0#64:=fun a ha hb => by
    have hm:u1.getMem a = u0.getMem a:=hu1_mem a (by simp; omega)
    rw [hm, hu0_m]
    exact hzero a (by omega) (by unfold vfDiskBase; omega)
  obtain ⟨t, hst, htpc, htra, htsp, hro, hpool, hmem⟩ :=
    BootPackVf.verifyBoot_core2 (im:=verifyImage) safe3 hcFG hcFT hcVM hcCopy hcRow hcChain hcTB hcEnd3 hcMid hcH0 hcH1b hcH2b hcH1 hcH4 hcH2 hcT hcVsg hcEa hcLa hcEX hu1_pc hu1_2 h3 hu1_dvf hu1_zero
  have hpath:DataAt pathDisk 0xf90 t:=fun i hi => by
    have hi6:i < 6:=by rw [pathDisk_length] at hi; omega
    have hm:t.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) = u1.getMem (BitVec.ofNat 64 (0xf90 + 8 * i)) :=
      hmem _ (by simp; omega)
    exact hm.trans (hu1_path i hi)
  have htab:TableAt t:=fun i hi => by
    have hm:t.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = u1.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) :=
      hmem _ (by simp; omega)
    exact hm.trans (hu1_tab i hi)
  have hlow : ∀ a:Word, a.toNat < 0xfe9cc0 → (a.toNat < 0xf90 ∨ 0x1000 ≤ a.toNat) → t.getMem a = s0.getMem a :=
    fun a ha ho => (hmem a (by simp; omega)).trans ((hu1_mem a (by simp; exact ho)).trans (hu0_m a))
  have hpk':PkInMem t pk :=
    ⟨(hlow _ (by decide) (by decide)).trans hpk.1, (hlow _ (by decide) (by decide)).trans hpk.2⟩
  have hmsg':MsgInMem t msg:=fun i hi =>
    (hlow _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hmsg i hi)
  have hsig':readBuffer t 80 2753 = sig:=by
    rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [readBuffer_getLsbD _ _ _ _ hk, readBuffer_getLsbD _ _ _ _ hk]
    have hbyte:t.getByte (BitVec.ofNat 64 (80 + k / 8)) =
        s0.getByte (BitVec.ofNat 64 (80 + k / 8)):=by
      unfold MachineState.getByte
      rw [hlow (alignToDword (BitVec.ofNat 64 (80 + k / 8)))]
      · have ha:(alignToDword (BitVec.ofNat 64 (80 + k / 8))).toNat ≤ (BitVec.ofNat 64 (80 + k / 8)).toNat:=by
          unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
      · left
        have ha:(alignToDword (BitVec.ofNat 64 (80 + k / 8))).toNat ≤ (BitVec.ofNat 64 (80 + k / 8)).toNat:=by
          unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [hbyte]
  exact ⟨t, ((hu0.trans hu1).trans hst).of_eq rfl rfl, htpc, htra, htsp, keep3 hst h3, hpk', hmsg', hsig', hro, hpool, hpath, htab,
    (by
      intro i lo hi
      rw [hlow _ (by decide) (by decide)]
      exact sig_tail_zero msg pk sig i lo hi),
    fun a lo hi ho => (hlow a (by omega) ho).trans (hzero a lo (by unfold vfDiskBase; omega))⟩
end Survive
end ShrincsGolfCandidate.S2769.Machine
