import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.Machine.DpSchedule
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Mid.SignPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit regular)
open Survive (DataAt halfCode wotsMetaAddress)
open ShrincsGolfCandidate.S2769
open WDp (ofNat_add ofNat_ult valid8 ofNat_ne br_pc sub_imm count count_lt64 count_le sum_shift digits)
open WDp.Dual (low high metaBase)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
/-! ### 1. Relocated signer-only code pieces -/
/-- `WDp.Dual.core` (58 w) placed at `0x7810`, calling existing `CODE_divmod_128_64` @ `0x1994`
and `halfCode` @ `0x1d18`. -/
def dualCore : List (BitVec 32) :=
  WDp.Dual.core.take 34 ++ [0x938fa0ef#32] ++
  (WDp.Dual.core.drop 35).take 5 ++ [0xca4fa0ef#32] ++
  (WDp.Dual.core.drop 41).take 9 ++ [0xc7cfa0ef#32] ++
  WDp.Dual.core.drop 51
theorem dualCore_len : dualCore.length = 58 := by decide +kernel
/-- `WDp.Dual.entry` (41 w) placed at `0x7094`, calling `dualCore` @ `0x7810`. -/
def dualEntry : List (BitVec 32) :=
  WDp.Dual.entry.take 12 ++ [0x710000ef#32] ++
  (WDp.Dual.entry.drop 13).take 5 ++ [0x6f8000ef#32] ++
  WDp.Dual.entry.drop 19
theorem dualEntry_len : dualEntry.length = 41 := by decide +kernel
/-- `Mid.Clip.code` (12 w) placed at `0x7064`, jumping to `0x1dc0` or `dualEntry` @ `0x7094`. -/
def clipCode : List (BitVec 32) :=
  [0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0xd51fa06f#32,
   0x00ff22b7#32, 0x5882b303#32, 0x5902b383#32, 0x0065be33#32,
   0x01c383b3#32, 0x00766463#32, 0x07c08093#32, 0x0040006f#32]
theorem clipCode_len : clipCode.length = 12 := rfl
abbrev clipPC : Word := 0x7064#64
abbrev unpackPC : Word := 0x700c#64
abbrev entryPC : Word := 0x7094#64
abbrev corePC : Word := 0x77d4#64
abbrev holePC : Word := 0x6dac#64
/-- The signer's `Mid.Pack.core` replacement (58 w instead of 366 w). -/
abbrev core : List (BitVec 32) := dualCore
theorem core_len : core.length = 58 := dualCore_len
/-- The 227-word relocated block placed at `0x6dac..0x7138` right after `RvsHeaderP.code` (36 w)
inside the 278-word `headerCode` slot (`0x6d1c..0x7174`). -/
def signSlot : List (BitVec 32) :=
  DpBoot.holeCode ++ (Mid.Unpack.code ++ (clipCode ++ dualEntry))
theorem signSlot_len : signSlot.length = 227 := by decide +kernel
theorem signSlot_slices {im : Image} (h : CodeAt im holePC signSlot) :
    CodeAt im holePC DpBoot.holeCode ∧
    CodeAt im unpackPC Mid.Unpack.code ∧
    CodeAt im clipPC clipCode ∧
    CodeAt im entryPC dualEntry := by
  have sl (i n : Nat) (hn : i + n ≤ 227) := CodeAt.sub h i n (by rw [signSlot_len]; exact hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := sl 0 152 (by decide)
    rw [show (signSlot.drop 0).take 152 = DpBoot.holeCode by decide +kernel,
        show holePC + BitVec.ofNat 64 (4 * 0) = holePC from BitVec.add_zero _] at e
    exact e
  · have e := sl 152 22 (by decide)
    rwa [show (signSlot.drop 152).take 22 = Mid.Unpack.code by decide +kernel] at e
  · have e := sl 174 12 (by decide)
    rwa [show (signSlot.drop 174).take 12 = clipCode by decide +kernel] at e
  · have e := sl 186 41 (by decide)
    rwa [show (signSlot.drop 186).take 41 = dualEntry by decide +kernel] at e
/-! ### 2. `clipCode` @ `0x7064` -/
abbrev atP (n : Nat) := clipPC + BitVec.ofNat 64 (4 * n)
abbrev frag (a b : Nat) := (clipCode.drop a).take b
shrincs_block sFirst3 := symRun {} (frag 0 3) (atP 0) 12
shrincs_block sNormal := symRun {} (frag 3 1) (atP 3) 12
shrincs_block sCmp6 := symRun {} (frag 4 6) (atP 4) 12
shrincs_block sExtra2 := symRun {} (frag 10 2) (atP 10) 12
shrincs_block sEnd1 := symRun {} (frag 11 1) (atP 11) 12
theorem clip_layer {image : Image} (hc : CodeAt image clipPC clipCode)
    (s : MachineState) (hp : s.pc = clipPC)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if l.val = 0 then atP 4 else atP 3) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound sFirst3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs, sFirst3.res, Oblig.all])
  refine ⟨_, h, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, sFirst3.res, E.eval, CmpOp.eval, hx]
  fin_cases l <;> decide
theorem clip_higher {image : Image} (hc : CodeAt image clipPC clipCode)
    (s : MachineState) (hp : s.pc = clipPC)
    (l : Fin 4) (hl : l.val ≠ 0) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1994#64 + WOTS_unrank_wots ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h, p, r, m⟩ := clip_layer hc s hp l hx
  rw [if_neg hl] at p
  have f := symRun_sound sNormal (CodeAt.sub hc 3 1 (by decide)) u p
    (by simp only [Result.obligs, sNormal.res, Oblig.all])
  have rr : RegsPreserved [.x5] u (sNormal.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_, h.trans f, rfl, fun x a => (rr x a).trans (r x a),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
theorem clip_check {image : Image} (hc : CodeAt image clipPC clipCode)
    (s : MachineState) (hp : s.pc = atP 4)
    (i : Nat) (hi : i < N_HTX 0) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if i < goodLimit then atP 11 else atP 10) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound sCmp6 (CodeAt.sub hc 4 6 (by decide)) s hp
    (by simp only [Result.obligs, sCmp6.res, Oblig.all])
  refine ⟨_, h, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change (if (s.getReg .x12).ult (s.getMem 0xff2590#64 +
      (if (s.getReg .x11).ult (s.getMem 0xff2588#64) = true then (1 : Word) else 0))
        = true then atP 11 else atP 10) = _
  simp only [h12, h11, hm.1, hm.2, Mid.Clip.rank_test i hi, decide_eq_true_eq]
theorem clip_clipped {image : Image} (hc : CodeAt image clipPC clipCode)
    (s : MachineState) (hp : s.pc = clipPC) (h1 : s.getReg .x1 = Mid.Clip.resume)
    (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = entryPC ∧
      t.getReg .x1 = (if i < goodLimit then Mid.Clip.resume else Mid.Clip.refuse) ∧
      RegsPreserved Mid.Clip.clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a, sa, pa, ra, ma⟩ := clip_layer hc s hp 0 hx
  change a.pc = atP 4 at pa
  obtain ⟨b, sb, pb, rb, mb⟩ := clip_check hc a pa i hi
    ⟨(ma _).trans hm.1, (ma _).trans hm.2⟩
    ((ra _ (by decide)).trans h11) ((ra _ (by decide)).trans h12)
  have b1 := (rb .x1 (by decide)).trans ((ra _ (by decide)).trans h1)
  have r : RegsPreserved Mid.Clip.clob s b := ra.trans rb (by decide) (by decide)
  by_cases e : i < goodLimit
  · rw [if_pos e] at pb
    have sc := symRun_sound sEnd1 (CodeAt.sub hc 11 1 (by decide)) b pb
      (by simp only [Result.obligs, sEnd1.res, Oblig.all])
    have rc : RegsPreserved Mid.Clip.clob b (sEnd1.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_, 10, by decide, (sa.trans sb).trans sc, rfl, ?_, fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_pos e]; exact b1
  · rw [if_neg e] at pb
    have sc := symRun_sound sExtra2 (CodeAt.sub hc 10 2 (by decide)) b pb
      (by simp only [Result.obligs, sExtra2.res, Oblig.all])
    have rc : RegsPreserved Mid.Clip.clob b (sExtra2.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_, 11, by decide, (sa.trans sb).trans sc, rfl, ?_, fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_neg e]
    change b.getReg .x1 + 124#64 = _
    rw [b1]; rfl
/-! ### 3. Shared `jal`/`ret` helpers and `dualCore` @ `0x7810` -/
private theorem call_at {im : Image} {c : List (BitVec 32)} {b : Word} (hc : CodeAt im b c)
    (i : Nat) {w : BitVec 32} {off : BitVec 21} (hw : c[i]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hp : s.pc = b + BitVec.ofNat 64 (4 * i)) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * i) + signExtend21 off ∧
      t.getReg .x1 = b + BitVec.ofNat 64 (4 * (i + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch im s = some (.base (.JAL .x1 off)) :=
    (CodeAt.fetch_at hc i w hw s hp).trans hd
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, Steps.step hf hs (Steps.refl _), by change s.pc + _ = _; rw [hp],
    by change (s.setReg .x1 (s.pc + 4#64)).getReg .x1 = _
       rw [MachineState.getReg_setReg_eq (by decide), hp, BitVec.add_assoc]
       change b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4) = b + BitVec.ofNat 64 (4 * (i + 1))
       rw [← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega],
    fun r hr => by
      change (s.setReg .x1 _).getReg r = s.getReg r
      exact MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr),
    fun _ => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩
private theorem ret_at {im : Image} {c : List (BitVec 32)} {b : Word} (hc : CodeAt im b c)
    (i : Nat) (hw : c[i]? = some 0x00008067#32)
    (s : MachineState) (hp : s.pc = b + BitVec.ofNat 64 (4 * i)) :
    Steps im s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc i 0x00008067#32 hw s hp]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)
private theorem bv_ret_even {im : Image} {b : Word} (hc : CodeAt im b dualCore) (i : Nat) :
    (b + BitVec.ofNat 64 (4 * i)) &&& ~~~1#64 = b + BitVec.ofNat 64 (4 * i) :=
  bv_and_not_one_of_even (by
    have ha := hc.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
private theorem bv_ret_even_e {im : Image} {b : Word} (hc : CodeAt im b dualEntry) (i : Nat) :
    (b + BitVec.ofNat 64 (4 * i)) &&& ~~~1#64 = b + BitVec.ofNat 64 (4 * i) :=
  bv_and_not_one_of_even (by
    have ha := hc.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
private def uwP := WDp.Dual.core.take 6
private def uwQ := (WDp.Dual.core.drop 6).take 11
private def uwA := (WDp.Dual.core.drop 17).take 5
private def uwB := (WDp.Dual.core.drop 22).take 1
private def uwC := (WDp.Dual.core.drop 23).take 1
private def uwD := (WDp.Dual.core.drop 24).take 7
private def uwF := (WDp.Dual.core.drop 31).take 3
private def uwG := (WDp.Dual.core.drop 35).take 5
private def uwH := (WDp.Dual.core.drop 41).take 9
private def uwR := (WDp.Dual.core.drop 51).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
private theorem cSub {im : Image} {b : Word} (hc : CodeAt im b dualCore) (i n : Nat)
    (h : i + n ≤ 58) (heq : (dualCore.drop i).take n = (WDp.Dual.core.drop i).take n) :
    CodeAt im (b + BitVec.ofNat 64 (4 * i)) ((WDp.Dual.core.drop i).take n) := by
  have sub := CodeAt.sub hc i n (by rw [dualCore_len]; exact h)
  rwa [heq] at sub
section
variable {image : Image} {b : Word} (hc : CodeAt image b dualCore) (s : MachineState)
include hc
private theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) :
    ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
      t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
      t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧
      t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧ t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧
      t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) :=
    fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have hcP : CodeAt image b uwP := by
    have a := cSub hc 0 6 (by decide) (by decide +kernel)
    rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at a
  have h := symRun_reloc uwPs uwPi hcP s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a =
      if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else
      if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else
      if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self; simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by
      rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)),
        if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) :=
      fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)),
        if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)),
        if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]
private theorem uwQ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (u : Bool)
    (h10 : s.getReg .x10 = WDp.Dual.packed u) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
      t.getReg .x8 = BitVec.ofNat 64 (WDp.Dual.addr .left 11 0) ∧
      t.getReg .x9 = BitVec.ofNat 64 (WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (HT0.len u) ∧
      t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
      t.getReg .x16 = BitVec.ofNat 64 (WDp.Dual.addr .left 11 0) ∧
      t.getReg .x17 = BitVec.ofNat 64 (WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) 0) ∧
      RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwQs uwQi (cSub hc 6 11 (by decide) (by decide +kernel)) s hpc
    (by simp [Result.obligs, uwQs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10] <;>
    clear h h10 <;> cases u <;> decide
private theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) {r x y : Nat}
    (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧
      t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (cSub hc 17 5 (by decide) (by decide +kernel)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true
      then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 22) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x7 =
      s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x28 =
      rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x15 =
      s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ :=
    SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hst : uwAs.res.steps = 5 ∧ uwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7; rw [h8, h9, e28] at g28; rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_reloc uwBs uwBi (cSub hc 22 1 (by decide) (by decide +kernel)) t p (by simp [Result.obligs, uwBs.res, Oblig.all])
  have p' : (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then b + BitVec.ofNat 64 (4 * 24) else b + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hst : uwBs.res.steps = 1 ∧ uwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_reloc uwCs uwCi (cSub hc 23 1 (by decide) (by decide +kernel)) u p' (by simp [Result.obligs, uwCs.res, Oblig.all])
    have p2 : (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hst : uwCs.res.steps = 1 ∧ uwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]; by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
    · rw [if_pos c3, if_pos (by omega)]
    · rw [if_neg c3, if_neg (by omega)]
  · rw [if_pos (bne_iff_ne.2 (ofNat_ne (by omega) (by omega) c2))] at p'
    exact ⟨u, _, _, by omega, by omega, h.trans h', by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩
private theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧
      t.getReg .x9 = s.getReg .x9 - 8#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧
      t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (cSub hc 24 7 (by decide) (by decide +kernel)) s hpc
    (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]; exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]; exact hs.2
private theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 31)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (cSub hc 31 3 (by decide) (by decide +kernel)) s hpc
    (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧
      t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
      RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (cSub hc 35 5 (by decide) (by decide +kernel)) s hpc
    (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) (u : Bool)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (HT0.len u)) :
    ∃ t, Steps image s 9 12 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 50) ∧
      t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
      t.getReg .x30 = BitVec.ofNat 64 (WDp.Dual.slide (WDp.Dual.side u) (HT0.len u - 1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (WDp.Dual.mult (WDp.Dual.side u)) ∧
      RegsPreserved [.x10, .x11, .x14, .x16, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (cSub hc 41 9 (by decide) (by decide +kernel)) s hpc
    (by simp [Result.obligs, uwHs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwHs.res, RegFile.get, E.eval, BinOp.eval, h18] <;>
    clear h h18 <;> cases u <;> decide
private theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 51)) {S : Nat} (hS : S % 8 = 0)
    (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧
      t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧
      t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (cSub hc 51 6 (by decide) (by decide +kernel)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := ret_at hc 57 (by decide +kernel)
    (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 51) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, MachineState.getReg_setPC.trans (e 48),
    MachineState.getReg_setPC.trans (congrArg s.getMem (e 8)),
    MachineState.getReg_setPC.trans (congrArg s.getMem (e 16)),
    MachineState.getReg_setPC.trans (congrArg s.getMem (e 24)),
    MachineState.getReg_setPC.trans (congrArg s.getMem (e 32)),
    fun r hr => MachineState.getReg_setPC.trans
      (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr),
    SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end
private theorem core_run {image : Image} {b : Word} (hc : CodeAt image b dualCore) (u : Bool) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    WDp.Dual.Table s .left → WDp.Dual.Table s (WDp.Dual.side u) →
    r < ∑ j ∈ Finset.range fuel, WDp.Dual.sc u (d + j) → r < 2 ^ 128 →
    d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (WDp.Dual.addr .left 11 d) →
    s.getReg .x9 = BitVec.ofNat 64 (WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (WDp.Dual.sc u) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (WDp.Dual.addr .left 11 x.1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl, ht, hp, _, hg, hV⟩ := WDp.Dual.dims u
    obtain ⟨_, _, _, _, lb, ll, la, _⟩ := WDp.Dual.layout .left 11 (by decide)
    obtain ⟨_, _, _, _, rb, rl, ra, _⟩ := WDp.Dual.layout (WDp.Dual.side u) (HT0.len u) hl.ge
    have he : WDp.Dual.addr .left 11 d + 8 ≤ 2 ^ 24 ∧ WDp.Dual.addr .left 11 d % 8 = 0 ∧
        WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧
        WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧
        8 ≤ WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) (HT0.target u - d) := by
      unfold WDp.Dual.addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc
      (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _)
      (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _)
      (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by rw [h9]; have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm); rw [hp] at e; exact e)
      h11 h12
    change t1.pc = if r < WDp.Dual.sc u d then _ else _ at p1
    by_cases hlt : r < WDp.Dual.sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1; rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12,
        (r1 _ (by decide)).trans h8, (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (WDp.Dual.sc u) fuel (d + 1) (r - WDp.Dual.sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := WDp.Dual.sc u d) (by omega) hr128
        ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - WDp.Dual.sc u d) t2 p2
        (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold WDp.Dual.addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold WDp.Dual.addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
theorem dual_unrank_run {image : Image}
    (hdiv : CodeAt image 0x1994#64 CODE_divmod_128_64)
    (hc : CodeAt image corePC dualCore)
    (hh : CodeAt image 0x1d18#64 halfCode)
    (s : MachineState) (hpc : s.pc = corePC) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (hlo : (s.getReg .x2).toNat ≤ WDp.Dual.base)
    (hdp : WDp.Dual.Table s .left) (hdr : WDp.Dual.Table s (WDp.Dual.side u)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = WDp.Dual.packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 716 + 37 * (11 + HT0.len u) + 27 * HT0.target u ∧
      Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (WDp.Dual.result u rk) (11 + HT0.len u) := by
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := WDp.Dual.dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := WDp.Dual.split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by
    intro j; refine (count_le ..).trans_lt ?_; cases u <;> decide
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {a : WDp.Dual.Side} (h : WDp.Dual.Table s a) : WDp.Dual.Table t0 a := by
    intro k hk x hx
    obtain ⟨_, hsi, _, hV, _⟩ := WDp.Dual.limits a k hk
    have low : WDp.Dual.base ≤ WDp.Dual.start a k := by unfold WDp.Dual.start; omega
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold WDp.Dual.addr; omega)]
      simp only; unfold WDp.Dual.addr; omega)]
    exact h k hk x hx
  have d0 := keep hdp
  have dr := keep hdr
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := core_run hc u (HT0.target u + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx)
    ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (WDp.Dual.sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_at hc 34 (w := 0x938fa0ef#32) (by decide +kernel) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hdiv t4
    (by rw [p4]; rfl) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_even hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_at hc 40 (w := 0xca4fa0ef#32) (by decide +kernel) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (WDp.Dual.slide .left (11 - 1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (WDp.Dual.mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (WDp.Dual.addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := WDp.Dual.half_run hh .left 11 x.1 (x.2 / R) 0x1260 t7
    (by rw [p7]; rfl) (by decide) (by decide) (by decide) (by change x.1 ≤ 448; omega)
    (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14) b16' b30' b31'
  rw [n1, bv_ret_even hc] at p8
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide),
      r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, u30, u31, r9, m9⟩ := uwH_run hc t8 p8 u k18
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_at hc 50 (w := 0xc7cfa0ef#32) (by decide +kernel) rfl t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved WDp.Dual.midClob t2 t8 :=
    (((((r3.trans r4 (c := WDp.Dual.midClob) (by decide) (by decide)).trans r5 (c := WDp.Dual.midClob) (by decide) (by decide)).trans r6
      (c := WDp.Dual.midClob) (by decide) (by decide)).trans r7 (c := WDp.Dual.midClob) (by decide) (by decide)).trans r8
      (c := WDp.Dual.midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have o30' := (r10 .x30 (by decide)).trans u30
  have o31' := (r10 .x31 (by decide)).trans u31
  have noSlide (x : Nat) : WDp.Dual.cursor (WDp.Dual.side u) (HT0.len u) x =
      WDp.Dual.addr (WDp.Dual.side u) (HT0.len u) x := by
    have e : WDp.Dual.slide (WDp.Dual.side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [WDp.Dual.cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (WDp.Dual.cursor (WDp.Dual.side u) (HT0.len u) 0) := by
    rw [noSlide]
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := WDp.Dual.half_run hh (WDp.Dual.side u)
    (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (by rw [p10]; rfl) (by omega) (by omega) hl.ge (by omega)
    (fun k hk y hy => by
      obtain ⟨hpl, hsi, _, hV, _⟩ := WDp.Dual.limits (WDp.Dual.side u) k hk
      rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold WDp.Dual.addr; omega)]; unfold WDp.Dual.addr; omega)]
      exact dr k hk y hy)
    (by rw [hp, hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19))
    (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13))
    ((r10 _ (by decide)).trans (u14.trans k18)) o16' o30' o31'
  rw [hp] at dg11
  rw [v1, bv_ret_even hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11.getMem a = t0.getMem a :=
    fun a ha => by rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved WDp.Dual.midClob t0 t11 :=
    ((((r1.trans r2 (c := WDp.Dual.midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9
      (c := WDp.Dual.midClob) (by decide) (by decide)).trans r10 (c := WDp.Dual.midClob) (by decide) (by decide)).trans r11
      (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ (BitVec.ofNat 64 (S + j)).toNat :=
    fun j hj => by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [WDp.Dual.midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, WDp.Dual.result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show WDp.Dual.plain WDp.Dual.Side.left = 0 from rfl] at dg8
    dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega
/-! ### 4. Relocated `dualEntry` @ `0x7094` calling `dualCore` @ `0x7810` -/
private def dxPush := (WDp.Dual.entry.drop 0).take 2
private def dxCmp := (WDp.Dual.entry.drop 2).take 7
private def dxAdjust := (WDp.Dual.entry.drop 9).take 3
private def dxStore := (WDp.Dual.entry.drop 13).take 3
private def dxJump := (WDp.Dual.entry.drop 16).take 1
private def dxDirect := (WDp.Dual.entry.drop 17).take 1
private def dxRotate := (WDp.Dual.entry.drop 19).take 19
private def dxPop := (WDp.Dual.entry.drop 38).take 2
shrincs_block dxPushs := symRun {} dxPush 0x1000#64 40
shrincs_block dxCmps := symRun {} dxCmp 0x1000#64 40
shrincs_block dxAdjusts := symRun {} dxAdjust 0x1000#64 40
shrincs_block dxStores := symRun {} dxStore 0x1000#64 40
shrincs_block dxJumps := symRun {} dxJump 0x1000#64 40
shrincs_block dxDirects := symRun {} dxDirect 0x1000#64 40
shrincs_block dxRotates := symRun {} dxRotate 0x1000#64 40
shrincs_block dxPops := symRun {} dxPop 0x1000#64 40
private theorem dxPushi : allPcIndep dxPush = true := rfl
private theorem dxCmpi : allPcIndep dxCmp = true := rfl
private theorem dxAdjusti : allPcIndep dxAdjust = true := rfl
private theorem dxStorei : allPcIndep dxStore = true := rfl
private theorem dxJumpi : allPcIndep dxJump = true := rfl
private theorem dxDirecti : allPcIndep dxDirect = true := rfl
private theorem dxRotatei : allPcIndep dxRotate = true := rfl
private theorem dxPopi : allPcIndep dxPop = true := rfl
private theorem eSub {im : Image} {p : Word} (hc : CodeAt im p dualEntry) (i n : Nat)
    (h : i + n ≤ 41) (heq : (dualEntry.drop i).take n = (WDp.Dual.entry.drop i).take n) :
    CodeAt im (p + BitVec.ofNat 64 (4 * i)) ((WDp.Dual.entry.drop i).take n) := by
  have sub := CodeAt.sub hc i n (by rw [dualEntry_len]; exact h)
  rwa [heq] at sub
theorem dual_decoded {image : Image}
    (hdiv : CodeAt image 0x1994#64 CODE_divmod_128_64)
    (hcore : CodeAt image corePC dualCore)
    (hh : CodeAt image 0x1d18#64 halfCode)
    (hc : CodeAt image entryPC dualEntry)
    (s : MachineState) (hpc : s.pc = entryPC)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : DataAt WDp.Dual.metadata metaBase s) (hdata : DataAt WDp.Dual.block WDp.Dual.base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10835 ∧ cyc ≤ 13624 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨halign, hs, hm⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 16 := ⟨_, (Nat.sub_add_cancel (by omega : 16 ≤ (s.getReg .x2).toNat)).symm⟩
  have e : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 S := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv_add_neg_imm (by omega), hS, Nat.add_sub_cancel]
  have hcPush : CodeAt image entryPC dxPush := by
    have a := eSub hc 0 2 (by decide) (by decide +kernel)
    rwa [show entryPC + BitVec.ofNat 64 (4 * 0) = entryPC from BitVec.add_zero _] at a
  have e0 := symRun_reloc dxPushs dxPushi hcPush s hpc (by
    simp only [Result.obligs, dxPushs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e]
    exact valid8 (by omega) (by omega))
  let s0 := dxPushs.res.st.toState s (dxPushs.res.pc.eval s + (entryPC - 0x1000#64))
  have p0 : s0.pc = entryPC + BitVec.ofNat 64 (4 * 2) := bv_reloc_eq entryPC _ _ rfl
  have a2 : s0.getReg .x2 = BitVec.ofNat 64 S := e
  have r0 : RegsPreserved [.x2] s s0 := SymState.regsPreserved rfl s _
  have m0 : MemEqOutside [(S, S + 16)] s s0 := fun a ha => by
    have := ha _ List.mem_cons_self; simp only at this
    have hn : a ≠ BitVec.ofNat 64 S := by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)] at this; omega
    simp [s0, SymState.toState_getMem, dxPushs.res, memEval, Addr.eval, E.eval, e, hn]
  have saved : s0.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
    simp [s0, SymState.toState_getMem, dxPushs.res, memEval, Addr.eval, E.eval, e]
  have keep (d : List Byte) (z : Nat) (hz : metaBase ≤ z) (hd : z + d.length ≤ 2 ^ 24)
      (loaded : DataAt d z s) : DataAt d z s0 := fun j hj => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]
    exact loaded _ hj
  have hparams := WDp.Dual.meta_ok (keep _ _ le_rfl (by rw [WDp.Dual.metadata_len]; decide) hmeta)
  have blk := keep _ _ (by decide : metaBase ≤ WDp.Dual.base) (by rw [WDp.Dual.block_len]; decide) hdata
  have s0_11 := (r0 _ (by decide)).trans h11
  have s0_12 := (r0 _ (by decide)).trans h12
  have eCmp := symRun_reloc dxCmps dxCmpi (eSub hc 2 7 (by decide) (by decide +kernel)) s0 p0
    (by simp only [Result.obligs, dxCmps.res, Oblig.all])
  let q := dxCmps.res.st.toState s0 (dxCmps.res.pc.eval s0 + (entryPC + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have h6 : s0.getMem 0xfea4c0#64 = low regular := hparams.a
  have h7 : s0.getMem 0xfea4c8#64 = high regular := hparams.b
  have ev : (s0.getReg .x12).ult (s0.getMem 0xfea4c8#64 +
      (if (s0.getReg .x11).ult (s0.getMem 0xfea4c0#64) = true then (1 : Word) else 0)) = !WDp.Dual.tailRank i := by
    rw [h6, h7, s0_11, s0_12]; exact WDp.Dual.dispatch i hi
  have pq : q.pc = (if WDp.Dual.tailRank i then entryPC + BitVec.ofNat 64 (4 * 9) else entryPC + BitVec.ofNat 64 (4 * 17)) := by
    have eq := br_pc (b := entryPC) (off := 8#64) (x := 4156#64) (y := 4124#64)
      (dx := 68#64) (dy := 36#64) ev (by decide) (by decide)
    cases ht : WDp.Dual.tailRank i <;> rw [ht] at eq <;> exact eq
  have rq : RegsPreserved [.x5, .x6, .x7, .x28] s0 q := SymState.regsPreserved rfl s0 _
  have mq : ∀ a, q.getMem a = s0.getMem a := SymState.memEq_of_nil rfl s0 _
  have hq5 : q.getReg .x5 = 0xfea4c0#64 := rfl
  have hq6 : q.getReg .x6 = low regular := by
    have : q.getReg .x6 = s0.getMem 0xfea4c0#64 := by
      simp only [q, SymState.toState_getReg, dxCmps.res, RegFile.get, E.eval, BinOp.eval]
    exact this.trans h6
  have hq7 : q.getReg .x7 = WDp.Dual.adjusted i := by
    have : q.getReg .x7 = s0.getMem 0xfea4c8#64 +
        (if (s0.getReg .x11).ult (s0.getMem 0xfea4c0#64) = true then (1 : Word) else 0) := by
      simp only [q, SymState.toState_getReg, dxCmps.res, RegFile.get, E.eval, BinOp.eval]; rfl
    rw [this, h6, h7, s0_11]; unfold WDp.Dual.adjusted; rfl
  have q11 := (rq .x11 (by decide)).trans s0_11
  have q12 := (rq .x12 (by decide)).trans s0_12
  have sel : ∃ s1 k1, k1 ≤ 10 ∧ Steps image s0 k1 k1 s1 ∧
      s1.pc = entryPC + BitVec.ofNat 64 (4 * WDp.Dual.callIndex (WDp.Dual.tailRank i)) ∧
      s1.getReg .x10 = WDp.Dual.packed (WDp.Dual.tailRank i) ∧
      s1.getReg .x11 = low (WDp.Dual.localRank i) ∧
      s1.getReg .x12 = high (WDp.Dual.localRank i) ∧
      RegsPreserved WDp.Dual.preClob s0 s1 ∧ ∀ a, s1.getMem a = s0.getMem a := by
    cases hu : WDp.Dual.tailRank i with
    | false =>
      rw [hu, if_neg (by decide)] at pq
      have ht := symRun_reloc dxDirects dxDirecti (eSub hc 17 1 (by decide) (by decide +kernel)) q pq
        (by simp only [Result.obligs, dxDirects.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hq5]; decide +kernel)
      have rt : RegsPreserved [.x10] q _ :=
        SymState.regsPreserved (st := dxDirects.res.st) rfl q (dxDirects.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      have mt := SymState.memEq_of_nil (st := dxDirects.res.st) rfl q
        (dxDirects.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      have t10 : (dxDirects.res.st.toState q (dxDirects.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x10 = WDp.Dual.packed false := by
        simp only [SymState.toState_getReg, dxDirects.res, RegFile.get, E.eval, BinOp.eval, hq5, mq]
        exact hparams.c
      rw [show WDp.Dual.localRank i = i by rw [WDp.Dual.localRank, if_neg (by rw [hu]; decide)]]
      exact ⟨_, 8, by decide, eCmp.trans ht,
        bv_reloc_off entryPC _ _ _ (by simp [dxDirects.res, E.eval]; rfl),
        t10, (rt _ (by decide)).trans q11, (rt _ (by decide)).trans q12,
        rq.trans rt (by decide) (by decide), fun a => (mt a).trans (mq a)⟩
    | true =>
      rw [hu, if_pos rfl] at pq
      have ht := symRun_reloc dxAdjusts dxAdjusti (eSub hc 9 3 (by decide) (by decide +kernel)) q pq
        (by simp only [Result.obligs, dxAdjusts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hq5]; decide +kernel)
      have rt : RegsPreserved [.x10, .x11, .x12] q _ :=
        SymState.regsPreserved (st := dxAdjusts.res.st) rfl q (dxAdjusts.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
      have mt := SymState.memEq_of_nil (st := dxAdjusts.res.st) rfl q
        (dxAdjusts.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
      exact ⟨_, 10, by decide, eCmp.trans ht,
        bv_reloc_off entryPC _ _ _ (by simp [dxAdjusts.res, E.eval]; rfl),
        by simp only [SymState.toState_getReg, dxAdjusts.res, RegFile.get, E.eval, BinOp.eval, hq5, mq]; exact hparams.d,
        by simp only [SymState.toState_getReg, dxAdjusts.res, RegFile.get, E.eval, BinOp.eval, q11, hq6]; exact (WDp.Dual.subtract i hi hu).1,
        by simp only [SymState.toState_getReg, dxAdjusts.res, RegFile.get, E.eval, BinOp.eval, q12, hq7]; exact (WDp.Dual.subtract i hi hu).2,
        rq.trans rt (by decide) (by decide), fun a => (mt a).trans (mq a)⟩
  obtain ⟨s1, k1, hk1, e1, p1, t10, t11, t12, r1, m1⟩ := sel
  have inv : ∃ s2, Steps image s1 1 1 s2 ∧ s2.pc = corePC ∧
      s2.getReg .x1 = entryPC + BitVec.ofNat 64 (4 * (WDp.Dual.callIndex (WDp.Dual.tailRank i) + 1)) ∧
      RegsPreserved [.x1] s1 s2 ∧ ∀ a, s2.getMem a = s1.getMem a := by
    cases hu : WDp.Dual.tailRank i with
    | false =>
      rw [hu] at p1
      obtain ⟨t, h, p, a, r, m⟩ := call_at hc 18 (w := 0x6f8000ef#32) (by decide +kernel) rfl s1 p1
      exact ⟨t, h, by rw [p]; rfl, a, r, m⟩
    | true =>
      rw [hu] at p1
      obtain ⟨t, h, p, a, r, m⟩ := call_at hc 12 (w := 0x710000ef#32) (by decide +kernel) rfl s1 p1
      exact ⟨t, h, by rw [p]; rfl, a, r, m⟩
  obtain ⟨s2, e2, p2, u1, r2, m2⟩ := inv
  have u2 : s2.getReg .x2 = BitVec.ofNat 64 S := by rw [r2 .x2 (by decide), r1 .x2 (by decide), a2]
  have sp2 : (s2.getReg .x2).toNat = S := by rw [u2, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
  have ds : DataAt WDp.Dual.block WDp.Dual.base s2 := fun j hj => by rw [m2, m1]; exact blk j hj
  obtain ⟨s3, k3, c3, hk3, hc3, e3, ⟨p3, r3, m3⟩, hd3⟩ :=
    dual_unrank_run hdiv hcore hh s2 p2 (WDp.Dual.tailRank i) (WDp.Dual.localRank i)
      (WDp.Dual.local_valid i hi)
      (by exact le_trans (show (s2.getReg .x2).toNat ≤ metaBase by omega) (by decide))
      (WDp.Dual.table_of_bytes ds _) (WDp.Dual.table_of_bytes ds _)
      (by unfold StackOK; rw [sp2]; omega)
      ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1, bv_ret_even_e hc] at p3
  have fin : ∃ s4 k4, k4 ≤ 19 ∧ Steps image s3 k4 k4 s4 ∧
      s4.pc = entryPC + BitVec.ofNat 64 (4 * 38) ∧ WDp.Dual.Restore (WDp.Dual.tailRank i) s3 s4 := by
    cases hu : WDp.Dual.tailRank i with
    | false =>
      rw [hu] at p3
      have h := symRun_reloc dxRotates dxRotatei (eSub hc 19 19 (by decide) (by decide +kernel)) s3 p3
        (by simp only [Result.obligs, dxRotates.res, Oblig.all])
      refine ⟨_, 19, by decide, h, bv_reloc_off entryPC _ _ _ (by simp [dxRotates.res, E.eval]),
        SymState.regsPreserved rfl s3 _, ?_, ?_⟩
      · intro a ha
        have hn := ha _ List.mem_cons_self; simp only at hn
        change (if a = 4864#64 then s3.getMem 4800#64 else
          if a = 4856#64 then s3.getMem 4864#64 else
          if a = 4848#64 then s3.getMem 4856#64 else
          if a = 4840#64 then s3.getMem 4848#64 else
          if a = 4832#64 then s3.getMem 4840#64 else
          if a = 4824#64 then s3.getMem 4832#64 else
          if a = 4816#64 then s3.getMem 4824#64 else
          if a = 4808#64 then s3.getMem 4816#64 else
          if a = 4800#64 then s3.getMem 4808#64 else s3.getMem a) = s3.getMem a
        have ne (x : Word) (hx : 4704 ≤ x.toNat ∧ x.toNat < 4872) : a ≠ x := by rintro rfl; omega
        rw [if_neg (ne 4864#64 (by decide)), if_neg (ne 4856#64 (by decide)),
          if_neg (ne 4848#64 (by decide)), if_neg (ne 4840#64 (by decide)),
          if_neg (ne 4832#64 (by decide)), if_neg (ne 4824#64 (by decide)),
          if_neg (ne 4816#64 (by decide)), if_neg (ne 4808#64 (by decide)),
          if_neg (ne 4800#64 (by decide))]
      · intro c hc'; interval_cases c <;> rfl
    | true =>
      rw [hu] at p3
      have h := symRun_reloc dxStores dxStorei (eSub hc 13 3 (by decide) (by decide +kernel)) s3 p3
        (by simp only [Result.obligs, dxStores.res, Oblig.all])
      have hj := symRun_reloc dxJumps dxJumpi (eSub hc 16 1 (by decide) (by decide +kernel))
        (dxStores.res.st.toState s3 (dxStores.res.pc.eval s3 + (entryPC + BitVec.ofNat 64 (4 * 13) - 0x1000#64)))
        (bv_reloc_off entryPC _ _ _ (by simp [dxStores.res, E.eval]))
        (by simp only [Result.obligs, dxJumps.res, Oblig.all])
      refine ⟨_, 4, by decide, h.trans hj, bv_reloc_off entryPC _ _ _ (by simp [dxJumps.res, E.eval]), ?_, ?_, ?_⟩
      · intro j hj'
        exact (SymState.regsPreserved (st := dxJumps.res.st) (clob := [.x5, .x6, .x7]) rfl _ _ j hj').trans
          (SymState.regsPreserved (st := dxStores.res.st) (clob := [.x5, .x6, .x7]) rfl _ _ j hj')
      · intro a ha
        have hn := ha _ List.mem_cons_self; simp only at hn
        change (if a = 4864#64 then 53#64 else s3.getMem a) = s3.getMem a
        have ne (x : Word) (hx : 4704 ≤ x.toNat ∧ x.toNat < 4872) : a ≠ x := by rintro rfl; omega
        rw [if_neg (ne 4864#64 (by decide))]
      · intro c hc'; interval_cases c <;> rfl
  obtain ⟨s4, k4, hk4, e4, p4, h4⟩ := fin
  have hd4 := WDp.Dual.restored i hi h4 hd3
  obtain ⟨r4, m4, -⟩ := h4
  have h2 : s4.getReg .x2 = BitVec.ofNat 64 S := by rw [r4 .x2 (by decide), r3 .x2 (by decide), u2]
  have hpop := symRun_reloc dxPops dxPopi (eSub hc 38 2 (by decide) (by decide +kernel)) s4 p4
    (by simp only [Result.obligs, dxPops.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, BitVec.add_zero]
        exact valid8 (by omega) (by omega))
  have hret := ret_at hc 40 (by decide +kernel)
    (dxPops.res.st.toState s4 (dxPops.res.pc.eval s4 + (entryPC + BitVec.ofNat 64 (4 * 38) - 0x1000#64)))
    (bv_reloc_off entryPC _ _ _ (by simp [dxPops.res, E.eval]))
  let s5 := (dxPops.res.st.toState s4 (dxPops.res.pc.eval s4 + (entryPC + BitVec.ofNat 64 (4 * 38) - 0x1000#64))).setPC
    ((dxPops.res.st.toState s4 (dxPops.res.pc.eval s4 + (entryPC + BitVec.ofNat 64 (4 * 38) - 0x1000#64))).getReg .x1 &&& ~~~1#64)
  have p5 : s5.pc = s4.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 := by change _ = _; rw [← h2]; rfl
  have v2 : s5.getReg .x2 = BitVec.ofNat 64 (S + 16) :=
    MachineState.getReg_setPC.trans (by change s4.getReg .x2 + 16#64 = _; rw [h2]; exact ofNat_add S 16)
  have r5 : RegsPreserved [.x1, .x2] s4 s5 := fun r hr =>
    MachineState.getReg_setPC.trans (SymState.regsPreserved (clob := [.x1, .x2]) rfl s4 _ r hr)
  have m5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
  have hg := (WDp.Dual.dims (WDp.Dual.tailRank i)).2.2.2.2
  have frame (a : Word) (ha : a.toNat < 0x1260 ∨ 0x1308 ≤ a.toNat)
      (hb : a.toNat < S - 48 ∨ S ≤ a.toNat) : s4.getMem a = s0.getMem a := by
    rw [m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha),
        m3 _ (fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; omega
          · rw [List.mem_singleton.1 hq]; simp only [stk, sp2]; exact hb), m2, m1]
  refine ⟨s5, _, _, ?_, ?_, ((((e0.trans e1).trans e2).trans e3).trans e4).trans (hpop.trans hret),
    ⟨?_, fun a ha => ?_, fun a ha => ?_⟩, fun j hj => ?_⟩
  · change dxPushs.res.steps + k1 + 1 + k3 + k4 + (dxPops.res.steps + 1) ≤ 10835
    have hps : dxPushs.res.steps = 2 := rfl
    have hpo : dxPops.res.steps = 2 := rfl
    omega
  · change dxPushs.res.cycles + k1 + 1 + c3 + k4 + (dxPops.res.cycles + 1) ≤ 13624
    have hps : dxPushs.res.cycles = 2 := rfl
    have hpo : dxPops.res.cycles = 2 := rfl
    omega
  · rw [p5, frame _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega), saved]
  · by_cases h : a = .x2
    · rw [h, v2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have na : a ∉ [.x5, .x6, .x7] := fun e => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl | rfl <;> exact ha (by decide)
    have nb : a ∉ WDp.Dual.preClob := fun e => by
      simp only [WDp.Dual.preClob, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha (by decide)
    rw [r5 a (by simp [h, n]), r4 a na, r3 a ha, r2 a (by simp [n]), r1 a nb, r0 a (by simp [h])]
  · have out := ha _ List.mem_cons_self
    have st := ha (stk s 64) (by simp)
    simp only [stk, hS] at st
    rw [m5, frame _ out (by omega), m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq]; simp only; omega)]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.Mid.SignPack
