import ShrincsGolfCandidate.Match.Machine.CodeWDigB
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignCore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit regular)
open WDp (ofNat_add ofNat_ult sub_imm br_pc valid8 ofNat_ne call_run
  count count_lt64 count_le sum_shift digits)
open WDp.Dual (Side start low high packed side addr cursor slide mult dims layout limits
  Table sc split_math result
  Params meta_ok metadata metadata_len block block_len metaBase base table_of_bytes
  tailRank localRank local_valid dispatch adjusted subtract Restore restored
  callIndex preClob midClob addr_eq)
open Survive (wotsMetaAddress DataAt halfCode)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
abbrev clipPC  : Word := 0x25b0#64
abbrev entryPC : Word := 0x24e0#64
abbrev corePC  : Word := 0x19dc#64
abbrev divPC   : Word := 0x1994#64
abbrev halfPC  : Word := 0x1d18#64
abbrev resume  : Word := 0x18f8#64
abbrev refuse  : Word := 0x1974#64
def clipCode : List (BitVec 32) := [
  0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0x805ff06f#32,
  0x00ff22b7#32, 0x5882b303#32, 0x5902b383#32, 0x0065be33#32,
  0x01c383b3#32, 0x00766463#32, 0x07c08093#32, 0xf05ff06f#32]
def entry : List (BitVec 32) :=
  WDp.Dual.entry.take 12 ++ [0xcccff0ef#32] ++
  (WDp.Dual.entry.drop 13).take 5 ++ [0xcb4ff0ef#32] ++
  WDp.Dual.entry.drop 19
def core : List (BitVec 32) :=
  WDp.Dual.core.take 34 ++ [0xf31ff0ef#32] ++
  (WDp.Dual.core.drop 35).take 5 ++ [0x29c000ef#32] ++
  (WDp.Dual.core.drop 41).take 9 ++ [0x274000ef#32] ++
  WDp.Dual.core.drop 51
theorem clip_len  : clipCode.length = 12 := by decide +kernel
theorem entry_len : entry.length = 41 := by decide +kernel
theorem core_len  : core.length = 58 := by decide +kernel
structure At (image : Image) : Prop where
  divmod_128_64 : CodeAt image divPC CODE_divmod_128_64
  unrank_wots   : CodeAt image corePC core
  unrank_half   : CodeAt image halfPC halfCode
private abbrev clP (n : Nat) := clipPC + BitVec.ofNat 64 (4 * n)
private abbrev clF (a b : Nat) := (clipCode.drop a).take b
shrincs_block clFirst3 := symRun {} (clF 0 3) (clP 0) 12
shrincs_block clNormal := symRun {} (clF 3 1) (clP 3) 12
shrincs_block clCmp6   := symRun {} (clF 4 6) (clP 4) 12
shrincs_block clExtra2 := symRun {} (clF 10 2) (clP 10) 12
shrincs_block clEnd1   := symRun {} (clF 11 1) (clP 11) 12
theorem layer {image : Image} (hc : CodeAt image clipPC clipCode) (s : MachineState) (hp : s.pc = clipPC)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if l.val = 0 then clP 4 else clP 3) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound clFirst3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs, clFirst3.res, Oblig.all])
  refine ⟨_, h, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, clFirst3.res, E.eval, CmpOp.eval, hx]
  fin_cases l <;> decide
theorem higher {image : Image} (hc : CodeAt image clipPC clipCode) (s : MachineState) (hp : s.pc = clipPC)
    (l : Fin 4) (hl : l.val ≠ 0) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1994#64 + WOTS_unrank_wots ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, h, p, r, m⟩ := layer hc s hp l hx
  rw [if_neg hl] at p
  have f := symRun_sound clNormal (CodeAt.sub hc 3 1 (by decide)) u p
    (by simp only [Result.obligs, clNormal.res, Oblig.all])
  have rr : RegsPreserved [.x5] u (clNormal.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_, h.trans f, rfl, fun x a => (rr x a).trans (r x a),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
theorem check {image : Image} (hc : CodeAt image clipPC clipCode) (s : MachineState) (hp : s.pc = clP 4)
    (i : Nat) (hi : i < N_HTX 0) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if i < goodLimit then clP 11 else clP 10) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound clCmp6 (CodeAt.sub hc 4 6 (by decide)) s hp
    (by simp only [Result.obligs, clCmp6.res, Oblig.all])
  refine ⟨_, h, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change (if (s.getReg .x12).ult (s.getMem 0xff2590#64 +
      (if (s.getReg .x11).ult (s.getMem 0xff2588#64) = true then (1 : Word) else 0))
        = true then clP 11 else clP 10) = _
  simp only [h12, h11, hm.1, hm.2, Mid.Clip.rank_test i hi, decide_eq_true_eq]
theorem clipped {image : Image} (hc : CodeAt image clipPC clipCode) (s : MachineState) (hp : s.pc = clipPC)
    (h1 : s.getReg .x1 = resume) (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = entryPC ∧
      t.getReg .x1 = (if i < goodLimit then resume else refuse) ∧
      RegsPreserved Mid.Clip.clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a, sa, pa, ra, ma⟩ := layer hc s hp 0 hx
  change a.pc = clP 4 at pa
  obtain ⟨b, sb, pb, rb, mb⟩ := check hc a pa i hi
    ⟨(ma _).trans hm.1, (ma _).trans hm.2⟩
    ((ra _ (by decide)).trans h11) ((ra _ (by decide)).trans h12)
  have b1 := (rb .x1 (by decide)).trans ((ra _ (by decide)).trans h1)
  have r : RegsPreserved Mid.Clip.clob s b := ra.trans rb (by decide) (by decide)
  by_cases e : i < goodLimit
  · rw [if_pos e] at pb
    have sc := symRun_sound clEnd1 (CodeAt.sub hc 11 1 (by decide)) b pb
      (by simp only [Result.obligs, clEnd1.res, Oblig.all])
    have rc : RegsPreserved Mid.Clip.clob b (clEnd1.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_, 10, by decide, (sa.trans sb).trans sc, rfl, ?_, fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_pos e]; exact b1
  · rw [if_neg e] at pb
    have sc := symRun_sound clExtra2 (CodeAt.sub hc 10 2 (by decide)) b pb
      (by simp only [Result.obligs, clExtra2.res, Oblig.all])
    have rc : RegsPreserved Mid.Clip.clob b (clExtra2.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_, 11, by decide, (sa.trans sb).trans sc, rfl, ?_, fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_neg e]
    change b.getReg .x1 + 124#64 = _
    rw [b1]; rfl
private def uwP := core.take 6
private def uwQ := (core.drop 6).take 11
private def uwA := (core.drop 17).take 5
private def uwB := (core.drop 22).take 1
private def uwC := (core.drop 23).take 1
private def uwD := (core.drop 24).take 7
private def uwF := (core.drop 31).take 3
private def uwG := (core.drop 35).take 5
private def uwH := (core.drop 41).take 9
private def uwR := (core.drop 51).take 6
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
section CoreBlocks
variable {image : Image} {b : Word} (hc : CodeAt image b core) (s : MachineState)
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
  have h := symRun_reloc uwPs uwPi
    (by have h := CodeAt.sub hc 0 6 (by rw [core_len]; decide)
        rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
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
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)),
      if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) :=
      fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 := n 0 (by omega); simp only [Nat.add_zero] at n0
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)),
      if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)),
      if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]
private theorem uwQ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (u : Bool)
    (h10 : s.getReg .x10 = packed u) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 0) ∧
      t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (HT0.len u) ∧ t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
      t.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) ∧
      t.getReg .x17 = BitVec.ofNat 64 (addr (side u) (HT0.len u) 0) ∧
      RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwQs uwQi (CodeAt.sub hc 6 11 (by rw [core_len]; decide)) s hpc
    (by simp [Result.obligs, uwQs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10] <;> clear h h10 <;>
    cases u <;> decide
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
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 17 5 (by rw [core_len]; decide)) s hpc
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
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s
      (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))) :=
    SymState.regsPreserved (st := uwAs.res.st) rfl s _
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
  have h' := symRun_reloc uwBs uwBi (CodeAt.sub hc 22 1 (by rw [core_len]; decide)) t p (by simp [Result.obligs, uwBs.res, Oblig.all])
  have p' : (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then b + BitVec.ofNat 64 (4 * 24) else b + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t
      (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))) :=
    SymState.regsPreserved (st := uwBs.res.st) rfl t _
  have mp' := SymState.memEq_of_nil (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hst : uwBs.res.steps = 1 ∧ uwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_reloc uwCs uwCi (CodeAt.sub hc 23 1 (by rw [core_len]; decide)) u p' (by simp [Result.obligs, uwCs.res, Oblig.all])
    have p2 : (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u
        (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))) :=
      SymState.regsPreserved (st := uwCs.res.st) rfl u _
    have mp2 := SymState.memEq_of_nil (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hst : uwCs.res.steps = 1 ∧ uwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]
    by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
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
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 24 7 (by rw [core_len]; decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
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
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 31 3 (by rw [core_len]; decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧
      t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
      RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 35 5 (by rw [core_len]; decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) (u : Bool)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (HT0.len u)) :
    ∃ t, Steps image s 9 12 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 50) ∧
      t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
      t.getReg .x30 = BitVec.ofNat 64 (slide (side u) (HT0.len u - 1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (mult (side u)) ∧
      RegsPreserved [.x10, .x11, .x14, .x16, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 41 9 (by rw [core_len]; decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwHs.res, RegFile.get, E.eval, BinOp.eval, h18] <;> clear h h18 <;>
    cases u <;> decide
private theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 51)) {S : Nat}
    (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧ t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧
      t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧ t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧
      t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (CodeAt.sub hc 51 6 (by rw [core_len]; decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := Steps.of_ret hc 57 (by decide) (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 51) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr),
    SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end CoreBlocks
private theorem core_run {image : Image} {b : Word} (hc : CodeAt image b core) (u : Bool) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
      Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 →
      d + fuel = HT0.target u + 1 →
      s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
      s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) →
      s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
      let x := find (sc u) fuel d r
      ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
        t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧
        t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
        t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
        RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl, ht, hp, _, hg, hV⟩ := dims u
    obtain ⟨_, _, _, _, lb, ll, la, _⟩ := layout .left 11 (by decide)
    obtain ⟨_, _, _, _, rb, rl, ra, _⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧
        addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧
        addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧
        8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ :=
      cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
        (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _)
        (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _)
        (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
        (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
        (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
        (by rw [h9]; have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm); rw [hp] at e; exact e)
        h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1; rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12,
        (r1 _ (by decide)).trans h8, (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'; rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128
        ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2
        (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
theorem unrank_run {image : Image} (hW : At image) (s : MachineState)
    (hpc : s.pc = corePC) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (hlo : (s.getReg .x2).toNat ≤ base)
    (hdp : Table s .left) (hdr : Table s (side u)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 716 + 37 * (11 + HT0.len u) + 27 * HT0.target u ∧
      Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (result u rk) (11 + HT0.len u) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by intro j; refine (count_le ..).trans_lt ?_; cases u <;> decide
  have hsp' := hsp; obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {a : Side} (h : Table s a) : Table t0 a := by
    intro k hk x hx
    obtain ⟨_, hsi, _, hV, _⟩ := limits a k hk
    have low : base ≤ start a k := by unfold start; omega
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold addr; omega)]; simp only; unfold addr; omega)]
    exact h k hk x hx
  have d0 := keep hdp; have dr := keep hdr
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ :=
    core_run hc u (HT0.target u + 1) 0 rk t1 p1
      (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx)
      ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
      ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0xf31ff0ef#32) (by decide) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0x29c000ef#32) (by decide) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide .left (11 - 1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := WDp.Dual.half_run hh .left 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (by decide)) (by decide) (by decide) (by decide) (by change x.1 ≤ 448; omega)
    (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14) b16' b30' b31'
  rw [n1, bv_ret_align hc] at p8
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide),
      r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, u30, u31, r9, m9⟩ := uwH_run hc t8 p8 u k18
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 50 (w := 0x274000ef#32) (by decide) rfl t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6
      (c := midClob) (by decide) (by decide)).trans r7 (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have o30' := (r10 .x30 (by decide)).trans u30
  have o31' := (r10 .x31 (by decide)).trans u31
  have noSlide (y : Nat) : cursor (side u) (HT0.len u) y = addr (side u) (HT0.len u) y := by
    have e : slide (side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (cursor (side u) (HT0.len u) 0) := by
    rw [noSlide, r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide), r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ :=
    WDp.Dual.half_run hh (side u) (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
      (p10.trans (by decide)) (by omega) (by omega) hl.ge (by omega)
      (fun k hk y hy => by
        obtain ⟨hpl, hsi, _, hV, _⟩ := limits (side u) k hk
        rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold addr; omega)]; unfold addr; omega)]
        exact dr k hk y hy) (by rw [hp, hRd]; exact mm) (by omega) (by omega)
      ((r10 _ (by decide)).trans (u10.trans k19))
      (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
      ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13))
      ((r10 _ (by decide)).trans (u14.trans k18)) o16' o30' o31'
  rw [hp] at dg11; rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9
      (c := midClob) (fun _ h => h) (by decide)).trans r10 (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ (BitVec.ofNat 64 (S + j)).toNat :=
    fun j hj => by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_,
    (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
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
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp); simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show WDp.Dual.plain WDp.Dual.Side.left = 0 from rfl] at dg8; dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega),
        m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega
private def dxPush   := entry.take 2
private def dxCmp    := (entry.drop 2).take 7
private def dxAdjust := (entry.drop 9).take 3
private def dxStore  := (entry.drop 13).take 3
private def dxJump   := (entry.drop 16).take 1
private def dxDirect := (entry.drop 17).take 1
private def dxRotate := (entry.drop 19).take 19
private def dxPop    := (entry.drop 38).take 2
shrincs_block dxPushs   := symRun {} dxPush   0x1000#64 40
shrincs_block dxCmps    := symRun {} dxCmp    0x1000#64 40
shrincs_block dxAdjusts := symRun {} dxAdjust 0x1000#64 40
shrincs_block dxStores  := symRun {} dxStore  0x1000#64 40
shrincs_block dxJumps   := symRun {} dxJump   0x1000#64 40
shrincs_block dxDirects := symRun {} dxDirect 0x1000#64 40
shrincs_block dxRotates := symRun {} dxRotate 0x1000#64 40
shrincs_block dxPops    := symRun {} dxPop    0x1000#64 40
private theorem dxPushi   : allPcIndep dxPush = true := rfl
private theorem dxCmpi    : allPcIndep dxCmp = true := rfl
private theorem dxAdjusti : allPcIndep dxAdjust = true := rfl
private theorem dxStorei  : allPcIndep dxStore = true := rfl
private theorem dxJumpi   : allPcIndep dxJump = true := rfl
private theorem dxDirecti : allPcIndep dxDirect = true := rfl
private theorem dxRotatei : allPcIndep dxRotate = true := rfl
private theorem dxPopi    : allPcIndep dxPop = true := rfl
private theorem push_run {image : Image} (hc : CodeAt image entryPC entry)
    (s : MachineState) (hpc : s.pc = entryPC) (hsp : StackOK s 64) :
    ∃ t S, (s.getReg .x2).toNat = S + 16 ∧ Steps image s 2 2 t ∧
      t.pc = entryPC + BitVec.ofNat 64 (4 * 2) ∧ t.getReg .x2 = BitVec.ofNat 64 S ∧
      RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 16)] s t ∧
      t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 16 := ⟨_, (Nat.sub_add_cancel (by omega : 16 ≤ (s.getReg .x2).toNat)).symm⟩
  have e : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 S := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
      bv_add_neg_imm (by omega), hS, Nat.add_sub_cancel]
  have h := symRun_reloc dxPushs dxPushi
    (by have a := CodeAt.sub hc 0 2 (by rw [entry_len]; decide)
        rwa [show entryPC + BitVec.ofNat 64 (4 * 0) = entryPC from BitVec.add_zero entryPC] at a) s hpc (by
      simp only [Result.obligs, dxPushs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e]
      exact valid8 (by omega) (by omega))
  refine ⟨_, S, hS, h, bv_reloc_eq entryPC _ _ rfl, e, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · intro a ha; have := ha _ List.mem_cons_self; simp only at this
    have hn : a ≠ BitVec.ofNat 64 S := by rintro rfl; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h3; omega)] at this; omega
    simp [SymState.toState_getMem, dxPushs.res, memEval, Addr.eval, E.eval, e, hn]
  · simp [SymState.toState_getMem, dxPushs.res, memEval, Addr.eval, E.eval, e]
private theorem select_run {image : Image} (hc : CodeAt image entryPC entry)
    (s : MachineState) (hpc : s.pc = entryPC + BitVec.ofNat 64 (4 * 2))
    (i : Nat) (hi : i < N_HTX 0) (hm : Params s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 10 ∧ Steps image s k k t ∧
      t.pc = entryPC + BitVec.ofNat 64 (4 * callIndex (tailRank i)) ∧
      t.getReg .x10 = packed (tailRank i) ∧ t.getReg .x11 = low (localRank i) ∧
      t.getReg .x12 = high (localRank i) ∧ RegsPreserved preClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hq := symRun_reloc dxCmps dxCmpi (CodeAt.sub hc 2 7 (by rw [entry_len]; decide)) s hpc
    (by simp only [Result.obligs, dxCmps.res, Oblig.all])
  have ev : (s.getReg .x12).ult (s.getMem 0xfea4c8#64 +
      (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1 : Word) else 0)) = !tailRank i := by
    rw [hm.a, hm.b, h11, h12]; exact dispatch i hi
  set q := dxCmps.res.st.toState s (dxCmps.res.pc.eval s + (entryPC + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have pq : q.pc = if tailRank i then entryPC + BitVec.ofNat 64 (4 * 9) else entryPC + BitVec.ofNat 64 (4 * 17) := by
    have e := br_pc (b := entryPC) (off := 8#64) (x := 4156#64) (y := 4124#64) (dx := 68#64) (dy := 36#64) ev (by decide) (by decide)
    cases ht : tailRank i <;> rw [ht] at e <;> exact e
  have rq : RegsPreserved [.x5, .x6, .x7, .x28] s q := SymState.regsPreserved rfl s _
  have mq : ∀ a, q.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have q5 : q.getReg .x5 = 0xfea4c0#64 := rfl
  have q6 : q.getReg .x6 = low regular := hm.a
  have q7 : q.getReg .x7 = adjusted i := by
    change s.getMem 0xfea4c8#64 + (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1 : Word) else 0) = _
    rw [hm.a, hm.b, h11]; rfl
  have q11 := (rq .x11 (by decide)).trans h11
  have q12 := (rq .x12 (by decide)).trans h12
  have hmq := hm.keep mq
  cases hu : tailRank i with
  | false =>
    rw [hu, if_neg (by decide)] at pq
    have ht := symRun_reloc dxDirects dxDirecti (CodeAt.sub hc 17 1 (by rw [entry_len]; decide)) q pq
      (by simp only [Result.obligs, dxDirects.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q5]; decide +kernel)
    have rt : RegsPreserved [.x10] q (dxDirects.res.st.toState q (dxDirects.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 17) - 0x1000#64))) :=
      SymState.regsPreserved (st := dxDirects.res.st) rfl q _
    have mt : ∀ a, (dxDirects.res.st.toState q (dxDirects.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getMem a = q.getMem a :=
      SymState.memEq_of_nil (st := dxDirects.res.st) rfl q _
    rw [show localRank i = i by rw [localRank, if_neg (by rw [hu]; decide)]]
    exact ⟨_, 8, by decide, hq.trans ht, bv_reloc_off entryPC _ _ _ (by simp [dxDirects.res, E.eval, callIndex]),
      by change q.getMem (q.getReg .x5 + 16#64) = _; rw [q5]; exact hmq.c,
      (rt _ (by decide)).trans q11, (rt _ (by decide)).trans q12,
      rq.trans rt (by decide) (by decide), fun a => (mt a).trans (mq a)⟩
  | true =>
    rw [hu, if_pos rfl] at pq
    have ht := symRun_reloc dxAdjusts dxAdjusti (CodeAt.sub hc 9 3 (by rw [entry_len]; decide)) q pq
      (by simp only [Result.obligs, dxAdjusts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q5]; decide +kernel)
    have rt : RegsPreserved [.x10, .x11, .x12] q (dxAdjusts.res.st.toState q (dxAdjusts.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 9) - 0x1000#64))) :=
      SymState.regsPreserved (st := dxAdjusts.res.st) rfl q _
    have mt : ∀ a, (dxAdjusts.res.st.toState q (dxAdjusts.res.pc.eval q + (entryPC + BitVec.ofNat 64 (4 * 9) - 0x1000#64))).getMem a = q.getMem a :=
      SymState.memEq_of_nil (st := dxAdjusts.res.st) rfl q _
    exact ⟨_, 10, by decide, hq.trans ht, bv_reloc_off entryPC _ _ _ (by simp [dxAdjusts.res, E.eval, callIndex]),
      by change q.getMem (q.getReg .x5 + 24#64) = _; rw [q5]; exact hmq.d,
      by change q.getReg .x11 - q.getReg .x6 = _; rw [q11, q6]; exact (subtract i hi hu).1,
      by change q.getReg .x12 - q.getReg .x7 = _; rw [q12, q7]; exact (subtract i hi hu).2,
      rq.trans rt (by decide) (by decide), fun a => (mt a).trans (mq a)⟩
private theorem invoke {image : Image} (hc : CodeAt image entryPC entry)
    (u : Bool) (s : MachineState) (hpc : s.pc = entryPC + BitVec.ofNat 64 (4 * callIndex u)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = corePC ∧
      t.getReg .x1 = entryPC + BitVec.ofNat 64 (4 * (callIndex u + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases u with
  | false =>
    obtain ⟨t, h, p, a, r, m⟩ := call_run hc 18 (w := 0xcb4ff0ef#32) (by decide) rfl s hpc
    exact ⟨t, h, p.trans (by decide), a, r, m⟩
  | true =>
    obtain ⟨t, h, p, a, r, m⟩ := call_run hc 12 (w := 0xcccff0ef#32) (by decide) rfl s hpc
    exact ⟨t, h, p.trans (by decide), a, r, m⟩
private theorem finish_run {image : Image} (hc : CodeAt image entryPC entry)
    (u : Bool) (s : MachineState) (hpc : s.pc = entryPC + BitVec.ofNat 64 (4 * (callIndex u + 1))) :
    ∃ t k, k ≤ 19 ∧ Steps image s k k t ∧ t.pc = entryPC + BitVec.ofNat 64 (4 * 38) ∧ Restore u s t := by
  cases u with
  | false =>
    have h := symRun_reloc dxRotates dxRotatei (CodeAt.sub hc 19 19 (by rw [entry_len]; decide)) s hpc
      (by simp only [Result.obligs, dxRotates.res, Oblig.all])
    refine ⟨_, 19, by decide, h, bv_reloc_off entryPC _ _ _ (by simp [dxRotates.res, E.eval]),
      SymState.regsPreserved rfl s _, ?_, ?_⟩
    · intro a ha; have hn := ha _ List.mem_cons_self; simp only at hn
      change (if a = 4864#64 then s.getMem 4800#64 else if a = 4856#64 then s.getMem 4864#64 else
        if a = 4848#64 then s.getMem 4856#64 else if a = 4840#64 then s.getMem 4848#64 else
        if a = 4832#64 then s.getMem 4840#64 else if a = 4824#64 then s.getMem 4832#64 else
        if a = 4816#64 then s.getMem 4824#64 else if a = 4808#64 then s.getMem 4816#64 else
        if a = 4800#64 then s.getMem 4808#64 else s.getMem a) = s.getMem a
      have ne (x : Word) (hx : 4704 ≤ x.toNat ∧ x.toNat < 4872) : a ≠ x := by rintro rfl; omega
      rw [if_neg (ne 4864#64 (by decide)), if_neg (ne 4856#64 (by decide)), if_neg (ne 4848#64 (by decide)),
        if_neg (ne 4840#64 (by decide)), if_neg (ne 4832#64 (by decide)), if_neg (ne 4824#64 (by decide)),
        if_neg (ne 4816#64 (by decide)), if_neg (ne 4808#64 (by decide)), if_neg (ne 4800#64 (by decide))]
    · intro c hc'; interval_cases c <;> rfl
  | true =>
    have h := symRun_reloc dxStores dxStorei (CodeAt.sub hc 13 3 (by rw [entry_len]; decide)) s hpc
      (by simp only [Result.obligs, dxStores.res, Oblig.all])
    have hj := symRun_reloc dxJumps dxJumpi (CodeAt.sub hc 16 1 (by rw [entry_len]; decide))
      (dxStores.res.st.toState s (dxStores.res.pc.eval s + (entryPC + BitVec.ofNat 64 (4 * 13) - 0x1000#64)))
      (bv_reloc_off entryPC _ _ _ (by simp [dxStores.res, E.eval]))
      (by simp only [Result.obligs, dxJumps.res, Oblig.all])
    refine ⟨_, 4, by decide, h.trans hj, bv_reloc_off entryPC _ _ _ (by simp [dxJumps.res, E.eval]), ?_, ?_, ?_⟩
    · intro j hj'
      exact (SymState.regsPreserved (st := dxJumps.res.st) (clob := [.x5, .x6, .x7]) rfl _ _ j hj').trans
        (SymState.regsPreserved (st := dxStores.res.st) (clob := [.x5, .x6, .x7]) rfl _ _ j hj')
    · intro a ha; have hn := ha _ List.mem_cons_self; simp only at hn
      change (if a = 4864#64 then 53#64 else s.getMem a) = s.getMem a
      have ne (x : Word) (hx : 4704 ≤ x.toNat ∧ x.toNat < 4872) : a ≠ x := by rintro rfl; omega
      rw [if_neg (ne 4864#64 (by decide))]
    · intro c hc'; interval_cases c <;> rfl
private theorem pop_run {image : Image} (hc : CodeAt image entryPC entry)
    (s : MachineState) (hpc : s.pc = entryPC + BitVec.ofNat 64 (4 * 38))
    (S : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) (hS : S % 8 = 0) (hS' : S + 16 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (S + 16) ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dxPops dxPopi (CodeAt.sub hc 38 2 (by rw [entry_len]; decide)) s hpc
    (by simp only [Result.obligs, dxPops.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, BitVec.add_zero]
        exact valid8 hS (by omega))
  have h' := Steps.of_ret hc 40 (by decide)
    (dxPops.res.st.toState s (dxPops.res.pc.eval s + (entryPC + BitVec.ofNat 64 (4 * 38) - 0x1000#64)))
    (bv_reloc_off entryPC _ _ _ (by simp [dxPops.res, E.eval]))
  refine ⟨_, h.trans h', ?_, MachineState.getReg_setPC.trans ?_,
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2]) rfl s _ r hr),
    SymState.memEq_of_nil rfl s _⟩
  · rw [← h2]; rfl
  · change s.getReg .x2 + 16#64 = _; rw [h2]; exact ofNat_add S 16
theorem decoded {image : Image} (hW : At image) (hc : CodeAt image entryPC entry)
    (s : MachineState) (hpc : s.pc = entryPC) (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : DataAt metadata metaBase s) (hdata : DataAt block base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10835 ∧ cyc ≤ 13624 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨s0, S, hS, e0, p0, a2, r0, m0, saved⟩ := push_run hc s hpc hsp
  obtain ⟨halign, hs, hm⟩ := hsp
  have keep (d : List Byte) (z : Nat) (hz : metaBase ≤ z) (hd : z + d.length ≤ 2 ^ 24)
      (loaded : DataAt d z s) : DataAt d z s0 := by
    intro j hj
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]
    exact loaded _ hj
  have hparams := meta_ok (keep _ _ le_rfl (by rw [metadata_len]; decide) hmeta)
  have blk := keep _ _ (by decide : metaBase ≤ base) (by rw [block_len]; decide) hdata
  obtain ⟨s1, k1, hk1, e1, p1, t10, t11, t12, r1, m1⟩ := select_run hc s0 p0 i hi hparams
    ((r0 _ (by decide)).trans h11) ((r0 _ (by decide)).trans h12)
  obtain ⟨s2, e2, p2, u1, r2, m2⟩ := invoke hc _ s1 p1
  have u2 : s2.getReg .x2 = BitVec.ofNat 64 S := by rw [r2 .x2 (by decide), r1 .x2 (by decide), a2]
  have sp2 : (s2.getReg .x2).toNat = S := by rw [u2, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
  have ds : DataAt block base s2 := fun j hj => by rw [m2, m1]; exact blk j hj
  obtain ⟨s3, k3, c3, hk3, hc3, e3, ⟨p3, r3, m3⟩, hd3⟩ := unrank_run hW s2 p2 (tailRank i)
    (localRank i) (local_valid i hi) (by exact le_trans (show (s2.getReg .x2).toNat ≤ metaBase by omega) (by decide))
    (table_of_bytes ds _) (table_of_bytes ds _) (by unfold StackOK; rw [sp2]; omega)
    ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1, bv_ret_align hc] at p3
  obtain ⟨s4, k4, hk4, e4, p4, h4⟩ := finish_run hc (tailRank i) s3 p3
  have hd4 := restored i hi h4 hd3
  obtain ⟨r4, m4, -⟩ := h4
  have h2 : s4.getReg .x2 = BitVec.ofNat 64 S := by rw [r4 .x2 (by decide), r3 .x2 (by decide), u2]
  obtain ⟨s5, e5, p5, v2, r5, m5⟩ := pop_run hc s4 p4 S h2 (by omega) (by omega)
  have hg := (dims (tailRank i)).2.2.2.2
  have frame (a : Word) (ha : a.toNat < 0x1260 ∨ 0x1308 ≤ a.toNat) (hb : a.toNat < S - 48 ∨ S ≤ a.toNat) :
      s4.getMem a = s0.getMem a := by
    rw [m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha),
      m3 _ (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only; omega
        · rw [List.mem_singleton.1 hq]; simp only [stk, sp2]; exact hb), m2, m1]
  refine ⟨s5, _, _, ?_, ?_, ((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
      ⟨?_, fun a ha => ?_, fun a ha => ?_⟩, fun j hj => ?_⟩
  · omega
  · omega
  · rw [p5, frame _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega), saved]
  · by_cases h : a = .x2
    · rw [h, v2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have na : a ∉ [.x5, .x6, .x7] := fun e => ha (by simp [callerClob] at e ⊢; tauto)
    have nb : a ∉ preClob := fun e => ha (by simp [callerClob, preClob] at e ⊢; tauto)
    rw [r5 a (by simp [h, n]), r4 a na, r3 a ha, r2 a (by simp [n]), r1 a nb, r0 a (by simp [h])]
  · have out := ha _ List.mem_cons_self
    have st := ha (stk s 64) (by simp); simp only [stk, hS] at st
    rw [m5, frame _ out (by omega), m0 _ (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega)]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.SignCore
