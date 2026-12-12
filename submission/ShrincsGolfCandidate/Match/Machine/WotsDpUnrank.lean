import ShrincsGolfCandidate.Match.Machine.WotsDpWord
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import Mathlib.Data.List.GetD

/-! # Lane W: `unrank_wots` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000

/-- The split that the program finds, and its block. -/
theorem split_math {l rk : Nat} (hl : l < 4) (hrk : rk < N_HTX l) :
    let x := find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk
    let R := cntW (htW l) (htRight l) (htV l - x.1)
    rk < 2 ^ 128 ∧ rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) ∧ x.1 ≤ htV l ∧ x.2 ≤ rk ∧ 0 < R ∧
      x.2 / R < cntW (htW l) 11 x.1 ∧ x.2 % R < R ∧
      unrankWots l rk = unrankHalf (htW l) 11 x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R) := by
  intro x R
  have hL : htLeft l = 11 := by interval_cases l <;> rfl
  have hN : N_HTX l < 2 ^ 128 := by interval_cases l <;> decide
  have hs : rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) := by
    rw [N_HTX_eq hl, hL] at hrk
    simpa only [Nat.zero_add, sc] using hrk
  obtain ⟨-, h2, h3, h4⟩ := find_spec _ _ _ _ hs
  change x.1 < _ at h2
  change x.2 < cntW (htW l) 11 x.1 * R at h3
  change rk = _ + x.2 at h4
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h3; simp at h3
  refine ⟨by omega, hs, by omega, by omega, hR, (Nat.div_lt_iff_lt_mul hR).2 h3, Nat.mod_lt _ hR, ?_⟩
  have hx : splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 rk = x := by
    rw [splitFind_eq, hL]; exact find_succ _ _ _ _ hs
  simp only [unrankWots, hx]
  rw [hL]

theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]

/-- Cost of the split search, rank division, and both half decoders for this layer. -/
def unrankCycles (l : Nat) : Nat := 628 + 8 * htL l + 26 * htV l

theorem unrank_run_gen {image : Image} {b offU offH : Word} {w28 : BitVec 32} {imm28 : BitVec 21}
    (hdiv : CodeAt image b CODE_divmod_128_64)
    (hc : CodeAt image (b + offU) (CODE_unrank_wots.set 28 w28))
    (hh : CodeAt image (b + offH) CODE_unrank_half)
    (hd28 : decodeInstruction w28 = some (.base (.JAL .x1 imm28)))
    (hoff28 : offU + BitVec.ofNat 64 (4 * 28) + signExtend21 imm28 = 0#64)
    (hoffH1 : offU + BitVec.ofNat 64 (4 * 33) + signExtend21 0x000014#21 = offH)
    (hoffH2 : offU + BitVec.ofNat 64 (4 * 38) = offH)
    (s : MachineState) (hpc : s.pc = b + offU) (hgp : s.getReg .x3 = 0x1000#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ unrankCycles l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have F : htW l ≤ 54 ∧ htV l ≤ 445 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨t1, s1, p1, b8, b9, b18, b31, b10, b11, r1, m1⟩ := uwQ_run hc s hpc hl hm hm8 hmhi ha0
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hc fw fg' fV f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact hdp k hk x hx) ms mr (by omega) (b10.trans ha1) (b11.trans ha2) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 28 (w := w28) (by rw [List.getElem?_set_self (by decide)]) hd28 t2 p2
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := S2769.Machine.divmod128_64_spec hdiv t4
    (p4.trans ((addr_eq _ _ _ _ 0#64 hoff28).trans (BitVec.add_zero b))) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans c11) ((r4 _ (by decide)).trans c12) ((r4 _ (by decide)).trans c15)
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j15, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
    ((r5 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))))
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 33 (w := 0x014000ef#32) (by rw [List.getElem?_set_ne (by decide)]; rfl) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = s.getMem a := fun a => by rw [m7, m6, m5, m4, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (addr_eq _ _ _ _ _ hoffH1)) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact hdp k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans c8))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, u1, r9, m9⟩ := uwH_run hc t8 p8
  have k17 : t8.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l - x.1)) := by
    rw [r8 .x17 (by decide), r7 .x17 (by decide), r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), c9]
  have k30 : t8.getReg .x30 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x30 (by decide), r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide), r2 .x30 (by decide), b18]
  have k15 : t8.getReg .x15 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x15 (by decide), r7 .x15 (by decide), j15, i12]
  have k31 : t8.getReg .x31 = s.getReg .x1 := by
    rw [r8 .x31 (by decide), r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide), r2 .x31 (by decide), b31]
  have p9' : t9.pc = b + offH := p9.trans (by rw [BitVec.add_assoc]; exact congrArg (b + ·) hoffH2)
  have M9 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t9.getMem a = s.getMem a := fun a ha => by
    rw [m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t9
    p9' (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M9 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hdp k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    (u10.trans k15) (u11.trans k17) ((r9 _ (by decide)).trans o13) (u14.trans k30)
  rw [u1, k31] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = s.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M9 a (by omega)]
  have R11 : RegsPreserved callerClob s t11 :=
    (((((((r1.trans r2 (c := callerClob) (by decide) (by decide)).trans r4 (c := callerClob) (fun _ h => h) (by decide)).trans r5
      (c := callerClob) (fun _ h => h) (by decide)).trans r6 (c := callerClob) (fun _ h => h) (by decide)).trans r7
      (c := callerClob) (fun _ h => h) (by decide)).trans r8 (c := callerClob) (fun _ h => h) (by decide)).trans r9
      (c := callerClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  refine ⟨t11, _, _, ?_, ?_, (((((((s1.trans s2).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s11,
    ⟨p11, R11, fun a ha => M11 a (ha _ List.mem_cons_self)⟩, fun c hc' => ?_⟩
  · omega
  · unfold unrankCycles; omega
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega


theorem unrank_run {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (hgp : s.getReg .x3 = 0x1000#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ unrankCycles l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) :=
  unrank_run_gen hW.divmod_128_64 (by have h := hW.unrank_wots; rwa [show CODE_unrank_wots = CODE_unrank_wots.set 28 0xc55ff0ef#32 by decide] at h) hW.unrank_half rfl (by decide) (by decide) (by decide) s hpc hgp l rk m hl hrk hm hm8 hmlo hmhi hdp hsp ha0 ha1 ha2

private def dm128IInit : List (BitVec 32) := CODE_divmod_128_64.take 3
private def dm128IPre  : List (BitVec 32) := (CODE_divmod_128_64.drop 3).take 5
private def dm128ISub  : List (BitVec 32) := (CODE_divmod_128_64.drop 8).take 2
private def dm128ITail : List (BitVec 32) := (CODE_divmod_128_64.drop 10).take 2
private def dm128IFin  : List (BitVec 32) := (CODE_divmod_128_64.drop 12).take 1

private theorem dm128IIndepInit : allPcIndep dm128IInit = true := rfl
private theorem dm128IIndepPre  : allPcIndep dm128IPre  = true := rfl
private theorem dm128IIndepSub  : allPcIndep dm128ISub  = true := rfl
private theorem dm128IIndepTail : allPcIndep dm128ITail = true := rfl
private theorem dm128IIndepFin  : allPcIndep dm128IFin  = true := rfl
private theorem dm128IPresInit : regFilePreserved S2769.Machine.divmod128Clob S2769.Machine.dm128InitSym.res.st.regs = true := rfl
private theorem dm128IPresPre  : regFilePreserved S2769.Machine.divmod128LoopClob S2769.Machine.dm128PreSym.res.st.regs = true := rfl
private theorem dm128IPresSub  : regFilePreserved S2769.Machine.divmod128LoopClob S2769.Machine.dm128SubSym.res.st.regs = true := rfl
private theorem dm128IPresTail : regFilePreserved S2769.Machine.divmod128LoopClob S2769.Machine.dm128TailSym.res.st.regs = true := rfl
private theorem dm128IPresFin  : regFilePreserved S2769.Machine.divmod128Clob S2769.Machine.dm128FinSym.res.st.regs = true := rfl
private theorem dm128IMemInit  : S2769.Machine.dm128InitSym.res.st.mem = [] := rfl
private theorem dm128IMemPre   : S2769.Machine.dm128PreSym.res.st.mem  = [] := rfl
private theorem dm128IMemSub   : S2769.Machine.dm128SubSym.res.st.mem  = [] := rfl
private theorem dm128IMemTail  : S2769.Machine.dm128TailSym.res.st.mem = [] := rfl
private theorem dm128IMemFin   : S2769.Machine.dm128FinSym.res.st.mem  = [] := rfl

private theorem dm128I_loop {image : Image} {base : Word}
    (hcode : CodeAt image base (CODE_divmod_128_64.take 13)) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    ∀ (rem : Nat) (_hrem63 : rem ≤ 63) (r q hiB : Nat) (s : MachineState),
      r < d → q < 2 ^ (63 - rem) → hiB < 2 ^ (rem + 1) →
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 (rem + 1) →
      s.getReg .x10 = BitVec.ofNat 64 (hiB * 2 ^ (63 - rem) + q) →
      s.getReg .x12 = BitVec.ofNat 64 d →
      let val := r * 2 ^ (rem + 1) + hiB
      let qFin := q * 2 ^ (rem + 1) + val / d
      let rFin := val % d
      ∃ t : MachineState, ∃ k cyc : Nat,
        k ≤ 9 * (rem + 1) ∧ cyc ≤ 9 * (rem + 1) ∧
        Steps image s k cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
        t.getReg .x5 = BitVec.ofNat 64 rFin ∧
        t.getReg .x10 = BitVec.ofNat 64 qFin ∧
        RegsPreserved S2769.Machine.divmod128LoopClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) dm128IPre := by
    have h := CodeAt.sub hcode 3 5 (by decide); rwa [show ((CODE_divmod_128_64.take 13).drop 3).take 5 = dm128IPre by decide] at h
  have hsubSub : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dm128ISub := by
    have h := CodeAt.sub hcode 8 2 (by decide); rwa [show ((CODE_divmod_128_64.take 13).drop 8).take 2 = dm128ISub by decide] at h
  have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dm128ITail := by
    have h := CodeAt.sub hcode 10 2 (by decide); rwa [show ((CODE_divmod_128_64.take 13).drop 10).take 2 = dm128ITail by decide] at h
  intro rem
  induction rem with
  | zero =>
    intro _ r q hiB s hrd hqlt hhiB hpc hx5 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hx10_lt : hiB * 2 ^ 63 + q < 2 ^ 64 := by omega
    have hbit_eq : (BitVec.ofNat 64 (hiB * 2 ^ 63 + q) >>> 63) = BitVec.ofNat 64 hiB := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : hiB < 2 ^ 64), Nat.mul_comm hiB _, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hqlt, Nat.add_zero]
    have hshl_eq : (BitVec.ofNat 64 (hiB * 2 ^ 63 + q) <<< 1) = BitVec.ofNat 64 (2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : 2 * q < 2 ^ 64)]
      have h1 : (hiB * 2 ^ 63 + q) * 2 = 2 * q + hiB * 2 ^ 64 := by ring
      rw [pow_one, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + hiB < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 hiB = BitVec.ofNat 64 (2 * r + hiB) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc S2769.Machine.dm128PreSym dm128IIndepPre hsubPre s hpc
      (by simp [Result.obligs, S2769.Machine.dm128PreSym.res, Oblig.all])
    set u1 := S2769.Machine.dm128PreSym.res.st.toState s _ with hu1
    have hreg1 := SymState.regsPreserved dm128IPresPre s (S2769.Machine.dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    have hmem1 := SymState.memEq_of_nil dm128IMemPre s (S2769.Machine.dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    set v := 2 * r + hiB
    have hv_eq : r * 2 ^ (0 + 1) + hiB = v := by simp [v]; ring
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = 1#64 := by simp [hu1, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    by_cases hvd : v < d
    · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu1, SymState.toState_pc, S2769.Machine.dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc S2769.Machine.dm128TailSym dm128IIndepTail hsubTail u1 hu1pc
        (by simp [Result.obligs, S2769.Machine.dm128TailSym.res, Oblig.all])
      set u2 := S2769.Machine.dm128TailSym.res.st.toState u1 _ with hu2
      have hreg2 := SymState.regsPreserved dm128IPresTail u1 (S2769.Machine.dm128TailSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 10)) - 0x1000#64))
      refine ⟨u2, 7, 7, by omega, by omega,
        Steps.of_eq (hstPre.trans hstT) (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128TailSym.res])
          (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128IMemTail, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, S2769.Machine.dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1_5, hv_eq]
        rw [Nat.mod_eq_of_lt hvd]
      · simp only [hu2, SymState.toState_getReg, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1_10, hv_eq]
        rw [Nat.div_eq_of_lt hvd, Nat.add_zero]; congr 1; ring
    · have hdv : d ≤ v := by omega
      have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [hu1, SymState.toState_pc, S2769.Machine.dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstS := symRun_reloc S2769.Machine.dm128SubSym dm128IIndepSub hsubSub u1 hu1pc
        (by simp [Result.obligs, S2769.Machine.dm128SubSym.res, Oblig.all])
      set u1s := S2769.Machine.dm128SubSym.res.st.toState u1 _ with hu1s
      have hu1spc : u1s.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu1s, SymState.toState_pc, S2769.Machine.dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc S2769.Machine.dm128TailSym dm128IIndepTail hsubTail u1s hu1spc
        (by simp [Result.obligs, S2769.Machine.dm128TailSym.res, Oblig.all])
      set u2 := S2769.Machine.dm128TailSym.res.st.toState u1s _ with hu2
      have hregS := SymState.regsPreserved dm128IPresSub u1 (S2769.Machine.dm128SubSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 8)) - 0x1000#64))
      have hregT := SymState.regsPreserved dm128IPresTail u1s (S2769.Machine.dm128TailSym.res.pc.eval u1s + ((base + BitVec.ofNat 64 (4 * 10)) - 0x1000#64))
      have hdiv1 : v / d = 1 := by
        have h1 : v = (v - d) + 1 * d := by omega
        rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
      have hmod1 : v % d = v - d := by
        have h1 : v = (v - d) + d := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hu1s_7 : u1s.getReg .x7 = 1#64 := by simp [hu1s, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, hu1_7]
      have hu1s_5 : u1s.getReg .x5 = BitVec.ofNat 64 (v - d) := by
        simp only [hu1s, SymState.toState_getReg, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_12]
        exact bv_ofNat_sub hdv hr1_lt
      have hu1s_10 : u1s.getReg .x10 = BitVec.ofNat 64 (2 * q + 1) := by
        simp only [hu1s, SymState.toState_getReg, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_10]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega : 2 * q < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : 2 * q + 1 < 2 ^ 64)]
        have h1 : (1#64 : Word).toNat = 1 := rfl
        rw [h1, Nat.or_comm]
        have hor := nat_lor_eq_add_of_shift (a := 1) (b := q) (k := 1) (by decide)
        simp only [Nat.shiftLeft_eq, pow_one] at hor
        rw [Nat.mul_comm 2 _, hor, Nat.add_comm]
      refine ⟨u2, 9, 9, le_rfl, le_rfl,
        Steps.of_eq (hstPre.trans (hstS.trans hstT))
          (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128SubSym.res, S2769.Machine.dm128TailSym.res])
          (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128SubSym.res, S2769.Machine.dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans (hregS.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128IMemTail, SymState.memEq_of_nil dm128IMemSub, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, S2769.Machine.dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1s_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1s_5, hv_eq, hmod1]
      · simp only [hu2, SymState.toState_getReg, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1s_10, hv_eq, hdiv1]
        congr 1; ring
  | succ rem ih =>
    intro hrem64 r q hiB s hrd hqlt hhiB hpc hx5 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hpow_split : 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
    have hpow_64 : 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    have hpow_hi : 2 ^ (63 - rem) = 2 * 2 ^ (63 - (rem + 1)) := by
      rw [show 63 - rem = 1 + (63 - (rem + 1)) by omega, pow_add]; simp
    have hx10_lt : hiB * 2 ^ (63 - (rem + 1)) + q < 2 ^ 64 := by
      have h1 : (hiB + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ hhiB
      rw [hpow_64, Nat.add_mul, Nat.one_mul] at h1; omega
    set b := hiB / 2 ^ (rem + 1)
    set hiB' := hiB % 2 ^ (rem + 1)
    have hb_lt : b < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hhiB; exact hhiB)
    have hhiB'_lt : hiB' < 2 ^ (rem + 1) := Nat.mod_lt _ (by positivity)
    have hhiB_eq : hiB = b * 2 ^ (rem + 1) + hiB' := by
      have := (Nat.div_add_mod hiB (2 ^ (rem + 1))).symm; rw [Nat.mul_comm] at this; exact this
    have hbit_eq : (BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) >>> 63) = BitVec.ofNat 64 b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64)]
      have hdecomp : hiB * 2 ^ (63 - (rem + 1)) + q = 2 ^ 63 * b + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by
        rw [hhiB_eq]; calc
          (b * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q
            = b * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1))) + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by ring
          _ = 2 ^ 63 * b + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_split]; ring
      have hrem_lt : hiB' * 2 ^ (63 - (rem + 1)) + q < 2 ^ 63 := by
        have h1 : (hiB' + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ hhiB'_lt
        rw [hpow_split, Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hdecomp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hshl_lt : hiB' * 2 ^ (63 - rem) + 2 * q + 1 < 2 ^ 64 := by
      have h1 : (hiB' + 1) * 2 ^ (63 - rem) ≤ 2 ^ (rem + 1) * 2 ^ (63 - rem) := Nat.mul_le_mul_right _ hhiB'_lt
      have h2 : 2 ^ (rem + 1) * 2 ^ (63 - rem) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      rw [h2, Nat.add_mul, Nat.one_mul] at h1; omega
    have hshl_eq : (BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) <<< 1) =
        BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64)]
      have h1 : (hiB * 2 ^ (63 - (rem + 1)) + q) * 2 = (hiB' * 2 ^ (63 - rem) + 2 * q) + b * 2 ^ 64 := by
        rw [hhiB_eq, hpow_hi]; calc
          ((b * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q) * 2
            = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + b * (2 * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)))) := by ring
          _ = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + b * 2 ^ 64 := by rw [hpow_split]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + b < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * r + b) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc S2769.Machine.dm128PreSym dm128IIndepPre hsubPre s hpc
      (by simp [Result.obligs, S2769.Machine.dm128PreSym.res, Oblig.all])
    set u1 := S2769.Machine.dm128PreSym.res.st.toState s _ with hu1
    have hreg1 := SymState.regsPreserved dm128IPresPre s (S2769.Machine.dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    have hmem1 := SymState.memEq_of_nil dm128IMemPre s (S2769.Machine.dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    set v := 2 * r + b
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rem + 2) := by simp [hu1, S2769.Machine.dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    have hstep_math :
        let r' := v % d
        let q' := 2 * q + v / d
        let val' := r' * 2 ^ (rem + 1) + hiB'
        let val  := r * 2 ^ (rem + 2) + hiB
        val' % d = val % d ∧ q' * 2 ^ (rem + 1) + val' / d = q * 2 ^ (rem + 2) + val / d := by
      intro r' q' val' val
      have hval_eq : val = (v / d) * 2 ^ (rem + 1) * d + val' := by
        simp only [val, val', r']
        have hvd := (Nat.div_add_mod v d).symm
        have hpow2 : (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
        rw [hpow2, hhiB_eq]
        have hvdef : 2 * r + b = v := rfl
        calc
          r * (2 * 2 ^ (rem + 1)) + (b * 2 ^ (rem + 1) + hiB')
            = (2 * r + b) * 2 ^ (rem + 1) + hiB' := by ring
          _ = (d * (v / d) + v % d) * 2 ^ (rem + 1) + hiB' := by rw [hvdef, ← hvd]
          _ = (v / d) * 2 ^ (rem + 1) * d + (v % d * 2 ^ (rem + 1) + hiB') := by ring
      refine ⟨?_, ?_⟩
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_mod_self_right]
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_div_right _ _ hd0]
        simp only [q']
        rw [show (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) by rw [pow_succ]; ring]; ring
    have hreach10 : ∃ u1s : MachineState, ∃ k10 : Nat, k10 ≤ 2 ∧
        Steps image u1 k10 k10 u1s ∧
        u1s.pc = base + BitVec.ofNat 64 (4 * 10) ∧
        u1s.getReg .x5 = BitVec.ofNat 64 (v % d) ∧
        u1s.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + v / d)) ∧
        u1s.getReg .x7 = BitVec.ofNat 64 (rem + 2) ∧
        u1s.getReg .x12 = BitVec.ofNat 64 d ∧
        RegsPreserved S2769.Machine.divmod128LoopClob u1 u1s ∧ (∀ a, u1s.getMem a = u1.getMem a) := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hu1, SymState.toState_pc, S2769.Machine.dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, by omega, Steps.refl u1, hu1pc, ?_, ?_, hu1_7, hu1_12,
          RegsPreserved.refl _ _, fun _ => rfl⟩
        · rw [hu1_5, Nat.mod_eq_of_lt hvd]
        · rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero]
      · have hdv : d ≤ v := by omega
        have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 8) := by
          simp only [hu1, SymState.toState_pc, S2769.Machine.dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstS := symRun_reloc S2769.Machine.dm128SubSym dm128IIndepSub hsubSub u1 hu1pc
          (by simp [Result.obligs, S2769.Machine.dm128SubSym.res, Oblig.all])
        set u1s := S2769.Machine.dm128SubSym.res.st.toState u1 _ with hu1s
        have hdiv1 : v / d = 1 := by
          have h1 : v = (v - d) + 1 * d := by omega
          rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
        have hmod1 : v % d = v - d := by
          have h1 : v = (v - d) + d := by omega
          conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨u1s, 2, le_rfl, Steps.of_eq hstS rfl rfl, ?_, ?_, ?_, ?_, ?_,
          SymState.regsPreserved dm128IPresSub u1 _, SymState.memEq_of_nil dm128IMemSub u1 _⟩
        · simp only [hu1s, SymState.toState_pc, S2769.Machine.dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        · simp only [hu1s, SymState.toState_getReg, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_5, hu1_12, hmod1]
          exact bv_ofNat_sub hdv hr1_lt
        · simp only [hu1s, SymState.toState_getReg, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_10, hdiv1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + (2 * q + 1) < 2 ^ 64)]
          have h1 : (1#64 : Word).toNat = 1 := rfl
          rw [h1, Nat.or_comm]
          have heven : hiB' * 2 ^ (63 - rem) + 2 * q = (hiB' * 2 ^ (63 - (rem + 1)) + q) * 2 := by
            rw [hpow_hi]; ring
          have hor := nat_lor_eq_add_of_shift (a := 1) (b := hiB' * 2 ^ (63 - (rem + 1)) + q) (k := 1) (by decide)
          simp only [Nat.shiftLeft_eq, pow_one] at hor
          rw [heven, hor, ← heven]; ring
        · simp [hu1s, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, hu1_7]
        · simp [hu1s, S2769.Machine.dm128SubSym.res, RegFile.get, E.eval, hu1_12]
    obtain ⟨u1s, k10, hk10, hst10, hu1spc, hu1s5, hu1s10, hu1s7, hu1s12, hreg10, hmem10⟩ := hreach10
    have hstT := symRun_reloc S2769.Machine.dm128TailSym dm128IIndepTail hsubTail u1s hu1spc
      (by simp [Result.obligs, S2769.Machine.dm128TailSym.res, Oblig.all])
    set u2 := S2769.Machine.dm128TailSym.res.st.toState u1s _ with hu2
    have hdec : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem + 1) :=
      bv_add_neg_one (by omega)
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu2, SymState.toState_pc, S2769.Machine.dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1s7, hdec, bne_iff_ne, if_pos hne0]
      exact bv_reloc_off base _ _ _ rfl
    have hq'_lt : 2 * q + v / d < 2 ^ (63 - rem) := by
      have hv2d : v < 2 * d := by omega
      have hdiv_le : v / d ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      rw [hpow_hi]; omega
    obtain ⟨t, kT, cycT, hkT, hcycT, hstRest, htpc, ht5, ht10, hregT, hmemT⟩ :=
      ih (by omega) (v % d) (2 * q + v / d) hiB' u2 (Nat.mod_lt _ hd0) hq'_lt hhiB'_lt hu2pc
        (by simp [hu2, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1s5])
        (by simp [hu2, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, BinOp.eval, hu1s7, hdec])
        (by simp [hu2, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1s10])
        (by simp [hu2, S2769.Machine.dm128TailSym.res, RegFile.get, E.eval, hu1s12])
    have hregTail := SymState.regsPreserved dm128IPresTail u1s (S2769.Machine.dm128TailSym.res.pc.eval u1s + ((base + BitVec.ofNat 64 (4 * 10)) - 0x1000#64))
    refine ⟨t, 5 + k10 + 2 + kT, 5 + k10 + 2 + cycT, by omega, by omega,
      Steps.of_eq (hstPre.trans (hst10.trans (hstT.trans hstRest)))
        (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128TailSym.res]; omega)
        (by simp [S2769.Machine.dm128PreSym.res, S2769.Machine.dm128TailSym.res]; omega),
      htpc, by rw [ht5, hstep_math.1], by rw [ht10, hstep_math.2],
      hreg1.trans (hreg10.trans (hregTail.trans hregT (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, SymState.memEq_of_nil dm128IMemTail, hmem10, hmem1]⟩

theorem divmod128_64_specI {image : Image} {base : Word}
    (hcode : CodeAt image base (CODE_divmod_128_64.take 13)) (s : MachineState) (hpc : s.pc = base)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (ha0 : s.getReg .x10 = lo) (ha1 : s.getReg .x11 = hi) (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    let V : Nat := lo.toNat + hi.toNat * 2 ^ 64
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 580 ∧ cyc ≤ 586 ∧
      Steps image s k cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x10 = BitVec.ofNat 64 ((V / d) % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((V / d) / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved S2769.Machine.divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro V
  have hd64 : d < 2 ^ 64 := by omega
  have hdne : BitVec.ofNat 64 d ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hd64] at this; simp at this; omega
  have hsubI : CodeAt image base dm128IInit := by
    have h := CodeAt.sub hcode 0 3 (by decide); rwa [BitVec.add_zero, show ((CODE_divmod_128_64.take 13).drop 0).take 3 = dm128IInit by decide] at h
  have hstI := symRun_reloc S2769.Machine.dm128InitSym dm128IIndepInit hsubI s hpc
    (by simp [Result.obligs, S2769.Machine.dm128InitSym.res, Oblig.all])
  set u1 := S2769.Machine.dm128InitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu1, SymState.toState_pc, S2769.Machine.dm128InitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg1 := SymState.regsPreserved dm128IPresInit s (S2769.Machine.dm128InitSym.res.pc.eval s + (base - 0x1000#64))
  have hmem1 := SymState.memEq_of_nil dm128IMemInit s (S2769.Machine.dm128InitSym.res.pc.eval s + (base - 0x1000#64))
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (hi.toNat % d) := by
    simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128InitSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hdne, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt (by have := Nat.mod_lt hi.toNat hd0; omega)]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (hi.toNat / d) := by
    simp only [hu1, SymState.toState_getReg, S2769.Machine.dm128InitSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hdne, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (lo.toNat * 2 ^ (63 - 63) + 0) := by
    simp [hu1, S2769.Machine.dm128InitSym.res, RegFile.get, E.eval, ha0]
  obtain ⟨u2, kL, cycL, hkL, hcycL, hstL, hu2pc, hu2_5, hu2_10, hregL, hmemL⟩ :=
    dm128I_loop hcode d hd0 hd63 63 (by decide) (hi.toNat % d) 0 lo.toNat u1
      (Nat.mod_lt _ hd0) (by decide) lo.isLt hu1pc hu1_5
      (by simp [hu1, S2769.Machine.dm128InitSym.res, RegFile.get, E.eval]) hu1_10
      (by simp [hu1, S2769.Machine.dm128InitSym.res, RegFile.get, E.eval, ha2])
  have hVsplit : V = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by
    have hhi := (Nat.div_add_mod hi.toNat d).symm
    simp only [V]
    calc
      lo.toNat + hi.toNat * 2 ^ 64 = lo.toNat + (d * (hi.toNat / d) + hi.toNat % d) * 2 ^ 64 := by rw [← hhi]
      _ = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by ring
  have hval_lt : ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have hmod : hi.toNat % d + 1 ≤ d := Nat.mod_lt _ hd0
    have hmul : (hi.toNat % d + 1) * 2 ^ 64 ≤ d * 2 ^ 64 := Nat.mul_le_mul_right _ hmod
    have := lo.isLt; linarith
  have hVdiv : V / d = (hi.toNat / d) * 2 ^ 64 + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVsplit, Nat.add_comm ((hi.toNat / d) * 2 ^ 64 * d), Nat.add_mul_div_right _ _ hd0, Nat.add_comm]
  have hVmod : V % d = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d := by
    rw [hVsplit, Nat.add_comm ((hi.toNat / d) * 2 ^ 64 * d), Nat.add_mul_mod_self_right]
  have hqLo : (V / d) % 2 ^ 64 = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVdiv, Nat.add_comm ((hi.toNat / d) * 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval_lt]
  have hqHi : (V / d) / 2 ^ 64 = hi.toNat / d := by
    rw [hVdiv, Nat.add_comm ((hi.toNat / d) * 2 ^ 64), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hval_lt, Nat.zero_add]
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dm128IFin := by
    have h := CodeAt.sub hcode 12 1 (by decide); rwa [show ((CODE_divmod_128_64.take 13).drop 12).take 1 = dm128IFin by decide] at h
  have hstF := symRun_reloc S2769.Machine.dm128FinSym dm128IIndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, S2769.Machine.dm128FinSym.res, Oblig.all])
  set u3 := S2769.Machine.dm128FinSym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hu3, SymState.toState_pc, S2769.Machine.dm128FinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregF := SymState.regsPreserved dm128IPresFin u2 (S2769.Machine.dm128FinSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64))
  have hregAll : RegsPreserved S2769.Machine.divmod128Clob s u3 :=
    hreg1.trans ((hregL.mono (by decide)).trans hregF (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (hi.toNat / d) := (hregL .x11 (by decide)).trans hu1_11
  refine ⟨u3, S2769.Machine.dm128InitSym.res.steps + kL + S2769.Machine.dm128FinSym.res.steps,
    S2769.Machine.dm128InitSym.res.cycles + cycL + S2769.Machine.dm128FinSym.res.cycles,
    by simp [S2769.Machine.dm128InitSym.res, S2769.Machine.dm128FinSym.res]; omega,
    by simp [S2769.Machine.dm128InitSym.res, S2769.Machine.dm128FinSym.res]; omega,
    Steps.of_eq (hstI.trans (hstL.trans hstF)) (by omega) (by omega),
    hu3pc, ?_, ?_, ?_, hregAll, fun a => by rw [SymState.memEq_of_nil dm128IMemFin, hmemL, hmem1]⟩
  · rw [show u3.getReg .x10 = u2.getReg .x10 by simp [hu3, S2769.Machine.dm128FinSym.res, RegFile.get, E.eval], hu2_10, hqLo]; simp
  · rw [show u3.getReg .x11 = u2.getReg .x11 by simp [hu3, S2769.Machine.dm128FinSym.res, RegFile.get, E.eval], hu2_11, hqHi]
  · rw [show u3.getReg .x12 = u2.getReg .x5 by simp [hu3, S2769.Machine.dm128FinSym.res, RegFile.get, E.eval], hu2_5, hVmod]

/-- Verify's 49-word inlined `unrank_wots` (with `divmod_128_64` inlined at offset 27), falling through to `VF_PC_unrank_wots + 4*49`. -/
theorem unrank_run_inl (s : MachineState) (hpc : s.pc = VF_PC_unrank_wots) (hgp : s.getReg .x3 = 0x1000#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ unrankCycles l ∧ Steps verifyImage s k cyc t ∧
      t.pc = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 49) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x1260, 0x1260 + 8 * htL l), stk s 48] s t ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hc := codeAt_VF_unrank_wots_inl
  have hh := codeAt_VF_unrank_half
  have hcQ : CodeAt verifyImage VF_PC_unrank_wots ((CODE_unrank_wots.drop 1).take 13) := by
    have h := CodeAt.sub hc 0 13 (by decide); rwa [BitVec.add_zero, show (CODE_VF_unrank_wots_inl.drop 0).take 13 = (CODE_unrank_wots.drop 1).take 13 by decide +kernel] at h
  have hcS : CodeAt verifyImage (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 13)) ((CODE_unrank_wots.drop 14).take 14) := by
    have h := CodeAt.sub hc 13 14 (by decide); rwa [show (CODE_VF_unrank_wots_inl.drop 13).take 14 = (CODE_unrank_wots.drop 14).take 14 by decide +kernel] at h
  have hcD : CodeAt verifyImage (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 27)) (CODE_divmod_128_64.take 13) := by
    have h := CodeAt.sub hc 27 13 (by decide); rwa [show (CODE_VF_unrank_wots_inl.drop 27).take 13 = CODE_divmod_128_64.take 13 by decide +kernel] at h
  have hcG : CodeAt verifyImage (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 40)) ((CODE_unrank_wots.drop 29).take 4) := by
    have h := CodeAt.sub hc 40 4 (by decide); rwa [show (CODE_VF_unrank_wots_inl.drop 40).take 4 = (CODE_unrank_wots.drop 29).take 4 by decide +kernel] at h
  have hcH : CodeAt verifyImage (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 45)) ((CODE_unrank_wots.drop 34).take 3) := by
    have h := CodeAt.sub hc 45 3 (by decide); rwa [show (CODE_VF_unrank_wots_inl.drop 45).take 3 = (CODE_unrank_wots.drop 34).take 3 by decide +kernel] at h
  have F : htW l ≤ 54 ∧ htV l ≤ 445 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨t1, s1, p1, b8, b9, b18, b10, b11, r1, m1⟩ := uwQI_run hcQ s hpc hl hm hm8 hmhi ha0
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run_s hcS fw fg' fV f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact hdp k hk x hx) ms mr (by omega) (b10.trans ha1) (b11.trans ha2) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  have p2' : t2.pc = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 27) := p2.trans (by decide)
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_specI hcD t2 p2'
    (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt c11 c12 c15
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (cnt_lt64 fw (by omega) _))] at i10
  have p5' : t5.pc = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 40) := p5.trans (by decide)
  obtain ⟨t6, s6, p6, j15, j11, j13, j14, r6, m6⟩ := uwG_run_s hcG t5 p5'
    ((r5 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)))
  have p6' : t6.pc = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 44) := p6.trans (by decide)
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 44 (w := 0x348000ef#32) (by decide +kernel) rfl t6 p6'
  have M7 : ∀ a, t7.getMem a = s.getMem a := fun a => by rw [m7, m6, m5, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (by decide)) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact hdp k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans c8)))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, show (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * (44 + 1))) &&& ~~~1#64 = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 45) by decide] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := uwHI_run hcH t8 p8
  have k17 : t8.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l - x.1)) := by
    rw [r8 .x17 (by decide), r7 .x17 (by decide), r6 .x17 (by decide), r5 .x17 (by decide), c9]
  have k30 : t8.getReg .x30 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x30 (by decide), r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r2 .x30 (by decide), b18]
  have k15 : t8.getReg .x15 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x15 (by decide), r7 .x15 (by decide), j15, i12]
  have p9' : t9.pc = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 48) := p9.trans (by decide)
  obtain ⟨t10, s10, p10, n2, r10, m10⟩ := call_run hc 48 (w := 0x338000ef#32) (by decide +kernel) rfl t9 p9'
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = s.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (by decide)) (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hdp k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k15)) ((r10 _ (by decide)).trans (u11.trans k17))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k30))
  rw [n2, show (VF_PC_unrank_wots + BitVec.ofNat 64 (4 * (48 + 1))) &&& ~~~1#64 = VF_PC_unrank_wots + BitVec.ofNat 64 (4 * 49) by decide] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = s.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved callerClob s t11 :=
    (((((((r1.trans r2 (c := callerClob) (by decide) (by decide)).trans r5
      (c := callerClob) (fun _ h => h) (by decide)).trans r6 (c := callerClob) (fun _ h => h) (by decide)).trans r7
      (c := callerClob) (fun _ h => h) (by decide)).trans r8 (c := callerClob) (fun _ h => h) (by decide)).trans r9
      (c := callerClob) (fun _ h => h) (by decide)).trans r10 (c := callerClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  refine ⟨t11, _, _, ?_, ?_, (((((((s1.trans s2).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11,
    p11, R11, fun a ha => M11 a (ha _ List.mem_cons_self), fun c hc' => ?_⟩
  · omega
  · unfold unrankCycles; omega
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

end ShrincsGolfCandidate.S2769.Machine.WDp
