import ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialWrite

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialPrepare

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialWrite (ascAcc invAcc oddRange invRange ascClobbers descClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame (wordAt oddAddress valAddress invAddress TablesAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev ascFrame : List (Nat × Nat) := [(0x9000, 0xb0f0), (0xd400, 0xd610)]
abbrev descFrame : List (Nat × Nat) := [(0xb200, 0xd2f0)]
abbrev frame := ascFrame ++ descFrame
abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

structure AscAt (s : MachineState) (i : Nat) : Prop where
  indexReg : s.getReg .x12 = BitVec.ofNat 64 i
  limitReg : s.getReg .x15 = 527#64
  oddBase : s.getReg .x11 = 0x9000#64
  valBase : s.getReg .x14 = 0xd000#64
  valReg : s.getReg .x10 = BitVec.ofNat 64 (valuation (i - 1))
  oddReg : ascAcc s = BitVec.ofNat 128 (oddFactorial (i - 1))
  odd : ∀ j < i, wordAt s (oddAddress j) (BitVec.ofNat 128 (oddFactorial j))
  val : ∀ j < i, s.getByte (valAddress j) = BitVec.ofNat 8 (valuation j)

structure DescAt (s : MachineState) (i : Nat) : Prop where
  indexReg : s.getReg .x11 = BitVec.ofNat 64 i
  invBase : s.getReg .x12 = 0xb200#64
  invReg : invAcc s = inverse i
  slots : ∀ j, i < j → j ≤ 526 → wordAt s (invAddress j) (inverse j)

shrincs_block initBlock := symRun {} sign_block_1dbc 0x1dbc#64 11
shrincs_block startOddBlock := symRun {} sign_block_1de8 0x1de8#64 1
shrincs_block startInvBlock := symRun {} sign_block_1e38 0x1e38#64 8
shrincs_block finishBlock := symRun {} sign_block_1e9c 0x1e9c#64 5

private theorem init (s : MachineState) (hpc : s.pc = sign_pc_prepare_factorials) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = 0x1de8#64 ∧ AscAt t 1 ∧
      RegsPreserved clobbers s t ∧ MemEqOutside ascFrame s t := by
  let t := initBlock.res.toState s
  have ho : initBlock.res.obligs s := by simp [Result.obligs, initBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval]
  have hOdd : wordAt t (oddAddress 0) (BitVec.ofNat 128 (oddFactorial 0)) := by
    change (0#64 ++ 1#64) = (1#128 : BitVec 128)
    decide
  have hVal : t.getByte (valAddress 0) = BitVec.ofNat 8 (valuation 0) := by
    simp (config := {decide := true}) [t, valAddress, valuation, MachineState.getByte, alignToDword,
      Result.toState_getMem, initBlock.res, memEval, E.eval, Addr.eval, BinOp.eval, StoreKind.merge, byteOffset]
    exact extractByte_replaceByte_eq _ _ _ (by decide)
  have hAcc : ascAcc t = BitVec.ofNat 128 (oddFactorial (1 - 1)) := by
    change (0#64 ++ 1#64) = (1#128 : BitVec 128)
    decide
  refine ⟨t, symRun_sound initBlock codeAt_sign_block_1dbc s hpc ho, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, hAcc, ?_, ?_⟩, SymState.regsPreserved (st := initBlock.res.st) rfl s _, ?_⟩
  · intro j hj
    have he : j = 0 := by omega
    simpa only [he] using hOdd
  · intro j hj
    have he : j = 0 := by omega
    simpa only [he] using hVal
  · apply SymState.memEqOutside
    intro kv hk a ha he
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · have hOut := ha (0xd400, 0xd610) (by simp [ascFrame])
      simp only [he, Addr.eval, E.eval, Prod.fst, Prod.snd] at hOut
      exact hOut.elim (by decide) (by decide)
    · have hOut := ha (0x9000, 0xb0f0) (by simp [ascFrame])
      simp only [he, Addr.eval, E.eval, Prod.fst, Prod.snd] at hOut
      exact hOut.elim (by decide) (by decide)
    · have hOut := ha (0x9000, 0xb0f0) (by simp [ascFrame])
      simp only [he, Addr.eval, E.eval, Prod.fst, Prod.snd] at hOut
      exact hOut.elim (by decide) (by decide)

private theorem strip_bounds (i : Nat) (hi : 0 < i ∧ i ≤ 526) :
    (parts i).1 ≤ 526 ∧ (parts i).2 ≤ 10 := by
  have hf : (parts i).1 ≤ 526 := by
    have he : (parts i).1 * 2 ^ (parts i).2 = i := (strip_spec i 10 hi.1 (by omega)).2
    have hPos : 0 < 2 ^ (parts i).2 := by positivity
    have h := Nat.le_mul_of_pos_right (parts i).1 hPos
    omega
  have hfuel (f x : Nat) : (strip f x).2 ≤ f := by
    induction f generalizing x with
    | zero => rfl
    | succ f ih =>
      rw [strip]
      split
      · exact Nat.succ_le_succ (ih _)
      · exact Nat.zero_le _
  exact ⟨hf, hfuel 10 i⟩

private theorem asc_step (s : MachineState) (i : Nat) (hi : 0 < i ∧ i ≤ 526)
    (hpc : s.pc = 0x1de8#64) (h : AscAt s i) :
    ∃ n c t, n ≤ 67 ∧ c ≤ 76 ∧ Steps signImage s n c t ∧
      t.pc = (if i = 526 then 0x1e38#64 else 0x1de8#64) ∧ AscAt t (i + 1) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside ascFrame s t := by
  let u := startOddBlock.res.toState s
  have hsu := symRun_sound startOddBlock codeAt_sign_block_1de8 s hpc
    (by simp [Result.obligs, startOddBlock.res, Oblig.all])
  have huReg : RegsPreserved [.x17] s u := SymState.regsPreserved (st := startOddBlock.res.st) rfl s _
  obtain ⟨k, v, hk, huv, hvPc, hvOdd, hvVal, hvReg, hvMem⟩ :=
    SignWotsFactorialLoop.ascending u 10 i (BitVec.ofNat 64 (valuation (i - 1))) hi.1 hi.2 (by omega) rfl
      h.indexReg h.valReg
  have hN : i - 1 + 1 = i := by omega
  have hVal : v.getReg .x10 = BitVec.ofNat 64 (valuation i) := by
    rw [hvVal, bv_ofNat_add]
    change BitVec.ofNat 64 (valuation (i - 1) + (parts i).2) = _
    conv_rhs => rw [← hN, valuation, hN]
  obtain ⟨t, hvt, htPc, htI, htAcc, htOdd, htVal, htReg, htMem, htByte⟩ :=
    SignWotsFactorialWrite.ascending v i (parts i).1 (BitVec.ofNat 64 (valuation i)) hi.2 (strip_bounds i hi).1
      hvPc ((hvReg .x12 (by decide)).trans h.indexReg) hvOdd
      ((hvReg .x11 (by decide)).trans h.oddBase) ((hvReg .x14 (by decide)).trans h.valBase)
      hVal ((hvReg .x15 (by decide)).trans h.limitReg)
  have htAcc' : ascAcc t = BitVec.ofNat 128 (oddFactorial i) := by
    have hvAcc : ascAcc v = ascAcc s := by
      unfold ascAcc
      rw [hvReg .x13 (by decide), hvReg .x16 (by decide)]
      rfl
    rw [htAcc, hvAcc, h.oddReg, ← BitVec.ofNat_mul]
    conv_rhs => rw [← hN, oddFactorial, hN]
  have hKeep (a : Word) (ha : a ≠ alignToDword (valAddress i))
      (ho : ∀ r ∈ oddRange i, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
      t.getMem a = s.getMem a := (htMem a ha ho).trans (by simp only [MachineState.getMem, hvMem, show u.mem = s.mem from rfl])
  have hValNat : (alignToDword (valAddress i)).toNat = (0xd400 + i) / 8 * 8 := by
    rw [alignToDword_toNat, valAddress, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hc := (strip_bounds i hi).2
  have hRegs : RegsPreserved clobbers s t :=
    (huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
      (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
  refine ⟨1 + k + 14, 1 + k + 23, t, by change k = 2 + 5 * (parts i).2 at hk; omega,
    by change k = 2 + 5 * (parts i).2 at hk; omega, (hsu.trans huv).trans hvt, htPc,
    ⟨htI, (htReg .x15 (by decide)).trans ((hvReg .x15 (by decide)).trans h.limitReg), ?_, ?_, ?_, ?_, ?_, ?_⟩, hRegs, ?_⟩
  · exact (htReg .x11 (by decide)).trans ((hvReg .x11 (by decide)).trans h.oddBase)
  · exact (htReg .x14 (by decide)).trans ((hvReg .x14 (by decide)).trans h.valBase)
  · simpa only [Nat.add_sub_cancel] using (htReg .x10 (by decide)).trans hVal
  · simpa only [Nat.add_sub_cancel] using htAcc'
  · intro j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with hj' | rfl
    · have old := h.odd j hj'
      have keep (d : Nat) (hd : d = 0 ∨ d = 8) :
          t.getMem (oddAddress j + BitVec.ofNat 64 d) = s.getMem (oddAddress j + BitVec.ofNat 64 d) := by
        have ha : (oddAddress j + BitVec.ofNat 64 d).toNat = 0x9000 + 16 * j + d := by
          rw [oddAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by rcases hd with rfl | rfl <;> omega)]
        apply hKeep
        · intro he
          have hh := congrArg BitVec.toNat he
          rw [ha, hValNat] at hh
          rcases hd with rfl | rfl <;> omega
        · intro r hr
          rcases List.mem_singleton.mp hr with rfl
          left
          rw [ha]
          simp only [Prod.fst]
          rcases hd with rfl | rfl <;> omega
      unfold wordAt at old ⊢
      rw [keep 8 (by decide), show oddAddress j = oddAddress j + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        keep 0 (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact old
    · simpa only [htAcc'] using htOdd
  · intro j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with hj' | rfl
    · exact (htByte j (by omega) hj'.ne).trans ((by
        simp only [MachineState.getByte, MachineState.getMem, hvMem, show u.mem = s.mem from rfl] : v.getByte (valAddress j) = s.getByte (valAddress j)).trans
        (h.val j hj'))
    · rw [htVal]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd _ (by decide)
  · intro a ha
    have ha1 := ha (0x9000, 0xb0f0) (by simp [ascFrame])
    have ha2 := ha (0xd400, 0xd610) (by simp [ascFrame])
    simp only [Prod.fst, Prod.snd] at ha1 ha2
    apply hKeep
    · intro he
      rw [he, hValNat] at ha2
      omega
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      simp only [Prod.fst, Prod.snd]
      omega

private theorem asc_loop (s : MachineState) (i n : Nat) (hi : 0 < i) (hn : i + n = 527)
    (hpc : s.pc = (if n = 0 then 0x1e38#64 else 0x1de8#64)) (h : AscAt s i) :
    ∃ k c t, k ≤ 67 * n ∧ c ≤ 76 * n ∧ Steps signImage s k c t ∧ t.pc = 0x1e38#64 ∧
      AscAt t 527 ∧ RegsPreserved clobbers s t ∧ MemEqOutside ascFrame s t := by
  induction n generalizing i s with
  | zero =>
    have he : i = 527 := by omega
    exact ⟨0, 0, s, by simp, by simp, Steps.refl s, hpc, he ▸ h, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  | succ n ih =>
    obtain ⟨k, c, u, hk, hc, hsu, huPc, hu, huReg, huMem⟩ :=
      asc_step s i ⟨hi, by omega⟩ (by simpa using hpc) h
    have huPc' : u.pc = (if n = 0 then 0x1e38#64 else 0x1de8#64) := by
      rw [huPc]
      by_cases hz : n = 0
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by omega)]
    obtain ⟨m, d, t, hm, hd, hut, htPc, ht, htReg, htMem⟩ := ih u (i + 1) (by omega) (by omega) huPc' hu
    exact ⟨k + m, c + d, t, by omega, by omega, hsu.trans hut, htPc, ht,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), huMem.trans htMem⟩


private theorem inverse_prev (i : Nat) (hi : 0 < i ∧ i ≤ 526) :
    inverse (i - 1) = inverse i * BitVec.ofNat 128 (parts i).1 := by
  unfold inverse
  rw [show 526 - (i - 1) = 526 - i + 1 by omega, inverseFrom, show 526 - (526 - i) = i by omega]

private theorem inverse_zero : inverse 0 = 1#128 := by
  simpa only [oddFactorial, BitVec.ofNat_one, BitVec.one_mul] using inverse_spec 0 (by decide)

private theorem start_desc (s : MachineState) (hpc : s.pc = 0x1e38#64)
    (hHi : s.getMem 0xfff728#64 = 0x68bbc8b61389c8ab#64)
    (hLo : s.getMem 0xfff730#64 = 0xb0afd7def309b427#64) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = 0x1e58#64 ∧ DescAt t 526 ∧
      RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  let t := startInvBlock.res.toState s
  have ho : startInvBlock.res.obligs s := by
    simp [Result.obligs, startInvBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval]
  have hAcc : invAcc t = inverse 526 := by
    change BitVec.append (s.getMem 0xfff728#64) (s.getMem 0xfff730#64) = inverse 526
    rw [hHi, hLo]
    decide
  exact ⟨t, symRun_sound startInvBlock codeAt_sign_block_1e38 s hpc ho, rfl,
    ⟨rfl, rfl, hAcc, fun j h1 h2 => by omega⟩,
    SymState.regsPreserved (st := startInvBlock.res.st) rfl s _, rfl⟩

private theorem desc_step (s : MachineState) (i : Nat) (hi : 0 < i ∧ i ≤ 526)
    (hpc : s.pc = 0x1e58#64) (h : DescAt s i) :
    ∃ n t, n ≤ 57 ∧ Steps signImage s n (n + 9) t ∧
      t.pc = (if i = 1 then 0x1e9c#64 else 0x1e58#64) ∧ DescAt t (i - 1) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside descFrame s t := by
  obtain ⟨n, t, hn, hst, htPc, htI, htAcc, htWord, htReg, htMem⟩ :=
    SignWotsFactorialWrite.descending s i hi hpc h.indexReg h.invBase
  refine ⟨n, t, hn, hst, htPc, ⟨htI, (htReg .x12 (by decide)).trans h.invBase,
    by rw [htAcc, h.invReg, inverse_prev i hi], ?_⟩,
    htReg.mono (fun _ x => reg_mem_of_subset (by decide) x), ?_⟩
  · intro j hj hMax
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | hj'
    · simpa only [h.invReg] using htWord
    · have hOld := h.slots j hj' hMax
      have keep (d : Nat) (hd : d ≤ 8) :
          t.getMem (invAddress j + BitVec.ofNat 64 d) = s.getMem (invAddress j + BitVec.ofNat 64 d) := by
        apply htMem
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        right
        rw [invAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        simp only [Prod.snd]
        omega
      have hKeep0 := keep 0 (by decide)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hKeep0
      unfold wordAt at hOld ⊢
      rw [keep 8 (by decide), hKeep0]
      exact hOld
  · apply htMem.mono
    intro a ha r hr
    rcases List.mem_singleton.mp hr with rfl
    have hh := ha (0xb200, 0xd2f0) (by simp [descFrame])
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega

private theorem desc_loop (s : MachineState) (i : Nat) (hi : i ≤ 526)
    (hpc : s.pc = (if i = 0 then 0x1e9c#64 else 0x1e58#64)) (h : DescAt s i) :
    ∃ n c t, n ≤ 57 * i ∧ c ≤ 66 * i ∧ Steps signImage s n c t ∧
      t.pc = 0x1e9c#64 ∧ DescAt t 0 ∧ RegsPreserved clobbers s t ∧ MemEqOutside descFrame s t := by
  induction i generalizing s with
  | zero => exact ⟨0, 0, s, by simp, by simp, Steps.refl s, hpc, h, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  | succ i ih =>
    obtain ⟨n, u, hn, hsu, huPc, hu, huReg, huMem⟩ := desc_step s (i + 1) ⟨by omega, hi⟩ (by simpa using hpc) h
    have hPc : u.pc = (if i = 0 then 0x1e9c#64 else 0x1e58#64) := by
      rw [huPc]
      by_cases hz : i = 0
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by omega)]
    obtain ⟨m, c, t, hm, hc, hut, htPc, ht, htReg, htMem⟩ := ih u (by omega) hPc hu
    exact ⟨n + m, n + 9 + c, t, by omega, by omega, hsu.trans hut, htPc, ht,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), huMem.trans htMem⟩

private abbrev finishFrame : List (Nat × Nat) := [(0xb200, 0xb210)]

private theorem finish (s : MachineState) (hpc : s.pc = 0x1e9c#64) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      wordAt t (invAddress 0) (inverse 0) ∧ RegsPreserved clobbers s t ∧
      MemEqOutside finishFrame s t := by
  let t := finishBlock.res.toState s
  have ho : finishBlock.res.obligs s := by
    simp [Result.obligs, finishBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval]
  refine ⟨t, symRun_sound finishBlock codeAt_sign_block_1e9c s hpc ho, rfl, ?_,
    SymState.regsPreserved (st := finishBlock.res.st) rfl s _, ?_⟩
  · rw [inverse_zero]
    change (0#64 ++ 1#64) = (1#128 : BitVec 128)
    decide
  · apply SymState.memEqOutside
    intro kv hk a ha he
    have hOut := ha _ (List.mem_singleton_self _)
    rw [he] at hOut
    simp only [finishBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, Prod.fst, Prod.snd] at hOut <;>
      exact hOut.elim (by decide) (by decide)


private theorem outside_asc {s t : MachineState} (h : MemEqOutside ascFrame s t) (a : Word)
    (hLo : a.toNat < 0x9000 ∨ 0xd610 ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply h
  intro r hr
  simp only [ascFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem outside_inv {s t : MachineState} (h : MemEqOutside descFrame s t) (a : Word)
    (hLo : a.toNat < 0xb200 ∨ 0xd2f0 ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply h
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hLo

/-- Fill the odd factorial, inverse factorial, and valuation tables used by
    the cumulative-count routine. -/
theorem run (s : MachineState) (hpc : s.pc = sign_pc_prepare_factorials)
    (hHi : s.getMem 0xfff728#64 = 0x68bbc8b61389c8ab#64)
    (hLo : s.getMem 0xfff730#64 = 0xb0afd7def309b427#64)
    (hChoose : ∀ k ≤ 22, ∀ j ≤ k, s.getWord32 (SignWotsCumulativeFrame.chooseAddress k j) =
      BitVec.ofNat 32 (Nat.choose k j)) :
    ∃ n c t, n ≤ 66000 ∧ c ≤ 76000 ∧ Steps signImage s n c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ TablesAt t ∧
      RegsPreserved clobbers s t ∧ MemEqOutside frame s t := by
  obtain ⟨a, hsa, haPc, ha, haReg, haMem⟩ := init s hpc
  obtain ⟨n, c, u, hn, hc, hau, huPc, hu, huReg, huMem⟩ := asc_loop a 1 526 (by decide) rfl haPc ha
  have hAsc := haMem.trans huMem
  obtain ⟨v, huv, hvPc, hv, hvReg, hvMem⟩ := start_desc u huPc
    ((outside_asc hAsc _ (by decide)).trans hHi) ((outside_asc hAsc _ (by decide)).trans hLo)
  obtain ⟨m, d, w, hm, hd, hvw, hwPc, hw, hwReg, hwMem⟩ := desc_loop v 526 (by decide) hvPc hv
  obtain ⟨t, hwt, htPc, htZero, htReg, htMem⟩ := finish w hwPc
  have hDesc : MemEqOutside descFrame u t := by
    apply ((show MemEqOutside descFrame u v from fun a _ => by simp only [MachineState.getMem, hvMem]).trans hwMem).trans
    apply htMem.mono
    intro a ha r hr
    rcases List.mem_singleton.mp hr with rfl
    have hh := ha (0xb200, 0xd2f0) (by simp [descFrame])
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega
  have hRegs := (((haReg.trans huReg (fun _ x => x) (fun _ x => x)).trans hvReg (fun _ x => x) (fun _ x => x)).trans hwReg
    (fun _ x => x) (fun _ x => x))
  have hAll := hAsc.append hDesc
  refine ⟨11 + n + 8 + m + 5, 11 + c + 8 + d + 5, t, by omega, by omega,
    (((hsa.trans hau).trans huv).trans hvw).trans hwt,
    by rw [htPc, hRegs .x1 (by decide)], ⟨?_, ?_, ?_, ?_⟩,
    hRegs.trans htReg (fun _ x => x) (fun _ x => x), hAll⟩
  · intro j hj
    have keep (d : Nat) (hd : d ≤ 8) :
        t.getMem (oddAddress j + BitVec.ofNat 64 d) = u.getMem (oddAddress j + BitVec.ofNat 64 d) := by
      apply outside_inv hDesc
      rw [oddAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hKeep0 := keep 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hKeep0
    unfold wordAt
    rw [keep 8 (by decide), hKeep0]
    exact hu.odd j (by omega)
  · intro j hj
    by_cases hz : j = 0
    · simpa only [hz] using htZero
    have keep (d : Nat) (hd : d ≤ 8) :
        t.getMem (invAddress j + BitVec.ofNat 64 d) = w.getMem (invAddress j + BitVec.ofNat 64 d) := by
      apply htMem
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      rw [invAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      simp only [Prod.fst, Prod.snd]
      omega
    have hKeep0 := keep 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hKeep0
    unfold wordAt
    rw [keep 8 (by decide), hKeep0]
    exact hw.slots j (by omega) hj
  · intro j hj
    unfold MachineState.getByte
    rw [outside_inv hDesc (alignToDword (valAddress j)) (by
      rw [alignToDword_toNat, valAddress, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hu.val j (by omega)
  · intro k hk j hj
    unfold MachineState.getWord32
    rw [hAll _ ?_]
    · exact hChoose k hk j hj
    have hK : k * (k + 1) ≤ 22 * 23 := Nat.mul_le_mul hk (by omega)
    rw [alignToDword_toNat, SignWotsCumulativeFrame.chooseAddress, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr
    simp only [frame, ascFrame, descFrame, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialPrepare
