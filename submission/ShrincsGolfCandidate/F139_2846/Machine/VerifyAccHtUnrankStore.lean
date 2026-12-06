import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankStore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit (word stack rankLow)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair sub_pair)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankHead (sub_word)
open private add_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev dstSlot : Word := stack + 8#64
abbrev locals : List (Nat × Nat) := [(dstSlot.toNat, (stack + 24#64).toNat)]
abbrev digitRange : List (Nat × Nat) := [(0xfdeeb0, 0xfdeec8)]
abbrev workRanges := locals ++ digitRange
abbrev digitAddr (i : Nat) : Word := VerifyAccRankCall.digitsPtr + word i

private theorem digitNat (i : Nat) (hi : i < 23) : (digitAddr i).toNat = 0xfdeeb1 + i := by
  unfold digitAddr
  rw [show VerifyAccRankCall.digitsPtr = word 0xfdeeb1 from rfl, bv_ofNat_add,
    bv_ofNat_toNat_of_lt (by omega)]

private theorem digit_valid (i : Nat) (hi : i < 23) : accessValid (digitAddr i) 1 = true := by
  apply accessValid_of_nat
  · rw [digitNat i hi]
    change _ ≤ 2 ^ 24
    omega
  · exact Nat.mod_one _

private theorem digitFrame (s : MachineState) (i : Nat) (hi : i < 23) (d : Byte) :
    MemEqOutside workRanges s (s.setByte (digitAddr i) d) := by
  intro a ha
  apply getMem_setByte_ne
  intro he
  have hn := ha (0xfdeeb0, 0xfdeec8) (by simp [workRanges, digitRange])
  rw [he, alignToDword_toNat, digitNat i hi] at hn
  omega

private def ptrCode := (verifyCode.drop 1237).take 1
private theorem ptrAt : CodeAt verifyImage 0x2354#64 ptrCode :=
  verify_codeAt_slice 1237 1 (by rw [verifyCode_length]; decide)
private def subCode := (verifyCode.drop 1283).take 7
private theorem subAt : CodeAt verifyImage 0x240c#64 subCode :=
  verify_codeAt_slice 1283 7 (by rw [verifyCode_length]; decide)
private def advanceCode := (verifyCode.drop 1291).take 3
private theorem advanceAt : CodeAt verifyImage 0x242c#64 advanceCode :=
  verify_codeAt_slice 1291 3 (by rw [verifyCode_length]; decide)
private def returnCode := (verifyCode.drop 1295).take 15
private theorem returnAt : CodeAt verifyImage 0x243c#64 returnCode :=
  verify_codeAt_slice 1295 15 (by rw [verifyCode_length]; decide)

private def seed : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block savePtr := symRunAux {} ptrCode 0x2354#64 2 seed
shrincs_block subtractRank := symRunAux {} subCode 0x240c#64 8 seed
shrincs_block advanceBlock := symRun {} advanceCode 0x242c#64 4
shrincs_block suffixBlock := symRun {} verify_block_234c 0x234c#64 3
shrincs_block returnBlock := symRunAux {} returnCode 0x243c#64 16 seed

private theorem seed_eq (s : MachineState) (pc : Word) (hp : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    seed.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem local_frame {st : SymState} (s : MachineState) (pc : Word)
    (h : ∀ kv ∈ st.mem, kv.1.eval s = dstSlot ∨ kv.1.eval s = rankLow) :
    MemEqOutside workRanges s (st.toState s pc) := by
  apply SymState.memEqOutside s
  intro kv hk p hp he
  have ht := hp (dstSlot.toNat, (stack + 24#64).toNat) (by simp [workRanges, locals])
  rw [he] at ht
  rcases h kv hk with h | h <;> rw [h] at ht <;> exact (by decide : ¬ _) ht

theorem save (s : MachineState) (dst : Word) (hpc : s.pc = 0x2354#64)
    (hsp : s.getReg .x2 = stack) (h13 : s.getReg .x13 = dst) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = 0x2358#64 ∧ t.getMem dstSlot = dst ∧
      MemEqOutside [(dstSlot.toNat, rankLow.toNat)] s t ∧ RegsPreserved [] s t := by
  let t := savePtr.res.toState s
  have hs := (symRunAux_sound {} verifyImage s ptrCode 0x2354#64 2 seed
    savePtr.res savePtr ptrAt (by simp [savePtr.res])).1
  rw [seed_eq s 0x2354#64 hpc hsp] at hs
  refine ⟨t, hs, rfl, h13, ?_, ?_⟩
  · apply SymState.memEqOutside s
    intro kv hk a ha he
    simp only [savePtr.res, List.mem_singleton] at hk
    subst kv
    have hn := ha (dstSlot.toNat, rankLow.toNat) (by simp)
    rw [he] at hn
    change 0xfdee08 < 0xfdee08 ∨ 0xfdee10 ≤ 0xfdee08 at hn
    omega
  · intro r _
    cases r <;> first | rfl | exact hsp.symm

private theorem rank_sub (s : MachineState) (rank skipped : BitVec 128)
    (hpc : s.pc = 0x240c#64) (hsp : s.getReg .x2 = stack)
    (hr : s.getReg .x19 ++ s.getMem rankLow = rank)
    (hskip : pair s .x25 .x9 = skipped) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = 0x2428#64 ∧
      t.getReg .x10 = s.getMem dstSlot ∧ t.getReg .x19 ++ t.getMem rankLow = rank - skipped ∧
      MemEqOutside workRanges s t ∧ RegsPreserved [.x10, .x11, .x12, .x19] s t ∧
      (∀ a, a ≠ rankLow → t.getMem a = s.getMem a) := by
  let t := subtractRank.res.toState s
  have hs := (symRunAux_sound {} verifyImage s subCode 0x240c#64 8 seed
    subtractRank.res subtractRank subAt (by simp [subtractRank.res])).1
  rw [seed_eq s 0x240c#64 hpc hsp] at hs
  have hstore : ∀ kv ∈ subtractRank.res.st.mem, kv.1.eval s = rankLow := by
    intro kv hk
    simp only [subtractRank.res, List.mem_singleton] at hk
    subst kv
    rfl
  refine ⟨t, hs, rfl, rfl, ?_, local_frame s _ (fun kv hk => Or.inr (hstore kv hk)), ?_, ?_⟩
  · rw [← hr, ← hskip]
    exact sub_pair (s.getMem rankLow) (s.getReg .x19) (s.getReg .x25) (s.getReg .x9)
  · intro r hr
    by_cases h : r = .x2
    · subst r
      exact hsp.symm
    · exact (SymState.regsPreserved (st := subtractRank.res.st)
        (clob := .x2 :: [.x10, .x11, .x12, .x19]) rfl s _) r (by simp [h, hr])
  · intro a ha
    simp only [t, Result.toState_getMem]
    exact memEval_eq_of_ne s _ a (fun kv hk => by rwa [hstore kv hk])

private theorem digit_step (s : MachineState) (rr rs : Reg) (i d : Nat) (hi : i < 23)
    (hf : fetch verifyImage s = some (.base (.SB rr rs 0#12)))
    (ha : s.getReg rr = digitAddr i) (hd : s.getReg rs = word d) :
    Steps verifyImage s 1 1 ((s.setByte (digitAddr i) (BitVec.ofNat 8 d)).setPC (s.pc + 4#64)) := by
  have ht : (word d).truncate 8 = BitVec.ofNat 8 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hv := digit_valid i hi
  have h := Steps.of_sb hf (by
    simpa only [ha, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using hv)
  simpa only [ha, hd, ht, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using h

/-- Subtract the skipped mass, emit one digit, and continue with the suffix. -/
theorem commit (s : MachineState) (i d sum k : Nat) (rank skipped : BitVec 128)
    (hi : i < 23) (hd : d ≤ sum) (hs : sum ≤ 506) (hk : 0 < k) (hK : k ≤ 22)
    (hpc : s.pc = 0x240c#64) (hsp : s.getReg .x2 = stack)
    (hr : s.getReg .x19 ++ s.getMem rankLow = rank) (hskip : pair s .x25 .x9 = skipped)
    (h18 : s.getReg .x18 = word d) (h21 : s.getReg .x21 = word k) (h24 : s.getReg .x24 = word sum)
    (hout : s.getMem dstSlot = digitAddr i) :
    ∃ t, Steps verifyImage s 13 13 t ∧ t.pc = (if k = 1 then 0x2438#64 else 0x2354#64) ∧
      t.getReg .x19 ++ t.getMem rankLow = rank - skipped ∧ t.getReg .x21 = word (k - 1) ∧
      t.getReg .x24 = word (sum - d) ∧ t.getReg .x13 = digitAddr (i + 1) ∧
      t.getByte (digitAddr i) = BitVec.ofNat 8 d ∧
      (∀ j < 23, j ≠ i → t.getByte (digitAddr j) = s.getByte (digitAddr j)) ∧
      MemEqOutside workRanges s t ∧ RegsPreserved [.x10, .x11, .x12, .x13, .x19, .x21, .x24] s t := by
  obtain ⟨u, hsu, hup, hu10, hurank, huf, hur, hum⟩ := rank_sub s rank skipped hpc hsp hr hskip
  have hfetch : fetch verifyImage u = some (.base (.SB .x10 .x18 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_240c 7 _ rfl u hup).trans rfl
  let v := (u.setByte (digitAddr i) (BitVec.ofNat 8 d)).setPC 0x242c#64
  have huv : Steps verifyImage u 1 1 v := by
    simpa only [v, hup, show 0x2428#64 + 4#64 = 0x242c#64 from rfl] using digit_step u .x10 .x18 i d hi hfetch (hu10.trans hout) ((hur .x18 (by decide)).trans h18)
  let w := advanceBlock.res.toState v
  have hvw := symRun_sound advanceBlock advanceAt v rfl (by simp [advanceBlock.res, Result.obligs, Oblig.all])
  let t := suffixBlock.res.toState w
  have hwt := symRun_sound suffixBlock codeAt_verify_block_234c w rfl (by simp [suffixBlock.res, Result.obligs, Oblig.all])
  have ht21 : t.getReg .x21 = word (k - 1) := by
    change BinOp.eval (.w .add) (u.getReg .x21) 0xffffffffffffffff#64 = _
    rw [hur .x21 (by decide), h21]
    interval_cases k <;> decide
  have htp : t.pc = if k = 1 then 0x2438#64 else 0x2354#64 := by
    change (if t.getReg .x21 == 0#64 then 0x2438#64 else 0x2354#64) = _
    rw [ht21]
    have he : word (k - 1) = 0#64 ↔ k = 1 := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
      change k - 1 = 0 ↔ k = 1
      omega
    simp only [beq_iff_eq, he]
  have hvf : MemEqOutside workRanges u v := digitFrame u i hi _
  have htf : MemEqOutside workRanges s t := huf.trans hvf
  refine ⟨t, ((hsu.trans huv).trans hvw).trans hwt, htp, ?_, ht21, ?_, ?_, ?_, ?_, htf, ?_⟩
  · change (u.getReg .x19 ++ (u.setByte (digitAddr i) (BitVec.ofNat 8 d)).getMem rankLow : BitVec 128) = rank - skipped
    rw [getMem_setByte_ne]
    · exact hurank
    · intro he
      have hh := congrArg BitVec.toNat he
      rw [alignToDword_toNat, digitNat i hi] at hh
      change 0xfdee10 = _ at hh
      omega
  · change BinOp.eval (.w .sub) (u.getReg .x24) (u.getReg .x18) = _
    rw [hur .x24 (by decide), hur .x18 (by decide), h24, h18]
    exact sub_word _ _ hd (by omega)
  · change u.getReg .x10 + 1#64 = _
    rw [hu10, hout]
    simp only [digitAddr, BitVec.add_assoc, bv_ofNat_add]
    rfl
  · exact getByte_setByte_eq u _ _
  · intro j hj hji
    change (u.setByte (digitAddr i) (BitVec.ofNat 8 d)).getByte (digitAddr j) = _
    rw [getByte_setByte_ne _ _ _ _ (by
      intro he
      have h := congrArg BitVec.toNat he
      rw [digitNat j hj, digitNat i hi] at h
      omega)]
    unfold MachineState.getByte
    rw [hum _ (by
      intro he
      have hh := congrArg BitVec.toNat he
      rw [alignToDword_toNat, digitNat j hj] at hh
      change _ = 0xfdee10 at hh
      omega)]
  · intro r hr
    have hvr : v.getReg r = u.getReg r := by cases r <;> rfl
    have hw := SymState.regsPreserved (st := advanceBlock.res.st) (clob := [.x13, .x24]) rfl v (advanceBlock.res.pc.eval v)
    have ht := SymState.regsPreserved (st := suffixBlock.res.st) (clob := [.x21]) rfl w (suffixBlock.res.pc.eval w)
    exact (ht r (fun h => hr (by simp_all))).trans
      ((hw r (fun h => hr (by simp_all))).trans (hvr.trans (hur r (fun h => hr (by simp_all)))))

abbrev saved : List (Reg × Nat) :=
  [(.x1, 120), (.x8, 112), (.x9, 104), (.x18, 96), (.x19, 88), (.x20, 80), (.x21, 72), (.x27, 24)]

/-- Store the final digit and return to the hypertree caller. -/
theorem finish (s : MachineState) (i d : Nat) (hi : i < 23)
    (hpc : s.pc = 0x2438#64) (hsp : s.getReg .x2 = stack)
    (h13 : s.getReg .x13 = digitAddr i) (h24 : s.getReg .x24 = word d) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = (s.getMem (stack + 120#64) &&& ~~~1#64) ∧
      t.getReg .x2 = VerifyStart.stack ∧
      (∀ r o, (r, o) ∈ saved → t.getReg r = s.getMem (stack + word o)) ∧
      t.getByte (digitAddr i) = BitVec.ofNat 8 d ∧
      (∀ j < 23, j ≠ i → t.getByte (digitAddr j) = s.getByte (digitAddr j)) ∧
      MemEqOutside workRanges s t := by
  have hfetch : fetch verifyImage s = some (.base (.SB .x13 .x24 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_2438 0 _ rfl s hpc).trans rfl
  let u := (s.setByte (digitAddr i) (BitVec.ofNat 8 d)).setPC 0x243c#64
  have hsu : Steps verifyImage s 1 1 u := by
    simpa only [u, hpc, show 0x2438#64 + 4#64 = 0x243c#64 from rfl] using digit_step s .x13 .x24 i d hi hfetch h13 h24
  let t := returnBlock.res.toState u
  have hut := (symRunAux_sound {} verifyImage u returnCode 0x243c#64 16 seed
    returnBlock.res returnBlock returnAt (by simp [returnBlock.res])).1
  rw [seed_eq u 0x243c#64 rfl (show u.getReg .x2 = stack from hsp)] at hut
  have hf : MemEqOutside workRanges s u := digitFrame s i hi _
  have hm (o : Nat) (ho : 24 ≤ o ∧ o ≤ 120) :
      u.getMem (stack + word o) = s.getMem (stack + word o) := by
    apply hf
    intro r hr
    rw [show stack = word 0xfdee00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    simp only [workRanges, locals, digitRange, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · right
      change 0xfdee18 ≤ 0xfdee00 + o
      omega
    · left; omega
  refine ⟨t, hsu.trans hut, ?_, rfl, ?_, getByte_setByte_eq s _ _, ?_, hf⟩
  · change (u.getMem (stack + 120#64) &&& ~~~1#64) = _
    rw [hm 120 (by decide)]
  · intro r o ho
    have hc : t.getReg r = u.getMem (stack + word o) := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h <;> injection h with h₁ h₂ <;> subst r <;> subst o <;> rfl
    apply hc.trans (hm o ?_)
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h <;> injection h with _ he <;> omega
  · intro j hj hji
    apply getByte_setByte_ne
    intro h
    have hh := congrArg BitVec.toNat h
    rw [digitNat j hj, digitNat i hi] at hh
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankStore
