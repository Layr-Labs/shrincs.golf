import ShrincsGolfCandidate.V3.SignCommon

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

shrincs_block signHalt := pathRun {} Images.signImage 0 3 0x1204 SymState.init
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x1210 SymState.init

theorem signHalt_exec {s : MachineState} (hp : s.pc = 0x1204) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.success, signHalt.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signHalt.res.toState s) := blockSteps signHalt hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signHalt s trivial rfl) (by rfl)]
  have he : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x1210) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

/-- Counter fields stored in scratch memory before `signTail`. -/
structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)

/-- Pre-tail node values in `128..3039`: bit 63 of every chain slot is cleared. -/
def preSigNode (sig : Spec.Sig) (i : Fin 182) : Requests.Node :=
  let nd := Spec.sigNode sig i
  if i.val < 5 then nd
  else if i.val < 81 then (nd.1, (nd.2 <<< 1) >>> 1)
  else if i.val < 90 then nd
  else if i.val < 112 then (nd.1, (nd.2 <<< 1) >>> 1)
  else if i.val < 122 then nd
  else if i.val < 142 then (nd.1, (nd.2 <<< 1) >>> 1)
  else if i.val < 151 then nd
  else if i.val < 173 then (nd.1, (nd.2 <<< 1) >>> 1)
  else nd

private theorem preSigNode_fst (sig : Spec.Sig) (i : Fin 182) :
    (preSigNode sig i).1 = (Spec.sigNode sig i).1 := by
  unfold preSigNode
  split_ifs <;> rfl

theorem preSigNode_chainSlot (sig : Spec.Sig) (j : Fin 140) (n : Requests.Node129)
    (hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j n) :
    preSigNode sig (Spec.chainNodeIdx j) = Requests.node129To128 n := by
  have hi := j.isLt
  have hlo : ((Spec.chainSlotNode sig j n).2 <<< 1) >>> 1 = n.2.1.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [Spec.chainSlotNode, BitVec.zeroExtend, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
    by_cases h63 : b < 63
    · simp [h63, show 1 + b < 64 by omega]
    · have hb63 : b = 63 := by omega
      subst hb63
      simp
  unfold preSigNode Spec.chainNodeIdx
  by_cases h76 : j.val < 76
  · have hlt1 : ¬ (5 + j.val < 5) := by omega
    have hlt2 : 5 + j.val < 81 := by omega
    simp only [h76, ↓reduceIte, hlt1, hlt2]
    have hidx : (⟨5 + j.val, by omega⟩ : Fin 182) = Spec.chainNodeIdx j := by
      unfold Spec.chainNodeIdx; simp [h76]
    rw [hidx, hnd]
    exact Prod.ext rfl hlo
  · by_cases h98 : j.val < 98
    · have hidx : (⟨14 + j.val, by omega⟩ : Fin 182) = Spec.chainNodeIdx j := by
        unfold Spec.chainNodeIdx; simp [h76, h98]
      simp only [h76, h98, ↓reduceIte, show ¬ (14 + j.val < 5) by omega,
        show ¬ (14 + j.val < 81) by omega, show ¬ (14 + j.val < 90) by omega,
        show 14 + j.val < 112 by omega]
      rw [hidx, hnd]
      exact Prod.ext rfl hlo
    · by_cases h118 : j.val < 118
      · have hidx : (⟨24 + j.val, by omega⟩ : Fin 182) = Spec.chainNodeIdx j := by
          unfold Spec.chainNodeIdx; simp [h76, h98, h118]
        simp only [h76, h98, h118, ↓reduceIte, show ¬ (24 + j.val < 5) by omega,
          show ¬ (24 + j.val < 81) by omega, show ¬ (24 + j.val < 90) by omega,
          show ¬ (24 + j.val < 112) by omega, show ¬ (24 + j.val < 122) by omega,
          show 24 + j.val < 142 by omega]
        rw [hidx, hnd]
        exact Prod.ext rfl hlo
      · have hidx : (⟨33 + j.val, by omega⟩ : Fin 182) = Spec.chainNodeIdx j := by
          unfold Spec.chainNodeIdx; simp [h76, h98, h118]
        simp only [h76, h98, h118, ↓reduceIte, show ¬ (33 + j.val < 5) by omega,
          show ¬ (33 + j.val < 81) by omega, show ¬ (33 + j.val < 90) by omega,
          show ¬ (33 + j.val < 112) by omega, show ¬ (33 + j.val < 122) by omega,
          show ¬ (33 + j.val < 142) by omega, show ¬ (33 + j.val < 151) by omega,
          show 33 + j.val < 173 by omega]
        rw [hidx, hnd]
        exact Prod.ext rfl hlo

/-! ### Part 1: Horner packing of 140 trits at `0x2500..0x2958` into `0x2408..0x2420` -/

private def outBase : SymState :=
  { SymState.init with regs := RegFile.init.set .x3 (.c 0x2200) }

private theorem outBase_toState (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (h3 : s.getReg .x3 = 0x2200) : outBase.toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h3.symm

private theorem outBaseSteps {cfg : Config} {start stop : Word} {fuel : Nat} {r : Result}
    (checked : pathRun cfg Images.signImage stop fuel start outBase = some r)
    {s : MachineState} (hpc : s.pc = start) (h3 : s.getReg .x3 = 0x2200) (hm : r.obligs s) :
    Steps Images.signImage s r.steps r.cycles (r.toState s) := by
  have hs := (pathRun_sound cfg Images.signImage stop s _ _ _ _ checked
    ((Oblig.all_iff s _).mp hm)).1
  rwa [outBase_toState s _ hpc h3] at hs

shrincs_block signTailInit := pathRun {} Images.signImage 0x2098 6 0x2088 outBase
shrincs_block hornerOuterCheck := symRunAux {} (signSlice 0x2098 2) 0x2098 2 SymState.init
shrincs_block hornerOuterCnt := symRunAux {} (signSlice 0x20a0 3) 0x20a0 3 SymState.init
shrincs_block hornerOuterCnt3 := pathRun {} Images.signImage 0x20b0 2 0x20ac SymState.init
shrincs_block hornerStart := pathRun {} Images.signImage 0x20c0 5 0x20b0 SymState.init
shrincs_block hornerInnerCheck := symRunAux {} (signSlice 0x20c0 1) 0x20c0 1 SymState.init
shrincs_block hornerInnerBody := pathRun {} Images.signImage 0x20c0 7 0x20c4 SymState.init
shrincs_block hornerStore := pathRun {} Images.signImage 0x2098 6 0x20dc SymState.init

private theorem word_sub_one (n : Nat) (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + (-1#64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (-1#64 : Word).toNat = 2 ^ 64 - 1 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem word_sub_eight (a : Nat) (ha : 8 ≤ a) (hb : a < 2 ^ 64) :
    BitVec.ofNat 64 a + (-8#64) = BitVec.ofNat 64 (a - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    show (-8#64 : Word).toNat = 2 ^ 64 - 8 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a - 8 < 2 ^ 64)]
  omega

private theorem hornerStep_word (a : Nat) (t : Fin 3) :
    BitVec.ofNat 64 a * 3#64 + Requests.topBit64 t = BitVec.ofNat 64 (a * 3 + t.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Requests.topBit64_toNat,
    show (3#64 : Word).toNat = 3 by decide, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.mod_add_mod]

private theorem hornerInner_run (base cnt : Nat) (hcnt : cnt ≤ 40)
    (halign : base % 8 = 0) (hbound : base + 8 * cnt ≤ MEMORY_BYTES)
    (trits : Nat → Fin 3) :
    ∀ (rem k : Nat) (_hk : k + rem = cnt) (s : MachineState),
      s.pc = 0x20c0 →
      s.getReg .x19 = 3#64 →
      s.getReg .x22 = BitVec.ofNat 64 rem →
      s.getReg .x7 = BitVec.ofNat 64 (∑ i ∈ Finset.range k, (trits (rem + i)).val * 3 ^ i) →
      (0 < rem → s.getReg .x6 = BitVec.ofNat 64 (base + 8 * (rem - 1))) →
      (∀ i < cnt, MemWord s (base + 8 * i) (Requests.topBit64 (trits i))) →
      ∃ t, Steps Images.signImage s (7 * rem + 1) (10 * rem + 1) t ∧
        t.pc = 0x20dc ∧
        t.getReg .x7 = BitVec.ofNat 64 (∑ i ∈ Finset.range cnt, (trits i).val * 3 ^ i) ∧
        t.getReg .x3 = s.getReg .x3 ∧
        t.getReg .x18 = s.getReg .x18 ∧
        t.getReg .x19 = s.getReg .x19 ∧
        t.getReg .x20 = s.getReg .x20 ∧
        t.getReg .x21 = s.getReg .x21 ∧
        t.getMem = s.getMem := by
  intro rem
  induction rem with
  | zero =>
    intro k hk s hpc h19 h22 h7 _ _
    have hkc : k = cnt := by omega
    subst hkc
    let t := hornerInnerCheck.res.toState s
    have hs := signBlockSteps hornerInnerCheck (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState s) trivial
    have hpc' : t.pc = 0x20dc := by
      change (if s.getReg .x22 == 0#64 then (0x20dc : Word) else 0x20c4) = 0x20dc
      rw [h22]
      rfl
    refine ⟨t, hs.of_eq rfl rfl, hpc', ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change s.getReg .x7 = _
    simpa only [Nat.zero_add] using h7
  | succ rem ih =>
    intro k hk s hpc h19 h22 h7 h6 hmem
    let t₁ := hornerInnerCheck.res.toState s
    have hs₁ := signBlockSteps hornerInnerCheck (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState s) trivial
    have hpc₁ : t₁.pc = 0x20c4 := by
      change (if s.getReg .x22 == 0#64 then (0x20dc : Word) else 0x20c4) = 0x20c4
      rw [h22]
      have hne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 :=
        word_neNat (by omega) (by decide) (by omega)
      simp [hne]
    have h6val : t₁.getReg .x6 = BitVec.ofNat 64 (base + 8 * rem) := by
      change s.getReg .x6 = _
      simpa only [Nat.add_sub_cancel] using h6 (Nat.zero_lt_succ rem)
    have hacc : accessValid (t₁.getReg .x6) 8 = true := by
      rw [h6val]
      exact word_access (by omega) (by omega)
    let t₂ := hornerInnerBody.res.toState t₁
    have hobl : hornerInnerBody.res.obligs t₁ := by
      change accessValid (t₁.getReg .x6 + 0#64) 8 = true
      rw [show t₁.getReg .x6 + 0#64 = t₁.getReg .x6 from BitVec.add_zero _]
      exact hacc
    have hs₂ := blockSteps hornerInnerBody (s := t₁) hpc₁ hobl
    have h19' : t₂.getReg .x19 = 3#64 := h19
    have h22' : t₂.getReg .x22 = BitVec.ofNat 64 rem := by
      change s.getReg .x22 + (-1#64) = _
      rw [h22]
      exact word_sub_one rem (by omega)
    have h7' : t₂.getReg .x7 =
        BitVec.ofNat 64 (∑ i ∈ Finset.range (k + 1), (trits (rem + i)).val * 3 ^ i) := by
      change (s.getReg .x7 * s.getReg .x19 + s.getMem (t₁.getReg .x6)) = _
      rw [h7, h19, h6val]
      have hm : s.getMem (BitVec.ofNat 64 (base + 8 * rem)) = Requests.topBit64 (trits rem) :=
        hmem rem (by omega)
      rw [hm]
      have hsum_eq :
          (∑ i ∈ Finset.range (k + 1), (trits (rem + i)).val * 3 ^ i) =
          (∑ i ∈ Finset.range k, (trits (rem + 1 + i)).val * 3 ^ i) * 3 + (trits rem).val := by
        rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, Nat.mul_one, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show rem + (i + 1) = rem + 1 + i by omega, pow_succ, mul_assoc]
      rw [hsum_eq, hornerStep_word]
    have h6' : 0 < rem → t₂.getReg .x6 = BitVec.ofNat 64 (base + 8 * (rem - 1)) := by
      intro hpos
      change t₁.getReg .x6 + (-8#64) = _
      rw [h6val, word_sub_eight (base + 8 * rem) (by omega)
        (by unfold MEMORY_BYTES at hbound; omega)]
      congr 1
      omega
    have hmem' : ∀ i < cnt, MemWord t₂ (base + 8 * i) (Requests.topBit64 (trits i)) :=
      fun i hi => hmem i hi
    obtain ⟨t, ht, hpc_end, h7_end, h3_end, h18_end, h19_end, h20_end, h21_end, hmem_end⟩ :=
      ih (k + 1) (by rw [Nat.add_right_comm]; exact hk) t₂ rfl h19' h22' h7' h6' hmem'
    have hst_eq : hornerInnerCheck.res.steps + hornerInnerBody.res.steps + (7 * rem + 1) =
        7 * (rem + 1) + 1 := by
      change 1 + 6 + (7 * rem + 1) = _
      ring
    have hcy_eq : hornerInnerCheck.res.cycles + hornerInnerBody.res.cycles + (10 * rem + 1) =
        10 * (rem + 1) + 1 := by
      change 1 + 9 + (10 * rem + 1) = _
      ring
    have ht₂_3 : t₂.getReg .x3 = s.getReg .x3 := rfl
    have ht₂_18 : t₂.getReg .x18 = s.getReg .x18 := rfl
    have ht₂_19 : t₂.getReg .x19 = s.getReg .x19 := rfl
    have ht₂_20 : t₂.getReg .x20 = s.getReg .x20 := rfl
    have ht₂_21 : t₂.getReg .x21 = s.getReg .x21 := rfl
    have ht₂_mem : t₂.getMem = s.getMem := rfl
    exact ⟨t, Steps.of_eq ((hs₁.trans hs₂).trans ht) hst_eq hcy_eq,
      hpc_end, h7_end, h3_end.trans ht₂_3, h18_end.trans ht₂_18, h19_end.trans ht₂_19,
      h20_end.trans ht₂_20, h21_end.trans ht₂_21, hmem_end.trans ht₂_mem⟩

private structure HornerInv (sig : Spec.Sig) (g : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x2098
  outBase : s.getReg .x3 = 0x2200
  idx : s.getReg .x18 = BitVec.ofNat 64 g
  const3 : s.getReg .x19 = 3#64
  tritPtr : s.getReg .x20 = BitVec.ofNat 64 (0x2500 + 320 * g)
  twPtr : s.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * g)
  trits : SigTrits s sig
  tw0 : 0 < g → MemWord s 0x2408 (Spec.sigTw0 sig)
  tw1 : 1 < g → MemWord s 0x2410 (Spec.sigTw1 sig)
  tw2 : 2 < g → MemWord s 0x2418 (Spec.sigTw2 sig)
  tw3 : 3 < g → MemWord s 0x2420 ((Spec.sigTw3 sig).setWidth 64)

private theorem packTritsNat_range_eq (cnt : Nat) (trits : Fin cnt → Fin 3)
    (tritsNat : Nat → Fin 3) (heq : ∀ i : Fin cnt, tritsNat i.val = trits i) :
    (∑ i ∈ Finset.range cnt, (tritsNat i).val * 3 ^ i) = Spec.packTritsNat cnt trits := by
  unfold Spec.packTritsNat
  rw [← Fin.sum_univ_eq_sum_range (f := fun i => (tritsNat i).val * 3 ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heq i]

private theorem hornerStep (sig : Spec.Sig) (g : Nat) (hg : g < 4)
    (s : MachineState) (hs : HornerInv sig g s) :
    ∃ t, Steps Images.signImage s (if g < 3 then 295 else 156) (if g < 3 then 415 else 216) t ∧
      HornerInv sig (g + 1) t ∧
      Frame s t (fun a => a = 0x2408 + 8 * g) := by
  let t₁ := hornerOuterCheck.res.toState s
  have hs₁ := signBlockSteps hornerOuterCheck (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial
  have hpc₁ : t₁.pc = 0x20a0 := by
    change (if !BitVec.ult (s.getReg .x18) 4#64 then (0x20f0 : Word) else 0x20a0) = 0x20a0
    rw [hs.idx]
    simp [BitVec.ult, word_toNat_of_lt g (by omega : g < 2 ^ 64), show g < 4 from hg]
  let t₂ := hornerOuterCnt.res.toState t₁
  have hs₂ := signBlockSteps hornerOuterCnt (s := t₁)
    (signSlice_code (by decide) (by decide) (by decide)) (hpc₁ ▸ SymState.init_toState t₁) trivial
  have hpc₂ : t₂.pc = if g < 3 then 0x20b0 else 0x20ac := by
    change (if !(s.getReg .x18 == 3#64) then (0x20b0 : Word) else 0x20ac) = _
    rw [hs.idx]
    by_cases hg3 : g < 3
    · have hne : BitVec.ofNat 64 g ≠ 3#64 := word_neNat (by omega) (by decide) (by omega)
      simp [hg3, hne]
    · have hg3' : g = 3 := by omega
      subst hg3'
      simp
  let cnt := if g < 3 then 40 else 20
  have hcnt_le : cnt ≤ 40 := by dsimp [cnt]; split_ifs <;> omega
  let base := 0x2500 + 320 * g
  let tritsNat : Nat → Fin 3 := fun i =>
    if hi : 40 * g + i < 140 then Spec.sigChainTrit sig ⟨40 * g + i, hi⟩ else ⟨0, by decide⟩
  have hrun (u : MachineState) (hup : u.pc = 0x20b0) (hu22 : u.getReg .x22 = BitVec.ofNat 64 cnt)
      (hu3 : u.getReg .x3 = 0x2200) (hu18 : u.getReg .x18 = BitVec.ofNat 64 g)
      (hu19 : u.getReg .x19 = 3#64) (hu20 : u.getReg .x20 = BitVec.ofNat 64 base)
      (hu21 : u.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * g))
      (humem : u.getMem = s.getMem) :
      ∃ v, Steps Images.signImage u (4 + (7 * cnt + 1) + 5) (4 + (10 * cnt + 1) + 5) v ∧
        HornerInv sig (g + 1) v ∧ Frame s v (fun a => a = 0x2408 + 8 * g) := by
    let u₁ := hornerStart.res.toState u
    have hsu₁ := blockSteps hornerStart hup trivial
    have hu₁6 : u₁.getReg .x6 = BitVec.ofNat 64 (base + 8 * (cnt - 1)) := by
      change u.getReg .x20 + ((u.getReg .x22 + (-1#64)) <<< 3) = _
      have hpos : 0 < cnt := by dsimp [cnt]; split_ifs <;> omega
      rw [hu20, hu22, show cnt = (cnt - 1) + 1 by omega, word_sub_one (cnt - 1) (by omega),
        word_shiftNat, word_addNat]
      congr 1
      omega
    have hu₁trits : ∀ i < cnt, MemWord u₁ (base + 8 * i) (Requests.topBit64 (tritsNat i)) := by
      intro i hi
      change u.getMem (BitVec.ofNat 64 (base + 8 * i)) = _
      rw [humem]
      have hlt140 : 40 * g + i < 140 := by dsimp [cnt] at hi; split_ifs at hi <;> omega
      have htr := hs.trits ⟨40 * g + i, hlt140⟩
      unfold MemTrit tritArrayAddr at htr
      rw [show 0x2500 + 8 * (40 * g + i) = base + 8 * i by dsimp [base]; omega] at htr
      dsimp only [tritsNat]
      rw [dif_pos hlt140]
      exact htr
    obtain ⟨u₂, hsu₂, hpc₂, hu₂7, hu₂3, hu₂18, hu₂19, hu₂20, hu₂21, hu₂mem⟩ :=
      hornerInner_run base cnt hcnt_le (by dsimp [base]; omega)
        (by unfold MEMORY_BYTES; dsimp [base, cnt]; split_ifs <;> omega)
        tritsNat cnt 0 (by omega) u₁ rfl hu19 hu22 rfl (fun _ => hu₁6) hu₁trits
    have hu₂21' : u₂.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * g) := hu₂21.trans hu21
    have hacc21 : accessValid (u₂.getReg .x21) 8 = true := by
      rw [hu₂21']
      exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
    let v := hornerStore.res.toState u₂
    have hobl21 : hornerStore.res.obligs u₂ := by
      change accessValid (u₂.getReg .x21 + 0#64) 8 = true
      rw [show u₂.getReg .x21 + 0#64 = u₂.getReg .x21 from BitVec.add_zero _]
      exact hacc21
    have hsv := blockSteps hornerStore hpc₂ hobl21
    have hu₁mem : u₁.getMem = u.getMem := rfl
    have hstoreMem : ∀ a : Word, v.getMem a =
        if a = BitVec.ofNat 64 (0x2408 + 8 * g) then
          BitVec.ofNat 64 (∑ i ∈ Finset.range cnt, (tritsNat i).val * 3 ^ i)
        else s.getMem a := by
      intro a
      dsimp only [v]
      rw [Result.toState_getMem]
      simp only [memEval, hornerStore.res, Addr.eval, E.eval, BitVec.add_zero,
        hu₂21', hu₂7, hu₂mem, hu₁mem, humem, beq_iff_eq, eq_comm (a := BitVec.ofNat 64 (0x2408 + 8 * g))]
    have hframe : Frame s v (fun a => a = 0x2408 + 8 * g) := by
      intro a ha hne
      rw [hstoreMem, if_neg (word_neNat ha (by omega) hne)]
    have hstored : MemWord v (0x2408 + 8 * g)
        (BitVec.ofNat 64 (∑ i ∈ Finset.range cnt, (tritsNat i).val * 3 ^ i)) := by
      change v.getMem (BitVec.ofNat 64 (0x2408 + 8 * g)) = _
      rw [hstoreMem, if_pos rfl]
    have hv3 : v.getReg .x3 = 0x2200 := hu₂3.trans hu3
    have hv18 : v.getReg .x18 = BitVec.ofNat 64 (g + 1) := by
      change u₂.getReg .x18 + 1#64 = _
      rw [hu₂18, show u₁.getReg .x18 = u.getReg .x18 from rfl, hu18]
      exact word_addNat g 1
    have hv19 : v.getReg .x19 = 3#64 := hu₂19.trans hu19
    have hv20 : v.getReg .x20 = BitVec.ofNat 64 (0x2500 + 320 * (g + 1)) := by
      change u₂.getReg .x20 + 320#64 = _
      rw [hu₂20, show u₁.getReg .x20 = u.getReg .x20 from rfl, hu20]
      dsimp [base]
      rw [word_addNat, show 0x2500 + 320 * g + 320 = 0x2500 + 320 * (g + 1) by omega]
    have hv21 : v.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * (g + 1)) := by
      change u₂.getReg .x21 + 8#64 = _
      rw [hu₂21, show u₁.getReg .x21 = u.getReg .x21 from rfl, hu21, word_addNat,
        show 0x2408 + 8 * g + 8 = 0x2408 + 8 * (g + 1) by omega]
    have hvtrits : SigTrits v sig :=
      hframe.sigTrits (fun j => by unfold tritArrayAddr; have := j.isLt; omega) hs.trits
    refine ⟨v, Steps.of_eq ((hsu₁.trans hsu₂).trans hsv)
      (by rw [show hornerStart.res.steps = 4 from rfl, show hornerStore.res.steps = 5 from rfl])
      (by rw [show hornerStart.res.cycles = 4 from rfl, show hornerStore.res.cycles = 5 from rfl]),
      ⟨rfl, hv3, hv18, hv19, hv20, hv21, hvtrits, ?_, ?_, ?_, ?_⟩, hframe⟩
    · intro h0
      by_cases hg0 : g = 0
      · subst hg0
        have hst := hstored
        simp only [cnt, show (0 : Nat) < 3 by decide, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hst
        rw [packTritsNat_range_eq 40 (fun i : Fin 40 => Spec.sigChainTrit sig ⟨i.val, by omega⟩)
          tritsNat (fun i => by dsimp [tritsNat]; rw [dif_pos (by omega)]; simp only [Nat.zero_add])] at hst
        exact hst
      · exact (hframe 0x2408 (by decide) (by omega)).trans (hs.tw0 (by omega))
    · intro h1
      by_cases hg1 : g = 1
      · subst hg1
        have hst := hstored
        simp only [cnt, show (1 : Nat) < 3 by decide, ↓reduceIte,
          show 0x2408 + 8 * 1 = 0x2410 by decide] at hst
        rw [packTritsNat_range_eq 40 (fun i : Fin 40 => Spec.sigChainTrit sig ⟨40 + i.val, by omega⟩)
          tritsNat (fun i => by dsimp [tritsNat]; rw [dif_pos (by omega)])] at hst
        exact hst
      · exact (hframe 0x2410 (by decide) (by omega)).trans (hs.tw1 (by omega))
    · intro h2
      by_cases hg2 : g = 2
      · subst hg2
        have hst := hstored
        simp only [cnt, show (2 : Nat) < 3 by decide, ↓reduceIte,
          show 0x2408 + 8 * 2 = 0x2418 by decide] at hst
        rw [packTritsNat_range_eq 40 (fun i : Fin 40 => Spec.sigChainTrit sig ⟨80 + i.val, by omega⟩)
          tritsNat (fun i => by dsimp [tritsNat]; rw [dif_pos (by omega)])] at hst
        exact hst
      · exact (hframe 0x2418 (by decide) (by omega)).trans (hs.tw2 (by omega))
    · intro h3
      have hg3 : g = 3 := by omega
      subst hg3
      have hst := hstored
      simp only [cnt, show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte,
        show 0x2408 + 8 * 3 = 0x2420 by decide] at hst
      rw [packTritsNat_range_eq 20 (fun i : Fin 20 => Spec.sigChainTrit sig ⟨120 + i.val, by omega⟩)
        tritsNat (fun i => by dsimp [tritsNat]; rw [dif_pos (by omega)])] at hst
      change MemWord v 0x2420 ((Spec.sigTw3 sig).setWidth 64)
      have hlt32 : Spec.packTritsNat 20 (fun i : Fin 20 => Spec.sigChainTrit sig ⟨120 + i.val, by omega⟩) < 2 ^ 32 :=
        (Spec.packTritsNat_lt 20 _).trans (by decide)
      have hw : (Spec.sigTw3 sig).setWidth 64 =
          BitVec.ofNat 64 (Spec.packTritsNat 20 (fun i : Fin 20 => Spec.sigChainTrit sig ⟨120 + i.val, by omega⟩)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [Spec.sigTw3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (hlt32.trans (by decide))]
      rw [hw]
      exact hst
  by_cases hg3 : g < 3
  · rw [if_pos hg3] at hpc₂ ⊢
    have ht22 : t₂.getReg .x22 = BitVec.ofNat 64 cnt := by
      simp only [cnt, if_pos hg3]
      rfl
    obtain ⟨v, hsv, hv, hf⟩ := hrun t₂ hpc₂ ht22 hs.outBase hs.idx hs.const3 hs.tritPtr hs.twPtr rfl
    exact ⟨v, Steps.of_eq ((hs₁.trans hs₂).trans hsv)
      (by rw [show hornerOuterCheck.res.steps = 2 from rfl, show hornerOuterCnt.res.steps = 3 from rfl]; dsimp [cnt]; rw [if_pos hg3])
      (by rw [show hornerOuterCheck.res.cycles = 2 from rfl, show hornerOuterCnt.res.cycles = 3 from rfl]; dsimp [cnt]; rw [if_pos hg3, if_pos hg3]),
      hv, hf⟩
  · rw [if_neg hg3] at hpc₂ ⊢
    let t₃ := hornerOuterCnt3.res.toState t₂
    have hs₃ := blockSteps hornerOuterCnt3 hpc₂ trivial
    have ht22 : t₃.getReg .x22 = BitVec.ofNat 64 cnt := by
      simp only [cnt, if_neg hg3]
      rfl
    obtain ⟨v, hsv, hv, hf⟩ := hrun t₃ rfl ht22 hs.outBase hs.idx hs.const3 hs.tritPtr hs.twPtr rfl
    exact ⟨v, Steps.of_eq (((hs₁.trans hs₂).trans hs₃).trans hsv)
      (by rw [show hornerOuterCheck.res.steps = 2 from rfl, show hornerOuterCnt.res.steps = 3 from rfl, show hornerOuterCnt3.res.steps = 1 from rfl]; dsimp [cnt]; rw [if_neg hg3])
      (by rw [show hornerOuterCheck.res.cycles = 2 from rfl, show hornerOuterCnt.res.cycles = 3 from rfl, show hornerOuterCnt3.res.cycles = 1 from rfl]; dsimp [cnt]; rw [if_neg hg3, if_neg hg3]),
      hv, hf⟩

private theorem hornerAll (sig : Spec.Sig) (s : MachineState)
    (hp : s.pc = 0x2088) (hout : s.getReg .x3 = 0x2200) (htrits : SigTrits s sig) :
    ∃ t, Steps Images.signImage s 1047 1467 t ∧
      t.pc = 0x20f0 ∧
      t.getReg .x3 = 0x2200 ∧
      MemWord t 0x2408 (Spec.sigTw0 sig) ∧
      MemWord t 0x2410 (Spec.sigTw1 sig) ∧
      MemWord t 0x2418 (Spec.sigTw2 sig) ∧
      MemWord t 0x2420 ((Spec.sigTw3 sig).setWidth 64) ∧
      Frame s t (fun a => 0x2408 ≤ a ∧ a < 0x2428) := by
  let t₀ := signTailInit.res.toState s
  have hs₀ := outBaseSteps signTailInit hp hout trivial
  have htrits0 : SigTrits t₀ sig := fun j => by
    change t₀.getMem (BitVec.ofNat 64 (tritArrayAddr j.val)) = _
    have hm : t₀.getMem = s.getMem := rfl
    rw [hm]
    exact htrits j
  have hinv0 : HornerInv sig 0 t₀ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, htrits0,
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  obtain ⟨t₁, hs₁, hinv1, hf₁⟩ := hornerStep sig 0 (by decide) t₀ hinv0
  obtain ⟨t₂, hs₂, hinv2, hf₂⟩ := hornerStep sig 1 (by decide) t₁ hinv1
  obtain ⟨t₃, hs₃, hinv3, hf₃⟩ := hornerStep sig 2 (by decide) t₂ hinv2
  obtain ⟨t₄, hs₄, hinv4, hf₄⟩ := hornerStep sig 3 (by decide) t₃ hinv3
  let t₅ := hornerOuterCheck.res.toState t₄
  have hs₅ := signBlockSteps hornerOuterCheck (s := t₄)
    (signSlice_code (by decide) (by decide) (by decide)) (hinv4.pc ▸ SymState.init_toState t₄) trivial
  have hpc₅ : t₅.pc = 0x20f0 := by
    change (if !BitVec.ult (t₄.getReg .x18) 4#64 then (0x20f0 : Word) else 0x20a0) = 0x20f0
    rw [hinv4.idx]
    decide
  have hframe : Frame s t₅ (fun a => 0x2408 ≤ a ∧ a < 0x2428) := by
    have hf0 : Frame s t₀ (fun a => 0x2408 ≤ a ∧ a < 0x2428) := fun _ _ _ => rfl
    have hf5 : Frame t₄ t₅ (fun a => 0x2408 ≤ a ∧ a < 0x2428) := fun _ _ _ => rfl
    exact hf0.trans ((hf₁.weaken (fun a ha => by omega)).trans
      ((hf₂.weaken (fun a ha => by omega)).trans
      ((hf₃.weaken (fun a ha => by omega)).trans
      ((hf₄.weaken (fun a ha => by omega)).trans hf5))))
  refine ⟨t₅, Steps.of_eq (((((hs₀.trans hs₁).trans hs₂).trans hs₃).trans hs₄).trans hs₅)
    (by rw [show signTailInit.res.steps = 4 from rfl, show hornerOuterCheck.res.steps = 2 from rfl]; norm_num)
    (by rw [show signTailInit.res.cycles = 4 from rfl, show hornerOuterCheck.res.cycles = 2 from rfl]; norm_num),
    hpc₅, hinv4.outBase, hinv4.tw0 (by decide), hinv4.tw1 (by decide), hinv4.tw2 (by decide),
    hinv4.tw3 (by decide), hframe⟩

/-! ### Part 2: Embedding 140 carrier bits into bit 63 of `w1` across the 4 chain-slot ranges -/

shrincs_block embedInit := pathRun {} Images.signImage 0x2100 5 0x20f0 SymState.init
shrincs_block embedOuterCheck := symRunAux {} (signSlice 0x2100 2) 0x2100 2 SymState.init
shrincs_block embedOuterR0Check := symRunAux {} (signSlice 0x2108 1) 0x2108 1 SymState.init
shrincs_block embedOuterR1Check := symRunAux {} (signSlice 0x210c 2) 0x210c 2 SymState.init
shrincs_block embedOuterR2Check := symRunAux {} (signSlice 0x2114 2) 0x2114 2 SymState.init
shrincs_block embedR0 := pathRun {} Images.signImage 0x2150 4 0x212c SymState.init
shrincs_block embedR1 := pathRun {} Images.signImage 0x2150 4 0x2138 SymState.init
shrincs_block embedR2 := pathRun {} Images.signImage 0x2150 4 0x2144 SymState.init
shrincs_block embedR3 := pathRun {} Images.signImage 0x2150 5 0x211c SymState.init
shrincs_block embedInnerCheck := symRunAux {} (signSlice 0x2150 1) 0x2150 1 SymState.init
shrincs_block embedInnerBody := symRunAux {} (signSlice 0x2154 12) 0x2154 12 SymState.init
shrincs_block embedReload := pathRun {} Images.signImage 0x2150 5 0x2184 SymState.init
shrincs_block embedNextRange := pathRun {} Images.signImage 0x2100 3 0x2194 SymState.init

private def embedWordPtr (j : Nat) : Nat :=
  if j < 64 then 0x2408 else if j < 128 then 0x2410 else 0x2418

private def embedCurTw (sig : Spec.Sig) (j : Nat) : Word :=
  if j < 64 then Spec.sigTw0 sig >>> j
  else if j < 128 then Spec.sigTw1 sig >>> (j - 64)
  else Spec.sigTw2 sig >>> (j - 128)

private def embedRem (j : Nat) : Nat :=
  if j < 64 then 64 - j else if j < 128 then 128 - j else 192 - j

private theorem embedBit_eq_carrierBit (sig : Spec.Sig) (j : Fin 140) :
    (embedCurTw sig j.val &&& 1#64) <<< 63 =
      (Spec.carrierBit sig j).zeroExtend 64 <<< 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hb, decide_true, Bool.true_and]
  by_cases h63 : b < 63
  · simp [h63]
  · have hb63 : b = 63 := by omega
    subst hb63
    simp only [show ¬ (63 < 63) by omega, decide_false, Bool.false_and, Bool.not_false,
      Nat.sub_self, show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true,
      Nat.zero_lt_one, decide_true, Bool.true_and]
    change (embedCurTw sig j.val).getLsbD 0 = (Spec.carrierBit sig j).getLsbD 0
    unfold embedCurTw Spec.carrierBit
    by_cases h64 : j.val < 64
    · simp [h64]
    · by_cases h128 : j.val < 128
      · simp [h64, h128]
      · simp [h64, h128]

private theorem embedNode_eq (sig : Spec.Sig) (j : Fin 140) (w : Word)
    (hw : (w <<< 1) >>> 1 = ((Spec.sigNode sig (Spec.chainNodeIdx j)).2 <<< 1) >>> 1) :
    ((w <<< 1) >>> 1) ||| ((Spec.carrierBit sig j).zeroExtend 64 <<< 63) =
      (Spec.sigNode sig (Spec.chainNodeIdx j)).2 := by
  rw [hw]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h63 : b < 63
  · simp [h63, show 1 + b < 64 by omega]
  · have hb63 : b = 63 := by omega
    subst hb63
    simp only [show ¬ (63 < 63) by omega, decide_false, Bool.false_and, Bool.not_false,
      Nat.sub_self, Bool.false_or, Nat.zero_lt_one, decide_true, Bool.true_and]
    change (Spec.carrierBit sig j).getLsbD 0 = (Spec.sigNode sig (Spec.chainNodeIdx j)).2.getLsbD 63
    unfold Spec.chainNodeIdx Spec.sigNode
    by_cases h49 : j.val < 49
    · have h76 : j.val < 76 := by omega
      simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
        show 5 + j.val < 54 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]
    · by_cases h55 : j.val < 55
      · have h76 : j.val < 76 := by omega
        simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
          show ¬ (5 + j.val < 54) by omega, show 5 + j.val < 60 by omega, ↓reduceDIte]
        have hj : (⟨5 + j.val - 5, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
        rw [hj]
        simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]
      · by_cases h76 : j.val < 76
        · simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
            show ¬ (5 + j.val < 54) by omega, show ¬ (5 + j.val < 60) by omega,
            show 5 + j.val < 90 by omega, ↓reduceDIte, show 5 + j.val - 60 < 21 by omega]
          have hj : (⟨5 + j.val - 5, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
          rw [hj]
          simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]
        · by_cases h98 : j.val < 98
          · simp only [h76, h98, ↓reduceIte, show ¬ (14 + j.val = 0) by omega,
              show ¬ (14 + j.val < 5) by omega, show ¬ (14 + j.val < 54) by omega,
              show ¬ (14 + j.val < 60) by omega, show ¬ (14 + j.val < 90) by omega,
              show 14 + j.val < 122 by omega, ↓reduceDIte, show 14 + j.val - 90 < 22 by omega]
            have hj : (⟨14 + j.val - 14, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
            rw [hj]
            simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]
          · by_cases h118 : j.val < 118
            · simp only [h76, h98, h118, ↓reduceIte, show ¬ (24 + j.val = 0) by omega,
                show ¬ (24 + j.val < 5) by omega, show ¬ (24 + j.val < 54) by omega,
                show ¬ (24 + j.val < 60) by omega, show ¬ (24 + j.val < 90) by omega,
                show ¬ (24 + j.val < 122) by omega, show 24 + j.val < 151 by omega, ↓reduceDIte,
                show 24 + j.val - 122 < 20 by omega]
              have hj : (⟨24 + j.val - 24, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
              rw [hj]
              simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
                show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]
            · simp only [h76, h98, h118, ↓reduceIte, show ¬ (33 + j.val = 0) by omega,
                show ¬ (33 + j.val < 5) by omega, show ¬ (33 + j.val < 54) by omega,
                show ¬ (33 + j.val < 60) by omega, show ¬ (33 + j.val < 90) by omega,
                show ¬ (33 + j.val < 122) by omega, show ¬ (33 + j.val < 151) by omega, ↓reduceDIte,
                show 33 + j.val - 151 < 22 by omega]
              have hj : (⟨33 + j.val - 33, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
              rw [hj]
              simp only [Spec.chainSlotNode, BitVec.getLsbD_cast, BitVec.getLsbD_append,
                show ¬ (63 < 63) by decide, ↓reduceIte, Nat.sub_self]

private theorem embedSlot_addr (j0 k len base : Nat)
    (hbase : base = if j0 = 0 then 208 else if j0 = 76 then 1568 else if j0 = 98 then 2080 else 2544)
    (hlen : len = if j0 = 0 then 76 else if j0 = 76 then 22 else if j0 = 98 then 20 else 22)
    (hrange : j0 = 0 ∨ j0 = 76 ∨ j0 = 98 ∨ j0 = 118) (hk : k < len) :
    128 + 16 * (Spec.chainNodeIdx ⟨j0 + k, by rcases hrange with rfl | rfl | rfl | rfl <;> simp_all <;> omega⟩).val =
      base + 16 * k := by
  rcases hrange with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte] at hbase hlen; subst hbase hlen
    simp only [Spec.chainNodeIdx, Nat.zero_add, hk, ↓reduceIte]; omega
  · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hbase hlen; subst hbase hlen
    simp only [Spec.chainNodeIdx, show ¬ (76 + k < 76) by omega,
      show 76 + k < 98 by omega, ↓reduceIte]; omega
  · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hbase hlen
    subst hbase hlen
    simp only [Spec.chainNodeIdx, show ¬ (98 + k < 76) by omega,
      show ¬ (98 + k < 98) by omega, show 98 + k < 118 by omega, ↓reduceIte]; omega
  · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide,
      show ¬ (118 = 98) by decide, ↓reduceIte] at hbase hlen
    subst hbase hlen
    simp only [Spec.chainNodeIdx, show ¬ (118 + k < 76) by omega,
      show ¬ (118 + k < 98) by omega, show ¬ (118 + k < 118) by omega, ↓reduceIte]; omega

private theorem word_ushiftRight_one (x : Word) (n : Nat) :
    (x >>> n) >>> 1 = x >>> (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, pow_one, ← pow_succ]

private theorem embedReload_x10 (s : MachineState) :
    (embedReload.res.toState s).getReg .x10 = s.getReg .x10 + 8#64 := rfl

private theorem embedReload_x11 (s : MachineState) :
    (embedReload.res.toState s).getReg .x11 = s.getMem (s.getReg .x10 + 8#64) := rfl

private theorem embedReload_x12 (s : MachineState) :
    (embedReload.res.toState s).getReg .x12 = 64#64 := rfl

private theorem embedReload_pc (s : MachineState) :
    (embedReload.res.toState s).pc = 0x2150 := rfl

private theorem embedReload_x3 (s : MachineState) :
    (embedReload.res.toState s).getReg .x3 = s.getReg .x3 := rfl

private theorem embedReload_x13 (s : MachineState) :
    (embedReload.res.toState s).getReg .x13 = s.getReg .x13 := rfl

private theorem embedReload_x14 (s : MachineState) :
    (embedReload.res.toState s).getReg .x14 = s.getReg .x14 := rfl

private theorem embedReload_x15 (s : MachineState) :
    (embedReload.res.toState s).getReg .x15 = s.getReg .x15 := rfl

private theorem embedInnerBody_x3 (s : MachineState) :
    (embedInnerBody.res.toState s).getReg .x3 = s.getReg .x3 := rfl

private theorem embedInnerBody_x15 (s : MachineState) :
    (embedInnerBody.res.toState s).getReg .x15 = s.getReg .x15 := rfl

private theorem embedInnerCheck_x3 (s : MachineState) :
    (embedInnerCheck.res.toState s).getReg .x3 = s.getReg .x3 := rfl

private theorem embedInnerCheck_x15 (s : MachineState) :
    (embedInnerCheck.res.toState s).getReg .x15 = s.getReg .x15 := rfl

private theorem embedInnerBody_mem (s : MachineState) (a : Word) :
    (embedInnerBody.res.toState s).getMem a =
      if a = s.getReg .x13 + 8#64 then
        ((s.getMem (s.getReg .x13 + 8#64) <<< 1) >>> 1) |||
          ((s.getReg .x11 &&& 1#64) <<< 63)
      else s.getMem a := by
  rw [Result.toState_getMem]
  simp only [memEval, embedInnerBody.res, Addr.eval, E.eval, BinOp.eval,
    show ((1#64 : Word).toNat % 64) = 1 by decide,
    show ((63#64 : Word).toNat % 64) = 63 by decide, beq_iff_eq]

private theorem embedInnerBody_x11 (s : MachineState) :
    (embedInnerBody.res.toState s).getReg .x11 = s.getReg .x11 >>> 1 := by
  rw [Result.toState_getReg]
  simp only [embedInnerBody.res, RegFile.get, E.eval, BinOp.eval,
    show ((1#64 : Word).toNat % 64) = 1 by decide]

private theorem embedInnerBody_pc (s : MachineState) :
    (embedInnerBody.res.toState s).pc =
      if !((embedInnerBody.res.toState s).getReg .x12 == 0#64) then (0x2150 : Word) else 0x2184 := by
  rw [Result.toState_pc]
  simp only [embedInnerBody.res, E.eval]
  rfl

private theorem word_clear63_idem (x : Word) :
    (((x <<< 1) >>> 1) <<< 1) >>> 1 = (x <<< 1) >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.true_and]
  by_cases h63 : b < 63
  · simp [h63, show 1 + b < 64 by omega]
  · have hb63 : b = 63 := by omega
    subst hb63
    simp

private theorem preSigNode_clear63 (sig : Spec.Sig) (i : Fin 182) :
    ((preSigNode sig i).2 <<< 1) >>> 1 = ((Spec.sigNode sig i).2 <<< 1) >>> 1 := by
  unfold preSigNode
  split_ifs <;> first | rfl | exact word_clear63_idem _

private def reloadCount (j0 k : Nat) : Nat :=
  (if j0 ≤ 63 ∧ 63 < j0 + k then 1 else 0) + (if j0 ≤ 127 ∧ 127 < j0 + k then 1 else 0)

private theorem embedInner_step (sig : Spec.Sig) (j0 k len base rem : Nat)
    (hrange : j0 = 0 ∨ j0 = 76 ∨ j0 = 98 ∨ j0 = 118)
    (hbase : base = if j0 = 0 then 208 else if j0 = 76 then 1568 else if j0 = 98 then 2080 else 2544)
    (hlen : len = if j0 = 0 then 76 else if j0 = 76 then 22 else if j0 = 98 then 20 else 22)
    (hk : k + (rem + 1) = len) (s : MachineState)
    (hpc : s.pc = 0x2150)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k)))
    (h11 : s.getReg .x11 = embedCurTw sig (j0 + k))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k)))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (base + 16 * k))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (rem + 1))
    (htw1 : MemWord s 0x2410 (Spec.sigTw1 sig))
    (htw2 : MemWord s 0x2418 (Spec.sigTw2 sig))
    (hpre : ∀ i, k ≤ i → i < len → ∀ hj : j0 + i < 140,
      MemWord s (base + 16 * i + 8) (preSigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2) :
    ∃ (t : MachineState) (hj_lt : j0 + k < 140),
      Steps Images.signImage s
          (13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k))
          (13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k)) t ∧
        t.pc = 0x2150 ∧
        t.getReg .x3 = s.getReg .x3 ∧
        t.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k + 1)) ∧
        t.getReg .x11 = embedCurTw sig (j0 + k + 1) ∧
        t.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k + 1)) ∧
        t.getReg .x13 = BitVec.ofNat 64 (base + 16 * (k + 1)) ∧
        t.getReg .x14 = BitVec.ofNat 64 rem ∧
        t.getReg .x15 = s.getReg .x15 ∧
        MemWord t 0x2410 (Spec.sigTw1 sig) ∧
        MemWord t 0x2418 (Spec.sigTw2 sig) ∧
        MemWord t (base + 16 * k + 8) (Spec.sigNode sig (Spec.chainNodeIdx ⟨j0 + k, hj_lt⟩)).2 ∧
        (∀ i, k + 1 ≤ i → i < len → ∀ hj : j0 + i < 140,
          MemWord t (base + 16 * i + 8) (preSigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2) ∧
        Frame s t (fun a => a % 16 = 8 ∧ base + 16 * k ≤ a ∧ a < base + 16 * len) := by
  have hlen_le : len ≤ 76 := by
    rcases hrange with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte] at hlen; omega
    · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hlen; omega
    · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hlen; omega
    · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide, show ¬ (118 = 98) by decide, ↓reduceIte] at hlen; omega
  have hbase16 : base % 16 = 0 := by
    rcases hrange with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte] at hbase; omega
    · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hbase; omega
    · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hbase; omega
    · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide, show ¬ (118 = 98) by decide, ↓reduceIte] at hbase; omega
  have hbase8 : base % 8 = 0 := by omega
  have hj_lt : j0 + k < 140 := by
    rcases hrange with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte] at hlen; omega
    · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hlen; omega
    · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hlen; omega
    · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide, show ¬ (118 = 98) by decide, ↓reduceIte] at hlen; omega
  have hbase_lt : base + 16 * len ≤ 2896 := by
    rcases hrange with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte] at hbase hlen; omega
    · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hbase hlen; omega
    · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hbase hlen; omega
    · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide, show ¬ (118 = 98) by decide, ↓reduceIte] at hbase hlen; omega
  have hslot_lt : base + 16 * k + 8 < 2896 := by omega
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ = embedInnerCheck.res.toState s := ⟨_, rfl⟩
  have hs₁ : Steps Images.signImage s embedInnerCheck.res.steps embedInnerCheck.res.cycles t₁ := by
    rw [ht₁]
    exact signBlockSteps embedInnerCheck (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState s) trivial
  have hpc₁ : t₁.pc = 0x2154 := by
    rw [ht₁]
    change (if s.getReg .x14 == 0#64 then (0x2194 : Word) else 0x2154) = 0x2154
    rw [h14]
    have hne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 :=
      word_neNat (by omega) (by decide) (by omega)
    simp [hne]
  have ht₁_mem : t₁.getMem = s.getMem := by rw [ht₁]; rfl
  have ht₁_11 : t₁.getReg .x11 = embedCurTw sig (j0 + k) := by
    rw [show t₁.getReg .x11 = s.getReg .x11 from by rw [ht₁]; rfl]; exact h11
  have ht₁_12 : t₁.getReg .x12 = s.getReg .x12 := by rw [ht₁]; rfl
  have ht1_13 : t₁.getReg .x13 = BitVec.ofNat 64 (base + 16 * k) := by
    rw [show t₁.getReg .x13 = s.getReg .x13 from by rw [ht₁]; rfl]; exact h13
  have ht₁_14 : t₁.getReg .x14 = s.getReg .x14 := by rw [ht₁]; rfl
  have hacc13 : accessValid (t₁.getReg .x13 + 8#64) 8 = true := by
    rw [ht1_13, word_addNat]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, t₂ = embedInnerBody.res.toState t₁ := ⟨_, rfl⟩
  have hs₂ : Steps Images.signImage t₁ embedInnerBody.res.steps embedInnerBody.res.cycles t₂ := by
    rw [ht₂]
    exact signBlockSteps embedInnerBody (s := t₁)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc₁ ▸ SymState.init_toState t₁) hacc13
  have hrem_pos : 0 < embedRem (j0 + k) := by unfold embedRem; split_ifs <;> omega
  have hrem_lt : embedRem (j0 + k) ≤ 64 := by unfold embedRem; split_ifs <;> omega
  have h12' : t₂.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k) - 1) := by
    rw [ht₂]
    change t₁.getReg .x12 + (-1#64) = _
    rw [ht₁_12, h12, show embedRem (j0 + k) = (embedRem (j0 + k) - 1) + 1 by omega]
    exact word_sub_one (embedRem (j0 + k) - 1) (by omega)
  have ht₂_13 : t₂.getReg .x13 = BitVec.ofNat 64 (base + 16 * (k + 1)) := by
    rw [ht₂]
    change t₁.getReg .x13 + 16#64 = _
    rw [ht1_13, word_addNat, show base + 16 * k + 16 = base + 16 * (k + 1) by omega]
  have ht₂_14 : t₂.getReg .x14 = BitVec.ofNat 64 rem := by
    rw [ht₂]
    change t₁.getReg .x14 + (-1#64) = _
    rw [ht₁_14, h14]
    exact word_sub_one rem (by omega)
  have ht₂_mem : ∀ a : Word, t₂.getMem a =
      if a = BitVec.ofNat 64 (base + 16 * k + 8) then
        (Spec.sigNode sig (Spec.chainNodeIdx ⟨j0 + k, hj_lt⟩)).2
      else s.getMem a := by
    intro a
    rw [ht₂, embedInnerBody_mem, ht₁_mem, ht1_13, ht₁_11, word_addNat,
      embedBit_eq_carrierBit sig ⟨j0 + k, hj_lt⟩]
    split_ifs with he
    · have hpre_k := hpre k (le_refl _) (by omega) hj_lt
      change s.getMem (BitVec.ofNat 64 (base + 16 * k + 8)) = _ at hpre_k
      rw [hpre_k]
      exact embedNode_eq sig ⟨j0 + k, hj_lt⟩ _ (preSigNode_clear63 sig _)
    · rfl
  have hf₂_step : Frame s t₂ (fun a => a = base + 16 * k + 8) := by
    intro a ha hout
    rw [ht₂_mem, if_neg (word_neNat ha (by omega) hout)]
  have hf₂ : Frame s t₂ (fun a => a % 16 = 8 ∧ base + 16 * k ≤ a ∧ a < base + 16 * len) :=
    hf₂_step.weaken (fun a ha => by rw [ha]; exact ⟨by omega, by omega, by omega⟩)
  have htw1' : MemWord t₂ 0x2410 (Spec.sigTw1 sig) :=
    (hf₂_step 0x2410 (by decide) (by omega)).trans htw1
  have htw2' : MemWord t₂ 0x2418 (Spec.sigTw2 sig) :=
    (hf₂_step 0x2418 (by decide) (by omega)).trans htw2
  have hpre'' : ∀ i, k + 1 ≤ i → i < len → ∀ hj : j0 + i < 140,
      MemWord t₂ (base + 16 * i + 8) (preSigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2 := by
    intro i hi1 hi2 hj
    change t₂.getMem (BitVec.ofNat 64 (base + 16 * i + 8)) = _
    rw [ht₂_mem, if_neg (word_neNat (by omega) (by omega) (by omega))]
    exact hpre i (by omega) hi2 hj
  have hnode_k : MemWord t₂ (base + 16 * k + 8) (Spec.sigNode sig (Spec.chainNodeIdx ⟨j0 + k, hj_lt⟩)).2 := by
    change t₂.getMem (BitVec.ofNat 64 (base + 16 * k + 8)) = _
    rw [ht₂_mem, if_pos rfl]
  by_cases hreload : embedRem (j0 + k) = 1
  · have hj_val : j0 + k = 63 ∨ j0 + k = 127 := by
      unfold embedRem at hreload
      split_ifs at hreload <;> omega
    have hpc₂ : t₂.pc = 0x2184 := by
      rw [ht₂, embedInnerBody_pc, ← ht₂]
      rw [h12', hreload]
      rfl
    have ht₂_10 : t₂.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k)) := by
      rw [show t₂.getReg .x10 = t₁.getReg .x10 from by rw [ht₂]; rfl,
          show t₁.getReg .x10 = s.getReg .x10 from by rw [ht₁]; rfl]
      exact h10
    have hacc10 : accessValid (t₂.getReg .x10 + 8#64) 8 = true := by
      rw [ht₂_10, word_addNat]
      rcases hj_val with hj63 | hj127
      · simp only [embedWordPtr, hj63, show 63 < 64 by decide, ↓reduceIte]
        exact word_access (by unfold MEMORY_BYTES; decide) (by decide)
      · simp only [embedWordPtr, hj127, show ¬ (127 < 64) by decide, show 127 < 128 by decide, ↓reduceIte]
        exact word_access (by unfold MEMORY_BYTES; decide) (by decide)
    obtain ⟨t₃, ht₃⟩ : ∃ t₃, t₃ = embedReload.res.toState t₂ := ⟨_, rfl⟩
    have hs₃ : Steps Images.signImage t₂ embedReload.res.steps embedReload.res.cycles t₃ := by
      rw [ht₃]
      exact blockSteps embedReload hpc₂ hacc10
    have ht₃_10 : t₃.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k + 1)) := by
      rw [ht₃, embedReload_x10, ht₂_10, word_addNat]
      rcases hj_val with hj63 | hj127
      · rw [hj63]; simp only [embedWordPtr, show 63 < 64 by decide,
          show ¬ (63 + 1 < 64) by decide, show 63 + 1 < 128 by decide, ↓reduceIte]
      · rw [hj127]; simp only [embedWordPtr, show ¬ (127 < 64) by decide,
          show 127 < 128 by decide, show ¬ (127 + 1 < 64) by decide,
          show ¬ (127 + 1 < 128) by decide, ↓reduceIte]
    have ht₃_11 : t₃.getReg .x11 = embedCurTw sig (j0 + k + 1) := by
      rw [ht₃, embedReload_x11, ht₂_10, word_addNat]
      rcases hj_val with hj63 | hj127
      · rw [hj63]
        simp only [embedWordPtr, embedCurTw, show 63 < 64 by decide,
          show ¬ (63 + 1 < 64) by decide, show 63 + 1 < 128 by decide, ↓reduceIte,
          show 0x2408 + 8 = 0x2410 by decide, Nat.sub_self, Nat.shiftRight_zero]
        exact htw1'.trans (by simp)
      · rw [hj127]
        simp only [embedWordPtr, embedCurTw, show ¬ (127 < 64) by decide,
          show 127 < 128 by decide, show ¬ (127 + 1 < 64) by decide,
          show ¬ (127 + 1 < 128) by decide, ↓reduceIte,
          show 0x2410 + 8 = 0x2418 by decide, Nat.sub_self, Nat.shiftRight_zero]
        exact htw2'.trans (by simp)
    have ht₃_12 : t₃.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k + 1)) := by
      rw [ht₃, embedReload_x12]
      rcases hj_val with hj63 | hj127
      · rw [hj63]; simp only [embedRem, show ¬ (63 + 1 < 64) by decide,
          show 63 + 1 < 128 by decide, ↓reduceIte]
      · rw [hj127]; simp only [embedRem, show ¬ (127 + 1 < 64) by decide,
          show ¬ (127 + 1 < 128) by decide, ↓reduceIte]
    have ht₃_mem : t₃.getMem = t₂.getMem := by rw [ht₃]; rfl
    have hrc : reloadCount j0 (k + 1) - reloadCount j0 k = 1 := by
      unfold reloadCount
      rcases hj_val with hj63 | hj127 <;> (split_ifs <;> omega)
    have hsteps_s :
        embedInnerCheck.res.steps + embedInnerBody.res.steps + embedReload.res.steps =
        13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k) := by
      rw [show embedInnerCheck.res.steps = 1 from rfl,
        show embedInnerBody.res.steps = 12 from rfl,
        show embedReload.res.steps = 4 from rfl, hrc]
    have hsteps_c :
        embedInnerCheck.res.cycles + embedInnerBody.res.cycles + embedReload.res.cycles =
        13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k) := by
      rw [show embedInnerCheck.res.cycles = 1 from rfl,
        show embedInnerBody.res.cycles = 12 from rfl,
        show embedReload.res.cycles = 4 from rfl, hrc]
    have hpc_t3 : t₃.pc = 0x2150 := by rw [ht₃, embedReload_pc]
    have ht₃_3 : t₃.getReg .x3 = s.getReg .x3 := by
      rw [ht₃, embedReload_x3, ht₂, embedInnerBody_x3, ht₁]; rfl
    have ht₃_13 : t₃.getReg .x13 = BitVec.ofNat 64 (base + 16 * (k + 1)) := by
      rw [ht₃, embedReload_x13]; exact ht₂_13
    have ht₃_14 : t₃.getReg .x14 = BitVec.ofNat 64 rem := by
      rw [ht₃, embedReload_x14]; exact ht₂_14
    have ht₃_15 : t₃.getReg .x15 = s.getReg .x15 := by
      rw [ht₃, embedReload_x15, ht₂, embedInnerBody_x15, ht₁]; rfl
    have hf₃ : Frame s t₃ (fun a => a % 16 = 8 ∧ base + 16 * k ≤ a ∧ a < base + 16 * len) :=
      fun a ha hp => (congrFun ht₃_mem _).trans (hf₂ a ha hp)
    have hsteps123 : Steps Images.signImage s
        (13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k))
        (13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k)) t₃ :=
      Steps.of_eq ((hs₁.trans hs₂).trans hs₃) hsteps_s hsteps_c
    have htw1_t3 : MemWord t₃ 0x2410 (Spec.sigTw1 sig) := (congrFun ht₃_mem _).trans htw1'
    have htw2_t3 : MemWord t₃ 0x2418 (Spec.sigTw2 sig) := (congrFun ht₃_mem _).trans htw2'
    have hnode_t3 : MemWord t₃ (base + 16 * k + 8) (Spec.sigNode sig (Spec.chainNodeIdx ⟨j0 + k, hj_lt⟩)).2 :=
      (congrFun ht₃_mem _).trans hnode_k
    have hpre_t3 : ∀ i, k + 1 ≤ i → i < len → ∀ hj : j0 + i < 140,
        MemWord t₃ (base + 16 * i + 8) (preSigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2 :=
      fun i hi1 hi2 hj => (congrFun ht₃_mem _).trans (hpre'' i hi1 hi2 hj)
    refine ⟨t₃, hj_lt, hsteps123, hpc_t3, ht₃_3, ht₃_10, ht₃_11, ht₃_12, ht₃_13, ht₃_14,
      ht₃_15, htw1_t3, htw2_t3, hnode_t3, hpre_t3, hf₃⟩
  · have hj_ne : j0 + k ≠ 63 ∧ j0 + k ≠ 127 := by
      unfold embedRem at hreload
      split_ifs at hreload <;> omega
    have hpc₂ : t₂.pc = 0x2150 := by
      rw [ht₂, embedInnerBody_pc, ← ht₂]
      rw [h12']
      have hne : BitVec.ofNat 64 (embedRem (j0 + k) - 1) ≠ 0#64 :=
        word_neNat (by omega) (by decide) (by omega)
      simp [hne]
    have ht₂_10 : t₂.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k + 1)) := by
      rw [show t₂.getReg .x10 = t₁.getReg .x10 from by rw [ht₂]; rfl,
          show t₁.getReg .x10 = s.getReg .x10 from by rw [ht₁]; rfl, h10]
      unfold embedWordPtr
      rcases hj_ne with ⟨h63, h127⟩
      split_ifs <;> first | rfl | omega
    have ht₂_11 : t₂.getReg .x11 = embedCurTw sig (j0 + k + 1) := by
      rw [ht₂, embedInnerBody_x11, ht₁_11]
      unfold embedCurTw
      rcases hj_ne with ⟨h63, h127⟩
      by_cases h64 : j0 + k < 64
      · have h64' : j0 + k + 1 < 64 := by omega
        simp only [h64, h64', ↓reduceIte, word_ushiftRight_one]
      · by_cases h128 : j0 + k < 128
        · have h64' : ¬ (j0 + k + 1 < 64) := by omega
          have h128' : j0 + k + 1 < 128 := by omega
          simp only [h64, h128, h64', h128', ↓reduceIte, word_ushiftRight_one,
            show j0 + k - 64 + 1 = j0 + k + 1 - 64 by omega]
        · have h64' : ¬ (j0 + k + 1 < 64) := by omega
          have h128' : ¬ (j0 + k + 1 < 128) := by omega
          simp only [h64, h128, h64', h128', ↓reduceIte, word_ushiftRight_one,
            show j0 + k - 128 + 1 = j0 + k + 1 - 128 by omega]
    have ht₂_12 : t₂.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k + 1)) := by
      rw [h12']
      unfold embedRem
      rcases hj_ne with ⟨h63, h127⟩
      by_cases h64 : j0 + k < 64
      · have h64' : j0 + k + 1 < 64 := by omega
        simp only [h64, h64', ↓reduceIte]; congr 1
      · by_cases h128 : j0 + k < 128
        · have h64' : ¬ (j0 + k + 1 < 64) := by omega
          have h128' : j0 + k + 1 < 128 := by omega
          simp only [h64, h128, h64', h128', ↓reduceIte]; congr 1
        · have h64' : ¬ (j0 + k + 1 < 64) := by omega
          have h128' : ¬ (j0 + k + 1 < 128) := by omega
          simp only [h64, h128, h64', h128', ↓reduceIte]; congr 1
    have hrc : reloadCount j0 (k + 1) - reloadCount j0 k = 0 := by
      unfold reloadCount
      rcases hj_ne with ⟨h63, h127⟩
      split_ifs <;> omega
    have hsteps_s :
        embedInnerCheck.res.steps + embedInnerBody.res.steps =
        13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k) := by
      rw [show embedInnerCheck.res.steps = 1 from rfl,
        show embedInnerBody.res.steps = 12 from rfl, hrc]
    have hsteps_c :
        embedInnerCheck.res.cycles + embedInnerBody.res.cycles =
        13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k) := by
      rw [show embedInnerCheck.res.cycles = 1 from rfl,
        show embedInnerBody.res.cycles = 12 from rfl, hrc]
    have ht₂_3 : t₂.getReg .x3 = s.getReg .x3 := by
      rw [ht₂, embedInnerBody_x3, ht₁]; rfl
    have ht₂_15 : t₂.getReg .x15 = s.getReg .x15 := by
      rw [ht₂, embedInnerBody_x15, ht₁]; rfl
    exact ⟨t₂, hj_lt, Steps.of_eq (hs₁.trans hs₂) hsteps_s hsteps_c,
      hpc₂, ht₂_3, ht₂_10, ht₂_11, ht₂_12, ht₂_13, ht₂_14, ht₂_15,
      htw1', htw2', hnode_k, hpre'', hf₂⟩

private theorem embedInner_run (sig : Spec.Sig) (j0 len base : Nat)
    (hrange : j0 = 0 ∨ j0 = 76 ∨ j0 = 98 ∨ j0 = 118)
    (hbase : base = if j0 = 0 then 208 else if j0 = 76 then 1568 else if j0 = 98 then 2080 else 2544)
    (hlen : len = if j0 = 0 then 76 else if j0 = 76 then 22 else if j0 = 98 then 20 else 22) :
    ∀ (rem k : Nat) (_hk : k + rem = len) (s : MachineState),
      s.pc = 0x2150 →
      s.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + k)) →
      s.getReg .x11 = embedCurTw sig (j0 + k) →
      s.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + k)) →
      s.getReg .x13 = BitVec.ofNat 64 (base + 16 * k) →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      MemWord s 0x2410 (Spec.sigTw1 sig) →
      MemWord s 0x2418 (Spec.sigTw2 sig) →
      (∀ i, k ≤ i → i < len →
        ∀ hj : j0 + i < 140,
          MemWord s (base + 16 * i + 8) (preSigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2) →
      ∃ t, Steps Images.signImage s
          (13 * rem + 4 * (reloadCount j0 len - reloadCount j0 (j0 + k - j0)) + 3)
          (13 * rem + 4 * (reloadCount j0 len - reloadCount j0 (j0 + k - j0)) + 3) t ∧
        t.pc = 0x2100 ∧
        t.getReg .x3 = s.getReg .x3 ∧
        t.getReg .x10 = BitVec.ofNat 64 (embedWordPtr (j0 + len)) ∧
        t.getReg .x11 = embedCurTw sig (j0 + len) ∧
        t.getReg .x12 = BitVec.ofNat 64 (embedRem (j0 + len)) ∧
        t.getReg .x15 = s.getReg .x15 + 1#64 ∧
        (∀ i < len,
          ∀ hj : j0 + i < 140,
            i ≥ k →
            MemWord t (base + 16 * i + 8) (Spec.sigNode sig (Spec.chainNodeIdx ⟨j0 + i, hj⟩)).2) ∧
        Frame s t (fun a => a % 16 = 8 ∧ base + 16 * k ≤ a ∧ a < base + 16 * len) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk s hpc h10 h11 h12 h13 h14 _ _ _
    have hklen : k = len := by omega
    subst k
    let t₁ := embedInnerCheck.res.toState s
    have hs₁ := signBlockSteps embedInnerCheck (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState s) trivial
    have hpc₁ : t₁.pc = 0x2194 := by
      change (if s.getReg .x14 == 0#64 then (0x2194 : Word) else 0x2154) = 0x2194
      rw [h14]
      rfl
    let t₂ := embedNextRange.res.toState t₁
    have hs₂ := blockSteps embedNextRange hpc₁ trivial
    have hsteps : 13 * 0 + 4 * (reloadCount j0 len - reloadCount j0 (j0 + len - j0)) + 3 = 3 := by
      rw [show j0 + len - j0 = len by omega, Nat.sub_self]
    refine ⟨t₂, (hs₁.trans hs₂).of_eq
      (by rw [show embedInnerCheck.res.steps = 1 from rfl,
            show embedNextRange.res.steps = 2 from rfl, hsteps])
      (by rw [show embedInnerCheck.res.cycles = 1 from rfl,
            show embedNextRange.res.cycles = 2 from rfl, hsteps]),
      rfl, rfl, h10, h11, h12, rfl, ?_, fun _ _ _ => rfl⟩
    intro i hi _ hge
    omega
  | succ rem ih =>
    intro k hk s hpc h10 h11 h12 h13 h14 htw1 htw2 hpre
    have hbase_lt : base + 16 * len ≤ 2896 := by
      rcases hrange with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte] at hbase hlen; omega
      · simp only [show ¬ (76 = 0) by decide, ↓reduceIte] at hbase hlen; omega
      · simp only [show ¬ (98 = 0) by decide, show ¬ (98 = 76) by decide, ↓reduceIte] at hbase hlen; omega
      · simp only [show ¬ (118 = 0) by decide, show ¬ (118 = 76) by decide, show ¬ (118 = 98) by decide, ↓reduceIte] at hbase hlen; omega
    obtain ⟨t₁, _, hs₁, hpc₁, h3₁, h10₁, h11₁, h12₁, h13₁, h14₁, h15₁, htw1₁, htw2₁, hnode_k, hpre₁, hf₁⟩ :=
      embedInner_step sig j0 k len base rem hrange hbase hlen hk s hpc h10 h11 h12 h13 h14 htw1 htw2 hpre
    obtain ⟨t, ht, hpc_end, h3_end, h10_end, h11_end, h12_end, h15_end, hnodes_end, hf_end⟩ :=
      ih (k + 1) (by omega) t₁ hpc₁ h10₁ h11₁ h12₁ h13₁ h14₁ htw1₁ htw2₁ hpre₁
    have hle1 : reloadCount j0 k ≤ reloadCount j0 (k + 1) := by
      unfold reloadCount; split_ifs <;> omega
    have hle2 : reloadCount j0 (k + 1) ≤ reloadCount j0 len := by
      unfold reloadCount; split_ifs <;> omega
    have hsteps :
        (13 + 4 * (reloadCount j0 (k + 1) - reloadCount j0 k)) +
          (13 * rem + 4 * (reloadCount j0 len - reloadCount j0 (j0 + (k + 1) - j0)) + 3) =
        13 * (rem + 1) + 4 * (reloadCount j0 len - reloadCount j0 (j0 + k - j0)) + 3 := by
      rw [show j0 + (k + 1) - j0 = k + 1 by omega, show j0 + k - j0 = k by omega]
      omega
    have hf_total : Frame s t (fun a => a % 16 = 8 ∧ base + 16 * k ≤ a ∧ a < base + 16 * len) :=
      hf₁.trans (hf_end.weaken (fun a ha => ⟨ha.1, by omega, ha.2.2⟩))
    refine ⟨t, Steps.of_eq (hs₁.trans ht) hsteps hsteps, hpc_end, h3_end.trans h3₁,
      h10_end, h11_end, h12_end, by rw [h15_end, h15₁], ?_, hf_total⟩
    intro i hi hji hik
    by_cases he : i = k
    · subst he
      have hlt264 : base + 16 * i + 8 < 2 ^ 64 := by omega
      have hnot : ¬ ((base + 16 * i + 8) % 16 = 8 ∧
          base + 16 * (i + 1) ≤ base + 16 * i + 8 ∧
          base + 16 * i + 8 < base + 16 * len) := by omega
      exact (hf_end (base + 16 * i + 8) hlt264 hnot).trans hnode_k
    · exact hnodes_end i hi hji (by omega)

private theorem embedSelectRange (r : Nat) (hr : r < 4) (s : MachineState)
    (hp : s.pc = 0x2100) (h15 : s.getReg .x15 = BitVec.ofNat 64 r) :
    let base := if r = 0 then 208 else if r = 1 then 1568 else if r = 2 then 2080 else 2544
    let len := if r = 0 then 76 else if r = 1 then 22 else if r = 2 then 20 else 22
    let steps := if r = 0 then 6 else if r = 1 then 8 else if r = 2 then 10 else 11
    ∃ t, Steps Images.signImage s steps steps t ∧
      t.pc = 0x2150 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x13 = BitVec.ofNat 64 base ∧ t.getReg .x14 = BitVec.ofNat 64 len ∧
      t.getMem = s.getMem := by
  let t₁ := embedOuterCheck.res.toState s
  have hs₁ := signBlockSteps embedOuterCheck (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial
  have hpc₁ : t₁.pc = 0x2108 := by
    change (if !BitVec.ult (s.getReg .x15) 4#64 then (0x219c : Word) else 0x2108) = 0x2108
    rw [h15]
    simp [BitVec.ult, word_toNat_of_lt r (by omega), hr]
  let t₂ := embedOuterR0Check.res.toState t₁
  have hs₂ := signBlockSteps embedOuterR0Check (s := t₁)
    (signSlice_code (by decide) (by decide) (by decide)) (hpc₁ ▸ SymState.init_toState t₁) trivial
  by_cases hr0 : r = 0
  · subst hr0
    have hpc₂ : t₂.pc = 0x212c := by
      change (if s.getReg .x15 == 0#64 then (0x212c : Word) else 0x210c) = 0x212c
      rw [h15]; rfl
    let t₃ := embedR0.res.toState t₂
    have hs₃ := blockSteps embedR0 hpc₂ trivial
    exact ⟨t₃, ((hs₁.trans hs₂).trans hs₃).of_eq (by decide) (by decide), rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have hpc₂ : t₂.pc = 0x210c := by
      change (if s.getReg .x15 == 0#64 then (0x212c : Word) else 0x210c) = 0x210c
      rw [h15]
      have hne : BitVec.ofNat 64 r ≠ 0#64 := word_neNat (by omega) (by decide) hr0
      simp [hne]
    let t₃ := embedOuterR1Check.res.toState t₂
    have hs₃ := signBlockSteps embedOuterR1Check (s := t₂)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc₂ ▸ SymState.init_toState t₂) trivial
    by_cases hr1 : r = 1
    · subst hr1
      have hpc₃ : t₃.pc = 0x2138 := by
        change (if s.getReg .x15 == 1#64 then (0x2138 : Word) else 0x2114) = 0x2138
        rw [h15]; rfl
      let t₄ := embedR1.res.toState t₃
      have hs₄ := blockSteps embedR1 hpc₃ trivial
      exact ⟨t₄, (((hs₁.trans hs₂).trans hs₃).trans hs₄).of_eq (by decide) (by decide),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hpc₃ : t₃.pc = 0x2114 := by
        change (if s.getReg .x15 == 1#64 then (0x2138 : Word) else 0x2114) = 0x2114
        rw [h15]
        have hne : BitVec.ofNat 64 r ≠ 1#64 := word_neNat (by omega) (by decide) hr1
        simp [hne]
      let t₄ := embedOuterR2Check.res.toState t₃
      have hs₄ := signBlockSteps embedOuterR2Check (s := t₃)
        (signSlice_code (by decide) (by decide) (by decide)) (hpc₃ ▸ SymState.init_toState t₃) trivial
      by_cases hr2 : r = 2
      · subst hr2
        have hpc₄ : t₄.pc = 0x2144 := by
          change (if s.getReg .x15 == 2#64 then (0x2144 : Word) else 0x211c) = 0x2144
          rw [h15]; rfl
        let t₅ := embedR2.res.toState t₄
        have hs₅ := blockSteps embedR2 hpc₄ trivial
        exact ⟨t₅, ((((hs₁.trans hs₂).trans hs₃).trans hs₄).trans hs₅).of_eq (by decide) (by decide),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hr3 : r = 3 := by omega
        subst hr3
        have hpc₄ : t₄.pc = 0x211c := by
          change (if s.getReg .x15 == 2#64 then (0x2144 : Word) else 0x211c) = 0x211c
          rw [h15]
          have hne : BitVec.ofNat 64 3 ≠ 2#64 := by decide
          simp [hne]
        let t₅ := embedR3.res.toState t₄
        have hs₅ := blockSteps embedR3 hpc₄ trivial
        exact ⟨t₅, ((((hs₁.trans hs₂).trans hs₃).trans hs₄).trans hs₅).of_eq (by decide) (by decide),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem embedAll (sig : Spec.Sig) (s : MachineState)
    (hp : s.pc = 0x20f0) (hout : s.getReg .x3 = 0x2200)
    (htw0 : MemWord s 0x2408 (Spec.sigTw0 sig))
    (htw1 : MemWord s 0x2410 (Spec.sigTw1 sig))
    (htw2 : MemWord s 0x2418 (Spec.sigTw2 sig))
    (hnodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (preSigNode sig i)) :
    ∃ t, Steps Images.signImage s 1881 1881 t ∧
      t.pc = 0x219c ∧
      t.getReg .x3 = 0x2200 ∧
      t.getReg .x11 = Spec.sigTw2 sig >>> 12 ∧
      (∀ i : Fin 182, MemNode t (128 + 16 * i.val) (Spec.sigNode sig i)) ∧
      Frame s t (fun a =>
        (208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
        (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896)) := by
  let t₀ := embedInit.res.toState s
  have hacc0 : embedInit.res.obligs s := by
    change accessValid (s.getReg .x3 + 520#64) 8 = true
    rw [hout]
    decide
  have hs₀ := blockSteps embedInit hp hacc0
  have ht0_mem : t₀.getMem = s.getMem := rfl
  have ht0_10 : t₀.getReg .x10 = BitVec.ofNat 64 (embedWordPtr 0) := by
    change s.getReg .x3 + 520#64 = 0x2408#64
    rw [hout]; decide
  have ht0_11 : t₀.getReg .x11 = embedCurTw sig 0 := by
    change s.getMem (s.getReg .x3 + 520#64) = Spec.sigTw0 sig >>> 0
    have haddr0 : (0x2200 : Word) + 520#64 = BitVec.ofNat 64 0x2408 := by decide
    rw [hout, haddr0]
    exact htw0.trans (by simp)
  have ht0_12 : t₀.getReg .x12 = BitVec.ofNat 64 (embedRem 0) := rfl
  have ht0_15 : t₀.getReg .x15 = 0#64 := rfl
  -- Range 0: j0 = 0, len = 76, base = 208
  obtain ⟨u₀, hsu₀, hpu₀, hu0_3, hu0_10, hu0_11, hu0_12, hu0_15, hu0_13, hu0_14, hu0_mem⟩ :=
    embedSelectRange 0 (by decide) t₀ rfl ht0_15
  obtain ⟨t₁, hst₁, hpt₁, ht1_3, ht1_10, ht1_11, ht1_12, ht1_15, hnodes1, hf₁⟩ :=
    embedInner_run sig 0 76 208 (Or.inl rfl) rfl rfl 76 0 rfl u₀ hpu₀
      (by rw [hu0_10]; exact ht0_10) (by rw [hu0_11]; exact ht0_11) (by rw [hu0_12]; exact ht0_12)
      hu0_13 hu0_14 (by change u₀.getMem _ = _; rw [hu0_mem, ht0_mem]; exact htw1)
      (by change u₀.getMem _ = _; rw [hu0_mem, ht0_mem]; exact htw2)
      (fun i _ hi hj => by
        have hadr := embedSlot_addr 0 i 76 208 rfl rfl (Or.inl rfl) hi
        change u₀.getMem (BitVec.ofNat 64 (208 + 16 * i + 8)) = _
        rw [hu0_mem, ht0_mem, ← hadr]
        exact (hnodes (Spec.chainNodeIdx ⟨0 + i, hj⟩)).2)
  have hf_01 : Frame s t₁ (fun a => a % 16 = 8 ∧ 208 ≤ a ∧ a < 1424) := by
    have h1 : Frame s u₀ (fun _ => False) := fun _ _ _ => by rw [hu0_mem, ht0_mem]
    exact (h1.weaken (fun _ h => False.elim h)).trans (by simpa only [Nat.mul_zero, Nat.add_zero] using hf₁)
  -- Range 1: j0 = 76, len = 22, base = 1568
  have ht1_15' : t₁.getReg .x15 = 1#64 := by rw [ht1_15, hu0_15, ht0_15]; rfl
  obtain ⟨u₁, hsu₁, hpu₁, hu1_3, hu1_10, hu1_11, hu1_12, hu1_15, hu1_13, hu1_14, hu1_mem⟩ :=
    embedSelectRange 1 (by decide) t₁ hpt₁ ht1_15'
  obtain ⟨t₂, hst₂, hpt₂, ht2_3, ht2_10, ht2_11, ht2_12, ht2_15, hnodes2, hf₂⟩ :=
    embedInner_run sig 76 22 1568 (Or.inr (Or.inl rfl)) rfl rfl 22 0 rfl u₁ hpu₁
      (by rw [hu1_10]; exact ht1_10) (by rw [hu1_11]; exact ht1_11) (by rw [hu1_12]; exact ht1_12)
      hu1_13 hu1_14 (by change u₁.getMem _ = _; rw [hu1_mem]; exact (hf_01 0x2410 (by decide) (by omega)).trans htw1)
      (by change u₁.getMem _ = _; rw [hu1_mem]; exact (hf_01 0x2418 (by decide) (by omega)).trans htw2)
      (fun i _ hi hj => by
        have hadr := embedSlot_addr 76 i 22 1568 rfl rfl (Or.inr (Or.inl rfl)) hi
        have hlt : 1568 + 16 * i + 8 < 2 ^ 64 := by omega
        change u₁.getMem (BitVec.ofNat 64 (1568 + 16 * i + 8)) = _
        rw [hu1_mem, ← hadr]
        exact (hf_01 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans (hnodes (Spec.chainNodeIdx ⟨76 + i, hj⟩)).2)
  have hf_12 : Frame t₁ t₂ (fun a => a % 16 = 8 ∧ 1568 ≤ a ∧ a < 1920) := by
    have h1 : Frame t₁ u₁ (fun _ => False) := fun _ _ _ => by rw [hu1_mem]
    exact (h1.weaken (fun _ h => False.elim h)).trans (by simpa only [Nat.mul_zero, Nat.add_zero] using hf₂)
  -- Range 2: j0 = 98, len = 20, base = 2080
  have ht2_15' : t₂.getReg .x15 = 2#64 := by rw [ht2_15, hu1_15, ht1_15']; rfl
  obtain ⟨u₂, hsu₂, hpu₂, hu2_3, hu2_10, hu2_11, hu2_12, hu2_15, hu2_13, hu2_14, hu2_mem⟩ :=
    embedSelectRange 2 (by decide) t₂ hpt₂ ht2_15'
  obtain ⟨t₃, hst₃, hpt₃, ht3_3, ht3_10, ht3_11, ht3_12, ht3_15, hnodes3, hf₃⟩ :=
    embedInner_run sig 98 20 2080 (Or.inr (Or.inr (Or.inl rfl))) rfl rfl 20 0 rfl u₂ hpu₂
      (by rw [hu2_10]; exact ht2_10) (by rw [hu2_11]; exact ht2_11) (by rw [hu2_12]; exact ht2_12)
      hu2_13 hu2_14
      (by change u₂.getMem _ = _; rw [hu2_mem]; exact (hf_12 0x2410 (by decide) (by omega)).trans ((hf_01 0x2410 (by decide) (by omega)).trans htw1))
      (by change u₂.getMem _ = _; rw [hu2_mem]; exact (hf_12 0x2418 (by decide) (by omega)).trans ((hf_01 0x2418 (by decide) (by omega)).trans htw2))
      (fun i _ hi hj => by
        have hadr := embedSlot_addr 98 i 20 2080 rfl rfl (Or.inr (Or.inr (Or.inl rfl))) hi
        have hlt : 2080 + 16 * i + 8 < 2 ^ 64 := by omega
        change u₂.getMem (BitVec.ofNat 64 (2080 + 16 * i + 8)) = _
        rw [hu2_mem, ← hadr]
        exact (hf_12 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans
          ((hf_01 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans (hnodes (Spec.chainNodeIdx ⟨98 + i, hj⟩)).2))
  have hf_23 : Frame t₂ t₃ (fun a => a % 16 = 8 ∧ 2080 ≤ a ∧ a < 2400) := by
    have h1 : Frame t₂ u₂ (fun _ => False) := fun _ _ _ => by rw [hu2_mem]
    exact (h1.weaken (fun _ h => False.elim h)).trans (by simpa only [Nat.mul_zero, Nat.add_zero] using hf₃)
  -- Range 3: j0 = 118, len = 22, base = 2544
  have ht3_15' : t₃.getReg .x15 = 3#64 := by rw [ht3_15, hu2_15, ht2_15']; rfl
  obtain ⟨u₃, hsu₃, hpu₃, hu3_3, hu3_10, hu3_11, hu3_12, hu3_15, hu3_13, hu3_14, hu3_mem⟩ :=
    embedSelectRange 3 (by decide) t₃ hpt₃ ht3_15'
  obtain ⟨t₄, hst₄, hpt₄, ht4_3, ht4_10, ht4_11, ht4_12, ht4_15, hnodes4, hf₄⟩ :=
    embedInner_run sig 118 22 2544 (Or.inr (Or.inr (Or.inr rfl))) rfl rfl 22 0 rfl u₃ hpu₃
      (by rw [hu3_10]; exact ht3_10) (by rw [hu3_11]; exact ht3_11) (by rw [hu3_12]; exact ht3_12)
      hu3_13 hu3_14
      (by
        change u₃.getMem _ = _
        rw [hu3_mem]
        exact (hf_23 0x2410 (by decide) (by omega)).trans
          ((hf_12 0x2410 (by decide) (by omega)).trans ((hf_01 0x2410 (by decide) (by omega)).trans htw1)))
      (by
        change u₃.getMem _ = _
        rw [hu3_mem]
        exact (hf_23 0x2418 (by decide) (by omega)).trans
          ((hf_12 0x2418 (by decide) (by omega)).trans ((hf_01 0x2418 (by decide) (by omega)).trans htw2)))
      (fun i _ hi hj => by
        have hadr := embedSlot_addr 118 i 22 2544 rfl rfl (Or.inr (Or.inr (Or.inr rfl))) hi
        have hlt : 2544 + 16 * i + 8 < 2 ^ 64 := by omega
        change u₃.getMem (BitVec.ofNat 64 (2544 + 16 * i + 8)) = _
        rw [hu3_mem, ← hadr]
        exact (hf_23 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans
          ((hf_12 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans
            ((hf_01 _ (by rw [hadr]; exact hlt) (by rw [hadr]; omega)).trans (hnodes (Spec.chainNodeIdx ⟨118 + i, hj⟩)).2)))
  have hf_34 : Frame t₃ t₄ (fun a => a % 16 = 8 ∧ 2544 ≤ a ∧ a < 2896) := by
    have h1 : Frame t₃ u₃ (fun _ => False) := fun _ _ _ => by rw [hu3_mem]
    exact (h1.weaken (fun _ h => False.elim h)).trans (by simpa only [Nat.mul_zero, Nat.add_zero] using hf₄)
  -- Exit loop at r = 4
  have ht4_15' : t₄.getReg .x15 = 4#64 := by rw [ht4_15, hu3_15, ht3_15']; rfl
  let t₅ := embedOuterCheck.res.toState t₄
  have hs₅ := signBlockSteps embedOuterCheck (s := t₄)
    (signSlice_code (by decide) (by decide) (by decide)) (hpt₄ ▸ SymState.init_toState t₄) trivial
  have hpc₅ : t₅.pc = 0x219c := by
    change (if !BitVec.ult (t₄.getReg .x15) 4#64 then (0x219c : Word) else 0x2108) = 0x219c
    rw [ht4_15']
    decide
  have hframe8 : Frame s t₅ (fun a => a % 16 = 8 ∧
      ((208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
       (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896))) :=
    (hf_01.weaken (fun a ha => ⟨ha.1, Or.inl ha.2⟩)).trans
      ((hf_12.weaken (fun a ha => ⟨ha.1, Or.inr (Or.inl ha.2)⟩)).trans
        ((hf_23.weaken (fun a ha => ⟨ha.1, Or.inr (Or.inr (Or.inl ha.2))⟩)).trans
          (hf_34.weaken (fun a ha => ⟨ha.1, Or.inr (Or.inr (Or.inr ha.2))⟩))))
  have hframe : Frame s t₅ (fun a =>
      (208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
      (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896)) :=
    hframe8.weaken (fun _ ha => ha.2)
  have hsteps_total : Steps Images.signImage s 1881 1881 t₅ := by
    have h1 := hs₀.trans (hsu₀.trans hst₁)
    have h2 := h1.trans (hsu₁.trans hst₂)
    have h3 := h2.trans (hsu₂.trans hst₃)
    have h4 := h3.trans (hsu₃.trans hst₄)
    have h5 := h4.trans hs₅
    have hrc0 : reloadCount 0 76 - reloadCount 0 (0 + 0 - 0) = 1 := by decide
    have hrc1 : reloadCount 76 22 - reloadCount 76 (76 + 0 - 76) = 0 := by decide
    have hrc2 : reloadCount 98 20 - reloadCount 98 (98 + 0 - 98) = 0 := by decide
    have hrc3 : reloadCount 118 22 - reloadCount 118 (118 + 0 - 118) = 1 := by decide
    rw [hrc0, hrc1, hrc2, hrc3] at h5
    exact h5.of_eq
      (by rw [show embedInit.res.steps = 4 from rfl, show embedOuterCheck.res.steps = 2 from rfl]; norm_num)
      (by rw [show embedInit.res.cycles = 4 from rfl, show embedOuterCheck.res.cycles = 2 from rfl]; norm_num)
  have ht5_3 : t₅.getReg .x3 = 0x2200 := by
    change t₄.getReg .x3 = 0x2200
    rw [ht4_3, hu3_3, ht3_3, hu2_3, ht2_3, hu1_3, ht1_3, hu0_3]
    exact hout
  have ht5_11 : t₅.getReg .x11 = Spec.sigTw2 sig >>> 12 := by
    change t₄.getReg .x11 = _
    rw [ht4_11]
    simp [embedCurTw]
  refine ⟨t₅, hsteps_total, hpc₅, ht5_3, ht5_11, ?_, hframe⟩
  intro i
  have hi := i.isLt
  have hlo : MemWord t₅ (128 + 16 * i.val) (Spec.sigNode sig i).1 := by
    have hdisj : ¬ ((128 + 16 * i.val) % 16 = 8 ∧
        ((208 ≤ 128 + 16 * i.val ∧ 128 + 16 * i.val < 1424) ∨
         (1568 ≤ 128 + 16 * i.val ∧ 128 + 16 * i.val < 1920) ∨
         (2080 ≤ 128 + 16 * i.val ∧ 128 + 16 * i.val < 2400) ∨
         (2544 ≤ 128 + 16 * i.val ∧ 128 + 16 * i.val < 2896))) := by omega
    have hmem := (hframe8 (128 + 16 * i.val) (by omega) hdisj).trans (hnodes i).1
    rw [← preSigNode_fst]
    exact hmem
  refine ⟨hlo, ?_⟩
  by_cases c1 : i.val < 5
  · have hdisj : ¬ ((208 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1424) ∨
        (1568 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1920) ∨
        (2080 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2400) ∨
        (2544 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2896)) := by omega
    have hmem := (hframe (128 + 16 * i.val + 8) (by omega) hdisj).trans (hnodes i).2
    simpa only [MemWord, preSigNode, if_pos c1] using hmem
  · by_cases c2 : i.val < 81
    · let k := i.val - 5
      have hk : k < 76 := by omega
      have hidx : Spec.chainNodeIdx ⟨0 + k, by omega⟩ = i := by
        apply Fin.ext
        simp only [Spec.chainNodeIdx, Nat.zero_add, show k < 76 from hk, ↓reduceIte]
        dsimp [k]; omega
      have haddr : 208 + 16 * k + 8 = 128 + 16 * i.val + 8 := by dsimp [k]; omega
      have hm := hnodes1 k hk (by omega) (by omega)
      rw [hidx, haddr] at hm
      exact (hf_34 _ (by omega) (by omega)).trans
        ((hf_23 _ (by omega) (by omega)).trans ((hf_12 _ (by omega) (by omega)).trans hm))
    · by_cases c3 : i.val < 90
      · have hdisj : ¬ ((208 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1424) ∨
            (1568 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1920) ∨
            (2080 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2400) ∨
            (2544 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2896)) := by omega
        have hmem := (hframe (128 + 16 * i.val + 8) (by omega) hdisj).trans (hnodes i).2
        simpa only [MemWord, preSigNode, if_neg c1, if_neg c2, if_pos c3] using hmem
      · by_cases c4 : i.val < 112
        · let k := i.val - 90
          have hk : k < 22 := by omega
          have hidx : Spec.chainNodeIdx ⟨76 + k, by omega⟩ = i := by
            apply Fin.ext
            simp only [Spec.chainNodeIdx, show ¬ (76 + k < 76) by omega,
              show 76 + k < 98 by omega, ↓reduceIte]
            dsimp [k]; omega
          have haddr : 1568 + 16 * k + 8 = 128 + 16 * i.val + 8 := by dsimp [k]; omega
          have hm := hnodes2 k hk (by omega) (by omega)
          rw [hidx, haddr] at hm
          exact (hf_34 _ (by omega) (by omega)).trans ((hf_23 _ (by omega) (by omega)).trans hm)
        · by_cases c5 : i.val < 122
          · have hdisj : ¬ ((208 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1424) ∨
                (1568 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1920) ∨
                (2080 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2400) ∨
                (2544 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2896)) := by omega
            have hmem := (hframe (128 + 16 * i.val + 8) (by omega) hdisj).trans (hnodes i).2
            simpa only [MemWord, preSigNode, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5] using hmem
          · by_cases c6 : i.val < 142
            · let k := i.val - 122
              have hk : k < 20 := by omega
              have hidx : Spec.chainNodeIdx ⟨98 + k, by omega⟩ = i := by
                apply Fin.ext
                simp only [Spec.chainNodeIdx, show ¬ (98 + k < 76) by omega,
                  show ¬ (98 + k < 98) by omega, show 98 + k < 118 by omega, ↓reduceIte]
                dsimp [k]; omega
              have haddr : 2080 + 16 * k + 8 = 128 + 16 * i.val + 8 := by dsimp [k]; omega
              have hm := hnodes3 k hk (by omega) (by omega)
              rw [hidx, haddr] at hm
              exact (hf_34 _ (by omega) (by omega)).trans hm
            · by_cases c7 : i.val < 151
              · have hdisj : ¬ ((208 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1424) ∨
                    (1568 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1920) ∨
                    (2080 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2400) ∨
                    (2544 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2896)) := by omega
                have hmem := (hframe (128 + 16 * i.val + 8) (by omega) hdisj).trans (hnodes i).2
                simpa only [MemWord, preSigNode, if_neg c1, if_neg c2, if_neg c3, if_neg c4,
                  if_neg c5, if_neg c6, if_pos c7] using hmem
              · by_cases c8 : i.val < 173
                · let k := i.val - 151
                  have hk : k < 22 := by omega
                  have hidx : Spec.chainNodeIdx ⟨118 + k, by omega⟩ = i := by
                    apply Fin.ext
                    simp only [Spec.chainNodeIdx, show ¬ (118 + k < 76) by omega,
                      show ¬ (118 + k < 98) by omega, show ¬ (118 + k < 118) by omega, ↓reduceIte]
                    dsimp [k]; omega
                  have haddr : 2544 + 16 * k + 8 = 128 + 16 * i.val + 8 := by dsimp [k]; omega
                  have hm := hnodes4 k hk (by omega) (by omega)
                  rw [hidx, haddr] at hm
                  exact hm
                · have hdisj : ¬ ((208 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1424) ∨
                      (1568 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 1920) ∨
                      (2080 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2400) ∨
                      (2544 ≤ 128 + 16 * i.val + 8 ∧ 128 + 16 * i.val + 8 < 2896)) := by omega
                  have hmem := (hframe (128 + 16 * i.val + 8) (by omega) hdisj).trans (hnodes i).2
                  simpa only [MemWord, preSigNode, if_neg c1, if_neg c2, if_neg c3, if_neg c4,
                    if_neg c5, if_neg c6, if_neg c7, if_neg c8] using hmem

/-! ### Part 3: Packing `t0, t1, t2` to `0xbe0, 0xbe8, 0xbf0` -/

shrincs_block packWordsBlock := pathRun {} Images.signImage 0x21fc 25 0x219c outBase

private theorem tw_word0 (tw3 : BitVec 32) (cf : BitVec 22) (c0 : BitVec 19) :
    tw3.setWidth 64 ||| (cf.setWidth 64 <<< 32) ||| (c0.setWidth 64 <<< 54) =
      (c0.extractLsb' 0 10 ++ (cf ++ tw3)).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem tw_word1 (c0 : BitVec 19) (c1 c2 : BitVec 20) (c3 : BitVec 19) :
    (c0.setWidth 64 >>> 10) ||| (c1.setWidth 64 <<< 9) |||
        (c2.setWidth 64 <<< 29) ||| (c3.setWidth 64 <<< 49) =
      (c3.extractLsb' 0 15 ++ (c2 ++ (c1 ++ c0.extractLsb' 10 9))).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem tw_word2 (c3 : BitVec 19) (tw2 : BitVec 64) :
    (c3.setWidth 64 >>> 15) ||| ((tw2 >>> 12) <<< 4) =
      (0#8 ++ (tw2.extractLsb' 12 52 ++ c3.extractLsb' 15 4)).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem widen_cast {n m : Nat} (x : BitVec n) (he : n = m) :
    (x.cast he).setWidth 64 = x.setWidth 64 := by
  cases he
  rfl

private theorem packWords_word0 (s : MachineState) :
    (packWordsBlock.res.toState s).getMem 0xbe0 =
      s.getMem 0x2420 ||| (s.getMem 0x2400 <<< 32) ||| (s.getMem 0x23e0 <<< 54) := rfl

private theorem packWords_word1 (s : MachineState) :
    (packWordsBlock.res.toState s).getMem 0xbe8 =
      (s.getMem 0x23e0 >>> 10) ||| (s.getMem 0x23e8 <<< 9) |||
        (s.getMem 0x23f0 <<< 29) ||| (s.getMem 0x23f8 <<< 49) := rfl

private theorem packWords_word2 (s : MachineState) :
    (packWordsBlock.res.toState s).getMem 0xbf0 =
      (s.getMem 0x23f8 >>> 15) ||| (s.getReg .x11 <<< 4) := rfl

private theorem packWords_frame (s : MachineState) :
    Frame s (packWordsBlock.res.toState s) (fun a => 3040 ≤ a ∧ a < 3064) :=
  Frame.of_constant_writes s packWordsBlock.res _ (by decide +kernel)

/-- Run the complete V4 `signTail` routine from `0x2370` to `signHalt` (`0x1204`). -/
theorem signTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x2088)
    (hout : s.getReg .x3 = 0x2200)
    (hnodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (preSigNode sig i))
    (htrits : SigTrits s sig) (hc : TailFields s sig) :
    ∃ t, Steps Images.signImage s 2952 3372 t ∧ t.pc = 0x21fc ∧
      (∀ i : Fin 182, MemNode t (128 + 16 * i.val) (Spec.sigNode sig i)) ∧
      (∀ i : Fin 3, MemWord t (3040 + 8 * i.val) (Spec.sigTailWord sig i)) ∧
      t.getReg .x7 = t.getMem 3056 ∧
      Frame s t (fun a =>
        (208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
        (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896) ∨
        (0x2408 ≤ a ∧ a < 0x2428) ∨ (3040 ≤ a ∧ a < 3064)) := by
  obtain ⟨u, hsu, hpu, hu3, htw0, htw1, htw2, htw3, hfu⟩ := hornerAll sig s hp hout htrits
  have hunodes : ∀ i : Fin 182, MemNode u (128 + 16 * i.val) (preSigNode sig i) := fun i =>
    have hi := i.isLt
    hfu.node (by omega) (by omega) (by omega) (hnodes i)
  obtain ⟨v, hsv, hpv, hv3, hv11, hvnodes, hfv⟩ := embedAll sig u hpu hu3 htw0 htw1 htw2 hunodes
  let t := packWordsBlock.res.toState v
  have hst := outBaseSteps packWordsBlock hpv hv3 trivial
  have hft := packWords_frame v
  have hft_mem : ∀ a < 2 ^ 64, ¬ (3040 ≤ a ∧ a < 3064) →
      t.getMem (BitVec.ofNat 64 a) = v.getMem (BitVec.ofNat 64 a) := hft
  have hfv_keep_tail : ∀ a, 0x23e0 ≤ a → a < 0x2428 →
      v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun a ha hb =>
    hfv a (by omega) (by omega)
  have hfu_keep_ctr : ∀ a, 0x23e0 ≤ a → a < 0x2408 →
      u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hb =>
    hfu a (by omega) (by omega)
  have hv_tw3 : MemWord v 0x2420 ((Spec.sigTw3 sig).setWidth 64) :=
    (hfv_keep_tail 0x2420 (by decide) (by decide)).trans htw3
  have hv_cf : MemWord v 0x2400 (sig.ctrFts.setWidth 64) :=
    (hfv_keep_tail 0x2400 (by decide) (by decide)).trans
      ((hfu_keep_ctr 0x2400 (by decide) (by decide)).trans hc.ftsCounter)
  have hv_c0 : MemWord v 0x23e0 ((sig.ht ⟨0, by decide⟩).ctr.setWidth 64) :=
    (hfv_keep_tail 0x23e0 (by decide) (by decide)).trans
      ((hfu_keep_ctr 0x23e0 (by decide) (by decide)).trans (hc.wotsCounter ⟨0, by decide⟩))
  have hv_c1 : MemWord v 0x23e8 ((sig.ht ⟨1, by decide⟩).ctr.setWidth 64) :=
    (hfv_keep_tail 0x23e8 (by decide) (by decide)).trans
      ((hfu_keep_ctr 0x23e8 (by decide) (by decide)).trans (hc.wotsCounter ⟨1, by decide⟩))
  have hv_c2 : MemWord v 0x23f0 ((sig.ht ⟨2, by decide⟩).ctr.setWidth 64) :=
    (hfv_keep_tail 0x23f0 (by decide) (by decide)).trans
      ((hfu_keep_ctr 0x23f0 (by decide) (by decide)).trans (hc.wotsCounter ⟨2, by decide⟩))
  have hv_c3 : MemWord v 0x23f8 ((sig.ht ⟨3, by decide⟩).ctr.setWidth 64) :=
    (hfv_keep_tail 0x23f8 (by decide) (by decide)).trans
      ((hfu_keep_ctr 0x23f8 (by decide) (by decide)).trans (hc.wotsCounter ⟨3, by decide⟩))
  have ht0 : MemWord t 0xbe0 (Spec.sigTailWord sig ⟨0, by decide⟩) := by
    change (packWordsBlock.res.toState v).getMem 0xbe0 = _
    rw [packWords_word0]
    have h1 : v.getMem 0x2420 = (Spec.sigTw3 sig).setWidth 64 := hv_tw3
    have h2 : v.getMem 0x2400 = sig.ctrFts.setWidth 64 := hv_cf
    have h3 : v.getMem 0x23e0 = (sig.ht ⟨0, by decide⟩).ctr.setWidth 64 := hv_c0
    rw [h1, h2, h3]
    simp only [Spec.sigTailWord]
    have he := tw_word0 (Spec.sigTw3 sig) (sig.ctrFts.cast (by decide))
      ((sig.ht ⟨0, by decide⟩).ctr.cast (by decide))
    simpa only [widen_cast] using he
  have ht1 : MemWord t 0xbe8 (Spec.sigTailWord sig ⟨1, by decide⟩) := by
    change (packWordsBlock.res.toState v).getMem 0xbe8 = _
    rw [packWords_word1]
    have h0 : v.getMem 0x23e0 = (sig.ht ⟨0, by decide⟩).ctr.setWidth 64 := hv_c0
    have h1 : v.getMem 0x23e8 = (sig.ht ⟨1, by decide⟩).ctr.setWidth 64 := hv_c1
    have h2 : v.getMem 0x23f0 = (sig.ht ⟨2, by decide⟩).ctr.setWidth 64 := hv_c2
    have h3 : v.getMem 0x23f8 = (sig.ht ⟨3, by decide⟩).ctr.setWidth 64 := hv_c3
    rw [h0, h1, h2, h3]
    simp only [Spec.sigTailWord]
    have he := tw_word1 ((sig.ht ⟨0, by decide⟩).ctr.cast (by decide))
      ((sig.ht ⟨1, by decide⟩).ctr.cast (by decide))
      ((sig.ht ⟨2, by decide⟩).ctr.cast (by decide))
      ((sig.ht ⟨3, by decide⟩).ctr.cast (by decide))
    simpa only [widen_cast] using he
  have ht2 : MemWord t 0xbf0 (Spec.sigTailWord sig ⟨2, by decide⟩) := by
    change (packWordsBlock.res.toState v).getMem 0xbf0 = _
    rw [packWords_word2, hv11]
    have h3 : v.getMem 0x23f8 = (sig.ht ⟨3, by decide⟩).ctr.setWidth 64 := hv_c3
    rw [h3]
    simp only [Spec.sigTailWord]
    have he := tw_word2 ((sig.ht ⟨3, by decide⟩).ctr.cast (by decide)) (Spec.sigTw2 sig)
    simpa only [widen_cast] using he
  have hnodes_out : ∀ i : Fin 182, MemNode t (128 + 16 * i.val) (Spec.sigNode sig i) := by
    intro i
    have hi := i.isLt
    exact hft.node (by omega) (by omega) (by omega) (hvnodes i)
  have htail_out : ∀ i : Fin 3, MemWord t (3040 + 8 * i.val) (Spec.sigTailWord sig i) := by
    intro i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact ht0
    · exact ht1
    · exact ht2
  have hframe_total : Frame s t (fun a =>
      (208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
      (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896) ∨
      (0x2408 ≤ a ∧ a < 0x2428) ∨ (3040 ≤ a ∧ a < 3064)) := by
    let Q : Nat → Prop := fun a =>
      (208 ≤ a ∧ a < 1424) ∨ (1568 ≤ a ∧ a < 1920) ∨
      (2080 ≤ a ∧ a < 2400) ∨ (2544 ≤ a ∧ a < 2896) ∨
      (0x2408 ≤ a ∧ a < 0x2428) ∨ (3040 ≤ a ∧ a < 3064)
    have ha := hfu.weaken (q := Q) (fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
    have hb := hfv.weaken (q := Q) (fun a ha => by
      rcases ha with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hc' := hft.weaken (q := Q) (fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha)))))
    exact (ha.trans hb).trans hc'
  exact ⟨t, ((hsu.trans hsv).trans hst).of_eq
    (by rw [show packWordsBlock.res.steps = 24 from rfl])
    (by rw [show packWordsBlock.res.cycles = 24 from rfl]),
    rfl, hnodes_out, htail_out, rfl, hframe_total⟩

theorem signTail_readSignature {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x2088)
    (hout : s.getReg .x3 = 0x2200)
    (hnodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (preSigNode sig i))
    (htrits : SigTrits s sig) (hc : TailFields s sig) :
    ∃ t, Steps Images.signImage s 2952 3372 t ∧ t.pc = 0x21fc ∧
      t.getReg .x7 = t.getMem 3056 ∧ readBuffer t 128 2935 = Spec.encodeSig sig := by
  obtain ⟨t, hs, hpc, hnodes', htail', hx7, _⟩ := signTail_steps hp hout hnodes htrits hc
  exact ⟨t, hs, hpc, hx7, readSignature t sig hnodes' htail'⟩

end ShrincsGolfCandidate.V3.SignTailRefinement

