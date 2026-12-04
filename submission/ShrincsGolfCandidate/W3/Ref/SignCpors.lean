import ShrincsGolfCandidate.W3.Ref.SignCporsTree

namespace ShrincsGolfCandidate.W3.Ref.SignCpors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.SignHt
open ShrincsGolfCandidate.W3.Ref.CporsMath
open ShrincsGolfCandidate.W3.Ref.SignHtDriver

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def S_OCT_CNT_ZERO : Nat := 17 * (blkSignOctCntZero.res.steps + 1)
def S_OCT_EMIT_LVL_MAX : Nat :=
  1 + blkSignOctEmitPre.res.steps + (14 * 16 + 2) + blkSignOctEmitPost.res.steps
def S_OCT_EMIT_MAX : Nat := 17 * S_OCT_EMIT_LVL_MAX + 1
def S_OCT_PAD_MAX : Nat := blkSignOctPadInit.res.steps + 92 * (1 + blkSignOctPadStep.res.steps) + 1

def S_SIGN_CPORS_MAX : Nat :=
  S_OCT_CNT_ZERO + blkSignCallCpTree.res.steps + S_CP_TREE_MAX 16 +
  blkSignPostCpTree.res.steps + S_OCT_EMIT_MAX + S_OCT_PAD_MAX + blkSignHtInit.res.steps

def C_SIGN_CPORS_MAX : Nat :=
  S_OCT_CNT_ZERO + blkSignCallCpTree.res.cycles + C_CP_TREE_MAX 16 +
  blkSignPostCpTree.res.cycles + S_OCT_EMIT_MAX + S_OCT_PAD_MAX + blkSignHtInit.res.cycles

private theorem blkSignMain_sc :
    blkSignOctCntZero.res.cycles = blkSignOctCntZero.res.steps ∧
    blkSignOctEmitPre.res.cycles = blkSignOctEmitPre.res.steps ∧
    blkSignOctEmitPost.res.cycles = blkSignOctEmitPost.res.steps ∧
    blkSignOctPadInit.res.cycles = blkSignOctPadInit.res.steps ∧
    blkSignOctPadStep.res.cycles = blkSignOctPadStep.res.steps := by
  decide

private theorem blkSignOctCntZero_regs (s : MachineState) :
    let st := blkSignOctCntZero.res.toState s
    st.pc = pcAt 180 ∧
    st.getReg t0 = s.getReg t0 + 8#64 ∧
    st.getReg t1 = s.getReg t1 + 0xffffffffffffffff#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignOctCntZero_obl (s : MachineState) (h : accessValid (s.getReg t0) 8 = true) :
    ∀ o ∈ blkSignOctCntZero.res.st.obl, o.holds s := by
  intro o ho; simp only [blkSignOctCntZero.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl; simpa [Oblig.holds, Addr.eval, E.eval] using h

private theorem blkSignOctCntZero_mem (s : MachineState) :
    let st := blkSignOctCntZero.res.toState s
    st.getMem (s.getReg t0) = 0#64 ∧
    (∀ a : Word, a ≠ s.getReg t0 → st.getMem a = s.getMem a) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignOctCntZero.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, BitVec.add_zero])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignOctCntZero.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, BitVec.add_zero]; exact fun h => ha (BitVec.eq_of_toNat_eq h))]; rfl

private theorem steps_octCntZero_loop :
    ∀ (k : Nat) (idx : Nat) (s : MachineState),
      idx + (k + 1) = 17 →
      s.pc = pcAt IDX_octCntZero →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg t0 = BitVec.ofNat 64 (0x3500 + 8 * idx) →
      s.getReg t1 = BitVec.ofNat 64 (k + 1) →
      ∃ st' : MachineState,
        Steps signImage s ((k + 1) * (blkSignOctCntZero.res.steps + 1))
          ((k + 1) * (blkSignOctCntZero.res.steps + 1)) st' ∧
        st'.pc = pcAt 181 ∧
        st'.getReg sp = s.getReg sp ∧ st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s10 = s.getReg s10 ∧ st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        (∀ l : Fin 17, idx ≤ l.val → st'.getMem (BitVec.ofNat 64 (0x3500 + 8 * l.val)) = 0#64) ∧
        (∀ a : Word, (a.toNat < 0x3500 + 8 * idx ∨ 0x3588 ≤ a.toNat) → st'.getMem a = s.getMem a)
  | 0, idx, s, hsum, hpc, hgp, hs11, ht0, ht1 => by
    have hsc := blkSignMain_sc.1
    have hnat : (BitVec.ofNat 64 (0x3500 + 8 * idx)).toNat = 0x3500 + 8 * idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hblk := (pathRun_sound cfgNA signImage (pcAt 180) s 10 (pcAt IDX_octCntZero) stGpS11
      blkSignOctCntZero.res blkSignOctCntZero (blkSignOctCntZero_obl s (by
        rw [ht0]; exact accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; unfold MEMORY_BYTES; omega)))).1
    rw [stGpS11_toState_eq s (pcAt IDX_octCntZero) hpc hgp hs11] at hblk
    set st1 := blkSignOctCntZero.res.toState s
    have hr1 := blkSignOctCntZero_regs s
    have hm1 := blkSignOctCntZero_mem s
    have h1_t1 : st1.getReg t1 = 0#64 := by rw [hr1.2.2.1, ht1]; decide
    have hf180 : fetch signImage st1 = some (.base (.BNE t1 zero 0x1FF4#13)) := fetch_sign (i := 180) hr1.1 rfl
    have h180 : Steps signImage st1 1 1 (st1.setPC (pcAt 181)) :=
      (step_bne_not_taken hf180 (by rw [h1_t1, getReg_zero])).of_state_eq (by rw [hr1.1]; rfl)
    refine ⟨st1.setPC (pcAt 181),
      Steps.of_eq (Steps.trans hblk h180) (by omega) (by omega),
      rfl, hr1.2.2.2.1, hr1.2.2.2.2.1, hr1.2.2.2.2.2.1, hr1.2.2.2.2.2.2, ?_, ?_⟩
    · intro l hl; have : l.val = idx := by have := l.isLt; omega
      simp only [getMem_setPC, this, ← ht0]; exact hm1.1
    · intro a ha; simp only [getMem_setPC]
      exact hm1.2 a (by intro h; subst h; rw [ht0, hnat] at ha; omega)
  | k + 1, idx, s, hsum, hpc, hgp, hs11, ht0, ht1 => by
    have hsc := blkSignMain_sc.1
    have hnat : (BitVec.ofNat 64 (0x3500 + 8 * idx)).toNat = 0x3500 + 8 * idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hblk := (pathRun_sound cfgNA signImage (pcAt 180) s 10 (pcAt IDX_octCntZero) stGpS11
      blkSignOctCntZero.res blkSignOctCntZero (blkSignOctCntZero_obl s (by
        rw [ht0]; exact accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; unfold MEMORY_BYTES; omega)))).1
    rw [stGpS11_toState_eq s (pcAt IDX_octCntZero) hpc hgp hs11] at hblk
    set st1 := blkSignOctCntZero.res.toState s
    have hr1 := blkSignOctCntZero_regs s
    have hm1 := blkSignOctCntZero_mem s
    have h1_t0 : st1.getReg t0 = BitVec.ofNat 64 (0x3500 + 8 * (idx + 1)) := by
      rw [hr1.2.1, ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h1_t1 : st1.getReg t1 = BitVec.ofNat 64 (k + 1) := by
      rw [hr1.2.2.1, ht1]; exact add_allOnes_eq (k + 1) (by omega)
    have hf180 : fetch signImage st1 = some (.base (.BNE t1 zero 0x1FF4#13)) := fetch_sign (i := 180) hr1.1 rfl
    have h180 : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_octCntZero)) :=
      (step_bne_taken hf180 (by rw [h1_t1, getReg_zero]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).of_state_eq
        (by rw [hr1.1]; rfl)
    set st2 := st1.setPC (pcAt IDX_octCntZero)
    obtain ⟨st', hstep', hpc', hsp', hgp', hs10', hs11', hzero', hfr'⟩ :=
      steps_octCntZero_loop k (idx + 1) st2 (by omega) rfl hr1.2.2.2.2.1 hr1.2.2.2.2.2.2 h1_t0 h1_t1
    refine ⟨st',
      Steps.of_eq (Steps.trans (Steps.trans hblk h180) hstep') (by ring) (by rw [hsc]; ring),
      hpc', hsp'.trans hr1.2.2.2.1, hgp', hs10'.trans hr1.2.2.2.2.2.1, hs11', ?_, ?_⟩
    · intro l hl
      by_cases heq : l.val = idx
      · rw [hfr' _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        simp only [st2, getMem_setPC, heq, ← ht0]; exact hm1.1
      · exact hzero' l (by omega)
    · intro a ha
      rw [hfr' a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr h)]
      simp only [st2, getMem_setPC]
      exact hm1.2 a (by intro h; subst h; rw [ht0, hnat] at ha; omega)

private theorem blkSignCallCpTree_regs (s : MachineState) :
    let st := blkSignCallCpTree.res.toState s
    st.pc = pcAt IDX_procCporsTree ∧
    st.getReg ra = pcAt 184 ∧
    st.getReg a0 = 16#64 ∧ st.getReg a1 = 0#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkSignPostCpTree_regs (s : MachineState) :
    let st := blkSignPostCpTree.res.toState s
    st.pc = pcAt IDX_octEmitLvl ∧
    st.getReg s0 = 0#64 ∧ st.getReg s1 = 17#64 ∧
    st.getReg s2 = 0x0120#64 ∧ st.getReg s3 = 0x4000#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignPostCpTree_mem (s : MachineState) :
    let st := blkSignPostCpTree.res.toState s
    st.getMem 0x3340#64 = s.getReg a0 ∧
    st.getMem 0x3348#64 = s.getReg a1 ∧
    (∀ a : Word, a ≠ 0x3340#64 → a ≠ 0x3348#64 → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, fun a h1 h2 => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignPostCpTree.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignPostCpTree.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignPostCpTree.res]
    rw [memEval_const_ne _ _ _ _ _ h2, memEval_const_ne _ _ _ _ _ h1]; rfl

private theorem blkSignOctEmitPre_regs (s : MachineState) :
    let st := blkSignOctEmitPre.res.toState s
    st.pc = pcAt IDX_procMemcpyWords ∧
    st.getReg ra = pcAt 199 ∧
    st.getReg t1 = s.getMem (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) ∧
    st.getReg a0 = s.getReg s2 ∧
    st.getReg a1 = (s.getReg s0 <<< ((8#64 : Word).toNat % 64)) + s.getReg s3 ∧
    st.getReg a2 = (s.getMem (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) <<< ((1#64 : Word).toNat % 64)) ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkSignOctEmitPre_obl (s : MachineState)
    (h : accessValid (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) 8 = true) :
    ∀ o ∈ blkSignOctEmitPre.res.st.obl, o.holds s := by
  intro o ho; simp only [blkSignOctEmitPre.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl; exact h

private theorem blkSignOctEmitPost_regs (s : MachineState) :
    let st := blkSignOctEmitPost.res.toState s
    st.pc = pcAt IDX_octEmitLvl ∧
    st.getReg s2 = s.getReg s2 + (s.getReg t1 <<< ((4#64 : Word).toNat % 64)) ∧
    st.getReg s0 = s.getReg s0 + 1#64 ∧
    st.getReg s1 = s.getReg s1 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem steps_octEmit_loop (lvlNodes : Nat → List (Bytes 16))
    (htot : ((List.range 17).flatMap lvlNodes).length ≤ 92) :
    ∀ (rem l : Nat) (s : MachineState),
      l + rem = 17 →
      s.pc = pcAt IDX_octEmitLvl →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 l →
      s.getReg s1 = 17#64 →
      s.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * ((List.range l).flatMap lvlNodes).length) →
      s.getReg s3 = 0x4000#64 →
      OctLvlLoaded lvlNodes s →
      (∀ i (hi : i < ((List.range l).flatMap lvlNodes).length),
        s.getMem (BitVec.ofNat 64 (0x0120 + 16 * i)) = lo64 (((List.range l).flatMap lvlNodes)[i]) ∧
        s.getMem (BitVec.ofNat 64 (0x0120 + 16 * i + 8)) = hi64 (((List.range l).flatMap lvlNodes)[i])) →
      ∃ (st' : MachineState) (n : Nat),
        n ≤ rem * S_OCT_EMIT_LVL_MAX + 1 ∧
        Steps signImage s n n st' ∧
        st'.pc = pcAt IDX_octPadStart ∧
        st'.getReg sp = s.getReg sp ∧ st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        st'.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * ((List.range 17).flatMap lvlNodes).length) ∧
        (∀ i (hi : i < ((List.range 17).flatMap lvlNodes).length),
          st'.getMem (BitVec.ofNat 64 (0x0120 + 16 * i)) = lo64 (((List.range 17).flatMap lvlNodes)[i]) ∧
          st'.getMem (BitVec.ofNat 64 (0x0120 + 16 * i + 8)) = hi64 (((List.range 17).flatMap lvlNodes)[i])) ∧
        (∀ a : Word, (a.toNat < 0x0120 ∨ 0x06E0 ≤ a.toNat) → st'.getMem a = s.getMem a)
  | 0, l, s, hsum, hpc, hgp, hs11, hs0, hs1, hs2, _, _, hcur => by
    have hl17 : l = 17 := by omega
    subst hl17
    have hf190 : fetch signImage s = some (.base (.BEQ s0 s1 0x34#13)) := fetch_sign (i := IDX_octEmitLvl) hpc rfl
    have h190 : Steps signImage s 1 1 (s.setPC (pcAt IDX_octPadStart)) :=
      (step_beq_taken hf190 (by rw [hs0, hs1])).of_state_eq (by rw [hpc]; rfl)
    exact ⟨s.setPC (pcAt IDX_octPadStart), 1, by omega, h190, rfl, rfl, hgp, hs11, hs2, hcur, fun _ _ => rfl⟩
  | rem + 1, l, s, hsum, hpc, hgp, hs11, hs0, hs1, hs2, hs3, hlvl, hcur => by
    have hl_lt : l < 17 := by omega
    have hsc := blkSignMain_sc
    have hsplit : (List.range 17).flatMap lvlNodes =
        (List.range l).flatMap lvlNodes ++ lvlNodes l ++ (List.range rem).flatMap (fun d => lvlNodes (l + 1 + d)) := by
      have hr1 : List.range 17 = List.range (l + 1) ++ (List.range rem).map (fun d => l + 1 + d) := by
        rw [show (17 : Nat) = (l + 1) + rem by omega, List.range_add]
      rw [hr1, List.flatMap_append, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    have hlen_split : ((List.range l).flatMap lvlNodes).length + (lvlNodes l).length ≤ 92 := by
      have := congrArg List.length hsplit
      simp only [List.length_append] at this; omega
    set written := ((List.range l).flatMap lvlNodes).length
    set cnt := (lvlNodes l).length
    have hcnt_le : cnt ≤ 16 := (hlvl ⟨l, hl_lt⟩).1
    have hf190 : fetch signImage s = some (.base (.BEQ s0 s1 0x34#13)) := fetch_sign (i := IDX_octEmitLvl) hpc rfl
    have h190 : Steps signImage s 1 1 (s.setPC (pcAt 191)) :=
      (step_beq_not_taken hf190 (by rw [hs0, hs1]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).of_state_eq
        (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 191)
    have had : BinOp.sll.eval (st1.getReg s0) 3#64 + 13568#64 = BitVec.ofNat 64 (0x3500 + 8 * l) := by
      rw [show st1.getReg s0 = BitVec.ofNat 64 l from hs0]
      change (BitVec.ofNat 64 l <<< 3) + 0x3500#64 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have had_nat : (BitVec.ofNat 64 (0x3500 + 8 * l)).toNat = 0x3500 + 8 * l := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hblkPre := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyWords) st1 15 (pcAt 191) stGpS11
      blkSignOctEmitPre.res blkSignOctEmitPre (blkSignOctEmitPre_obl st1 (by
        rw [had]; exact accessValid_8_of_bounds (by rw [had_nat]; omega) (by rw [had_nat]; unfold MEMORY_BYTES; omega)))).1
    rw [stGpS11_toState_eq st1 (pcAt 191) rfl hgp hs11] at hblkPre
    set st2 := blkSignOctEmitPre.res.toState st1
    have hr2 := blkSignOctEmitPre_regs st1
    have h2_t1 : st2.getReg t1 = BitVec.ofNat 64 cnt := by
      rw [hr2.2.2.1, had]; exact (hlvl ⟨l, hl_lt⟩).2.1
    have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 (0x0120 + 16 * written) := hr2.2.2.2.1.trans hs2
    have h2_a1 : st2.getReg a1 = BitVec.ofNat 64 (0x4000 + 256 * l) := by
      rw [hr2.2.2.2.2.1, show st1.getReg s0 = BitVec.ofNat 64 l from hs0, show st1.getReg s3 = 0x4000#64 from hs3]
      change (BitVec.ofNat 64 l <<< 8) + 0x4000#64 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have h2_a2 : st2.getReg a2 = BitVec.ofNat 64 (2 * cnt) := by
      rw [hr2.2.2.2.2.2.1, had, show st1.getMem _ = s.getMem _ from rfl, (hlvl ⟨l, hl_lt⟩).2.1]
      change BitVec.ofNat 64 cnt <<< 1 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have hdst_nat : (st2.getReg a0).toNat = 0x0120 + 16 * written := by
      rw [h2_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsrc_nat : (st2.getReg a1).toNat = 0x4000 + 256 * l := by
      rw [h2_a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨st3, hstep3, h3_pc, h3_regs, h3_in, h3_out⟩ := procMemcpyWords_spec
      codeAt_sign_memcpyWords (2 * cnt) st2 hr2.1 h2_a2
      (by rw [hdst_nat]; omega) (by rw [hsrc_nat]; omega)
      (by rw [hdst_nat]; unfold MEMORY_BYTES; omega) (by rw [hsrc_nat]; unfold MEMORY_BYTES; omega)
      (Or.inl (by rw [hdst_nat, hsrc_nat]; omega))
      (by rw [hr2.2.1]; decide)
    have hblkPost := (pathRun_sound cfgNA signImage (pcAt IDX_octEmitLvl) st3 10 (pcAt 199) stGpS11
      blkSignOctEmitPost.res blkSignOctEmitPost (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st3 (pcAt 199) (h3_pc.trans hr2.2.1)
      ((h3_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr2.2.2.2.2.2.2.2.1)
      ((h3_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.1)] at hblkPost
    set st4 := blkSignOctEmitPost.res.toState st3
    have hr4 := blkSignOctEmitPost_regs st3
    have h4_s0 : st4.getReg s0 = BitVec.ofNat 64 (l + 1) := by
      rw [hr4.2.2.1, h3_regs s0 (by decide) (by decide) (by decide) (by decide), hr2.2.2.2.2.2.2.2.2.1,
          show st1.getReg s0 = BitVec.ofNat 64 l from hs0]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h4_s2 : st4.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * ((List.range (l + 1)).flatMap lvlNodes).length) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      rw [hr4.2.1, h3_regs s2 (by decide) (by decide) (by decide) (by decide), hr2.2.2.2.2.2.2.2.2.2.2.1,
          show st1.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * written) from hs2,
          h3_regs t1 (by decide) (by decide) (by decide) (by decide), h2_t1]
      change BitVec.ofNat 64 (0x0120 + 16 * written) + (BitVec.ofNat 64 cnt <<< 4) =
        BitVec.ofNat 64 (0x0120 + 16 * (written + cnt))
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have h4_mem_out : ∀ a : Word, (a.toNat < 0x0120 + 16 * written ∨ 0x0120 + 16 * (written + cnt) ≤ a.toNat) →
        st4.getMem a = s.getMem a := fun a ha => by
      rw [hr4.2.2.2.2.2.2.2.2 a, h3_out a (by rw [hdst_nat]; omega), hr2.2.2.2.2.2.2.2.2.2.2.2.2.2 a]; rfl
    have h4_lvl : OctLvlLoaded lvlNodes st4 := by
      intro l'; rcases hlvl l' with ⟨hle, hcnt', hel'⟩; have := l'.isLt
      exact ⟨hle, (h4_mem_out _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans hcnt',
        fun i hi => by
          have hi' : i < 16 := lt_of_lt_of_le hi hle
          exact ⟨(h4_mem_out _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hel' i hi).1,
                 (h4_mem_out _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hel' i hi).2⟩⟩
    have h4_cur : ∀ i (hi : i < ((List.range (l + 1)).flatMap lvlNodes).length),
        st4.getMem (BitVec.ofNat 64 (0x0120 + 16 * i)) = lo64 (((List.range (l + 1)).flatMap lvlNodes)[i]) ∧
        st4.getMem (BitVec.ofNat 64 (0x0120 + 16 * i + 8)) = hi64 (((List.range (l + 1)).flatMap lvlNodes)[i]) := by
      intro i hi
      have hcat : (List.range (l + 1)).flatMap lvlNodes = (List.range l).flatMap lvlNodes ++ lvlNodes l := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hi' : i < written + cnt := by rw [hcat, List.length_append] at hi; exact hi
      by_cases hilt : i < written
      · have helem : ((List.range (l + 1)).flatMap lvlNodes)[i] = ((List.range l).flatMap lvlNodes)[i] := by
          simp only [hcat, List.getElem_append_left hilt]
        rw [helem,
            h4_mem_out _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
            h4_mem_out _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        exact hcur i hilt
      · set j := i - written
        have hj_lt : j < cnt := by omega
        have helem : ((List.range (l + 1)).flatMap lvlNodes)[i] = (lvlNodes l)[j] := by
          simp only [hcat, List.getElem_append_right (show written ≤ i by omega)]; rfl
        rw [helem]
        have hlo_eq : st2.getReg a0 + BitVec.ofNat 64 (8 * (2 * j)) = BitVec.ofNat 64 (0x0120 + 16 * i) := by
          rw [h2_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hhi_eq : st2.getReg a0 + BitVec.ofNat 64 (8 * (2 * j + 1)) = BitVec.ofNat 64 (0x0120 + 16 * i + 8) := by
          rw [h2_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hs_lo : st2.getReg a1 + BitVec.ofNat 64 (8 * (2 * j)) = BitVec.ofNat 64 (0x4000 + 256 * l + 16 * j) := by
          rw [h2_a1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hs_hi : st2.getReg a1 + BitVec.ofNat 64 (8 * (2 * j + 1)) = BitVec.ofNat 64 (0x4000 + 256 * l + 16 * j + 8) := by
          rw [h2_a1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        constructor
        · rw [hr4.2.2.2.2.2.2.2.2 _, ← hlo_eq, h3_in (2 * j) (by omega), hs_lo, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2 _]
          exact ((hlvl ⟨l, hl_lt⟩).2.2 j hj_lt).1
        · rw [hr4.2.2.2.2.2.2.2.2 _, ← hhi_eq, h3_in (2 * j + 1) (by omega), hs_hi, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2 _]
          exact ((hlvl ⟨l, hl_lt⟩).2.2 j hj_lt).2
    obtain ⟨st', n', hn', hstep', hpc', hsp', hgp', hs11', hs2', hcur', hfr'⟩ :=
      steps_octEmit_loop lvlNodes htot rem (l + 1) st4 (by omega) hr4.1 hr4.2.2.2.2.2.2.1 hr4.2.2.2.2.2.2.2.1
        h4_s0 (hr4.2.2.2.1.trans ((h3_regs s1 (by decide) (by decide) (by decide) (by decide)).trans (hr2.2.2.2.2.2.2.2.2.2.1.trans hs1)))
        h4_s2 (hr4.2.2.2.2.1.trans ((h3_regs s3 (by decide) (by decide) (by decide) (by decide)).trans (hr2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs3)))
        h4_lvl h4_cur
    let nThis := 1 + blkSignOctEmitPre.res.steps + (7 * (2 * cnt) + 2) + blkSignOctEmitPost.res.steps
    refine ⟨st', nThis + n', ?_,
      Steps.of_eq (Steps.trans (Steps.trans h190 (Steps.trans hblkPre (Steps.trans hstep3 hblkPost))) hstep')
        (by dsimp only [nThis]; omega) (by dsimp only [nThis]; rw [hsc.2.1, hsc.2.2.1]; omega),
      hpc', hsp'.trans (hr4.2.2.2.2.2.1.trans ((h3_regs sp (by decide) (by decide) (by decide) (by decide)).trans hr2.2.2.2.2.2.2.1)),
      hgp', hs11', hs2', hcur', fun a ha => (hfr' a ha).trans (h4_mem_out a (by omega))⟩
    · dsimp only [nThis]; unfold S_OCT_EMIT_LVL_MAX at hn' ⊢
      have hmul : (rem + 1) * (1 + blkSignOctEmitPre.res.steps + (14 * 16 + 2) + blkSignOctEmitPost.res.steps) =
          rem * (1 + blkSignOctEmitPre.res.steps + (14 * 16 + 2) + blkSignOctEmitPost.res.steps) +
          (1 + blkSignOctEmitPre.res.steps + (14 * 16 + 2) + blkSignOctEmitPost.res.steps) := by ring
      omega

private theorem blkSignOctPadInit_regs (s : MachineState) :
    let st := blkSignOctPadInit.res.toState s
    st.pc = pcAt IDX_octPadLoop ∧ st.getReg t0 = 0x06E0#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkSignOctPadStep_regs (s : MachineState) :
    let st := blkSignOctPadStep.res.toState s
    st.pc = pcAt IDX_octPadLoop ∧ st.getReg s2 = s.getReg s2 + 16#64 ∧
    st.getReg t0 = s.getReg t0 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignOctPadStep_obl (s : MachineState)
    (h8 : accessValid (s.getReg s2 + 8#64) 8 = true)
    (h0 : accessValid (s.getReg s2) 8 = true) :
    ∀ o ∈ blkSignOctPadStep.res.st.obl, o.holds s := by
  intro o ho; simp only [blkSignOctPadStep.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact h8
  · simpa [Oblig.holds, Addr.eval, E.eval] using h0

private theorem blkSignOctPadStep_mem (s : MachineState) (idx : Nat) (_hidx : idx < 92)
    (hs2 : s.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * idx)) :
    let st := blkSignOctPadStep.res.toState s
    st.getMem (BitVec.ofNat 64 (0x0120 + 16 * idx)) = 0#64 ∧
    st.getMem (BitVec.ofNat 64 (0x0120 + 16 * idx + 8)) = 0#64 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x0120 + 16 * idx) →
      a ≠ BitVec.ofNat 64 (0x0120 + 16 * idx + 8) → st.getMem a = s.getMem a) := by
  have h8 : s.getReg s2 + 8#64 = BitVec.ofNat 64 (0x0120 + 16 * idx + 8) := by
    rw [hs2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignOctPadStep.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x18 = s2 from rfl, h8]; simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x18 = s2 from rfl, BitVec.add_zero, hs2])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignOctPadStep.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x18 = s2 from rfl, h8])]; rfl
  · intro a h0 h1
    rw [Result_toState_getMem]; dsimp only [blkSignOctPadStep.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x18 = s2 from rfl, h8]; exact fun h => h1 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x18 = s2 from rfl, BitVec.add_zero, hs2]; exact fun h => h0 (BitVec.eq_of_toNat_eq h))]; rfl

private theorem steps_octPad_loop :
    ∀ (rem m : Nat) (s : MachineState),
      m + rem = 92 →
      s.pc = pcAt IDX_octPadLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * m) →
      s.getReg t0 = 0x06E0#64 →
      ∃ (st' : MachineState) (n : Nat),
        n ≤ rem * (1 + blkSignOctPadStep.res.steps) + 1 ∧
        Steps signImage s n n st' ∧
        st'.pc = pcAt IDX_octPadDone ∧
        st'.getReg sp = s.getReg sp ∧ st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
        st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
        (∀ i : Fin 92, m ≤ i.val →
          st'.getMem (BitVec.ofNat 64 (0x0120 + 16 * i.val)) = 0#64 ∧
          st'.getMem (BitVec.ofNat 64 (0x0120 + 16 * i.val + 8)) = 0#64) ∧
        (∀ a : Word, (a.toNat < 0x0120 + 16 * m ∨ 0x06E0 ≤ a.toNat) → st'.getMem a = s.getMem a)
  | 0, m, s, hsum, hpc, hgp, hs11, hs2, ht0 => by
    have hm92 : m = 92 := by omega
    subst hm92
    have hf204 : fetch signImage s = some (.base (.BEQ s2 t0 0x14#13)) := fetch_sign (i := IDX_octPadLoop) hpc rfl
    have h204 : Steps signImage s 1 1 (s.setPC (pcAt IDX_octPadDone)) :=
      (step_beq_taken hf204 (by rw [hs2, ht0])).of_state_eq (by rw [hpc]; rfl)
    exact ⟨s.setPC (pcAt IDX_octPadDone), 1, by omega, h204, rfl, rfl, hgp, hs11,
      fun i hi => absurd hi (by have := i.isLt; omega), fun _ _ => rfl⟩
  | rem + 1, m, s, hsum, hpc, hgp, hs11, hs2, ht0 => by
    have hsc := blkSignMain_sc.2.2.2.2
    have hf204 : fetch signImage s = some (.base (.BEQ s2 t0 0x14#13)) := fetch_sign (i := IDX_octPadLoop) hpc rfl
    have h204 : Steps signImage s 1 1 (s.setPC (pcAt 205)) :=
      (step_beq_not_taken hf204 (by rw [hs2, ht0]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).of_state_eq
        (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 205)
    have hnat0 : (BitVec.ofNat 64 (0x0120 + 16 * m)).toNat = 0x0120 + 16 * m := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnat8 : (BitVec.ofNat 64 (0x0120 + 16 * m) + 8#64).toNat = 0x0120 + 16 * m + 8 := by
      rw [BitVec.toNat_add, hnat0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
    have hblk := (pathRun_sound cfgNA signImage (pcAt IDX_octPadLoop) st1 10 (pcAt 205) stGpS11
      blkSignOctPadStep.res blkSignOctPadStep (blkSignOctPadStep_obl st1
        (by rw [show st1.getReg s2 = _ from hs2]; exact accessValid_8_of_bounds (by rw [hnat8]; omega) (by rw [hnat8]; unfold MEMORY_BYTES; omega))
        (by rw [show st1.getReg s2 = _ from hs2]; exact accessValid_8_of_bounds (by rw [hnat0]; omega) (by rw [hnat0]; unfold MEMORY_BYTES; omega)))).1
    rw [stGpS11_toState_eq st1 (pcAt 205) rfl hgp hs11] at hblk
    set st2 := blkSignOctPadStep.res.toState st1
    have hr2 := blkSignOctPadStep_regs st1
    have hm2 := blkSignOctPadStep_mem st1 m (by omega) hs2
    have h2_s2 : st2.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * (m + 1)) := by
      rw [hr2.2.1, show st1.getReg s2 = _ from hs2]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨st', n', hn', hstep', hpc', hsp', hgp', hs11', hpad', hfr'⟩ :=
      steps_octPad_loop rem (m + 1) st2 (by omega) hr2.1 hr2.2.2.2.2.1 hr2.2.2.2.2.2 h2_s2 (hr2.2.2.1.trans ht0)
    refine ⟨st', (1 + blkSignOctPadStep.res.steps) + n',
      by have hmul : (rem + 1) * (1 + blkSignOctPadStep.res.steps) = rem * (1 + blkSignOctPadStep.res.steps) + (1 + blkSignOctPadStep.res.steps) := by ring
         omega,
      Steps.of_eq (Steps.trans (Steps.trans h204 hblk) hstep') (by omega) (by rw [hsc]),
      hpc', hsp'.trans hr2.2.2.2.1, hgp', hs11', ?_, ?_⟩
    · intro i hi
      by_cases heq : i.val = m
      · rw [heq,
            hfr' _ (Or.inl (by rw [hnat0]; omega)),
            hfr' _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        exact ⟨hm2.1, hm2.2.1⟩
      · exact hpad' i (by omega)
    · intro a ha
      rw [hfr' a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr h)]
      exact hm2.2.2 a (by intro h; subst h; rw [hnat0] at ha; omega)
        (by intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega)

private theorem blkSignHtInit_regs (s : MachineState) :
    let st := blkSignHtInit.res.toState s
    st.pc = pcAt IDX_htLoop ∧
    st.getReg s9 = 0#64 ∧
    st.getReg s7 = s.getMem 0x3360#64 ∧
    st.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) ∧
    st.getReg s4 = 5#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem cpSorted_mem_lt (d : BitVec 256) : ∀ f ∈ cpSorted d, f < 2 ^ 18 := by
  intro f hf
  have hmem : f ∈ List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat) :=
    (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hf
  rw [List.mem_ofFn] at hmem
  rcases hmem with ⟨j, rfl⟩
  exact (hmsgField d j).isLt

/-- Exact refinement of the full CPORS signing & Octopus harvest phase (`IDX_octCntZero = 177`
through `IDX_htLoop = 213`), matching `W3.Spec.cpSign` (`CP_SIGN_COMPRESSIONS = 458,751`),
establishing `PreSigWordsLoaded rlo cpSig` and all `SignHtDriver.exec_htSign_and_halt`
preconditions. -/
theorem exec_signCpors {α : Type} (sk : SecretKey) (rlo : Bytes 16) (rhc : Bytes 4) (d : BitVec 256)
    (hacc : cpAccept d = true)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Bytes 16 × CpSig) → OracleComp HashSpec α)
    (hfuel : S_SIGN_CPORS_MAX ≤ fuel)
    (hpc : s.pc = pcAt IDX_octCntZero)
    (hsp_lo : 0xF00000 + 64 * 16 + 48 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = posW0Base (hmsgPos d))
    (ht0 : s.getReg t0 = 0x3500#64)
    (ht1 : s.getReg t1 = 17#64)
    (hsk : SkLoaded sk s)
    (hrlo0 : s.getMem 0x0080#64 = lo64 rlo)
    (hrlo1 : s.getMem 0x0088#64 = hi64 rlo)
    (hrhc : s.getMem 0x3318#64 = rhc.zeroExtend 64)
    (hpos : s.getMem 0x3360#64 = (hmsgPos d).zeroExtend 64)
    (hkp : s.getMem 0x3370#64 = 0#64)
    (hsort : CporsFLoaded (cpSorted d) s)
    (hcont : ∀ (cpRoot : Bytes 16) (cpSig : CpSig) (s' : MachineState) (steps cyc : Nat),
      steps ≤ S_SIGN_CPORS_MAX →
      cyc ≤ C_SIGN_CPORS_MAX →
      s'.pc = pcAt IDX_htLoop →
      s'.getReg sp = s.getReg sp →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s'.getReg s4 = 5#64 →
      s'.getReg s7 = (hmsgPos d).zeroExtend 64 →
      s'.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) →
      s'.getReg s9 = 0#64 →
      SkLoaded sk s' →
      s'.getMem 0x3340#64 = lo64 cpRoot →
      s'.getMem 0x3348#64 = hi64 cpRoot →
      s'.getMem 0x3318#64 = rhc.zeroExtend 64 →
      PreSigWordsLoaded rlo cpSig s' →
      (fun r => k (r.charge cyc CP_SIGN_COMPRESSIONS)) <$> Riscv.execute signImage (fuel - steps) s' = cont (cpRoot, cpSig)) :
    k <$> Riscv.execute signImage fuel s = cpSign (hmsgPos d) (cpSorted d) sk >>= cont := by
  have hlen : (cpSorted d).length = 9 := cpSorted_length d
  have hbound : ∀ f ∈ cpSorted d, f < 2 ^ 18 := cpSorted_mem_lt d
  have hacc' : powGood d = true ∧ ascStrict (cpIdxs d) = true ∧ octSize (cpIdxs d) ≤ CP_MMAX := by
    unfold cpAccept at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact ⟨hacc.1.1, hacc.1.2, hacc.2⟩
  have hasc : ascStrict ((cpSorted d).map (· / 2)) = true := hacc'.2.1
  have hidxs_ne : (cpSorted d).map (· / 2) ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen] at this
  have hidxs_lt : ∀ x ∈ (cpSorted d).map (· / 2), x < 2 ^ 17 := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨f, hf, rfl⟩; have := hbound f hf; omega
  -- 1. steps_octCntZero_loop (177 -> 181)
  obtain ⟨st1, hstep1, h1_pc, h1_sp, h1_gp, h1_s10, h1_s11, h1_zero, h1_fr⟩ :=
    steps_octCntZero_loop 16 0 s rfl hpc hgp hs11 ht0 ht1
  -- 2. blkSignCallCpTree (181 -> 183 -> 284)
  have hblkCall := (pathRun_sound cfgNA signImage (pcAt IDX_procCporsTree) st1 10 (pcAt 181) stGpS11
    blkSignCallCpTree.res blkSignCallCpTree (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st1 (pcAt 181) h1_pc h1_gp h1_s11] at hblkCall
  set st2 := blkSignCallCpTree.res.toState st1
  have hr2 := blkSignCallCpTree_regs st1
  have hstep02 : Steps signImage s (S_OCT_CNT_ZERO + blkSignCallCpTree.res.steps)
      (S_OCT_CNT_ZERO + blkSignCallCpTree.res.cycles) st2 :=
    Steps.of_eq (Steps.trans hstep1 hblkCall) (by unfold S_OCT_CNT_ZERO; omega) (by unfold S_OCT_CNT_ZERO; omega)
  let fuel2 := fuel - (S_OCT_CNT_ZERO + blkSignCallCpTree.res.steps)
  rw [show fuel = fuel2 + (S_OCT_CNT_ZERO + blkSignCallCpTree.res.steps) by
    dsimp only [fuel2]; unfold S_SIGN_CPORS_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hstep02]
  have h2_fr : ∀ a : Word, (a.toNat < 0x3500 ∨ 0x3588 ≤ a.toNat) → st2.getMem a = s.getMem a := fun a ha =>
    (hr2.2.2.2.2.2.2.2.2 a).trans (h1_fr a ha)
  have h2_lvl : OctLvlLoaded (fun _ => []) st2 := fun l =>
    ⟨by simp, (hr2.2.2.2.2.2.2.2.2 _).trans (h1_zero l (Nat.zero_le _)), fun _ hi => by simp at hi⟩
  -- 3. exec_cporsTree 16 0
  conv_rhs => unfold cpSign; simp only [bind_assoc, pure_bind]
  have hcap16 : ∀ l : Fin 17, (([] : List (Bytes 16)).length) +
      (subOctLvl dummyCpTab ((cpSorted d).map (· / 2)) 16 0 l.val).length ≤ 16 := by
    intro l
    have hle := subOctLvl_length_le_len dummyCpTab ((cpSorted d).map (· / 2)) l.val hasc hidxs_ne hidxs_lt l.isLt
    simp only [List.length_nil, Nat.zero_add, List.length_map, hlen] at hle ⊢; omega
  refine exec_cporsTree (hmsgPos d) sk (cpSorted d) hlen hbound hasc 16 (le_refl _) 0 (by decide) (by decide)
    (fun _ => []) hcap16 st2 fuel2 _ _
    (by dsimp only [fuel2]; unfold S_SIGN_CPORS_MAX at hfuel; omega)
    hr2.1 (by rw [hr2.2.2.2.2.1, h1_sp]; exact hsp_lo) (by rw [hr2.2.2.2.2.1, h1_sp]; exact hsp_hi)
    (by rw [hr2.2.2.2.2.1, h1_sp]; exact hsp_al)
    hr2.2.2.2.2.2.1 hr2.2.2.2.2.2.2.2.1 (hr2.2.2.2.2.2.2.1.trans (h1_s10.trans hs10))
    hr2.2.2.1 hr2.2.2.2.1 (by rw [hr2.2.1]; decide)
    ⟨(h2_fr 0x20#64 (Or.inl (by decide))).trans hsk.1, (h2_fr 0x28#64 (Or.inl (by decide))).trans hsk.2.1,
     (h2_fr 0x30#64 (Or.inl (by decide))).trans hsk.2.2.1, (h2_fr 0x38#64 (Or.inl (by decide))).trans hsk.2.2.2⟩
    (by rw [h2_fr 0x3370#64 (Or.inl (by decide)), hkp, Nat.mul_zero, kCount_zero])
    (fun j => (h2_fr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := j.isLt; omega))).trans (hsort j))
    h2_lvl ?_
  intro cpRoot tab st3 steps3 cyc3 hst3 hcyc3 _ h3_pc h3_a0 h3_a1 _ h3_cs _ h3_ch h3_lvl h3_out
  have h3_sp : st3.getReg sp = s.getReg sp := h3_cs.1.trans (hr2.2.2.2.2.1.trans h1_sp)
  have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1.trans hr2.2.2.2.2.2.1
  have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.2.2.2.2.1
  -- 4. blkSignPostCpTree (184 -> 190)
  have hblkPostTree := (pathRun_sound cfgNA signImage (pcAt IDX_octEmitLvl) st3 15 (pcAt 184) stGpS11
    blkSignPostCpTree.res blkSignPostCpTree (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st3 (pcAt 184) (h3_pc.trans hr2.2.1) h3_gp h3_s11] at hblkPostTree
  set st4 := blkSignPostCpTree.res.toState st3
  have hr4 := blkSignPostCpTree_regs st3
  have hm4 := blkSignPostCpTree_mem st3
  let lvlTab : Nat → List (Bytes 16) := subOctLvl tab ((cpSorted d).map (· / 2)) 16 0
  have hflat : (List.range 17).flatMap lvlTab = octHarvestAux tab 17 0 ((cpSorted d).map (· / 2)) :=
    flatMap_subOctLvl_eq_octHarvestAux tab ((cpSorted d).map (· / 2)) hasc hidxs_ne hidxs_lt
  have hauth_len : ((List.range 17).flatMap lvlTab).length ≤ 92 := by
    rw [hflat, octHarvestAux_length]; exact hacc'.2.2
  have h4_lvl : OctLvlLoaded lvlTab st4 := by
    intro l; rcases h3_lvl l with ⟨hle, hcnt, hel⟩; have := l.isLt
    simp only [List.nil_append] at hle hcnt hel
    exact ⟨hle,
      (hm4.2.2 _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3340#64 : Word).toNat = 0x3340 by decide] at this; omega)
                 (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3348#64 : Word).toNat = 0x3348 by decide] at this; omega)).trans hcnt,
      fun i hi => by
        have hi' : i < 16 := lt_of_lt_of_le hi hle
        exact ⟨(hm4.2.2 _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3340#64 : Word).toNat = 0x3340 by decide] at this; omega)
                          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3348#64 : Word).toNat = 0x3348 by decide] at this; omega)).trans (hel i hi).1,
               (hm4.2.2 _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3340#64 : Word).toNat = 0x3340 by decide] at this; omega)
                          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0x3348#64 : Word).toNat = 0x3348 by decide] at this; omega)).trans (hel i hi).2⟩⟩
  -- 5. steps_octEmit_loop (190 -> 203)
  obtain ⟨st5, n5, hn5, hstep5, h5_pc, h5_sp, h5_gp, h5_s11, h5_s2, h5_emit, h5_fr⟩ :=
    steps_octEmit_loop lvlTab hauth_len 17 0 st4 rfl hr4.1 hr4.2.2.2.2.2.2.1 hr4.2.2.2.2.2.2.2
      hr4.2.1 hr4.2.2.1 hr4.2.2.2.1 hr4.2.2.2.2.1 h4_lvl (fun _ hi => by simp at hi)
  -- 6. blkSignOctPadInit (203 -> 204) + steps_octPad_loop (204 -> 209)
  have hblkPadI := (pathRun_sound cfgNA signImage (pcAt IDX_octPadLoop) st5 10 (pcAt IDX_octPadStart) stGpS11
    blkSignOctPadInit.res blkSignOctPadInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st5 (pcAt IDX_octPadStart) h5_pc h5_gp h5_s11] at hblkPadI
  set st6 := blkSignOctPadInit.res.toState st5
  have hr6 := blkSignOctPadInit_regs st5
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, m = ((List.range 17).flatMap lvlTab).length := ⟨_, rfl⟩
  have hm_le : m ≤ 92 := hm_eq ▸ hauth_len
  have h5_s2' : st5.getReg s2 = BitVec.ofNat 64 (0x0120 + 16 * m) := by rw [hm_eq]; exact h5_s2
  obtain ⟨st7, n7, hn7, hstep7, h7_pc, h7_sp, h7_gp, h7_s11, h7_pad, h7_fr⟩ :=
    steps_octPad_loop (92 - m) m st6 (by omega) hr6.1 hr6.2.2.2.1 hr6.2.2.2.2.2.1 (hr6.2.2.2.2.1.trans h5_s2') hr6.2.1
  -- 7. blkSignHtInit (209 -> 213)
  have hblkHt := (pathRun_sound cfgNA signImage (pcAt IDX_htLoop) st7 10 (pcAt IDX_octPadDone) stGpS11
    blkSignHtInit.res blkSignHtInit (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st7 (pcAt IDX_octPadDone) h7_pc h7_gp h7_s11] at hblkHt
  set st8 := blkSignHtInit.res.toState st7
  have hr8 := blkSignHtInit_regs st7
  have hstep38 := Steps.trans hblkPostTree (Steps.trans hstep5 (Steps.trans hblkPadI (Steps.trans hstep7 hblkHt)))
  let postSteps := blkSignPostCpTree.res.steps + n5 + blkSignOctPadInit.res.steps + n7 + blkSignHtInit.res.steps
  let postCyc := blkSignPostCpTree.res.cycles + n5 + blkSignOctPadInit.res.cycles + n7 + blkSignHtInit.res.cycles
  let totalSteps := S_OCT_CNT_ZERO + blkSignCallCpTree.res.steps + steps3 + postSteps
  let totalCyc := S_OCT_CNT_ZERO + blkSignCallCpTree.res.cycles + cyc3 + postCyc
  have hsc := blkSignMain_sc
  have hstep38' : Steps signImage st3 postSteps postCyc st8 :=
    Steps.of_eq hstep38 (by dsimp only [postSteps]; omega) (by dsimp only [postCyc]; omega)
  rw [show fuel2 - steps3 = (fuel - totalSteps) + postSteps by
    dsimp only [totalSteps, postSteps, fuel2]
    unfold S_SIGN_CPORS_MAX S_OCT_EMIT_MAX S_OCT_PAD_MAX at hfuel
    have hmul92 : (92 - m) * (1 + blkSignOctPadStep.res.steps) ≤ 92 * (1 + blkSignOctPadStep.res.steps) :=
      Nat.mul_le_mul_right _ (by omega)
    omega]
  rw [SignHt.map_execute_steps hstep38']
  have hch : (fun r : Execution => k (((r.charge postCyc 0).charge cyc3 (cpTreeCompressions 16)).charge
      (S_OCT_CNT_ZERO + blkSignCallCpTree.res.cycles) 0)) =
      (fun r : Execution => k (r.charge totalCyc CP_SIGN_COMPRESSIONS)) := by
    funext r; apply congrArg k
    cases r with | mk ex st cy co =>
    dsimp only [Execution.charge, totalCyc]
    rw [cpTreeCompressions_16]
    exact congrArg₂ (Execution.mk ex st) (by omega) (by omega)
  rw [hch]
  -- Frame helpers for st8
  have h8_fr_st4 : ∀ a : Word, (a.toNat < 0x0120 ∨ 0x06E0 ≤ a.toNat) → st8.getMem a = st4.getMem a := fun a ha =>
    (hr8.2.2.2.2.2.2.2.2 a).trans
      ((h7_fr a (by rcases ha with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
        ((hr6.2.2.2.2.2.2 a).trans (h5_fr a ha)))
  have h8_fr_s : ∀ a : Word, (a.toNat < 0x90 ∨ (0x3318 ≤ a.toNat ∧ a.toNat < 0x3340) ∨ (0x3350 ≤ a.toNat ∧ a.toNat < 0x3370)) →
      st8.getMem a = s.getMem a := fun a ha => by
    rw [h8_fr_st4 a (by rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inr (by omega)),
        hm4.2.2 a (by intro h; subst h; simp at ha) (by intro h; subst h; simp at ha),
        h3_out a ⟨by rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inr (by omega),
                  by rcases ha with h | h | h; exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inr (by omega),
                  by intro h; subst h; simp at ha,
                  Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
        h2_fr a (Or.inl (by omega))]
  have h8_pre : PreSigWordsLoaded rlo (cpHarvest tab (cpSorted d)) st8 := by
    refine ⟨(h8_fr_s 0x0080#64 (Or.inl (by decide))).trans hrlo0,
            (h8_fr_s 0x0088#64 (Or.inl (by decide))).trans hrlo1, ?_, ?_⟩
    · intro j
      have hj_lt : j.val < 9 := j.isLt
      have hf_lt : (cpSorted d).getD j.val 0 < 2 ^ 18 := by
        have hmem : (cpSorted d)[j.val]'(by rw [hlen]; exact hj_lt) ∈ cpSorted d := List.getElem_mem _
        simpa [List.getD, List.getElem?_eq_getElem (by rw [hlen]; exact hj_lt)] using hbound _ hmem
      have hlo_lt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val)).toNat < 0x0120 := by
        unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hhi_lt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8)).toNat < 0x0120 := by
        unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have h3_j := h3_ch j (Nat.zero_le _) (by omega)
      refine ⟨?_, ?_⟩
      · rw [h8_fr_st4 _ (Or.inl hlo_lt),
            hm4.2.2 _ (by intro h; have := congrArg BitVec.toNat h; rw [show (0x3340#64 : Word).toNat = 0x3340 by decide] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; rw [show (0x3348#64 : Word).toNat = 0x3348 by decide] at this; omega)]
        exact h3_j.1
      · rw [h8_fr_st4 _ (Or.inl hhi_lt),
            hm4.2.2 _ (by intro h; have := congrArg BitVec.toNat h; rw [show (0x3340#64 : Word).toNat = 0x3340 by decide] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; rw [show (0x3348#64 : Word).toNat = 0x3348 by decide] at this; omega)]
        exact h3_j.2
    · intro i
      have hi_lt : i.val < 92 := i.isLt
      have hlo_eq : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_OCT + 16 * i.val) = BitVec.ofNat 64 (0x0120 + 16 * i.val) := rfl
      have hhi_eq : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_OCT + 16 * i.val + 8) = BitVec.ofNat 64 (0x0120 + 16 * i.val + 8) := rfl
      rw [hlo_eq, hhi_eq]
      dsimp only [cpHarvest, CP_A, CP_C]
      rw [← hflat]
      by_cases him : i.val < m
      · have him' : i.val < ((List.range 17).flatMap lvlTab).length := hm_eq ▸ him
        have hget : ((List.range 17).flatMap lvlTab).getD i.val 0#128 = ((List.range 17).flatMap lvlTab)[i.val] := by
          simp [List.getD, List.getElem?_eq_getElem him']
        rw [hget, hr8.2.2.2.2.2.2.2.2 _, hr8.2.2.2.2.2.2.2.2 _,
            h7_fr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
            h7_fr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
            hr6.2.2.2.2.2.2 _, hr6.2.2.2.2.2.2 _]
        exact h5_emit i.val him'
      · have him_ge : ((List.range 17).flatMap lvlTab).length ≤ i.val := by omega
        have hget : ((List.range 17).flatMap lvlTab).getD i.val 0#128 = 0#128 := by
          simp [List.getD, List.getElem?_eq_none him_ge]
        rw [hget, hr8.2.2.2.2.2.2.2.2 _, hr8.2.2.2.2.2.2.2.2 _]
        exact ⟨(h7_pad i (by omega)).1, (h7_pad i (by omega)).2⟩
  exact hcont cpRoot (cpHarvest tab (cpSorted d)) st8 totalSteps totalCyc
    (by dsimp only [totalSteps, postSteps]; unfold S_SIGN_CPORS_MAX S_OCT_EMIT_MAX S_OCT_PAD_MAX
        have hmul92 : (92 - m) * (1 + blkSignOctPadStep.res.steps) ≤ 92 * (1 + blkSignOctPadStep.res.steps) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
    (by dsimp only [totalCyc, postCyc]; unfold C_SIGN_CPORS_MAX S_OCT_EMIT_MAX S_OCT_PAD_MAX
        have hmul92 : (92 - m) * (1 + blkSignOctPadStep.res.steps) ≤ 92 * (1 + blkSignOctPadStep.res.steps) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
    hr8.1
    (hr8.2.2.2.2.2.1.trans (h7_sp.trans (hr6.2.2.1.trans (h5_sp.trans (hr4.2.2.2.2.2.1.trans h3_sp)))))
    hr8.2.2.2.2.2.2.1 hr8.2.2.2.2.2.2.2.1 hr8.2.2.2.2.1
    (hr8.2.2.1.trans ((h8_fr_s 0x3360#64 (Or.inr (Or.inr (by decide)))).trans hpos))
    hr8.2.2.2.1 hr8.2.1
    ⟨(h8_fr_s 0x20#64 (Or.inl (by decide))).trans hsk.1, (h8_fr_s 0x28#64 (Or.inl (by decide))).trans hsk.2.1,
     (h8_fr_s 0x30#64 (Or.inl (by decide))).trans hsk.2.2.1, (h8_fr_s 0x38#64 (Or.inl (by decide))).trans hsk.2.2.2⟩
    ((h8_fr_st4 0x3340#64 (Or.inr (by decide))).trans (hm4.1.trans h3_a0))
    ((h8_fr_st4 0x3348#64 (Or.inr (by decide))).trans (hm4.2.1.trans h3_a1))
    ((h8_fr_s 0x3318#64 (Or.inr (Or.inl (by decide)))).trans hrhc)
    h8_pre

#print axioms exec_signCpors

end ShrincsGolfCandidate.W3.Ref.SignCpors
