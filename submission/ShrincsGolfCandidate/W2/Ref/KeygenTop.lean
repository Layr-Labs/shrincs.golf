import ShrincsGolfCandidate.W2.Ref.KeygenBlocks

namespace ShrincsGolfCandidate.W2.Ref.KeygenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Keygen
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem getMem_writeHash_2180 (s : MachineState) (ans : BitVec 256)
    (hdst : s.getReg a2 = 0x2180#64) :
    (writeHash s ans).getMem 0x2180#64 = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem 0x2188#64 = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem 0x2190#64 = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem 0x2198#64 = ans.extractLsb' 192 64 := by
  have h := getMem_writeHash_word s ans (by rw [hdst]; decide)
  rw [hdst] at h
  exact h

theorem getMem_writeHash_2180_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hdst : s.getReg a2 = 0x2180#64)
    (ha : a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) :
    (writeHash s ans).getMem a = s.getMem a := by
  apply getMem_writeHash_frame s ans a <;>
  · rw [hdst]; intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem calleeSaved_refl (s : MachineState) : CalleeSavedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem calleeSaved_trans {a b c : MachineState}
    (h1 : CalleeSavedEq a b) (h2 : CalleeSavedEq b c) : CalleeSavedEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem readWords_eq_of_getElem (s : MachineState) :
    ∀ (ws : List Word) (base : Word),
      (∀ i (hi : i < ws.length), s.getMem (base + BitVec.ofNat 64 (8 * i)) = ws[i]) →
      s.readWords base ws.length = ws
  | [], _, _ => rfl
  | w :: rest, base, h => by
    rw [List.length_cons, MachineState.readWords_succ]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ _)
    · apply readWords_eq_of_getElem s rest (base + 8#64)
      intro i hi
      have haddr : (base + 8#64) + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
      rw [haddr]
      exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem mask_even_ra (x : Word) (hx : x.toNat % 2 = 0) :
    (x + signExtend12 0#12) &&& ~~~1#64 = x := by
  have h0 : signExtend12 0#12 = 0#64 := by decide
  rw [h0, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h1 : (1#64).getLsbD 0 = true := rfl
    have hx0 : x.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, hx]
    rw [h1, hx0]; rfl
  | succ k =>
    have h1f : (1#64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h1f]; simp

private theorem toNat_ofInt_neg (m : Nat) (hm : 0 < m) (hlt : m < 2 ^ 64) :
    (BitVec.ofInt 64 (-(m : Int))).toNat = 2 ^ 64 - m := by
  rw [BitVec.toNat_ofInt]
  have h1 : (-(m : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - m : Nat) : Int) := by
    have h2 : (-(m : Int)) = (-1 : Int) * ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 - m : Nat) : Int) := by omega
    rw [h2, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]; exact Int.toNat_natCast _

private theorem sp_add_neg_toNat (spv c : Word) (m : Nat) (hc : c.toNat = 2 ^ 64 - m)
    (hlo : m ≤ spv.toNat) (hm : 0 < m) : (spv + c).toNat = spv.toNat - m := by
  rw [BitVec.toNat_add, hc]; have := spv.isLt; omega

private theorem Result_toState_getMem (r : Result) (s : MachineState) (a : Word) :
    (r.toState s).getMem a = memEval s r.st.mem a := rfl

private theorem memEval_cons_ne (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (hne : a.toNat ≠ (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = memEval s rest a := by
  simp only [memEval]; exact if_neg (fun h => hne (congrArg BitVec.toNat h))

private theorem memEval_cons_eq (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (heq : a.toNat = (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = v.eval s := by
  simp only [memEval]; exact if_pos (BitVec.eq_of_toNat_eq heq)

private theorem getElem_append3_mid {α : Type} (a b c : List α) (i : Nat)
    (h1 : a.length ≤ i) (h2 : i < a.length + b.length)
    (h : i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[i]'h = b[i - a.length]'(by omega) := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h1]

private theorem getElem_append3_right {α : Type} (a b c : List α) (i : Nat)
    (h1 : a.length + b.length ≤ i) (h : i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[i]'h = c[i - (a.length + b.length)]'(by simp at h; omega) := by
  rw [List.getElem_append_right (by simp; omega)]; simp [List.length_append]

/-- Clean polymorphic `Steps.execute` under an observer `k : Execution → α`. -/
theorem map_execute_steps {α : Type} {image : Image} {s t : MachineState} {steps cyc : Nat}
    (h : Steps image s steps cyc t) (fuel : Nat) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + steps) s =
      (fun r => k (r.charge cyc 0)) <$> Riscv.execute image fuel t := by
  rw [Steps.execute h fuel, Functor.map_map]

/-- Clean polymorphic `execute_hash` under an observer `k : Execution → α`. -/
theorem map_execute_hash {α : Type} {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + 1) s = (do
      let a ← HashSpec.query (hashInput s)
      (fun r => k (r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks)) <$>
        Riscv.execute image fuel (writeHash s a)) := by
  rw [execute_hash fuel hf ht0 hv, map_bind]
  refine bind_congr fun a => ?_
  rw [Functor.map_map]

theorem exec_wotsChainLoop {α : Type} (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat)
    (hleaf : leafIdx < 2 ^ 16) (hchain : chainIdx < 2 ^ 16)
    (rem : Nat) :
    ∀ (step : Nat) (node : Bytes 16) (s : MachineState) (fuel : Nat)
      (k : Execution → α) (cont : Bytes 16 → OracleComp HashSpec α),
      step + rem = WOTS_MAX_STEP → 0 < rem →
      s.pc = pcAt (IDX_WOTS_CHAIN + 12) →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg t1 = ((BitVec.ofNat 64 chainIdx <<< 16) ||| BitVec.ofNat 64 leafIdx) →
      s.getReg t2 = BitVec.ofNat 64 step →
      s.getReg t3 = 63#64 →
      (s.getReg ra).toNat % 2 = 0 →
      s.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) →
      s.getMem 0x2010#64 = lo64 node →
      s.getMem 0x2018#64 = hi64 node →
      s.getMem 0x2020#64 = 0#64 →
      s.getMem 0x2028#64 = 0#64 →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (∀ (ep : Bytes 16) (s' : MachineState),
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 ep →
        s'.getReg a1 = hi64 ep →
        CalleeSavedEq s s' →
        (∀ a, OutsideChainScratch a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge (rem * C_CHAIN_ITER + C_CHAIN_EXIT) rem)) <$>
          Riscv.execute keygenImage fuel s' = cont ep) →
      k <$> Riscv.execute keygenImage (fuel + rem * S_CHAIN_ITER + S_CHAIN_EXIT) s =
        (wotsChain layer treeIdx leafIdx chainIdx step rem node >>= cont) := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ h0; exact absurd h0 (Nat.lt_irrefl 0)
  | succ rem ih =>
    intro step node s fuel k cont hsum _ hpc hgp ht1 ht2 ht3 hra hm0 hm2 hm3 hm4 hm5 hm6 hm7 hcont
    have hstep_lt : step < 63 := by unfold WOTS_MAX_STEP at hsum; omega
    have hblk1 := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 19)) s 20
      (pcAt (IDX_WOTS_CHAIN + 12)) stGp blkChainPreHash.res blkChainPreHash (by intro _ h; cases h)).1
    rw [stGp_toState_eq s (pcAt (IDX_WOTS_CHAIN + 12)) hpc hgp] at hblk1
    set s2 := blkChainPreHash.res.toState s
    have hf_ecall : fetch keygenImage s2 = some (.base .ECALL) :=
      fetch_keygen (i := IDX_WOTS_CHAIN + 19) rfl rfl
    have ht0_0 : s2.getReg .x5 = 0 := rfl
    have hv : hashArgumentsValid s2 = true := by
      simp only [hashArgumentsValid, show s2.getReg .x10 = 0x2000#64 from rfl,
        show s2.getReg .x11 = 64#64 from rfl, show s2.getReg .x12 = 0x2180#64 from rfl]; decide
    have hq_eq : hashInput s2 = qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx)
        (addr16 chainIdx) (addr16 step) node := by
      have h10 : (s2.getReg .x10).toNat % 8 = 0 := by rw [show s2.getReg .x10 = 0x2000#64 from rfl]; decide
      rw [hashInput_eq_words s2 0 rfl (by decide) h10]
      have hsrc : s2.getReg .x10 = 0x2000#64 := rfl
      rw [hsrc]
      have hw1_val : s2.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 step) 0 := by
        change ((s.getReg t2 <<< 32) ||| s.getReg t1) = _
        rw [ht2, ht1]; exact w1_3_eq leafIdx chainIdx step hleaf hchain (by omega)
      have hrw : s2.readWords 0x2000#64 8 =
          [ hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 step) 0,
            lo64 node, hi64 node, 0#64, 0#64, 0#64, 0#64 ] := by
        simp only [MachineState.readWords]
        refine List.cons.injEq .. |>.mpr ⟨hm0, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hw1_val, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hm2, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hm3, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hm4, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hm5, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hm6, ?_⟩
        exact List.cons.injEq .. |>.mpr ⟨hm7, rfl⟩
      rw [hrw]
      exact queryOfWords_qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx)
        (addr16 chainIdx) (addr16 step) node
    have hfuel_split :
        fuel + (rem + 1) * S_CHAIN_ITER + S_CHAIN_EXIT =
          (((fuel + rem * S_CHAIN_ITER + S_CHAIN_EXIT) + (blkChainPostHash.res.steps + 1)) + 1) +
            blkChainPreHash.res.steps := by
      unfold S_CHAIN_ITER; ring
    rw [hfuel_split, map_execute_steps hblk1 _ k, map_execute_hash _ hf_ecall ht0_0 hv,
      hq_eq, blocks_qChain, Nat.mul_one]
    conv_rhs => simp only [wotsChain, hashChain, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun ans => ?_
    set s3 := writeHash s2 ans
    have hblk2 := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 25)) s3 20
      (pcAt (IDX_WOTS_CHAIN + 20)) stGp blkChainPostHash.res blkChainPostHash (by intro _ h; cases h)).1
    rw [stGp_toState_eq s3 (pcAt (IDX_WOTS_CHAIN + 20)) rfl rfl] at hblk2
    set s4 := blkChainPostHash.res.toState s3
    have hwh := getMem_writeHash_2180 s2 ans rfl
    have h4_pc : s4.pc = pcAt (IDX_WOTS_CHAIN + 25) := rfl
    have h4_gp : s4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := rfl
    have h4_t2 : s4.getReg t2 = BitVec.ofNat 64 (step + 1) := by
      change s.getReg t2 + 1#64 = _; rw [ht2]
      apply BitVec.eq_of_toNat_eq; simp
    have h4_t3 : s4.getReg t3 = 63#64 := ht3
    have h4_a0 : s4.getReg a0 = lo64 (trunc128 ans) := by
      change s3.getMem 0x2180#64 = _; rw [lo64_trunc128]; exact hwh.1
    have h4_a1 : s4.getReg a1 = hi64 (trunc128 ans) := by
      change s3.getMem 0x2188#64 = _; rw [hi64_trunc128]; exact hwh.2.1
    have h4_m0 : s4.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) := by
      change s3.getMem 0x2000#64 = _; rw [getMem_writeHash_2180_frame s2 ans _ rfl (by decide)]; exact hm0
    have h4_m2 : s4.getMem 0x2010#64 = lo64 (trunc128 ans) := by
      change s3.getMem 0x2180#64 = _; rw [lo64_trunc128]; exact hwh.1
    have h4_m3 : s4.getMem 0x2018#64 = hi64 (trunc128 ans) := by
      change s3.getMem 0x2188#64 = _; rw [hi64_trunc128]; exact hwh.2.1
    have h4_m4 : s4.getMem 0x2020#64 = 0#64 := by
      change s3.getMem 0x2020#64 = _; rw [getMem_writeHash_2180_frame s2 ans _ rfl (by decide)]; exact hm4
    have h4_m5 : s4.getMem 0x2028#64 = 0#64 := by
      change s3.getMem 0x2028#64 = _; rw [getMem_writeHash_2180_frame s2 ans _ rfl (by decide)]; exact hm5
    have h4_m6 : s4.getMem 0x2030#64 = 0#64 := by
      change s3.getMem 0x2030#64 = _; rw [getMem_writeHash_2180_frame s2 ans _ rfl (by decide)]; exact hm6
    have h4_m7 : s4.getMem 0x2038#64 = 0#64 := by
      change s3.getMem 0x2038#64 = _; rw [getMem_writeHash_2180_frame s2 ans _ rfl (by decide)]; exact hm7
    have h4_frame : ∀ a, OutsideChainScratch a → s4.getMem a = s.getMem a := by
      intro a ha
      have hnw : s3.getMem a = s2.getMem a := getMem_writeHash_2180_frame s2 ans a rfl ha.2
      have h4_eq : s4.getMem a = s3.getMem a :=
        Result.toState_getMem_frame blkChainPostHash.res s3 a (by
          intro p hp; simp only [blkChainPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by unfold OutsideChainScratch; decide))
      have h2_eq : s2.getMem a = s.getMem a :=
        Result.toState_getMem_frame blkChainPreHash.res s a (by
          intro p hp; simp only [blkChainPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl; intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by unfold OutsideChainScratch; decide))
      rw [h4_eq, hnw, h2_eq]
    have h4_cs : CalleeSavedEq s s4 :=
      ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hf_bne : fetch keygenImage s4 = some (.base (.BNE t2 t3 (rel13 25 12))) :=
      fetch_keygen (i := IDX_WOTS_CHAIN + 25) h4_pc rfl
    rcases Nat.eq_zero_or_pos rem with hr | hr
    · -- last iteration: `bne` falls through to `ret`
      subst hr
      have hstep : step = 62 := by unfold WOTS_MAX_STEP at hsum; omega
      subst hstep
      have hbne : Steps keygenImage s4 1 1 (s4.setPC (pcAt (IDX_WOTS_CHAIN + 26))) :=
        (step_bne_not_taken hf_bne (by rw [h4_t2, h4_t3])).of_state_eq (by rw [h4_pc]; rfl)
      set s5 := s4.setPC (pcAt (IDX_WOTS_CHAIN + 26))
      have hf_ret : fetch keygenImage s5 = some (.base (.JALR zero ra 0#12)) :=
        fetch_keygen (i := IDX_WOTS_CHAIN + 26) rfl rfl
      have hret : Steps keygenImage s5 1 1 (s5.setPC (s.getReg ra)) :=
        (step_jalr hf_ret).of_state_eq (by
          have hra5 : s5.getReg ra = s.getReg ra := rfl
          simp only [setReg_zero, hra5, mask_even_ra _ hra])
      have hall := Steps.trans hblk2 (Steps.trans hbne hret)
      rw [show fuel + 0 * S_CHAIN_ITER + S_CHAIN_EXIT + (blkChainPostHash.res.steps + 1) =
        fuel + (blkChainPostHash.res.steps + (1 + 1)) by unfold S_CHAIN_EXIT; ring,
        map_execute_steps hall fuel]
      simp only [wotsChain, pure_bind]
      have hch : (fun r : Execution =>
          k (((r.charge (blkChainPostHash.res.cycles + (1 + 1)) 0).charge
            ORACLE_QUERY_RISCV_CYCLES 1).charge blkChainPreHash.res.cycles 0)) =
          (fun r : Execution => k (r.charge ((0 + 1) * C_CHAIN_ITER + C_CHAIN_EXIT) (0 + 1))) := by
        funext r; simp only [charge_charge]
        unfold C_CHAIN_ITER C_CHAIN_EXIT
        congr 2 <;> omega
      rw [hch]
      exact hcont (trunc128 ans) (s5.setPC (s.getReg ra)) rfl h4_a0 h4_a1
        (calleeSaved_trans h4_cs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun a ha => h4_frame a ha)
    · -- more iterations: `bne` jumps back to the loop head
      have hne : s4.getReg t2 ≠ s4.getReg t3 := by
        rw [h4_t2, h4_t3]; intro h; have := congrArg BitVec.toNat h; simp at this
        unfold WOTS_MAX_STEP at hsum; omega
      have hbne : Steps keygenImage s4 1 1 (s4.setPC (pcAt (IDX_WOTS_CHAIN + 12))) :=
        (step_bne_taken hf_bne hne).of_state_eq (by rw [h4_pc]; rfl)
      set s5 := s4.setPC (pcAt (IDX_WOTS_CHAIN + 12))
      have hall := Steps.trans hblk2 hbne
      rw [show fuel + rem * S_CHAIN_ITER + S_CHAIN_EXIT + (blkChainPostHash.res.steps + 1) =
        (fuel + rem * S_CHAIN_ITER + S_CHAIN_EXIT) + (blkChainPostHash.res.steps + 1) from rfl,
        map_execute_steps hall]
      exact ih (step + 1) (trunc128 ans) s5 fuel _ cont (by omega) hr rfl h4_gp ht1 h4_t2 h4_t3 hra
        h4_m0 h4_m2 h4_m3 h4_m4 h4_m5 h4_m6 h4_m7 (fun ep s' hpc' ha0' ha1' hcs' hmem' => by
          have hch : (fun r : Execution =>
              k ((((r.charge (rem * C_CHAIN_ITER + C_CHAIN_EXIT) rem).charge
                (blkChainPostHash.res.cycles + 1) 0).charge
                ORACLE_QUERY_RISCV_CYCLES 1).charge blkChainPreHash.res.cycles 0)) =
              (fun r : Execution => k (r.charge ((rem + 1) * C_CHAIN_ITER + C_CHAIN_EXIT) (rem + 1))) := by
            funext r; simp only [charge_charge]
            congr 2 <;> [unfold C_CHAIN_ITER; skip] <;> ring
          simpa only [hch] using hcont ep s' hpc' ha0' ha1'
            (calleeSaved_trans h4_cs (calleeSaved_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs'))
            (fun a ha => (hmem' a ha).trans (h4_frame a ha)))

theorem exec_wotsChain {α : Type} (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat)
    (hleaf : leafIdx < 2 ^ 16) (hchain : chainIdx < 2 ^ 16)
    (node : Bytes 16) (s : MachineState) (fuel : Nat)
    (k : Execution → α) (cont : Bytes 16 → OracleComp HashSpec α)
    (hpc : s.pc = PC_WOTS_CHAIN)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs10 : s.getReg s10 = w0Base layer treeIdx)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 leafIdx)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 chainIdx)
    (ha2 : s.getReg a2 = lo64 node)
    (ha3 : s.getReg a3 = hi64 node)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hcont : ∀ (ep : Bytes 16) (s' : MachineState),
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 ep →
      s'.getReg a1 = hi64 ep →
      CalleeSavedEq s s' →
      (∀ a, OutsideChainScratch a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge C_CHAIN WOTS_MAX_STEP)) <$> Riscv.execute keygenImage fuel s' = cont ep) :
    k <$> Riscv.execute keygenImage (fuel + S_CHAIN) s =
      (wotsChain layer treeIdx leafIdx chainIdx 0 WOTS_MAX_STEP node >>= cont) := by
  have hblk := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 12)) s 20
    PC_WOTS_CHAIN stGp blkChainSetup.res blkChainSetup (by intro _ h; cases h)).1
  rw [stGp_toState_eq s PC_WOTS_CHAIN hpc hgp] at hblk
  set s1 := blkChainSetup.res.toState s
  have hsplit : fuel + S_CHAIN = (fuel + WOTS_MAX_STEP * S_CHAIN_ITER + S_CHAIN_EXIT) + blkChainSetup.res.steps := by
    unfold S_CHAIN; ring
  rw [hsplit, map_execute_steps hblk _ k]
  have hm0 : s1.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) := by
    change (s.getReg s10 ||| 4#64) = _; rw [hs10]; exact w0Base_or_tag layer treeIdx TAG_CHAIN
  have ht1 : s1.getReg t1 = ((BitVec.ofNat 64 chainIdx <<< 16) ||| BitVec.ofNat 64 leafIdx) := by
    change ((s.getReg a1 <<< 16) ||| s.getReg a0) = _; rw [ha0, ha1]
  have h1_frame : ∀ a, OutsideChainScratch a → s1.getMem a = s.getMem a := by
    intro a ha
    refine Result.toState_getMem_frame blkChainSetup.res s a ?_
    intro p hp; simp only [blkChainSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by unfold OutsideChainScratch; decide)
  have h1_cs : CalleeSavedEq s s1 :=
    ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact exec_wotsChainLoop layer treeIdx leafIdx chainIdx hleaf hchain WOTS_MAX_STEP 0 node s1 fuel _ cont
    (by simp) (by decide) rfl rfl ht1 rfl rfl hra hm0 ha2 ha3 rfl rfl rfl rfl (fun ep s' hpc' ha0' ha1' hcs' hmem' => by
      have hch : (fun r : Execution =>
          k ((r.charge (WOTS_MAX_STEP * C_CHAIN_ITER + C_CHAIN_EXIT) WOTS_MAX_STEP).charge blkChainSetup.res.cycles 0)) =
          (fun r : Execution => k (r.charge C_CHAIN WOTS_MAX_STEP)) := by
        funext r; simp only [charge_charge]; congr 2
      simpa only [hch] using hcont ep s' hpc' ha0' ha1' (calleeSaved_trans h1_cs hcs')
        (fun a ha => (hmem' a ha).trans (h1_frame a ha)))

/-! ### Level 2: 40-word copy loop, 10-pair loop, and `procWotsLeafGen` -/

def S_COPY_ITER : Nat := blkLeafPkCopyBody.res.steps + 1
def C_COPY_ITER : Nat := blkLeafPkCopyBody.res.cycles + 1

theorem steps_wotsLeafCopy :
    ∀ (n : Nat) (k : Nat) (s : MachineState),
      n > 0 → k + n = 40 →
      s.pc = pcAt (IDX_WOTS_LEAF + 60) →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg t1 = BitVec.ofNat 64 (0x2280 + 8 * k) →
      s.getReg t2 = BitVec.ofNat 64 (0x2010 + 8 * k) →
      s.getReg t3 = BitVec.ofNat 64 n →
      ∃ s' : MachineState,
        Steps keygenImage s (n * S_COPY_ITER) (n * C_COPY_ITER) s' ∧
        s'.pc = pcAt (IDX_WOTS_LEAF + 66) ∧
        CalleeSavedEq s s' ∧
        (∀ a : Word, (a.toNat < 0x2010 + 8 * k ∨ 0x2010 + 8 * (k + n) ≤ a.toNat) →
          s'.getMem a = s.getMem a) ∧
        (∀ j : Nat, j < n →
          s'.getMem (BitVec.ofNat 64 (0x2010 + 8 * (k + j))) =
            s.getMem (BitVec.ofNat 64 (0x2280 + 8 * (k + j))))
  | 0, _, _, hn, _, _, _, _, _, _ => by omega
  | 1, k, s, _, hkn, hpc, hgp, ht1, ht2, ht3 => by
    have hobl : ∀ o ∈ blkLeafPkCopyBody.res.st.obl, o.holds s := by
      intro o ho
      simp only [blkLeafPkCopyBody.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · change accessValid (s.getReg t2 + 0#64) 8 = true
        rw [BitVec.add_zero, ht2]
        exact accessValid_8_of_bounds (by simp only [BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
      · change accessValid (s.getReg t1 + 0#64) 8 = true
        rw [BitVec.add_zero, ht1]
        exact accessValid_8_of_bounds (by simp only [BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    have hblk := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 65)) s 10
      (pcAt (IDX_WOTS_LEAF + 60)) stGp blkLeafPkCopyBody.res blkLeafPkCopyBody hobl).1
    rw [stGp_toState_eq s (pcAt (IDX_WOTS_LEAF + 60)) hpc hgp] at hblk
    set s1 := blkLeafPkCopyBody.res.toState s
    have ht3_1 : s1.getReg t3 = 0#64 := by change s.getReg t3 + (-1#64) = 0#64; rw [ht3]; decide
    have hf_bne : fetch keygenImage s1 = some (.base (.BNE t3 zero (rel13 65 60))) :=
      fetch_keygen (i := IDX_WOTS_LEAF + 65) rfl rfl
    have hbne : Steps keygenImage s1 1 1 (s1.setPC (pcAt (IDX_WOTS_LEAF + 66))) :=
      (step_bne_not_taken hf_bne (by rw [ht3_1]; rfl)).of_state_eq rfl
    set s2 := s1.setPC (pcAt (IDX_WOTS_LEAF + 66))
    refine ⟨s2, Steps.of_eq (Steps.trans hblk hbne) (by unfold S_COPY_ITER; omega)
      (by unfold C_COPY_ITER; omega), rfl,
      ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro a ha
      change s1.getMem a = s.getMem a
      refine Result.toState_getMem_frame blkLeafPkCopyBody.res s a ?_
      intro p hp; simp only [blkLeafPkCopyBody.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; change a ≠ s.getReg t2 + 0#64
      rw [BitVec.add_zero, ht2]; intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      change memEval s blkLeafPkCopyBody.res.st.mem _ = _
      simp only [blkLeafPkCopyBody.res, memEval, Addr.eval, E.eval, BitVec.add_zero, ht2, ht1,
        Nat.add_zero, ite_true]
  | n + 2, k, s, _, hkn, hpc, hgp, ht1, ht2, ht3 => by
    have hobl : ∀ o ∈ blkLeafPkCopyBody.res.st.obl, o.holds s := by
      intro o ho
      simp only [blkLeafPkCopyBody.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · change accessValid (s.getReg t2 + 0#64) 8 = true
        rw [BitVec.add_zero, ht2]
        exact accessValid_8_of_bounds (by simp only [BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
      · change accessValid (s.getReg t1 + 0#64) 8 = true
        rw [BitVec.add_zero, ht1]
        exact accessValid_8_of_bounds (by simp only [BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    have hblk := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 65)) s 10
      (pcAt (IDX_WOTS_LEAF + 60)) stGp blkLeafPkCopyBody.res blkLeafPkCopyBody hobl).1
    rw [stGp_toState_eq s (pcAt (IDX_WOTS_LEAF + 60)) hpc hgp] at hblk
    set s1 := blkLeafPkCopyBody.res.toState s
    have ht3_1 : s1.getReg t3 = BitVec.ofNat 64 (n + 1) := by
      change s.getReg t3 + (-1#64) = _; rw [ht3]
      apply BitVec.eq_of_toNat_eq
      have hneg : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
      have h1 : n + 2 < 2 ^ 64 := by omega
      have h2 : n + 1 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
    have hne : s1.getReg t3 ≠ 0#64 := by
      rw [ht3_1]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hf_bne : fetch keygenImage s1 = some (.base (.BNE t3 zero (rel13 65 60))) :=
      fetch_keygen (i := IDX_WOTS_LEAF + 65) rfl rfl
    have hpc_jump : pcAt (IDX_WOTS_LEAF + 65) + signExtend13 (rel13 65 60) = pcAt (IDX_WOTS_LEAF + 60) := by
      decide
    have hbne : Steps keygenImage s1 1 1 (s1.setPC (pcAt (IDX_WOTS_LEAF + 60))) :=
      (step_bne_taken hf_bne hne).of_state_eq (by
        have hpc1 : s1.pc = pcAt (IDX_WOTS_LEAF + 65) := rfl
        rw [hpc1, hpc_jump])
    set s2 := s1.setPC (pcAt (IDX_WOTS_LEAF + 60))
    have ht1_2 : s2.getReg t1 = BitVec.ofNat 64 (0x2280 + 8 * (k + 1)) := by
      change s.getReg t1 + 8#64 = _; rw [ht1]
      apply BitVec.eq_of_toNat_eq; simp [show (8#64 : Word).toNat = 8 from rfl]; omega
    have ht2_2 : s2.getReg t2 = BitVec.ofNat 64 (0x2010 + 8 * (k + 1)) := by
      change s.getReg t2 + 8#64 = _; rw [ht2]
      apply BitVec.eq_of_toNat_eq; simp [show (8#64 : Word).toNat = 8 from rfl]; omega
    have h1_cs : CalleeSavedEq s s2 :=
      ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h2_frame : ∀ a : Word, a ≠ BitVec.ofNat 64 (0x2010 + 8 * k) → s2.getMem a = s.getMem a := by
      intro a ha
      change s1.getMem a = s.getMem a
      refine Result.toState_getMem_frame blkLeafPkCopyBody.res s a ?_
      intro p hp; simp only [blkLeafPkCopyBody.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; change a ≠ s.getReg t2 + 0#64
      rw [BitVec.add_zero, ht2]; exact ha
    have h2_write : s2.getMem (BitVec.ofNat 64 (0x2010 + 8 * k)) =
        s.getMem (BitVec.ofNat 64 (0x2280 + 8 * k)) := by
      change memEval s blkLeafPkCopyBody.res.st.mem _ = _
      simp only [blkLeafPkCopyBody.res, memEval, Addr.eval, E.eval, BitVec.add_zero, ht2, ht1, ite_true]
    obtain ⟨s', htail, hpc', hcs', hfr', hcp'⟩ :=
      steps_wotsLeafCopy (n + 1) (k + 1) s2 (by omega) (by omega) rfl rfl ht1_2 ht2_2 ht3_1
    refine ⟨s', Steps.of_eq (Steps.trans (Steps.trans hblk hbne) htail)
      (by unfold S_COPY_ITER; ring) (by unfold C_COPY_ITER; ring),
      hpc', calleeSaved_trans h1_cs hcs', ?_, ?_⟩
    · intro a ha
      have hne0 : a ≠ BitVec.ofNat 64 (0x2010 + 8 * k) := by
        intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega
      rw [hfr' a (by omega), h2_frame a hne0]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hfr' _ (by simp only [BitVec.toNat_ofNat]; omega), h2_write]
      | succ j' =>
        have hidx : k + (j' + 1) = (k + 1) + j' := by omega
        rw [hidx, hcp' j' (by omega)]
        apply h2_frame
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

def WotsPkMem (pks : Fin 20 → Bytes 16) (limit : Nat) (s : MachineState) : Prop :=
  ∀ j : Fin 20, j.val < limit →
    s.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val)) = lo64 (pks j) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + 8)) = hi64 (pks j)

def S_LEAF_PAIR : Nat :=
  1 + blkLeafPairPreHash.res.steps + 1 + blkLeafPairMid0.res.steps + S_CHAIN +
  blkLeafPairMid1.res.steps + S_CHAIN + blkLeafPairEnd.res.steps
def C_LEAF_PAIR : Nat :=
  1 + blkLeafPairPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkLeafPairMid0.res.cycles + C_CHAIN +
  blkLeafPairMid1.res.cycles + C_CHAIN + blkLeafPairEnd.res.cycles
def S_LEAF_FINISH : Nat :=
  1 + blkLeafPkSetup.res.steps + 40 * S_COPY_ITER + blkLeafPkTail.res.steps + 1 +
  blkLeafPkPostHash.res.steps + 1
def C_LEAF_FINISH : Nat :=
  1 + blkLeafPkSetup.res.cycles + 40 * C_COPY_ITER + blkLeafPkTail.res.cycles +
  6 * ORACLE_QUERY_RISCV_CYCLES + blkLeafPkPostHash.res.cycles + 1
def S_LEAF : Nat := blkLeafEnter.res.steps + WOTS_PAIRS * S_LEAF_PAIR + S_LEAF_FINISH
def C_LEAF : Nat := blkLeafEnter.res.cycles + WOTS_PAIRS * C_LEAF_PAIR + C_LEAF_FINISH

theorem exec_wotsLeafPairs {α : Type} (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (hleaf : leafIdx < 2 ^ 16) (rem : Nat) :
    ∀ (pairIdx : Nat) (pks : Fin 20 → Bytes 16) (s : MachineState) (fuel : Nat)
      (k : Execution → α) (cont : (Fin 20 → Bytes 16) → OracleComp HashSpec α),
      pairIdx + rem = WOTS_PAIRS →
      s.pc = pcAt (IDX_WOTS_LEAF + 8) →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s10 = w0Base layer treeIdx →
      s.getReg s0 = BitVec.ofNat 64 leafIdx →
      s.getReg s1 = BitVec.ofNat 64 pairIdx →
      s.getReg s2 = 10#64 →
      SkLoaded sk s →
      WotsPkMem pks (2 * pairIdx) s →
      (∀ (pks' : Fin 20 → Bytes 16) (s' : MachineState),
        s'.pc = pcAt (IDX_WOTS_LEAF + 54) →
        s'.getReg sp = s.getReg sp ∧ s'.getReg gp = s.getReg gp ∧
        s'.getReg s0 = BitVec.ofNat 64 leafIdx ∧ s'.getReg s3 = s.getReg s3 ∧
        s'.getReg s4 = s.getReg s4 ∧ s'.getReg s5 = s.getReg s5 ∧
        s'.getReg s6 = s.getReg s6 ∧ s'.getReg s7 = s.getReg s7 ∧
        s'.getReg s8 = s.getReg s8 ∧ s'.getReg s9 = s.getReg s9 ∧
        s'.getReg s10 = s.getReg s10 ∧ s'.getReg s11 = s.getReg s11 →
        WotsPkMem pks' 20 s' →
        (∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge (rem * C_LEAF_PAIR + 1) (rem * (1 + 2 * WOTS_MAX_STEP)))) <$>
          Riscv.execute keygenImage fuel s' = cont pks') →
      k <$> Riscv.execute keygenImage (fuel + rem * S_LEAF_PAIR + 1) s =
        (wotsLeafPairsPure layer treeIdx leafIdx sk rem pairIdx pks >>= cont) := by
  induction rem with
  | zero =>
    intro pairIdx pks s fuel k cont hsum hpc hgp hs10 hs0 hs1 hs2 hsk hpk hcont
    have hp10 : pairIdx = 10 := by unfold WOTS_PAIRS at hsum; omega
    subst hp10
    have hf_beq : fetch keygenImage s = some (.base (.BEQ s1 s2 (rel13 8 54))) :=
      fetch_keygen (i := IDX_WOTS_LEAF + 8) hpc rfl
    have hbeq : Steps keygenImage s 1 1 (s.setPC (pcAt (IDX_WOTS_LEAF + 54))) :=
      (step_beq_taken hf_beq (by rw [hs1, hs2])).of_state_eq (by rw [hpc]; rfl)
    simp only [Nat.zero_mul, Nat.add_zero, wotsLeafPairsPure, pure_bind]
    rw [map_execute_steps hbeq fuel k]
    exact hcont pks (s.setPC (pcAt (IDX_WOTS_LEAF + 54))) rfl
      ⟨rfl, rfl, hs0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpk (fun _ _ => rfl)
  | succ rem ih =>
    intro pairIdx pks s fuel k cont hsum hpc hgp hs10 hs0 hs1 hs2 hsk hpk hcont
    have hp_lt : pairIdx < 10 := by unfold WOTS_PAIRS at hsum; omega
    have hf_beq : fetch keygenImage s = some (.base (.BEQ s1 s2 (rel13 8 54))) :=
      fetch_keygen (i := IDX_WOTS_LEAF + 8) hpc rfl
    have hne : s.getReg s1 ≠ s.getReg s2 := by
      rw [hs1, hs2]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hbeq : Steps keygenImage s 1 1 (s.setPC (pcAt (IDX_WOTS_LEAF + 9))) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set s1m := s.setPC (pcAt (IDX_WOTS_LEAF + 9))
    have hblkPre := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 28)) s1m 30
      (pcAt (IDX_WOTS_LEAF + 9)) stGp blkLeafPairPreHash.res blkLeafPairPreHash (by intro _ h; cases h)).1
    rw [stGp_toState_eq s1m (pcAt (IDX_WOTS_LEAF + 9)) rfl hgp] at hblkPre
    set s2m := blkLeafPairPreHash.res.toState s1m
    have hf_ec : fetch keygenImage s2m = some (.base .ECALL) :=
      fetch_keygen (i := IDX_WOTS_LEAF + 28) rfl rfl
    have ht0_0 : s2m.getReg .x5 = 0 := rfl
    have hv : hashArgumentsValid s2m = true := by
      simp only [hashArgumentsValid, show s2m.getReg .x10 = 0x2000#64 from rfl,
        show s2m.getReg .x11 = 64#64 from rfl, show s2m.getReg .x12 = 0x2180#64 from rfl]; decide
    have hq_eq : hashInput s2m = qPrf2Wots (layerByte layer) (addr48 treeIdx)
        (addr16 leafIdx) (addr16 pairIdx) sk := by
      have h10 : (s2m.getReg .x10).toNat % 8 = 0 := by rw [show s2m.getReg .x10 = 0x2000#64 from rfl]; decide
      rw [hashInput_eq_words s2m 0 rfl (by decide) h10]
      have hsrc : s2m.getReg .x10 = 0x2000#64 := rfl
      rw [hsrc]
      have hw0v : s2m.getMem 0x2000#64 = hdrW0 TAG_PRF2_WOTS (layerByte layer) (addr48 treeIdx) := by
        change (s.getReg s10 ||| 3#64) = _; rw [hs10]; exact w0Base_or_tag layer treeIdx TAG_PRF2_WOTS
      have hw1v : s2m.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) (addr16 pairIdx) 0 0 := by
        change ((s.getReg s1 <<< 16) ||| s.getReg s0) = _; rw [hs1, hs0]
        exact w1_2_eq leafIdx pairIdx hleaf (by omega)
      have hrw : s2m.readWords 0x2000#64 8 =
          [ hdrW0 TAG_PRF2_WOTS (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) (addr16 pairIdx) 0 0,
            sk.extractLsb' 0 64, sk.extractLsb' 64 64,
            sk.extractLsb' 128 64, sk.extractLsb' 192 64,
            0#64, 0#64 ] := by
        simp only [MachineState.readWords]
        refine List.cons.injEq .. |>.mpr ⟨hw0v, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hw1v, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hsk.1, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hsk.2.1, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hsk.2.2.1, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨hsk.2.2.2, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨rfl, ?_⟩
        exact List.cons.injEq .. |>.mpr ⟨rfl, rfl⟩
      rw [hrw]
      exact queryOfWords_qPrf2Wots (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 pairIdx) sk
    have h2_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → s2m.getMem a = s.getMem a := by
      intro a ha
      refine Result.toState_getMem_frame blkLeafPairPreHash.res s1m a ?_
      intro p hp; simp only [blkLeafPairPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by decide)
    have hpre := Steps.trans hbeq hblkPre
    have hfuel1 :
        fuel + (rem + 1) * S_LEAF_PAIR + 1 =
          ((fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN +
            blkLeafPairMid1.res.steps + S_CHAIN + blkLeafPairMid0.res.steps) + 1) +
            (1 + blkLeafPairPreHash.res.steps) := by
      unfold S_LEAF_PAIR; ring
    rw [hfuel1, map_execute_steps hpre _ k, map_execute_hash _ hf_ec ht0_0 hv,
      hq_eq, blocks_qPrf2Wots, Nat.mul_one]
    conv_rhs => simp only [wotsLeafPairsPure, hashPrf2Wots, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun prfAns => ?_
    set s3m := writeHash s2m prfAns
    have hwh := getMem_writeHash_2180 s2m prfAns rfl
    have hblkMid0 := (pathRun_sound cfgNA keygenImage PC_WOTS_CHAIN s3m 20
      (pcAt (IDX_WOTS_LEAF + 29)) stGp blkLeafPairMid0.res blkLeafPairMid0 (by intro _ h; cases h)).1
    rw [stGp_toState_eq s3m (pcAt (IDX_WOTS_LEAF + 29)) rfl rfl] at hblkMid0
    set s4m := blkLeafPairMid0.res.toState s3m
    have hfuel2 :
        fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN +
          blkLeafPairMid1.res.steps + S_CHAIN + blkLeafPairMid0.res.steps =
        (fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN +
          blkLeafPairMid1.res.steps + S_CHAIN) + blkLeafPairMid0.res.steps := by ring
    rw [hfuel2, map_execute_steps hblkMid0]
    have h4_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → s4m.getMem a = s.getMem a := by
      intro a ha
      have hnw : s3m.getMem a = s2m.getMem a := getMem_writeHash_2180_frame s2m prfAns a rfl (by omega)
      have h4_eq : s4m.getMem a = s3m.getMem a :=
        Result.toState_getMem_frame blkLeafPairMid0.res s3m a (by
          intro p hp; simp only [blkLeafPairMid0.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by decide))
      rw [h4_eq, hnw, h2_frame a (by omega)]
    have h4_aux0 : s4m.getMem 0x21E0#64 = lo64 (splitPrf2 prfAns).2 := by
      change s3m.getMem 0x2190#64 = _; rw [lo64_splitPrf2_snd]; exact hwh.2.2.1
    have h4_aux1 : s4m.getMem 0x21E8#64 = hi64 (splitPrf2 prfAns).2 := by
      change s3m.getMem 0x2198#64 = _; rw [hi64_splitPrf2_snd]; exact hwh.2.2.2
    have h4_a1 : s4m.getReg a1 = BitVec.ofNat 64 (2 * pairIdx) := by
      change s.getReg s1 <<< 1 = _; rw [hs1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h4_a2 : s4m.getReg a2 = lo64 (splitPrf2 prfAns).1 := by
      change s3m.getMem 0x2180#64 = _; rw [lo64_splitPrf2_fst]; exact hwh.1
    have h4_a3 : s4m.getReg a3 = hi64 (splitPrf2 prfAns).1 := by
      change s3m.getMem 0x2188#64 = _; rw [hi64_splitPrf2_fst]; exact hwh.2.1
    have h4_cs : CalleeSavedEq s s4m :=
      ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have haddr_pk : ∀ (off : Nat), off < 32 →
        ((BitVec.ofNat 64 pairIdx <<< 5) + BitVec.ofNat 64 (0x2280 + off) : Word) =
          BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + off) := by
      intro off hoff; apply BitVec.eq_of_toNat_eq
      simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    exact exec_wotsChain layer treeIdx leafIdx (2 * pairIdx) hleaf (by omega)
      (splitPrf2 prfAns).1 s4m
      (fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN + blkLeafPairMid1.res.steps)
      _ _ rfl rfl hs10 hs0 h4_a1 h4_a2 h4_a3 (by change (pcAt (IDX_WOTS_LEAF + 38)).toNat % 2 = 0; decide) (fun ep0 s5m h5_pc h5_a0 h5_a1 h5_cs h5_mem => by
        have h5_gp : s5m.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1
        have h5_s0 : s5m.getReg s0 = BitVec.ofNat 64 leafIdx := h5_cs.2.2.1.trans hs0
        have h5_s1 : s5m.getReg s1 = BitVec.ofNat 64 pairIdx := h5_cs.2.2.2.1.trans hs1
        have h5_s2 : s5m.getReg s2 = 10#64 := h5_cs.2.2.2.2.1.trans hs2
        have h5_s10 : s5m.getReg s10 = w0Base layer treeIdx := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10
        have hobl1 : ∀ o ∈ blkLeafPairMid1.res.st.obl, o.holds s5m := by
          intro o ho; simp only [blkLeafPairMid1.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
          · change (0x21E8#64 : Word) ≠ (s5m.getReg s1 <<< 5) + 0x2280#64
            rw [h5_s1, haddr_pk 0 (by omega)]; intro h; have := congrArg BitVec.toNat h
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E8#64 : Word) ≠ (s5m.getReg s1 <<< 5) + 0x2288#64
            rw [h5_s1, haddr_pk 8 (by omega)]; intro h; have := congrArg BitVec.toNat h
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E0#64 : Word) ≠ (s5m.getReg s1 <<< 5) + 0x2280#64
            rw [h5_s1, haddr_pk 0 (by omega)]; intro h; have := congrArg BitVec.toNat h
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E0#64 : Word) ≠ (s5m.getReg s1 <<< 5) + 0x2288#64
            rw [h5_s1, haddr_pk 8 (by omega)]; intro h; have := congrArg BitVec.toNat h
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change accessValid ((s5m.getReg s1 <<< 5) + 0x2288#64) 8 = true
            rw [h5_s1, haddr_pk 8 (by omega)]
            exact accessValid_8_of_bounds
              (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)
              (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
          · change accessValid ((s5m.getReg s1 <<< 5) + 0x2280#64) 8 = true
            rw [h5_s1, haddr_pk 0 (by omega)]
            exact accessValid_8_of_bounds
              (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)
              (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        have hblkMid1 := (pathRun_sound cfgNA keygenImage PC_WOTS_CHAIN s5m 20
          (pcAt (IDX_WOTS_LEAF + 38)) stGp blkLeafPairMid1.res blkLeafPairMid1 hobl1).1
        rw [stGp_toState_eq s5m (pcAt (IDX_WOTS_LEAF + 38)) h5_pc h5_gp] at hblkMid1
        set s6m := blkLeafPairMid1.res.toState s5m
        have hfuel3 :
            fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN + blkLeafPairMid1.res.steps =
            (fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps + S_CHAIN) + blkLeafPairMid1.res.steps := by ring
        rw [hfuel3, map_execute_steps hblkMid1]
        have h6_a1 : s6m.getReg a1 = BitVec.ofNat 64 (2 * pairIdx + 1) := by
          change (s5m.getReg s1 <<< 1) + 1#64 = _; rw [h5_s1]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have h6_a2 : s6m.getReg a2 = lo64 (splitPrf2 prfAns).2 := by
          change s5m.getMem 0x21E0#64 = _
          rw [h5_mem 0x21E0#64 (by unfold OutsideChainScratch; decide), h4_aux0]
        have h6_a3 : s6m.getReg a3 = hi64 (splitPrf2 prfAns).2 := by
          change s5m.getMem 0x21E8#64 = _
          rw [h5_mem 0x21E8#64 (by unfold OutsideChainScratch; decide), h4_aux1]
        have h6_cs : CalleeSavedEq s5m s6m :=
          ⟨rfl, h5_gp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have h6_frame : ∀ a : Word,
            a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx) →
            a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8) →
            s6m.getMem a = s5m.getMem a := by
          intro a hne0 hne1
          refine Result.toState_getMem_frame blkLeafPairMid1.res s5m a ?_
          intro p hp; simp only [blkLeafPairMid1.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · change a ≠ (s5m.getReg s1 <<< 5) + 0x2288#64; rw [h5_s1, haddr_pk 8 (by omega)]; exact hne1
          · change a ≠ (s5m.getReg s1 <<< 5) + 0x2280#64; rw [h5_s1, haddr_pk 0 (by omega)]; exact hne0
        have h6_ep0_lo : s6m.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx)) = lo64 ep0 := by
          have ha0 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2280#64 = BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx) := by
            simpa using haddr_pk 0 (by omega)
          have ha1 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2288#64 ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx) := by
            rw [show (0x2288#64 : Word) = BitVec.ofNat 64 (0x2280 + 8) from rfl, haddr_pk 8 (by omega)]
            intro h; have := congrArg BitVec.toNat h
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          change memEval s5m blkLeafPairMid1.res.st.mem _ = _
          simp only [blkLeafPairMid1.res, memEval, Addr.eval, E.eval, BinOp.eval, show (5#64).toNat % 64 = 5 from rfl,
            h5_s1, ha0, Ne.symm ha1, ite_false, ite_true, h5_a0]
        have h6_ep0_hi : s6m.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8)) = hi64 ep0 := by
          have ha1 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2288#64 = BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8) := by
            simpa using haddr_pk 8 (by omega)
          change memEval s5m blkLeafPairMid1.res.st.mem _ = _
          simp only [blkLeafPairMid1.res, memEval, Addr.eval, E.eval, BinOp.eval, show (5#64).toNat % 64 = 5 from rfl,
            h5_s1, ha1, ite_true, h5_a1]
        exact exec_wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) hleaf (by omega)
          (splitPrf2 prfAns).2 s6m
          (fuel + rem * S_LEAF_PAIR + 1 + blkLeafPairEnd.res.steps)
          _ _ rfl rfl h5_s10 h5_s0 h6_a1 h6_a2 h6_a3 (by change (pcAt (IDX_WOTS_LEAF + 48)).toNat % 2 = 0; decide) (fun ep1 s7m h7_pc h7_a0 h7_a1 h7_cs h7_mem => by
            have h7_gp : s7m.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h7_cs.2.1
            have h7_s0 : s7m.getReg s0 = BitVec.ofNat 64 leafIdx := h7_cs.2.2.1.trans h5_s0
            have h7_s1 : s7m.getReg s1 = BitVec.ofNat 64 pairIdx := h7_cs.2.2.2.1.trans h5_s1
            have h7_s2 : s7m.getReg s2 = 10#64 := h7_cs.2.2.2.2.1.trans h5_s2
            have h7_s10 : s7m.getReg s10 = w0Base layer treeIdx := h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s10
            have hobl2 : ∀ o ∈ blkLeafPairEnd.res.st.obl, o.holds s7m := by
              intro o ho; simp only [blkLeafPairEnd.res, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl
              · change accessValid ((s7m.getReg s1 <<< 5) + 0x2298#64) 8 = true
                rw [h7_s1, haddr_pk 24 (by omega)]
                exact accessValid_8_of_bounds
                  (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)
                  (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
              · change accessValid ((s7m.getReg s1 <<< 5) + 0x2290#64) 8 = true
                rw [h7_s1, haddr_pk 16 (by omega)]
                exact accessValid_8_of_bounds
                  (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)
                  (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
            have hblkEnd := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 8)) s7m 20
              (pcAt (IDX_WOTS_LEAF + 48)) stGp blkLeafPairEnd.res blkLeafPairEnd hobl2).1
            rw [stGp_toState_eq s7m (pcAt (IDX_WOTS_LEAF + 48)) h7_pc h7_gp] at hblkEnd
            set s8m := blkLeafPairEnd.res.toState s7m
            rw [map_execute_steps hblkEnd (fuel + rem * S_LEAF_PAIR + 1)]
            have h8_s1 : s8m.getReg s1 = BitVec.ofNat 64 (pairIdx + 1) := by
              change s7m.getReg s1 + 1#64 = _; rw [h7_s1]; apply BitVec.eq_of_toNat_eq; simp
            have h8_frame_step : ∀ a : Word,
                a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 16) →
                a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 24) →
                s8m.getMem a = s7m.getMem a := by
              intro a hne0 hne1
              refine Result.toState_getMem_frame blkLeafPairEnd.res s7m a ?_
              intro p hp; simp only [blkLeafPairEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · change a ≠ (s7m.getReg s1 <<< 5) + 0x2298#64; rw [h7_s1, haddr_pk 24 (by omega)]; exact hne1
              · change a ≠ (s7m.getReg s1 <<< 5) + 0x2290#64; rw [h7_s1, haddr_pk 16 (by omega)]; exact hne0
            have h8_out : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) → s8m.getMem a = s.getMem a := by
              intro a ha
              have houtC : OutsideChainScratch a := by constructor <;> omega
              rw [h8_frame_step a
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega),
                h7_mem a houtC,
                h6_frame a
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega),
                h5_mem a houtC, h4_frame a (by omega)]
            have h8_sk : SkLoaded sk s8m :=
              ⟨(h8_out 0x20#64 (by decide)).trans hsk.1, (h8_out 0x28#64 (by decide)).trans hsk.2.1,
               (h8_out 0x30#64 (by decide)).trans hsk.2.2.1, (h8_out 0x38#64 (by decide)).trans hsk.2.2.2⟩
            have h8_pk : WotsPkMem
                (fun j => if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j)
                (2 * (pairIdx + 1)) s8m := by
              intro j hj
              by_cases hj0 : j.val = 2 * pairIdx
              · simp only [hj0, beq_self_eq_true, ite_true]
                have hmul : 16 * (2 * pairIdx) = 32 * pairIdx := by omega
                rw [hmul]
                constructor
                · rw [h8_frame_step _
                    (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                    (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                    h7_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                    h6_ep0_lo]
                · rw [h8_frame_step _
                    (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                    (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                    h7_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                    h6_ep0_hi]
              · by_cases hj1 : j.val = 2 * pairIdx + 1
                · have hne0 : (j.val == 2 * pairIdx) = false := beq_false_of_ne hj0
                  have hne0' : (2 * pairIdx + 1 == 2 * pairIdx) = false := beq_false_of_ne (by omega)
                  simp only [hj1, hne0', Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
                  have hmul : 16 * (2 * pairIdx + 1) = 32 * pairIdx + 16 := by omega
                  rw [hmul]
                  constructor
                  · have ha0 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2290#64 = BitVec.ofNat 64 (ADDR_WOTS_PK + (32 * pairIdx + 16)) := by
                      have h := haddr_pk 16 (by omega); simpa only [Nat.add_assoc] using h
                    have ha1 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2298#64 ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + (32 * pairIdx + 16)) := by
                      rw [show (0x2298#64 : Word) = BitVec.ofNat 64 (0x2280 + 24) from rfl, haddr_pk 24 (by omega)]
                      intro h; have := congrArg BitVec.toNat h
                      simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
                    change memEval s7m blkLeafPairEnd.res.st.mem _ = _
                    simp only [blkLeafPairEnd.res, memEval, Addr.eval, E.eval, BinOp.eval, show (5#64).toNat % 64 = 5 from rfl, h7_s1, ha0,
                      Ne.symm ha1, ite_false, ite_true, h7_a0]
                  · have ha1 : (BitVec.ofNat 64 pairIdx <<< 5) + 0x2298#64 = BitVec.ofNat 64 (ADDR_WOTS_PK + (32 * pairIdx + 16) + 8) := by
                      have h := haddr_pk 24 (by omega)
                      convert h using 2; omega
                    change memEval s7m blkLeafPairEnd.res.st.mem _ = _
                    simp only [blkLeafPairEnd.res, memEval, Addr.eval, E.eval, BinOp.eval, show (5#64).toNat % 64 = 5 from rfl, h7_s1, ha1, ite_true, h7_a1]
                · have hne0 : (j.val == 2 * pairIdx) = false := beq_false_of_ne hj0
                  have hne1 : (j.val == 2 * pairIdx + 1) = false := beq_false_of_ne hj1
                  simp only [hne0, hne1, Bool.false_eq_true, ite_false]
                  have hprev := hpk j (by omega)
                  constructor
                  · rw [h8_frame_step _
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                      h7_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                      h6_frame _
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                      h5_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                      h4_frame _ (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega), hprev.1]
                  · rw [h8_frame_step _
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                      h7_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                      h6_frame _
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega),
                      h5_mem _ (by unfold OutsideChainScratch; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
                      h4_frame _ (by simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega), hprev.2]
            have h_all_cs : CalleeSavedEq s s7m :=
              calleeSaved_trans (calleeSaved_trans (calleeSaved_trans h4_cs h5_cs) h6_cs) h7_cs
            exact ih (pairIdx + 1) _ s8m fuel _ cont (by omega) rfl rfl h7_s10 h7_s0 h8_s1 h7_s2 h8_sk h8_pk
              (fun pks' s' hpc' hcs' hpk' hmem' => by
                have hch : (fun r : Execution =>
                    k ((((((((r.charge (rem * C_LEAF_PAIR + 1) (rem * (1 + 2 * WOTS_MAX_STEP))).charge
                      blkLeafPairEnd.res.cycles 0).charge C_CHAIN WOTS_MAX_STEP).charge
                      blkLeafPairMid1.res.cycles 0).charge C_CHAIN WOTS_MAX_STEP).charge
                      blkLeafPairMid0.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
                      (1 + blkLeafPairPreHash.res.cycles) 0)) =
                    (fun r : Execution =>
                      k (r.charge ((rem + 1) * C_LEAF_PAIR + 1) ((rem + 1) * (1 + 2 * WOTS_MAX_STEP)))) := by
                  funext r; simp only [charge_charge]; congr 2
                  · unfold C_LEAF_PAIR; ring
                  · ring
                simpa only [hch] using hcont pks' s' hpc'
                  ⟨hcs'.1.trans h_all_cs.1, hcs'.2.1.trans hgp.symm, hcs'.2.2.1,
                   hcs'.2.2.2.1.trans h_all_cs.2.2.2.2.2.1,
                   hcs'.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.2.2.2.2.1.trans h_all_cs.2.2.2.2.2.2.2.2.2.2.2.2.1,
                   hcs'.2.2.2.2.2.2.2.2.2.2.2.trans h_all_cs.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
                  hpk' (fun a ha => (hmem' a ha).trans (h8_out a ha)))))

theorem exec_wotsLeafGen {α : Type} (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (hleaf : leafIdx < 2 ^ 16) (s : MachineState) (fuel : Nat)
    (k : Execution → α) (cont : Bytes 16 → OracleComp HashSpec α)
    (hpc : s.pc = PC_WOTS_LEAF)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs10 : s.getReg s10 = w0Base layer treeIdx)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 leafIdx)
    (hsp_lo : 0xF00000 + 32 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 16 = 0)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hsk : SkLoaded sk s)
    (hcont : ∀ (pk : Bytes 16) (s' : MachineState),
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 pk →
      s'.getReg a1 = hi64 pk →
      CalleeSavedEq s s' →
      (∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge C_LEAF WOTS_LEAF_COMPRESSIONS)) <$> Riscv.execute keygenImage fuel s' = cont pk) :
    k <$> Riscv.execute keygenImage (fuel + S_LEAF) s =
      ((Prod.fst <$> wotsLeafGen layer treeIdx leafIdx sk none) >>= cont) := by
  have hsp_off : ∀ (m : Nat), m ≤ 32 → m % 8 = 0 → m > 0 →
      let a := s.getReg sp + BitVec.ofInt 64 (-(m : Int))
      a.toNat = (s.getReg sp).toNat - m ∧ accessValid a 8 = true := by
    intro m hm1 hm8 hm0
    have hnat : (s.getReg sp + BitVec.ofInt 64 (-(m : Int))).toNat = (s.getReg sp).toNat - m := by
      have hsub : (BitVec.ofInt 64 (-(m : Int)) : Word).toNat = 2 ^ 64 - m := by
        exact toNat_ofInt_neg _ (by omega) (by omega)
      rw [BitVec.toNat_add, hsub]
      have hsp_lt : (s.getReg sp).toNat < 2 ^ 64 := (s.getReg sp).isLt
      omega
    exact ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
  have hoblE : ∀ o ∈ blkLeafEnter.res.st.obl, o.holds s := by
    intro o ho; simp only [blkLeafEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact (hsp_off 8 (by omega) (by omega) (by omega)).2
    · exact (hsp_off 16 (by omega) (by omega) (by omega)).2
    · exact (hsp_off 24 (by omega) (by omega) (by omega)).2
    · exact (hsp_off 32 (by omega) (by omega) (by omega)).2
  have hblkE := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 8)) s 20
    PC_WOTS_LEAF stGp blkLeafEnter.res blkLeafEnter hoblE).1
  rw [stGp_toState_eq s PC_WOTS_LEAF hpc hgp] at hblkE
  set st1 := blkLeafEnter.res.toState s
  have h1_frame : ∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a → st1.getMem a = s.getMem a := by
    intro a ha; unfold OutsideScratchAndBelow at ha
    refine Result.toState_getMem_frame blkLeafEnter.res s a ?_
    intro p hp; simp only [blkLeafEnter.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · intro heq; dsimp only [Addr.eval, E.eval] at heq; have h := congrArg BitVec.toNat heq; rw [sp_add_neg_toNat (s.getReg sp) _ 8 rfl (by omega) (by omega)] at h; omega
    · intro heq; dsimp only [Addr.eval, E.eval] at heq; have h := congrArg BitVec.toNat heq; rw [sp_add_neg_toNat (s.getReg sp) _ 16 rfl (by omega) (by omega)] at h; omega
    · intro heq; dsimp only [Addr.eval, E.eval] at heq; have h := congrArg BitVec.toNat heq; rw [sp_add_neg_toNat (s.getReg sp) _ 24 rfl (by omega) (by omega)] at h; omega
    · intro heq; dsimp only [Addr.eval, E.eval] at heq; have h := congrArg BitVec.toNat heq; rw [sp_add_neg_toNat (s.getReg sp) _ 32 rfl (by omega) (by omega)] at h; omega
  have h1_sk : SkLoaded sk st1 :=
    ⟨(h1_frame 0x20#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.1,
     (h1_frame 0x28#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.1,
     (h1_frame 0x30#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.1,
     (h1_frame 0x38#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.2⟩
  have hspec : (Prod.fst <$> wotsLeafGen layer treeIdx leafIdx sk none) =
      (wotsLeafPairsPure layer treeIdx leafIdx sk WOTS_PAIRS 0 (fun _ => 0#128) >>= fun pks =>
        hashWotsPk layer treeIdx leafIdx pks) := by
    simp only [wotsLeafGen, map_bind, map_pure, bind_pure]
    have hf := wotsLeafPairs_fst_eq_pure layer treeIdx leafIdx sk none WOTS_PAIRS 0 (fun _ => 0#128) (fun _ => 0#128)
    calc
      (wotsLeafPairs layer treeIdx leafIdx sk none WOTS_PAIRS 0 (fun _ => 0#128) (fun _ => 0#128) >>=
          fun p => hashWotsPk layer treeIdx leafIdx p.1)
        = ((Prod.fst <$> wotsLeafPairs layer treeIdx leafIdx sk none WOTS_PAIRS 0 (fun _ => 0#128) (fun _ => 0#128)) >>=
            fun pks => hashWotsPk layer treeIdx leafIdx pks) := by
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]
      _ = _ := by rw [hf]
  rw [hspec, bind_assoc]
  have hfuel : fuel + S_LEAF =
      ((fuel + (blkLeafPkSetup.res.steps + 40 * S_COPY_ITER + blkLeafPkTail.res.steps + 1 +
        blkLeafPkPostHash.res.steps + 1)) + WOTS_PAIRS * S_LEAF_PAIR + 1) + blkLeafEnter.res.steps := by
    unfold S_LEAF S_LEAF_FINISH; ring
  rw [hfuel, map_execute_steps hblkE _ k]
  exact exec_wotsLeafPairs layer treeIdx leafIdx sk hleaf WOTS_PAIRS 0 (fun _ => 0#128) st1 _ _ _
    (by simp) rfl rfl hs10 ha1 rfl rfl h1_sk (fun _ hj => by omega) (fun pks st2 h2_pc h2_regs h2_pk h2_mem => by
      have h2_sp : st2.getReg sp = st1.getReg sp := h2_regs.1
      have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h2_regs.2.1
      have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 leafIdx := h2_regs.2.2.1
      have h2_s10 : st2.getReg s10 = w0Base layer treeIdx := h2_regs.2.2.2.2.2.2.2.2.2.2.1.trans hs10
      have hblkSetup := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 60)) st2 15
        (pcAt (IDX_WOTS_LEAF + 54)) stGp blkLeafPkSetup.res blkLeafPkSetup (by intro _ h; cases h)).1
      rw [stGp_toState_eq st2 (pcAt (IDX_WOTS_LEAF + 54)) h2_pc h2_gp] at hblkSetup
      set st3 := blkLeafPkSetup.res.toState st2
      have h3_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2010 ≤ a.toNat) → st3.getMem a = st2.getMem a := by
        intro a ha
        refine Result.toState_getMem_frame blkLeafPkSetup.res st2 a ?_
        intro p hp; simp only [blkLeafPkSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by decide)
      obtain ⟨st4, hcopy, h4_pc, h4_cs, h4_fr, h4_cp⟩ :=
        steps_wotsLeafCopy 40 0 st3 (by omega) rfl rfl rfl rfl rfl rfl
      have hblkTail := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 76)) st4 20
        (pcAt (IDX_WOTS_LEAF + 66)) stGp blkLeafPkTail.res blkLeafPkTail (by intro _ h; cases h)).1
      rw [stGp_toState_eq st4 (pcAt (IDX_WOTS_LEAF + 66)) h4_pc h4_cs.2.1] at hblkTail
      set st5 := blkLeafPkTail.res.toState st4
      have h5_frame : ∀ a : Word, (a.toNat < 0x2150 ∨ 0x2180 ≤ a.toNat) → st5.getMem a = st4.getMem a := by
        intro a ha
        refine Result.toState_getMem_frame blkLeafPkTail.res st4 a ?_
        intro p hp; simp only [blkLeafPkTail.res, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by decide)
      have hsteps_pre := Steps.trans (Steps.trans hblkSetup hcopy) hblkTail
      have hf_ec : fetch keygenImage st5 = some (.base .ECALL) :=
        fetch_keygen (i := IDX_WOTS_LEAF + 76) rfl rfl
      have ht0_0 : st5.getReg .x5 = 0 := rfl
      have hv : hashArgumentsValid st5 = true := by
        simp only [hashArgumentsValid, show st5.getReg .x10 = 0x2000#64 from rfl,
          show st5.getReg .x11 = 384#64 from rfl, show st5.getReg .x12 = 0x2180#64 from rfl]; decide
      have hq_eq : hashInput st5 = qWotsPk (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) pks := by
        have h10 : (st5.getReg .x10).toNat % 8 = 0 := by rw [show st5.getReg .x10 = 0x2000#64 from rfl]; decide
        rw [hashInput_eq_words st5 5 rfl (by decide) h10]
        have hsrc : st5.getReg .x10 = 0x2000#64 := rfl
        rw [hsrc]
        let ws : List Word :=
          [ hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) 0 0 0 ] ++
          ((List.finRange 20).flatMap fun i => [lo64 (pks i), hi64 (pks i)]) ++
          List.replicate 6 0#64
        have hlen : ws.length = 48 := by simp [ws, List.length_flatMap]
        have hrw : st5.readWords 0x2000#64 48 = ws := by
          rw [← hlen]
          apply readWords_eq_of_getElem st5 ws 0x2000#64
          intro i hi
          have hi48 : i < 48 := by omega
          by_cases h0 : i = 0
          · subst h0
            have hws0 : ws[0]'(by omega) = hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx) := rfl
            rw [hws0]
            rw [show (0x2000#64 + BitVec.ofNat 64 (8 * 0) : Word) = 0x2000#64 by decide,
              h5_frame _ (by decide), h4_fr _ (by decide)]
            change (st2.getReg s10 ||| 5#64) = _; rw [h2_s10]; exact w0Base_or_tag layer treeIdx TAG_WOTSPK
          · by_cases h1 : i = 1
            · subst h1
              have hws1 : ws[1]'(by omega) = hdrW1 (addr16 leafIdx) 0 0 0 := rfl
              rw [hws1]
              rw [show (0x2000#64 + BitVec.ofNat 64 (8 * 1) : Word) = 0x2008#64 by decide,
                h5_frame _ (by decide), h4_fr _ (by decide)]
              change st2.getReg s0 = _; rw [h2_s0]; exact w1_1_eq leafIdx hleaf
            · by_cases hmid : i < 42
              · have hj_lt : i - 2 < 40 := by omega
                have haddr : (0x2000#64 + BitVec.ofNat 64 (8 * i) : Word) =
                    BitVec.ofNat 64 (0x2010 + 8 * (0 + (i - 2))) := by
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                rw [haddr, h5_frame _ (by simp only [BitVec.toNat_ofNat]; omega),
                  h4_cp (i - 2) hj_lt, h3_frame _ (by simp only [BitVec.toNat_ofNat]; omega)]
                have hflat_len : ((List.finRange 20).flatMap fun m => [lo64 (pks m), hi64 (pks m)]).length = 40 := by
                  simp [List.length_flatMap]
                refine Eq.trans ?_ (getElem_append3_mid
                  [hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx), hdrW1 (addr16 leafIdx) 0 0 0]
                  ((List.finRange 20).flatMap fun m => [lo64 (pks m), hi64 (pks m)])
                  (List.replicate 6 0#64) i (by simp; omega) (by simp [hflat_len]; omega) hi).symm
                have hflat_elem : ∀ (N : Nat) (f : Fin N → Bytes 16) (r : Nat) (hr : r < 2 * N)
                    (h : r < ((List.finRange N).flatMap fun m => [lo64 (f m), hi64 (f m)]).length),
                    ((List.finRange N).flatMap fun m => [lo64 (f m), hi64 (f m)])[r]'h =
                      if r % 2 = 0 then lo64 (f ⟨r / 2, by omega⟩) else hi64 (f ⟨r / 2, by omega⟩) := by
                  intro N; induction N with
                  | zero => intro _ r hr; omega
                  | succ N ihN =>
                    intro f r hr h
                    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
                    cases r with
                    | zero => rfl
                    | succ r1 =>
                      cases r1 with
                      | zero => rfl
                      | succ r2 =>
                        have hsub := ihN (fun m => f m.succ) r2 (by omega) (by simp [List.length_flatMap]; omega)
                        have hmod : (r2 + 2) % 2 = r2 % 2 := by omega
                        have hdiv : (r2 + 2) / 2 = r2 / 2 + 1 := by omega
                        simpa only [List.cons_append, List.nil_append, List.getElem_cons_succ, hmod, hdiv, Fin.succ_mk] using hsub
                dsimp only [List.length_cons, List.length_nil]
                rw [hflat_elem 20 pks (i - 2) hj_lt]
                set j : Fin 20 := ⟨(i - 2) / 2, by omega⟩
                have hpkj := h2_pk j j.isLt
                by_cases hev : (i - 2) % 2 = 0
                · simp only [hev, ite_true]
                  have haddr2 : BitVec.ofNat 64 (0x2280 + 8 * (0 + (i - 2))) =
                      BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val) := by
                    congr 1; simp only [j, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
                  rw [haddr2, hpkj.1]
                · simp only [hev, ite_false]
                  have haddr2 : BitVec.ofNat 64 (0x2280 + 8 * (0 + (i - 2))) =
                      BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + 8) := by
                    congr 1; simp only [j, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
                  rw [haddr2, hpkj.2]
              · have hflat_len : ((List.finRange 20).flatMap fun m => [lo64 (pks m), hi64 (pks m)]).length = 40 := by
                  simp [List.length_flatMap]
                have hget_ws : ws[i]'hi = 0#64 := by
                  rw [getElem_append3_right [hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx), hdrW1 (addr16 leafIdx) 0 0 0]
                    ((List.finRange 20).flatMap fun m => [lo64 (pks m), hi64 (pks m)])
                    (List.replicate 6 0#64) i (by simp [hflat_len]; omega) hi, List.getElem_replicate]
                refine Eq.trans ?_ hget_ws.symm
                have hi_cases : i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
                rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hrw]
        exact queryOfWords_qWotsPk (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) pks
      have hfuel_fin :
          fuel + (blkLeafPkSetup.res.steps + 40 * S_COPY_ITER + blkLeafPkTail.res.steps + 1 +
            blkLeafPkPostHash.res.steps + 1) =
          ((fuel + blkLeafPkPostHash.res.steps + 1) + 1) +
            (blkLeafPkSetup.res.steps + 40 * S_COPY_ITER + blkLeafPkTail.res.steps) := by ring
      rw [hfuel_fin, map_execute_steps hsteps_pre, map_execute_hash _ hf_ec ht0_0 hv, hq_eq, blocks_qWotsPk]
      conv_rhs => simp only [hashWotsPk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine bind_congr fun pkAns => ?_
      set st6 := writeHash st5 pkAns
      have hwh := getMem_writeHash_2180 st5 pkAns rfl
      have h6_sp_eq : st6.getReg sp = st1.getReg sp := h4_cs.1.trans h2_sp
      have h6_sp_off : ∀ (m : Nat), m < 32 → m % 8 = 0 →
          let a := st6.getReg sp + BitVec.ofNat 64 m
          a = s.getReg sp + BitVec.ofInt 64 (-((32 - m : Nat) : Int)) ∧ accessValid a 8 = true := by
        intro m hm hm8
        have hsp_eq : st6.getReg sp = s.getReg sp + BitVec.ofInt 64 (-32) := h6_sp_eq
        have ha : st6.getReg sp + BitVec.ofNat 64 m = s.getReg sp + BitVec.ofInt 64 (-((32 - m : Nat) : Int)) := by
          rw [hsp_eq, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofInt 64 (-32) : Word).toNat = 2 ^ 64 - 32 := by decide
          have h2 : (BitVec.ofInt 64 (-((32 - m : Nat) : Int)) : Word).toNat = 2 ^ 64 - (32 - m) := by
            exact toNat_ofInt_neg _ (by omega) (by omega)
          rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [ha]; exact ⟨rfl, (hsp_off (32 - m) (by omega) (by omega) (by omega)).2⟩
      have hoblP : ∀ o ∈ blkLeafPkPostHash.res.st.obl, o.holds st6 := by
        intro o ho; simp only [blkLeafPkPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact (h6_sp_off 24 (by omega) (by omega)).2
        · exact (h6_sp_off 16 (by omega) (by omega)).2
        · exact (h6_sp_off 8 (by omega) (by omega)).2
        · exact (h6_sp_off 0 (by omega) (by omega)).2
      have hblkPost := (pathRun_sound cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 84)) st6 20
        (pcAt (IDX_WOTS_LEAF + 77)) stGp blkLeafPkPostHash.res blkLeafPkPostHash hoblP).1
      rw [stGp_toState_eq st6 (pcAt (IDX_WOTS_LEAF + 77)) rfl rfl] at hblkPost
      set st7 := blkLeafPkPostHash.res.toState st6
      have h6_stack_eq : ∀ (a : Word), 0xF00000 ≤ a.toNat → st6.getMem a = st1.getMem a := by
        intro a ha
        rw [getMem_writeHash_2180_frame st5 pkAns a rfl (by omega),
          h5_frame a (by omega), h4_fr a (by omega), h3_frame a (by omega), h2_mem a (by omega)]
      have h7_ra : st7.getReg ra = s.getReg ra := by
        change st6.getMem (st6.getReg sp) = _
        rw [← BitVec.add_zero (st6.getReg sp), show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
          (h6_sp_off 0 (by omega) (by omega)).1,
          h6_stack_eq _ (by rw [(hsp_off 32 (by omega) (by omega) (by omega)).1]; omega)]
        dsimp only [st1]; rw [Result_toState_getMem]; dsimp only [blkLeafEnter.res, Nat.reduceSub]
        rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 8 rfl (by omega) (by omega)]; omega),
          memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 16 rfl (by omega) (by omega)]; omega),
          memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 24 rfl (by omega) (by omega)]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega)])]
        rfl
      have h7_s0 : st7.getReg s0 = s.getReg s0 := by
        change st6.getMem (st6.getReg sp + 8#64) = _
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, (h6_sp_off 8 (by omega) (by omega)).1,
          h6_stack_eq _ (by rw [(hsp_off 24 (by omega) (by omega) (by omega)).1]; omega)]
        dsimp only [st1]; rw [Result_toState_getMem]; dsimp only [blkLeafEnter.res, Nat.reduceSub]
        rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 24 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 8 rfl (by omega) (by omega)]; omega),
          memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 24 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 16 rfl (by omega) (by omega)]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 24 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 24 rfl (by omega) (by omega)])]
        rfl
      have h7_s1 : st7.getReg s1 = s.getReg s1 := by
        change st6.getMem (st6.getReg sp + 16#64) = _
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, (h6_sp_off 16 (by omega) (by omega)).1,
          h6_stack_eq _ (by rw [(hsp_off 16 (by omega) (by omega) (by omega)).1]; omega)]
        dsimp only [st1]; rw [Result_toState_getMem]; dsimp only [blkLeafEnter.res, Nat.reduceSub]
        rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 16 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 8 rfl (by omega) (by omega)]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 16 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 16 rfl (by omega) (by omega)])]
        rfl
      have h7_s2 : st7.getReg s2 = s.getReg s2 := by
        change st6.getMem (st6.getReg sp + 24#64) = _
        rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, (h6_sp_off 24 (by omega) (by omega)).1,
          h6_stack_eq _ (by rw [(hsp_off 8 (by omega) (by omega) (by omega)).1]; omega)]
        dsimp only [st1]; rw [Result_toState_getMem]; dsimp only [blkLeafEnter.res, Nat.reduceSub]
        rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, sp_add_neg_toNat _ _ 8 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 8 rfl (by omega) (by omega)])]
        rfl
      have h7_sp : st7.getReg sp = s.getReg sp := by
        change st6.getReg sp + 32#64 = _; rw [h6_sp_eq]
        change (s.getReg sp + BitVec.ofInt 64 (-32)) + 32#64 = _; rw [BitVec.add_assoc]; simp
      have h7_a0 : st7.getReg a0 = lo64 (trunc128 pkAns) := by
        change st6.getMem 0x2180#64 = _; rw [lo64_trunc128]; exact hwh.1
      have h7_a1 : st7.getReg a1 = hi64 (trunc128 pkAns) := by
        change st6.getMem 0x2188#64 = _; rw [hi64_trunc128]; exact hwh.2.1
      have hf_ret : fetch keygenImage st7 = some (.base (.JALR zero ra 0#12)) :=
        fetch_keygen (i := IDX_WOTS_LEAF + 84) rfl rfl
      have hret : Steps keygenImage st7 1 1 (st7.setPC (s.getReg ra)) :=
        (step_jalr hf_ret).of_state_eq (by simp only [setReg_zero, h7_ra, mask_even_ra _ hra])
      have hpost := Steps.trans hblkPost hret
      rw [show fuel + blkLeafPkPostHash.res.steps + 1 = fuel + (blkLeafPkPostHash.res.steps + 1) by omega,
        map_execute_steps hpost fuel]
      have h7_cs : CalleeSavedEq s (st7.setPC (s.getReg ra)) :=
        ⟨h7_sp, hgp.symm, h7_s0, h7_s1, h7_s2,
         h4_cs.2.2.2.2.2.1.trans h2_regs.2.2.2.1,
         h4_cs.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_regs.2.2.2.2.2.2.2.2.2.2.1,
         h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2_regs.2.2.2.2.2.2.2.2.2.2.2⟩
      have h7_mem : ∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a →
          (st7.setPC (s.getReg ra)).getMem a = s.getMem a := by
        intro a ha; unfold OutsideScratchAndBelow at ha
        change st6.getMem a = s.getMem a
        rw [getMem_writeHash_2180_frame st5 pkAns a rfl (by omega),
          h5_frame a (by omega), h4_fr a (by omega), h3_frame a (by omega),
          h2_mem a (by omega), h1_frame a ha]
      have hch : (fun r : Execution =>
          k (((((r.charge (blkLeafPkPostHash.res.cycles + 1) 0).charge
            (ORACLE_QUERY_RISCV_CYCLES * 6) 6).charge
            (blkLeafPkSetup.res.cycles + 40 * C_COPY_ITER + blkLeafPkTail.res.cycles) 0).charge
            (WOTS_PAIRS * C_LEAF_PAIR + 1) (WOTS_PAIRS * (1 + 2 * WOTS_MAX_STEP))).charge
            blkLeafEnter.res.cycles 0)) =
          (fun r : Execution => k (r.charge C_LEAF WOTS_LEAF_COMPRESSIONS)) := by
        funext r; simp only [charge_charge]; congr 2
      simpa only [hch] using hcont (trunc128 pkAns) (st7.setPC (s.getReg ra)) rfl h7_a0 h7_a1 h7_cs h7_mem)

/-! ### Level 3: recursive `procXmssTree` exact refinement -/

private theorem memEval_const_ne (s : MachineState) (c : Word) (v : E) (rest : List (Addr × E))
    (a : Word) (hne : a ≠ c) :
    memEval s (({ base := none, off := c }, v) :: rest) a = memEval s rest a := by
  simp only [memEval, Addr.eval]; exact if_neg hne

private theorem memEval_const_eq (s : MachineState) (c : Word) (v : E) (rest : List (Addr × E))
    (a : Word) (heq : a = c) :
    memEval s (({ base := none, off := c }, v) :: rest) a = v.eval s := by
  simp only [memEval, Addr.eval]; exact if_pos heq

private theorem blkXmssPreHash_getMem (s : MachineState) :
    (blkXmssPreHash.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 6#64) ∧
    (blkXmssPreHash.res.toState s).getMem 0x2008#64 = (((s.getReg s1 >>> ((s.getReg s0).toNat % 64)) <<< 16) ||| s.getReg s0) ∧
    (blkXmssPreHash.res.toState s).getMem 0x2010#64 = s.getMem (s.getReg sp + 24#64) ∧
    (blkXmssPreHash.res.toState s).getMem 0x2018#64 = s.getMem (s.getReg sp + 32#64) ∧
    (blkXmssPreHash.res.toState s).getMem 0x2020#64 = s.getReg a0 ∧
    (blkXmssPreHash.res.toState s).getMem 0x2028#64 = s.getReg a1 ∧
    (blkXmssPreHash.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkXmssPreHash.res.toState s).getMem 0x2038#64 = 0#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Result_toState_getMem]; dsimp only [blkXmssPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]
    rfl

private theorem blkXmssEnter_s2_11 (s : MachineState) :
    (blkXmssEnter.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssEnter.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssEnter.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssEnter.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssEnter.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssEnter.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssEnter.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssEnter.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssEnter.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkXmssEnter.res.toState s).getReg s11 = s.getReg s11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkXmssMid_s2_11 (s : MachineState) :
    (blkXmssMid.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssMid.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssMid.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssMid.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssMid.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssMid.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssMid.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssMid.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssMid.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkXmssMid.res.toState s).getReg s11 = s.getReg s11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkXmssPreHash_regs (s : MachineState) :
    (blkXmssPreHash.res.toState s).getReg sp = s.getReg sp ∧
    (blkXmssPreHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkXmssPreHash.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssPreHash.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssPreHash.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssPreHash.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssPreHash.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssPreHash.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssPreHash.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssPreHash.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssPreHash.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkXmssPreHash.res.toState s).getReg s11 = s.getReg s11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkXmssPostHash_regs (s : MachineState) :
    (blkXmssPostHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkXmssPostHash.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssPostHash.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssPostHash.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssPostHash.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssPostHash.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssPostHash.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssPostHash.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssPostHash.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssPostHash.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkXmssPostHash.res.toState s).getReg s11 = s.getReg s11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def S_XMSS_NODE : Nat :=
  1 + blkXmssEnter.res.steps + blkXmssMid.res.steps + blkXmssPreHash.res.steps + 1 +
  blkXmssPostHash.res.steps + 1
def C_XMSS_NODE : Nat :=
  1 + blkXmssEnter.res.cycles + blkXmssMid.res.cycles + blkXmssPreHash.res.cycles +
  ORACLE_QUERY_RISCV_CYCLES + blkXmssPostHash.res.cycles + 1

def S_XMSS : Nat → Nat
  | 0 => 2 + S_LEAF
  | h + 1 => S_XMSS_NODE + 2 * S_XMSS h

def C_XMSS : Nat → Nat
  | 0 => 2 + C_LEAF
  | h + 1 => C_XMSS_NODE + 2 * C_XMSS h

theorem exec_xmssTree {α : Type} (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey) :
    ∀ (h : Nat) (startIdx : Nat) (s : MachineState) (fuel : Nat)
      (k : Execution → α) (cont : Bytes 16 → OracleComp HashSpec α),
      h ≤ 9 →
      startIdx + 2 ^ h ≤ 2 ^ 9 →
      s.pc = PC_XMSS →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s10 = w0Base layer treeIdx →
      s.getReg a0 = BitVec.ofNat 64 h →
      s.getReg a1 = BitVec.ofNat 64 startIdx →
      0xF00000 + 48 * h + 32 ≤ (s.getReg sp).toNat →
      (s.getReg sp).toNat ≤ MEMORY_BYTES →
      (s.getReg sp).toNat % 16 = 0 →
      (s.getReg ra).toNat % 2 = 0 →
      SkLoaded sk s →
      (∀ (root : Bytes 16) (s' : MachineState),
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 root →
        s'.getReg a1 = hi64 root →
        CalleeSavedEq s s' →
        (∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge (C_XMSS h) (xmssTreeCompressions h))) <$>
          Riscv.execute keygenImage fuel s' = cont root) →
      k <$> Riscv.execute keygenImage (fuel + S_XMSS h) s =
        (xmssTreeRoot layer treeIdx sk h startIdx >>= cont)
  | 0, startIdx, s, fuel, k, cont, _, hst, hpc, hgp, hs10, ha0, ha1, hsp_lo, hsp_hi, hsp_al, hra, hsk, hcont => by
    have hf_bne : fetch keygenImage s = some (.base (.BNE a0 zero 8#13)) :=
      fetch_keygen (i := IDX_XMSS) hpc rfl
    have hbne : Steps keygenImage s 1 1 (s.setPC (pcAt (IDX_XMSS + 1))) :=
      (step_bne_not_taken hf_bne (by rw [ha0]; rfl)).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt (IDX_XMSS + 1))
    have hf_j : fetch keygenImage st1 = some (.base (.JAL zero (rel21 (IDX_XMSS + 1) IDX_WOTS_LEAF))) :=
      fetch_keygen (i := IDX_XMSS + 1) rfl rfl
    have hpc_j : pcAt (IDX_XMSS + 1) + signExtend21 (rel21 (IDX_XMSS + 1) IDX_WOTS_LEAF) = PC_WOTS_LEAF := by
      decide
    have hj : Steps keygenImage st1 1 1 (st1.setPC PC_WOTS_LEAF) :=
      (step_jal hf_j).of_state_eq (by simp only [st1, setReg_zero, pc_setPC', setPC_setPC, hpc_j])
    have hpre := Steps.trans hbne hj
    set st2 := st1.setPC PC_WOTS_LEAF
    rw [show fuel + S_XMSS 0 = (fuel + S_LEAF) + 2 by unfold S_XMSS; omega, map_execute_steps hpre _ k]
    exact exec_wotsLeafGen layer treeIdx startIdx sk (by omega) st2 fuel _ cont rfl hgp hs10 ha1
      (by change 0xF00000 + 32 ≤ (s.getReg sp).toNat; omega) hsp_hi hsp_al hra hsk (fun pk s' hpc' ha0' ha1' hcs' hmem' => by
        have hch : (fun r : Execution => k ((r.charge C_LEAF WOTS_LEAF_COMPRESSIONS).charge 2 0)) =
            (fun r : Execution => k (r.charge (C_XMSS 0) (xmssTreeCompressions 0))) := by
          funext r; simp only [charge_charge]; congr 2
        simpa only [hch] using hcont pk s' hpc' ha0' ha1' hcs' hmem')
  | h + 1, startIdx, s, fuel, k, cont, hh, hst, hpc, hgp, hs10, ha0, ha1, hsp_lo, hsp_hi, hsp_al, hra, hsk, hcont => by
    have hsp_off : ∀ (m : Nat), m ≤ 48 → m % 8 = 0 → m > 0 →
        let a := s.getReg sp + BitVec.ofInt 64 (-(m : Int))
        a.toNat = (s.getReg sp).toNat - m ∧ accessValid a 8 = true := by
      intro m hm1 hm8 hm0
      have hnat : (s.getReg sp + BitVec.ofInt 64 (-(m : Int))).toNat = (s.getReg sp).toNat - m := by
        have hsub : (BitVec.ofInt 64 (-(m : Int)) : Word).toNat = 2 ^ 64 - m := by
          exact toNat_ofInt_neg _ (by omega) (by omega)
        rw [BitVec.toNat_add, hsub]
        have hsp_lt : (s.getReg sp).toNat < 2 ^ 64 := (s.getReg sp).isLt
        omega
      exact ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
    have hf_bne : fetch keygenImage s = some (.base (.BNE a0 zero 8#13)) :=
      fetch_keygen (i := IDX_XMSS) hpc rfl
    have hne : s.getReg a0 ≠ 0#64 := by
      rw [ha0]; intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
    have hbne : Steps keygenImage s 1 1 (s.setPC (pcAt (IDX_XMSS + 2))) :=
      (step_bne_taken hf_bne hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt (IDX_XMSS + 2))
    have hoblE : ∀ o ∈ blkXmssEnter.res.st.obl, o.holds st1 := by
      intro o ho; simp only [blkXmssEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact (hsp_off 32 (by omega) (by omega) (by omega)).2
      · exact (hsp_off 40 (by omega) (by omega) (by omega)).2
      · exact (hsp_off 48 (by omega) (by omega) (by omega)).2
    have hblkE := (pathRun_sound cfgNA keygenImage PC_XMSS st1 20
      (pcAt (IDX_XMSS + 2)) stGp blkXmssEnter.res blkXmssEnter hoblE).1
    rw [stGp_toState_eq st1 (pcAt (IDX_XMSS + 2)) rfl hgp] at hblkE
    set st2 := blkXmssEnter.res.toState st1
    have h2_sp_eq : st2.getReg sp = s.getReg sp + BitVec.ofInt 64 (-48) := rfl
    have h2_sp_nat : (st2.getReg sp).toNat = (s.getReg sp).toNat - 48 :=
      (hsp_off 48 (by omega) (by omega) (by omega)).1
    have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 h := by
      change s.getReg a0 + (-1#64) = _; rw [ha0]
      apply BitVec.eq_of_toNat_eq
      have hneg : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega)]; omega
    have h2_frame : ∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a → st2.getMem a = s.getMem a := by
      intro a ha; unfold OutsideScratchAndBelow at ha
      refine Result.toState_getMem_frame blkXmssEnter.res st1 a ?_
      intro p hp; simp only [blkXmssEnter.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · intro heq; dsimp only [Addr.eval, E.eval] at heq; have he := congrArg BitVec.toNat heq; rw [show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat (s.getReg sp) _ 32 rfl (by omega) (by omega)] at he; omega
      · intro heq; dsimp only [Addr.eval, E.eval] at heq; have he := congrArg BitVec.toNat heq; rw [show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat (s.getReg sp) _ 40 rfl (by omega) (by omega)] at he; omega
      · intro heq; dsimp only [Addr.eval, E.eval] at heq; have he := congrArg BitVec.toNat heq; rw [show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat (s.getReg sp) _ 48 rfl (by omega) (by omega)] at he; omega
    have h2_sk : SkLoaded sk st2 :=
      ⟨(h2_frame 0x20#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.1,
       (h2_frame 0x28#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.1,
       (h2_frame 0x30#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.1,
       (h2_frame 0x38#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.2⟩
    have hpre := Steps.trans hbne hblkE
    have hfuel1 : fuel + S_XMSS (h + 1) =
        ((fuel + blkXmssMid.res.steps + S_XMSS h + blkXmssPreHash.res.steps + 1 +
          blkXmssPostHash.res.steps + 1) + S_XMSS h) + (1 + blkXmssEnter.res.steps) := by
      simp only [S_XMSS, S_XMSS_NODE]; ring
    rw [hfuel1, map_execute_steps hpre _ k]
    simp only [xmssTreeRoot, bind_assoc]
    have hpow2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; ring
    exact exec_xmssTree layer treeIdx sk h startIdx st2 _ _ _
      (by omega) (by have := Nat.one_le_two_pow (n := h); rw [hpow2] at hst; omega) rfl rfl hs10 h2_a0 ha1
      (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega)
      (by change (pcAt (IDX_XMSS + 10)).toNat % 2 = 0; decide) h2_sk
      (fun leftRoot st3 h3_pc h3_a0 h3_a1 h3_cs h3_mem => by
        have h3_sp_eq : st3.getReg sp = s.getReg sp + BitVec.ofInt 64 (-48) := h3_cs.1
        have h3_sp_nat : (st3.getReg sp).toNat = (s.getReg sp).toNat - 48 := by rw [h3_cs.1]; exact h2_sp_nat
        have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1
        have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 (h + 1) := h3_cs.2.2.1.trans ha0
        have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 startIdx := h3_cs.2.2.2.1.trans ha1
        have h3_s10 : st3.getReg s10 = w0Base layer treeIdx := h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10
        have h3_sp_off : ∀ (m : Nat), m < 48 → m % 8 = 0 →
            let a := st3.getReg sp + BitVec.ofNat 64 m
            a = s.getReg sp + BitVec.ofInt 64 (-((48 - m : Nat) : Int)) ∧ accessValid a 8 = true := by
          intro m hm hm8
          have ha : st3.getReg sp + BitVec.ofNat 64 m = s.getReg sp + BitVec.ofInt 64 (-((48 - m : Nat) : Int)) := by
            rw [h3_sp_eq, BitVec.add_assoc]
            refine congrArg (s.getReg sp + ·) (BitVec.eq_of_toNat_eq ?_)
            have h1 : (BitVec.ofInt 64 (-48) : Word).toNat = 2 ^ 64 - 48 := by decide
            have h2 : (BitVec.ofInt 64 (-((48 - m : Nat) : Int)) : Word).toNat = 2 ^ 64 - (48 - m) := by
              exact toNat_ofInt_neg _ (by omega) (by omega)
            rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rw [ha]; exact ⟨rfl, (hsp_off (48 - m) (by omega) (by omega) (by omega)).2⟩
        have hoblM : ∀ o ∈ blkXmssMid.res.st.obl, o.holds st3 := by
          intro o ho; simp only [blkXmssMid.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact (h3_sp_off 32 (by omega) (by omega)).2
          · exact (h3_sp_off 24 (by omega) (by omega)).2
        have hblkM := (pathRun_sound cfgNA keygenImage PC_XMSS st3 20
          (pcAt (IDX_XMSS + 10)) stGp blkXmssMid.res blkXmssMid hoblM).1
        rw [stGp_toState_eq st3 (pcAt (IDX_XMSS + 10)) h3_pc h3_gp] at hblkM
        set st4 := blkXmssMid.res.toState st3
        have hfuel2 :
            fuel + blkXmssMid.res.steps + S_XMSS h + blkXmssPreHash.res.steps + 1 + blkXmssPostHash.res.steps + 1 =
            ((fuel + blkXmssPreHash.res.steps + 1 + blkXmssPostHash.res.steps + 1) + S_XMSS h) +
              blkXmssMid.res.steps := by ring
        rw [hfuel2, map_execute_steps hblkM]
        have h4_a0 : st4.getReg a0 = BitVec.ofNat 64 h := by
          change st3.getReg s0 + (-1#64) = _; rw [h3_s0]
          apply BitVec.eq_of_toNat_eq
          have hneg : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
          rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega)]; omega
        have h4_a1 : st4.getReg a1 = BitVec.ofNat 64 (startIdx + 2 ^ h) := by
          have hs0m1 : (st3.getReg s0 + (-1#64) : Word) = BitVec.ofNat 64 h := h4_a0
          have hdef : st4.getReg a1 = st3.getReg s1 + (1#64 <<< ((st3.getReg s0 + (-1#64) : Word).toNat % 64)) := rfl
          rw [hdef, h3_s1, hs0m1, show (BitVec.ofNat 64 h : Word).toNat % 64 = h by simp [Nat.mod_eq_of_lt (show h < 64 by omega)]]
          apply BitVec.eq_of_toNat_eq
          have hsh : (1#64 <<< h : Word).toNat = 2 ^ h := by
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            have h2 : 2 ^ h < 2 ^ 64 := by
              have : 2 ^ h ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
            rw [Nat.one_mul, Nat.mod_eq_of_lt h2]
          rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have h4_frame_mid : ∀ a : Word,
            a ≠ st3.getReg sp + 24#64 → a ≠ st3.getReg sp + 32#64 → st4.getMem a = st3.getMem a := by
          intro a hne1 hne2
          refine Result.toState_getMem_frame blkXmssMid.res st3 a ?_
          intro p hp; simp only [blkXmssMid.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        have h4_sk : SkLoaded sk st4 := by
          have hne : ∀ (a : Word), a.toNat < 0x100 → st4.getMem a = s.getMem a := by
            intro a ha
            have hne24 : a ≠ st3.getReg sp + 24#64 := by
              intro h0; have := congrArg BitVec.toNat h0
              rw [(h3_sp_off 24 (by omega) (by omega)).1, (hsp_off 24 (by omega) (by omega) (by omega)).1] at this; omega
            have hne32 : a ≠ st3.getReg sp + 32#64 := by
              intro h0; have := congrArg BitVec.toNat h0
              rw [(h3_sp_off 32 (by omega) (by omega)).1, (hsp_off 16 (by omega) (by omega) (by omega)).1] at this; omega
            rw [h4_frame_mid a hne24 hne32,
              h3_mem a ⟨Or.inl (by omega), Or.inl (by omega)⟩,
              h2_frame a ⟨Or.inl (by omega), Or.inl (by omega)⟩]
          exact ⟨(hne 0x20#64 (by decide)).trans hsk.1, (hne 0x28#64 (by decide)).trans hsk.2.1,
                 (hne 0x30#64 (by decide)).trans hsk.2.2.1, (hne 0x38#64 (by decide)).trans hsk.2.2.2⟩
        exact exec_xmssTree layer treeIdx sk h (startIdx + 2 ^ h) st4 _ _ _
          (by omega) (by omega) rfl rfl h3_s10 h4_a0 h4_a1
          (by rw [show st4.getReg sp = st3.getReg sp from rfl, h3_sp_nat]; omega)
          (by rw [show st4.getReg sp = st3.getReg sp from rfl, h3_sp_nat]; omega)
          (by rw [show st4.getReg sp = st3.getReg sp from rfl, h3_sp_nat]; omega)
          (by change (pcAt (IDX_XMSS + 17)).toNat % 2 = 0; decide) h4_sk (fun rightRoot st5 h5_pc h5_a0 h5_a1 h5_cs h5_mem => by
            have h5_sp_eq : st5.getReg sp = st3.getReg sp := h5_cs.1
            have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1
            have h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (h + 1) := h5_cs.2.2.1.trans h3_s0
            have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 startIdx := h5_cs.2.2.2.1.trans h3_s1
            have h5_s10 : st5.getReg s10 = w0Base layer treeIdx := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3_s10
            have hoblH : ∀ o ∈ blkXmssPreHash.res.st.obl, o.holds st5 := by
              intro o ho; simp only [blkXmssPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
              · change (st5.getReg sp + 32#64 : Word) ≠ 0x2000#64
                rw [h5_sp_eq, (h3_sp_off 32 (by omega) (by omega)).1]
                intro h0; have := congrArg BitVec.toNat h0; rw [(hsp_off 16 (by omega) (by omega) (by omega)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
              · change (st5.getReg sp + 32#64 : Word) ≠ 0x2008#64
                rw [h5_sp_eq, (h3_sp_off 32 (by omega) (by omega)).1]
                intro h0; have := congrArg BitVec.toNat h0; rw [(hsp_off 16 (by omega) (by omega) (by omega)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
              · change accessValid (st5.getReg sp + 32#64) 8 = true
                rw [h5_sp_eq]; exact (h3_sp_off 32 (by omega) (by omega)).2
              · change (st5.getReg sp + 24#64 : Word) ≠ 0x2000#64
                rw [h5_sp_eq, (h3_sp_off 24 (by omega) (by omega)).1]
                intro h0; have := congrArg BitVec.toNat h0; rw [(hsp_off 24 (by omega) (by omega) (by omega)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
              · change (st5.getReg sp + 24#64 : Word) ≠ 0x2008#64
                rw [h5_sp_eq, (h3_sp_off 24 (by omega) (by omega)).1]
                intro h0; have := congrArg BitVec.toNat h0; rw [(hsp_off 24 (by omega) (by omega) (by omega)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
              · change accessValid (st5.getReg sp + 24#64) 8 = true
                rw [h5_sp_eq]; exact (h3_sp_off 24 (by omega) (by omega)).2
            have hblkPre := (pathRun_sound cfgNA keygenImage (pcAt (IDX_XMSS + 35)) st5 30
              (pcAt (IDX_XMSS + 17)) stGp blkXmssPreHash.res blkXmssPreHash hoblH).1
            rw [stGp_toState_eq st5 (pcAt (IDX_XMSS + 17)) h5_pc h5_gp] at hblkPre
            set st6 := blkXmssPreHash.res.toState st5
            have hf_ec : fetch keygenImage st6 = some (.base .ECALL) :=
              fetch_keygen (i := IDX_XMSS + 35) rfl rfl
            have ht0_0 : st6.getReg .x5 = 0 := rfl
            have hv : hashArgumentsValid st6 = true := by
              simp only [hashArgumentsValid, show st6.getReg .x10 = 0x2000#64 from rfl,
                show st6.getReg .x11 = 64#64 from rfl, show st6.getReg .x12 = 0x2180#64 from rfl]; decide
            have h5_left_lo : st5.getMem (st5.getReg sp + 24#64) = lo64 leftRoot := by
              rw [h5_sp_eq, h5_mem _ (by
                unfold OutsideScratchAndBelow
                have ha24 : (st3.getReg sp + 24#64).toNat = (s.getReg sp).toNat - 24 := by
                  rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, (h3_sp_off 24 (by omega) (by omega)).1]
                  exact (hsp_off 24 (by omega) (by omega) (by omega)).1
                have hs4 : (st4.getReg sp).toNat = (s.getReg sp).toNat - 48 := h3_sp_nat
                exact ⟨Or.inr (by omega), Or.inr (by omega)⟩)]
              dsimp only [st4]; rw [Result_toState_getMem]; dsimp only [blkXmssMid.res]
              rw [memEval_cons_ne _ _ _ _ _ (by
                    dsimp only [Addr.eval, E.eval]
                    rw [show Reg.x2 = sp from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
                      show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
                      (h3_sp_off 24 (by omega) (by omega)).1, (h3_sp_off 32 (by omega) (by omega)).1,
                      (hsp_off 24 (by omega) (by omega) (by omega)).1, (hsp_off 16 (by omega) (by omega) (by omega)).1]; omega),
                memEval_cons_eq _ _ _ _ _ (by rfl)]
              exact h3_a0
            have h5_left_hi : st5.getMem (st5.getReg sp + 32#64) = hi64 leftRoot := by
              rw [h5_sp_eq, h5_mem _ (by
                unfold OutsideScratchAndBelow
                have ha32 : (st3.getReg sp + 32#64).toNat = (s.getReg sp).toNat - 16 := by
                  rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, (h3_sp_off 32 (by omega) (by omega)).1]
                  exact (hsp_off 16 (by omega) (by omega) (by omega)).1
                have hs4 : (st4.getReg sp).toNat = (s.getReg sp).toNat - 48 := h3_sp_nat
                exact ⟨Or.inr (by omega), Or.inr (by omega)⟩)]
              dsimp only [st4]; rw [Result_toState_getMem]; dsimp only [blkXmssMid.res]
              rw [memEval_cons_eq _ _ _ _ _ (by rfl)]
              exact h3_a1
            have hq_eq : hashInput st6 = qXmssNode (layerByte layer) (addr48 treeIdx)
                (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) leftRoot rightRoot := by
              have h10 : (st6.getReg .x10).toNat % 8 = 0 := by rw [show st6.getReg .x10 = 0x2000#64 from rfl]; decide
              rw [hashInput_eq_words st6 0 rfl (by decide) h10]
              have hsrc : st6.getReg .x10 = 0x2000#64 := rfl
              rw [hsrc]
              have hm := blkXmssPreHash_getMem st5
              have hw0v : st6.getMem 0x2000#64 = hdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx) := by
                rw [hm.1, h5_s10]; exact w0Base_or_tag layer treeIdx TAG_XMSS_NODE
              have hw1v : st6.getMem 0x2008#64 = hdrW1 (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) 0 0 := by
                rw [hm.2.1, h5_s1, h5_s0]
                have hst_lt : startIdx < 512 := by
                  have hpos : 0 < 2 ^ (h + 1) := Nat.two_pow_pos (h + 1); omega
                have hdiv_le : startIdx / 2 ^ (h + 1) ≤ startIdx := Nat.div_le_self _ _
                have hsrl : BitVec.ofNat 64 startIdx >>> ((BitVec.ofNat 64 (h + 1) : Word).toNat % 64) =
                    BitVec.ofNat 64 (startIdx / 2 ^ (h + 1)) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
                    Nat.mod_eq_of_lt (show startIdx < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show h + 1 < 64 by omega),
                    Nat.mod_eq_of_lt (show startIdx / 2 ^ (h + 1) < 2 ^ 64 by omega)]
                rw [hsrl]
                exact w1_2_eq (h + 1) (startIdx / 2 ^ (h + 1)) (by omega) (by omega)
              have hrw : st6.readWords 0x2000#64 8 =
                  [ hdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx),
                    hdrW1 (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) 0 0,
                    lo64 leftRoot, hi64 leftRoot, lo64 rightRoot, hi64 rightRoot, 0#64, 0#64 ] := by
                simp only [MachineState.readWords,
                  show (0x2000#64 + 8 : Word) = 0x2008#64 by decide,
                  show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
                  show (0x2010#64 + 8 : Word) = 0x2018#64 by decide,
                  show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
                  show (0x2020#64 + 8 : Word) = 0x2028#64 by decide,
                  show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
                  show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
                rw [hw0v, hw1v, hm.2.2.1, h5_left_lo, hm.2.2.2.1, h5_left_hi,
                  hm.2.2.2.2.1, h5_a0, hm.2.2.2.2.2.1, h5_a1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]
              rw [hrw]
              exact queryOfWords_qXmssNode (layerByte layer) (addr48 treeIdx)
                (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) leftRoot rightRoot
            have hfuel3 :
                fuel + blkXmssPreHash.res.steps + 1 + blkXmssPostHash.res.steps + 1 =
                ((fuel + blkXmssPostHash.res.steps + 1) + 1) + blkXmssPreHash.res.steps := by ring
            rw [hfuel3, map_execute_steps hblkPre, map_execute_hash _ hf_ec ht0_0 hv,
              hq_eq, blocks_qXmssNode, Nat.mul_one]
            conv_rhs => simp only [hashXmssNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            refine bind_congr fun nodeAns => ?_
            set st7 := writeHash st6 nodeAns
            have hwh := getMem_writeHash_2180 st6 nodeAns rfl
            have h7_sp_eq : st7.getReg sp = st3.getReg sp := by rw [show st7 = writeHash st6 nodeAns from rfl, getReg_writeHash, (blkXmssPreHash_regs st5).1, h5_sp_eq]
            have hoblP : ∀ o ∈ blkXmssPostHash.res.st.obl, o.holds st7 := by
              intro o ho; simp only [blkXmssPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl | rfl
              · change accessValid (st7.getReg sp + 16#64) 8 = true
                rw [h7_sp_eq]; exact (h3_sp_off 16 (by omega) (by omega)).2
              · change accessValid (st7.getReg sp + 8#64) 8 = true
                rw [h7_sp_eq]; exact (h3_sp_off 8 (by omega) (by omega)).2
              · change accessValid (st7.getReg sp + 0#64) 8 = true
                rw [h7_sp_eq]; exact (h3_sp_off 0 (by omega) (by omega)).2
            have hblkPost := (pathRun_sound cfgNA keygenImage (pcAt (IDX_XMSS + 42)) st7 20
              (pcAt (IDX_XMSS + 36)) stGp blkXmssPostHash.res blkXmssPostHash hoblP).1
            rw [stGp_toState_eq st7 (pcAt (IDX_XMSS + 36)) (by rw [show st7 = writeHash st6 nodeAns from rfl, pc_writeHash]; rfl) (by rw [show st7 = writeHash st6 nodeAns from rfl, getReg_writeHash]; exact (blkXmssPreHash_regs st5).2.1)] at hblkPost
            set st8 := blkXmssPostHash.res.toState st7
            have h6_frame_out : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → st6.getMem a = st5.getMem a := by
              intro a ha
              refine Result.toState_getMem_frame blkXmssPreHash.res st5 a ?_
              intro p hp; simp only [blkXmssPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              · intro heq; dsimp only [Addr.eval] at heq; subst heq; exact absurd ha (by decide)
            have h7_saved : ∀ (m : Nat), m < 24 → m % 8 = 0 →
                st7.getMem (st7.getReg sp + BitVec.ofNat 64 m) = st2.getMem (st3.getReg sp + BitVec.ofNat 64 m) := by
              intro m hm hm8
              rw [h7_sp_eq]
              have ha_eq := (h3_sp_off m (by omega) hm8).1
              have ha_nat : (st3.getReg sp + BitVec.ofNat 64 m).toNat = (s.getReg sp).toNat - (48 - m) := by
                rw [ha_eq]; exact (hsp_off (48 - m) (by omega) (by omega) (by omega)).1
              have hne24 : st3.getReg sp + BitVec.ofNat 64 m ≠ st3.getReg sp + 24#64 := by
                intro h0; have := congrArg BitVec.toNat h0
                rw [ha_nat, (h3_sp_off 24 (by omega) (by omega)).1, (hsp_off 24 (by omega) (by omega) (by omega)).1] at this; omega
              have hne32 : st3.getReg sp + BitVec.ofNat 64 m ≠ st3.getReg sp + 32#64 := by
                intro h0; have := congrArg BitVec.toNat h0
                rw [ha_nat, (h3_sp_off 32 (by omega) (by omega)).1, (hsp_off 16 (by omega) (by omega) (by omega)).1] at this; omega
              rw [getMem_writeHash_2180_frame st6 nodeAns _ rfl (by omega),
                h6_frame_out _ (by omega),
                h5_mem _ ⟨Or.inr (by omega), Or.inr (by rw [show (st4.getReg sp).toNat = (s.getReg sp).toNat - 48 from h3_sp_nat]; omega)⟩,
                h4_frame_mid _ hne24 hne32,
                h3_mem _ ⟨Or.inr (by omega), Or.inr (by rw [h2_sp_nat]; omega)⟩]
            have h8_ra : st8.getReg ra = s.getReg ra := by
              change st7.getMem (st7.getReg sp) = _
              rw [← BitVec.add_zero (st7.getReg sp), show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
                h7_saved 0 (by omega) (by omega), (h3_sp_off 0 (by omega) (by omega)).1]
              dsimp only [st2]; rw [Result_toState_getMem]; dsimp only [blkXmssEnter.res, Nat.reduceSub]
              rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 48 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega)]; omega),
                memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 48 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 40 rfl (by omega) (by omega)]; omega),
                memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 48 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 48 rfl (by omega) (by omega)])]
              rfl
            have h8_s0 : st8.getReg s0 = s.getReg s0 := by
              change st7.getMem (st7.getReg sp + 8#64) = _
              rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, h7_saved 8 (by omega) (by omega),
                (h3_sp_off 8 (by omega) (by omega)).1]
              dsimp only [st2]; rw [Result_toState_getMem]; dsimp only [blkXmssEnter.res, Nat.reduceSub]
              rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 40 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega)]; omega),
                memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 40 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 40 rfl (by omega) (by omega)])]
              rfl
            have h8_s1 : st8.getReg s1 = s.getReg s1 := by
              change st7.getMem (st7.getReg sp + 16#64) = _
              rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, h7_saved 16 (by omega) (by omega),
                (h3_sp_off 16 (by omega) (by omega)).1]
              dsimp only [st2]; rw [Result_toState_getMem]; dsimp only [blkXmssEnter.res, Nat.reduceSub]
              rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, show st1.getReg sp = s.getReg sp from rfl, sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega), sp_add_neg_toNat _ _ 32 rfl (by omega) (by omega)])]
              rfl
            have h8_sp : st8.getReg sp = s.getReg sp := by
              change st7.getReg sp + 48#64 = _; rw [h7_sp_eq, h3_sp_eq, BitVec.add_assoc]; simp
            have h8_a0 : st8.getReg a0 = lo64 (trunc128 nodeAns) := by
              change st7.getMem 0x2180#64 = _; rw [lo64_trunc128]; exact hwh.1
            have h8_a1 : st8.getReg a1 = hi64 (trunc128 nodeAns) := by
              change st7.getMem 0x2188#64 = _; rw [hi64_trunc128]; exact hwh.2.1
            have hf_ret : fetch keygenImage st8 = some (.base (.JALR zero ra 0#12)) :=
              fetch_keygen (i := IDX_XMSS + 42) rfl rfl
            have hret : Steps keygenImage st8 1 1 (st8.setPC (s.getReg ra)) :=
              (step_jalr hf_ret).of_state_eq (by simp only [setReg_zero, h8_ra, mask_even_ra _ hra])
            have hpost := Steps.trans hblkPost hret
            rw [show fuel + blkXmssPostHash.res.steps + 1 = fuel + (blkXmssPostHash.res.steps + 1) by omega,
              map_execute_steps hpost fuel]
            have h8_cs : CalleeSavedEq s (st8.setPC (s.getReg ra)) := by
              have hp8 := blkXmssPostHash_regs st7
              have hp6 := blkXmssPreHash_regs st5
              have hp4 := blkXmssMid_s2_11 st3
              have hp2 := blkXmssEnter_s2_11 st1
              refine ⟨h8_sp, (hp8.1).trans hgp.symm, h8_s0, h8_s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · exact (hp8.2.1).trans ((getReg_writeHash st6 nodeAns s2).trans ((hp6.2.2.1).trans ((h5_cs.2.2.2.2.1).trans ((hp4.1).trans ((h3_cs.2.2.2.2.1).trans hp2.1)))))
              · exact (hp8.2.2.1).trans ((getReg_writeHash st6 nodeAns s3).trans ((hp6.2.2.2.1).trans ((h5_cs.2.2.2.2.2.1).trans ((hp4.2.1).trans ((h3_cs.2.2.2.2.2.1).trans hp2.2.1)))))
              · exact (hp8.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s4).trans ((hp6.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.1).trans ((hp4.2.2.1).trans ((h3_cs.2.2.2.2.2.2.1).trans hp2.2.2.1)))))
              · exact (hp8.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s5).trans ((hp6.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.1).trans hp2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s6).trans ((hp6.2.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.2.1).trans hp2.2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s7).trans ((hp6.2.2.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.2.2.1).trans hp2.2.2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s8).trans ((hp6.2.2.2.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.2.2.2.1).trans hp2.2.2.2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s9).trans ((hp6.2.2.2.2.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.2.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.2.2.2.2.1).trans hp2.2.2.2.2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.2.2.2.2.1).trans ((getReg_writeHash st6 nodeAns s10).trans ((hp6.2.2.2.2.2.2.2.2.2.2.1).trans ((h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((hp4.2.2.2.2.2.2.2.2.1).trans ((h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hp2.2.2.2.2.2.2.2.2.1)))))
              · exact (hp8.2.2.2.2.2.2.2.2.2.2).trans ((getReg_writeHash st6 nodeAns s11).trans ((hp6.2.2.2.2.2.2.2.2.2.2.2).trans ((h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2).trans ((hp4.2.2.2.2.2.2.2.2.2).trans ((h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hp2.2.2.2.2.2.2.2.2.2)))))
            have h8_mem : ∀ a : Word, OutsideScratchAndBelow (s.getReg sp).toNat a →
                (st8.setPC (s.getReg ra)).getMem a = s.getMem a := by
              intro a ha; unfold OutsideScratchAndBelow at ha
              change st7.getMem a = s.getMem a
              have ha_sub : OutsideScratchAndBelow ((s.getReg sp).toNat - 48) a :=
                ⟨ha.1, ha.2.imp id (by omega)⟩
              have hne24 : a ≠ st3.getReg sp + 24#64 := by
                intro h0; have := congrArg BitVec.toNat h0
                rw [(h3_sp_off 24 (by omega) (by omega)).1, (hsp_off 24 (by omega) (by omega) (by omega)).1] at this; omega
              have hne32 : a ≠ st3.getReg sp + 32#64 := by
                intro h0; have := congrArg BitVec.toNat h0
                rw [(h3_sp_off 32 (by omega) (by omega)).1, (hsp_off 16 (by omega) (by omega) (by omega)).1] at this; omega
              rw [getMem_writeHash_2180_frame st6 nodeAns a rfl (by omega),
                h6_frame_out a (by omega),
                h5_mem a (by rw [show (st4.getReg sp).toNat = (s.getReg sp).toNat - 48 from h3_sp_nat]; exact ha_sub),
                h4_frame_mid a hne24 hne32,
                h3_mem a (by rw [h2_sp_nat]; exact ha_sub), h2_frame a ha]
            have hch : (fun r : Execution =>
                k (((((((r.charge (blkXmssPostHash.res.cycles + 1) 0).charge
                  ORACLE_QUERY_RISCV_CYCLES 1).charge blkXmssPreHash.res.cycles 0).charge
                  (C_XMSS h) (xmssTreeCompressions h)).charge blkXmssMid.res.cycles 0).charge
                  (C_XMSS h) (xmssTreeCompressions h)).charge (1 + blkXmssEnter.res.cycles) 0)) =
                (fun r : Execution => k (r.charge (C_XMSS (h + 1)) (xmssTreeCompressions (h + 1)))) := by
              funext r; simp only [charge_charge]
              exact congrArg k (congr (congrArg r.charge (by simp only [C_XMSS, C_XMSS_NODE]; ring))
                (by simp only [xmssTreeCompressions, Nat.pow_succ]; have h1 : 2 ^ h * 2 * WOTS_LEAF_COMPRESSIONS = 2 * (2 ^ h * WOTS_LEAF_COMPRESSIONS) := (by ring); have h2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow; rw [h1]; omega))
            simpa only [hch] using hcont (trunc128 nodeAns) (st8.setPC (s.getReg ra)) rfl h8_a0 h8_a1 h8_cs h8_mem))

/-! ### Level 4: top-level `keygen_run_eq`, `keygen_refines`, and `keygen_cycles_lt` -/

def S_KEYGEN_TOTAL : Nat := blkEntry.res.steps + S_XMSS 8 + blkExit.res.steps + 1
def C_KEYGEN_TOTAL : Nat := blkEntry.res.cycles + C_XMSS 8 + blkExit.res.cycles + 1

theorem keygen_steps_le_limit : S_KEYGEN_TOTAL ≤ CYCLE_LIMIT := by decide
theorem keygen_cycles_lt_limit : C_KEYGEN_TOTAL < CYCLE_LIMIT := by decide

theorem readBuffer_pk_of_words (s : MachineState) (pk : PublicKey)
    (h0 : s.getMem 0x40#64 = lo64 pk) (h1 : s.getMem 0x48#64 = hi64 pk) :
    readBuffer s ADDR_PUBLICKEY 16 = pk := by
  have hrw := readBuffer_eq_words s 0x40#64 2 (by decide) (by decide)
  change readBuffer s (0x40#64 : Word).toNat (8 * 2) = pk
  rw [hrw]
  apply BitVec.eq_of_toNat_eq
  simp only [MachineState.readWords, show (0x40#64 + 8 : Word) = 0x48#64 by decide,
    h0, h1, wordsToNat, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
  rw [← toNat_bytes16 pk, Nat.mod_eq_of_lt pk.isLt]

theorem getByte_aligned_word (s : MachineState) (wa : Word) (hal : wa.toNat % 8 = 0)
    (pos : Nat) (hpos : pos < 8) :
    s.getByte (wa + BitVec.ofNat 64 pos) = extractByte (s.getMem wa) pos := by
  unfold MachineState.getByte
  have hlt : wa.toNat + pos < 2 ^ 64 := by
    have := wa.isLt; omega
  have hsum : (wa + BitVec.ofNat 64 pos).toNat = wa.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]
  have hal' : alignToDword (wa + BitVec.ofNat 64 pos) = wa := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hsum]; omega
  have hbo : byteOffset (wa + BitVec.ofNat 64 pos) = pos := by
    rw [byteOffset_eq, hsum]; omega
  rw [hal', hbo]

theorem initialState_skLoaded (sub : Submission) (hl : sub.layout = W2_LAYOUT)
    (himg : sub.image .keygen = keygenImage) (sk : SecretKey) :
    SkLoaded sk (initialState sub .keygen sk) := by
  have hbyte : ∀ j : Nat, j < 32 →
      (initialState sub .keygen sk).getByte (BitVec.ofNat 64 (0x20 + j)) = sk.extractLsb' (8 * j) 8 := by
    intro j hj
    unfold initialState inputBuffers
    rw [himg, hl]
    change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) []).writeBytesAsWords
      (BitVec.ofNat 64 0x20) (ShrincsGolf.bytes sk)).setReg .x2 _).getByte _ = _
    rw [getByte_setReg]
    have hlt : j < (ShrincsGolf.bytes sk).length := by simp [ShrincsGolf.bytes, hj]
    have haddr : BitVec.ofNat 64 (0x20 + j) = BitVec.ofNat 64 0x20 + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [haddr, getByte_writeBytesAsWords_in _ _ _ (by decide) (by simp [ShrincsGolf.bytes]) hlt]
    simp [ShrincsGolf.bytes]
  have hword : ∀ m : Nat, m < 4 →
      (initialState sub .keygen sk).getMem (BitVec.ofNat 64 (0x20 + 8 * m)) =
        sk.extractLsb' (64 * m) 64 := by
    intro m hm
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb : i / 8 < 8 := by omega
    have hbit := getByte_aligned_word (initialState sub .keygen sk)
      (BitVec.ofNat 64 (0x20 + 8 * m)) (by simp only [BitVec.toNat_ofNat]; omega) (i / 8) hb
    have haddr : BitVec.ofNat 64 (0x20 + 8 * m) + BitVec.ofNat 64 (i / 8) =
        BitVec.ofNat 64 (0x20 + (8 * m + i / 8)) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [haddr, hbyte (8 * m + i / 8) (by omega)] at hbit
    have hgb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbit
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by omega : 0 < 8), decide_true, Bool.true_and] at hgb
    have hidx : i / 8 * 8 + i % 8 = i := by omega
    have hidx2 : 8 * (8 * m + i / 8) + i % 8 = 64 * m + i := by omega
    rw [hidx, hidx2] at hgb
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    exact hgb.symm
  exact ⟨hword 0 (by omega), hword 1 (by omega), hword 2 (by omega), hword 3 (by omega)⟩

private theorem blkEntry_getMem (s : MachineState) (a : Word) : (blkEntry.res.toState s).getMem a = s.getMem a := rfl

private theorem blkEntry_regs (s : MachineState) :
    (blkEntry.res.toState s).pc = PC_XMSS ∧
    (blkEntry.res.toState s).getReg sp = BitVec.ofNat 64 MEMORY_BYTES ∧
    (blkEntry.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkEntry.res.toState s).getReg s10 = w0Base (4 : Fin 5) 0 ∧
    (blkEntry.res.toState s).getReg a0 = BitVec.ofNat 64 8 ∧
    (blkEntry.res.toState s).getReg a1 = BitVec.ofNat 64 0 ∧
    (blkEntry.res.toState s).getReg ra = pcAt 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkExit_regs (s : MachineState) :
    (blkExit.res.toState s).pc = pcAt 8 ∧
    (blkExit.res.toState s).getReg t0 = 1#64 ∧
    (blkExit.res.toState s).getReg a0 = 0#64 :=
  ⟨rfl, rfl, rfl⟩

private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (r : Reg) : (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction h : bs.length using Nat.strong_induction_on generalizing s base bs with
  | _ n ih =>
    match bs with
    | [] => rw [MachineState.writeBytesAsWords]
    | b :: bs' =>
      rw [MachineState.writeBytesAsWords]
      rw [ih _ (by simp at h ⊢; omega) _ _ _ rfl]
      cases r <;> rfl

private theorem getReg_foldl_writeBytesAsWords (s : MachineState) (l : List (Nat × List (BitVec 8)))
    (r : Reg) : (l.foldl (fun st (o, d) => st.writeBytesAsWords (BitVec.ofNat 64 o) d) s).getReg r =
      s.getReg r := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, getReg_writeBytesAsWords]

theorem keygen_run_eq (sub : Submission) (hl : sub.layout = W2_LAYOUT)
    (himg : sub.image .keygen = keygenImage) (sk : SecretKey) :
    sub.run .keygen sk = (fun pk => ⟨some pk, C_KEYGEN_TOTAL, KEYGEN_COMPRESSIONS⟩) <$> keygenCore sk := by
  unfold Submission.run
  rw [himg]
  set st0 := initialState sub .keygen sk
  have h0_pc : st0.pc = PC_ENTRY := by
    unfold st0 initialState inputBuffers; rw [himg, hl]; simp [PC_ENTRY, Riscv.initialMachine]; rfl
  have h0_sp : st0.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := by
    unfold st0 initialState; rw [himg]; simp only [sp, dataBase_of_data_nil keygenImage rfl]; rfl
  have hblkE := (pathRun_sound cfgNA keygenImage PC_XMSS st0 10 PC_ENTRY stEntryK
    blkEntry.res blkEntry (by intro _ h; cases h)).1
  have h0_a1 : st0.getReg a1 = 0#64 := by
    unfold st0 initialState
    dsimp only
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), getReg_foldl_writeBytesAsWords,
      getReg_writeBytesAsWords]
    rfl
  rw [stEntryK_toState_eq st0 h0_pc h0_sp h0_a1] at hblkE
  set st1 := blkEntry.res.toState st0
  have h1_regs := blkEntry_regs st0
  have h1_sp : st1.getReg sp = BitVec.ofNat 64 MEMORY_BYTES := h1_regs.2.1
  have h0_sk : SkLoaded sk st0 := initialState_skLoaded sub hl himg sk
  have h1_mem : ∀ a : Word, st1.getMem a = st0.getMem a := blkEntry_getMem st0
  have h1_sk : SkLoaded sk st1 :=
    ⟨(h1_mem _).trans h0_sk.1, (h1_mem _).trans h0_sk.2.1,
     (h1_mem _).trans h0_sk.2.2.1, (h1_mem _).trans h0_sk.2.2.2⟩
  have hfuel : CYCLE_LIMIT = ((CYCLE_LIMIT - S_KEYGEN_TOTAL + blkExit.res.steps + 1) + S_XMSS 8) +
      blkEntry.res.steps := by
    have := keygen_steps_le_limit; unfold S_KEYGEN_TOTAL at *; omega
  let post : Execution → RunResult PublicKey := fun exec =>
    ⟨if exec.exit = .success then some (readOutput sub.sizes sub.layout .keygen exec.state) else none,
     exec.cycles, exec.compressions⟩
  dsimp only [Output]
  trans (post <$> Riscv.execute keygenImage CYCLE_LIMIT st0)
  · symm; rw [map_eq_bind_pure_comp]; rfl
  rw [hfuel, map_execute_steps hblkE _ post]
  conv_rhs => rw [map_eq_bind_pure_comp]
  unfold keygenCore
  exact exec_xmssTree (4 : Fin 5) 0 sk 8 0 st1
    (CYCLE_LIMIT - S_KEYGEN_TOTAL + blkExit.res.steps + 1)
    (fun r => post (r.charge blkEntry.res.cycles 0))
    (fun pk => pure (⟨some pk, C_KEYGEN_TOTAL, KEYGEN_COMPRESSIONS⟩ : RunResult PublicKey))
    (by omega) (by decide) h1_regs.1 h1_regs.2.2.1 h1_regs.2.2.2.1 h1_regs.2.2.2.2.1 h1_regs.2.2.2.2.2.1
    (by rw [h1_sp]; decide)
    (by rw [h1_sp]; decide)
    (by rw [h1_sp]; decide)
    (by rw [h1_regs.2.2.2.2.2.2]; decide) h1_sk
    (fun pk st2 h2_pc h2_a0 h2_a1 h2_cs _ => by
      have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h2_cs.2.1.trans h1_regs.2.2.1
      have hblkX := (pathRun_sound cfgNA keygenImage (pcAt 8) st2 10 (pcAt 4) stGp
        blkExit.res blkExit (by intro _ h; cases h)).1
      rw [stGp_toState_eq st2 (pcAt 4) (h2_pc.trans h1_regs.2.2.2.2.2.2) h2_gp] at hblkX
      set st3 := blkExit.res.toState st2
      have h3_regs := blkExit_regs st2
      have hf_halt : fetch keygenImage st3 = some (.base .ECALL) := fetch_keygen (i := 8) h3_regs.1 rfl
      have hfuel_x : CYCLE_LIMIT - S_KEYGEN_TOTAL + blkExit.res.steps + 1 =
          ((CYCLE_LIMIT - S_KEYGEN_TOTAL) + 1) + blkExit.res.steps := by omega
      rw [hfuel_x, map_execute_steps hblkX, execute_halt (CYCLE_LIMIT - S_KEYGEN_TOTAL) hf_halt h3_regs.2.1]
      simp only [map_pure, post, Execution.charge, readOutput, hl, W2_LAYOUT]
      have hpk0 : st3.getMem 0x40#64 = lo64 pk := by
        dsimp only [st3]; rw [Result_toState_getMem]; dsimp only [blkExit.res]
        rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]
        exact h2_a0
      have hpk1 : st3.getMem 0x48#64 = hi64 pk := by
        dsimp only [st3]; rw [Result_toState_getMem]; dsimp only [blkExit.res]
        rw [memEval_const_eq _ _ _ _ _ rfl]
        exact h2_a1
      rw [readBuffer_pk_of_words st3 pk hpk0 hpk1]
      congr 1)

/-- **Wave 2 Keygen refinement theorem (`RefinesKeygen`).** -/
theorem keygen_refines (sub : Submission) (hl : sub.layout = W2_LAYOUT)
    (himg : sub.image .keygen = keygenImage) :
    RefinesKeygen sub := by
  intro sk
  rw [keygen_run_eq sub hl himg sk, Functor.map_map]
  simp only [keygenTrace, projectRun, map_eq_bind_pure_comp, Function.comp_def]; rfl

/-- **Wave 2 Keygen universal termination theorem (`cycles < CYCLE_LIMIT`).** -/
theorem keygen_cycles_lt (sub : Submission) (hl : sub.layout = W2_LAYOUT)
    (himg : sub.image .keygen = keygenImage) (H : Hash) (sk : SecretKey) :
    (evalWithAnswerFn H (sub.run .keygen sk)).cycles < CYCLE_LIMIT := by
  rw [keygen_run_eq sub hl himg sk, evalWithAnswerFn_map]
  exact keygen_cycles_lt_limit

end ShrincsGolfCandidate.W2.Ref.KeygenTop

#print axioms ShrincsGolfCandidate.W2.Ref.KeygenTop.keygen_refines
#print axioms ShrincsGolfCandidate.W2.Ref.KeygenTop.keygen_cycles_lt
