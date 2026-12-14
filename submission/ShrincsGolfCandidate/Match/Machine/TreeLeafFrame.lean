import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

section E1TreeLeafBase

/-! # Lanes T1 and T2: tools (calls, loops over `seqM`, framing, hidden results) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem coef_keep {rs : List (Nat × Nat)} {s t : MachineState} {b : Word} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s b cs)
    (hb : CBuf b) (ho : ∀ rng ∈ rs, b.toNat + 808 ≤ rng.1 ∨ rng.2 ≤ b.toNat) : CoefAt t b cs := by
  have hb' : b.toNat = 0x5c00 ∨ b.toNat = 0x6000 ∨ b.toNat = 0x6400 := by rcases hb with rfl | rfl | rfl <;> decide
  have hl := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun rng hr => ?_).trans h.last⟩
  · refine (h.mem i hi).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr <;> have := ho rng hr <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### Shape of the layers -/

theorem htL_bd {l : Nat} (hl : l < 4) : 21 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 55 ∧ foldA l + 3 = htL l ∧ 2 * foldM l = foldA l + htL l % 21 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem htN_bd {l : Nat} (hl : l < 4) : htN l ≤ 992 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkle_lt (ans : BitVec 256) : (merkleNodeOf ans).toNat < MERKLE_RADIX := inMerkle_merkleNodeOf ans

theorem htChainM_add (l tree lf ch : Nat) : ∀ a b st nd, htChainM l tree lf ch st (a + b) nd =
    htChainM l tree lf ch st a nd >>= fun mid => htChainM l tree lf ch (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem foldChainM_add (l tree lf ch : Nat) (es : List Node) : ∀ a b st nd, Scheme.Fold.foldChainM l tree lf ch es st (a + b) nd =
    Scheme.Fold.foldChainM l tree lf ch es st a nd >>= fun mid => Scheme.Fold.foldChainM l tree lf ch es (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [Scheme.Fold.foldChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [Scheme.Fold.foldChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

/-- `seqM_run` with other costs for the first round. -/
theorem seqM_run_first {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : SimRun image s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    SimRun image s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine VfCommonHelpers.SimRun.bind_flat (m₂ := k * m) h0 (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (seqM_run hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

theorem hiMaskOf_append (a b : List Node) : hiMaskOf (a ++ b) = hiMaskOf a + 2 ^ a.length * hiMaskOf b := by
  induction b using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton b x ih => rw [← List.append_assoc, hiMaskOf_append_singleton, ih, hiMaskOf_append_singleton, List.length_append, pow_add]; ring

/-! ### Hybrid VM combinators (`ColdSteps` and `HybRun`) -/

/-- Discharge `Oblig.allSafe` (valid safe accesses and address disequalities). -/
macro "oblwSafe" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | exact True.intro
    | (refine safeAccessValid_of_nat _ _ (by natw; omega) (by natw; omega) (by unfold SafeWord; first | (left; natw; unfold VM_LO; omega) | (right; natw; unfold VM_HI; omega)))
    | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))

theorem cold_call_step {pc target : Word} (hc : CallAt signImage pc target) (hp : ColdPC pc)
    (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 = pc + 4#64 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hcode, hdec, htarget⟩ := hc
  have hf : fetch signImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hdec]
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, PSteps.step hf hs trivial (hpc ▸ hp) (PSteps.refl _), ?_, ?_, fun r hr => ?_, fun _ => rfl⟩
  · change s.pc + signExtend21 off = target; rw [hpc, htarget]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ (fun h => hr (by simp [h]))]

theorem cold_leafJmp_step {pc target : Word} (hc : LeafJmpAt signImage pc target) (hp : ColdPC pc)
    (s : MachineState) (hpc : s.pc = pc) :
    ColdSteps s 1 1 (s.setPC target) := by
  obtain ⟨w, off, hcode, hdec, htarget⟩ := hc
  have hf : fetch signImage s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hdec]
  have e := ColdSteps.of_j hf (hpc ▸ hp)
  rwa [hpc, htarget] at e

theorem hybPre {g g' : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {P Q : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : HybRun g' ideal m P)
    (hQ : ∀ u a (c0 c' : ExecCost), c0.steps ≤ 25 * k → c0.cycles ≤ 27 * k → c0.blocks = 0 → c0.calls = 0 →
      P u a c' → Q u a (c0.add c')) :
    HybRun g ideal (25 * k + m) Q :=
  (HybRun.steps_then27 hcs hr).conseq le_rfl fun u a c ⟨c0, c', hs, hc, hb, hcl, hp, _, hceq⟩ _ =>
    hceq ▸ hQ u a c0 c' hs hc hb hcl hp

theorem hyb_seqM_run {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → HybRun s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k = n → I i xs s →
      HybRun s (seqM f k i) (k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    obtain rfl : i = n := by omega
    refine (HybRun.ret ([] : List α)).conseq (by simp) ?_
    rintro t _ c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa using hI, ⟨by simp, by simp⟩⟩
  | succ k ih =>
    intro i xs s hi hI
    rw [seqM]
    refine (HybRun.bind_flat (hstep i xs s (by omega) hI) (m₂ := k * m) (fun t a c ⟨h1, h2⟩ _ => ?_)).conseq (by rw [Nat.succ_mul]; omega) (fun _ _ _ h _ => h)
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)⟩

theorem hyb_seqM_run_first {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → HybRun s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B))
    (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : HybRun s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    HybRun s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine HybRun.bind_flat (m₂ := k * m) h0 (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (hyb_seqM_run hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

/-! ### Cold guest proofs for `leaf_pos` and `fold_buf` -/

theorem leafPos_cold (s : MachineState) (hpc : s.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf) (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, ColdSteps s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧ t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret s t [.x5, .x10, .x11] [] := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have hsub : CodeAt signImage SG_PC_leaf_pos lpA := by
    have h := CodeAt.sub codeAt_SG_leaf_pos 0 6 (by decide)
    rwa [show SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 0) = SG_PC_leaf_pos from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc lpASym rfl hsub s hpc (by simp [Result.obligsSafe, lpASym.res, Oblig.allSafe])
  have pc1 : lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64) = SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 6) :=
    bv_reloc_eq SG_PC_leaf_pos _ _ (by simp [lpASym.res, E.eval])
  have st2 := PSteps.of_ret codeAt_SG_leaf_pos 6 rfl
    (lpASym.res.st.toState s (lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64))) pc1 (pc1 ▸ leafPos_cold_all 6 (by decide))
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st1.trans st2, ?_, ?_, rfl, fun r hr => ?_, fun a _ => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]
      simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]
      simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]
      simp only [h, decide_false, Bool.false_eq_true, if_false]; decide
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x5, .x10, .x11]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

private def fbColdBody : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbColdS := symRun {} fbColdBody 0x1000#64 10

theorem foldBuf_cold (s : MachineState) (L : Nat) (hpc : s.pc = SG_PC_fold_buf)
    (h7 : 7 ≤ L) (h22 : L ≤ 22) (h10 : s.getReg .x10 = BitVec.ofNat 64 L) :
    ∃ t, ColdSteps s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt signImage SG_PC_fold_buf fbColdBody := by
    have h := CodeAt.sub codeAt_SG_fold_buf 0 6 (by decide)
    rwa [show SG_PC_fold_buf + BitVec.ofNat 64 (4 * 0) = SG_PC_fold_buf from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc fbColdS rfl hsub s hpc (by simp [Result.obligsSafe, fbColdS.res, Oblig.allSafe])
  set u := fbColdS.res.st.toState s (fbColdS.res.pc.eval s + (SG_PC_fold_buf - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_fold_buf + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbColdS.res, E.eval]; exact bv_reloc_eq SG_PC_fold_buf _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  have st2 := PSteps.of_ret codeAt_SG_fold_buf 6 rfl u hupc (hupc ▸ foldBuf_cold_all 6 (by decide))
  refine ⟨_, PSteps.of_eq (st1.trans st2) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbColdS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbColdS.res, RegFile.get, E.eval, BinOp.eval, h10]
    have e : ((BitVec.ofNat 64 L + 18446744073709551613#64 : Word)).toNat % 64 = L - 3 := by
      interval_cases L <;> decide
    rw [e]
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafBase

section E1TreeLeafBlocks

/-! # Lane T1: straight-line cold guest blocks of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- Registers that `ht_leaf` keeps during its loop. `F` is its stack frame. -/
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

theorem LeafRegs.keep {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved callerClob s t) : LeafRegs t F l tree lf sv cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9, (hr _ (by decide)).trans h.r18,
    (hr _ (by decide)).trans h.r19, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
    (hr _ (by decide)).trans h.r27⟩

def lfArg : List (BitVec 32) := (CODE_ht_leaf.drop 26).take 7
shrincs_block lfArgSym := symRun {} lfArg 0x1000#64 30
shrincs_block lfNextSym := symRun {} (leafC4.take 10) 0x1000#64 30

section
variable {F l tree lf sv : Nat} {cb : Word} {c : Nat}

/-- Argument of `poly_at`. -/
theorem lfA_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, ColdSteps s 7 13 t ∧ t.pc = SG_PC_ht_leaf + 0x84#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 12) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_cold_reloc lfArgSym rfl sg_leaf_s0_arg s hpc (by simp [Result.obligsSafe, lfArgSym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfArgSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfArgSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : rv64_remu (BitVec.ofNat 64 lf) 12#64 = BitVec.ofNat 64 (lf % 12) :=
    VfCommonHelpers.rv64_remu_ofNat lf 12 (by omega) (by decide) (by decide)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

/-- Chain address, and the branch on `sv`. -/
theorem lfB_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x88#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧ RegsPreserved [.x5, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  refine ⟨_, symRun_cold_reloc lfBSym rfl (piece (off' := 0x88#64) sg_leaf_s1 0 6 (by decide) rfl) s hpc (by simp [Result.obligsSafe, lfBSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [SymState.toState_pc, lfBSym.res, E.eval, CmpOp.eval, h.r19]
    by_cases h0 : sv = 0
    · subst h0; exact bv_reloc_off _ _ _ _ rfl
    · have : (BitVec.ofNat 64 sv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      simp only [this, h0, if_false, Bool.false_eq_true]
      exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, lfBSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
    exact packHdr0_fHt l lf c (by omega) hlf (by omega)

/-- Arguments of the first part of an opened chain. -/
theorem lfC_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = SG_PC_ht_leaf + 0xd0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(F + 104, F + 128)] s t ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧ t.getReg .x17 = 0#64 ∧ t.getMem (BitVec.ofNat 64 (F + 104)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 d ∧ t.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (BitVec.ofNat 64 c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  refine ⟨_, symRun_cold_reloc lfCSym rfl (piece (off' := 0xa0#64) sg_leaf_s1 6 12 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfCSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, h.r9, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27]
    unfold MEMORY_BYTES at hFhi
    oblwSafe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    unfold MEMORY_BYTES at hFhi
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.r2] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, h.r27, hs, e1, hdig, e2]
  all_goals
    simp only [SymState.toState_getMem, lfCSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r2, h.r21, h.r27, hs, e1, hdig, e2]
    memw

/-- Save the opened value, then the arguments of the rest of the chain. -/
theorem lfD_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0xd4#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf + 0xfc#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = s.getMem (BitVec.ofNat 64 (F + 104)) ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (F + 120)) ∧ t.getReg .x16 = s.getMem (BitVec.ofNat 64 (F + 112)) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  refine ⟨_, symRun_cold_reloc lfDSym rfl sg_leaf_s2 s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfDSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfDSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, h.r19, hs, e1]
    unfold MEMORY_BYTES at hFhi
    oblwSafe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfDSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> natw at ha' <;> omega
  all_goals simp only [SymState.toState_getReg, SymState.toState_getMem, lfDSym.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval, h.r2,
    h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
  all_goals memw

theorem lfE_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x100#64) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_ht_leaf + 0x118#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_cold_reloc lfESym rfl (piece (off' := 0x100#64) sg_leaf_s3 0 1 (by decide) rfl) s hpc (by simp [Result.obligsSafe, lfESym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Arguments of a whole chain. -/
theorem lfG_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_cold_reloc lfGSym rfl (piece (off' := 0x104#64) sg_leaf_s3 1 4 (by decide) rfl) s hpc (by simp [Result.obligsSafe, lfGSym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r9, rfl, h.r21, rfl⟩

/-- Store the end of a chain, next round. -/
theorem lfH_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x118#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf + (if c + 1 < htL l then 0x68#64 else 0x140#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (BitVec.ofNat 64 c <<< 4 + 5648#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 c <<< 4 + 5656#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, symRun_cold_reloc lfNextSym rfl (piece (off' := 0x118#64) sg_leaf_s4 0 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfNextSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    oblwSafe
  · simp only [SymState.toState_pc, lfNextSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
      rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfNextSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r27).trans e4
  · simp only [SymState.toState_getReg, lfNextSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
  all_goals
    simp only [SymState.toState_getMem, lfNextSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafBlocks

section E1TreeLeafFrame

/-! # Lane T1: entry, leaf hash and exit of `ht_leaf` (straight-line guest VM code) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def lfInit : List (BitVec 32) := CODE_ht_leaf.take 22
shrincs_block lfInitSym := symRun {} lfInit 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 13
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

private theorem zeroLoop_leaf_cold (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ VM_LO) :
    ∀ (cnt cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = SG_PC_ht_leaf + 0x58#64 → s.getReg .x5 = BitVec.ofNat 64 cur → s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState,
        ColdSteps s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = SG_PC_ht_leaf + 0x64#64 ∧ RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  intro cnt; induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero]
      exact safeAccessValid_of_align8 hcur8 (by unfold MEMORY_BYTES; omega) (Or.inl (by omega))
    have hst := symRun_cold_reloc zeroLoopSym (by decide) sg_leaf_s0_zero s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + ((SG_PC_ht_leaf + 0x58#64) - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show cur + 8 = hi by omega]
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by simp [BitVec.ult]
    refine ⟨u, hst, ?_, SymState.regsPreserved rfl s _, fun j hj1 hj2 hj8 => ?_, fun a ha => ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      decide
    · obtain rfl : j = cur := by omega
      simp only [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero, ↓reduceIte]
    · simp only [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero]
      rw [if_neg]; rintro rfl; have := ha _ (List.mem_cons_self ..); rw [bv_ofNat_toNat_of_lt (by omega)] at this; dsimp only at this; omega
  | succ cnt ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero]
      exact safeAccessValid_of_align8 hcur8 (by unfold MEMORY_BYTES; omega) (Or.inl (by omega))
    have hst := symRun_cold_reloc zeroLoopSym (by decide) sg_leaf_s0_zero s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + ((SG_PC_ht_leaf + 0x58#64) - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
    have hupc : u.pc = SG_PC_ht_leaf + 0x58#64 := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultT, ↓reduceIte]
      decide
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (cur + 8) := by simp only [hu, SymState.toState_getReg, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8]
    have hu6 : u.getReg .x6 = BitVec.ofNat 64 hi := (SymState.regsPreserved (clob := [.x5]) rfl s _ .x6 (by decide)).trans hx6
    have hu_cur : u.getMem (BitVec.ofNat 64 cur) = 0#64 := by simp only [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero, ↓reduceIte]
    have hu_ne : ∀ a, a ≠ BitVec.ofNat 64 cur → u.getMem a = s.getMem a := fun a hne => by
      simp only [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero, if_neg hne]
    obtain ⟨t, hst2, htpc, htr, htz, htm⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hupc hu5 hu6
    refine ⟨t, PSteps.of_eq (hst.trans hst2) (by simp only [zeroLoopSym.res]; omega) (by simp only [zeroLoopSym.res]; omega), htpc,
      (SymState.regsPreserved (clob := [.x5]) rfl s _).trans htr (fun _ h => h) (fun _ h => h),
      fun j hj1 hj2 hj8 => ?_, fun a ha => ?_⟩
    · by_cases hjc : j = cur
      · subst hjc
        rw [htm _ (fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; dsimp only; omega), hu_cur]
      · exact htz j (by omega) hj2 hj8
    · have ha0 := ha _ (List.mem_cons_self ..); dsimp only at ha0
      rw [htm a (fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega),
          hu_ne a (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha0; omega)]

section
variable {F l tree lf sv : Nat} {cb : Word}

theorem lfP_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, ColdSteps s 167 167 t ∧ t.pc = SG_PC_ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_cold_reloc lfInitSym rfl sg_leaf_s0_init s hpc (by
    simp only [Result.obligsSafe, lfInitSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblwSafe)
  generalize hq : lfInitSym.res.pc.eval s + (SG_PC_ht_leaf - 0x1000#64) = q at st1
  have p1 : q = SG_PC_ht_leaf + 0x58#64 := hq.symm.trans (bv_reloc_eq _ _ _ (by simp [lfInitSym.res, E.eval]))
  have r1 : RegsPreserved leafAll s (lfInitSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(F, F + 104)] s (lfInitSym.res.st.toState s q) := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;> natw at ha' <;> omega
  have v1 : (lfInitSym.res.st.toState s q).getReg .x2 = BitVec.ofNat 64 F := by
    simp only [SymState.toState_getReg, lfInitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  have sv1 : Saved leafSave F s (lfInitSym.res.st.toState s q) := by
    simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, lfInitSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  have w1 : (lfInitSym.res.st.toState s q).getReg .x8 = s.getReg .x10 ∧ (lfInitSym.res.st.toState s q).getReg .x9 = s.getReg .x11 ∧
      (lfInitSym.res.st.toState s q).getReg .x18 = s.getReg .x12 ∧ (lfInitSym.res.st.toState s q).getReg .x19 = s.getReg .x13 ∧
      (lfInitSym.res.st.toState s q).getReg .x20 = s.getReg .x14 ∧ (lfInitSym.res.st.toState s q).getReg .x21 = s.getReg .x15 ∧
      (lfInitSym.res.st.toState s q).getReg .x22 = s.getReg .x16 ∧ (lfInitSym.res.st.toState s q).getReg .x24 = 0#64 ∧
      (lfInitSym.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfInitSym.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (lfInitSym.res.st.toState s q).pc = SG_PC_ht_leaf + 0x58#64 := p1
  have st1' : ColdSteps s 22 22 (lfInitSym.res.st.toState s q) := st1
  clear st1 hq
  generalize lfInitSym.res.st.toState s q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_leaf_cold 0x1600 0x1780 (by decide) (by decide) (by decide) (by unfold VM_LO; decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_cold_reloc lfZSym rfl sg_leaf_s0_z t2 pc2 (by simp [Result.obligsSafe, lfZSym.res, Oblig.allSafe])
  generalize hq : lfZSym.res.pc.eval t2 + (SG_PC_ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))).trans
      (r2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)))
  refine ⟨_, PSteps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]),
    hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)),
      m1 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))]

/-- Exit (`CODE_SG_ht_leaf[97..108]`, 12 straight-line cold steps). -/
theorem lfX_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  have st1 := symRun_cold_reloc lfXSym rfl (piece (off' := 0x184#64) sg_leaf_s5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligsSafe, lfXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hsp]
    oblwSafe)
  have pc1 := bv_reloc_off SG_PC_ht_leaf 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have hpc_ret : (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (SG_PC_ht_leaf + 0x184#64 - 0x1000#64))).pc =
      (SG_PC_ht_leaf + 0x184#64) + BitVec.ofNat 64 (4 * 11) := by
    rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl
  have st2 := PSteps.of_ret (P := ColdPC) sg_leaf_s5 11 rfl
    (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (SG_PC_ht_leaf + 0x184#64 - 0x1000#64)))
    hpc_ret (by rw [hpc_ret]; exact htLeaf_cold_all 108 (by decide))
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- `fold_buf`, then the header of the leaf hash (22 cold steps). -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, ColdSteps s 22 22 t ∧ t.pc = SG_PC_ht_leaf + 0x17c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_cold_reloc lfNSym rfl (piece (off' := 0x140#64) sg_leaf_s4 10 1 (by decide) rfl) s hpc (by simp [Result.obligsSafe, lfNSym.res, Oblig.allSafe])
  have p1 : lfNSym.res.pc.eval s + (SG_PC_ht_leaf + 0x140#64 - 0x1000#64) = SG_PC_ht_leaf + 0x144#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (SG_PC_ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (SG_PC_ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (SG_PC_ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (SG_PC_ht_leaf + 0x144#64)).pc = SG_PC_ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (SG_PC_ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := cold_call_step sg_leaf_c5 (htLeaf_cold_all 81 (by decide)) s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := foldBuf_cold s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  have p3' : s3.pc = SG_PC_ht_leaf + 0x148#64 := by rw [p3, ra2]; decide
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_cold_reloc lfRSym rfl (piece (off' := 0x148#64) sg_leaf_s6 0 13 (by decide) rfl) s3 p3' (by
    simp only [Result.obligsSafe, lfRSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblwSafe)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]),
    R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafFrame
