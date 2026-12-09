import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.TopP

/-! # The keygen program computes `keygenIdealS searchP`, if `ht_tree` is correct (`HtTreeSpec3`) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := KG_PC_kg_start + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 23)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho
/-- The end of the program sits in the 12 words between `ms_read` and `hout_nodem`. -/
abbrev TK (k : Nat) : Word := KG_PC_kg_tail + BitVec.ofNat 64 (4 * k)
theorem tblk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_tail.drop k).take len) (TK k) fuel = some r) (h : k + len ≤ 12)
    (s : MachineState) (hpc : s.pc = TK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_tail k len h) s hpc ho
shrincs_block k0 := symRun {} ((CODE_kg_start.drop 0).take 8) (PK 0) 40
shrincs_block k8 := symRun {} ((CODE_kg_start.drop 8).take 2) (PK 8) 40
shrincs_block k10 := symRun ⟨true⟩ ((CODE_kg_start.drop 10).take 6) (PK 10) 40
shrincs_block k16 := symRun {} ((CODE_kg_start.drop 16).take 7) (PK 16) 40
shrincs_block t0 := symRun {} ((CODE_kg_tail.drop 0).take 5) (TK 0) 40
shrincs_block t5 := symRun ⟨true⟩ ((CODE_kg_tail.drop 5).take 7) (TK 5) 40

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]
theorem rpcT {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = TK k) (d : TK k &&& ~~~1#64 = TK k) : t.pc = TK k := by
  rw [h, hx, d]

/-- The public key in two words. -/
theorem read_pk (t : MachineState) (ans : BitVec 256) (h0 : t.getMem 32#64 = ans.extractLsb' 0 64) (h1 : t.getMem 40#64 = ans.extractLsb' 64 64) :
    readBuffer t 32 16 = pkRootOf ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = ans.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb', pkRootOf, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

/-- The two children of the root, or zeros after a failed search. -/
theorem top_run (t : MachineState) (hpc : t.pc = PK 8) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    ∃ u n, n ≤ 8 ∧ Steps keygenImage t n n u ∧ u.pc = PK 16 ∧ u.getReg .x5 = 0x50000#64 ∧ NodeAt u 0x50040#64 ((top.map nodesOf).getD (0, 0)).1 ∧
      NodeAt u 0x50060#64 ((top.map nodesOf).getD (0, 0)).2 := by
  have s1 := blk k8 (by decide) t hpc trivial
  cases top with
  | none =>
    have p1 : (k8.res.toState t).pc = PK 10 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h]; rfl
    have x1 : (k8.res.toState t).getReg .x5 = 0x50000#64 := rfl
    have s2 := blk k10 (by decide) (k8.res.toState t) p1 (by
      simp only [Result.obligs, k10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x1]; decide)
    refine ⟨_, 8, le_rfl, s1.trans s2, rfl, x1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Result.toState, SymState.toState_getMem, k10.res, memEval, Addr.eval, E.eval, x1] <;> rfl
  | some p =>
    have p1 : (k8.res.toState t).pc = PK 16 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h.1]; rfl
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      cases x with
      | low _ _ => exact hx.1
      | up _ _ _ => exact hx.1
    exact ⟨_, 2, by decide, s1, p1, rfl, v _ _ h.2.left, v _ _ h.2.right⟩

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2010

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (HT : HtTreeSpec3 keygenImage KG_PC_ht_tree) (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2200) (trBl 3 + 1)) := by
  -- [zK] the start-up decoder `kg_rodec`, then `kg_start` as before
  obtain ⟨s, hs0, h1, h2, h3, h4, h5⟩ := keygen_start sk
  have hs := hs0.trans (blk k0 (by decide) s h1 trivial)
  set u := k0.res.toState s
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP69 := h2
  have u15 : u.getReg .x15 = BitVec.ofNat 64 KG_SP69 := h2
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (KG_SP69 + 128) := (congrArg (· + 128#64) h2).trans (by decide)
  have hT := HT u (skSeedOf sk) 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 KG_SP69) (BitVec.ofNat 64 (KG_SP69 + 128)) rfl rfl
    (by decide) (.inl rfl) h4 (by decide) (by rw [u2]) (by decide) h5 (by decide) (by rw [u2]; decide) (by decide) h3 (by simp) (by simp) (fun c => by simp [htW])
    (by unfold StackMS; rw [u2]; decide) rfl rfl rfl rfl rfl u15 u16
  unfold keygenIdealS
  refine S2795.Machine.TreeT.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 50) hs ?_ (by unfold KG_STEPS; simp only [k0.res]; omega)
  refine SimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨⟨t1, -, -⟩, hc, -, -, htop⟩ _
  obtain ⟨t', n, hn, st, p', x5, n0, n1⟩ := top_run t (rpc 8 t1 rfl (by decide)) top htop
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 ⊢
  have hs' := blk k16 (by decide) t' p' (by
    simp only [Result.obligs, k16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5]; decide)
  have rd : ∀ o : Word, t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x50000#64 + o) := fun o => by rw [x5]
  set v := k16.res.toState t'
  have ht := tblk t0 (by decide) v rfl trivial
  set v2 := t0.res.toState v
  have hM := hashMergeM_spec_buf codeAt_KG_hash_merge_m v2 rfl KIND_H_HT 3 0 0 8 p.1 p.2
    (show (0x80003200#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    ((rd _).trans n0.1) ((rd _).trans n0.2.1) ((rd _).trans n0.2.2) ((rd _).trans n1.1) ((rd _).trans n1.2.1) ((rd _).trans n1.2.2)
  refine S2795.Machine.TreeT.steps_run (m := 26) ((st.trans hs').trans ht) (SimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) ?_)
    (by simp only [k16.res, t0.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, -, -, -, -, -, w12, -, -, rfl⟩ _
  have hb := tblk t5 (by decide) w (rpcT 5 w1 rfl (by decide)) (by
    simp only [Result.obligs, t5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w12]; decide)
  refine (SimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
  rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
  refine ⟨?_, rfl, rfl, read_pk _ ans ?_ ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_KG_kg_tail 11 _ rfl (t5.res.toState w) rfl, decode_ecall]
  · rw [← w2, ← w12]; rfl
  · rw [← w3, ← w12]; rfl
  · obtain ⟨c1, c2⟩ := hc
    simp only [Cost, ExecCost.add, k0.res, k16.res, t0.res, t5.res, ORACLE_QUERY_RISCV_CYCLES] at c1 c2 ⊢
    constructor <;> omega

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2200) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (HT : HtTreeSpec3 keygenImage KG_PC_ht_tree) (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run HT sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      change c.cycles + 1 < CYCLE_LIMIT
      have key : ∀ cy bl B K O L : Nat, cy ≤ O * bl + K → O * B + K + 1000 < L → O * bl ≤ O * B → cy + 1 < L := by
        intros; omega
      exact key c.cycles c.blocks (trBl 3 + 1) (trCyc 3 + msCyc 3 + 2200) ORACLE_QUERY_RISCV_CYCLES CYCLE_LIMIT h5.1 hl hb

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of (HT : HtTreeSpec3 keygenImage KG_PC_ht_tree) : ProgOkP layout69 images69 .keygen := by
  intro h sk
  have ho := eval_run_output submission69 .keygen sk h
  have hb := eval_run_compressions submission69 .keygen sk h
  have hy := eval_run_cycles submission69 .keygen sk h
  have hc := hashCalls_run submission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (keygen_sim HT sk).eval h
  refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((keygen_sim HT sk).hashCalls_eq h)).trans (Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end

end ShrincsGolfCandidate.S2769.Machine
