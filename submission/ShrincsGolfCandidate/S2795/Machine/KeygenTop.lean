import ShrincsGolfCandidate.S2795.Machine.KTree
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Lane K: the keygen program -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

namespace KeygenTopP

open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.RepSpecs

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 20)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho

shrincs_block k0 := symRun {} ((CODE_kg_start.drop 0).take 1) (PK 0) 40
shrincs_block k1 := symRun {} ((CODE_kg_start.drop 1).take 12) (PK 1) 40
shrincs_block k13 := symRun ⟨true⟩ ((CODE_kg_start.drop 13).take 7) (PK 13) 40

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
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

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (sk : SecretKey) : SimRun keygenImage (initialState submission .keygen sk) (keygenIdeal sk) 62000047 (fun t pk c =>
    fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧ c.cycles < 2 ^ 30) := by
  obtain ⟨h1, h2, h3⟩ := keygen_init sk
  set s := initialState submission .keygen sk
  have hs := blk k0 (by decide) s h1 trivial
  set u := k0.res.toState s
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP := h2
  have u1 : u.getReg .x1 = PK 1 := rfl
  have hT := kgTree_spec u rfl (skSeedOf sk) h3 u2
  have hB : SimRun keygenImage u (keygenIdeal sk) (62000000 + 40) (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧ c.cycles < 2 ^ 29) := by
    unfold keygenIdeal
    refine SimRun.bind_flat hT ?_
    rintro t ⟨lv, ch⟩ c ⟨t1, t23, hH, hc⟩ _
    have hl : (lv.getD 8 []).length = 2 := hH.len 8 (by decide) (by decide)
    have n0 : NodeAt t 0x50040#64 (topPair lv 3).1 := hH.mem 8 (by decide) 0 (by rw [hl]; decide)
    have n1 : NodeAt t 0x50060#64 (topPair lv 3).2 := hH.mem 8 (by decide) 1 (by rw [hl]; decide)
    have hs' := blk k1 (by decide) t (rpc 1 t1 u1 (by decide)) (by
      simp only [Result.obligs, k1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t23]; decide)
    set v := k1.res.toState t
    have e12 : v.getReg .x12 = t.getMem (0x50040#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    have e13 : v.getReg .x13 = t.getMem (0x50048#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    have e14 : v.getReg .x14 = t.getMem (0x50050#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    have e15 : v.getReg .x15 = t.getMem (0x50060#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    have e16 : v.getReg .x16 = t.getMem (0x50068#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    have e17 : v.getReg .x17 = t.getMem (0x50070#64) := by
      show t.getMem (t.getReg .x23 + _) = _; rw [t23]; rfl
    simp only [htNodeHashM_root]
    have hM := hashMergeM_spec_buf codeAt_KG_hash_merge_m v rfl KIND_H_HT 3 0 0 8 (topPair lv 3).1 (topPair lv 3).2
      (show v.getReg .x10 = packHdr0 0 KIND_H_HT 3 0 8 0 0 by rw [show packHdr0 0 KIND_H_HT 3 0 8 0 0 = 0x80003200#64 by decide]; rfl) rfl
      (e12.trans n0.1) (e13.trans n0.2.1) (e14.trans n0.2.2) (e15.trans n1.1) (e16.trans n1.2.1) (e17.trans n1.2.2)
    refine ((SimRun.steps_then hs' (SimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) (Q := fun t pk c =>
      (fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk) ∧
        c.cycles ≤ 200) ?_)).conseq (by decide) ?_)
    · rintro w ans c' ⟨w1, w2, w3, -, -, -, -, -, w12, -, -, rfl⟩ _
      have hb := blk k13 (by decide) w (rpc 13 w1 rfl (by decide)) (by
        simp only [Result.obligs, k13.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w12]; decide)
      refine (SimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
      rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨?_, rfl, rfl, read_pk _ ans ?_ ?_⟩, ?_⟩
      · rw [CodeAt.fetch_at codeAt_KG_kg_start 19 _ rfl (k13.res.toState w) rfl, decode_ecall]
      · rw [← w2, ← w12]; rfl
      · rw [← w3, ← w12]; rfl
      · simp only [ExecCost.add, k13.res]; decide
    · rintro x pk c' ⟨c'', ⟨⟨a1, a2, a3, a4⟩, a5⟩, -, rfl⟩ _
      refine ⟨a1, a2, a3, a4, ?_⟩
      have := hc.1; have := hc.2
      have hk : k1.res.cycles = 12 := rfl
      simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *
      omega
  refine (SimRun.steps_then hs hB).conseq (by decide) ?_
  rintro x pk c' ⟨c'', ⟨a1, a2, a3, a4, a5⟩, -, rfl⟩ _
  have hk : k0.res.cycles = 1 := rfl
  refine ⟨a1, a2, a3, a4, ?_⟩
  simp only [ExecCost.add]; omega

end KeygenTopP

/-- At most 60,000,400 cycles besides 395,185 compressions. -/
theorem keygen_sim (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk)) (keygenIdeal sk) :=
  (KeygenTopP.all_run sk).halt (by decide) fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · simp only [CYCLE_LIMIT]; omega

end ShrincsGolfCandidate.S2795.Machine.Specs
