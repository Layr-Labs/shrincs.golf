import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.TopP

/-! # The keygen program computes `keygenIdealS searchP`, if `ht_tree` is correct (`HtTreeSpecK`) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
abbrev PE (k : Nat) : Word := 0x1b6c#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 21)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho
theorem blkE {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_end.drop k).take len) (PE k) fuel = some r) (h : k + len ≤ 12)
    (s : MachineState) (hpc : s.pc = PE k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_end k len h) s hpc ho
/-- Word `k` of `CODE_KG_ms_search`: words 0 to 5 and 339 to 346 are pieces of this program. -/
abbrev PS (k : Nat) : Word := KG_PC_ms_search + BitVec.ofNat 64 (4 * k)
theorem blkS {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_KG_ms_search.drop k).take len) (PS k) fuel = some r) (h : k + len ≤ 347)
    (s : MachineState) (hpc : s.pc = PS k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_ms_search k len h) s hpc ho
shrincs_block k0 := symRun {} ((CODE_kg_start.drop 17).take 4) (PK 17) 40
shrincs_block kP := symRun {} ((CODE_KG_ms_search.drop 0).take 3) (PS 0) 40
shrincs_block kl := symRun {} ((CODE_KG_ms_search.drop 339).take 1) (PS 339) 40
shrincs_block kb := symRun {} ((CODE_KG_ms_search.drop 340).take 1) (PS 340) 40
shrincs_block kz := symRun {} ((CODE_KG_ms_search.drop 341).take 1) (PS 341) 40
shrincs_block k16 := symRun {} ((CODE_KG_ms_search.drop 342).take 5) (PS 342) 40
shrincs_block k18 := symRun {} ((CODE_KG_ms_search.drop 3).take 3) (PS 3) 40
shrincs_block e0 := symRun {} ((CODE_kg_end.drop 0).take 5) (PE 0) 40
shrincs_block k27 := symRun ⟨true⟩ ((CODE_kg_end.drop 5).take 7) (PE 5) 40

theorem rpc {t u : MachineState} (k : Word) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = k) (d : k &&& ~~~1#64 = k) : t.pc = k := by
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

/-- The two children of the root at `t0 + 64` and `t0 + 96`; after a failed search `t0 = 0x4ff80`, below the heap, where memory is still zero. -/
theorem top_run (t : MachineState) (hpc : t.pc = (KG_PC_ms_search + 1356#64)) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p)
    (hz : ∀ i < 8, t.getMem (BitVec.ofNat 64 (0x4ffc0 + 8 * i)) = 0#64) :
    ∃ u n, n ≤ 4 ∧ Steps keygenImage t n n u ∧ u.pc = PS 342 ∧ (u.getReg .x5 = 0x50000#64 ∨ u.getReg .x5 = 0x4ff80#64) ∧
      NodeAt u (u.getReg .x5 + 64#64) ((top.map nodesOf).getD (0, 0)).1 ∧
      NodeAt u (u.getReg .x5 + 96#64) ((top.map nodesOf).getD (0, 0)).2 := by
  have s0 := blkS kl (by decide) t (hpc.trans (by decide)) trivial
  have s1 := s0.trans (blkS kb (by decide) (kl.res.toState t) rfl trivial)
  have e10 : (kl.res.toState t).getReg .x10 = t.getReg .x10 := rfl
  cases top with
  | none =>
    have p1 : (kb.res.toState (kl.res.toState t)).pc = PS 341 := by
      change (if ((kl.res.toState t).getReg .x10 != 0#64) = true then _ else _) = _
      rw [e10, h]; rfl
    have s2 := blkS kz (by decide) (kb.res.toState (kl.res.toState t)) p1 trivial
    have x0 : (kb.res.toState (kl.res.toState t)).getReg .x5 = 0x50000#64 := rfl
    have x1 : (kz.res.toState (kb.res.toState (kl.res.toState t))).getReg .x5 = 0x4ff80#64 := by
      have e : (kz.res.toState (kb.res.toState (kl.res.toState t))).getReg .x5 = (kb.res.toState (kl.res.toState t)).getReg .x5 + 0xffffffffffffff80#64 := rfl
      rw [e, x0]; decide
    have mm : ∀ a, (kz.res.toState (kb.res.toState (kl.res.toState t))).getMem a = t.getMem a := fun _ => rfl
    have zr : ∀ (a : Word) (i : Nat), i < 8 → a = BitVec.ofNat 64 (0x4ffc0 + 8 * i) → t.getMem a = 0#64 :=
      fun a i hi e => e ▸ hz i hi
    refine ⟨_, 3, by decide, s1.trans s2, rfl, .inr x1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [x1, mm]
    · rw [zr _ 0 (by decide) (by decide)]; rfl
    · rw [zr _ 1 (by decide) (by decide)]; rfl
    · rw [zr _ 2 (by decide) (by decide)]; rfl
    · rw [zr _ 4 (by decide) (by decide)]; rfl
    · rw [zr _ 5 (by decide) (by decide)]; rfl
    · rw [zr _ 6 (by decide) (by decide)]; rfl
  | some p =>
    have p1 : (kb.res.toState (kl.res.toState t)).pc = PS 342 := by
      change (if ((kl.res.toState t).getReg .x10 != 0#64) = true then _ else _) = _
      rw [e10, h.1]; rfl
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      cases x with
      | low _ _ => exact hx.1
      | up _ _ _ => exact hx.1
    exact ⟨_, 2, by decide, s1, p1, .inl rfl, v _ _ h.2.left, v _ _ h.2.right⟩

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (HT : HtTreeSpecK keygenImage KG_PC_ht_tree (KG_PC_ms_search + 1356#64)) (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) := by
  obtain ⟨s, hs0, h1, h2, ha5, h11, h3, h4, h5, hzero⟩ := keygen_start sk
  have hs := (hs0.trans (blk k0 (by decide) s h1 trivial)).trans (blkS kP (by decide) (k0.res.toState s) rfl trivial)
  set u := kP.res.toState (k0.res.toState s)
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP69 := h2
  have u15 : u.getReg .x15 = BitVec.ofNat 64 KG_SP69 := ha5
  have u11 : u.getReg .x11 = BitVec.ofNat 64 0 := h11
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (KG_SP69 + 128) := (congrArg (· + 128#64) h2).trans (by decide)
  have hT := HT u (skSeedOf sk) 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 KG_SP69) (BitVec.ofNat 64 (KG_SP69 + 128)) rfl rfl
    (by decide) (.inl rfl) h4 (by decide) (by rw [u2]) (by decide) h5 (by decide) (by rw [u2]; decide) (by decide) h3 (by simp) (by simp) (fun c => by simp [htW])
    (by unfold StackMS; rw [u2]; decide) rfl u11 rfl rfl rfl u15 u16
  unfold keygenIdealS
  refine S2795.Machine.TreeT.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 50) hs ?_ (by unfold KG_STEPS; simp only [k0.res, kP.res]; omega)
  refine SimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨⟨t1, -, tmem⟩, hc, -, -, htop⟩ _
  have tz : ∀ i < 8, t.getMem (BitVec.ofNat 64 (0x4ffc0 + 8 * i)) = 0#64 := by
    intro i hi
    rw [tmem _ (by simp only [stk, u2]; interval_cases i <;> decide)]
    exact hzero i hi
  obtain ⟨t', n, hn, st, p', x5, n0, n1⟩ := top_run t t1 top htop tz
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 ⊢
  have hs' := blkS k16 (by decide) t' p' (by
    rcases x5 with x5 | x5 <;> simp only [Result.obligs, k16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5] <;> decide)
  have x5' : (k16.res.toState t').getReg .x5 = t'.getReg .x5 := rfl
  have hs'' := blkS k18 (by decide) (k16.res.toState t') rfl (by
    rcases x5 with x5 | x5 <;> simp only [Result.obligs, k18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5', x5] <;> decide)
  have g : ∀ (o1 o2 : Word) (x : Word), t'.getMem (t'.getReg .x5 + o1 + o2) = x → t'.getMem (t'.getReg .x5 + (o1 + o2)) = x :=
    fun o1 o2 x h => by rw [← BitVec.add_assoc]; exact h
  have g1 : ∀ (o : Word) (x : Word), t'.getMem (t'.getReg .x5 + o) = x → (k16.res.toState t').getMem ((k16.res.toState t').getReg .x5 + o) = x :=
    fun o x h => h
  have g2 : ∀ (o1 o2 : Word) (x : Word), t'.getMem (t'.getReg .x5 + o1 + o2) = x → (k16.res.toState t').getMem ((k16.res.toState t').getReg .x5 + (o1 + o2)) = x :=
    fun o1 o2 x h => g1 _ _ (g _ _ _ h)
  have he := blkE e0 (by decide) (k18.res.toState (k16.res.toState t')) rfl trivial
  set v := e0.res.toState (k18.res.toState (k16.res.toState t'))
  have hM := hashMergeM_spec_buf codeAt_KG_hash_merge_m v rfl KIND_H_HT 3 0 0 8 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    n0.1 (g _ _ _ n0.2.1) (g _ _ _ n0.2.2) n1.1 (g2 _ _ _ n1.2.1) (g2 _ _ _ n1.2.2)
  refine S2795.Machine.TreeT.steps_run (m := 26) (((st.trans hs').trans hs'').trans he) (SimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) ?_) (by simp only [k16.res, k18.res, e0.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, -, -, -, -, -, w12, -, -, rfl⟩ _
  have hb := blkE k27 (by decide) w (rpc (PE 5) w1 rfl (by decide)) (by
    simp only [Result.obligs, k27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w12]; decide)
  refine (SimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
  rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
  refine ⟨?_, rfl, rfl, read_pk _ ans ?_ ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_KG_kg_end 11 _ rfl (k27.res.toState w) rfl, decode_ecall]
  · rw [← w2, ← w12]; rfl
  · rw [← w3, ← w12]; rfl
  · obtain ⟨c1, c2⟩ := hc
    simp only [Cost, ExecCost.add, k0.res, kP.res, k16.res, k18.res, e0.res, k27.res, ORACLE_QUERY_RISCV_CYCLES] at c1 c2 ⊢
    constructor <;> omega

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2300) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (HT : HtTreeSpecK keygenImage KG_PC_ht_tree (KG_PC_ms_search + 1356#64)) (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run HT sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      change c.cycles + 1 < CYCLE_LIMIT
      calc c.cycles + 1 ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + (trCyc 3 + msCyc 3 + 2300) + 1 := Nat.add_le_add_right h5.1 1
        _ ≤ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2300) + 1000 :=
          Nat.add_le_add (Nat.add_le_add_right hb _) (by decide)
        _ < CYCLE_LIMIT := hl

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of (HT : HtTreeSpecK keygenImage KG_PC_ht_tree (KG_PC_ms_search + 1356#64)) : ProgOkP layout69 images69 .keygen := by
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
