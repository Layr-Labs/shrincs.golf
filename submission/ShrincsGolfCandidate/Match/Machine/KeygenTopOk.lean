import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeAllK

section E1KeygenTop

/-! # The keygen program computes `keygenIdealS searchP`, if its tree code is correct (`HtTreeSpecK`) -/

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
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 27)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho
/-- Word `k` of the tree code of key generation. -/
abbrev TK (k : Nat) : Word := KG_PC_ht_tree + BitVec.ofNat 64 (4 * k)
-- `k0`: layer, tree, heap and leaf number of the top tree. `kj`: behind the search, back to the start code.
shrincs_block k0 := symRun {} ((CODE_KG_ht_tree.drop 0).take 4) (TK 0) 40
shrincs_block kj := symRun {} ((CODE_KG_ht_tree.drop 31).take 1) (TK 31) 40
shrincs_block k1 := symRun {} ((CODE_kg_start.drop 1).take 2) (PK 1) 40
shrincs_block k3 := symRun ⟨true⟩ ((CODE_kg_start.drop 3).take 6) (PK 3) 40
shrincs_block k9 := symRun {} ((CODE_kg_start.drop 9).take 11) (PK 9) 40
shrincs_block k20 := symRun {} ((CODE_kg_start.drop 20).take 1) (PK 20) 40
shrincs_block k21 := symRun ⟨true⟩ ((CODE_kg_start.drop 21).take 5) (PK 21) 40

shrincs_block k82 := symRun ⟨true⟩ ((CODE_kg_root.drop 82).take 2) (Pk.pc PC_kg_root 82) 40

theorem finish (s : MachineState) (pk : PublicKey) (hp : s.pc = Pk.pc PC_kg_root 82)
    (h12 : s.getReg .x12 = ADDR_HOUT) (hk : PackedAt s pk) :
    ∃ t, Steps keygenImage s 7 7 t ∧ fetch keygenImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk := by
  have su := symRun_sound k82 (CodeAt.sub codeAt_kg_root 82 2 (by decide)) s hp (by
    simp only [Result.obligs,k82.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h12]; decide)
  have u12 : (k82.res.toState s).getReg .x12 = ADDR_HOUT := h12
  have u5 : (k82.res.toState s).getReg .x5 = pk.extractLsb' 0 64 := by
    simp only [Result.toState_getReg,k82.res,RegFile.get,E.eval,h12]
    exact hk.1
  have u8 : (k82.res.toState s).getMem 0x1048#64 = pk.extractLsb' 64 64 := hk.2
  have up : (k82.res.toState s).pc = PK 21 := rfl
  generalize k82.res.toState s = u at *
  have ut := blk k21 (by decide) u up (by
    simp only [Result.obligs,k21.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u12]; decide)
  refine ⟨_,su.trans ut,(CodeAt.fetch_at codeAt_KG_kg_start 26 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl,rfl,read_pk _ _ ?_ ?_⟩ <;>
    simp [Result.toState,k21.res,SymState.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,u12,u5,ADDR_HOUT,u8]

theorem top_high {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]

/-- The two children of the root, or zeros after a failed search. `t` is the state behind the call of the search. -/
theorem top_run (t : MachineState) (hpc : t.pc = TK 31) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    ∃ u n, n ≤ 9 ∧ Steps keygenImage t n n u ∧ u.pc = PK 9 ∧ u.getReg .x5 = 0x50000#64 ∧ NodeAt u 0x50040#64 ((top.map nodesOf).getD (0, 0)).1 ∧
      NodeAt u 0x50060#64 ((top.map nodesOf).getD (0, 0)).2 := by
  have s0 := symRun_sound kj (codeAt_KG_ht_tree.piece 31 1 (by decide +kernel)) t hpc trivial
  have p0 : (kj.res.toState t).pc = PK 1 := rfl
  have r0 : (kj.res.toState t).getReg .x10 = t.getReg .x10 := rfl
  have m0 : ∀ a, (kj.res.toState t).getMem a = t.getMem a := fun _ => rfl
  generalize kj.res.toState t = t0 at s0 p0 r0 m0
  have s1 := blk k1 (by decide) t0 p0 trivial
  cases top with
  | none =>
    have p1 : (k1.res.toState t0).pc = PK 3 := by
      change (if (t0.getReg .x10 != 0#64) = true then _ else _) = _
      rw [r0, h]; rfl
    have x1 : (k1.res.toState t0).getReg .x5 = 0x50000#64 := rfl
    have s2 := blk k3 (by decide) (k1.res.toState t0) p1 (by
      simp only [Result.obligs, k3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x1]; decide)
    refine ⟨_, 9, le_rfl, (s0.trans s1).trans s2, rfl, x1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Result.toState, SymState.toState_getMem, k3.res, memEval, Addr.eval, E.eval] <;> rfl
  | some p =>
    have p1 : (k1.res.toState t0).pc = PK 9 := by
      change (if (t0.getReg .x10 != 0#64) = true then _ else _) = _
      rw [r0, h.1]; rfl
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t0 (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      have nk : ∀ {a : Word} {nd : Node}, NodeAt t a nd → NodeAt t0 a nd := fun h => ⟨(m0 _).trans h.1, (m0 _).trans h.2.1, (m0 _).trans h.2.2⟩
      cases x with
      | low _ _ => exact nk hx.1
      | up _ _ _ => exact nk hx.1
    exact ⟨_, 3, by decide, s0.trans s1, p1, rfl, v _ _ h.2.left, v _ _ h.2.right⟩

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2300

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (HT : HtTreeSpecK keygenImage KG_PC_ht_tree) (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 3)) := by
  obtain ⟨s, hs0, h1, h2, h21, h3, h4, h5⟩ := keygen_start sk
  have hs := hs0.trans (symRun_sound k0 (codeAt_KG_ht_tree.piece 0 4 (by decide +kernel)) s (h1.trans (by decide)) trivial)
  set u := k0.res.toState s
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP69 := h2
  have u21 : u.getReg .x21 = BitVec.ofNat 64 KG_SP69 := h21
  have utab : BitVec.ofNat 64 (KG_SP69 + 128) = u.getReg .x2 + 128#64 := ((congrArg (· + 128#64) u2).trans (by decide)).symm
  have hT := HT u (skSeedOf sk) 3 0 ADDR_L3_HEAP (BitVec.ofNat 64 KG_SP69) (BitVec.ofNat 64 (KG_SP69 + 128)) rfl rfl
    (by decide) (.inl rfl) h4 (by decide) (by rw [u2]) (by decide) h5 (by decide) (by rw [u2]; decide) (by decide) h3
    (by unfold StackMS; rw [u2]; decide) rfl rfl rfl u21 rfl utab
  unfold keygenIdealS pkChainM
  refine S2795.Machine.TreeT.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 160) hs ?_ (by unfold KG_STEPS; simp only [k0.res]; omega)
  refine SimRun.bind_flat hT ?_
  rintro t ⟨top⟩ c ⟨t1, hc, htop⟩ _
  obtain ⟨t', n, hn, st, p', x5, n0, n1⟩ := top_run t t1 top htop
  have hh : nodeHiBit ((top.map nodesOf).getD (0,0)).1 = 0 ∧
      nodeHiBit ((top.map nodesOf).getD (0,0)).2 = 0 := by
    cases top with
    | none => exact ⟨rfl,rfl⟩
    | some p => exact top_high htop.2.fit
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 hh ⊢
  have hs' := blk k9 (by decide) t' p' (by
    simp only [Result.obligs, k9.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5]; decide)
  have rd : ∀ o : Word, t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x50000#64 + o) := fun o => by rw [x5]
  set v := k9.res.toState t'
  have hM := hashMergeN_input codeAt_KG_hash_merge_m v rfl KIND_H_HT 3 0 0 8 0 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    ((rd _).trans n0.1) ((rd _).trans n0.2.1) ((rd _).trans n0.2.2) ((rd _).trans n1.1) ((rd _).trans n1.2.1) ((rd _).trans n1.2.2)
  refine S2795.Machine.TreeT.steps_run (m := 120) (st.trans hs')
    (SimRun.bind_flat hM (m₂ := 100) (ideal₂ := fun a0 => do
      let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
      let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
      pure (pkRootOf p a2)) ?_) (by simp only [k9.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, w4, w5, _, _, wh, rfl⟩ _
  have hb := blk k20 (by decide) w (rpc 20 w1 rfl (by decide)) trivial
  refine S2795.Machine.TreeT.steps_run (m := 99) hb ?_ (by decide)
  have entry : (k20.res.toState w).pc = PC_kg_root := rfl
  have code : CodeAt keygenImage PC_kg_root CODE_pk_chain :=
    CodeAt.sub codeAt_kg_root 0 82 (by decide)
  have ho : HoutAt (k20.res.toState w) ans := by
    intro i hi
    interval_cases i
    exacts [w2,w3,w4,w5]
  have hw : RootInput (k20.res.toState w) p := wh
  have hr := Pk.run code _ p ans entry hw hh.1 hh.2 ho
  refine (SimRun.then_exists_steps (k := 7) hr (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro y pk c2 ⟨py,y12,hy,_,cy⟩ _
  obtain ⟨z,stz,hz⟩ := finish y pk py y12 hy
  refine ⟨z,7,7,le_rfl,stz,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, k0.res, k9.res, k20.res] at hc cy ⊢
  omega

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 3) + (trCyc 3 + msCyc 3 + 2300) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (HT : HtTreeSpecK keygenImage KG_PC_ht_tree) (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run HT sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      change c.cycles + 1 < CYCLE_LIMIT
      calc c.cycles + 1 ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + (trCyc 3 + msCyc 3 + 2300) + 1 := Nat.add_le_add_right h5.1 1
        _ ≤ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 3) + (trCyc 3 + msCyc 3 + 2300) + 1000 :=
          Nat.add_le_add (Nat.add_le_add_right hb _) (by decide)
        _ < CYCLE_LIMIT := hl

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of (HT : HtTreeSpecK keygenImage KG_PC_ht_tree) : ProgOkP layout69 images69 .keygen := by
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

end E1KeygenTop

section E1KeygenTopOk

/-! # `ProgOkP` for keygen -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud

/-- Keygen conditional only on the machine implementation of tree-3 search. -/
theorem keygen_of_search
    (search : MsSpec3 keygenImage KG_PC_ms_search) : ProgOkP layout69 images69 .keygen :=
  keygen_ok_of (htTreeK_spec treeAt_KG search)

/-- Compose a lazy walk with the batch implementation and both hash calls. -/
theorem keygen_of_phases
    (lazyRun : Sr.LazyTop keygenImage KG_PC_ms_search 260 280)
    (joinHash : Sr.BatchJoinHash keygenImage KG_PC_ms_search)
    (tipHash : Sr.BatchTipHash keygenImage KG_PC_ms_search) : ProgOkP layout69 images69 .keygen :=
  keygen_of_search (Sr.TopE.ms_spec_keygen_of lazyRun
    (Sr.batch_of_hash Sr.TopE.srAt_keygen joinHash tipHash (by decide)))

theorem keygen_ok : ProgOkP layout69 images69 .keygen :=
  keygen_of_search Sr.TopE.ms_spec_keygen

end ShrincsGolfCandidate.S2769.Machine

end E1KeygenTopOk
