-- PiHiker, modified 2026-12-15. Updated the keygen image size in comments.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
-- Modified 2026-12-15 (follow-up entry on PR 940 and PR 942): key generation image size in comments updated.
import ShrincsGolfCandidate.Match.Machine.KgSafeRun
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt

section E1KeygenTop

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

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 34)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho
shrincs_block k0 := symRun {} ((CODE_kg_start.drop 1).take 7) (PK 1) 40
shrincs_block k8 := symRun {} ((CODE_kg_start.drop 8).take 2) (PK 8) 40
shrincs_block k10 := symRun ⟨true⟩ ((CODE_kg_start.drop 10).take 6) (PK 10) 40
shrincs_block k16 := symRun {} ((CODE_kg_start.drop 16).take 11) (PK 16) 40
shrincs_block k27 := symRun {} ((CODE_kg_start.drop 27).take 1) (PK 27) 40
shrincs_block k28 := symRun ⟨true⟩ ((CODE_kg_start.drop 28).take 5) (PK 28) 40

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
  have up : (k82.res.toState s).pc = PK 28 := rfl
  generalize k82.res.toState s = u at *
  have ut := blk k28 (by decide) u up (by
    simp only [Result.obligs,k28.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u12]; decide)
  refine ⟨_,su.trans ut,(CodeAt.fetch_at codeAt_KG_kg_start 33 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl,rfl,read_pk _ _ ?_ ?_⟩ <;>
    simp [Result.toState,k28.res,SymState.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,u12,u5,ADDR_HOUT,u8]

theorem top_high {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]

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
      simp only [Result.toState, SymState.toState_getMem, k10.res, memEval, Addr.eval, E.eval] <;> rfl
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
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (HT : HtTreeSpec3 keygenImage KG_PC_ht_tree) (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 3)) := by
  obtain ⟨s, hs0, h1, h2, ha5, h3, h4, h5⟩ := keygen_start sk
  have hs := hs0.trans (blk k0 (by decide) s h1 trivial)
  set u := k0.res.toState s
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP69 := h2
  have u15 : u.getReg .x15 = BitVec.ofNat 64 KG_SP69 := ha5
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (KG_SP69 + 128) := (congrArg (· + 128#64) h2).trans (by decide)
  have hT := HT u (skSeedOf sk) 3 0 ADDR_L3_HEAP (BitVec.ofNat 64 KG_SP69) (BitVec.ofNat 64 (KG_SP69 + 128)) rfl rfl
    (by decide) (.inl rfl) h4 (by decide) (by rw [u2]) (by decide) h5 (by decide) (by rw [u2]; decide) (by decide) h3
    (by unfold StackMS; rw [u2]; decide) rfl rfl rfl rfl rfl u15 u16
  unfold keygenIdealS pkChainM
  refine S2795.Machine.TreeT.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 160) hs ?_ (by unfold KG_STEPS; simp only [k0.res]; omega)
  refine SimRun.bind_flat hT ?_
  rintro t ⟨top⟩ c ⟨⟨t1, -, -⟩, hc, htop⟩ _
  obtain ⟨t', n, hn, st, p', x5, n0, n1⟩ := top_run t (rpc 8 t1 rfl (by decide)) top htop
  have hh : nodeHiBit ((top.map nodesOf).getD (0,0)).1 = 0 ∧
      nodeHiBit ((top.map nodesOf).getD (0,0)).2 = 0 := by
    cases top with
    | none => exact ⟨rfl,rfl⟩
    | some p => exact top_high htop.2.fit
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 hh ⊢
  have hs' := blk k16 (by decide) t' p' (by
    simp only [Result.obligs, k16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5]; decide)
  have rd : ∀ o : Word, t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x50000#64 + o) := fun o => by rw [x5]
  set v := k16.res.toState t'
  have hM := hashMergeN_input codeAt_KG_hash_merge_m v rfl KIND_H_HT 3 0 0 8 0 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    ((rd _).trans n0.1) ((rd _).trans n0.2.1) ((rd _).trans n0.2.2) ((rd _).trans n1.1) ((rd _).trans n1.2.1) ((rd _).trans n1.2.2)
  refine S2795.Machine.TreeT.steps_run (m := 120) (st.trans hs')
    (SimRun.bind_flat hM (m₂ := 100) (ideal₂ := fun a0 => do
      let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
      let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
      pure (pkRootOf p a2)) ?_) (by simp only [k16.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, w4, w5, _, _, wh, rfl⟩ _
  have hb := blk k27 (by decide) w (rpc 27 w1 rfl (by decide)) trivial
  refine S2795.Machine.TreeT.steps_run (m := 99) hb ?_ (by decide)
  have entry : (k27.res.toState w).pc = PC_kg_root := rfl
  have code : CodeAt keygenImage PC_kg_root CODE_pk_chain :=
    CodeAt.sub codeAt_kg_root 0 82 (by decide)
  have ho : HoutAt (k27.res.toState w) ans := by
    intro i hi
    interval_cases i
    exacts [w2,w3,w4,w5]
  have hw : RootInput (k27.res.toState w) p := wh
  have hr := Pk.run code _ p ans entry hw hh.1 hh.2 ho
  refine (SimRun.then_exists_steps (k := 7) hr (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro y pk c2 ⟨py,y12,hy,_,cy⟩ _
  obtain ⟨z,stz,hz⟩ := finish y pk py y12 hy
  refine ⟨z,7,7,le_rfl,stz,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, k0.res, k16.res, k27.res] at hc cy ⊢
  omega

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 3) + (trCyc 3 + msCyc 3 + 2300) + 1000 < CYCLE_LIMIT := by decide +kernel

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
      calc c.cycles + 1 ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + (trCyc 3 + msCyc 3 + 2300) + 1 := Nat.add_le_add_right h5.1 1
        _ ≤ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 3) + (trCyc 3 + msCyc 3 + 2300) + 1000 :=
          Nat.add_le_add (Nat.add_le_add_right hb _) (by decide)
        _ < CYCLE_LIMIT := hl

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

end E1KeygenTop

section E1KeygenTopOk

/-! # `ProgOkP` for keygen -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud

/-- Keygen conditional only on the machine implementation of tree-3 search. -/
theorem keygen_of_search
    (search : MsSpec3 keygenImage KG_PC_ms_search) : ProgOkP layout69 images69 .keygen :=
  keygen_ok_of (htTree_spec treeAt_KG search)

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


/-! ## Certified Keygen VM (`emuKeygenImage`, `2,956 B`) Safety & Correctness -/

section EmuKeygenVm

namespace ShrincsGolfCandidate.S2769.Machine.MsSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.KgVm
open ShrincsGolfCandidate.S2769.Machine.KgSafe

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

abbrev MS (k : Nat) : Word := Sr.ad KG_PC_ms_search k

private theorem wadd (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
private theorem wof (n : Nat) : (BitVec.ofNat 64 n).toNat = n % 2 ^ 64 := BitVec.toNat_ofNat n 64

private theorem kg_ne_sg : KG_PC_ms_search ≠ SG_PC_ms_search := by decide

private theorem codeAt_go : CodeAt kgGuestImage (KG_PC_ms_search - 64#64) CODE_ms_go := srAt_guest.go
private theorem codeAt_search : CodeAt kgGuestImage KG_PC_ms_search CODE_ms_search := srAt_guest.search
private theorem codeAt_base : CodeAt kgGuestImage (MS 361) CODE_ms_base := srAt_guest.base
private theorem codeAt_kids : CodeAt kgGuestImage (MS 366) CODE_ms_kids := srAt_guest.kids
private theorem codeAt_hjoin : CodeAt kgGuestImage (MS 381) CODE_ms_hjoin := srAt_guest.hjoin
private theorem codeAt_htip : CodeAt kgGuestImage (MS 396) CODE_ms_htip := by
  have h := srAt_guest.htip; simp only [kg_ne_sg, ↓reduceIte] at h; exact h
private theorem codeAt_few : CodeAt kgGuestImage KG_PC_ms_f CODE_KG_ms_f := by
  have h := srAt_guest.few; simp only [kg_ne_sg, ↓reduceIte] at h; exact h
private theorem codeAt_append : CodeAt kgGuestImage (MS 420) CODE_ms_append := srAt_guest.append
private theorem codeAt_link : CodeAt kgGuestImage (MS 434) CODE_ms_link := srAt_guest.link
private theorem codeAt_mark : CodeAt kgGuestImage (MS 467) CODE_ms_mark := srAt_guest.mark
private theorem codeAt_twins : CodeAt kgGuestImage (MS 495) CODE_ms_twins := srAt_guest.twins
private theorem codeAt_pair : CodeAt kgGuestImage (MS 573) CODE_ms_pair := srAt_guest.pair
private theorem codeAt_next : CodeAt kgGuestImage (MS 583) CODE_ms_next_pair := srAt_guest.next
private theorem codeAt_read : CodeAt kgGuestImage (MS 601) CODE_ms_read := srAt_guest.read
private theorem codeAt_hout : CodeAt kgGuestImage (MS 643) CODE_hout_nodem := srAt_guest.hout
private theorem codeAt_pad : CodeAt kgGuestImage KG_PC_tip_pad CODE_KG_tip_pad := by
  have h := srAt_guest.pad; simp only [kg_ne_sg, ↓reduceIte] at h; exact h
private theorem codeAt_fix : CodeAt kgGuestImage KG_PC_ms_fix CODE_ms_fix := by
  have h := srAt_guest.fix; simp only [kg_ne_sg, ↓reduceIte] at h; exact h

/-! ### Part 1: LivePC ranges, concrete table bounds, lane/bucket invariants & `MsSafeMem` -/

private theorem live_range_at (lo len : Nat) (h1 : lo + len ≤ N_UOPS)
    (h2 : ((List.range len).all fun j => isLiveIdx (lo + j)) = true) (base : Word) (off : Nat)
    (hbase : base.toNat = 0x1000 + 4 * lo) (hlen : off ≤ len) :
    ∀ j < len - off, LivePC ((base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h := livePC_of_range lo len h1 h2 (off + j) (by omega)
  have heq : (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * lo) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, hbase]; omega
  rw [heq]; exact h

private theorem live_go (off len : Nat) (h : off + len ≤ 16) :
    ∀ j < len, LivePC (((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := fun j hj =>
  live_range_at 38 16 (by decide) (by decide +kernel) (KG_PC_ms_search - 64#64) off (by decide) (by omega) j (by omega)

private theorem live_ms1 (off len : Nat) (h1 : 40 ≤ off) (h2 : off + len ≤ 409) :
    ∀ j < len, LivePC (MS off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h := livePC_of_range 94 369 (by decide) (by decide +kernel) (off - 40 + j) (by omega)
  have heq : MS off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 94) + BitVec.ofNat 64 (4 * (off - 40 + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [MS, Sr.ad, KG_PC_ms_search, wadd, wof]; omega
  rw [heq]; exact h

private theorem live_ms2 (off len : Nat) (h1 : 411 ≤ off) (h2 : off + len ≤ 631) :
    ∀ j < len, LivePC (MS off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h := livePC_of_range 465 220 (by decide) (by decide +kernel) (off - 411 + j) (by omega)
  have heq : MS off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 465) + BitVec.ofNat 64 (4 * (off - 411 + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [MS, Sr.ad, KG_PC_ms_search, wadd, wof]; omega
  rw [heq]; exact h

private theorem live_hout (off len : Nat) (h : off + len ≤ 13) :
    ∀ j < len, LivePC ((MS 643 + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := fun j hj =>
  live_range_at 697 13 (by decide) (by decide +kernel) (MS 643) off (by decide) (by omega) j (by omega)

private theorem live_pad (off len : Nat) (h : off + len ≤ 36) :
    ∀ j < len, LivePC ((KG_PC_tip_pad + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := fun j hj =>
  live_range_at 1237 36 (by decide) (by decide +kernel) KG_PC_tip_pad off (by decide) (by omega) j (by omega)

private theorem live_fix_sub (off len : Nat) (_h : off + len ≤ 128)
    (hl : ∀ k < len, isLiveIdx (1357 + off + k) = true) :
    ∀ j < len, LivePC ((KG_PC_ms_fix + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have hi := livePC_at (1357 + off + j) (hl j hj)
  have heq : (KG_PC_ms_fix + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * (1357 + off + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [KG_PC_ms_fix, wadd, wof]; omega
  rw [heq]; exact hi

/-- Word `j` of row `d` in the keygen (tree-3) search table. -/
def rowW (d j : Nat) : Word := msWords.getD (240 + 8 * d + j) 0
def ebOf (i : Nat) : Word := rowW (Nat.log2 i) 0 + rowW (Nat.log2 i) 1 * BitVec.ofNat 64 i
def roomOf (i : Nat) : Nat := if 206 ≤ i ∧ i < 256 then 12 else (rowW (Nat.log2 i) 2).toNat
def maskOf (i : Nat) : Nat := if 206 ≤ i ∧ i < 256 then 0 else (rowW (Nat.log2 i) 3).toNat
def shiftOf (i : Nat) : Nat := if 206 ≤ i ∧ i < 256 then 3 else (rowW (Nat.log2 i) 5).toNat
def lbBaseOf (i : Nat) : Word := if 206 ≤ i ∧ i < 256 then rowW (Nat.log2 i) 4 + 0x6090#64 else rowW (Nat.log2 i) 4
def ubBaseOf (i : Nat) : Word := if 206 ≤ i ∧ i < 256 then rowW (Nat.log2 i) 7 + 0x6090#64 else rowW (Nat.log2 i) 7
def lbOf (i : Nat) : Word := lbBaseOf i + (BitVec.ofNat 64 i <<< shiftOf i)
def ubOf (i : Nat) : Word := ubBaseOf i + (BitVec.ofNat 64 i <<< shiftOf i)
def tipLfOf (i : Nat) : Nat :=
  let h := rowW (Nat.log2 i) 6 + (BitVec.ofNat 64 i <<< 16) + (BitVec.ofNat 64 (2 ^ 64 - 256))
  let x7 := h.toNat / 65536
  let x11 := i - 412
  if x11 ≥ x7 then x7 else x7 + (x7 - x11)

theorem row_bounds :
    (rowW 0 3 = 0#64 ∧ rowW 1 3 = BitVec.ofNat 64 (maskOf 3) ∧
     rowW 1 5 = BitVec.ofNat 64 (shiftOf 2) ∧ rowW 1 7 = ubBaseOf 2 ∧
     ubBaseOf 3 = ubBaseOf 2 ∧ shiftOf 3 = shiftOf 2) ∧
    (∀ i, 2 ≤ i → i < 824 →
      Nat.log2 i ≤ 9 ∧
      0x190000 ≤ (ebOf i).toNat ∧ (ebOf i).toNat + 24 * 16384 ≤ 0x58c000 ∧ (ebOf i).toNat % 24 = 16 ∧
      roomOf i ≤ 7260 ∧ shiftOf i < 64 ∧ (rowW (Nat.log2 i) 5).toNat < 64 ∧
      (lbOf i).toNat % 8 = 0 ∧ 0x5b8000 ≤ (lbOf i).toNat ∧ (lbOf i).toNat + 8 * (maskOf i + 1) ≤ 0xdd3000 ∧
      (ubOf i).toNat % 8 = 0 ∧ 0x5b8000 ≤ (ubOf i).toNat ∧ (ubOf i).toNat + 8 * (maskOf i + 1) ≤ 0xdd3000 ∧
      shiftOf (i ^^^ 1) = shiftOf i ∧ lbBaseOf (i ^^^ 1) = lbBaseOf i ∧ maskOf (i ^^^ 1) = maskOf i ∧
      2 ≤ (i ^^^ 1) ∧ (i ^^^ 1) < 824) ∧
    (∀ i, 1 ≤ i → i < 412 →
      Nat.log2 i ≤ 8 ∧ Nat.log2 (2 * i) = Nat.log2 i + 1 ∧ Nat.log2 (2 * i + 1) = Nat.log2 i + 1 ∧
      ebOf (2 * i) = rowW (Nat.log2 i + 1) 0 + rowW (Nat.log2 i + 1) 1 * BitVec.ofNat 64 (2 * i) ∧
      ebOf (2 * i + 1) = ebOf (2 * i) + rowW (Nat.log2 i + 1) 1 ∧
      (if 103 ≤ i ∧ i < 128 then 0 else (rowW (Nat.log2 i + 1) 3).toNat) = maskOf (2 * i + 1) ∧
      (if 103 ≤ i ∧ i < 128 then 3 else (rowW (Nat.log2 i + 1) 5).toNat) = shiftOf (2 * i) ∧
      shiftOf (2 * i + 1) = shiftOf (2 * i) ∧
      (if 103 ≤ i ∧ i < 128 then rowW (Nat.log2 i + 1) 7 + 0x6090#64 else rowW (Nat.log2 i + 1) 7) = ubBaseOf (2 * i) ∧
      ubBaseOf (2 * i + 1) = ubBaseOf (2 * i) ∧
      (412 ≤ 2 * i → maskOf (2 * i + 1) = 0)) ∧
    (∀ i, 412 ≤ i → i < 824 → tipLfOf i < 412 ∧ maskOf i = 0) := by
  decide +kernel

/-- All four 16-bit lanes are `< 16384` (`2^14`). -/
def LanesOk (w : Word) : Prop := (w &&& 0xc000c000c000c000#64) = 0#64
/-- Both 32-bit halves are `< 16384`. -/
def HalvesOk (w : Word) : Prop := (w &&& 0xffffc000ffffc000#64) = 0#64
/-- Bucket word: both 32-bit halves `< 16384`, and if nonzero then high 32-bit half is nonzero. -/
def BktWordOk (w : Word) : Prop := HalvesOk w ∧ (w ≠ 0#64 → (w >>> 32) ≠ 0#64)

private theorem bv_getLsbD_false_of_lt {a : Word} (n k : Nat) (ha : a.toNat < 2 ^ n) (hk : n ≤ k) :
    a.getLsbD k = false := by
  change a.toNat.testBit k = false
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

private theorem bv_lt_of_getLsbD_false {a : Word} (n : Nat)
    (h : ∀ k, n ≤ k → k < 64 → a.getLsbD k = false) : a.toNat < 2 ^ n := by
  have hmod : a.toNat = a.toNat % 2 ^ n := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and]
      by_cases hk64 : k < 64
      · exact h k (by omega) hk64
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  rw [hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos n)

private theorem lanesOk_zero : LanesOk 0#64 := rfl
private theorem lanesOk_or {a b : Word} (ha : LanesOk a) (hb : LanesOk b) : LanesOk (a ||| b) := by
  unfold LanesOk at *; rw [BitVec.and_or_distrib_right, ha, hb]; rfl
private theorem lanesOk_bit48 : LanesOk (1#64 <<< 48) := rfl

private theorem lanesOk_pair {a b : Word} (ha : a.toNat < 16384) (hb : b.toNat < 16384) :
    LanesOk (a ||| (b <<< 16)) := by
  unfold LanesOk; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h1 : k < 14
  · have : (0xc000c000c000c000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
    simp [this]
  · by_cases h2 : k < 16
    · simp [bv_getLsbD_false_of_lt 14 k ha (by omega), show ¬ (16 ≤ k) by omega]
    · by_cases h3 : k < 30
      · have : (0xc000c000c000c000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
        simp [this]
      · simp [bv_getLsbD_false_of_lt 14 k ha (by omega), bv_getLsbD_false_of_lt 14 (k - 16) hb (by omega)]

private theorem lanesOk_shl32 {a : Word} (ha : a.toNat < 16384) : LanesOk (a <<< 32) := by
  unfold LanesOk; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h1 : k < 32
  · simp [show ¬ (32 ≤ k) by omega]
  · by_cases h2 : k < 46
    · have : (0xc000c000c000c000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
      simp [this]
    · simp [bv_getLsbD_false_of_lt 14 (k - 32) ha (by omega)]

private theorem lanesOk_shl48 {a : Word} (ha : a.toNat < 16384) : LanesOk (a <<< 48) := by
  unfold LanesOk; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h1 : k < 48
  · simp [show ¬ (48 ≤ k) by omega]
  · by_cases h2 : k < 62
    · have : (0xc000c000c000c000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
      simp [this]
    · simp [bv_getLsbD_false_of_lt 14 (k - 48) ha (by omega)]

private theorem lanesOk_bit {w : Word} (hw : LanesOk w) (k : Nat) (hk : (0xc000c000c000c000#64 : Word).getLsbD k = true) :
    w.getLsbD k = false := by
  have h := congrArg (fun x : Word => x.getLsbD k) hw
  simpa [BitVec.getLsbD_and, hk] using h

private theorem lanesOk_lane0 {w : Word} (hw : LanesOk w) : ((w <<< 48) >>> 48).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h16 : k < 16
  · have hm : (0xc000c000c000c000#64 : Word).getLsbD k = true := by interval_cases k <;> decide
    have := lanesOk_bit hw k hm; simp [show 48 + k < 64 by omega, this]
  · simp [show ¬ (48 + k < 64) by omega]

private theorem lanesOk_lane1 {w : Word} (hw : LanesOk w) : ((w <<< 32) >>> 48).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h16 : k < 16
  · have hm : (0xc000c000c000c000#64 : Word).getLsbD (16 + k) = true := by interval_cases k <;> decide
    have := lanesOk_bit hw (16 + k) hm; simp [show 48 + k < 64 by omega, show 48 + k - 32 = 16 + k by omega, this]
  · simp [show ¬ (48 + k < 64) by omega]

private theorem lanesOk_lane2 {w : Word} (hw : LanesOk w) : ((w <<< 16) >>> 48).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h16 : k < 16
  · have hm : (0xc000c000c000c000#64 : Word).getLsbD (32 + k) = true := by interval_cases k <;> decide
    have := lanesOk_bit hw (32 + k) hm; simp [show 48 + k < 64 by omega, show 48 + k - 16 = 32 + k by omega, this]
  · simp [show ¬ (48 + k < 64) by omega]

private theorem lanesOk_lane3 {w : Word} (hw : LanesOk w) : (w >>> 48).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases h16 : k < 16
  · have hm : (0xc000c000c000c000#64 : Word).getLsbD (48 + k) = true := by interval_cases k <;> decide
    exact lanesOk_bit hw (48 + k) hm
  · exact BitVec.getLsbD_of_ge w (48 + k) (by omega)

private theorem bktWordOk_zero : BktWordOk 0#64 := ⟨rfl, fun h => absurd rfl h⟩

private theorem halvesOk_bit {w : Word} (hw : HalvesOk w) (k : Nat) (hk : (0xffffc000ffffc000#64 : Word).getLsbD k = true) :
    w.getLsbD k = false := by
  have h := congrArg (fun x : Word => x.getLsbD k) hw
  simpa [BitVec.getLsbD_and, hk] using h

private theorem halvesOk_lo {w : Word} (hw : HalvesOk w) : ((w <<< 32) >>> 32).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h32 : k < 32
  · have hm : (0xffffc000ffffc000#64 : Word).getLsbD k = true := by interval_cases k <;> decide
    have := halvesOk_bit hw k hm; simp [show 32 + k < 64 by omega, this]
  · simp [show ¬ (32 + k < 64) by omega]

private theorem halvesOk_hi {w : Word} (hw : HalvesOk w) : (w >>> 32).toNat < 16384 := by
  apply bv_lt_of_getLsbD_false 14; intro k hk1 hk2
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases h32 : k < 32
  · have hm : (0xffffc000ffffc000#64 : Word).getLsbD (32 + k) = true := by interval_cases k <;> decide
    exact halvesOk_bit hw (32 + k) hm
  · exact BitVec.getLsbD_of_ge w (32 + k) (by omega)

private theorem bktWordOk_mk {lo hi : Word} (hlo : lo.toNat < 16384) (hhi1 : 0 < hi.toNat) (hhi2 : hi.toNat < 16384) :
    BktWordOk (lo ||| (hi <<< 32)) := by
  constructor
  · unfold HalvesOk; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h1 : k < 14
    · have : (0xffffc000ffffc000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
      simp [this]
    · by_cases h2 : k < 32
      · simp [bv_getLsbD_false_of_lt 14 k hlo (by omega), show ¬ (32 ≤ k) by omega]
      · by_cases h3 : k < 46
        · have : (0xffffc000ffffc000#64 : Word).getLsbD k = false := by interval_cases k <;> decide
          simp [this]
        · simp [bv_getLsbD_false_of_lt 14 k hlo (by omega), bv_getLsbD_false_of_lt 14 (k - 32) hhi2 (by omega)]
  · intro _ heq
    have hhi_eq : (lo ||| (hi <<< 32)) >>> 32 = hi := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases h32 : k < 32
      · rw [bv_getLsbD_false_of_lt 14 (32 + k) hlo (by omega)]
        simp [show 32 + k < 64 by omega, show 32 + k - 32 = k by omega]
      · rw [BitVec.getLsbD_of_ge lo (32 + k) (by omega), bv_getLsbD_false_of_lt 14 k hhi2 (by omega)]
        simp [show ¬ (32 + k < 64) by omega]
    rw [hhi_eq] at heq; subst heq; simp at hhi1

private theorem bv_and_le_right (a b : Word) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- Disjoint memory safety invariant preserved across all of `ms_search` and its 17 helpers. -/
structure MsSafeMem (s : MachineState) : Prop where
  tab : MsTabAt s 0xfffd80#64 3
  ra : s.getMem 0xfffcf0#64 = 0x1008#64
  tb : s.getMem 0xfffd58#64 = 0xfffd80#64
  st0 : ∀ j < 824, (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat < 15360
  st16 : ∀ j < 824, (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 16))).toNat < 16384
  st24 : ∀ j < 824, (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 24))).toNat < 16384
  hd : ∀ a : Word, 0x118000 ≤ a.toNat → a.toNat < 0x146000 → a.toNat % 8 = 0 → (s.getMem a).toNat < 15360
  nx : ∀ a : Word, 0x172000 ≤ a.toNat → a.toNat < 0x190000 → a.toNat % 8 = 0 → (s.getMem a).toNat < 15360
  ent : ∀ a : Word, 0x190000 ≤ a.toNat → a.toNat < 0x58c000 → a.toNat % 24 = 8 → LanesOk (s.getMem a)
  bkt : ∀ a : Word, 0x5b8000 ≤ a.toNat → a.toNat < 0xdd3000 → a.toNat % 8 = 0 → BktWordOk (s.getMem a)

/-- Constant callee-saved registers throughout `ms_search`. -/
structure MsEnv (s : MachineState) : Prop where
  sp : s.getReg .x2 = 0xfffcf0#64
  x18 : s.getReg .x18 = 0#64
  x19 : s.getReg .x19 = 0x50000#64
  x20 : s.getReg .x20 = 412#64
  x21 : s.getReg .x21 = 5#64
  x22 : s.getReg .x22 = 0x110000#64
  x23 : s.getReg .x23 = 0#64

/-- Node index `i` (`1 ≤ i < 824`) and its corresponding row pointer `x9`. -/
def AtNode (i : Nat) (s : MachineState) : Prop :=
  s.getReg .x8 = BitVec.ofNat 64 i ∧ s.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i)

private theorem MsEnv.of_regs {s t : MachineState} (e : MsEnv s)
    (h2 : t.getReg .x2 = s.getReg .x2) (h18 : t.getReg .x18 = s.getReg .x18)
    (h19 : t.getReg .x19 = s.getReg .x19) (h20 : t.getReg .x20 = s.getReg .x20)
    (h21 : t.getReg .x21 = s.getReg .x21) (h22 : t.getReg .x22 = s.getReg .x22)
    (h23 : t.getReg .x23 = s.getReg .x23) : MsEnv t :=
  ⟨h2.trans e.sp, h18.trans e.x18, h19.trans e.x19, h20.trans e.x20, h21.trans e.x21, h22.trans e.x22, h23.trans e.x23⟩

private theorem MsEnv.of_preserved {clob : List Reg} {s t : MachineState} (e : MsEnv s)
    (hr : RegsPreserved clob s t)
    (h2 : .x2 ∉ clob) (h18 : .x18 ∉ clob) (h19 : .x19 ∉ clob)
    (h20 : .x20 ∉ clob) (h21 : .x21 ∉ clob) (h22 : .x22 ∉ clob) (h23 : .x23 ∉ clob) : MsEnv t :=
  e.of_regs (hr .x2 h2) (hr .x18 h18) (hr .x19 h19) (hr .x20 h20) (hr .x21 h21) (hr .x22 h22) (hr .x23 h23)

private theorem MsSafeMem.of_mem_eq {s t : MachineState} (m : MsSafeMem s) (heq : ∀ a, t.getMem a = s.getMem a) :
    MsSafeMem t :=
  ⟨fun k hk => (heq _).trans (m.tab k hk), (heq _).trans m.ra, (heq _).trans m.tb,
   fun j hj => by rw [heq]; exact m.st0 j hj,
   fun j hj => by rw [heq]; exact m.st16 j hj,
   fun j hj => by rw [heq]; exact m.st24 j hj,
   fun a h1 h2 h8 => by rw [heq]; exact m.hd a h1 h2 h8,
   fun a h1 h2 h8 => by rw [heq]; exact m.nx a h1 h2 h8,
   fun a h1 h2 h24 => by rw [heq]; exact m.ent a h1 h2 h24,
   fun a h1 h2 h8 => by rw [heq]; exact m.bkt a h1 h2 h8⟩

/-- Writing to any scratch address outside all `MsSafeMem` regions preserves `MsSafeMem`. -/
private theorem MsSafeMem.of_scratch {s t : MachineState} (m : MsSafeMem s)
    (h : ∀ a : Word,
      (0x110000 ≤ a.toNat ∧ a.toNat < 0x146000) ∨
      (0x172000 ≤ a.toNat ∧ a.toNat < 0x58c000) ∨
      (0x5b8000 ≤ a.toNat ∧ a.toNat < 0xdd3000) ∨
      a.toNat = 0xfffcf0 ∨ a.toNat = 0xfffd58 ∨ 0xfffd80 ≤ a.toNat →
      t.getMem a = s.getMem a) : MsSafeMem t := by
  refine ⟨fun k hk => (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      have hk' : k < 80 := hk
      simp only [wadd, wof, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]; omega))))))).trans (m.tab k hk),
    (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans m.ra,
    (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans m.tb,
    fun j hj => by
      rw [h _ (Or.inl (by simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega))]
      exact m.st0 j hj,
    fun j hj => by
      rw [h _ (Or.inl (by simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega))]
      exact m.st16 j hj,
    fun j hj => by
      rw [h _ (Or.inl (by simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega))]
      exact m.st24 j hj,
    fun a h1 h2 h8 => by rw [h _ (Or.inl (by omega))]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [h _ (Or.inr (Or.inl (by omega)))]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [h _ (Or.inr (Or.inl (by omega)))]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [h _ (Or.inr (Or.inr (Or.inl (by omega))))]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.row_get {s : MachineState} (m : MsSafeMem s) {d j : Nat} (hd : d ≤ 9) (hj : j < 8) :
    s.getMem ((0xfffd80#64 + BitVec.ofNat 64 (64 * d)) + BitVec.ofNat 64 (8 * j)) = rowW d j := by
  have heq : (0xfffd80#64 + BitVec.ofNat 64 (64 * d)) + BitVec.ofNat 64 (8 * j) =
      0xfffd80#64 + BitVec.ofNat 64 (8 * (8 * d + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  rw [heq]
  have h := m.tab (8 * d + j) (by show 8 * d + j < 80; omega)
  unfold rowW; rwa [show msOffset 3 + (8 * d + j) = 240 + 8 * d + j by show 240 + (8 * d + j) = 240 + 8 * d + j; omega] at h

private theorem MsSafeMem.row_next_get {s : MachineState} (m : MsSafeMem s) {d j : Nat} (hd : d ≤ 8) (hj : j < 8) :
    s.getMem ((0xfffd80#64 + BitVec.ofNat 64 (64 * d)) + BitVec.ofNat 64 (64 + 8 * j)) = rowW (d + 1) j := by
  have heq : (0xfffd80#64 + BitVec.ofNat 64 (64 * d)) + BitVec.ofNat 64 (64 + 8 * j) =
      0xfffd80#64 + BitVec.ofNat 64 (8 * (8 * (d + 1) + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  rw [heq]
  have h := m.tab (8 * (d + 1) + j) (by show 8 * (d + 1) + j < 80; omega)
  unfold rowW; rwa [show msOffset 3 + (8 * (d + 1) + j) = 240 + 8 * (d + 1) + j by show 240 + (8 * (d + 1) + j) = 240 + 8 * (d + 1) + j; omega] at h

private theorem MsSafeMem.of_set_st0 {s t : MachineState} (m : MsSafeMem s) {j : Nat} (hj : j < 824)
    {v : Word} (hv : v.toNat < 15360)
    (hm : ∀ a, t.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * j) then v else s.getMem a) :
    MsSafeMem t := by
  have ha : (0x110000#64 + BitVec.ofNat 64 (32 * j)).toNat = 0x110000 + 32 * j := by
    simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof, ha] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.tb,
    fun k hk => by rw [hm]; split_ifs; exact hv; exact m.st0 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st16 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_st8 {s t : MachineState} (m : MsSafeMem s) {j : Nat} (hj : j < 824)
    {v : Word}
    (hm : ∀ a, t.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 8) then v else s.getMem a) :
    MsSafeMem t := by
  have ha : (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)).toNat = 0x110000 + 32 * j + 8 := by
    simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof, ha] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.tb,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st0 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st16 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_st16 {s t : MachineState} (m : MsSafeMem s) {j : Nat} (hj : j < 824)
    {v : Word} (hv : v.toNat < 16384)
    (hm : ∀ a, t.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 16) then v else s.getMem a) :
    MsSafeMem t := by
  have ha : (0x110000#64 + BitVec.ofNat 64 (32 * j + 16)).toNat = 0x110000 + 32 * j + 16 := by
    simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof, ha] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.tb,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st0 k hk,
    fun k hk => by rw [hm]; split_ifs; exact hv; exact m.st16 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_st24 {s t : MachineState} (m : MsSafeMem s) {j : Nat} (hj : j < 824)
    {v : Word} (hv : v.toNat < 16384)
    (hm : ∀ a, t.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 24) then v else s.getMem a) :
    MsSafeMem t := by
  have ha : (0x110000#64 + BitVec.ofNat 64 (32 * j + 24)).toNat = 0x110000 + 32 * j + 24 := by
    simp only [wadd, wof, show (0x110000#64 : Word).toNat = 0x110000 from rfl]; omega
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof, ha] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; rw [ha] at this; simp at this; omega)]; exact m.tb,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st0 k hk,
    fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof, ha] at this; omega)]
      exact m.st16 k hk,
    fun k hk => by rw [hm]; split_ifs; exact hv; exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e, ha] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_hd {s t : MachineState} (m : MsSafeMem s) {p v : Word}
    (hp1 : 0x118000 ≤ p.toNat) (hp2 : p.toNat < 0x146000) (hv : v.toNat < 15360)
    (hm : ∀ a, t.getMem a = if a = p then v else s.getMem a) : MsSafeMem t := by
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.tb,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st0 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st16 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm]; split_ifs; exact hv; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_nx {s t : MachineState} (m : MsSafeMem s) {p v : Word}
    (hp1 : 0x172000 ≤ p.toNat) (hp2 : p.toNat < 0x190000) (hv : v.toNat < 15360)
    (hm : ∀ a, t.getMem a = if a = p then v else s.getMem a) : MsSafeMem t := by
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.tb,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st0 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st16 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm]; split_ifs; exact hv; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_ent {s t : MachineState} (m : MsSafeMem s) {p v : Word}
    (hp1 : 0x190000 ≤ p.toNat) (hp2 : p.toNat < 0x58c000) (hv : p.toNat % 24 = 8 → LanesOk v)
    (hm : ∀ a, t.getMem a = if a = p then v else s.getMem a) : MsSafeMem t := by
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.tb,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st0 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st16 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm]; split_ifs with e; exact hv (e ▸ h24); exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h1; omega)]; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_bkt {s t : MachineState} (m : MsSafeMem s) {p v : Word}
    (hp1 : 0x5b8000 ≤ p.toNat) (hp2 : p.toNat < 0xdd3000) (hv : BktWordOk v)
    (hm : ∀ a, t.getMem a = if a = p then v else s.getMem a) : MsSafeMem t := by
  refine ⟨fun k hk => by
      rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; have hk' : k < 80 := hk; simp only [wadd, wof] at this; omega)]
      exact m.tab k hk,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.ra,
    by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; exact m.tb,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st0 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st16 k hk,
    fun k hk => by rw [hm, if_neg (by intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)]; exact m.st24 k hk,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.hd a h1 h2 h8,
    fun a h1 h2 h8 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.nx a h1 h2 h8,
    fun a h1 h2 h24 => by rw [hm, if_neg (by intro e; rw [e] at h2; omega)]; exact m.ent a h1 h2 h24,
    fun a h1 h2 h8 => by rw [hm]; split_ifs; exact hv; exact m.bkt a h1 h2 h8⟩

private theorem MsSafeMem.of_set_mem {s t : MachineState} (m : MsSafeMem s)
    (hstep : ∀ a : Word, t.getMem a = s.getMem a ∨
      (∃ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j) ∧ (t.getMem a).toNat < 15360) ∨
      (∃ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) ∨
      (∃ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 16) ∧ (t.getMem a).toNat < 16384) ∨
      (∃ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 24) ∧ (t.getMem a).toNat < 16384) ∨
      (0x118000 ≤ a.toNat ∧ a.toNat < 0x146000 ∧ (t.getMem a).toNat < 15360) ∨
      (0x172000 ≤ a.toNat ∧ a.toNat < 0x190000 ∧ (t.getMem a).toNat < 15360) ∨
      (0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000 ∧ (a.toNat % 24 = 8 → LanesOk (t.getMem a))) ∨
      (0x5b8000 ≤ a.toNat ∧ a.toNat < 0xdd3000 ∧ BktWordOk (t.getMem a)) ∨
      (a.toNat < 0x110000 ∨ (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) ∨
        (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) ∨
        (0xdd3000 ≤ a.toNat ∧ a.toNat < 0xfffd80 ∧ a.toNat ≠ 0xfffcf0 ∧ a.toNat ≠ 0xfffd58))) :
    MsSafeMem t := by
  have hdisj : ∀ (a : Word),
      (∀ k < 80, a = 0xfffd80#64 + BitVec.ofNat 64 (8 * k) → t.getMem a = s.getMem a) ∧
      (a = 0xfffcf0#64 → t.getMem a = s.getMem a) ∧
      (a = 0xfffd58#64 → t.getMem a = s.getMem a) ∧
      (∀ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j) → (t.getMem a).toNat < 15360) ∧
      (∀ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 16) → (t.getMem a).toNat < 16384) ∧
      (∀ j < 824, a = 0x110000#64 + BitVec.ofNat 64 (32 * j + 24) → (t.getMem a).toNat < 16384) ∧
      (0x118000 ≤ a.toNat → a.toNat < 0x146000 → a.toNat % 8 = 0 → (t.getMem a).toNat < 15360) ∧
      (0x172000 ≤ a.toNat → a.toNat < 0x190000 → a.toNat % 8 = 0 → (t.getMem a).toNat < 15360) ∧
      (0x190000 ≤ a.toNat → a.toNat < 0x58c000 → a.toNat % 24 = 8 → LanesOk (t.getMem a)) ∧
      (0x5b8000 ≤ a.toNat → a.toNat < 0xdd3000 → a.toNat % 8 = 0 → BktWordOk (t.getMem a)) := by
    intro a
    rcases hstep a with heq | ⟨j0, hj0, ha, hv⟩ | ⟨j0, hj0, ha⟩ | ⟨j0, hj0, ha, hv⟩ | ⟨j0, hj0, ha, hv⟩ |
        ⟨h1, h2, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h1, h2, hv⟩ | hsc
    · exact ⟨fun _ _ _ => heq, fun _ => heq, fun _ => heq,
        fun j hj ha => by rw [heq, ha]; exact m.st0 j hj,
        fun j hj ha => by rw [heq, ha]; exact m.st16 j hj,
        fun j hj ha => by rw [heq, ha]; exact m.st24 j hj,
        fun h1 h2 h8 => by rw [heq]; exact m.hd a h1 h2 h8,
        fun h1 h2 h8 => by rw [heq]; exact m.nx a h1 h2 h8,
        fun h1 h2 h24 => by rw [heq]; exact m.ent a h1 h2 h24,
        fun h1 h2 h8 => by rw [heq]; exact m.bkt a h1 h2 h8⟩
    · have hat : a.toNat = 0x110000 + 32 * j0 := by rw [ha]; simp only [wadd, wof]; omega
      exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun _ _ _ => hv,
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega⟩
    · have hat : a.toNat = 0x110000 + 32 * j0 + 8 := by rw [ha]; simp only [wadd, wof]; omega
      exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega⟩
    · have hat : a.toNat = 0x110000 + 32 * j0 + 16 := by rw [ha]; simp only [wadd, wof]; omega
      exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun _ _ _ => hv,
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega⟩
    · have hat : a.toNat = 0x110000 + 32 * j0 + 24 := by rw [ha]; simp only [wadd, wof]; omega
      exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by rw [hat]; simp only [wadd, wof]; omega),
        fun _ _ _ => hv,
        fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega, fun h1 _ _ => by omega⟩
    · exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun _ _ _ => hv, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
    · exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun _ _ _ => by omega, fun _ _ _ => hv, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
    · exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ h24 => hv h24, fun _ _ _ => by omega⟩
    · exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => hv⟩
    · exact ⟨fun k hk h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun h => absurd (congrArg BitVec.toNat h) (by simp; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun j hj h => absurd (congrArg BitVec.toNat h) (by simp only [wadd, wof]; omega),
        fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  exact ⟨fun k hk => ((hdisj _).1 k hk rfl).trans (m.tab k hk),
    ((hdisj _).2.1 rfl).trans m.ra,
    ((hdisj _).2.2.1 rfl).trans m.tb,
    fun j hj => (hdisj _).2.2.2.1 j hj rfl,
    fun j hj => (hdisj _).2.2.2.2.1 j hj rfl,
    fun j hj => (hdisj _).2.2.2.2.2.1 j hj rfl,
    fun a h1 h2 h8 => (hdisj a).2.2.2.2.2.2.1 h1 h2 h8,
    fun a h1 h2 h8 => (hdisj a).2.2.2.2.2.2.2.1 h1 h2 h8,
    fun a h1 h2 h24 => (hdisj a).2.2.2.2.2.2.2.2.1 h1 h2 h24,
    fun a h1 h2 h8 => (hdisj a).2.2.2.2.2.2.2.2.2 h1 h2 h8⟩

private theorem sh_1  : ((1#64 : Word).toNat % 64) = 1 := by decide
private theorem sh_3  : ((3#64 : Word).toNat % 64) = 3 := by decide
private theorem sh_5  : ((5#64 : Word).toNat % 64) = 5 := by decide
private theorem sh_16 : ((16#64 : Word).toNat % 64) = 16 := by decide
private theorem sh_32 : ((32#64 : Word).toNat % 64) = 32 := by decide
private theorem sh_48 : ((48#64 : Word).toNat % 64) = 48 := by decide

private theorem if_ne_hbuf {a c v w : Word}
    (ha : ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040))
    (hc : 0x1000 ≤ c.toNat ∧ c.toNat < 0x1040) :
    (if a = c then v else w) = w :=
  if_neg fun (he : a = c) => ha (he ▸ hc)

private theorem shl24 (n : Nat) (_hn : n < 16384) :
    ((BitVec.ofNat 64 n <<< 1) + BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, wof, Nat.shiftLeft_eq]; omega

private theorem shl96 (n : Nat) (hn : n < 412) :
    (((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< ((1#64).toNat % 64))) <<< ((5#64).toNat % 64)) + 0x70000#64).toNat = 0x70000 + 96 * n := by
  rw [sh_1, sh_5]; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega

private theorem shl3_8 (n : Nat) (_hn : n < 16384) :
    (BitVec.ofNat 64 n <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (8 * n) := by
  rw [sh_3]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega

private theorem align8_safe {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat < MEMORY_BYTES)
    (hs : a.toNat < VM_LO ∨ VM_HI ≤ a.toNat) : safeAccessValid a 8 = true :=
  safeAccessValid_of_nat a 8 (by have : MEMORY_BYTES = 16777216 := rfl; omega) h8 hs

private theorem align8_add_safe {x : Word} {base k : Nat} (hx : x.toNat = base)
    (h8 : (base + k) % 8 = 0) (hlo : base + k < VM_LO) :
    safeAccessValid (x + BitVec.ofNat 64 k) 8 = true := by
  have hlt : base + k < 2 ^ 64 := by have : VM_LO = 0xfd0000 := rfl; omega
  have hto : (x + BitVec.ofNat 64 k).toNat = base + k := by
    rw [wadd, hx, wof, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  exact align8_safe (by rw [hto]; exact h8)
    (by rw [hto]; have : VM_LO = 0xfd0000 := rfl; have : MEMORY_BYTES = 0x1000000 := rfl; omega)
    (Or.inl (by rw [hto]; exact hlo))

private theorem eb_addr_props {i k o : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824) (hk : k < 16384)
    (ho : o = 0 ∨ o = 8 ∨ o = 16) :
    let a := ebOf i + BitVec.ofNat 64 (24 * k + o)
    a.toNat = (ebOf i).toNat + 24 * k + o ∧
    0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000 ∧ a.toNat % 8 = 0 ∧
    (o = 16 → a.toNat % 24 = 8) ∧ (o = 0 ∨ o = 8 → a.toNat % 24 ≠ 8) := by
  have hb := row_bounds.2.1 i hi1 hi2
  have hto : (ebOf i + BitVec.ofNat 64 (24 * k + o)).toNat = (ebOf i).toNat + 24 * k + o := by
    simp only [wadd, wof]; omega
  refine ⟨hto, by omega, by omega, by omega, fun h => by omega, fun h => by rcases h with rfl | rfl <;> omega⟩

/-! ### Part 2: Safety Proofs for All 17 `ms_search` Helper Functions -/

-- #### 2a. `ms_go` (4 entry points: `+0, +4, +8, +12`)
shrincs_block go0A := symRun {} ((CODE_ms_go.drop 0).take 2) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 0) 6
shrincs_block go0B := symRun {} ((CODE_ms_go.drop 2).take 2) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 8) 6
shrincs_block go1A := symRun {} ((CODE_ms_go.drop 4).take 3) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 16) 6
shrincs_block go1B := symRun {} ((CODE_ms_go.drop 7).take 1) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 28) 6
shrincs_block go2A := symRun {} ((CODE_ms_go.drop 8).take 3) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 32) 6
shrincs_block go2B := symRun {} ((CODE_ms_go.drop 11).take 1) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 44) 6
shrincs_block go3A := symRun {} ((CODE_ms_go.drop 12).take 2) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 48) 6
shrincs_block go3B := symRun {} ((CODE_ms_go.drop 14).take 2) ((KG_PC_ms_search - 64#64) + BitVec.ofNat 64 56) 6

private theorem go0_psteps {s : MachineState} (hpc : s.pc = KG_PC_ms_search - 64#64)
    (e : MsEnv s) (m : MsSafeMem s) (h9 : s.getReg .x9 = 0xfffd80#64) :
    ∃ t, PSteps kgGuestImage LivePC s 4 4 t ∧ t.pc = MS 68 ∧ MsEnv t ∧ MsSafeMem t ∧
      RegsPreserved [.x5] s t ∧
      t.getMem 0x50058#64 = s.getReg .x10 ∧
      (∀ a, a ≠ 0x50058#64 → t.getMem a = s.getMem a) := by
  have hrow0 : s.getMem (0xfffd80#64 + 24#64) = 0#64 := by
    simpa using (m.row_get (d := 0) (j := 3) (by decide) (by decide)).trans row_bounds.1.1
  have sA := symRun_psteps_sound go0A (CodeAt.sub codeAt_go 0 2 (by decide))
    (live_take (live_go 0 2 (by decide))) s (hpc.trans (by decide))
    (by simp only [Result.obligsSafe, go0A.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9]; decide) (by decide +kernel)
  set t1 := go0A.res.toState s with ht1
  have rA : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
  have mA : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = (KG_PC_ms_search - 64#64) + 8#64 := by
    simp only [ht1, Result.toState_pc, go0A.res, E.eval, BinOp.eval, CmpOp.eval, h9, hrow0]; decide
  have h19_1 : t1.getReg .x19 = 0x50000#64 := (rA .x19 (by decide)).trans e.x19
  have sB := symRun_psteps_sound go0B (CodeAt.sub codeAt_go 2 2 (by decide))
    (live_take (live_go 2 2 (by decide))) t1 p1
    (by simp only [Result.obligsSafe, go0B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h19_1]; decide) (by decide +kernel)
  set t := go0B.res.toState t1 with ht
  have rB : ∀ r, t.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
  have r : RegsPreserved [.x5] s t := fun reg hr => (rB reg).trans (rA reg hr)
  have hm : ∀ a, t.getMem a = if a = 0x50058#64 then s.getReg .x10 else s.getMem a := fun a => by
    simp only [ht, Result.toState, SymState.toState_getMem, go0B.res, memEval, Addr.eval, E.eval, h19_1, rA .x10 (by decide), mA]; rfl
  refine ⟨t, sA.trans sB, by simp only [ht, Result.toState_pc, go0B.res, E.eval]; decide,
    e.of_preserved r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    m.of_scratch (fun a ha => by rw [hm, if_neg (by intro he; rw [he] at ha; simp at ha)]), r,
    by rw [hm, if_pos rfl], fun a hne => by rw [hm, if_neg hne]⟩

private theorem go1_psteps {s : MachineState} (hpc : s.pc = (KG_PC_ms_search - 64#64) + 16#64)
    (e : MsEnv s) (m : MsSafeMem s) :
    ∃ t, PSteps kgGuestImage LivePC s 4 4 t ∧ t.pc = MS 117 ∧ t.getReg .x9 = 0xfffd80#64 ∧
      MsEnv t ∧ MsSafeMem t ∧ RegsPreserved [.x5, .x9] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have htb : s.getMem (0xfffcf0#64 + 104#64) = 0xfffd80#64 := m.tb
  have hrow0 : s.getMem (0xfffd80#64 + 24#64) = 0#64 := by
    simpa using (m.row_get (d := 0) (j := 3) (by decide) (by decide)).trans row_bounds.1.1
  have sA := symRun_psteps_sound go1A (CodeAt.sub codeAt_go 4 3 (by decide))
    (live_take (live_go 4 3 (by decide))) s hpc
    (by simp only [Result.obligsSafe, go1A.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e.sp, htb]; decide) (by decide +kernel)
  set t1 := go1A.res.toState s with ht1
  have rA : RegsPreserved [.x5, .x9] s t1 := SymState.regsPreserved rfl s _
  have mA : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = (KG_PC_ms_search - 64#64) + 28#64 := by
    simp only [ht1, Result.toState_pc, go1A.res, E.eval, BinOp.eval, CmpOp.eval, e.sp, htb, hrow0]; decide
  have sB := symRun_psteps_sound go1B (CodeAt.sub codeAt_go 7 1 (by decide))
    (live_take (live_go 7 1 (by decide))) t1 p1 trivial (by decide +kernel)
  set t := go1B.res.toState t1 with ht
  have rB : ∀ r, t.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
  have r : RegsPreserved [.x5, .x9] s t := fun reg hr => (rB reg).trans (rA reg hr)
  have hm : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (mA a)
  refine ⟨t, sA.trans sB, by simp only [ht, Result.toState_pc, go1B.res, E.eval]; decide,
    (rB .x9).trans (by simp only [ht1, Result.toState_getReg, go1A.res, RegFile.get, E.eval, BinOp.eval, e.sp, htb]),
    e.of_preserved r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    m.of_mem_eq hm, r, hm⟩

private theorem go2_psteps {s : MachineState} (hpc : s.pc = (KG_PC_ms_search - 64#64) + 32#64)
    (e : MsEnv s) (m : MsSafeMem s) :
    ∃ t, PSteps kgGuestImage LivePC s 4 4 t ∧ t.pc = MS 83 ∧ t.getReg .x9 = 0xfffd80#64 ∧
      MsEnv t ∧ MsSafeMem t ∧ RegsPreserved [.x5, .x9] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have htb : s.getMem (0xfffcf0#64 + 104#64) = 0xfffd80#64 := m.tb
  have hrow0 : s.getMem (0xfffd80#64 + 24#64) = 0#64 := by
    simpa using (m.row_get (d := 0) (j := 3) (by decide) (by decide)).trans row_bounds.1.1
  have sA := symRun_psteps_sound go2A (CodeAt.sub codeAt_go 8 3 (by decide))
    (live_take (live_go 8 3 (by decide))) s hpc
    (by simp only [Result.obligsSafe, go2A.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, e.sp, htb]; decide) (by decide +kernel)
  set t1 := go2A.res.toState s with ht1
  have rA : RegsPreserved [.x5, .x9] s t1 := SymState.regsPreserved rfl s _
  have mA : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = (KG_PC_ms_search - 64#64) + 44#64 := by
    simp only [ht1, Result.toState_pc, go2A.res, E.eval, BinOp.eval, CmpOp.eval, e.sp, htb, hrow0]; decide
  have sB := symRun_psteps_sound go2B (CodeAt.sub codeAt_go 11 1 (by decide))
    (live_take (live_go 11 1 (by decide))) t1 p1 trivial (by decide +kernel)
  set t := go2B.res.toState t1 with ht
  have rB : ∀ r, t.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
  have r : RegsPreserved [.x5, .x9] s t := fun reg hr => (rB reg).trans (rA reg hr)
  have hm : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (mA a)
  refine ⟨t, sA.trans sB, by simp only [ht, Result.toState_pc, go2B.res, E.eval]; decide,
    (rB .x9).trans (by simp only [ht1, Result.toState_getReg, go2A.res, RegFile.get, E.eval, BinOp.eval, e.sp, htb]),
    e.of_preserved r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    m.of_mem_eq hm, r, hm⟩

private theorem go3_psteps {s : MachineState} (hpc : s.pc = (KG_PC_ms_search - 64#64) + 48#64)
    (e : MsEnv s) (m : MsSafeMem s) (h9 : s.getReg .x9 = 0xfffd80#64) :
    ∃ t, PSteps kgGuestImage LivePC s 4 4 t ∧ t.pc = MS 313 ∧
      t.getReg .x6 = BitVec.ofNat 64 (shiftOf 2) ∧
      MsEnv t ∧ MsSafeMem t ∧ RegsPreserved [.x5, .x6] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hrow0 : s.getMem (0xfffd80#64 + 24#64) = 0#64 := by
    simpa using (m.row_get (d := 0) (j := 3) (by decide) (by decide)).trans row_bounds.1.1
  have hsh : s.getMem (0xfffd80#64 + 104#64) = BitVec.ofNat 64 (shiftOf 2) := by
    simpa using (m.row_next_get (d := 0) (j := 5) (by decide) (by decide)).trans row_bounds.1.2.2.1
  have sA := symRun_psteps_sound go3A (CodeAt.sub codeAt_go 12 2 (by decide))
    (live_take (live_go 12 2 (by decide))) s hpc
    (by simp only [Result.obligsSafe, go3A.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9]; decide) (by decide +kernel)
  set t1 := go3A.res.toState s with ht1
  have rA : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
  have mA : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = (KG_PC_ms_search - 64#64) + 56#64 := by
    simp only [ht1, Result.toState_pc, go3A.res, E.eval, BinOp.eval, CmpOp.eval, h9, hrow0]; decide
  have h9_1 : t1.getReg .x9 = 0xfffd80#64 := (rA .x9 (by decide)).trans h9
  have sB := symRun_psteps_sound go3B (CodeAt.sub codeAt_go 14 2 (by decide))
    (live_take (live_go 14 2 (by decide))) t1 p1
    (by simp only [Result.obligsSafe, go3B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_1]; decide) (by decide +kernel)
  set t := go3B.res.toState t1 with ht
  have rB : RegsPreserved [.x6] t1 t := SymState.regsPreserved rfl t1 _
  have r : RegsPreserved [.x5, .x6] s t := fun reg hr => (rB reg (by simp at hr ⊢; exact hr.2)).trans (rA reg (by simp at hr ⊢; exact hr.1))
  have hm : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (mA a)
  refine ⟨t, sA.trans sB, by simp only [ht, Result.toState_pc, go3B.res, E.eval]; decide,
    by simp only [ht, Result.toState_getReg, go3B.res, RegFile.get, E.eval, BinOp.eval, h9_1, mA, hsh],
    e.of_preserved r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    m.of_mem_eq hm, r, hm⟩

-- #### 2b. `ms_fix` (9 entry points `0x1744..0x1764` -> `0x254c..0x2730`)
shrincs_block f1Jmp  := symRun {} ((CODE_ms_htip.drop 15).take 1) (MS 411) 5
shrincs_block f2Jmp  := symRun {} ((CODE_ms_htip.drop 16).take 1) (MS 412) 5
shrincs_block f3Jmp  := symRun {} ((CODE_ms_htip.drop 17).take 1) (MS 413) 5
shrincs_block f4Jmp  := symRun {} ((CODE_ms_htip.drop 18).take 1) (MS 414) 5
shrincs_block f5Jmp  := symRun {} ((CODE_ms_htip.drop 19).take 1) (MS 415) 5
shrincs_block f6Jmp  := symRun {} ((CODE_ms_htip.drop 20).take 1) (MS 416) 5
shrincs_block f7Jmp  := symRun {} ((CODE_ms_htip.drop 21).take 1) (MS 417) 5
shrincs_block f8Jmp  := symRun {} ((CODE_ms_htip.drop 22).take 1) (MS 418) 5
shrincs_block f9Jmp  := symRun {} ((CODE_ms_htip.drop 23).take 1) (MS 419) 5

shrincs_block fix1A1 := symRun {} ((CODE_ms_fix.drop 6).take 2) (KG_PC_ms_fix + 24#64) 6
shrincs_block fix1A2 := symRun {} ((CODE_ms_fix.drop 8).take 3) (KG_PC_ms_fix + 32#64) 6
shrincs_block fix1A3 := symRun {} ((CODE_ms_fix.drop 11).take 2) (KG_PC_ms_fix + 44#64) 10
shrincs_block fix1B  := symRun {} ((CODE_ms_fix.drop 13).take 2) (KG_PC_ms_fix + 52#64) 6
shrincs_block fix1C  := symRun {} ((CODE_ms_fix.drop 20).take 2) (KG_PC_ms_fix + 80#64) 6

shrincs_block fix2A1 := symRun {} ((CODE_ms_fix.drop 22).take 2) (KG_PC_ms_fix + 88#64) 6
shrincs_block fix2A2 := symRun {} ((CODE_ms_fix.drop 24).take 3) (KG_PC_ms_fix + 96#64) 6
shrincs_block fix2A3 := symRun {} ((CODE_ms_fix.drop 27).take 2) (KG_PC_ms_fix + 108#64) 10
shrincs_block fix2B  := symRun {} ((CODE_ms_fix.drop 29).take 2) (KG_PC_ms_fix + 116#64) 6
shrincs_block fix2C  := symRun {} ((CODE_ms_fix.drop 36).take 2) (KG_PC_ms_fix + 144#64) 6

shrincs_block fix3A1 := symRun {} ((CODE_ms_fix.drop 38).take 2) (KG_PC_ms_fix + 152#64) 6
shrincs_block fix3A2 := symRun {} ((CODE_ms_fix.drop 40).take 3) (KG_PC_ms_fix + 160#64) 6
shrincs_block fix3A3 := symRun {} ((CODE_ms_fix.drop 43).take 2) (KG_PC_ms_fix + 172#64) 10
shrincs_block fix3B  := symRun {} ((CODE_ms_fix.drop 45).take 2) (KG_PC_ms_fix + 180#64) 6
shrincs_block fix3C  := symRun {} ((CODE_ms_fix.drop 52).take 2) (KG_PC_ms_fix + 208#64) 6

shrincs_block fix4A1 := symRun {} ((CODE_ms_fix.drop 54).take 2) (KG_PC_ms_fix + 216#64) 6
shrincs_block fix4A2 := symRun {} ((CODE_ms_fix.drop 56).take 3) (KG_PC_ms_fix + 224#64) 6
shrincs_block fix4A3 := symRun {} ((CODE_ms_fix.drop 59).take 2) (KG_PC_ms_fix + 236#64) 10
shrincs_block fix4B  := symRun {} ((CODE_ms_fix.drop 61).take 2) (KG_PC_ms_fix + 244#64) 6
shrincs_block fix4C  := symRun {} ((CODE_ms_fix.drop 68).take 2) (KG_PC_ms_fix + 272#64) 6

shrincs_block fix5A1 := symRun {} ((CODE_ms_fix.drop 70).take 2) (KG_PC_ms_fix + 280#64) 6
shrincs_block fix5A2 := symRun {} ((CODE_ms_fix.drop 72).take 3) (KG_PC_ms_fix + 288#64) 6
shrincs_block fix5A3 := symRun {} ((CODE_ms_fix.drop 75).take 2) (KG_PC_ms_fix + 300#64) 10
shrincs_block fix5B  := symRun {} ((CODE_ms_fix.drop 77).take 2) (KG_PC_ms_fix + 308#64) 6

shrincs_block fix6A1 := symRun {} ((CODE_ms_fix.drop 79).take 2) (KG_PC_ms_fix + 316#64) 6
shrincs_block fix6A2 := symRun {} ((CODE_ms_fix.drop 81).take 3) (KG_PC_ms_fix + 324#64) 6
shrincs_block fix6A3 := symRun {} ((CODE_ms_fix.drop 84).take 5) (KG_PC_ms_fix + 336#64) 10
shrincs_block fix6B  := symRun {} ((CODE_ms_fix.drop 89).take 2) (KG_PC_ms_fix + 356#64) 6

shrincs_block fix7A1 := symRun {} ((CODE_ms_fix.drop 91).take 2) (KG_PC_ms_fix + 364#64) 6
shrincs_block fix7A2 := symRun {} ((CODE_ms_fix.drop 93).take 3) (KG_PC_ms_fix + 372#64) 6
shrincs_block fix7A3 := symRun {} ((CODE_ms_fix.drop 96).take 5) (KG_PC_ms_fix + 384#64) 10
shrincs_block fix7B  := symRun {} ((CODE_ms_fix.drop 101).take 2) (KG_PC_ms_fix + 404#64) 6

shrincs_block fix8A1 := symRun {} ((CODE_ms_fix.drop 103).take 2) (KG_PC_ms_fix + 412#64) 6
shrincs_block fix8A2 := symRun {} ((CODE_ms_fix.drop 105).take 3) (KG_PC_ms_fix + 420#64) 6
shrincs_block fix8A3 := symRun {} ((CODE_ms_fix.drop 108).take 5) (KG_PC_ms_fix + 432#64) 10
shrincs_block fix8B  := symRun {} ((CODE_ms_fix.drop 113).take 2) (KG_PC_ms_fix + 452#64) 6

shrincs_block fix9A1 := symRun {} ((CODE_ms_fix.drop 115).take 2) (KG_PC_ms_fix + 460#64) 6
shrincs_block fix9A2 := symRun {} ((CODE_ms_fix.drop 117).take 3) (KG_PC_ms_fix + 468#64) 6
shrincs_block fix9A3 := symRun {} ((CODE_ms_fix.drop 120).take 6) (KG_PC_ms_fix + 480#64) 10
shrincs_block fix9B  := symRun {} ((CODE_ms_fix.drop 126).take 2) (KG_PC_ms_fix + 504#64) 6

private theorem sltiu_range (i lo len : Nat) (hi : i < 2 ^ 64) (hlo0 : 0 < lo) (hsum : lo + len < 2 ^ 64) :
    ((BitVec.ofNat 64 i + BitVec.ofNat 64 (2 ^ 64 - lo)).toNat < len) ↔ (lo ≤ i ∧ i < lo + len) := by
  have hto : (BitVec.ofNat 64 i + BitVec.ofNat 64 (2 ^ 64 - lo)).toNat = (i + (2 ^ 64 - lo)) % 2 ^ 64 := by
    simp only [wadd, wof, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - lo < 2 ^ 64)]
  rw [hto]
  by_cases h : lo ≤ i
  · have : (i + (2 ^ 64 - lo)) % 2 ^ 64 = i - lo := by
      have : i + (2 ^ 64 - lo) = (i - lo) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · have : (i + (2 ^ 64 - lo)) % 2 ^ 64 = 2 ^ 64 - (lo - i) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this]; omega

private theorem sltiu_ult (i lo len : Nat) (hi : i < 2 ^ 64) (hlo0 : 0 < lo) (hsum : lo + len < 2 ^ 64) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 (2 ^ 64 - lo)).ult (BitVec.ofNat 64 len) = decide (lo ≤ i ∧ i < lo + len) := by
  rw [BitVec.ult, show (BitVec.ofNat 64 len).toNat = len by simp only [wof]; omega]
  have hlt := sltiu_range i lo len hi hlo0 hsum
  by_cases h : lo ≤ i ∧ i < lo + len
  · rw [decide_eq_true h, decide_eq_true (hlt.mpr h)]
  · rw [decide_eq_false h, decide_eq_false (fun hc => h (hlt.mp hc))]

private theorem not_one_64 : (~~~1#64 : Word) = 0xfffffffffffffffe#64 := rfl

private theorem not_mem_of_sub {l₁ l₂ : List Reg} {r : Reg}
    (hr : r ∉ l₂) (hsub : (l₁.all fun x => decide (x ∈ l₂)) = true) : r ∉ l₁ :=
  fun hm => hr (of_decide_eq_true (List.all_eq_true.mp hsub r hm))

private theorem not_mem_of_sub_ne {l₁ l₂ : List Reg} {r x : Reg}
    (hx : r ≠ x) (hr : r ∉ l₂) (hsub : (l₁.all fun y => decide (y = x ∨ y ∈ l₂)) = true) : r ∉ l₁ :=
  fun hm => match of_decide_eq_true (List.all_eq_true.mp hsub r hm) with
    | Or.inl h => hx h
    | Or.inr h => hr h

private theorem fix1_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 411) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (roomOf i) ∧
      RegsPreserved [.x6] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f1Jmp (by
      have hc := CodeAt.sub codeAt_htip 15 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 15) = MS 411 by decide] at hc)
    (live_take (live_ms2 411 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f1Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix1A1 (CodeAt.sub codeAt_fix 6 2 (by decide))
    (live_take (live_fix_sub 6 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix1A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x6] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 32#64 := by
    simp only [ht1a, Result.toState_pc, fix1A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix1A2 (CodeAt.sub codeAt_fix 8 3 (by decide))
    (live_take (live_fix_sub 8 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix1A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x6] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x6] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 44#64 := by
      simp only [ht2, Result.toState_pc, fix1A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sA3 := symRun_psteps_sound fix1A3 (CodeAt.sub codeAt_fix 11 2 (by decide))
      (live_take (live_fix_sub 11 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix1A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix1A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix1A3.res, RegFile.get, E.eval, roomOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r hr), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 52#64 := by
      simp only [ht2, Result.toState_pc, fix1A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sB := symRun_psteps_sound fix1B (CodeAt.sub codeAt_fix 13 2 (by decide))
      (live_take (live_fix_sub 13 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix1B.res.toState t2 with ht3
    have rB : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have p3 : t3.pc = KG_PC_ms_fix + 80#64 := by
      simp only [ht3, Result.toState_pc, fix1B.res, E.eval, BinOp.eval, CmpOp.eval, rA .x20 (by decide), e.x20]; decide
    have h9_3 : t3.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rB .x9 (by decide)).trans h9_2
    have hoblC : fix1C.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, fix1C.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_3]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sC := symRun_psteps_sound fix1C (CodeAt.sub codeAt_fix 20 2 (by decide))
      (live_take (live_fix_sub 20 2 (by decide) (by decide +kernel))) t3 p3 hoblC (by decide +kernel)
    set t4 := fix1C.res.toState t3 with ht4
    have rC : RegsPreserved [.x6] t3 t4 := SymState.regsPreserved rfl t3 _
    have mC : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (mB a)
    have hm_r : t3.getMem (t3.getReg .x9 + 16#64) = rowW (Nat.log2 i) 2 := by rw [mB, h9_3]; exact m.row_get hd (j := 2) (by decide)
    refine ⟨t4, 10, by decide, (((s0.trans sA1).trans sA2).trans sB).trans sC,
      by simp only [ht4, Result.toState_pc, fix1C.res, E.eval, BinOp.eval, (rB .x1 (by decide)).trans (rA .x1 (by decide)), not_one_64],
      by simp only [ht4, Result.toState_getReg, fix1C.res, RegFile.get, E.eval, BinOp.eval, hm_r, roomOf, if_neg hrg, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun r hr => (rC r hr).trans ((rB r hr).trans (rA r hr)), mC⟩

private theorem fix2_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 412) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x5 = BitVec.ofNat 64 (roomOf i) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f2Jmp (by
      have hc := CodeAt.sub codeAt_htip 16 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 16) = MS 412 by decide] at hc)
    (live_take (live_ms2 412 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f2Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix2A1 (CodeAt.sub codeAt_fix 22 2 (by decide))
    (live_take (live_fix_sub 22 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix2A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x5] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 96#64 := by
    simp only [ht1a, Result.toState_pc, fix2A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix2A2 (CodeAt.sub codeAt_fix 24 3 (by decide))
    (live_take (live_fix_sub 24 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix2A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x5] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x5] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 108#64 := by
      simp only [ht2, Result.toState_pc, fix2A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sA3 := symRun_psteps_sound fix2A3 (CodeAt.sub codeAt_fix 27 2 (by decide))
      (live_take (live_fix_sub 27 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix2A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix2A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix2A3.res, RegFile.get, E.eval, roomOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r hr), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 116#64 := by
      simp only [ht2, Result.toState_pc, fix2A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sB := symRun_psteps_sound fix2B (CodeAt.sub codeAt_fix 29 2 (by decide))
      (live_take (live_fix_sub 29 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix2B.res.toState t2 with ht3
    have rB : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have p3 : t3.pc = KG_PC_ms_fix + 144#64 := by
      simp only [ht3, Result.toState_pc, fix2B.res, E.eval, BinOp.eval, CmpOp.eval, rA .x20 (by decide), e.x20]; decide
    have h9_3 : t3.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rB .x9 (by decide)).trans h9_2
    have hoblC : fix2C.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, fix2C.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_3]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sC := symRun_psteps_sound fix2C (CodeAt.sub codeAt_fix 36 2 (by decide))
      (live_take (live_fix_sub 36 2 (by decide) (by decide +kernel))) t3 p3 hoblC (by decide +kernel)
    set t4 := fix2C.res.toState t3 with ht4
    have rC : RegsPreserved [.x5] t3 t4 := SymState.regsPreserved rfl t3 _
    have mC : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (mB a)
    have hm_r : t3.getMem (t3.getReg .x9 + 16#64) = rowW (Nat.log2 i) 2 := by rw [mB, h9_3]; exact m.row_get hd (j := 2) (by decide)
    refine ⟨t4, 10, by decide, (((s0.trans sA1).trans sA2).trans sB).trans sC,
      by simp only [ht4, Result.toState_pc, fix2C.res, E.eval, BinOp.eval, (rB .x1 (by decide)).trans (rA .x1 (by decide)), not_one_64],
      by simp only [ht4, Result.toState_getReg, fix2C.res, RegFile.get, E.eval, BinOp.eval, hm_r, roomOf, if_neg hrg, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun r hr => (rC r hr).trans ((rB r hr).trans (rA r hr)), mC⟩

private theorem fix3_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 413) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x31 = BitVec.ofNat 64 (maskOf i) ∧
      RegsPreserved [.x31] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f3Jmp (by
      have hc := CodeAt.sub codeAt_htip 17 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 17) = MS 413 by decide] at hc)
    (live_take (live_ms2 413 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f3Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix3A1 (CodeAt.sub codeAt_fix 38 2 (by decide))
    (live_take (live_fix_sub 38 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix3A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x31] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 160#64 := by
    simp only [ht1a, Result.toState_pc, fix3A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix3A2 (CodeAt.sub codeAt_fix 40 3 (by decide))
    (live_take (live_fix_sub 40 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix3A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x31] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x31] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 172#64 := by
      simp only [ht2, Result.toState_pc, fix3A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sA3 := symRun_psteps_sound fix3A3 (CodeAt.sub codeAt_fix 43 2 (by decide))
      (live_take (live_fix_sub 43 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix3A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x31] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix3A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix3A3.res, RegFile.get, E.eval, maskOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r hr), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 180#64 := by
      simp only [ht2, Result.toState_pc, fix3A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sB := symRun_psteps_sound fix3B (CodeAt.sub codeAt_fix 45 2 (by decide))
      (live_take (live_fix_sub 45 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix3B.res.toState t2 with ht3
    have rB : RegsPreserved [.x31] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have p3 : t3.pc = KG_PC_ms_fix + 208#64 := by
      simp only [ht3, Result.toState_pc, fix3B.res, E.eval, BinOp.eval, CmpOp.eval, rA .x20 (by decide), e.x20]; decide
    have h9_3 : t3.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rB .x9 (by decide)).trans h9_2
    have hoblC : fix3C.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, fix3C.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_3]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sC := symRun_psteps_sound fix3C (CodeAt.sub codeAt_fix 52 2 (by decide))
      (live_take (live_fix_sub 52 2 (by decide) (by decide +kernel))) t3 p3 hoblC (by decide +kernel)
    set t4 := fix3C.res.toState t3 with ht4
    have rC : RegsPreserved [.x31] t3 t4 := SymState.regsPreserved rfl t3 _
    have mC : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (mB a)
    have hm_r : t3.getMem (t3.getReg .x9 + 24#64) = rowW (Nat.log2 i) 3 := by rw [mB, h9_3]; exact m.row_get hd (j := 3) (by decide)
    refine ⟨t4, 10, by decide, (((s0.trans sA1).trans sA2).trans sB).trans sC,
      by simp only [ht4, Result.toState_pc, fix3C.res, E.eval, BinOp.eval, (rB .x1 (by decide)).trans (rA .x1 (by decide)), not_one_64],
      by simp only [ht4, Result.toState_getReg, fix3C.res, RegFile.get, E.eval, BinOp.eval, hm_r, maskOf, if_neg hrg, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun r hr => (rC r hr).trans ((rB r hr).trans (rA r hr)), mC⟩

private theorem fix4_psteps {s : MachineState} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i < 412)
    (hpc : s.pc = MS 414) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x31 = BitVec.ofNat 64 (maskOf (2 * i + 1)) ∧
      RegsPreserved [.x31] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f4Jmp (by
      have hc := CodeAt.sub codeAt_htip 18 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 18) = MS 414 by decide] at hc)
    (live_take (live_ms2 414 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f4Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix4A1 (CodeAt.sub codeAt_fix 54 2 (by decide))
    (live_take (live_fix_sub 54 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix4A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x31] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 224#64 := by
    simp only [ht1a, Result.toState_pc, fix4A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix4A2 (CodeAt.sub codeAt_fix 56 3 (by decide))
    (live_take (live_fix_sub 56 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix4A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x31] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x31] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hrb := row_bounds.2.2.1 i hi1 hi2
  have hd : Nat.log2 i ≤ 8 := hrb.1
  by_cases hrg : 103 ≤ i ∧ i < 128
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff99#64).ult 25#64 = true := by
      simpa [hrg] using sltiu_ult i 103 25 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 236#64 := by
      simp only [ht2, Result.toState_pc, fix4A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sA3 := symRun_psteps_sound fix4A3 (CodeAt.sub codeAt_fix 59 2 (by decide))
      (live_take (live_fix_sub 59 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix4A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x31] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hmk : maskOf (2 * i + 1) = 0 := by have := hrb.2.2.2.2.2.1; simp only [hrg, and_self, ↓reduceIte] at this; exact this.symm
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix4A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix4A3.res, RegFile.get, E.eval, hmk],
      fun r hr => (rA3 r hr).trans (rA r hr), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff99#64).ult 25#64 = false := by
      simpa [hrg] using sltiu_ult i 103 25 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 244#64 := by
      simp only [ht2, Result.toState_pc, fix4A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sB := symRun_psteps_sound fix4B (CodeAt.sub codeAt_fix 61 2 (by decide))
      (live_take (live_fix_sub 61 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix4B.res.toState t2 with ht3
    have rB : RegsPreserved [.x31] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have p3 : t3.pc = KG_PC_ms_fix + 272#64 := by
      simp only [ht3, Result.toState_pc, fix4B.res, E.eval, BinOp.eval, CmpOp.eval, rA .x20 (by decide), e.x20]; decide
    have h9_3 : t3.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rB .x9 (by decide)).trans h9_2
    have hoblC : fix4C.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, fix4C.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_3]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sC := symRun_psteps_sound fix4C (CodeAt.sub codeAt_fix 68 2 (by decide))
      (live_take (live_fix_sub 68 2 (by decide) (by decide +kernel))) t3 p3 hoblC (by decide +kernel)
    set t4 := fix4C.res.toState t3 with ht4
    have rC : RegsPreserved [.x31] t3 t4 := SymState.regsPreserved rfl t3 _
    have mC : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (mB a)
    have hm_r : t3.getMem (t3.getReg .x9 + 88#64) = rowW (Nat.log2 i + 1) 3 := by rw [mB, h9_3]; exact m.row_next_get hd (j := 3) (by decide)
    have hmk : maskOf (2 * i + 1) = (rowW (Nat.log2 i + 1) 3).toNat := by have := hrb.2.2.2.2.2.1; simp only [hrg, ↓reduceIte] at this; exact this.symm
    refine ⟨t4, 10, by decide, (((s0.trans sA1).trans sA2).trans sB).trans sC,
      by simp only [ht4, Result.toState_pc, fix4C.res, E.eval, BinOp.eval, (rB .x1 (by decide)).trans (rA .x1 (by decide)), not_one_64],
      by simp only [ht4, Result.toState_getReg, fix4C.res, RegFile.get, E.eval, BinOp.eval, hm_r, hmk, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun r hr => (rC r hr).trans ((rB r hr).trans (rA r hr)), mC⟩

private theorem fix5_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 415) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x7 &&& ~~~1#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (shiftOf i) ∧
      RegsPreserved [.x6] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f5Jmp (by
      have hc := CodeAt.sub codeAt_htip 19 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 19) = MS 415 by decide] at hc)
    (live_take (live_ms2 415 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f5Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix5A1 (CodeAt.sub codeAt_fix 70 2 (by decide))
    (live_take (live_fix_sub 70 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix5A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x6] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 288#64 := by
    simp only [ht1a, Result.toState_pc, fix5A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix5A2 (CodeAt.sub codeAt_fix 72 3 (by decide))
    (live_take (live_fix_sub 72 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix5A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x6] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x6] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 300#64 := by
      simp only [ht2, Result.toState_pc, fix5A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have sA3 := symRun_psteps_sound fix5A3 (CodeAt.sub codeAt_fix 75 2 (by decide))
      (live_take (live_fix_sub 75 2 (by decide) (by decide +kernel))) t2 p2 trivial (by decide +kernel)
    set t3 := fix5A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix5A3.res, E.eval, BinOp.eval, rA .x7 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix5A3.res, RegFile.get, E.eval, shiftOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r hr), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 308#64 := by
      simp only [ht2, Result.toState_pc, fix5A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hoblB : fix5B.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix5B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sB := symRun_psteps_sound fix5B (CodeAt.sub codeAt_fix 77 2 (by decide))
      (live_take (live_fix_sub 77 2 (by decide) (by decide +kernel))) t2 p2 hoblB (by decide +kernel)
    set t3 := fix5B.res.toState t2 with ht3
    have rB : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 40#64) = rowW (Nat.log2 i) 5 := by rw [mA, h9_2]; exact m.row_get hd (j := 5) (by decide)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sB, by simp only [ht3, Result.toState_pc, fix5B.res, E.eval, BinOp.eval, rA .x7 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix5B.res, RegFile.get, E.eval, BinOp.eval, hm_r, shiftOf, if_neg hrg, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun r hr => (rB r hr).trans (rA r hr), mB⟩

private theorem fix6_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 416) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x6 = ubBaseOf i ∧
      RegsPreserved [.x6, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f6Jmp (by
      have hc := CodeAt.sub codeAt_htip 20 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 20) = MS 416 by decide] at hc)
    (live_take (live_ms2 416 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f6Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix6A1 (CodeAt.sub codeAt_fix 79 2 (by decide))
    (live_take (live_fix_sub 79 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix6A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x6] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 324#64 := by
    simp only [ht1a, Result.toState_pc, fix6A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix6A2 (CodeAt.sub codeAt_fix 81 3 (by decide))
    (live_take (live_fix_sub 81 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix6A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x6] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x6] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 336#64 := by
      simp only [ht2, Result.toState_pc, fix6A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hobl3 : fix6A3.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix6A3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sA3 := symRun_psteps_sound fix6A3 (CodeAt.sub codeAt_fix 84 5 (by decide))
      (live_take (live_fix_sub 84 5 (by decide) (by decide +kernel))) t2 p2 hobl3 (by decide +kernel)
    set t3 := fix6A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x6, .x28] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 56#64) = rowW (Nat.log2 i) 7 := by rw [mA, h9_2]; exact m.row_get hd (j := 7) (by decide)
    refine ⟨t3, 11, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix6A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix6A3.res, RegFile.get, E.eval, BinOp.eval, hm_r, ubBaseOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r (by simp at hr ⊢; exact hr.1)), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 356#64 := by
      simp only [ht2, Result.toState_pc, fix6A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hoblB : fix6B.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix6B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sB := symRun_psteps_sound fix6B (CodeAt.sub codeAt_fix 89 2 (by decide))
      (live_take (live_fix_sub 89 2 (by decide) (by decide +kernel))) t2 p2 hoblB (by decide +kernel)
    set t3 := fix6B.res.toState t2 with ht3
    have rB : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 56#64) = rowW (Nat.log2 i) 7 := by rw [mA, h9_2]; exact m.row_get hd (j := 7) (by decide)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sB, by simp only [ht3, Result.toState_pc, fix6B.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix6B.res, RegFile.get, E.eval, BinOp.eval, hm_r, ubBaseOf, if_neg hrg],
      fun r hr => (rB r (by simp at hr ⊢; exact hr.1)).trans (rA r (by simp at hr ⊢; exact hr.1)), mB⟩

private theorem fix7_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 417) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x15 = ubBaseOf i ∧
      RegsPreserved [.x15, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f7Jmp (by
      have hc := CodeAt.sub codeAt_htip 21 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 21) = MS 417 by decide] at hc)
    (live_take (live_ms2 417 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f7Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix7A1 (CodeAt.sub codeAt_fix 91 2 (by decide))
    (live_take (live_fix_sub 91 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix7A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x15] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 372#64 := by
    simp only [ht1a, Result.toState_pc, fix7A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix7A2 (CodeAt.sub codeAt_fix 93 3 (by decide))
    (live_take (live_fix_sub 93 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix7A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x15] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x15] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 384#64 := by
      simp only [ht2, Result.toState_pc, fix7A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hobl3 : fix7A3.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix7A3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sA3 := symRun_psteps_sound fix7A3 (CodeAt.sub codeAt_fix 96 5 (by decide))
      (live_take (live_fix_sub 96 5 (by decide) (by decide +kernel))) t2 p2 hobl3 (by decide +kernel)
    set t3 := fix7A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x15, .x28] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 56#64) = rowW (Nat.log2 i) 7 := by rw [mA, h9_2]; exact m.row_get hd (j := 7) (by decide)
    refine ⟨t3, 11, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix7A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix7A3.res, RegFile.get, E.eval, BinOp.eval, hm_r, ubBaseOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r (by simp at hr ⊢; exact hr.1)), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 404#64 := by
      simp only [ht2, Result.toState_pc, fix7A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hoblB : fix7B.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix7B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sB := symRun_psteps_sound fix7B (CodeAt.sub codeAt_fix 101 2 (by decide))
      (live_take (live_fix_sub 101 2 (by decide) (by decide +kernel))) t2 p2 hoblB (by decide +kernel)
    set t3 := fix7B.res.toState t2 with ht3
    have rB : RegsPreserved [.x15] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 56#64) = rowW (Nat.log2 i) 7 := by rw [mA, h9_2]; exact m.row_get hd (j := 7) (by decide)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sB, by simp only [ht3, Result.toState_pc, fix7B.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix7B.res, RegFile.get, E.eval, BinOp.eval, hm_r, ubBaseOf, if_neg hrg],
      fun r hr => (rB r (by simp at hr ⊢; exact hr.1)).trans (rA r (by simp at hr ⊢; exact hr.1)), mB⟩

private theorem fix8_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 418) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x15 = lbBaseOf i ∧
      RegsPreserved [.x15, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f8Jmp (by
      have hc := CodeAt.sub codeAt_htip 22 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 22) = MS 418 by decide] at hc)
    (live_take (live_ms2 418 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f8Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix8A1 (CodeAt.sub codeAt_fix 103 2 (by decide))
    (live_take (live_fix_sub 103 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix8A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x15] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 420#64 := by
    simp only [ht1a, Result.toState_pc, fix8A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix8A2 (CodeAt.sub codeAt_fix 105 3 (by decide))
    (live_take (live_fix_sub 105 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix8A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x15] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x15] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  by_cases hrg : 206 ≤ i ∧ i < 256
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = true := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 432#64 := by
      simp only [ht2, Result.toState_pc, fix8A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hobl3 : fix8A3.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix8A3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sA3 := symRun_psteps_sound fix8A3 (CodeAt.sub codeAt_fix 108 5 (by decide))
      (live_take (live_fix_sub 108 5 (by decide) (by decide +kernel))) t2 p2 hobl3 (by decide +kernel)
    set t3 := fix8A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x15, .x28] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 32#64) = rowW (Nat.log2 i) 4 := by rw [mA, h9_2]; exact m.row_get hd (j := 4) (by decide)
    refine ⟨t3, 11, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix8A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix8A3.res, RegFile.get, E.eval, BinOp.eval, hm_r, lbBaseOf, hrg, and_self, ↓reduceIte],
      fun r hr => (rA3 r hr).trans (rA r (by simp at hr ⊢; exact hr.1)), mA3⟩
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff32#64).ult 50#64 = false := by
      simpa [hrg] using sltiu_ult i 206 50 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 452#64 := by
      simp only [ht2, Result.toState_pc, fix8A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hoblB : fix8B.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix8B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sB := symRun_psteps_sound fix8B (CodeAt.sub codeAt_fix 113 2 (by decide))
      (live_take (live_fix_sub 113 2 (by decide) (by decide +kernel))) t2 p2 hoblB (by decide +kernel)
    set t3 := fix8B.res.toState t2 with ht3
    have rB : RegsPreserved [.x15] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 32#64) = rowW (Nat.log2 i) 4 := by rw [mA, h9_2]; exact m.row_get hd (j := 4) (by decide)
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sB, by simp only [ht3, Result.toState_pc, fix8B.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      by simp only [ht3, Result.toState_getReg, fix8B.res, RegFile.get, E.eval, BinOp.eval, hm_r, lbBaseOf, if_neg hrg],
      fun r hr => (rB r (by simp at hr ⊢; exact hr.1)).trans (rA r (by simp at hr ⊢; exact hr.1)), mB⟩

private theorem fix9_psteps {s : MachineState} {i c : Nat} (hi1 : 1 ≤ i) (hi2 : i < 412)
    (hc : c = 2 * i ∨ c = 2 * i + 1)
    (hpc : s.pc = MS 419) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 c)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 c <<< (rowW (Nat.log2 i + 1) 5).toNat) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 + t.getReg .x6 = ubOf c ∧
      RegsPreserved [.x5, .x6, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have s0 := symRun_psteps_sound f9Jmp (by
      have hc := CodeAt.sub codeAt_htip 23 1 (by decide)
      rwa [show MS 396 + BitVec.ofNat 64 (4 * 23) = MS 419 by decide] at hc)
    (live_take (live_ms2 419 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  set t1 := f9Jmp.res.toState s
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sA1 := symRun_psteps_sound fix9A1 (CodeAt.sub codeAt_fix 115 2 (by decide))
    (live_take (live_fix_sub 115 2 (by decide) (by decide +kernel))) t1 rfl trivial (by decide +kernel)
  set t1a := fix9A1.res.toState t1 with ht1a
  have rA1 : RegsPreserved [.x6] t1 t1a := SymState.regsPreserved rfl t1 _
  have mA1 : ∀ a, t1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  have p1a : t1a.pc = KG_PC_ms_fix + 468#64 := by
    simp only [ht1a, Result.toState_pc, fix9A1.res, E.eval, BinOp.eval, CmpOp.eval, r1, e.x20]; decide
  have sA2 := symRun_psteps_sound fix9A2 (CodeAt.sub codeAt_fix 117 3 (by decide))
    (live_take (live_fix_sub 117 3 (by decide) (by decide +kernel))) t1a p1a trivial (by decide +kernel)
  set t2 := fix9A2.res.toState t1a with ht2
  have rA2 : RegsPreserved [.x6] t1a t2 := SymState.regsPreserved rfl t1a _
  have rA : RegsPreserved [.x6] s t2 := fun r hr => (rA2 r hr).trans ((rA1 r hr).trans (r1 r))
  have mA : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1a _ a).trans (mA1 a)
  have h8_1a : t1a.getReg .x8 = BitVec.ofNat 64 i := (rA1 .x8 (by decide)).trans ((r1 .x8).trans hn.1)
  have h9_2 : t2.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (rA .x9 (by decide)).trans hn.2
  have hrb := row_bounds.2.2.1 i hi1 hi2
  have hd : Nat.log2 i ≤ 8 := hrb.1
  by_cases hrg : 103 ≤ i ∧ i < 128
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff99#64).ult 25#64 = true := by
      simpa [hrg] using sltiu_ult i 103 25 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 480#64 := by
      simp only [ht2, Result.toState_pc, fix9A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hobl3 : fix9A3.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix9A3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sA3 := symRun_psteps_sound fix9A3 (CodeAt.sub codeAt_fix 120 6 (by decide))
      (live_take (live_fix_sub 120 6 (by decide) (by decide +kernel))) t2 p2 hobl3 (by decide +kernel)
    set t3 := fix9A3.res.toState t2 with ht3
    have rA3 : RegsPreserved [.x5, .x6, .x28] t2 t3 := SymState.regsPreserved rfl t2 _
    have mA3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 120#64) = rowW (Nat.log2 i + 1) 7 := by rw [mA, h9_2]; exact m.row_next_get hd (j := 7) (by decide)
    have hsh : shiftOf c = 3 := by
      have h1 := hrb.2.2.2.2.2.2.1; simp only [hrg, and_self, ↓reduceIte] at h1
      rcases hc with rfl | rfl; exact h1.symm; exact hrb.2.2.2.2.2.2.2.1.trans h1.symm
    have hub : ubBaseOf c = rowW (Nat.log2 i + 1) 7 + 0x6090#64 := by
      have h1 := hrb.2.2.2.2.2.2.2.2.1; simp only [hrg, and_self, ↓reduceIte] at h1
      rcases hc with rfl | rfl; exact h1.symm; exact hrb.2.2.2.2.2.2.2.2.2.1.trans h1.symm
    have h28_2 : t2.getReg .x28 = BitVec.ofNat 64 c := (rA .x28 (by decide)).trans h28
    refine ⟨t3, 12, by decide, ((s0.trans sA1).trans sA2).trans sA3, by simp only [ht3, Result.toState_pc, fix9A3.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      ?_, fun r hr => (rA3 r hr).trans (rA r (by simp at hr ⊢; exact hr.2.1)), mA3⟩
    simp only [ht3, Result.toState_getReg, fix9A3.res, RegFile.get, E.eval, BinOp.eval, h28_2, hm_r]
    unfold ubOf; rw [hsh, hub]; rw [BitVec.add_comm (rowW (Nat.log2 i + 1) 7 + 0x6090#64), BitVec.add_comm (rowW (Nat.log2 i + 1) 7)]; rfl
  · have hcond : (BitVec.ofNat 64 i + 0xffffffffffffff99#64).ult 25#64 = false := by
      simpa [hrg] using sltiu_ult i 103 25 (by omega) (by decide) (by decide)
    have p2 : t2.pc = KG_PC_ms_fix + 504#64 := by
      simp only [ht2, Result.toState_pc, fix9A2.res, E.eval, BinOp.eval, CmpOp.eval, h8_1a, hcond]; decide
    have hoblB : fix9B.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, fix9B.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h9_2]
      exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))
    have sB := symRun_psteps_sound fix9B (CodeAt.sub codeAt_fix 126 2 (by decide))
      (live_take (live_fix_sub 126 2 (by decide) (by decide +kernel))) t2 p2 hoblB (by decide +kernel)
    set t3 := fix9B.res.toState t2 with ht3
    have rB : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mB : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (mA a)
    have hm_r : t2.getMem (t2.getReg .x9 + 120#64) = rowW (Nat.log2 i + 1) 7 := by rw [mA, h9_2]; exact m.row_next_get hd (j := 7) (by decide)
    have hsh : shiftOf c = (rowW (Nat.log2 i + 1) 5).toNat := by
      have h1 := hrb.2.2.2.2.2.2.1; simp only [hrg, ↓reduceIte] at h1
      rcases hc with rfl | rfl; exact h1.symm; exact hrb.2.2.2.2.2.2.2.1.trans h1.symm
    have hub : ubBaseOf c = rowW (Nat.log2 i + 1) 7 := by
      have h1 := hrb.2.2.2.2.2.2.2.2.1; simp only [hrg, ↓reduceIte] at h1
      rcases hc with rfl | rfl; exact h1.symm; exact hrb.2.2.2.2.2.2.2.2.2.1.trans h1.symm
    refine ⟨t3, 8, by decide, ((s0.trans sA1).trans sA2).trans sB, by simp only [ht3, Result.toState_pc, fix9B.res, E.eval, BinOp.eval, rA .x1 (by decide), not_one_64],
      ?_, fun r hr => (rB r (by simp at hr ⊢; exact hr.2.1)).trans (rA r (by simp at hr ⊢; exact hr.2.1)), mB⟩
    have ht3_5 : t3.getReg .x5 = BitVec.ofNat 64 c <<< (rowW (Nat.log2 i + 1) 5).toNat := (rB .x5 (by decide)).trans ((rA .x5 (by decide)).trans h5)
    have ht3_6 : t3.getReg .x6 = rowW (Nat.log2 i + 1) 7 := by simp only [ht3, Result.toState_getReg, fix9B.res, RegFile.get, E.eval, BinOp.eval, hm_r]
    rw [ht3_5, ht3_6, BitVec.add_comm]; unfold ubOf; rw [hsh, hub]

-- #### 2c. `ms_base`, `ms_kids`, `hout_nodem`, `ms_pair`
shrincs_block baseSym := symRun {} CODE_ms_base (MS 361) 10
shrincs_block kidsSym := symRun {} CODE_ms_kids (MS 366) 20
shrincs_block houtSym := symRun {} CODE_hout_nodem (MS 643) 20
shrincs_block pair0Sym := symRun {} ((CODE_ms_pair.drop 0).take 6) (MS 573) 10
shrincs_block pairSwSym := symRun {} ((CODE_ms_pair.drop 6).take 3) (MS 579) 6
shrincs_block pairRetSym := symRun {} ((CODE_ms_pair.drop 9).take 1) (MS 582) 5

private theorem base_psteps {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 361) (m : MsSafeMem s) (hn : AtNode i s) :
    ∃ t, PSteps kgGuestImage LivePC s 5 8 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = ebOf i ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  have hobl : baseSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, baseSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hn.2]
    refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
      (Or.inr (by simp only [wadd, wof, VM_HI]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
        (Or.inr (by simp only [wadd, wof, VM_HI]; omega))⟩
  have st := symRun_psteps_sound baseSym codeAt_base (fun j hj => live_ms1 361 5 (by decide) (by decide) j hj) s hpc hobl (by decide +kernel)
  set t := baseSym.res.toState s with ht
  have hm0 : s.getMem (s.getReg .x9) = rowW (Nat.log2 i) 0 := by
    rw [hn.2]; simpa using m.row_get hd (j := 0) (by decide)
  have hm8 : s.getMem (s.getReg .x9 + 8#64) = rowW (Nat.log2 i) 1 := by
    rw [hn.2]; exact m.row_get hd (j := 1) (by decide)
  refine ⟨t, st, by simp only [ht, Result.toState_pc, baseSym.res, E.eval, BinOp.eval, not_one_64], ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [ht, Result.toState_getReg, baseSym.res, RegFile.get, E.eval, BinOp.eval, hn.1, hm0, hm8]
  unfold ebOf; rw [BitVec.add_comm]

private theorem kids_psteps {s : MachineState} {i a b : Nat} (hi1 : 1 ≤ i) (hi2 : i < 412)
    (hpc : s.pc = MS 366) (m : MsSafeMem s) (hn : AtNode i s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 a) (h11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ t, PSteps kgGuestImage LivePC s 15 18 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a) ∧
      t.getReg .x11 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b) ∧
      RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hrb := row_bounds.2.2.1 i hi1 hi2
  have hobl : kidsSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, kidsSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hn.2]
    refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
      (Or.inr (by simp only [wadd, wof, VM_HI]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
        (Or.inr (by simp only [wadd, wof, VM_HI]; omega))⟩
  have st := symRun_psteps_sound kidsSym codeAt_kids (fun j hj => live_ms1 366 15 (by decide) (by decide) j hj) s hpc hobl (by decide +kernel)
  set t := kidsSym.res.toState s with ht
  have hm64 : s.getMem (s.getReg .x9 + 64#64) = rowW (Nat.log2 i + 1) 0 := by
    rw [hn.2]; exact m.row_next_get hrb.1 (j := 0) (by decide)
  have hm72 : s.getMem (s.getReg .x9 + 72#64) = rowW (Nat.log2 i + 1) 1 := by
    rw [hn.2]; exact m.row_next_get hrb.1 (j := 1) (by decide)
  have he2i : BitVec.ofNat 64 i <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 * i) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  have h24 : ∀ x : Nat, ((BitVec.ofNat 64 x <<< ((1#64).toNat % 64)) + BitVec.ofNat 64 x) <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (24 * x) := fun x => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : (x % 2 ^ 64 * 2 % 2 ^ 64 + x % 2 ^ 64) % 2 ^ 64 = (3 * x) % 2 ^ 64 := by
      have : (x % 2 ^ 64 * 2) % 2 ^ 64 = (2 * x) % 2 ^ 64 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
      rw [Nat.add_mod, this, Nat.mod_mod, ← Nat.add_mod]; conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * x + x = 3 * x by omega]
    rw [h1, show (3 * x % 2 ^ 64 * 2 ^ 3) % 2 ^ 64 = (3 * x * 8) % 2 ^ 64 by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; rfl]
    congr 1; omega
  refine ⟨t, st, by simp only [ht, Result.toState_pc, kidsSym.res, E.eval, BinOp.eval, not_one_64], ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [ht, Result.toState_getReg, kidsSym.res, RegFile.get, E.eval, BinOp.eval, hn.1, h10, hm64, hm72]
    rw [he2i, h24, BitVec.mul_comm, BitVec.add_comm (rowW _ 1 * _), ← hrb.2.2.2.1]
  · simp only [ht, Result.toState_getReg, kidsSym.res, RegFile.get, E.eval, BinOp.eval, hn.1, h11, hm64, hm72]
    rw [he2i, h24, BitVec.mul_comm, BitVec.add_comm (rowW _ 1 * _), ← hrb.2.2.2.1, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (24 * b)), ← BitVec.add_assoc, ← hrb.2.2.2.2.1]

private theorem hout_psteps {s : MachineState} (hpc : s.pc = MS 643) :
    ∃ t, PSteps kgGuestImage LivePC s 13 16 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x12 = 0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hobl : houtSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, houtSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
  have st := symRun_psteps_sound houtSym codeAt_hout (fun j hj => by
    have h := live_hout 0 13 (by decide) j hj
    simpa [BitVec.add_zero] using h) s hpc hobl (by decide +kernel)
  set t := houtSym.res.toState s with ht
  exact ⟨t, st, by simp only [ht, Result.toState_pc, houtSym.res, E.eval, BinOp.eval, not_one_64], rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem pair_psteps {s : MachineState} {i : Nat} (hi : i < 824)
    (hpc : s.pc = MS 573) (m : MsSafeMem s)
    (h24 : s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i))
    (hnz : s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 24)) ≠ 0#64) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (t.getReg .x10).toNat < 16384 ∧ (t.getReg .x11).toNat < 16384 ∧
      RegsPreserved [.x5, .x6, .x10, .x11] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hobl0 : pair0Sym.res.obligsSafe s := by
    simp only [Result.obligsSafe, pair0Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24]
    refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
        (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
        (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
        (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
  have s0 := symRun_psteps_sound pair0Sym (CodeAt.sub codeAt_pair 0 6 (by decide))
    (live_take (live_ms2 573 6 (by decide) (by decide))) s hpc hobl0 (by decide +kernel)
  set t1 := pair0Sym.res.toState s with ht1
  have r1 : RegsPreserved [.x5, .x10, .x11] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hm16 : (s.getMem (s.getReg .x24 + 16#64)).toNat < 16384 := by
    have heq : s.getReg .x24 + 16#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 16) := by
      rw [h24]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    rw [heq]; exact m.st16 i hi
  have hm24_eq : s.getReg .x24 + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) := by
    rw [h24]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hm24_lt : (s.getMem (s.getReg .x24 + 24#64)).toNat < 16384 := by rw [hm24_eq]; exact m.st24 i hi
  have hm24_pos : 0 < (s.getMem (s.getReg .x24 + 24#64)).toNat := by
    rw [hm24_eq]; by_contra h0; exact hnz (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  have hm24_sub : (s.getMem (s.getReg .x24 + 24#64) + 0xffffffffffffffff#64).toNat < 16384 := by
    simp only [wadd, wof]; omega
  have h10_1 : (t1.getReg .x10).toNat < 16384 := by
    simp only [ht1, Result.toState_getReg, pair0Sym.res, RegFile.get, E.eval]; exact hm16
  have h11_1 : (t1.getReg .x11).toNat < 16384 := by
    simp only [ht1, Result.toState_getReg, pair0Sym.res, RegFile.get, E.eval, BinOp.eval]; exact hm24_sub
  by_cases hodd : (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
  · have p1 : t1.pc = MS 582 := by
      have hb : ((s.getMem (s.getReg .x24 + 8#64) &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hodd
      simp only [ht1, Result.toState_pc, pair0Sym.res, E.eval, BinOp.eval, CmpOp.eval, hb]; decide
    have sR := symRun_psteps_sound pairRetSym (CodeAt.sub codeAt_pair 9 1 (by decide))
      (live_take (live_ms2 582 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
    set t2 := pairRetSym.res.toState t1 with ht2
    have r2 : ∀ r, t2.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
    refine ⟨t2, 7, by decide, s0.trans sR,
      by simp only [ht2, Result.toState_pc, pairRetSym.res, E.eval, BinOp.eval, r1 .x1 (by decide), not_one_64],
      by rw [r2 .x10]; exact h10_1, by rw [r2 .x11]; exact h11_1,
      fun r hr => (r2 r).trans (r1 r (not_mem_of_sub hr (by decide))),
      fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)⟩
  · push Not at hodd
    have p1 : t1.pc = MS 579 := by
      simp only [ht1, Result.toState_pc, pair0Sym.res, E.eval, BinOp.eval, CmpOp.eval, hodd]; decide
    have sSw := symRun_psteps_sound pairSwSym (CodeAt.sub codeAt_pair 6 3 (by decide))
      (live_take (live_ms2 579 3 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
    set t2 := pairSwSym.res.toState t1 with ht2
    have r2 : RegsPreserved [.x6, .x10, .x11] t1 t2 := SymState.regsPreserved rfl t1 _
    have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
    have sR := symRun_psteps_sound pairRetSym (CodeAt.sub codeAt_pair 9 1 (by decide))
      (live_take (live_ms2 582 1 (by decide) (by decide))) t2 rfl trivial (by decide +kernel)
    set t3 := pairRetSym.res.toState t2 with ht3
    have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t2 _ r (by simp)
    refine ⟨t3, 10, by decide, (s0.trans sSw).trans sR,
      by simp only [ht3, Result.toState_pc, pairRetSym.res, E.eval, BinOp.eval, (r2 .x1 (by decide)).trans (r1 .x1 (by decide)), not_one_64],
      by rw [r3 .x10]; simp only [ht2, Result.toState_getReg, pairSwSym.res, RegFile.get, E.eval]; exact h11_1,
      by rw [r3 .x11]; simp only [ht2, Result.toState_getReg, pairSwSym.res, RegFile.get, E.eval]; exact h10_1,
      fun r hr => (r3 r).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))),
      fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)⟩

-- #### 2d. `ms_hjoin` and `ms_htip` (CPS `SafeExec`, 1 hash query each)
shrincs_block hjoinSaveSym := symRun {} ((CODE_ms_hjoin.drop 0).take 1) (MS 381) 5
shrincs_block hjoinHeadSym := symRun {} ((CODE_ms_hjoin.drop 1).take 11) (MS 382) 15
shrincs_block hjoinMidSym  := symRun {} ((CODE_ms_hjoin.drop 12).take 1) (MS 393) 5
shrincs_block hjoinTailSym := symRun {} ((CODE_ms_hjoin.drop 13).take 2) (MS 394) 5

private theorem hjoin_safe {s : MachineState} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i < 412)
    (hpc : s.pc = MS 381) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s)
    (h10_lo : 0x190000 ≤ (s.getReg .x10).toNat) (h10_hi : (s.getReg .x10).toNat + 16 ≤ 0x58c000) (h10_8 : (s.getReg .x10).toNat % 8 = 0)
    (h11_lo : 0x190000 ≤ (s.getReg .x11).toNat) (h11_hi : (s.getReg .x11).toNat + 16 ≤ 0x58c000) (h11_8 : (s.getReg .x11).toNat % 8 = 0)
    {fuel : Nat}
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
      MsEnv t → MsSafeMem t →
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t →
      (∀ a : Word, (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) ∨ a = 0xfffd68#64 → True) →
      (∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) → a ≠ 0xfffd68#64 → t.getMem a = s.getMem a) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have hd : Nat.log2 i ≤ 8 := (row_bounds.2.2.1 i hi1 hi2).1
    have s0a := symRun_psteps_sound hjoinSaveSym (CodeAt.sub codeAt_hjoin 0 1 (by decide))
      (live_take (live_ms1 381 1 (by decide) (by decide))) s hpc
      (by simp only [Result.obligsSafe, hjoinSaveSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s0a ?_
    set t0 := hjoinSaveSym.res.toState s with ht0
    have r0 : ∀ r, t0.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
    have m0 : ∀ a, t0.getMem a = if a = 0xfffd68#64 then s.getReg .x1 else s.getMem a := fun a => by
      simp only [ht0, Result.toState, SymState.toState_getMem, hjoinSaveSym.res, memEval, Addr.eval, E.eval, e.sp]; rfl
    have hobl0 : hjoinHeadSym.res.obligsSafe t0 := by
      simp only [Result.obligsSafe, hjoinHeadSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r0, hn.2, BitVec.add_zero]
      refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega)),
        align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
        align8_safe h11_8 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
        align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
        align8_safe h10_8 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
    have s0 := symRun_psteps_sound hjoinHeadSym (CodeAt.sub codeAt_hjoin 1 11 (by decide))
      (live_take (live_ms1 382 11 (by decide) (by decide))) t0 rfl hobl0 (by decide +kernel)
    refine SafeExec.of_psteps s0 ?_
    set t1 := hjoinHeadSym.res.toState t0 with ht1
    have r1 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t1 := fun r hr =>
      (SymState.regsPreserved rfl t0 _ r hr).trans (r0 r)
    have m1 : ∀ a, t1.getMem a = if a = 0xfffd68#64 then s.getReg .x1 else s.getMem a := fun a =>
      (SymState.memEq_of_nil rfl t0 _ a).trans (m0 a)
    have sHm := symRun_psteps_sound hmHeadSym_g (CodeAt.sub codeAt_g_hash_merge_m 0 18 (by decide))
      (live_take (live_hm_sub 0 18 (by decide))) t1 (by simp only [ht1, Result.toState_pc, hjoinHeadSym.res, E.eval]; decide)
      (by simp only [Result.obligsSafe, hmHeadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]) (by decide +kernel)
    refine SafeExec.of_psteps sHm ?_
    set t2 := hmHeadSym_g.res.toState t1 with ht2
    have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] t1 t2 := SymState.regsPreserved rfl t1 _
    have m2 : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t2.getMem a = t1.getMem a := fun a ha => by
      simp only [ht2, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval]
      exact (if_ne_hbuf ha (by decide)).trans ((if_ne_hbuf ha (by decide)).trans ((if_ne_hbuf ha (by decide)).trans
        ((if_ne_hbuf ha (by decide)).trans ((if_ne_hbuf ha (by decide)).trans ((if_ne_hbuf ha (by decide)).trans
          ((if_ne_hbuf ha (by decide)).trans (if_ne_hbuf ha (by decide))))))))
    have p2 : t2.pc = HM_G 18 := rfl
    have e5_2 : t2.getReg .x5 = 0#64 := rfl
    have e10_2 : t2.getReg .x10 = ADDR_HBUF := rfl
    have e11_2 : t2.getReg .x11 = 64#64 := rfl
    have e12_2 : t2.getReg .x12 = ADDR_HOUT := rfl
    refine SafeExec.of_hash (by rw [p2]; exact live_hm_sub 18 1 (by decide) 0 (by decide))
      ((CodeAt.fetch_at codeAt_g_hash_merge_m 18 0x00000073#32 rfl t2 p2).trans decode_ecall) e5_2
      (hashArgumentsValid_of t2 ADDR_HBUF ADDR_HOUT 1 e10_2 e11_2 e12_2 le_rfl (by decide) (by decide) (by decide) (by decide))
      ⟨Or.inl (by rw [e10_2, e11_2]; decide), Or.inl (by rw [e12_2]; decide)⟩ fun ans => ?_
    set t3 := writeHash t2 ans
    have p3 : t3.pc = HM_G 19 := by change t2.pc + 4#64 = HM_G 19; rw [p2]; decide
    have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => writeHash_getReg t2 ans r
    have m3 : ∀ a : Word, ¬ (0x1040 ≤ a.toNat ∧ a.toNat < 0x1060) → t3.getMem a = t2.getMem a := fun a ha =>
      writeHash_getMem_ne t2 ans a
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
    have sRet := symRun_psteps_sound hmRetSym_g (CodeAt.sub codeAt_g_hash_merge_m 19 1 (by decide))
      (live_take (live_hm_sub 19 1 (by decide))) t3 p3 trivial (by decide +kernel)
    refine SafeExec.of_psteps sRet ?_
    set t4 := hmRetSym_g.res.toState t3 with ht4
    have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
    have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    have p4 : t4.pc = MS 393 := by
      have h1_1 : t1.getReg .x1 = MS 393 := by simp only [ht1, Result.toState_getReg, hjoinHeadSym.res, RegFile.get, E.eval]; decide
      simp only [ht4, Result.toState_pc, hmRetSym_g.res, E.eval, BinOp.eval, r3 .x1, r2 .x1 (by decide), h1_1]; decide
    have sMid := symRun_psteps_sound hjoinMidSym (CodeAt.sub codeAt_hjoin 12 1 (by decide))
      (live_take (live_ms1 393 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
    refine SafeExec.of_psteps sMid ?_
    set t5 := hjoinMidSym.res.toState t4 with ht5
    have r5 : RegsPreserved [.x1] t4 t5 := SymState.regsPreserved rfl t4 _
    have m5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
    obtain ⟨t6, sHout, p6, _, r6, m6⟩ := hout_psteps (s := t5) (by simp only [ht5, Result.toState_pc, hjoinMidSym.res, E.eval]; decide)
    refine SafeExec.of_psteps sHout ?_
    have p6' : t6.pc = MS 394 := by
      have h1_5 : t5.getReg .x1 = MS 394 := by simp only [ht5, Result.toState_getReg, hjoinMidSym.res, RegFile.get, E.eval]; decide
      rw [p6, h1_5]; decide
    have hsp6 : t6.getReg .x2 = 0xfffcf0#64 :=
      (r6 .x2 (by decide)).trans ((r5 .x2 (by decide)).trans ((r4 .x2).trans ((r3 .x2).trans ((r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans e.sp)))))
    have hoblT : hjoinTailSym.res.obligsSafe t6 := by
      simp only [Result.obligsSafe, hjoinTailSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp6]; decide
    have sTail := symRun_psteps_sound hjoinTailSym (CodeAt.sub codeAt_hjoin 13 2 (by decide))
      (live_take (live_ms1 394 2 (by decide) (by decide))) t6 p6' hoblT (by decide +kernel)
    refine SafeExec.of_psteps sTail ?_
    set t7 := hjoinTailSym.res.toState t6 with ht7
    have r7 : RegsPreserved [.x1] t6 t7 := SymState.regsPreserved rfl t6 _
    have m7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
    have hmem_out : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) → a ≠ 0xfffd68#64 → t7.getMem a = s.getMem a := fun a h1 h2 => by
      rw [m7, m6, m5, m4, m3 a (by omega), m2 a (by omega), m1, if_neg h2]
    have hra6 : t6.getMem (t6.getReg .x2 + 120#64) = s.getReg .x1 := by
      rw [hsp6, show (0xfffcf0#64 + 120#64 : Word) = 0xfffd68#64 by decide, m6, m5, m4, m3 _ (by decide), m2 _ (by decide), m1, if_pos rfl]
    have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t7 := by
      intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; simp only [ht7, Result.toState_getReg, hjoinTailSym.res, RegFile.get, E.eval, BinOp.eval, hra6]
      · exact (r7 r (by simp [hr1])).trans ((r6 r (not_mem_of_sub hr (by decide))).trans
          ((r5 r (by simp [hr1])).trans ((r4 r).trans ((r3 r).trans
          ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub_ne hr1 hr (by decide))))))))
    exact hcont _ t7 (by omega)
      (by simp only [ht7, Result.toState_pc, hjoinTailSym.res, E.eval, BinOp.eval, hra6, not_one_64])
      (e.of_preserved hreg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m.of_scratch (fun a ha => hmem_out a (by omega) (by intro he; rw [he] at ha; simp at ha)))
      hreg (fun _ _ => trivial) hmem_out

shrincs_block htip0Sym := symRun {} ((CODE_ms_htip.drop 0).take 1) (MS 396) 5
shrincs_block htip1Sym := symRun {} ((CODE_ms_htip.drop 1).take 7) (MS 397) 10
shrincs_block htip2Sym := symRun {} ((CODE_ms_htip.drop 8).take 4) (MS 404) 8
shrincs_block htip3Sym := symRun {} ((CODE_ms_htip.drop 12).take 1) (MS 408) 5
shrincs_block pad0aSym := symRun {} ((CODE_KG_tip_pad.drop 0).take 7) KG_PC_tip_pad 12
shrincs_block pad0bSym := symRun {} ((CODE_KG_tip_pad.drop 7).take 5) (KG_PC_tip_pad + 28#64) 10
shrincs_block pad1aSym := symRun {} ((CODE_KG_tip_pad.drop 12).take 5) (KG_PC_tip_pad + 48#64) 10
shrincs_block pad1bSym := symRun {} ((CODE_KG_tip_pad.drop 17).take 5) (KG_PC_tip_pad + 68#64) 10
shrincs_block pad2Sym  := symRun {} ((CODE_KG_tip_pad.drop 22).take 12) (KG_PC_tip_pad + 88#64) 18
shrincs_block padJmpSym := symRun {} ((CODE_KG_tip_pad.drop 35).take 1) (KG_PC_tip_pad + 140#64) 5

private theorem htip_safe {s : MachineState} {i : Nat} (hi1 : 412 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 396) (e : MsEnv s) (m : MsSafeMem s) (hn : AtNode i s)
    {fuel : Nat}
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
      t.getReg .x12 = 0#64 → MsEnv t → MsSafeMem t →
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] s t →
      (∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) → t.getMem a = s.getMem a) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i (by omega) hi2).1
    have hlf : tipLfOf i < 412 := (row_bounds.2.2.2 i hi1 hi2).1
    have s0a := symRun_psteps_sound htip0Sym (CodeAt.sub codeAt_htip 0 1 (by decide))
      (live_take (live_ms1 396 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
    refine SafeExec.of_psteps s0a ?_
    set t0a := htip0Sym.res.toState s with ht0a
    have r0a : ∀ r, t0a.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
    have m0a : ∀ a, t0a.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have p0a : t0a.pc = MS 397 := by simp only [ht0a, Result.toState_pc, htip0Sym.res, E.eval, CmpOp.eval, e.x23]; decide
    have s0b := symRun_psteps_sound htip1Sym (CodeAt.sub codeAt_htip 1 7 (by decide))
      (live_take (live_ms1 397 7 (by decide) (by decide))) t0a p0a
      (by simp only [Result.obligsSafe, htip1Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r0a, hn.2]
          exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
            (Or.inr (by simp only [wadd, wof, VM_HI]; omega))) (by decide +kernel)
    refine SafeExec.of_psteps s0b ?_
    set t0b := htip1Sym.res.toState t0a with ht0b
    have r0b : RegsPreserved [.x6, .x7, .x11] t0a t0b := SymState.regsPreserved rfl t0a _
    have m0b : ∀ a, t0b.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t0a _ a).trans (m0a a)
    have hm48 : s.getMem (s.getReg .x9 + 48#64) = rowW (Nat.log2 i) 6 := by
      rw [hn.2]; exact m.row_get hd (j := 6) (by decide)
    set h := rowW (Nat.log2 i) 6 + (BitVec.ofNat 64 i <<< 16) + BitVec.ofNat 64 (2 ^ 64 - 256)
    have heq_h : rowW (Nat.log2 i) 6 + (BitVec.ofNat 64 i <<< ((16#64).toNat % 64)) + 0xffffffffffffff00#64 = h := by
      simp [h]
    have heq_sub : BitVec.ofNat 64 i - 412#64 = BitVec.ofNat 64 (i - 412) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, wof]; omega
    have heq_sr : (h >>> ((16#64).toNat % 64)).toNat = h.toNat / 65536 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hx7_0b : t0b.getReg .x7 = h >>> ((16#64).toNat % 64) := by
      simp only [ht0b, Result.toState_getReg, htip1Sym.res, RegFile.get, E.eval, BinOp.eval, r0a, m0a, hn.1, hm48, heq_h]
    have hx11_0b : t0b.getReg .x11 = BitVec.ofNat 64 (i - 412) := by
      simp only [ht0b, Result.toState_getReg, htip1Sym.res, RegFile.get, E.eval, BinOp.eval, r0a, e.x20, hn.1, heq_sub]
    obtain ⟨t0c, k0c, s0c, p0c, hx7_0c, r0c, m0c⟩ :
        ∃ t0c k0c, PSteps kgGuestImage LivePC t0b k0c k0c t0c ∧ t0c.pc = MS 408 ∧
          t0c.getReg .x7 = BitVec.ofNat 64 (tipLfOf i) ∧
          RegsPreserved [.x6, .x7, .x11] t0b t0c ∧ (∀ a, t0c.getMem a = s.getMem a) := by
      set q := h.toNat / 65536 with hq_def
      have hq_lt : q < 2 ^ 48 := by have := h.isLt; omega
      have hsr_q : (h >>> ((16#64).toNat % 64)).toNat = q := heq_sr
      by_cases hc : i - 412 ≥ q
      · have hult : (BitVec.ofNat 64 (i - 412)).ult (h >>> ((16#64).toNat % 64)) = false := by
          rw [BitVec.ult, hsr_q, wof, Nat.mod_eq_of_lt (by omega : i - 412 < 2 ^ 64), decide_eq_false (by omega)]
        have p0b : t0b.pc = MS 408 := by
          simp only [ht0b, Result.toState_pc, htip1Sym.res, E.eval, BinOp.eval, CmpOp.eval, r0a, m0a, e.x20, hn.1, hm48, heq_sub, heq_h, hult]; decide
        refine ⟨t0b, 0, PSteps.refl t0b, p0b, ?_, fun _ _ => rfl, m0b⟩
        rw [hx7_0b]; unfold tipLfOf; simp only [h, ← hq_def, hc, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq; rw [hsr_q, wof, Nat.mod_eq_of_lt (by omega)]
      · have hult : (BitVec.ofNat 64 (i - 412)).ult (h >>> ((16#64).toNat % 64)) = true := by
          rw [BitVec.ult, hsr_q, wof, Nat.mod_eq_of_lt (by omega : i - 412 < 2 ^ 64), decide_eq_true (by omega)]
        have p0b : t0b.pc = MS 404 := by
          simp only [ht0b, Result.toState_pc, htip1Sym.res, E.eval, BinOp.eval, CmpOp.eval, r0a, m0a, e.x20, hn.1, hm48, heq_sub, heq_h, hult]; decide
        have s2 := symRun_psteps_sound htip2Sym (CodeAt.sub codeAt_htip 8 4 (by decide))
          (live_take (live_ms1 404 4 (by decide) (by decide))) t0b p0b trivial (by decide +kernel)
        set t2 := htip2Sym.res.toState t0b with ht2
        refine ⟨t2, 4, s2, rfl, ?_, SymState.regsPreserved rfl t0b _, fun a => (SymState.memEq_of_nil rfl t0b _ a).trans (m0b a)⟩
        simp only [ht2, Result.toState_getReg, htip2Sym.res, RegFile.get, E.eval, BinOp.eval, hx7_0b, hx11_0b]
        unfold tipLfOf; simp only [h, ← hq_def, hc, ↓reduceIte]
        have hsub : (h >>> ((16#64).toNat % 64) - BitVec.ofNat 64 (i - 412)).toNat = q - (i - 412) := by
          rw [BitVec.toNat_sub, hsr_q, wof, Nat.mod_eq_of_lt (by omega : i - 412 < 2 ^ 64)]
          have : 2 ^ 64 - (i - 412) + q = 2 ^ 64 + (q - (i - 412)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsr_q, hsub, wof, Nat.mod_eq_of_lt (by omega)]
    refine SafeExec.of_psteps s0c ?_
    have s0d := symRun_psteps_sound htip3Sym (CodeAt.sub codeAt_htip 12 1 (by decide))
      (live_take (live_ms1 408 1 (by decide) (by decide))) t0c p0c trivial (by decide +kernel)
    refine SafeExec.of_psteps s0d ?_
    set t1 := htip3Sym.res.toState t0c with ht1
    have r1 : RegsPreserved [.x6, .x7, .x11] s t1 := fun r hr =>
      (SymState.regsPreserved (clob := []) rfl t0c _ r (by simp)).trans ((r0c r hr).trans ((r0b r hr).trans (r0a r)))
    have m1 : ∀ a, t1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t0c _ a).trans (m0c a)
    have p1 : t1.pc = KG_PC_tip_pad := by simp only [ht1, Result.toState_pc, htip3Sym.res, E.eval]
    have hx7_1 : t1.getReg .x7 = BitVec.ofNat 64 (tipLfOf i) :=
      (SymState.regsPreserved (clob := []) rfl t0c _ .x7 (by simp)).trans hx7_0c
    have hbase := shl96 (tipLfOf i) hlf
    have sP0a := symRun_psteps_sound pad0aSym (CodeAt.sub codeAt_pad 0 7 (by decide))
      (live_take (live_pad 0 7 (by decide))) t1 p1
      (by simp only [Result.obligsSafe, pad0aSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]) (by decide +kernel)
    refine SafeExec.of_psteps sP0a ?_
    set t1a0 := pad0aSym.res.toState t1 with ht1a0
    have rP0a : RegsPreserved [.x7, .x10, .x11] t1 t1a0 := SymState.regsPreserved rfl t1 _
    have mP0a : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t1a0.getMem a = t1.getMem a := fun a ha => by
      simp only [ht1a0, Result.toState, SymState.toState_getMem, pad0aSym.res, memEval, Addr.eval, E.eval]
      exact if_ne_hbuf ha (by decide)
    have h7_1a0 : (t1a0.getReg .x7).toNat = 0x70000 + 96 * tipLfOf i := by
      simp only [ht1a0, Result.toState_getReg, pad0aSym.res, RegFile.get, E.eval, BinOp.eval, hx7_1]; exact hbase
    have h10_1a0 : t1a0.getReg .x10 = ADDR_HBUF := rfl
    have hoblP0b : pad0bSym.res.obligsSafe t1a0 := by
      simp only [Result.obligsSafe, pad0bSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_1a0, ADDR_HBUF, BitVec.add_zero]
      exact ⟨align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_add_safe h7_1a0 (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_add_safe h7_1a0 (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_safe (by omega) (by have : MEMORY_BYTES = 0x1000000 := rfl; omega) (Or.inl (by have : VM_LO = 0xfd0000 := rfl; omega))⟩
    have sP0b := symRun_psteps_sound pad0bSym (CodeAt.sub codeAt_pad 7 5 (by decide))
      (live_take (live_pad 7 5 (by decide))) t1a0 rfl hoblP0b (by decide +kernel)
    refine SafeExec.of_psteps sP0b ?_
    set t1a := pad0bSym.res.toState t1a0 with ht1a
    have rP0b : RegsPreserved [.x11, .x12, .x13] t1a0 t1a := SymState.regsPreserved rfl t1a0 _
    have mP0b : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t1a.getMem a = t1a0.getMem a := fun a ha => by
      simp only [ht1a, Result.toState, SymState.toState_getMem, pad0bSym.res, memEval, Addr.eval, E.eval, h10_1a0, ADDR_HBUF]
      repeat rw [if_ne_hbuf ha]
      all_goals first | rfl | decide
    have h7_1a : (t1a.getReg .x7).toNat = 0x70000 + 96 * tipLfOf i := by rw [rP0b .x7 (by decide)]; exact h7_1a0
    have h10_1a : t1a.getReg .x10 = ADDR_HBUF := (rP0b .x10 (by decide)).trans h10_1a0
    have hoblP1a : pad1aSym.res.obligsSafe t1a := by
      simp only [Result.obligsSafe, pad1aSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_1a, ADDR_HBUF]
      exact ⟨align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_add_safe h7_1a (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_add_safe h7_1a (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_add_safe h7_1a (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega)⟩
    have sP1a := symRun_psteps_sound pad1aSym (CodeAt.sub codeAt_pad 12 5 (by decide))
      (live_take (live_pad 12 5 (by decide))) t1a rfl hoblP1a (by decide +kernel)
    refine SafeExec.of_psteps sP1a ?_
    set t1b0 := pad1aSym.res.toState t1a with ht1b0
    have rP1a : RegsPreserved [.x11, .x12, .x14] t1a t1b0 := SymState.regsPreserved rfl t1a _
    have mP1a : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t1b0.getMem a = t1a.getMem a := fun a ha => by
      simp only [ht1b0, Result.toState, SymState.toState_getMem, pad1aSym.res, memEval, Addr.eval, E.eval, h10_1a, ADDR_HBUF]
      repeat rw [if_ne_hbuf ha]
      all_goals first | rfl | decide
    have h7_1b0 : (t1b0.getReg .x7).toNat = 0x70000 + 96 * tipLfOf i := by rw [rP1a .x7 (by decide)]; exact h7_1a
    have h10_1b0 : t1b0.getReg .x10 = ADDR_HBUF := (rP1a .x10 (by decide)).trans h10_1a
    have hoblP1b : pad1bSym.res.obligsSafe t1b0 := by
      simp only [Result.obligsSafe, pad1bSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_1b0, ADDR_HBUF]
      exact ⟨align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_safe (by decide) (by decide) (Or.inl (by decide)),
        align8_add_safe h7_1b0 (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_add_safe h7_1b0 (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega),
        align8_add_safe h7_1b0 (by omega) (by have : VM_LO = 0xfd0000 := rfl; omega)⟩
    have sP1b := symRun_psteps_sound pad1bSym (CodeAt.sub codeAt_pad 17 5 (by decide))
      (live_take (live_pad 17 5 (by decide))) t1b0 rfl hoblP1b (by decide +kernel)
    refine SafeExec.of_psteps sP1b ?_
    set t1b := pad1bSym.res.toState t1b0 with ht1b
    have rP1b : RegsPreserved [.x11, .x12, .x15] t1b0 t1b := SymState.regsPreserved rfl t1b0 _
    have mP1b : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t1b.getMem a = t1b0.getMem a := fun a ha => by
      simp only [ht1b, Result.toState, SymState.toState_getMem, pad1bSym.res, memEval, Addr.eval, E.eval, h10_1b0, ADDR_HBUF]
      repeat rw [if_ne_hbuf ha]
      all_goals first | rfl | decide
    have h10_1b : t1b.getReg .x10 = ADDR_HBUF := (rP1b .x10 (by decide)).trans h10_1b0
    have sP2 := symRun_psteps_sound pad2Sym (CodeAt.sub codeAt_pad 22 12 (by decide))
      (live_take (live_pad 22 12 (by decide))) t1b rfl
      (by simp only [Result.obligsSafe, pad2Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_1b, ADDR_HBUF]; decide) (by decide +kernel)
    refine SafeExec.of_psteps sP2 ?_
    set t2 := pad2Sym.res.toState t1b with ht2
    have rP2 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15] t1b t2 := SymState.regsPreserved rfl t1b _
    have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] t1 t2 := fun r hr =>
      (rP2 r (not_mem_of_sub hr (by decide))).trans ((rP1b r (not_mem_of_sub hr (by decide))).trans
        ((rP1a r (not_mem_of_sub hr (by decide))).trans ((rP0b r (not_mem_of_sub hr (by decide))).trans
          (rP0a r (not_mem_of_sub hr (by decide))))))
    have m2 : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1040) → t2.getMem a = t1.getMem a := fun a ha => by
      have h2b : t2.getMem a = t1b.getMem a := by
        simp only [ht2, Result.toState, SymState.toState_getMem, pad2Sym.res, memEval, Addr.eval, E.eval, h10_1b, ADDR_HBUF]
        exact if_ne_hbuf ha (by decide)
      exact h2b.trans ((mP1b a ha).trans ((mP1a a ha).trans ((mP0b a ha).trans (mP0a a ha))))
    have p2 : t2.pc = KG_PC_tip_pad + 136#64 := rfl
    have e5_2 : t2.getReg .x5 = 0#64 := rfl
    have e10_2 : t2.getReg .x10 = ADDR_HBUF := (rP2 .x10 (by decide)).trans h10_1b
    have e11_2 : t2.getReg .x11 = 64#64 := rfl
    have e12_2 : t2.getReg .x12 = ADDR_HOUT := by
      simp only [ht2, Result.toState_getReg, pad2Sym.res, RegFile.get, E.eval, BinOp.eval, h10_1b]; decide
    refine SafeExec.of_hash (by rw [p2]; exact live_pad 34 1 (by decide) 0 (by decide))
      ((CodeAt.fetch_at codeAt_pad 34 0x00000073#32 rfl t2 p2).trans decode_ecall) e5_2
      (hashArgumentsValid_of t2 ADDR_HBUF ADDR_HOUT 1 e10_2 e11_2 e12_2 le_rfl (by decide) (by decide) (by decide) (by decide))
      ⟨Or.inl (by rw [e10_2, e11_2]; decide), Or.inl (by rw [e12_2]; decide)⟩ fun ans => ?_
    set t3 := writeHash t2 ans
    have p3 : t3.pc = KG_PC_tip_pad + 140#64 := by change t2.pc + 4#64 = _; rw [p2]; decide
    have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => writeHash_getReg t2 ans r
    have m3 : ∀ a : Word, ¬ (0x1040 ≤ a.toNat ∧ a.toNat < 0x1060) → t3.getMem a = t2.getMem a := fun a ha =>
      writeHash_getMem_ne t2 ans a
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
        (by rw [e12_2]; intro he; rw [he] at ha; simp [ADDR_HOUT] at ha)
    have sJmp := symRun_psteps_sound padJmpSym (CodeAt.sub codeAt_pad 35 1 (by decide))
      (live_take (live_pad 35 1 (by decide))) t3 p3 trivial (by decide +kernel)
    refine SafeExec.of_psteps sJmp ?_
    set t4 := padJmpSym.res.toState t3 with ht4
    have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
    have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    obtain ⟨t5, sHout, p5, x12_5, r5, m5⟩ := hout_psteps (s := t4) (by simp only [ht4, Result.toState_pc, padJmpSym.res, E.eval]; decide)
    refine SafeExec.of_psteps sHout ?_
    have hmem_out : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) → t5.getMem a = s.getMem a := fun a ha => by
      rw [m5, m4, m3 a (by omega), m2 a (by omega), m1]
    have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] s t5 := fun r hr =>
      (r5 r (not_mem_of_sub hr (by decide))).trans ((r4 r).trans ((r3 r).trans
        ((r2 r hr).trans (r1 r (not_mem_of_sub hr (by decide))))))
    exact hcont _ t5 (by omega)
      (by rw [p5, r4 .x1, r3 .x1, r2 .x1 (by decide), r1 .x1 (by decide)])
      x12_5
      (e.of_preserved hreg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m.of_scratch (fun a ha => hmem_out a (by omega)))
      hreg hmem_out

-- #### 2e. `ms_append` (`MS 420`, 14 words)
shrincs_block appendSym := symRun {} CODE_ms_append (MS 420) 20

private theorem append_psteps {s : MachineState} {i n : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hn1 : n < 15359) (hpc : s.pc = MS 420) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h24 : s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 n) (h12 : LanesOk (s.getReg .x12)) :
    ∃ t, PSteps kgGuestImage LivePC s 14 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 (n + 1) ∧
      MsEnv t ∧ MsSafeMem t ∧ RegsPreserved [.x5, .x6, .x13, .x25] s t ∧
      t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) = BitVec.ofNat 64 (n + 1) ∧
      (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) ∧
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) ∧
      t.getMem 0xfffd60#64 = s.getMem 0xfffd60#64 := by
  have hd : Nat.log2 i ≤ 9 := (row_bounds.2.1 i hi1 hi2).1
  have hm0 : s.getMem (0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i)) = rowW (Nat.log2 i) 0 := by
    simpa using m.row_get hd (j := 0) (by decide)
  have hm8 : s.getMem (0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) + 8#64) = rowW (Nat.log2 i) 1 :=
    m.row_get hd (j := 1) (by decide)
  have h24n := shl24 n (by omega)
  have ha0 := eb_addr_props hi1 hi2 (k := n) (o := 0) (by omega) (Or.inl rfl)
  simp only [Nat.add_zero] at ha0
  have ha8 := eb_addr_props hi1 hi2 (k := n) (o := 8) (by omega) (Or.inr (Or.inl rfl))
  have ha16 := eb_addr_props hi1 hi2 (k := n) (o := 16) (by omega) (Or.inr (Or.inr rfl))
  have hbase_eq : rowW (Nat.log2 i) 1 * BitVec.ofNat 64 i + rowW (Nat.log2 i) 0 + BitVec.ofNat 64 (24 * n) = ebOf i + BitVec.ofNat 64 (24 * n) := by
    unfold ebOf; rw [BitVec.add_comm (rowW _ 1 * _)]
  have h8eq : (ebOf i + BitVec.ofNat 64 (24 * n)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * n + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have h16eq : (ebOf i + BitVec.ofNat 64 (24 * n)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * n + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hobl : appendSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, appendSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      hat.1, hat.2, h24, h25, BitVec.add_zero, hm0, hm8, sh_1, sh_3, h24n, hbase_eq, h8eq, h16eq]
    refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
      align8_safe ha8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
      align8_safe ha0.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))⟩
  have st := symRun_psteps_sound appendSym codeAt_append (fun j hj => live_ms2 420 14 (by decide) (by decide) j hj) s hpc hobl (by decide +kernel)
  set t := appendSym.res.toState s with ht
  have r : RegsPreserved [.x5, .x6, .x13, .x25] s t := SymState.regsPreserved rfl s _
  have hm : ∀ a, t.getMem a =
      if a = 0x110000#64 + BitVec.ofNat 64 (32 * i) then BitVec.ofNat 64 (n + 1)
      else if a = ebOf i + BitVec.ofNat 64 (24 * n + 16) then s.getReg .x12
      else if a = ebOf i + BitVec.ofNat 64 (24 * n + 8) then s.getReg .x11
      else if a = ebOf i + BitVec.ofNat 64 (24 * n) then s.getReg .x10
      else s.getMem a := fun a => by
    have hn1_eq : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    simp only [ht, Result.toState, SymState.toState_getMem, appendSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hat.1, hat.2, h24, h25, BitVec.add_zero, hm0, hm8, sh_1, sh_3, h24n, hbase_eq, h8eq, h16eq, hn1_eq]
  have hmt : MsSafeMem t := m.of_set_mem fun a => by
    rw [hm a]
    split_ifs with h1 h2 h3 h4
    · exact Or.inr (Or.inl ⟨i, hi2, h1, by simp only [wof]; omega⟩)
    · rw [h2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha16.2.1, ha16.2.2.1, fun _ => h12⟩)))))))
    · rw [h3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha8.2.1, ha8.2.2.1, fun h => absurd h (ha8.2.2.2.2.2 (Or.inr rfl))⟩)))))))
    · rw [h4]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0.2.1, ha0.2.2.1, fun h => absurd h (ha0.2.2.2.2.2 (Or.inl trivial))⟩)))))))
    · exact Or.inl rfl
  refine ⟨t, st, by simp only [ht, Result.toState_pc, appendSym.res, E.eval, BinOp.eval, not_one_64], ?_,
    e.of_preserved r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hmt, r, by rw [hm, if_pos rfl], ?_, ?_, ?_⟩
  · simp only [ht, Result.toState_getReg, appendSym.res, RegFile.get, E.eval, BinOp.eval, h25]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · intro j hj hne
    rw [hm, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha16.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha8.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha0.1] at this; simp only [wadd, wof] at this; omega)]
  · intro j hj
    rw [hm, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha16.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha8.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha0.1] at this; simp only [wadd, wof] at this; omega)]
  · rw [hm, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha16.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha8.1] at this; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; rw [ha0.1] at this; simp only [wadd, wof] at this; omega)]

-- #### 2f. `ms_link` (`MS 434`, 33 words)
shrincs_block linkHeadSym := symRun {} ((CODE_ms_link.drop 0).take 8) (MS 434) 12
shrincs_block linkMidSym  := symRun {} ((CODE_ms_link.drop 8).take 7) (MS 442) 10
shrincs_block linkBr0Sym  := symRun {} ((CODE_ms_link.drop 15).take 3) (MS 449) 6
shrincs_block linkBr1Sym  := symRun {} ((CODE_ms_link.drop 18).take 15) (MS 452) 20

private theorem link_psteps {s : MachineState} {i idx : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hidx : idx < 15360) (hpc : s.pc = MS 434) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 idx) (h13 : s.getReg .x13 = ebOf i)
    (h14 : s.getReg .x14 = 32#64 ∨ s.getReg .x14 = 48#64)
    (h15 : s.getReg .x15 = lbBaseOf i ∨ s.getReg .x15 = ubBaseOf i)
    (h31 : (s.getReg .x31).toNat ≤ maskOf i) :
    ∃ t k, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k k t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (t.getReg .x30).toNat ≤ 8 * maskOf i ∧ (t.getReg .x30).toNat % 8 = 0 ∧
      MsEnv t ∧ MsSafeMem t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      (∀ a : Word, a.toNat < 0x190000 ∨ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) ∨ 0xdd3000 ≤ a.toNat → t.getMem a = s.getMem a) := by
  have ha0 := eb_addr_props hi1 hi2 (k := idx) (o := 0) (by omega) (Or.inl rfl)
  simp only [Nat.add_zero] at ha0
  have h24i := shl24 idx (by omega)
  have hobl0 : linkHeadSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, linkHeadSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h10, h13, sh_1, sh_3, h24i, BitVec.add_zero]
    exact align8_safe ha0.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
  have s0 := symRun_psteps_sound linkHeadSym (CodeAt.sub codeAt_link 0 8 (by decide))
    (live_take (live_ms2 434 8 (by decide) (by decide))) s hpc hobl0 (by decide +kernel)
  set t1 := linkHeadSym.res.toState s with ht1
  have r1 : RegsPreserved [.x5, .x7, .x30] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = MS 415 := by simp only [ht1, Result.toState_pc, linkHeadSym.res, E.eval]; decide
  have hx7_1 : t1.getReg .x7 = MS 442 := by simp only [ht1, Result.toState_getReg, linkHeadSym.res, RegFile.get, E.eval]; decide
  have hx30_lt : (t1.getReg .x30).toNat ≤ 8 * maskOf i ∧ (t1.getReg .x30).toNat % 8 = 0 := by
    have hmv : ((s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx))) &&& s.getReg .x31).toNat ≤ maskOf i :=
      (bv_and_le_right _ _).trans h31
    have hmk_le : maskOf i ≤ 1811967 := by
      have := (row_bounds.2.1 i hi1 hi2).2.2.2.2.2.2.2.2.2.1; omega
    simp only [ht1, Result.toState_getReg, linkHeadSym.res, RegFile.get, E.eval, BinOp.eval, h10, h13, sh_1, sh_3, h24i, BitVec.add_zero,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t2, k2, hk2, sF5, p2, hx6_2, r2, m2⟩ :=
    fix5_psteps hi1 hi2 p1 (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m.of_mem_eq m1) ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
  have p2' : t2.pc = MS 442 := by rw [p2, hx7_1]; decide
  have h15_2 : t2.getReg .x15 = s.getReg .x15 := (r2 .x15 (by decide)).trans (r1 .x15 (by decide))
  have h8_2 : t2.getReg .x8 = BitVec.ofNat 64 i := (r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)
  have h30_2 : t2.getReg .x30 = t1.getReg .x30 := r2 .x30 (by decide)
  have hrb := row_bounds.2.1 i hi1 hi2
  have hsh_mod : (BitVec.ofNat 64 (shiftOf i)).toNat % 64 = shiftOf i := by simp only [wof]; omega
  set bktA : Word := (BitVec.ofNat 64 i <<< shiftOf i) + s.getReg .x15 + t1.getReg .x30
  have hbktA : bktA.toNat % 8 = 0 ∧ 0x5b8000 ≤ bktA.toNat ∧ bktA.toNat < 0xdd3000 := by
    have hbase_eq : (BitVec.ofNat 64 i <<< shiftOf i) + s.getReg .x15 = lbOf i ∨
        (BitVec.ofNat 64 i <<< shiftOf i) + s.getReg .x15 = ubOf i := by
      rcases h15 with h | h
      · left; rw [h, BitVec.add_comm]; rfl
      · right; rw [h, BitVec.add_comm]; rfl
    rcases hbase_eq with hb | hb
    · have hto : bktA.toNat = (lbOf i).toNat + (t1.getReg .x30).toNat := by
        simp only [bktA, hb, wadd]; omega
      omega
    · have hto : bktA.toNat = (ubOf i).toNat + (t1.getReg .x30).toNat := by
        simp only [bktA, hb, wadd]; omega
      omega
  have hoblM : linkMidSym.res.obligsSafe t2 := by
    simp only [Result.obligsSafe, linkMidSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h8_2, hx6_2, h15_2, h30_2, hsh_mod, BitVec.add_zero]
    change safeAccessValid bktA 8 = true
    exact align8_safe hbktA.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
  have sM := symRun_psteps_sound linkMidSym (CodeAt.sub codeAt_link 8 7 (by decide))
    (live_take (live_ms2 442 7 (by decide) (by decide))) t2 p2' hoblM (by decide +kernel)
  set t3 := linkMidSym.res.toState t2 with ht3
  have r3 : RegsPreserved [.x6, .x7, .x10, .x29] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have h6_3 : t3.getReg .x6 = bktA := by
    simp only [ht3, Result.toState_getReg, linkMidSym.res, RegFile.get, E.eval, BinOp.eval, h8_2, hx6_2, h15_2, h30_2, hsh_mod]; rfl
  have h10_3 : t3.getReg .x10 = BitVec.ofNat 64 (idx + 1) := by
    have h10_2 : t2.getReg .x10 = BitVec.ofNat 64 idx := (r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)
    simp only [ht3, Result.toState_getReg, linkMidSym.res, RegFile.get, E.eval, BinOp.eval, h10_2]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 (idx + 1) <<< 32 := by
    have h10_2 : t2.getReg .x10 = BitVec.ofNat 64 idx := (r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)
    have h1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    simp only [ht3, Result.toState_getReg, linkMidSym.res, RegFile.get, E.eval, BinOp.eval, h10_2, h1, sh_32]
  have h7_3 : t3.getReg .x7 = s.getMem bktA := by
    simp only [ht3, Result.toState_getReg, linkMidSym.res, RegFile.get, E.eval, BinOp.eval, h8_2, hx6_2, h15_2, h30_2, hsh_mod, BitVec.add_zero, m2, m1]; rfl
  have hbkt7 : BktWordOk (s.getMem bktA) := m.bkt bktA hbktA.2.1 hbktA.2.2 hbktA.1
  by_cases hz : s.getMem bktA = 0#64
  · have p3 : t3.pc = MS 449 := by
      simp only [ht3, Result.toState_pc, linkMidSym.res, E.eval, BinOp.eval, CmpOp.eval, h8_2, hx6_2, h15_2, h30_2, hsh_mod, BitVec.add_zero, m2, m1]
      change (if (s.getMem bktA != 0#64) = true then _ else _) = _; rw [hz]; decide
    have hobl0' : linkBr0Sym.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, linkBr0Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h6_3, BitVec.add_zero]
      exact align8_safe hbktA.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
    have sB0 := symRun_psteps_sound linkBr0Sym (CodeAt.sub codeAt_link 15 3 (by decide))
      (live_take (live_ms2 449 3 (by decide) (by decide))) t3 p3 hobl0' (by decide +kernel)
    set t4 := linkBr0Sym.res.toState t3 with ht4
    have r4 : RegsPreserved [.x7] t3 t4 := SymState.regsPreserved rfl t3 _
    have hm4 : ∀ a, t4.getMem a = if a = bktA then BitVec.ofNat 64 (idx + 1) ||| (BitVec.ofNat 64 (idx + 1) <<< 32) else s.getMem a := fun a => by
      simp only [ht4, Result.toState, SymState.toState_getMem, linkBr0Sym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6_3, h29_3, h10_3, BitVec.add_zero, m3, m2, m1, BitVec.or_comm]
    have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t4 := fun r hr =>
      (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans
        ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
    have hx30_4 : t4.getReg .x30 = t1.getReg .x30 := (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans h30_2)
    refine ⟨t4, 8 + k2 + 7 + 3, by omega, ((s0.trans sF5).trans sM).trans sB0,
      by simp only [ht4, Result.toState_pc, linkBr0Sym.res, E.eval, BinOp.eval, r3 .x1 (by decide), r2 .x1 (by decide), r1 .x1 (by decide), not_one_64],
      by rw [hx30_4]; exact hx30_lt.1, by rw [hx30_4]; exact hx30_lt.2,
      e.of_preserved hreg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      m.of_set_bkt hbktA.2.1 hbktA.2.2 (bktWordOk_mk (by simp only [wof]; omega) (by simp only [wof]; omega) (by simp only [wof]; omega)) hm4,
      hreg, fun a ha => by rw [hm4, if_neg (by intro he; rw [he] at ha; omega)]⟩
  · have hne : (s.getMem bktA != 0#64) = true := bne_iff_ne.mpr hz
    have p3 : t3.pc = MS 452 := by
      simp only [ht3, Result.toState_pc, linkMidSym.res, E.eval, BinOp.eval, CmpOp.eval, h8_2, hx6_2, h15_2, h30_2, hsh_mod, BitVec.add_zero, m2, m1]
      change (if (s.getMem bktA != 0#64) = true then _ else _) = _; rw [hne]; decide
    have hhi_pos : 0 < (s.getMem bktA >>> 32).toNat := by
      by_contra h0; exact hbkt7.2 hz (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
    have hhi_lt : (s.getMem bktA >>> 32).toNat < 16384 := halvesOk_hi hbkt7.1
    set prev : Nat := (s.getMem bktA >>> 32).toNat - 1
    have hprev_eq : (s.getMem bktA >>> 32) + 0xffffffffffffffff#64 = BitVec.ofNat 64 prev := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, prev]; omega
    have hprev_add : ∀ y : Word, y + (s.getMem bktA >>> 32) + 0xffffffffffffffff#64 = y + BitVec.ofNat 64 prev := fun y => by rw [BitVec.add_assoc, hprev_eq]
    have h24p := shl24 prev (by omega)
    have hap16 := eb_addr_props hi1 hi2 (k := prev) (o := 16) (by omega) (Or.inr (Or.inr rfl))
    have h13_3 : t3.getReg .x13 = ebOf i := (r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans ((r1 .x13 (by decide)).trans h13))
    have h14_3 : t3.getReg .x14 = s.getReg .x14 := (r3 .x14 (by decide)).trans ((r2 .x14 (by decide)).trans (r1 .x14 (by decide)))
    have hpeq : (ebOf i + BitVec.ofNat 64 (24 * prev)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * prev + 16) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hobl1' : linkBr1Sym.res.obligsSafe t3 := by
      simp only [Result.obligsSafe, linkBr1Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        h6_3, h7_3, h13_3, sh_32, hprev_eq, hprev_add, sh_1, sh_3, h24p, hpeq, BitVec.add_zero]
      refine ⟨align8_safe hbktA.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
        align8_safe hap16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
    have sB1 := symRun_psteps_sound linkBr1Sym (CodeAt.sub codeAt_link 18 15 (by decide))
      (live_take (live_ms2 452 15 (by decide) (by decide))) t3 p3 hobl1' (by decide +kernel)
    set t4 := linkBr1Sym.res.toState t3 with ht4
    have r4 : RegsPreserved [.x5, .x7, .x10, .x28] t3 t4 := SymState.regsPreserved rfl t3 _
    have h14_mod : (s.getReg .x14).toNat % 64 = (s.getReg .x14).toNat := by rcases h14 with h | h <;> rw [h] <;> decide
    have hsh_lanes : LanesOk (BitVec.ofNat 64 (idx + 1) <<< (s.getReg .x14).toNat) := by
      rcases h14 with h14 | h14
      · rw [h14]; exact lanesOk_shl32 (by simp only [wof]; omega)
      · rw [h14]; exact lanesOk_shl48 (by simp only [wof]; omega)
    have hm4 : ∀ a, t4.getMem a =
        if a = bktA then (((s.getMem bktA <<< 32) >>> 32) ||| (BitVec.ofNat 64 (idx + 1) <<< 32))
        else if a = ebOf i + BitVec.ofNat 64 (24 * prev + 16) then
          (s.getMem (ebOf i + BitVec.ofNat 64 (24 * prev + 16))) ||| (BitVec.ofNat 64 (idx + 1) <<< (s.getReg .x14).toNat)
        else s.getMem a := fun a => by
      simp only [ht4, Result.toState, SymState.toState_getMem, linkBr1Sym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6_3, h7_3, h10_3, h13_3, h14_3, h29_3, sh_32, hprev_eq, hprev_add, sh_1, sh_3, h24p, hpeq, h14_mod, BitVec.add_zero, m3, m2, m1]
    have hmt : MsSafeMem t4 := m.of_set_mem fun a => by
      rw [hm4 a]
      split_ifs with h1 h2
      · rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbktA.2.1, hbktA.2.2,
          bktWordOk_mk (halvesOk_lo hbkt7.1) (by simp only [wof]; omega) (by simp only [wof]; omega)⟩))))))))
      · rw [h2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hap16.2.1, hap16.2.2.1,
          fun _ => lanesOk_or (m.ent _ hap16.2.1 hap16.2.2.1 (hap16.2.2.2.2.1 rfl)) hsh_lanes⟩)))))))
      · exact Or.inl rfl
    have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t4 := fun r hr =>
      (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans
        ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
    have hx30_4 : t4.getReg .x30 = t1.getReg .x30 := (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans h30_2)
    refine ⟨t4, 8 + k2 + 7 + 15, by omega, ((s0.trans sF5).trans sM).trans sB1,
      by simp only [ht4, Result.toState_pc, linkBr1Sym.res, E.eval, BinOp.eval, r3 .x1 (by decide), r2 .x1 (by decide), r1 .x1 (by decide), not_one_64],
      by rw [hx30_4]; exact hx30_lt.1, by rw [hx30_4]; exact hx30_lt.2,
      e.of_preserved hreg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hmt, hreg, fun a ha => by
        rw [hm4, if_neg (by intro he; rw [he] at ha; omega), if_neg (by intro he; rw [he] at ha; omega)]⟩

-- #### 2g. `ms_mark` (`MS 467`, 28 words, CPS `SafeExec`)
shrincs_block markPre0 := symRun {} ((CODE_ms_mark.drop 0).take 2) (MS 467) 5
shrincs_block markPre1 := symRun {} ((CODE_ms_mark.drop 2).take 7) (MS 469) 10
shrincs_block markBr   := symRun {} ((CODE_ms_mark.drop 9).take 1) (MS 476) 5
shrincs_block markBodyA := symRun {} ((CODE_ms_mark.drop 10).take 12) (MS 477) 16
shrincs_block markBodyB := symRun {} ((CODE_ms_mark.drop 22).take 5) (MS 489) 8
shrincs_block markExit := symRun {} ((CODE_ms_mark.drop 27).take 1) (MS 494) 5

private theorem mark_loop_safe :
    ∀ fuel s i, 2 ≤ i → i < 824 → s.pc = MS 476 →
      MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x13 = ebOf i → s.getReg .x31 = 0x124000#64 →
      (s.getReg .x5).toNat < 15360 →
      (∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t →
        (∀ a : Word, ¬ (0x124000 ≤ a.toNat ∧ a.toNat < 0x144000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i hi1 hi2 hpc e m hat h13 h31 h5 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sBr := symRun_psteps_sound markBr (CodeAt.sub codeAt_mark 9 1 (by decide))
        (live_take (live_ms2 476 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := markBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases hz : s.getReg .x5 = 0#64
      · have p1 : t1.pc = MS 494 := by
          simp only [ht1, Result.toState_pc, markBr.res, E.eval, CmpOp.eval, hz]; decide
        have sEx := symRun_psteps_sound markExit (CodeAt.sub codeAt_mark 27 1 (by decide))
          (live_take (live_ms2 494 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sEx ?_
        set t2 := markExit.res.toState t1 with ht2
        have r2 : ∀ r, t2.getReg r = s.getReg r := fun r => (SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)).trans (r1 r)
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have : markBr.res.steps = 1 := rfl; have : markExit.res.steps = 1 := rfl; exact hcont _ t2 (by omega)
          (by simp only [ht2, Result.toState_pc, markExit.res, E.eval, BinOp.eval, r1, not_one_64])
          (e.of_regs (r2 _) (r2 _) (r2 _) (r2 _) (r2 _) (r2 _) (r2 _))
          (m.of_mem_eq m2) (fun r _ => r2 r) (fun a _ => m2 a)
      · have hne : (s.getReg .x5 == 0#64) = false := beq_false_of_ne hz
        have p1 : t1.pc = MS 477 := by
          simp only [ht1, Result.toState_pc, markBr.res, E.eval, CmpOp.eval, hne]; decide
        have hpos : 0 < (s.getReg .x5).toNat := by by_contra h0; exact hz (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
        set idx := (s.getReg .x5).toNat - 1
        have hidx_eq : s.getReg .x5 + 0xffffffffffffffff#64 = BitVec.ofNat 64 idx := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, idx]; omega
        have hidx_add : ∀ y : Word, y + s.getReg .x5 + 0xffffffffffffffff#64 = y + BitVec.ofNat 64 idx := fun y => by rw [BitVec.add_assoc, hidx_eq]
        have h24i := shl24 idx (by omega)
        have ha16 := eb_addr_props hi1 hi2 (k := idx) (o := 16) (by omega) (Or.inr (Or.inr rfl))
        have h16eq : (ebOf i + BitVec.ofNat 64 (24 * idx)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * idx + 16) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have hlane1 : (((s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 16))) <<< 32) >>> 48).toNat < 16384 :=
          lanesOk_lane1 (m.ent _ ha16.2.1 ha16.2.2.1 (ha16.2.2.2.2.1 rfl))
        set mkA : Word := 0x124000#64 + ((((s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 16))) <<< 32) >>> 48) <<< 3)
        have hmkA : 0x124000 ≤ mkA.toNat ∧ mkA.toNat < 0x144000 ∧ mkA.toNat % 8 = 0 := by
          simp only [mkA, wadd, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0x124000#64 : Word).toNat = 0x124000 from rfl]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        set nxA : Word := (BitVec.ofNat 64 idx <<< 3) + 0x172000#64
        have hnxA : 0x172000 ≤ nxA.toNat ∧ nxA.toNat < 0x190000 ∧ nxA.toNat % 8 = 0 := by
          simp only [nxA, wadd, BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq, show (0x172000#64 : Word).toNat = 0x172000 from rfl]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hoblBA : markBodyA.res.obligsSafe t1 := by
          simp only [Result.obligsSafe, markBodyA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            r1, m1, h13, h31, hidx_eq, hidx_add, sh_1, sh_3, h24i, h16eq, sh_3, sh_32, sh_48, BitVec.add_zero]
          change safeAccessValid mkA 8 = true ∧ safeAccessValid (ebOf i + BitVec.ofNat 64 (24 * idx + 16)) 8 = true
          refine ⟨align8_safe hmkA.2.2 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
        have sBA := symRun_psteps_sound markBodyA (CodeAt.sub codeAt_mark 10 12 (by decide))
          (live_take (live_ms2 477 12 (by decide) (by decide))) t1 p1 hoblBA (by decide +kernel)
        refine SafeExec.of_psteps sBA ?_
        set t2a := markBodyA.res.toState t1 with ht2a
        have r2a : RegsPreserved [.x6, .x7, .x28, .x29] t1 t2a := SymState.regsPreserved rfl t1 _
        have hm2a : ∀ a, t2a.getMem a = if a = mkA then s.getReg .x5 &&& s.getReg .x14 else s.getMem a := fun a => by
          simp only [ht2a, Result.toState, SymState.toState_getMem, markBodyA.res, memEval, Addr.eval, E.eval, BinOp.eval,
            r1, m1, h13, h31, hidx_eq, hidx_add, sh_1, sh_3, h24i, h16eq, sh_3, sh_32, sh_48, BitVec.add_zero]; rfl
        have h6_2a : t2a.getReg .x6 = BitVec.ofNat 64 idx := by
          simp only [ht2a, Result.toState_getReg, markBodyA.res, RegFile.get, E.eval, BinOp.eval, r1, hidx_eq]
        have hoblBB : markBodyB.res.obligsSafe t2a := by
          simp only [Result.obligsSafe, markBodyB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            h6_2a, sh_3, BitVec.add_zero]
          change safeAccessValid nxA 8 = true
          exact align8_safe hnxA.2.2 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
        have sBB := symRun_psteps_sound markBodyB (CodeAt.sub codeAt_mark 22 5 (by decide))
          (live_take (live_ms2 489 5 (by decide) (by decide))) t2a rfl hoblBB (by decide +kernel)
        refine SafeExec.of_psteps sBB ?_
        set t2 := markBodyB.res.toState t2a with ht2
        have r2b : RegsPreserved [.x5, .x6] t2a t2 := SymState.regsPreserved rfl t2a _
        have r2 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] t1 t2 := fun r hr =>
          (r2b r (not_mem_of_sub hr (by decide))).trans (r2a r (not_mem_of_sub hr (by decide)))
        have hm2 : ∀ a, t2.getMem a = if a = mkA then s.getReg .x5 &&& s.getReg .x14 else s.getMem a := fun a =>
          (SymState.memEq_of_nil rfl t2a _ a).trans (hm2a a)
        have hmt2 : MsSafeMem t2 := m.of_set_hd (by omega) (by omega)
          (by rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_left h5) hm2
        have hx5_2 : (t2.getReg .x5).toNat < 15360 := by
          have hne_nm : nxA ≠ mkA := by intro he; rw [he] at hnxA; omega
          have heval : t2.getReg .x5 = s.getMem nxA := by
            have h1 : t2.getReg .x5 = t2a.getMem nxA := by
              simp only [ht2, Result.toState_getReg, markBodyB.res, RegFile.get, E.eval, BinOp.eval, h6_2a, sh_3, BitVec.add_zero]; rfl
            rw [h1, hm2a, if_neg hne_nm]
          rw [heval]; exact m.nx nxA hnxA.1 hnxA.2.1 hnxA.2.2
        have hlt_f : (f + 1 - 1 - 12 - 5) < f + 1 := by omega
        refine ih (f + 1 - 1 - 12 - 5) hlt_f t2 i hi1 hi2 rfl
          (e.of_preserved (fun r hr => (r2 r hr).trans (r1 r)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt2 ⟨(r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩
          ((r2 .x13 (by decide)).trans ((r1 .x13).trans h13))
          ((r2 .x31 (by decide)).trans ((r1 .x31).trans h31)) hx5_2 ?_
        intro fuel' t hfl' hpt et mt rt hmt_out
        exact hcont fuel' t (by omega)
          (by rw [hpt, r2 .x1 (by decide), r1 .x1]) et mt
          (fun r hr => (rt r hr).trans ((r2 r hr).trans (r1 r)))
          (fun a ha => (hmt_out a ha).trans (by rw [hm2, if_neg (by intro he; rw [he] at ha; omega)]))

private theorem mark_safe {s : MachineState} {i : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hpc : s.pc = MS 467) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h27_pos : 0 < (s.getReg .x27).toNat) (h27_lt : (s.getReg .x27).toNat < 16384)
    {fuel : Nat}
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
      MsEnv t → MsSafeMem t →
      RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28, .x29, .x31] s t →
      (∀ a : Word, ¬ (0x124000 ≤ a.toNat ∧ a.toNat < 0x144000) → a ≠ 0xfffd68#64 → t.getMem a = s.getMem a) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have s0 := symRun_psteps_sound markPre0 (CodeAt.sub codeAt_mark 0 2 (by decide))
      (live_take (live_ms2 467 2 (by decide) (by decide))) s hpc
      (by simp only [Result.obligsSafe, markPre0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s0 ?_
    set t1 := markPre0.res.toState s with ht1
    have r1 : RegsPreserved [.x1] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = if a = 0xfffd68#64 then s.getReg .x1 else s.getMem a := fun a => by
      simp only [ht1, Result.toState, SymState.toState_getMem, markPre0.res, memEval, Addr.eval, E.eval, e.sp]; rfl
    have hmt1 : MsSafeMem t1 := m.of_scratch (fun a ha => by rw [m1, if_neg (by intro he; rw [he] at ha; simp at ha)])
    obtain ⟨t2, sBase, p2, h13_2, r2, m2⟩ := base_psteps hi1 hi2
      (by simp only [ht1, Result.toState_pc, markPre0.res, E.eval]; decide) hmt1
      ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
    refine SafeExec.of_psteps sBase ?_
    have p2' : t2.pc = MS 469 := by
      have h1_1 : t1.getReg .x1 = MS 469 := by simp only [ht1, Result.toState_getReg, markPre0.res, RegFile.get, E.eval]; decide
      rw [p2, h1_1]; decide
    have hsp2 : t2.getReg .x2 = 0xfffcf0#64 := (r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans e.sp)
    have h27_2 : t2.getReg .x27 = s.getReg .x27 := (r2 .x27 (by decide)).trans (r1 .x27 (by decide))
    set hdA : Word := (s.getReg .x27 <<< 3) + 0x117ff8#64
    have hhdA : 0x118000 ≤ hdA.toNat ∧ hdA.toNat < 0x146000 ∧ hdA.toNat % 8 = 0 := by
      have h1 : (s.getReg .x27 <<< 3).toNat = 8 * (s.getReg .x27).toNat := by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hdA, wadd, h1, show (0x117ff8#64 : Word).toNat = 0x117ff8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hobl1 : markPre1.res.obligsSafe t2 := by
      simp only [Result.obligsSafe, markPre1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hsp2, h27_2, sh_3]
      change safeAccessValid hdA 8 = true ∧ safeAccessValid (0xfffcf0#64 + 120#64) 8 = true
      refine ⟨align8_safe hhdA.2.2 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
        align8_safe (by decide) (by decide) (Or.inr (by decide))⟩
    have s1 := symRun_psteps_sound markPre1 (CodeAt.sub codeAt_mark 2 7 (by decide))
      (live_take (live_ms2 469 7 (by decide) (by decide))) t2 p2' hobl1 (by decide +kernel)
    refine SafeExec.of_psteps s1 ?_
    set t3 := markPre1.res.toState t2 with ht3
    have r3 : RegsPreserved [.x1, .x5, .x6, .x14, .x31] t2 t3 := SymState.regsPreserved rfl t2 _
    have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    have hmt3 : MsSafeMem t3 := (hmt1.of_mem_eq m2).of_mem_eq m3
    have h5_3 : (t3.getReg .x5).toNat < 15360 := by
      have heval : t3.getReg .x5 = t2.getMem hdA := by
        simp only [ht3, Result.toState_getReg, markPre1.res, RegFile.get, E.eval, BinOp.eval, h27_2, sh_3]; rfl
      rw [heval]; exact (hmt1.of_mem_eq m2).hd hdA hhdA.1 hhdA.2.1 hhdA.2.2
    have h1_3 : t3.getReg .x1 = s.getReg .x1 := by
      simp only [ht3, Result.toState_getReg, markPre1.res, RegFile.get, E.eval, BinOp.eval, hsp2, m2, m1]
      rw [show (0xfffcf0#64 + 120#64 : Word) = 0xfffd68#64 by decide, if_pos rfl]
    refine mark_loop_safe _ t3 i hi1 hi2 rfl
      (e.of_preserved (clob := [.x1, .x5, .x6, .x13, .x14, .x31])
        (fun r hr => (r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hmt3
      ⟨(r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)),
       (r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))⟩
      ((r3 .x13 (by decide)).trans h13_2) rfl h5_3 ?_
    intro fuel' t hfl' hpt et mt rt hmt_out
    have hreg : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28, .x29, .x31] s t := by
      intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; exact (rt .x1 (by decide)).trans h1_3
      · exact (rt r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub_ne hr1 hr (by decide))).trans
          ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (by simp [hr1]))))
    exact hcont fuel' t (by omega) (by rw [hpt, h1_3]) et mt hreg
      (fun a ha1 ha2 => (hmt_out a ha1).trans (by rw [m3, m2, m1, if_neg ha2]))

-- #### 2h. `ms_twins` (`MS 495`, 78 words, CPS `SafeExec`)
def PtrArrOk (s : MachineState) (base : Word) (n i : Nat) : Prop :=
  ∀ j < n, ∃ k < 16384, s.getMem (base + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * k)

shrincs_block twPre0    := symRun {} ((CODE_ms_twins.drop 0).take 2) (MS 495) 5
shrincs_block twPre1    := symRun {} ((CODE_ms_twins.drop 2).take 6) (MS 497) 10
shrincs_block twInit0   := symRun {} ((CODE_ms_twins.drop 8).take 2) (MS 503) 5
shrincs_block twInitLp  := symRun {} ((CODE_ms_twins.drop 10).take 4) (MS 505) 8
shrincs_block twInitEnd := symRun {} ((CODE_ms_twins.drop 14).take 1) (MS 509) 5
shrincs_block twOutBr   := symRun {} ((CODE_ms_twins.drop 15).take 1) (MS 510) 5
shrincs_block twOutInit := symRun {} ((CODE_ms_twins.drop 16).take 1) (MS 511) 5
shrincs_block twMidPre0 := symRun {} ((CODE_ms_twins.drop 17).take 2) (MS 512) 6
shrincs_block twMidPre1 := symRun {} ((CODE_ms_twins.drop 19).take 1) (MS 514) 5
shrincs_block twMidPre2 := symRun {} ((CODE_ms_twins.drop 20).take 2) (MS 515) 6
shrincs_block twMidPre3 := symRun {} ((CODE_ms_twins.drop 22).take 1) (MS 517) 5
shrincs_block twMidPre4 := symRun {} ((CODE_ms_twins.drop 23).take 7) (MS 518) 10
shrincs_block twIn0     := symRun {} ((CODE_ms_twins.drop 30).take 3) (MS 525) 6
shrincs_block twIn1     := symRun {} ((CODE_ms_twins.drop 33).take 1) (MS 528) 5
shrincs_block twInCmp0a := symRun {} ((CODE_ms_twins.drop 34).take 3) (MS 529) 6
shrincs_block twInCmp0b := symRun {} ((CODE_ms_twins.drop 37).take 1) (MS 532) 5
shrincs_block twInCmp1  := symRun {} ((CODE_ms_twins.drop 38).take 3) (MS 533) 6
shrincs_block twInTakeL := symRun {} ((CODE_ms_twins.drop 41).take 3) (MS 536) 6
shrincs_block twInTakeR := symRun {} ((CODE_ms_twins.drop 44).take 2) (MS 539) 5
shrincs_block twInAdv   := symRun {} ((CODE_ms_twins.drop 46).take 2) (MS 541) 5
shrincs_block twMidBack := symRun {} ((CODE_ms_twins.drop 48).take 1) (MS 543) 5
shrincs_block twOutSwap := symRun {} ((CODE_ms_twins.drop 49).take 5) (MS 544) 8
shrincs_block twScanPre := symRun {} ((CODE_ms_twins.drop 54).take 5) (MS 549) 8
shrincs_block twScanBr  := symRun {} ((CODE_ms_twins.drop 59).take 1) (MS 554) 5
shrincs_block twScanA   := symRun {} ((CODE_ms_twins.drop 60).take 6) (MS 555) 10
shrincs_block twScanB   := symRun {} ((CODE_ms_twins.drop 66).take 3) (MS 561) 6
shrincs_block twScanC1  := symRun {} ((CODE_ms_twins.drop 69).take 4) (MS 564) 8
shrincs_block twScanC2  := symRun {} ((CODE_ms_twins.drop 73).take 4) (MS 568) 8
shrincs_block twRet     := symRun {} ((CODE_ms_twins.drop 77).take 1) (MS 572) 5

private theorem isTwBuf (a : Word) (base : Word) (n : Nat) (hbase : base = 0x146000#64 ∨ base = 0x58c000#64) (hn : n < 15360)
    (h1 : base.toNat ≤ a.toNat) (h2 : a.toNat < base.toNat + 8 * n) :
    (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) ∨ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) := by
  rcases hbase with rfl | rfl
  · left; simp only [show (0x146000#64 : Word).toNat = 0x146000 from rfl] at h1 h2; omega
  · right; simp only [show (0x58c000#64 : Word).toNat = 0x58c000 from rfl] at h1 h2; omega

private theorem tw_scan_safe :
    ∀ fuel s i n src cur, 2 ≤ i → i < 824 → 1 ≤ n → n < 15360 → cur < n →
      (src = 0x146000#64 ∨ src = 0x58c000#64) →
      s.pc = MS 554 → MsEnv s → MsSafeMem s →
      s.getReg .x10 = src + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x12 = src + BitVec.ofNat 64 (8 * (n - 1)) →
      s.getReg .x31 = 1#64 <<< 48 →
      PtrArrOk s src n i →
      (∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x5, .x6, .x10, .x17, .x29, .x30] s t →
        (∀ a : Word, ¬ (0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n src cur hi1 hi2 hn1 hn2 hcur hsrc hpc e m h10 h12 h31 hptr hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sBr := symRun_psteps_sound twScanBr (CodeAt.sub codeAt_twins 59 1 (by decide))
        (live_take (live_ms2 554 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := twScanBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      have hsrc_to : src.toNat = 0x146000 ∨ src.toNat = 0x58c000 := by rcases hsrc with rfl | rfl <;> [left; right] <;> decide
      have h10_to : (s.getReg .x10).toNat = src.toNat + 8 * cur := by rw [h10, wadd, wof]; omega
      have h12_to : (s.getReg .x12).toNat = src.toNat + 8 * (n - 1) := by rw [h12, wadd, wof]; omega
      by_cases hdone : cur ≥ n - 1
      · have p1 : t1.pc = MS 572 := by
          have hult : (s.getReg .x10).ult (s.getReg .x12) = false := by
            rw [BitVec.ult, h10_to, h12_to, decide_eq_false (by omega)]
          simp only [ht1, Result.toState_pc, twScanBr.res, E.eval, CmpOp.eval, hult]; decide
        have sRet := symRun_psteps_sound twRet (CodeAt.sub codeAt_twins 77 1 (by decide))
          (live_take (live_ms2 572 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sRet ?_
        set t2 := twRet.res.toState t1 with ht2
        have r2 : ∀ r, t2.getReg r = s.getReg r := fun r => (SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)).trans (r1 r)
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have : twScanBr.res.steps = 1 := rfl; have : twRet.res.steps = 1 := rfl
        exact hcont _ t2 (by omega)
          (by simp only [ht2, Result.toState_pc, twRet.res, E.eval, BinOp.eval, r1, not_one_64])
          (e.of_regs (r2 _) (r2 _) (r2 _) (r2 _) (r2 _) (r2 _) (r2 _))
          (m.of_mem_eq m2) (fun r _ => r2 r) (fun a _ => m2 a)
      · have hlt : cur < n - 1 := by omega
        have p1 : t1.pc = MS 555 := by
          have hult : (s.getReg .x10).ult (s.getReg .x12) = true := by
            rw [BitVec.ult, h10_to, h12_to, decide_eq_true (by omega)]
          simp only [ht1, Result.toState_pc, twScanBr.res, E.eval, CmpOp.eval, hult]; decide
        obtain ⟨k1, hk1, hp1⟩ := hptr cur (by omega)
        obtain ⟨k2, hk2, hp2⟩ := hptr (cur + 1) (by omega)
        have h10_p : t1.getReg .x10 = src + BitVec.ofNat 64 (8 * cur) := (r1 .x10).trans h10
        have h10_8 : (src + BitVec.ofNat 64 (8 * cur)) + 8#64 = src + BitVec.ofNat 64 (8 * (cur + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have he1 := eb_addr_props hi1 hi2 (k := k1) (o := 0) hk1 (Or.inl rfl)
        have he2 := eb_addr_props hi1 hi2 (k := k2) (o := 0) hk2 (Or.inl rfl)
        simp only [Nat.add_zero] at he1 he2
        have hoblA : twScanA.res.obligsSafe t1 := by
          simp only [Result.obligsSafe, twScanA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            h10_p, h10_8, BitVec.add_zero, m1, hp1, hp2]
          refine ⟨align8_safe he2.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe he1.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
            align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
        have sA := symRun_psteps_sound twScanA (CodeAt.sub codeAt_twins 60 6 (by decide))
          (live_take (live_ms2 555 6 (by decide) (by decide))) t1 p1 hoblA (by decide +kernel)
        refine SafeExec.of_psteps sA ?_
        set t2 := twScanA.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5, .x6, .x10, .x29, .x30] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have h10_2 : t2.getReg .x10 = src + BitVec.ofNat 64 (8 * (cur + 1)) := by
          simp only [ht2, Result.toState_getReg, twScanA.res, RegFile.get, E.eval, BinOp.eval, h10_p, h10_8]
        by_cases hne0 : s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1)) ≠ s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))
        · have p2 : t2.pc = MS 554 := by
            have hb : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1)) != s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))) = true := bne_iff_ne.mpr hne0
            simp only [ht2, Result.toState_pc, twScanA.res, E.eval, BinOp.eval, CmpOp.eval, h10_p, h10_8, BitVec.add_zero, m1, hp1, hp2, hb]; decide
          refine ih (f + 1 - 1 - 6) (by omega) t2 i n src (cur + 1) hi1 hi2 hn1 hn2 (by omega) hsrc p2
            (e.of_preserved (fun r hr => (r2 r hr).trans (r1 r)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m.of_mem_eq m2) h10_2 ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12))
            ((r2 .x31 (by decide)).trans ((r1 .x31).trans h31))
            (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr j hj; exact ⟨k, hk, (m2 _).trans hjk⟩) ?_
          intro fuel' t hfl' hpt et mt rt hmt_out
          exact hcont fuel' t (by omega) (by rw [hpt, r2 .x1 (by decide), r1 .x1]) et mt
            (fun r hr => (rt r hr).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r)))
            (fun a ha => (hmt_out a ha).trans (m2 a))
        · push Not at hne0
          have p2 : t2.pc = MS 561 := by
            simp only [ht2, Result.toState_pc, twScanA.res, E.eval, BinOp.eval, CmpOp.eval, h10_p, h10_8, BitVec.add_zero, m1, hp1, hp2, hne0, bne_self_eq_false]; decide
          have h29_2 : t2.getReg .x29 = ebOf i + BitVec.ofNat 64 (24 * k1) := by
            simp only [ht2, Result.toState_getReg, twScanA.res, RegFile.get, E.eval, BinOp.eval, h10_p, BitVec.add_zero, m1, hp1]
          have h30_2 : t2.getReg .x30 = ebOf i + BitVec.ofNat 64 (24 * k2) := by
            simp only [ht2, Result.toState_getReg, twScanA.res, RegFile.get, E.eval, BinOp.eval, h10_p, h10_8, m1, hp2]
          have he1_8 := eb_addr_props hi1 hi2 (k := k1) (o := 8) hk1 (Or.inr (Or.inl rfl))
          have he2_8 := eb_addr_props hi1 hi2 (k := k2) (o := 8) hk2 (Or.inr (Or.inl rfl))
          have h8e1 : (ebOf i + BitVec.ofNat 64 (24 * k1)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * k1 + 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have h8e2 : (ebOf i + BitVec.ofNat 64 (24 * k2)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * k2 + 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have hoblB : twScanB.res.obligsSafe t2 := by
            simp only [Result.obligsSafe, twScanB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h29_2, h30_2, h8e1, h8e2]
            refine ⟨align8_safe he2_8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
              align8_safe he1_8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
          have sB := symRun_psteps_sound twScanB (CodeAt.sub codeAt_twins 66 3 (by decide))
            (live_take (live_ms2 561 3 (by decide) (by decide))) t2 p2 hoblB (by decide +kernel)
          refine SafeExec.of_psteps sB ?_
          set t3 := twScanB.res.toState t2 with ht3
          have r3 : RegsPreserved [.x5, .x6] t2 t3 := SymState.regsPreserved rfl t2 _
          have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)
          by_cases hne1 : s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1 + 8)) ≠ s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2 + 8))
          · have p3 : t3.pc = MS 554 := by
              have hb : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1 + 8)) != s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2 + 8))) = true := bne_iff_ne.mpr hne1
              simp only [ht3, Result.toState_pc, twScanB.res, E.eval, BinOp.eval, CmpOp.eval, h29_2, h30_2, h8e1, h8e2, m2, hb]; decide
            refine ih (f + 1 - 1 - 6 - 3) (by omega) t3 i n src (cur + 1) hi1 hi2 hn1 hn2 (by omega) hsrc p3
              (e.of_preserved (clob := [.x5, .x6, .x10, .x29, .x30])
                (fun r hr => (r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r hr).trans (r1 r))) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (m.of_mem_eq m3) ((r3 .x10 (by decide)).trans h10_2)
              ((r3 .x12 (by decide)).trans ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12)))
              ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans ((r1 .x31).trans h31)))
              (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr j hj; exact ⟨k, hk, (m3 _).trans hjk⟩) ?_
            intro fuel' t hfl' hpt et mt rt hmt_out
            exact hcont fuel' t (by omega) (by rw [hpt, r3 .x1 (by decide), r2 .x1 (by decide), r1 .x1]) et mt
              (fun r hr => (rt r hr).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r))))
              (fun a ha => (hmt_out a ha).trans (m3 a))
          · push Not at hne1
            have p3 : t3.pc = MS 564 := by
              simp only [ht3, Result.toState_pc, twScanB.res, E.eval, BinOp.eval, CmpOp.eval, h29_2, h30_2, h8e1, h8e2, m2, hne1, bne_self_eq_false]; decide
            have h29_3 : t3.getReg .x29 = ebOf i + BitVec.ofNat 64 (24 * k1) := (r3 .x29 (by decide)).trans h29_2
            have h30_3 : t3.getReg .x30 = ebOf i + BitVec.ofNat 64 (24 * k2) := (r3 .x30 (by decide)).trans h30_2
            have h31_3 : t3.getReg .x31 = 1#64 <<< 48 := (r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans ((r1 .x31).trans h31))
            have he1_16 := eb_addr_props hi1 hi2 (k := k1) (o := 16) hk1 (Or.inr (Or.inr rfl))
            have he2_16 := eb_addr_props hi1 hi2 (k := k2) (o := 16) hk2 (Or.inr (Or.inr rfl))
            have h16e1 : (ebOf i + BitVec.ofNat 64 (24 * k1)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * k1 + 16) := by
              apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
            have h16e2 : (ebOf i + BitVec.ofNat 64 (24 * k2)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * k2 + 16) := by
              apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
            have hoblC1 : twScanC1.res.obligsSafe t3 := by
              simp only [Result.obligsSafe, twScanC1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h29_3, h16e1]
              exact align8_safe he1_16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
            have sC1 := symRun_psteps_sound twScanC1 (CodeAt.sub codeAt_twins 69 4 (by decide))
              (live_take (live_ms2 564 4 (by decide) (by decide))) t3 p3 hoblC1 (by decide +kernel)
            refine SafeExec.of_psteps sC1 ?_
            set t3a := twScanC1.res.toState t3 with ht3a
            have r3a : RegsPreserved [.x5, .x17] t3 t3a := SymState.regsPreserved rfl t3 _
            set v1 := s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1 + 16)) ||| (1#64 <<< 48)
            have hv1 : LanesOk v1 := lanesOk_or (m.ent _ he1_16.2.1 he1_16.2.2.1 (he1_16.2.2.2.2.1 rfl)) lanesOk_bit48
            have hm3a : ∀ a, t3a.getMem a = if a = ebOf i + BitVec.ofNat 64 (24 * k1 + 16) then v1 else s.getMem a := fun a => by
              simp only [ht3a, Result.toState, SymState.toState_getMem, twScanC1.res, memEval, Addr.eval, E.eval, BinOp.eval,
                h29_3, h31_3, h16e1, m3, v1]
            have hmt3a : MsSafeMem t3a := m.of_set_ent he1_16.2.1 he1_16.2.2.1 (fun _ => hv1) hm3a
            have h30_3a : t3a.getReg .x30 = ebOf i + BitVec.ofNat 64 (24 * k2) := (r3a .x30 (by decide)).trans h30_3
            have h31_3a : t3a.getReg .x31 = 1#64 <<< 48 := (r3a .x31 (by decide)).trans h31_3
            have hoblC2 : twScanC2.res.obligsSafe t3a := by
              simp only [Result.obligsSafe, twScanC2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h30_3a, h16e2]
              exact align8_safe he2_16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
            have sC2 := symRun_psteps_sound twScanC2 (CodeAt.sub codeAt_twins 73 4 (by decide))
              (live_take (live_ms2 568 4 (by decide) (by decide))) t3a rfl hoblC2 (by decide +kernel)
            refine SafeExec.of_psteps sC2 ?_
            set t4 := twScanC2.res.toState t3a with ht4
            have r4a : RegsPreserved [.x5] t3a t4 := SymState.regsPreserved rfl t3a _
            have r4 : RegsPreserved [.x5, .x17] t3 t4 := fun r hr => (r4a r (not_mem_of_sub hr (by decide))).trans (r3a r hr)
            set v2 := t3a.getMem (ebOf i + BitVec.ofNat 64 (24 * k2 + 16)) ||| (1#64 <<< 48)
            have hv2 : LanesOk v2 := lanesOk_or (hmt3a.ent _ he2_16.2.1 he2_16.2.2.1 (he2_16.2.2.2.2.1 rfl)) lanesOk_bit48
            have hm4 : ∀ a, t4.getMem a = if a = ebOf i + BitVec.ofNat 64 (24 * k2 + 16) then v2 else t3a.getMem a := fun a => by
              simp only [ht4, Result.toState, SymState.toState_getMem, twScanC2.res, memEval, Addr.eval, E.eval, BinOp.eval,
                h30_3a, h31_3a, h16e2, v2]
            have hmt4 : MsSafeMem t4 := hmt3a.of_set_ent he2_16.2.1 he2_16.2.2.1 (fun _ => hv2) hm4
            have hmem4_out : ∀ a : Word, ¬ (0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000) → t4.getMem a = s.getMem a := fun a ha => by
              rw [hm4, if_neg (by intro he; rw [he] at ha; omega), hm3a, if_neg (by intro he; rw [he] at ha; omega)]
            have hptr4 : PtrArrOk t4 src n i := fun j hj => by
              obtain ⟨k, hk, hjk⟩ := hptr j hj
              refine ⟨k, hk, (hmem4_out _ ?_).trans hjk⟩
              have hb : (src + BitVec.ofNat 64 (8 * j)).toNat = src.toNat + 8 * j := by simp only [wadd, wof]; omega
              omega
            have hcur1 : cur + 1 < n := by clear * - hlt hn1; omega
            have hpc4 : t4.pc = MS 554 := by simp only [ht4, Result.toState_pc, twScanC2.res, E.eval]; decide
            refine ih _ (by
                have h1 : twScanBr.res.steps = 1 := rfl; have h2 : twScanA.res.steps = 6 := rfl
                have h3 : twScanB.res.steps = 3 := rfl; have h4 : twScanC1.res.steps = 4 := rfl
                have h5 : twScanC2.res.steps = 4 := rfl; clear * - h1 h2 h3 h4 h5; omega) t4 i n src (cur + 1) hi1 hi2 hn1 hn2 hcur1 hsrc hpc4
              (e.of_preserved (clob := [.x5, .x6, .x10, .x17, .x29, .x30])
                (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r))))
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              hmt4 ((r4 .x10 (by decide)).trans ((r3 .x10 (by decide)).trans h10_2))
              ((r4 .x12 (by decide)).trans ((r3 .x12 (by decide)).trans ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12))))
              ((r4 .x31 (by decide)).trans h31_3) hptr4 ?_
            intro fuel' t hfl' hpt et mt rt hmt_out
            exact hcont fuel' t (by omega) (by rw [hpt, r4 .x1 (by decide), r3 .x1 (by decide), r2 .x1 (by decide), r1 .x1]) et mt
              (fun r hr => (rt r hr).trans ((r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r)))))
              (fun a ha => (hmt_out a ha).trans (hmem4_out a ha))

private theorem tw_in_safe :
    ∀ fuel s i n src dst a b c p1 p2 pw, 2 ≤ i → i < 824 → 1 ≤ n → n < 15360 →
      (src = 0x146000#64 ∧ dst = 0x58c000#64 ∨ src = 0x58c000#64 ∧ dst = 0x146000#64) →
      a ≤ p1 → p1 ≤ b → b ≤ p2 → p2 ≤ c → c ≤ n → a ≤ pw → pw < c → p1 + p2 = b + pw →
      s.pc = MS 525 → MsEnv s → MsSafeMem s →
      s.getReg .x6 = src + BitVec.ofNat 64 (8 * p1) →
      s.getReg .x7 = src + BitVec.ofNat 64 (8 * p2) →
      s.getReg .x15 = src + BitVec.ofNat 64 (8 * b) →
      s.getReg .x16 = src + BitVec.ofNat 64 (8 * c) →
      s.getReg .x28 = dst + BitVec.ofNat 64 (8 * pw) →
      s.getReg .x13 = dst + BitVec.ofNat 64 (8 * c) →
      PtrArrOk s src n i →
      (∀ j < pw, ∃ k < 16384, s.getMem (dst + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * k)) →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 543 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x6, .x7, .x17, .x28, .x29, .x30, .x31] s t →
        PtrArrOk t src n i →
        (∀ j < c, ∃ k < 16384, t.getMem (dst + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * k)) →
        (∀ a : Word, ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + 8 * n) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n src dst a b c p1 p2 pw hi1 hi2 hn1 hn2 hsd ha1 h1b hb2 h2c hcn hapw hpwc hsum hpc e m h6 h7 h15 h16 h28 h13 hptr hdst hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hsrc_to : src.toNat = 0x146000 ∧ dst.toNat = 0x58c000 ∨ src.toNat = 0x58c000 ∧ dst.toNat = 0x146000 := by
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact ⟨by decide, by decide⟩
      have hsrc_disj : ∀ j1 < n, ∀ j2 < n, src + BitVec.ofNat 64 (8 * j1) ≠ dst + BitVec.ofNat 64 (8 * j2) := fun j1 hj1 j2 hj2 he => by
        have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega
      -- Wait: at MS 525 (`ld x29, 0(x6); ld x30, 0(x7)`), `p1` can equal `b` (up to `n`) and `p2` can equal `c` (up to `n`)!
      -- Notice `0x146000 + 8 * n ≤ 0x146000 + 8 * 15360 = 0x164000 < 0x172000` (and `0x58c000 + 8 * 15360 = 0x5aa000 < 0x5b8000`),
      -- so reading `0(x6)` and `0(x7)` is ALWAYS aligned and `< VM_LO` even when `p1 = b` or `p2 = c`!
      have h6_to : (s.getReg .x6).toNat = src.toNat + 8 * p1 := by rw [h6, wadd, wof]; omega
      have h7_to : (s.getReg .x7).toNat = src.toNat + 8 * p2 := by rw [h7, wadd, wof]; omega
      have h15_to : (s.getReg .x15).toNat = src.toNat + 8 * b := by rw [h15, wadd, wof]; omega
      have h16_to : (s.getReg .x16).toNat = src.toNat + 8 * c := by rw [h16, wadd, wof]; omega
      have h28_to : (s.getReg .x28).toNat = dst.toNat + 8 * pw := by rw [h28, wadd, wof]; omega
      have h13_to : (s.getReg .x13).toNat = dst.toNat + 8 * c := by rw [h13, wadd, wof]; omega
      have hobl0 : twIn0.res.obligsSafe s := by
        simp only [Result.obligsSafe, twIn0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
        refine ⟨align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
          align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
      have s0 := symRun_psteps_sound twIn0 (CodeAt.sub codeAt_twins 30 3 (by decide))
        (live_take (live_ms2 525 3 (by decide) (by decide))) s hpc hobl0 (by decide +kernel)
      refine SafeExec.of_psteps s0 ?_
      set t1 := twIn0.res.toState s with ht1
      have r1 : RegsPreserved [.x29, .x30] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      -- Helper to finish takeL (`MS 536`) or takeR (`MS 539`) and advance (`MS 541`)!
      have finishStep : ∀ (t : MachineState) (fuel1 : Nat), fuel1 < f + 1 →
          (t.pc = MS 536 ∧ p1 < b ∧ t.getReg .x29 = s.getMem (src + BitVec.ofNat 64 (8 * p1)) ∨
           t.pc = MS 539 ∧ p2 < c ∧ t.getReg .x30 = s.getMem (src + BitVec.ofNat 64 (8 * p2))) →
          RegsPreserved [.x17, .x29, .x30, .x31] s t → (∀ a, t.getMem a = s.getMem a) →
          SafeExec kgGuestImage fuel1 t := by
        intro t fuel1 hf1 hbr rt mt
        -- Either takeL (3 steps) or takeR (2 steps), both land at MS 541 with dst[pw] written with valid eb ptr!
        obtain ⟨u, ku, hku, su, pu, p1', p2', hp1', hp2', hsum', h6u, h7u, ru, mu, hdst_pw⟩ :
            ∃ u ku, ku ≥ 2 ∧ PSteps kgGuestImage LivePC t ku ku u ∧ u.pc = MS 541 ∧
              ∃ p1' p2', (a ≤ p1' ∧ p1' ≤ b) ∧ (b ≤ p2' ∧ p2' ≤ c) ∧ p1' + p2' = b + (pw + 1) ∧
                u.getReg .x6 = src + BitVec.ofNat 64 (8 * p1') ∧
                u.getReg .x7 = src + BitVec.ofNat 64 (8 * p2') ∧
                RegsPreserved [.x6, .x7, .x17, .x29, .x30, .x31] s u ∧
                (∀ a, u.getMem a = if a = dst + BitVec.ofNat 64 (8 * pw) then u.getMem (dst + BitVec.ofNat 64 (8 * pw)) else s.getMem a) ∧
                (∃ k < 16384, u.getMem (dst + BitVec.ofNat 64 (8 * pw)) = ebOf i + BitVec.ofNat 64 (24 * k)) := by
          rcases hbr with ⟨pt, hp1b, hx29⟩ | ⟨pt, hp2c, hx30⟩
          · obtain ⟨k, hk, hkp⟩ := hptr p1 (by omega)
            have h28t : t.getReg .x28 = dst + BitVec.ofNat 64 (8 * pw) := (rt .x28 (by decide)).trans h28
            have sL := symRun_psteps_sound twInTakeL (CodeAt.sub codeAt_twins 41 3 (by decide))
              (live_take (live_ms2 536 3 (by decide) (by decide))) t pt
              (by simp only [Result.obligsSafe, twInTakeL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h28t, BitVec.add_zero]
                  exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
                    (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
            set u := twInTakeL.res.toState t with hu
            have rL : RegsPreserved [.x6] t u := SymState.regsPreserved rfl t _
            have hmu : ∀ a, u.getMem a = if a = dst + BitVec.ofNat 64 (8 * pw) then ebOf i + BitVec.ofNat 64 (24 * k) else s.getMem a := fun a => by
              simp only [hu, Result.toState, SymState.toState_getMem, twInTakeL.res, memEval, Addr.eval, E.eval, h28t, BitVec.add_zero, hx29, hkp, mt]
            refine ⟨u, 3, by decide, sL, rfl, p1 + 1, p2, ⟨by omega, by omega⟩, ⟨hb2, h2c⟩, by omega, ?_, (rL .x7 (by decide)).trans ((rt .x7 (by decide)).trans h7),
              fun r hr => (rL r (not_mem_of_sub hr (by decide))).trans (rt r (not_mem_of_sub hr (by decide))),
              fun a => by rw [hmu a, hmu (dst + BitVec.ofNat 64 (8 * pw)), if_pos rfl],
              ⟨k, hk, by rw [hmu, if_pos rfl]⟩⟩
            simp only [hu, Result.toState_getReg, twInTakeL.res, RegFile.get, E.eval, BinOp.eval, (rt .x6 (by decide)).trans h6]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          · obtain ⟨k, hk, hkp⟩ := hptr p2 (by omega)
            have h28t : t.getReg .x28 = dst + BitVec.ofNat 64 (8 * pw) := (rt .x28 (by decide)).trans h28
            have sR := symRun_psteps_sound twInTakeR (CodeAt.sub codeAt_twins 44 2 (by decide))
              (live_take (live_ms2 539 2 (by decide) (by decide))) t pt
              (by simp only [Result.obligsSafe, twInTakeR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h28t, BitVec.add_zero]
                  exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
                    (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
            set u := twInTakeR.res.toState t with hu
            have rR : RegsPreserved [.x7] t u := SymState.regsPreserved rfl t _
            have hmu : ∀ a, u.getMem a = if a = dst + BitVec.ofNat 64 (8 * pw) then ebOf i + BitVec.ofNat 64 (24 * k) else s.getMem a := fun a => by
              simp only [hu, Result.toState, SymState.toState_getMem, twInTakeR.res, memEval, Addr.eval, E.eval, h28t, BitVec.add_zero, hx30, hkp, mt]
            refine ⟨u, 2, by decide, sR, rfl, p1, p2 + 1, ⟨ha1, h1b⟩, ⟨by omega, by omega⟩, by omega, (rR .x6 (by decide)).trans ((rt .x6 (by decide)).trans h6), ?_,
              fun r hr => (rR r (not_mem_of_sub hr (by decide))).trans (rt r (not_mem_of_sub hr (by decide))),
              fun a => by rw [hmu a, hmu (dst + BitVec.ofNat 64 (8 * pw)), if_pos rfl],
              ⟨k, hk, by rw [hmu, if_pos rfl]⟩⟩
            simp only [hu, Result.toState_getReg, twInTakeR.res, RegFile.get, E.eval, BinOp.eval, (rt .x7 (by decide)).trans h7]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        refine SafeExec.of_psteps su ?_
        have sAdv := symRun_psteps_sound twInAdv (CodeAt.sub codeAt_twins 46 2 (by decide))
          (live_take (live_ms2 541 2 (by decide) (by decide))) u pu trivial (by decide +kernel)
        refine SafeExec.of_psteps sAdv ?_
        set v := twInAdv.res.toState u with hv
        have rAdv : RegsPreserved [.x28] u v := SymState.regsPreserved rfl u _
        have mAdv : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
        have hreg_v : RegsPreserved [.x6, .x7, .x17, .x28, .x29, .x30, .x31] s v := fun r hr =>
          (rAdv r (not_mem_of_sub hr (by decide))).trans (ru r (not_mem_of_sub hr (by decide)))
        have hmt_v : MsSafeMem v := m.of_scratch (fun a ha => by
          rw [mAdv, mu, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])
        have hptr_v : PtrArrOk v src n i := fun j hj => by
          obtain ⟨k, hk, hjk⟩ := hptr j hj
          exact ⟨k, hk, by rw [mAdv, mu, if_neg (hsrc_disj j hj pw (by omega)), hjk]⟩
        have hdst_v : ∀ j < pw + 1, ∃ k < 16384, v.getMem (dst + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * k) := by
          intro j hj
          by_cases hjp : j = pw
          · subst hjp; obtain ⟨k, hk, hkp⟩ := hdst_pw; exact ⟨k, hk, (mAdv _).trans hkp⟩
          · obtain ⟨k, hk, hjk⟩ := hdst j (by omega)
            refine ⟨k, hk, ?_⟩
            rw [mAdv, mu, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), hjk]
        have h28_v : v.getReg .x28 = dst + BitVec.ofNat 64 (8 * (pw + 1)) := by
          simp only [hv, Result.toState_getReg, twInAdv.res, RegFile.get, E.eval, BinOp.eval, (ru .x28 (by decide)).trans h28]
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h28_v_to : (v.getReg .x28).toNat = dst.toNat + 8 * (pw + 1) := by rw [h28_v, wadd, wof]; omega
        have h13_u : u.getReg .x13 = dst + BitVec.ofNat 64 (8 * c) := (ru .x13 (by decide)).trans h13
        have hst_adv : twInAdv.res.steps = 2 := rfl
        by_cases hdone : pw + 1 < c
        · have pv : v.pc = MS 525 := by
            have hult : (u.getReg .x28 + 8#64).ult (u.getReg .x13) = true := by
              have h1 : (u.getReg .x28 + 8#64).toNat = dst.toNat + 8 * (pw + 1) := by
                rw [(ru .x28 (by decide)).trans h28]; simp only [wadd, wof]; omega
              rw [BitVec.ult, h1, h13_u, wadd, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
            simp only [hv, Result.toState_pc, twInAdv.res, E.eval, BinOp.eval, CmpOp.eval, hult]; decide
          refine ih (fuel1 - ku - 2) (by omega) v i n src dst a b c p1' p2' (pw + 1) hi1 hi2 hn1 hn2 hsd
            hp1'.1 hp1'.2 hp2'.1 hp2'.2 hcn (by omega) hdone hsum' pv
            (e.of_preserved hreg_v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            hmt_v ((rAdv .x6 (by decide)).trans h6u) ((rAdv .x7 (by decide)).trans h7u)
            (hreg_v .x15 (by decide) |>.trans h15) (hreg_v .x16 (by decide) |>.trans h16) h28_v
            (hreg_v .x13 (by decide) |>.trans h13) hptr_v hdst_v ?_
          intro fuel' t' hfl' hpt' et' mt' rt' hptr' hdst' hmem'
          exact hcont fuel' t' (by omega) hpt' et' mt' (fun r hr => (rt' r hr).trans (hreg_v r hr)) hptr' hdst'
            (fun a ha => (hmem' a ha).trans (by
              rw [mAdv, mu, if_neg (by intro he; rw [he] at ha; simp only [wadd, wof] at ha; omega)]))
        · have hpw_eq : pw + 1 = c := by omega
          have pv : v.pc = MS 543 := by
            have hult : (u.getReg .x28 + 8#64).ult (u.getReg .x13) = false := by
              have h1 : (u.getReg .x28 + 8#64).toNat = dst.toNat + 8 * (pw + 1) := by
                rw [(ru .x28 (by decide)).trans h28]; simp only [wadd, wof]; omega
              rw [BitVec.ult, h1, h13_u, wadd, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
            simp only [hv, Result.toState_pc, twInAdv.res, E.eval, BinOp.eval, CmpOp.eval, hult]; decide
          exact hcont _ v (by omega) pv
            (e.of_preserved hreg_v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            hmt_v hreg_v hptr_v (hpw_eq ▸ hdst_v)
            (fun a ha => by rw [mAdv, mu, if_neg (by intro he; rw [he] at ha; simp only [wadd, wof] at ha; omega)])
      have hst_in0 : twIn0.res.steps = 3 := rfl
      have hst_in1 : twIn1.res.steps = 1 := rfl
      have hst_c0a : twInCmp0a.res.steps = 3 := rfl
      have hst_c0b : twInCmp0b.res.steps = 1 := rfl
      have hst_c1  : twInCmp1.res.steps = 3 := rfl
      -- Dispatch on `bgeu x6, x15, MS 539` (at end of twIn0):
      by_cases h1ge : p1 ≥ b
      · have hp2_lt : p2 < c := by omega
        exact finishStep t1 _ (by omega) (Or.inr ⟨by
          have hult : (s.getReg .x6).ult (s.getReg .x15) = false := by rw [BitVec.ult, h6_to, h15_to, decide_eq_false (by omega)]
          simp only [ht1, Result.toState_pc, twIn0.res, E.eval, CmpOp.eval, hult]; decide,
          hp2_lt, by simp only [ht1, Result.toState_getReg, twIn0.res, RegFile.get, E.eval, h7, BitVec.add_zero]⟩)
          (fun r hr => r1 r (not_mem_of_sub hr (by decide))) m1
      · have hp1_lt : p1 < b := by omega
        have p1_pc : t1.pc = MS 528 := by
          have hult : (s.getReg .x6).ult (s.getReg .x15) = true := by rw [BitVec.ult, h6_to, h15_to, decide_eq_true (by omega)]
          simp only [ht1, Result.toState_pc, twIn0.res, E.eval, CmpOp.eval, hult]; decide
        have s1 := symRun_psteps_sound twIn1 (CodeAt.sub codeAt_twins 33 1 (by decide))
          (live_take (live_ms2 528 1 (by decide) (by decide))) t1 p1_pc trivial (by decide +kernel)
        refine SafeExec.of_psteps s1 ?_
        set t2 := twIn1.res.toState t1 with ht2
        have r2 : ∀ r, t2.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        by_cases h2ge : p2 ≥ c
        · exact finishStep t2 _ (by omega) (Or.inl ⟨by
            have hult : (t1.getReg .x7).ult (t1.getReg .x16) = false := by
              rw [r1 .x7 (by decide), r1 .x16 (by decide), BitVec.ult, h7_to, h16_to, decide_eq_false (by omega)]
            simp only [ht2, Result.toState_pc, twIn1.res, E.eval, CmpOp.eval, hult]; decide,
            hp1_lt, by rw [r2 .x29]; simp only [ht1, Result.toState_getReg, twIn0.res, RegFile.get, E.eval, h6, BitVec.add_zero]⟩)
            (fun r hr => (r2 r).trans (r1 r (not_mem_of_sub hr (by decide)))) m2
        · have hp2_lt : p2 < c := by omega
          have p2_pc : t2.pc = MS 529 := by
            have hult : (t1.getReg .x7).ult (t1.getReg .x16) = true := by
              rw [r1 .x7 (by decide), r1 .x16 (by decide), BitVec.ult, h7_to, h16_to, decide_eq_true (by omega)]
            simp only [ht2, Result.toState_pc, twIn1.res, E.eval, CmpOp.eval, hult]; decide
          obtain ⟨k1, hk1, hkp1⟩ := hptr p1 (by omega)
          obtain ⟨k2, hk2, hkp2⟩ := hptr p2 (by omega)
          have h29_2 : t2.getReg .x29 = ebOf i + BitVec.ofNat 64 (24 * k1) := by
            rw [r2 .x29]; simp only [ht1, Result.toState_getReg, twIn0.res, RegFile.get, E.eval, h6, BitVec.add_zero, hkp1]
          have h30_2 : t2.getReg .x30 = ebOf i + BitVec.ofNat 64 (24 * k2) := by
            rw [r2 .x30]; simp only [ht1, Result.toState_getReg, twIn0.res, RegFile.get, E.eval, h7, BitVec.add_zero, hkp2]
          have he1 := eb_addr_props hi1 hi2 (k := k1) (o := 0) hk1 (Or.inl rfl)
          have he2 := eb_addr_props hi1 hi2 (k := k2) (o := 0) hk2 (Or.inl rfl)
          simp only [Nat.add_zero] at he1 he2
          have sC0a := symRun_psteps_sound twInCmp0a (CodeAt.sub codeAt_twins 34 3 (by decide))
            (live_take (live_ms2 529 3 (by decide) (by decide))) t2 p2_pc
            (by simp only [Result.obligsSafe, twInCmp0a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h29_2, h30_2, BitVec.add_zero]
                exact ⟨align8_safe he2.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
                  align8_safe he1.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩) (by decide +kernel)
          refine SafeExec.of_psteps sC0a ?_
          set t3a := twInCmp0a.res.toState t2 with ht3a
          have r3a : RegsPreserved [.x17, .x31] t2 t3a := SymState.regsPreserved rfl t2 _
          have m3a : ∀ a, t3a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)
          have h29_3a : t3a.getReg .x29 = s.getMem (src + BitVec.ofNat 64 (8 * p1)) := (r3a .x29 (by decide)).trans (h29_2.trans hkp1.symm)
          have h30_3a : t3a.getReg .x30 = s.getMem (src + BitVec.ofNat 64 (8 * p2)) := (r3a .x30 (by decide)).trans (h30_2.trans hkp2.symm)
          by_cases hlt0 : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1))).ult (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))) = true
          · exact finishStep t3a _ (by omega) (Or.inl ⟨by
              simp only [ht3a, Result.toState_pc, twInCmp0a.res, E.eval, CmpOp.eval, h29_2, h30_2, BitVec.add_zero, m2, hlt0]; decide, hp1_lt, h29_3a⟩)
              (fun r hr => (r3a r (not_mem_of_sub hr (by decide))).trans ((r2 r).trans (r1 r (not_mem_of_sub hr (by decide))))) m3a
          · have p3a : t3a.pc = MS 532 := by
              have hb1 : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1))).ult (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))) = false := Bool.eq_false_iff.mpr hlt0
              simp only [ht3a, Result.toState_pc, twInCmp0a.res, E.eval, CmpOp.eval, h29_2, h30_2, BitVec.add_zero, m2, hb1]; decide
            have sC0b := symRun_psteps_sound twInCmp0b (CodeAt.sub codeAt_twins 37 1 (by decide))
              (live_take (live_ms2 532 1 (by decide) (by decide))) t3a p3a trivial (by decide +kernel)
            refine SafeExec.of_psteps sC0b ?_
            set t3 := twInCmp0b.res.toState t3a with ht3
            have r3b : ∀ r, t3.getReg r = t3a.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3a _ r (by simp)
            have r3 : RegsPreserved [.x17, .x31] t2 t3 := fun r hr => (r3b r).trans (r3a r hr)
            have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3a _ a).trans (m3a a)
            have h17_3a : t3a.getReg .x17 = s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1)) := by
              simp only [ht3a, Result.toState_getReg, twInCmp0a.res, RegFile.get, E.eval, h29_2, BitVec.add_zero, m2]
            have h31_3a : t3a.getReg .x31 = s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2)) := by
              simp only [ht3a, Result.toState_getReg, twInCmp0a.res, RegFile.get, E.eval, h30_2, BitVec.add_zero, m2]
            have h29_3 : t3.getReg .x29 = s.getMem (src + BitVec.ofNat 64 (8 * p1)) := (r3b .x29).trans h29_3a
            have h30_3 : t3.getReg .x30 = s.getMem (src + BitVec.ofNat 64 (8 * p2)) := (r3b .x30).trans h30_3a
            by_cases hne0 : s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1)) ≠ s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))
            · exact finishStep t3 _ (by omega) (Or.inr ⟨by
                have hb2 : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1)) != s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2))) = true := bne_iff_ne.mpr hne0
                simp only [ht3, Result.toState_pc, twInCmp0b.res, E.eval, CmpOp.eval, h17_3a, h31_3a, hb2]; decide, hp2_lt, h30_3⟩)
                (fun r hr => (r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r).trans (r1 r (not_mem_of_sub hr (by decide))))) m3
            · push Not at hne0
              have p3_pc : t3.pc = MS 533 := by
                simp only [ht3, Result.toState_pc, twInCmp0b.res, E.eval, CmpOp.eval, h17_3a, h31_3a, hne0, bne_self_eq_false]; decide
              have he1_8 := eb_addr_props hi1 hi2 (k := k1) (o := 8) hk1 (Or.inr (Or.inl rfl))
              have he2_8 := eb_addr_props hi1 hi2 (k := k2) (o := 8) hk2 (Or.inr (Or.inl rfl))
              have h8e1 : (ebOf i + BitVec.ofNat 64 (24 * k1)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * k1 + 8) := by
                apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
              have h8e2 : (ebOf i + BitVec.ofNat 64 (24 * k2)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * k2 + 8) := by
                apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
              have sC1 := symRun_psteps_sound twInCmp1 (CodeAt.sub codeAt_twins 38 3 (by decide))
                (live_take (live_ms2 533 3 (by decide) (by decide))) t3 p3_pc
                (by simp only [Result.obligsSafe, twInCmp1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, (r3 .x29 (by decide)).trans h29_2, (r3 .x30 (by decide)).trans h30_2, h8e1, h8e2]
                    exact ⟨align8_safe he2_8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
                      align8_safe he1_8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩) (by decide +kernel)
              refine SafeExec.of_psteps sC1 ?_
              set t4 := twInCmp1.res.toState t3 with ht4
              have r4 : RegsPreserved [.x17, .x31] t3 t4 := SymState.regsPreserved rfl t3 _
              have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
              by_cases hlt1 : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2 + 8))).ult (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1 + 8))) = true
              · exact finishStep t4 _ (by omega) (Or.inr ⟨by
                  simp only [ht4, Result.toState_pc, twInCmp1.res, E.eval, BinOp.eval, CmpOp.eval, (r3 .x29 (by decide)).trans h29_2, (r3 .x30 (by decide)).trans h30_2, h8e1, h8e2, m3, hlt1]; decide,
                  hp2_lt, (r4 .x30 (by decide)).trans h30_3⟩)
                  (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r).trans (r1 r (not_mem_of_sub hr (by decide)))))) m4
              · exact finishStep t4 _ (by omega) (Or.inl ⟨by
                  have hb : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k2 + 8))).ult (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k1 + 8))) = false := Bool.eq_false_iff.mpr hlt1
                  simp only [ht4, Result.toState_pc, twInCmp1.res, E.eval, BinOp.eval, CmpOp.eval, (r3 .x29 (by decide)).trans h29_2, (r3 .x30 (by decide)).trans h30_2, h8e1, h8e2, m3, hb]; decide,
                  hp1_lt, (r4 .x29 (by decide)).trans h29_3⟩)
                  (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r).trans (r1 r (not_mem_of_sub hr (by decide)))))) m4


private theorem tw_mid_safe :
    ∀ fuel s i n src dst w cur, 2 ≤ i → i < 824 → 1 ≤ n → n < 15360 → 1 ≤ w → w < n → cur < n →
      (src = 0x146000#64 ∧ dst = 0x58c000#64 ∨ src = 0x58c000#64 ∧ dst = 0x146000#64) →
      s.pc = MS 512 → MsEnv s → MsSafeMem s →
      s.getReg .x5 = BitVec.ofNat 64 (8 * cur) →
      s.getReg .x10 = src → s.getReg .x11 = dst →
      s.getReg .x12 = BitVec.ofNat 64 (8 * n) →
      s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
      PtrArrOk s src n i →
      (∀ j < cur, ∃ k < 16384, s.getMem (dst + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * k)) →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 544 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t →
        PtrArrOk t dst n i →
        (∀ a : Word, ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + 8 * n) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n src dst w cur hi1 hi2 hn1 hn2 hw1 hw2 hcur hsd hpc e m h5 h10 h11 h12 h14 hptr hdst hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      set b := min (cur + w) n
      set c := min (b + w) n
      have hsrc_to : src.toNat = 0x146000 ∧ dst.toNat = 0x58c000 ∨ src.toNat = 0x58c000 ∧ dst.toNat = 0x146000 := by
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact ⟨by decide, by decide⟩
      have sP0 := symRun_psteps_sound twMidPre0 (CodeAt.sub codeAt_twins 17 2 (by decide))
        (live_take (live_ms2 512 2 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sP0 ?_
      set u0 := twMidPre0.res.toState s with hu0
      have rP0 : RegsPreserved [.x15] s u0 := SymState.regsPreserved rfl s _
      have mP0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨u1, k1, sP1, p1, h15_u1, rP1, mP1⟩ :
          ∃ u1 k1, PSteps kgGuestImage LivePC u0 k1 k1 u1 ∧ u1.pc = MS 515 ∧
            u1.getReg .x15 = BitVec.ofNat 64 (8 * b) ∧ RegsPreserved [.x15] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
        have hsum : (BitVec.ofNat 64 (8 * cur) + BitVec.ofNat 64 (8 * w)).toNat = 8 * (cur + w) := by simp only [wadd, wof]; omega
        by_cases hlt : cur + w < n
        · have hc : (BitVec.ofNat 64 (8 * cur) + BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = true := by rw [BitVec.ult, hsum, wof, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
          refine ⟨u0, 0, PSteps.refl u0, by simp only [hu0, Result.toState_pc, twMidPre0.res, E.eval, BinOp.eval, CmpOp.eval, h5, h12, h14, hc]; decide,
            by simp only [hu0, Result.toState_getReg, twMidPre0.res, RegFile.get, E.eval, BinOp.eval, h5, h14, b, Nat.min_eq_left (by omega : cur + w ≤ n)]
               apply BitVec.eq_of_toNat_eq; simp only [hsum, wof]; omega, rP0, mP0⟩
        · have hc : (BitVec.ofNat 64 (8 * cur) + BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = false := by rw [BitVec.ult, hsum, wof, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          have pu0 : u0.pc = MS 514 := by simp only [hu0, Result.toState_pc, twMidPre0.res, E.eval, BinOp.eval, CmpOp.eval, h5, h12, h14, hc]; decide
          have s1 := symRun_psteps_sound twMidPre1 (CodeAt.sub codeAt_twins 19 1 (by decide))
            (live_take (live_ms2 514 1 (by decide) (by decide))) u0 pu0 trivial (by decide +kernel)
          set u1 := twMidPre1.res.toState u0 with hu1
          refine ⟨u1, 1, s1, rfl,
            by simp only [hu1, Result.toState_getReg, twMidPre1.res, RegFile.get, E.eval, BinOp.eval, (rP0 .x12 (by decide)).trans h12, b, Nat.min_eq_right (by omega : n ≤ cur + w), BitVec.add_zero],
            fun r hr => (SymState.regsPreserved (clob := [.x15]) rfl u0 _ r hr).trans (rP0 r hr),
            fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (mP0 a)⟩
      refine SafeExec.of_psteps sP1 ?_
      have sP2 := symRun_psteps_sound twMidPre2 (CodeAt.sub codeAt_twins 20 2 (by decide))
        (live_take (live_ms2 515 2 (by decide) (by decide))) u1 p1 trivial (by decide +kernel)
      refine SafeExec.of_psteps sP2 ?_
      set u2 := twMidPre2.res.toState u1 with hu2
      have rP2 : RegsPreserved [.x16] u1 u2 := SymState.regsPreserved rfl u1 _
      have mP2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (mP1 a)
      obtain ⟨u3, k3, sP3, p3, h15_u3, h16_u3, rP3, mP3⟩ :
          ∃ u3 k3, PSteps kgGuestImage LivePC u2 k3 k3 u3 ∧ u3.pc = MS 518 ∧
            u3.getReg .x15 = BitVec.ofNat 64 (8 * b) ∧ u3.getReg .x16 = BitVec.ofNat 64 (8 * c) ∧
            RegsPreserved [.x15, .x16] s u3 ∧ (∀ a, u3.getMem a = s.getMem a) := by
        have hsum : (BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 (8 * w)).toNat = 8 * (b + w) := by simp only [wadd, wof]; omega
        have h12_1 : u1.getReg .x12 = BitVec.ofNat 64 (8 * n) := (rP1 .x12 (by decide)).trans h12
        have h14_1 : u1.getReg .x14 = BitVec.ofNat 64 (8 * w) := (rP1 .x14 (by decide)).trans h14
        by_cases hlt : b + w < n
        · have hc : (BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = true := by rw [BitVec.ult, hsum, wof, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
          refine ⟨u2, 0, PSteps.refl u2, by simp only [hu2, Result.toState_pc, twMidPre2.res, E.eval, BinOp.eval, CmpOp.eval, h15_u1, h12_1, h14_1, hc]; decide,
            (rP2 .x15 (by decide)).trans h15_u1,
            by simp only [hu2, Result.toState_getReg, twMidPre2.res, RegFile.get, E.eval, BinOp.eval, h15_u1, h14_1, c, Nat.min_eq_left (by omega : b + w ≤ n)]
               apply BitVec.eq_of_toNat_eq; simp only [hsum, wof]; omega,
            fun r hr => (rP2 r (by simp at hr ⊢; exact hr.2)).trans (rP1 r (by simp at hr ⊢; exact hr.1)), mP2⟩
        · have hc : (BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = false := by rw [BitVec.ult, hsum, wof, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          have pu2 : u2.pc = MS 517 := by simp only [hu2, Result.toState_pc, twMidPre2.res, E.eval, BinOp.eval, CmpOp.eval, h15_u1, h12_1, h14_1, hc]; decide
          have s3 := symRun_psteps_sound twMidPre3 (CodeAt.sub codeAt_twins 22 1 (by decide))
            (live_take (live_ms2 517 1 (by decide) (by decide))) u2 pu2 trivial (by decide +kernel)
          set u3 := twMidPre3.res.toState u2 with hu3
          refine ⟨u3, 1, s3, rfl,
            (SymState.regsPreserved (clob := [.x16]) rfl u2 _ .x15 (by decide)).trans ((rP2 .x15 (by decide)).trans h15_u1),
            by simp only [hu3, Result.toState_getReg, twMidPre3.res, RegFile.get, E.eval, BinOp.eval, (rP2 .x12 (by decide)).trans h12_1, c, Nat.min_eq_right (by omega : n ≤ b + w), BitVec.add_zero],
            fun r hr => (SymState.regsPreserved (clob := [.x16]) rfl u2 _ r (by simp at hr ⊢; exact hr.2)).trans ((rP2 r (by simp at hr ⊢; exact hr.2)).trans (rP1 r (by simp at hr ⊢; exact hr.1))),
            fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (mP2 a)⟩
      refine SafeExec.of_psteps sP3 ?_
      have sP4 := symRun_psteps_sound twMidPre4 (CodeAt.sub codeAt_twins 23 7 (by decide))
        (live_take (live_ms2 518 7 (by decide) (by decide))) u3 p3 trivial (by decide +kernel)
      refine SafeExec.of_psteps sP4 ?_
      set t1 := twMidPre4.res.toState u3 with ht1
      have rP4 : RegsPreserved [.x5, .x6, .x7, .x13, .x15, .x16, .x28] u3 t1 := SymState.regsPreserved rfl u3 _
      have r1 : RegsPreserved [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t1 := fun r hr =>
        (rP4 r hr).trans (rP3 r (not_mem_of_sub hr (by decide)))
      have m1 : ∀ a, t1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (mP3 a)
      have h5_u3 : u3.getReg .x5 = BitVec.ofNat 64 (8 * cur) := (rP3 .x5 (by decide)).trans h5
      have h10_u3 : u3.getReg .x10 = src := (rP3 .x10 (by decide)).trans h10
      have h11_u3 : u3.getReg .x11 = dst := (rP3 .x11 (by decide)).trans h11
      have h5_1 : t1.getReg .x5 = BitVec.ofNat 64 (8 * c) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h16_u3, BitVec.add_zero]
      have h6_1 : t1.getReg .x6 = src + BitVec.ofNat 64 (8 * cur) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h5_u3, h10_u3]
      have h7_1 : t1.getReg .x7 = src + BitVec.ofNat 64 (8 * b) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h15_u3, h10_u3]
      have h15_1 : t1.getReg .x15 = src + BitVec.ofNat 64 (8 * b) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h15_u3, h10_u3, BitVec.add_zero]
      have h16_1 : t1.getReg .x16 = src + BitVec.ofNat 64 (8 * c) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h16_u3, h10_u3]
      have h28_1 : t1.getReg .x28 = dst + BitVec.ofNat 64 (8 * cur) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h5_u3, h11_u3]
      have h13_1 : t1.getReg .x13 = dst + BitVec.ofNat 64 (8 * c) := by
        simp only [ht1, Result.toState_getReg, twMidPre4.res, RegFile.get, E.eval, BinOp.eval, h16_u3, h11_u3]
      refine tw_in_safe _ t1 i n src dst cur b c cur b cur hi1 hi2 hn1 hn2 hsd
        le_rfl (by omega) le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl
        (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (m.of_mem_eq m1) h6_1 h7_1 h15_1 h16_1 h28_1 h13_1
        (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr j hj; exact ⟨k, hk, (m1 _).trans hjk⟩)
        (fun j hj => by obtain ⟨k, hk, hjk⟩ := hdst j hj; exact ⟨k, hk, (m1 _).trans hjk⟩) ?_
      intro fuel2 t2 hfl2 pt2 e2 m2 r2 hptr2 hdst2 hmem2
      have sBk := symRun_psteps_sound twMidBack (CodeAt.sub codeAt_twins 48 1 (by decide))
        (live_take (live_ms2 543 1 (by decide) (by decide))) t2 pt2 trivial (by decide +kernel)
      refine SafeExec.of_psteps sBk ?_
      set t3 := twMidBack.res.toState t2 with ht3
      have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t2 _ r (by simp)
      have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
      have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (8 * c) := (r2 .x5 (by decide)).trans h5_1
      have h12_2 : t2.getReg .x12 = BitVec.ofNat 64 (8 * n) := (r2 .x12 (by decide)).trans ((r1 .x12 (by decide)).trans h12)
      by_cases hcn : c < n
      · have p3 : t3.pc = MS 512 := by
          have hc : (BitVec.ofNat 64 (8 * c)).ult (BitVec.ofNat 64 (8 * n)) = true := by rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
          simp only [ht3, Result.toState_pc, twMidBack.res, E.eval, CmpOp.eval, h5_2, h12_2, hc]; decide
        refine ih (fuel2 - 1) (by omega) t3 i n src dst w c hi1 hi2 hn1 hn2 hw1 hw2 hcn hsd p3
          (e2.of_regs (r3 _) (r3 _) (r3 _) (r3 _) (r3 _) (r3 _) (r3 _)) (m2.of_mem_eq m3)
          ((r3 .x5).trans h5_2) ((r3 .x10).trans ((r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)))
          ((r3 .x11).trans ((r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11)))
          ((r3 .x12).trans h12_2) ((r3 .x14).trans ((r2 .x14 (by decide)).trans ((r1 .x14 (by decide)).trans h14)))
          (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr2 j hj; exact ⟨k, hk, (m3 _).trans hjk⟩)
          (fun j hj => by obtain ⟨k, hk, hjk⟩ := hdst2 j hj; exact ⟨k, hk, (m3 _).trans hjk⟩) ?_
        intro fuel' t hfl' hpt et mt rt hptrt hmemt
        exact hcont fuel' t (by omega) hpt et mt
          (fun r hr => (rt r hr).trans ((r3 r).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))))
          hptrt (fun a ha => (hmemt a ha).trans ((m3 a).trans ((hmem2 a ha).trans (m1 a))))
      · have hceq : c = n := by omega
        have p3 : t3.pc = MS 544 := by
          have hc : (BitVec.ofNat 64 (8 * c)).ult (BitVec.ofNat 64 (8 * n)) = false := by rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          simp only [ht3, Result.toState_pc, twMidBack.res, E.eval, CmpOp.eval, h5_2, h12_2, hc]; decide
        exact hcont _ t3 (by omega) p3
          (e2.of_regs (r3 _) (r3 _) (r3 _) (r3 _) (r3 _) (r3 _) (r3 _)) (m2.of_mem_eq m3)
          (fun r hr => (r3 r).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
          (fun j hj => by obtain ⟨k, hk, hjk⟩ := hdst2 j (by omega); exact ⟨k, hk, (m3 _).trans hjk⟩)
          (fun a ha => (m3 a).trans ((hmem2 a ha).trans (m1 a)))

private theorem tw_out_safe :
    ∀ fuel s i n src dst w, 2 ≤ i → i < 824 → 1 ≤ n → n < 15360 → 1 ≤ w → w ≤ 32768 →
      (src = 0x146000#64 ∧ dst = 0x58c000#64 ∨ src = 0x58c000#64 ∧ dst = 0x146000#64) →
      s.pc = MS 510 → MsEnv s → MsSafeMem s →
      s.getReg .x10 = src → s.getReg .x11 = dst →
      s.getReg .x12 = BitVec.ofNat 64 (8 * n) →
      s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
      PtrArrOk s src n i →
      (∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t →
        (∀ a : Word, ¬ (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) →
          ¬ (0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000) →
          ¬ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n src dst w hi1 hi2 hn1 hn2 hw1 hw2 hsd hpc e m h10 h11 h12 h14 hptr hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sBr := symRun_psteps_sound twOutBr (CodeAt.sub codeAt_twins 15 1 (by decide))
        (live_take (live_ms2 510 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := twOutBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases hdone : w ≥ n
      · have p1 : t1.pc = MS 549 := by
          have hge : (BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = false := by rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          simp only [ht1, Result.toState_pc, twOutBr.res, E.eval, CmpOp.eval, h14, h12, hge]; decide
        have sSp := symRun_psteps_sound twScanPre (CodeAt.sub codeAt_twins 54 5 (by decide))
          (live_take (live_ms2 549 5 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sSp ?_
        set t2 := twScanPre.res.toState t1 with ht2
        have r2 : RegsPreserved [.x12, .x17, .x31] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have hsrc_or : src = 0x146000#64 ∨ src = 0x58c000#64 := by rcases hsd with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
        have hsrc_to : src.toNat = 0x146000 ∨ src.toNat = 0x58c000 := by rcases hsrc_or with rfl | rfl <;> [left; right] <;> decide
        have h12_2 : t2.getReg .x12 = src + BitVec.ofNat 64 (8 * (n - 1)) := by
          simp only [ht2, Result.toState_getReg, twScanPre.res, RegFile.get, E.eval, BinOp.eval, r1, h10, h12]
          apply BitVec.eq_of_toNat_eq
          simp only [wadd, show (0xfffffffffffffff8#64 : Word).toNat = 2 ^ 64 - 8 from rfl, wof]
          omega
        refine tw_scan_safe _ t2 i n src 0 hi1 hi2 hn1 hn2 (by omega) hsrc_or rfl
          (e.of_preserved (fun r hr => (r2 r hr).trans (r1 r)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) (by rw [(r2 .x10 (by decide)).trans ((r1 .x10).trans h10)]; simp) h12_2 rfl
          (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr j hj; exact ⟨k, hk, (m2 _).trans hjk⟩) ?_
        intro fuel' t hfl' hpt et mt rt hmemt
        exact hcont fuel' t (by omega) (by rw [hpt, r2 .x1 (by decide), r1 .x1]) et mt
          (fun r hr => (rt r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r)))
          (fun a _ ha2 _ => (hmemt a ha2).trans (m2 a))
      · have hwn : w < n := by omega
        have p1 : t1.pc = MS 511 := by
          have hge : (BitVec.ofNat 64 (8 * w)).ult (BitVec.ofNat 64 (8 * n)) = true := by rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
          simp only [ht1, Result.toState_pc, twOutBr.res, E.eval, CmpOp.eval, h14, h12, hge]; decide
        have sIn := symRun_psteps_sound twOutInit (CodeAt.sub codeAt_twins 16 1 (by decide))
          (live_take (live_ms2 511 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sIn ?_
        set t2 := twOutInit.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        refine tw_mid_safe _ t2 i n src dst w 0 hi1 hi2 hn1 hn2 hw1 hwn (by omega) hsd rfl
          (e.of_preserved (fun r hr => (r2 r hr).trans (r1 r)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) rfl ((r2 .x10 (by decide)).trans ((r1 .x10).trans h10))
          ((r2 .x11 (by decide)).trans ((r1 .x11).trans h11))
          ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12))
          ((r2 .x14 (by decide)).trans ((r1 .x14).trans h14))
          (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr j hj; exact ⟨k, hk, (m2 _).trans hjk⟩)
          (fun j hj => by omega) ?_
        intro fuel3 t3 hfl3 pt3 e3 m3 r3 hptr3 hmem3
        have sSw := symRun_psteps_sound twOutSwap (CodeAt.sub codeAt_twins 49 5 (by decide))
          (live_take (live_ms2 544 5 (by decide) (by decide))) t3 pt3 trivial (by decide +kernel)
        refine SafeExec.of_psteps sSw ?_
        set t4 := twOutSwap.res.toState t3 with ht4
        have r4 : RegsPreserved [.x5, .x10, .x11, .x14] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
        have h10_3 : t3.getReg .x10 = src := (r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans ((r1 .x10).trans h10))
        have h11_3 : t3.getReg .x11 = dst := (r3 .x11 (by decide)).trans ((r2 .x11 (by decide)).trans ((r1 .x11).trans h11))
        have h14_3 : t3.getReg .x14 = BitVec.ofNat 64 (8 * w) := (r3 .x14 (by decide)).trans ((r2 .x14 (by decide)).trans ((r1 .x14).trans h14))
        have h14_4 : t4.getReg .x14 = BitVec.ofNat 64 (8 * (2 * w)) := by
          simp only [ht4, Result.toState_getReg, twOutSwap.res, RegFile.get, E.eval, BinOp.eval, h14_3, sh_1]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have hsd' : dst = 0x146000#64 ∧ src = 0x58c000#64 ∨ dst = 0x58c000#64 ∧ src = 0x146000#64 := by
          rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩
        have : twOutBr.res.steps = 1 := rfl; have : twOutInit.res.steps = 1 := rfl; have : twOutSwap.res.steps = 5 := rfl
        refine ih (fuel3 - 5) (by omega) t4 i n dst src (2 * w) hi1 hi2 hn1 hn2 (by omega) (by omega) hsd' rfl
          (e3.of_preserved r4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m3.of_mem_eq m4)
          (by simp only [ht4, Result.toState_getReg, twOutSwap.res, RegFile.get, E.eval, h11_3])
          (by simp only [ht4, Result.toState_getReg, twOutSwap.res, RegFile.get, E.eval, h10_3])
          ((r4 .x12 (by decide)).trans ((r3 .x12 (by decide)).trans ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12))))
          h14_4 (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr3 j hj; exact ⟨k, hk, (m4 _).trans hjk⟩) ?_
        intro fuel' t hfl' hpt et mt rt hmemt
        have hdst_buf : ∀ a : Word, ¬ (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) →
            ¬ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) → ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + 8 * n) := by
          intro a h1 h2 h3
          rcases hsd with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp only [show (0x58c000#64 : Word).toNat = 0x58c000 from rfl] at h3; omega
          · simp only [show (0x146000#64 : Word).toNat = 0x146000 from rfl] at h3; omega
        exact hcont fuel' t (by omega) (by rw [hpt, r4 .x1 (by decide), r3 .x1 (by decide), r2 .x1 (by decide), r1 .x1]) et mt
          (fun r hr => (rt r hr).trans ((r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r)))))
          (fun a ha1 ha2 ha3 => (hmemt a ha1 ha2 ha3).trans ((m4 a).trans ((hmem3 a (hdst_buf a ha1 ha3)).trans (m2 a))))

private theorem tw_init_safe :
    ∀ fuel s i n cur, 2 ≤ i → i < 824 → 1 ≤ n → n < 15360 → cur < n →
      s.pc = MS 505 → MsEnv s → MsSafeMem s →
      s.getReg .x5 = 0x146000#64 + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x6 = 0x146000#64 + BitVec.ofNat 64 (8 * n) →
      s.getReg .x10 = 0x146000#64 → s.getReg .x11 = 0x58c000#64 →
      s.getReg .x12 = BitVec.ofNat 64 (8 * n) →
      s.getReg .x13 = ebOf i + BitVec.ofNat 64 (24 * cur) →
      (∀ j < cur, s.getMem (0x146000#64 + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * j)) →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 509 →
        MsEnv t → MsSafeMem t →
        RegsPreserved [.x5, .x13] s t →
        PtrArrOk t 0x146000#64 n i →
        (∀ a : Word, ¬ (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n cur hi1 hi2 hn1 hn2 hcur hpc e m h5 h6 h10 h11 h12 h13 hinit hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sLp := symRun_psteps_sound twInitLp (CodeAt.sub codeAt_twins 10 4 (by decide))
        (live_take (live_ms2 505 4 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, twInitLp.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h5, BitVec.add_zero]
            exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega)
              (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sLp ?_
      set t1 := twInitLp.res.toState s with ht1
      have r1 : RegsPreserved [.x5, .x13] s t1 := SymState.regsPreserved rfl s _
      have hm1 : ∀ a, t1.getMem a = if a = 0x146000#64 + BitVec.ofNat 64 (8 * cur) then ebOf i + BitVec.ofNat 64 (24 * cur) else s.getMem a := fun a => by
        simp only [ht1, Result.toState, SymState.toState_getMem, twInitLp.res, memEval, Addr.eval, E.eval, h5, h13, BitVec.add_zero]
      have hmt1 : MsSafeMem t1 := m.of_scratch (fun a ha => by
        rw [hm1, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])
      have hinit1 : ∀ j < cur + 1, t1.getMem (0x146000#64 + BitVec.ofNat 64 (8 * j)) = ebOf i + BitVec.ofNat 64 (24 * j) := by
        intro j hj
        by_cases hjc : j = cur
        · subst hjc; rw [hm1, if_pos rfl]
        · rw [hm1, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
          exact hinit j (by omega)
      have h5_1 : t1.getReg .x5 = 0x146000#64 + BitVec.ofNat 64 (8 * (cur + 1)) := by
        simp only [ht1, Result.toState_getReg, twInitLp.res, RegFile.get, E.eval, BinOp.eval, h5]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have h13_1 : t1.getReg .x13 = ebOf i + BitVec.ofNat 64 (24 * (cur + 1)) := by
        simp only [ht1, Result.toState_getReg, twInitLp.res, RegFile.get, E.eval, BinOp.eval, h13]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have h5_add : (0x146000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).toNat = 0x146000 + 8 * (cur + 1) := by
        simp only [wadd, wof]; omega
      have h6_to : (0x146000#64 + BitVec.ofNat 64 (8 * n)).toNat = 0x146000 + 8 * n := by
        simp only [wadd, wof]; omega
      by_cases hlt : cur + 1 < n
      · have p1 : t1.pc = MS 505 := by
          have hc : (0x146000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).ult (0x146000#64 + BitVec.ofNat 64 (8 * n)) = true := by
            rw [BitVec.ult, h5_add, h6_to, decide_eq_true (by omega)]
          simp only [ht1, Result.toState_pc, twInitLp.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hc]; decide
        refine ih (f + 1 - 4) (by omega) t1 i n (cur + 1) hi1 hi2 hn1 hn2 hlt p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 h5_1 ((r1 .x6 (by decide)).trans h6) ((r1 .x10 (by decide)).trans h10)
          ((r1 .x11 (by decide)).trans h11) ((r1 .x12 (by decide)).trans h12) h13_1 hinit1 ?_
        intro fuel' t hfl' hpt et mt rt hptrt hmemt
        exact hcont fuel' t (by omega) hpt et mt (fun r hr => (rt r hr).trans (r1 r hr)) hptrt
          (fun a ha => (hmemt a ha).trans (by rw [hm1, if_neg (by intro he; rw [he] at ha; simp only [wadd, wof] at ha; omega)]))
      · have hcur_eq : cur + 1 = n := by omega
        have p1 : t1.pc = MS 509 := by
          have hc : (0x146000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).ult (0x146000#64 + BitVec.ofNat 64 (8 * n)) = false := by
            rw [BitVec.ult, h5_add, h6_to, decide_eq_false (by omega)]
          simp only [ht1, Result.toState_pc, twInitLp.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hc]; decide
        have : twInitLp.res.steps = 4 := rfl; exact hcont _ t1 (by omega) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 r1 (fun j hj => ⟨j, by omega, hinit1 j (by omega)⟩)
          (fun a ha => by rw [hm1, if_neg (by intro he; rw [he] at ha; simp only [wadd, wof] at ha; omega)])

private theorem twins_safe {s : MachineState} {i n : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824) (hn : n < 15360)
    (hpc : s.pc = MS 495) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 n)
    {fuel : Nat}
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
      MsEnv t → MsSafeMem t →
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t →
      (∀ a : Word, ¬ (0x146000 ≤ a.toNat ∧ a.toNat < 0x172000) →
        ¬ (0x190000 ≤ a.toNat ∧ a.toNat < 0x58c000) →
        ¬ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) → a ≠ 0xfffd68#64 → t.getMem a = s.getMem a) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have s0 := symRun_psteps_sound twPre0 (CodeAt.sub codeAt_twins 0 2 (by decide))
      (live_take (live_ms2 495 2 (by decide) (by decide))) s hpc
      (by simp only [Result.obligsSafe, twPre0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s0 ?_
    set t1 := twPre0.res.toState s with ht1
    have r1 : RegsPreserved [.x1] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = if a = 0xfffd68#64 then s.getReg .x1 else s.getMem a := fun a => by
      simp only [ht1, Result.toState, SymState.toState_getMem, twPre0.res, memEval, Addr.eval, E.eval, e.sp]; rfl
    have hmt1 : MsSafeMem t1 := m.of_scratch (fun a ha => by rw [m1, if_neg (by intro he; rw [he] at ha; simp at ha)])
    obtain ⟨t2, sBase, p2, h13_2, r2, m2⟩ := base_psteps hi1 hi2
      (by simp only [ht1, Result.toState_pc, twPre0.res, E.eval]; decide) hmt1
      ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
    refine SafeExec.of_psteps sBase ?_
    have p2' : t2.pc = MS 497 := by
      have h1_1 : t1.getReg .x1 = MS 497 := by simp only [ht1, Result.toState_getReg, twPre0.res, RegFile.get, E.eval]; decide
      rw [p2, h1_1]; decide
    have hsp2 : t2.getReg .x2 = 0xfffcf0#64 := (r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans e.sp)
    have h25_2 : t2.getReg .x25 = BitVec.ofNat 64 n := (r2 .x25 (by decide)).trans ((r1 .x25 (by decide)).trans h25)
    have s1 := symRun_psteps_sound twPre1 (CodeAt.sub codeAt_twins 2 6 (by decide))
      (live_take (live_ms2 497 6 (by decide) (by decide))) t2 p2'
      (by simp only [Result.obligsSafe, twPre1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp2]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s1 ?_
    set t3 := twPre1.res.toState t2 with ht3
    have r3 : RegsPreserved [.x1, .x10, .x11, .x12, .x17] t2 t3 := SymState.regsPreserved rfl t2 _
    have m3 : ∀ a, t3.getMem a = t1.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)
    have h1_3 : t3.getReg .x1 = s.getReg .x1 := by
      simp only [ht3, Result.toState_getReg, twPre1.res, RegFile.get, E.eval, BinOp.eval, hsp2, m2, m1]
      rw [show (0xfffcf0#64 + 120#64 : Word) = 0xfffd68#64 by decide, if_pos rfl]
    have h8n : BitVec.ofNat 64 n <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8 * n) := shl3_8 n (by omega)
    by_cases hn0 : n = 0
    · subst hn0
      have p3 : t3.pc = MS 572 := by
        simp only [ht3, Result.toState_pc, twPre1.res, E.eval, BinOp.eval, CmpOp.eval, h25_2]; decide
      have sRet := symRun_psteps_sound twRet (CodeAt.sub codeAt_twins 77 1 (by decide))
        (live_take (live_ms2 572 1 (by decide) (by decide))) t3 p3 trivial (by decide +kernel)
      refine SafeExec.of_psteps sRet ?_
      set t4 := twRet.res.toState t3 with ht4
      have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
      have m4 : ∀ a, t4.getMem a = t1.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
      have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t4 := by
        intro r hr
        by_cases hr1 : r = .x1
        · subst hr1; exact (r4 .x1).trans h1_3
        · exact (r4 r).trans ((r3 r (not_mem_of_sub_ne hr1 hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (by simp [hr1]))))
      have : twPre0.res.steps = 2 := rfl; have : twPre1.res.steps = 6 := rfl; have : twRet.res.steps = 1 := rfl
      exact hcont _ t4 (by omega) (by simp only [ht4, Result.toState_pc, twRet.res, E.eval, BinOp.eval, h1_3, not_one_64])
        (e.of_preserved hreg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hmt1.of_mem_eq m4) hreg (fun a _ _ _ ha4 => by rw [m4, m1, if_neg ha4])
    · have hn1 : 1 ≤ n := by omega
      have p3 : t3.pc = MS 503 := by
        have hne : (BitVec.ofNat 64 (8 * n) == 0#64) = false := beq_false_of_ne (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
        simp only [ht3, Result.toState_pc, twPre1.res, E.eval, BinOp.eval, CmpOp.eval, h25_2, h8n, hne]; decide
      have sI0 := symRun_psteps_sound twInit0 (CodeAt.sub codeAt_twins 8 2 (by decide))
        (live_take (live_ms2 503 2 (by decide) (by decide))) t3 p3 trivial (by decide +kernel)
      refine SafeExec.of_psteps sI0 ?_
      set t4 := twInit0.res.toState t3 with ht4
      have r4 : RegsPreserved [.x5, .x6] t3 t4 := SymState.regsPreserved rfl t3 _
      have m4 : ∀ a, t4.getMem a = t1.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
      have h10_3 : t3.getReg .x10 = 0x146000#64 := rfl
      have h11_3 : t3.getReg .x11 = 0x58c000#64 := rfl
      have h12_3 : t3.getReg .x12 = BitVec.ofNat 64 (8 * n) := by
        simp only [ht3, Result.toState_getReg, twPre1.res, RegFile.get, E.eval, BinOp.eval, h25_2, h8n]
      have h13_3 : t3.getReg .x13 = ebOf i := (r3 .x13 (by decide)).trans h13_2
      refine tw_init_safe _ t4 i n 0 hi1 hi2 hn1 hn (by omega) rfl
        (e.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x17])
          (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hmt1.of_mem_eq m4)
        (by simp only [ht4, Result.toState_getReg, twInit0.res, RegFile.get, E.eval, h10_3]; decide)
        (by simp only [ht4, Result.toState_getReg, twInit0.res, RegFile.get, E.eval, BinOp.eval, h10_3, h12_3])
        ((r4 .x10 (by decide)).trans h10_3) ((r4 .x11 (by decide)).trans h11_3)
        ((r4 .x12 (by decide)).trans h12_3) (by rw [(r4 .x13 (by decide)).trans h13_3]; simp)
        (fun j hj => by omega) ?_
      intro fuel5 t5 hfl5 pt5 e5 m5 r5 hptr5 hmem5
      have sIE := symRun_psteps_sound twInitEnd (CodeAt.sub codeAt_twins 14 1 (by decide))
        (live_take (live_ms2 509 1 (by decide) (by decide))) t5 pt5 trivial (by decide +kernel)
      refine SafeExec.of_psteps sIE ?_
      set t6 := twInitEnd.res.toState t5 with ht6
      have r6 : RegsPreserved [.x14] t5 t6 := SymState.regsPreserved rfl t5 _
      have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
      refine tw_out_safe _ t6 i n 0x146000#64 0x58c000#64 1 hi1 hi2 hn1 hn le_rfl (by decide) (Or.inl ⟨rfl, rfl⟩) rfl
        (e5.of_preserved r6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (m5.of_mem_eq m6)
        ((r6 .x10 (by decide)).trans ((r5 .x10 (by decide)).trans ((r4 .x10 (by decide)).trans h10_3)))
        ((r6 .x11 (by decide)).trans ((r5 .x11 (by decide)).trans ((r4 .x11 (by decide)).trans h11_3)))
        ((r6 .x12 (by decide)).trans ((r5 .x12 (by decide)).trans ((r4 .x12 (by decide)).trans h12_3)))
        rfl (fun j hj => by obtain ⟨k, hk, hjk⟩ := hptr5 j hj; exact ⟨k, hk, (m6 _).trans hjk⟩) ?_
      intro fuel' t hfl' hpt et mt rt hmemt
      have h1_6 : t6.getReg .x1 = s.getReg .x1 := (r6 .x1 (by decide)).trans ((r5 .x1 (by decide)).trans ((r4 .x1 (by decide)).trans h1_3))
      have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t := by
        intro r hr
        by_cases hr1 : r = .x1
        · subst hr1; exact (rt .x1 (by decide)).trans h1_6
        · exact (rt r hr).trans ((r6 r (not_mem_of_sub hr (by decide))).trans ((r5 r (not_mem_of_sub hr (by decide))).trans
            ((r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub_ne hr1 hr (by decide))).trans
              ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (by simp [hr1])))))))
      exact hcont fuel' t (by omega) (by rw [hpt, h1_6]) et mt hreg
        (fun a ha1 ha2 ha3 ha4 => (hmemt a ha1 ha2 ha3).trans ((m6 a).trans ((hmem5 a ha1).trans (by rw [m4, m1, if_neg ha4]))))

-- #### 2i. `ms_next_pair` (`MS 583`, 18 words, CPS `SafeExec`)
shrincs_block np0Sym  := symRun {} ((CODE_ms_next_pair.drop 0).take 5) (MS 583) 8
shrincs_block np1aSym := symRun {} ((CODE_ms_next_pair.drop 5).take 4) (MS 588) 8
shrincs_block np1bSym := symRun {} ((CODE_ms_next_pair.drop 9).take 1) (MS 592) 5
shrincs_block np1cSym := symRun {} ((CODE_ms_next_pair.drop 10).take 5) (MS 593) 8
shrincs_block np2Sym  := symRun {} ((CODE_ms_next_pair.drop 15).take 3) (MS 598) 6

private theorem next_pair_safe {s : MachineState} {i a b : Nat} (hi1 : 2 ≤ i) (hi2 : i < 412)
    (ha : a < 16384) (hb : b < 16384)
    (hpc : s.pc = MS 583) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 a) (h11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (h24 : s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i))
    {fuel : Nat}
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = s.getReg .x1 &&& ~~~1#64 →
      LanesOk (t.getReg .x12) → MsEnv t → MsSafeMem t →
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] s t →
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have s0 := symRun_psteps_sound np0Sym (CodeAt.sub codeAt_next 0 5 (by decide))
      (live_take (live_ms2 583 5 (by decide) (by decide))) s hpc
      (by simp only [Result.obligsSafe, np0Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s0 ?_
    set t1 := np0Sym.res.toState s with ht1
    have r1 : RegsPreserved [.x1, .x6] s t1 := SymState.regsPreserved rfl s _
    set pack := BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 16)
    have hpack_ok : LanesOk pack := lanesOk_pair (by simp only [wof]; omega) (by simp only [wof]; omega)
    have m1 : ∀ p, t1.getMem p = if p = 0xfffd70#64 then pack else if p = 0xfffd78#64 then s.getReg .x1 else s.getMem p := fun p => by
      simp only [ht1, Result.toState, SymState.toState_getMem, np0Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, e.sp, h10, h11, sh_16, pack, BitVec.or_comm]; rfl
    have hmt1 : MsSafeMem t1 := m.of_scratch (fun p hp => by
      rw [m1, if_neg (by intro he; rw [he] at hp; simp at hp), if_neg (by intro he; rw [he] at hp; simp at hp)])
    obtain ⟨t2, sKids, p2, h10_2, h11_2, r2, m2⟩ := kids_psteps (by omega) hi2
      (by simp only [ht1, Result.toState_pc, np0Sym.res, E.eval]; decide) hmt1
      ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
      ((r1 .x10 (by decide)).trans h10) ((r1 .x11 (by decide)).trans h11)
    refine SafeExec.of_psteps sKids ?_
    have p2' : t2.pc = MS 588 := by
      have h1_1 : t1.getReg .x1 = MS 588 := by simp only [ht1, Result.toState_getReg, np0Sym.res, RegFile.get, E.eval]; decide
      rw [p2, h1_1]; decide
    have h24_2 : t2.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)
    have heL16 := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 16) ha (Or.inr (Or.inr rfl))
    have heR16 := eb_addr_props (i := 2 * i + 1) (by omega) (by omega) (k := b) (o := 16) hb (Or.inr (Or.inr rfl))
    have hL16eq : (ebOf (2 * i) + BitVec.ofNat 64 (24 * a)) + 16#64 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a + 16) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hR16eq : (ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b)) + 16#64 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b + 16) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hst8_to : (t2.getReg .x24 + 8#64).toNat = 0x110000 + 32 * i + 8 := by rw [h24_2]; simp only [wadd, wof]; omega
    have hst24_eq : t2.getReg .x24 + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) := by
      rw [h24_2]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have s1a := symRun_psteps_sound np1aSym (CodeAt.sub codeAt_next 5 4 (by decide))
      (live_take (live_ms2 588 4 (by decide) (by decide))) t2 p2'
      (by simp only [Result.obligsSafe, np1aSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_2]
          exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
    refine SafeExec.of_psteps s1a ?_
    set t2a := np1aSym.res.toState t2 with ht2a
    have r2a : RegsPreserved [.x5, .x6] t2 t2a := SymState.regsPreserved rfl t2 _
    have m2a : ∀ p, t2a.getMem p = t2.getMem p := SymState.memEq_of_nil rfl t2 _
    have hmt2 : MsSafeMem t2 := hmt1.of_mem_eq m2
    obtain ⟨t2b, k2b, s2b, p2b, hx6_b, r2b, m2b⟩ :
        ∃ t2b k2b, PSteps kgGuestImage LivePC t2a k2b k2b t2b ∧ t2b.pc = MS 593 ∧
          (t2b.getReg .x6 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a) ∨
           t2b.getReg .x6 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b)) ∧
          RegsPreserved [.x5, .x6] t2 t2b ∧ (∀ p, t2b.getMem p = t2.getMem p) := by
      by_cases hodd : (t2.getMem (t2.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
      · have hb : ((t2.getMem (t2.getReg .x24 + 8#64) &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hodd
        refine ⟨t2a, 0, PSteps.refl t2a, by simp only [ht2a, Result.toState_pc, np1aSym.res, E.eval, BinOp.eval, CmpOp.eval, hb]; decide,
          Or.inr (by simp only [ht2a, Result.toState_getReg, np1aSym.res, RegFile.get, E.eval, BinOp.eval, h11_2, BitVec.add_zero]), r2a, m2a⟩
      · push Not at hodd
        have p2a : t2a.pc = MS 592 := by simp only [ht2a, Result.toState_pc, np1aSym.res, E.eval, BinOp.eval, CmpOp.eval, hodd]; decide
        have s1b := symRun_psteps_sound np1bSym (CodeAt.sub codeAt_next 9 1 (by decide))
          (live_take (live_ms2 592 1 (by decide) (by decide))) t2a p2a trivial (by decide +kernel)
        set t2b := np1bSym.res.toState t2a with ht2b
        refine ⟨t2b, 1, s1b, rfl,
          Or.inl (by simp only [ht2b, Result.toState_getReg, np1bSym.res, RegFile.get, E.eval, BinOp.eval, (r2a .x10 (by decide)).trans h10_2, BitVec.add_zero]),
          fun r hr => (SymState.regsPreserved (clob := [.x6]) rfl t2a _ r (by simp at hr ⊢; exact hr.2)).trans (r2a r hr),
          fun p => (SymState.memEq_of_nil rfl t2a _ p).trans (m2a p)⟩
    refine SafeExec.of_psteps s2b ?_
    have h24_2b : t2b.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r2b .x24 (by decide)).trans h24_2
    have hst24_2b : t2b.getReg .x24 + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) := by
      rw [h24_2b]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hobl1c : np1cSym.res.obligsSafe t2b := by
      simp only [Result.obligsSafe, np1cSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hst24_2b]
      refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)), ?_⟩
      rcases hx6_b with hx6_b | hx6_b
      · rw [hx6_b, hL16eq]; exact align8_safe heL16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
      · rw [hx6_b, hR16eq]; exact align8_safe heR16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))
    have s1c := symRun_psteps_sound np1cSym (CodeAt.sub codeAt_next 10 5 (by decide))
      (live_take (live_ms2 593 5 (by decide) (by decide))) t2b p2b hobl1c (by decide +kernel)
    refine SafeExec.of_psteps s1c ?_
    set t3 := np1cSym.res.toState t2b with ht3
    have r3c : RegsPreserved [.x1, .x6] t2b t3 := SymState.regsPreserved rfl t2b _
    have r3 : RegsPreserved [.x1, .x5, .x6] t2 t3 := fun r hr => (r3c r (not_mem_of_sub hr (by decide))).trans (r2b r (not_mem_of_sub hr (by decide)))
    set v24 : Word := ((t2.getMem (t2b.getReg .x6 + 16#64) <<< 16) >>> 48)
    have hv24_lt : v24.toNat < 16384 := by
      dsimp only [v24]
      rcases hx6_b with hx6_b | hx6_b
      · rw [hx6_b, hL16eq]; exact lanesOk_lane2 (hmt2.ent _ heL16.2.1 heL16.2.2.1 (heL16.2.2.2.2.1 rfl))
      · rw [hx6_b, hR16eq]; exact lanesOk_lane2 (hmt2.ent _ heR16.2.1 heR16.2.2.1 (heR16.2.2.2.2.1 rfl))
    have hm3 : ∀ p, t3.getMem p = if p = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) then v24 else t2.getMem p := fun p => by
      simp only [ht3, Result.toState, SymState.toState_getMem, np1cSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hst24_2b, m2b, sh_16, sh_48, v24]
    have hmt3 : MsSafeMem t3 := hmt2.of_set_st24 (by omega) hv24_lt hm3
    have heL0 := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 0) ha (Or.inl rfl)
    have heR0 := eb_addr_props (i := 2 * i + 1) (by omega) (by omega) (k := b) (o := 0) hb (Or.inl rfl)
    simp only [Nat.add_zero] at heL0 heR0
    have h10_3 : t3.getReg .x10 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a) := (r3 .x10 (by decide)).trans h10_2
    have h11_3 : t3.getReg .x11 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b) := (r3 .x11 (by decide)).trans h11_2
    refine hjoin_safe (by omega) hi2
      (by simp only [ht3, Result.toState_pc, np1cSym.res, E.eval]; decide)
      (e.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11, .x28, .x29])
        (fun r hr => (r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hmt3
      ⟨(r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)),
       (r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))⟩
      (by rw [h10_3]; exact heL0.2.1) (by rw [h10_3]; omega) (by rw [h10_3]; exact heL0.2.2.2.1)
      (by rw [h11_3]; exact heR0.2.1) (by rw [h11_3]; omega) (by rw [h11_3]; exact heR0.2.2.2.1) ?_
    intro fuel4 t4 hfl4 pt4 e4 m4 r4 _ hmem4
    have p4' : t4.pc = MS 598 := by
      have h1_3 : t3.getReg .x1 = MS 598 := by simp only [ht3, Result.toState_getReg, np1cSym.res, RegFile.get, E.eval]; decide
      rw [pt4, h1_3]; decide
    have s2 := symRun_psteps_sound np2Sym (CodeAt.sub codeAt_next 15 3 (by decide))
      (live_take (live_ms2 598 3 (by decide) (by decide))) t4 p4'
      (by simp only [Result.obligsSafe, np2Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e4.sp]; decide) (by decide +kernel)
    refine SafeExec.of_psteps s2 ?_
    set t5 := np2Sym.res.toState t4 with ht5
    have r5 : RegsPreserved [.x1, .x12] t4 t5 := SymState.regsPreserved rfl t4 _
    have m5 : ∀ p, t5.getMem p = t4.getMem p := SymState.memEq_of_nil rfl t4 _
    have hsp_mem : ∀ o : Word, (o = 0xfffd70#64 ∨ o = 0xfffd78#64) → t4.getMem o = t1.getMem o := fun o ho => by
      rw [hmem4 o (by rcases ho with rfl | rfl <;> decide) (by rcases ho with rfl | rfl <;> decide),
        hm3, if_neg (by intro he; have := congrArg BitVec.toNat he; rcases ho with rfl | rfl <;> (simp only [wadd, wof] at this; omega)), m2]
    have h12_5 : t5.getReg .x12 = pack := by
      simp only [ht5, Result.toState_getReg, np2Sym.res, RegFile.get, E.eval, BinOp.eval, e4.sp]
      rw [show (0xfffcf0#64 + 128#64 : Word) = 0xfffd70#64 by decide, hsp_mem _ (Or.inl rfl), m1, if_pos rfl]
    have h1_5 : t5.getReg .x1 = s.getReg .x1 := by
      simp only [ht5, Result.toState_getReg, np2Sym.res, RegFile.get, E.eval, BinOp.eval, e4.sp]
      rw [show (0xfffcf0#64 + 136#64 : Word) = 0xfffd78#64 by decide, hsp_mem _ (Or.inr rfl), m1, if_neg (by decide), if_pos rfl]
    have hreg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] s t5 := by
      intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; exact h1_5
      · exact (r5 r (not_mem_of_sub_ne hr1 hr (by decide))).trans ((r4 r (not_mem_of_sub hr (by decide))).trans
          ((r3 r (not_mem_of_sub_ne hr1 hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub_ne hr1 hr (by decide))))))
    have : np0Sym.res.steps = 5 := rfl; have : np1aSym.res.steps = 4 := rfl; have : np1cSym.res.steps = 5 := rfl; have : np2Sym.res.steps = 3 := rfl
    refine hcont _ t5 (by omega)
      (by simp only [ht5, Result.toState_pc, np2Sym.res, E.eval, BinOp.eval, e4.sp, not_one_64]
          rw [show (0xfffcf0#64 + 136#64 : Word) = 0xfffd78#64 by decide, hsp_mem _ (Or.inr rfl), m1, if_neg (by decide), if_pos rfl])
      (by rw [h12_5]; exact hpack_ok)
      (e4.of_preserved r5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m4.of_mem_eq m5) hreg ?_ ?_
    · intro j hj
      rw [m5, hmem4 _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
        hm3, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2, m1,
        if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
        if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
    · intro j hj
      rw [m5, hmem4 _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
        hm3, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2, m1,
        if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
        if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]

-- #### 2j. `ms_read` (`MS 601`, 30 words, `PSteps`)
shrincs_block rd0Sym := symRun {} ((CODE_ms_read.drop 0).take 3) (MS 601) 6
shrincs_block rd1Sym := symRun {} ((CODE_ms_read.drop 3).take 2) (MS 604) 5
shrincs_block rd2Sym := symRun {} ((CODE_ms_read.drop 5).take 1) (MS 606) 5
shrincs_block rd3Sym := symRun {} ((CODE_ms_read.drop 6).take 2) (MS 607) 5
shrincs_block rd4Sym := symRun {} ((CODE_ms_read.drop 8).take 1) (MS 609) 5
shrincs_block rd5Sym := symRun {} ((CODE_ms_read.drop 9).take 2) (MS 610) 5
shrincs_block rd6aSym := symRun {} ((CODE_ms_read.drop 11).take 16) (MS 612) 22
shrincs_block rd6bSym := symRun {} ((CODE_ms_read.drop 27).take 3) (MS 628) 6

private theorem read_psteps {s : MachineState} {i idx : Nat} (hi1 : 2 ≤ i) (hi2 : i < 824)
    (hidx : idx < 15360) (hpc : s.pc = MS 601) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t k c, k ≥ 1 ∧ PSteps kgGuestImage LivePC s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      AtNode (i / 2) t ∧
      t.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2)) ∧
      t.getReg .x25 = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) ∧
      (t.getReg .x25).toNat < 15360 ∧
      MsEnv t ∧ MsSafeMem t ∧
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) ∧
      (∀ j < 824, j ≠ i / 2 → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) := by
  have s0 := symRun_psteps_sound rd0Sym (CodeAt.sub codeAt_read 0 3 (by decide))
    (live_take (live_ms2 601 3 (by decide) (by decide))) s hpc
    (by simp only [Result.obligsSafe, rd0Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
  set t1 := rd0Sym.res.toState s with ht1
  have r1 : RegsPreserved [.x1] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ p, t1.getMem p = if p = 0xfffd60#64 then BitVec.ofNat 64 idx else if p = 0xfffd78#64 then s.getReg .x1 else s.getMem p := fun p => by
    simp only [ht1, Result.toState, SymState.toState_getMem, rd0Sym.res, memEval, Addr.eval, E.eval, e.sp, h10]; rfl
  have hmt1 : MsSafeMem t1 := m.of_scratch (fun p hp => by
    rw [m1, if_neg (by intro he; rw [he] at hp; simp at hp), if_neg (by intro he; rw [he] at hp; simp at hp)])
  obtain ⟨t2, sBase, p2, h13_2, r2, m2⟩ := base_psteps hi1 hi2
    (by simp only [ht1, Result.toState_pc, rd0Sym.res, E.eval]; decide) hmt1
    ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
  have p2' : t2.pc = MS 604 := by
    have h1_1 : t1.getReg .x1 = MS 604 := by simp only [ht1, Result.toState_getReg, rd0Sym.res, RegFile.get, E.eval]; decide
    rw [p2, h1_1]; decide
  have s1 := symRun_psteps_sound rd1Sym (CodeAt.sub codeAt_read 3 2 (by decide))
    (live_take (live_ms2 604 2 (by decide) (by decide))) t2 p2' trivial (by decide +kernel)
  set t3 := rd1Sym.res.toState t2 with ht3
  have r3 : RegsPreserved [.x31] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ p, t3.getMem p = t1.getMem p := fun p => (SymState.memEq_of_nil rfl t2 _ p).trans (m2 p)
  have h8_2 : t2.getReg .x8 = BitVec.ofNat 64 i := (r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)
  have h20_2 : t2.getReg .x20 = 412#64 := (r2 .x20 (by decide)).trans ((r1 .x20 (by decide)).trans e.x20)
  have he3 : MsEnv t3 := e.of_preserved (clob := [.x1, .x5, .x6, .x13, .x31])
    (fun r hr => (r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hat3 : AtNode i t3 := ⟨(r3 .x8 (by decide)).trans h8_2, (r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))⟩
  obtain ⟨t4, k4, s4, p4, h31_4, r4, m4⟩ :
      ∃ t4 k4, PSteps kgGuestImage LivePC t3 k4 k4 t4 ∧ t4.pc = MS 607 ∧
        (t4.getReg .x31).toNat ≤ maskOf i ∧ RegsPreserved [.x1, .x31] t3 t4 ∧ (∀ p, t4.getMem p = t1.getMem p) := by
    by_cases htip : 412 ≤ i
    · have p3 : t3.pc = MS 607 := by
        have hge : (BitVec.ofNat 64 i).ult 412#64 = false := by rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
        simp only [ht3, Result.toState_pc, rd1Sym.res, E.eval, CmpOp.eval, h8_2, h20_2, hge]; decide
      exact ⟨t3, 0, PSteps.refl t3, p3, by simp only [ht3, Result.toState_getReg, rd1Sym.res, RegFile.get, E.eval, show (0#64 : Word).toNat = 0 from rfl]; omega,
        fun _ _ => rfl, m3⟩
    · have p3 : t3.pc = MS 606 := by
        have hge : (BitVec.ofNat 64 i).ult 412#64 = true := by rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
        simp only [ht3, Result.toState_pc, rd1Sym.res, E.eval, CmpOp.eval, h8_2, h20_2, hge]; decide
      have s2 := symRun_psteps_sound rd2Sym (CodeAt.sub codeAt_read 5 1 (by decide))
        (live_take (live_ms2 606 1 (by decide) (by decide))) t3 p3 trivial (by decide +kernel)
      set t3a := rd2Sym.res.toState t3 with ht3a
      have r3a : RegsPreserved [.x1] t3 t3a := SymState.regsPreserved rfl t3 _
      have m3a : ∀ p, t3a.getMem p = t1.getMem p := fun p => (SymState.memEq_of_nil rfl t3 _ p).trans (m3 p)
      obtain ⟨t3b, k3b, _, sF3, p3b, h31b, r3b, m3b⟩ := fix3_psteps hi1 hi2
        (by simp only [ht3a, Result.toState_pc, rd2Sym.res, E.eval]; decide)
        (he3.of_preserved r3a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hmt1.of_mem_eq m3a) ⟨(r3a .x8 (by decide)).trans hat3.1, (r3a .x9 (by decide)).trans hat3.2⟩
      have p3b' : t3b.pc = MS 607 := by
        have h1a : t3a.getReg .x1 = MS 607 := by simp only [ht3a, Result.toState_getReg, rd2Sym.res, RegFile.get, E.eval]; decide
        rw [p3b, h1a]; decide
      exact ⟨t3b, 1 + k3b, s2.trans sF3, p3b', by rw [h31b, wof]; exact Nat.mod_le _ _,
        fun r hr => (r3b r (not_mem_of_sub hr (by decide))).trans (r3a r (not_mem_of_sub hr (by decide))),
        fun p => (m3b p).trans (m3a p)⟩
  have s3 := symRun_psteps_sound rd3Sym (CodeAt.sub codeAt_read 6 2 (by decide))
    (live_take (live_ms2 607 2 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
  set t5 := rd3Sym.res.toState t4 with ht5
  have r5 : RegsPreserved [.x1, .x14] t4 t5 := SymState.regsPreserved rfl t4 _
  have m5 : ∀ p, t5.getMem p = t1.getMem p := fun p => (SymState.memEq_of_nil rfl t4 _ p).trans (m4 p)
  have he5 : MsEnv t5 := he3.of_preserved (clob := [.x1, .x14, .x31])
    (fun r hr => (r5 r (not_mem_of_sub hr (by decide))).trans (r4 r (not_mem_of_sub hr (by decide))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hat5 : AtNode i t5 := ⟨(r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans hat3.1),
    (r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans hat3.2)⟩
  obtain ⟨t6, k6, _, sF8, p6, h15_6, r6, m6⟩ := fix8_psteps hi1 hi2
    (by simp only [ht5, Result.toState_pc, rd3Sym.res, E.eval]; decide) he5 (hmt1.of_mem_eq m5) hat5
  have p6' : t6.pc = MS 609 := by
    have h1_5 : t5.getReg .x1 = MS 609 := by simp only [ht5, Result.toState_getReg, rd3Sym.res, RegFile.get, E.eval]; decide
    rw [p6, h1_5]; decide
  have s4' := symRun_psteps_sound rd4Sym (CodeAt.sub codeAt_read 8 1 (by decide))
    (live_take (live_ms2 609 1 (by decide) (by decide))) t6 p6' trivial (by decide +kernel)
  set t7 := rd4Sym.res.toState t6 with ht7
  have r7 : RegsPreserved [.x1] t6 t7 := SymState.regsPreserved rfl t6 _
  have m7 : ∀ p, t7.getMem p = t1.getMem p := fun p => (SymState.memEq_of_nil rfl t6 _ p).trans ((m6 p).trans (m5 p))
  have he7 : MsEnv t7 := he5.of_preserved (clob := [.x1, .x15, .x28])
    (fun r hr => (r7 r (not_mem_of_sub hr (by decide))).trans (r6 r (not_mem_of_sub hr (by decide))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hat7 : AtNode i t7 := ⟨(r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans hat5.1),
    (r7 .x9 (by decide)).trans ((r6 .x9 (by decide)).trans hat5.2)⟩
  obtain ⟨t8, k8, _, sLk, p8, hx30_8a, hx30_8b, he8, hm8, r8, m8_out⟩ := link_psteps hi1 hi2 hidx
    (by simp only [ht7, Result.toState_pc, rd4Sym.res, E.eval]; decide) he7 (hmt1.of_mem_eq m7) hat7
    ((r7 .x10 (by decide)).trans ((r6 .x10 (by decide)).trans ((r5 .x10 (by decide)).trans ((r4 .x10 (by decide)).trans
      ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)))))))
    ((r7 .x13 (by decide)).trans ((r6 .x13 (by decide)).trans ((r5 .x13 (by decide)).trans ((r4 .x13 (by decide)).trans
      ((r3 .x13 (by decide)).trans h13_2)))))
    (Or.inl ((r7 .x14 (by decide)).trans ((r6 .x14 (by decide)).trans rfl)))
    (Or.inl ((r7 .x15 (by decide)).trans h15_6))
    (by rw [(r7 .x31 (by decide)).trans ((r6 .x31 (by decide)).trans ((r5 .x31 (by decide)).trans rfl))]; exact h31_4)
  have p8' : t8.pc = MS 610 := by
    have h1_7 : t7.getReg .x1 = MS 610 := by simp only [ht7, Result.toState_getReg, rd4Sym.res, RegFile.get, E.eval]; decide
    rw [p8, h1_7]; decide
  have s5 := symRun_psteps_sound rd5Sym (CodeAt.sub codeAt_read 9 2 (by decide))
    (live_take (live_ms2 610 2 (by decide) (by decide))) t8 p8' trivial (by decide +kernel)
  set t9 := rd5Sym.res.toState t8 with ht9
  have r9 : RegsPreserved [.x5, .x7] t8 t9 := SymState.regsPreserved rfl t8 _
  have m9 : ∀ p, t9.getMem p = t8.getMem p := SymState.memEq_of_nil rfl t8 _
  have he9 : MsEnv t9 := he8.of_preserved r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hat9 : AtNode i t9 := ⟨(r9 .x8 (by decide)).trans ((r8 .x8 (by decide)).trans hat7.1),
    (r9 .x9 (by decide)).trans ((r8 .x9 (by decide)).trans hat7.2)⟩
  obtain ⟨t10, k10, _, sF5, p10, h6_10, r10, m10⟩ := fix5_psteps hi1 hi2
    (by simp only [ht9, Result.toState_pc, rd5Sym.res, E.eval]; decide) he9 (hm8.of_mem_eq m9) hat9
  have p10' : t10.pc = MS 612 := by
    have h7_9 : t9.getReg .x7 = MS 612 := by simp only [ht9, Result.toState_getReg, rd5Sym.res, RegFile.get, E.eval]; decide
    rw [p10, h7_9]; decide
  have hrb := row_bounds.2.1 i hi1 hi2
  have hrb_sib := row_bounds.2.1 (i ^^^ 1) hrb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h5_10 : t10.getReg .x5 = BitVec.ofNat 64 (i ^^^ 1) := by
    have h5_9 : t9.getReg .x5 = BitVec.ofNat 64 i ^^^ 1#64 := by
      simp only [ht9, Result.toState_getReg, rd5Sym.res, RegFile.get, E.eval, BinOp.eval, (r8 .x8 (by decide)).trans hat7.1]
    rw [(r10 .x5 (by decide)).trans h5_9]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor, wof]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]
  have h15_10 : t10.getReg .x15 = lbBaseOf i := (r10 .x15 (by decide)).trans ((r9 .x15 (by decide)).trans ((r8 .x15 (by decide)).trans ((r7 .x15 (by decide)).trans h15_6)))
  have h30_10 : t10.getReg .x30 = t8.getReg .x30 := (r10 .x30 (by decide)).trans (r9 .x30 (by decide))
  have hsh_mod : (BitVec.ofNat 64 (shiftOf i)).toNat % 64 = shiftOf i := by simp only [wof]; omega
  set sibBkt : Word := (BitVec.ofNat 64 (i ^^^ 1) <<< shiftOf i) + lbBaseOf i + t8.getReg .x30
  have hsibBkt : sibBkt.toNat % 8 = 0 ∧ 0x5b8000 ≤ sibBkt.toNat ∧ sibBkt.toNat < 0xdd3000 := by
    have hbase : (BitVec.ofNat 64 (i ^^^ 1) <<< shiftOf i) + lbBaseOf i = lbOf (i ^^^ 1) := by
      unfold lbOf; rw [hrb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, BitVec.add_comm]
    have hto : sibBkt.toNat = (lbOf (i ^^^ 1)).toNat + (t8.getReg .x30).toNat := by
      simp only [sibBkt, hbase, wadd]; omega
    have hmk_eq : maskOf (i ^^^ 1) = maskOf i := hrb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have h2_10 : t10.getReg .x2 = 0xfffcf0#64 := (r10 .x2 (by decide)).trans he9.sp
  have h8_10 : t10.getReg .x8 = BitVec.ofNat 64 i := (r10 .x8 (by decide)).trans hat9.1
  have h9_10 : t10.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) := (r10 .x9 (by decide)).trans hat9.2
  have h22_10 : t10.getReg .x22 = 0x110000#64 := (r10 .x22 (by decide)).trans he9.x22
  have hdiv2 : (BitVec.ofNat 64 i >>> 1) = BitVec.ofNat 64 (i / 2) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, wof, Nat.shiftRight_eq_div_pow]; omega
  have h32p : (BitVec.ofNat 64 (i / 2) <<< 5) = BitVec.ofNat 64 (32 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
  have hpar_lt : i / 2 < 824 := by omega
  have hst8_eq : (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hst16_eq : (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) + 16#64 = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hst24_eq : (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hobl6a : rd6aSym.res.obligsSafe t10 := by
    simp only [Result.obligsSafe, rd6aSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      h2_10, h5_10, h6_10, h8_10, h15_10, h22_10, h30_10, hsh_mod, sh_1, sh_5, hdiv2, h32p, hst8_eq, hst16_eq, hst24_eq, BitVec.add_zero]
    refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
      align8_safe (by decide) (by decide) (Or.inr (by decide)),
      by change safeAccessValid sibBkt 8 = true; exact align8_safe hsibBkt.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
  have s6a := symRun_psteps_sound rd6aSym (CodeAt.sub codeAt_read 11 16 (by decide))
    (live_take (live_ms2 612 16 (by decide) (by decide))) t10 p10' hobl6a (by decide +kernel)
  set t10a := rd6aSym.res.toState t10 with ht10a
  have r10a : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x24] t10 t10a := SymState.regsPreserved rfl t10 _
  have h2_10a : t10a.getReg .x2 = 0xfffcf0#64 := (r10a .x2 (by decide)).trans h2_10
  have h24_10a : t10a.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2)) := by
    simp only [ht10a, Result.toState_getReg, rd6aSym.res, RegFile.get, E.eval, BinOp.eval, h8_10, h22_10, sh_1, sh_5, hdiv2, h32p]
  have hobl6b : rd6bSym.res.obligsSafe t10a := by
    simp only [Result.obligsSafe, rd6bSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2_10a, h24_10a, BitVec.add_zero]
    refine ⟨align8_safe (by decide) (by decide) (Or.inr (by decide)),
      align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
  have s6b := symRun_psteps_sound rd6bSym (CodeAt.sub codeAt_read 27 3 (by decide))
    (live_take (live_ms2 628 3 (by decide) (by decide))) t10a rfl hobl6b (by decide +kernel)
  set t11 := rd6bSym.res.toState t10a with ht11
  have r10b : RegsPreserved [.x1, .x25] t10a t11 := SymState.regsPreserved rfl t10a _
  have r11 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] t10 t11 := fun r hr =>
    (r10b r (not_mem_of_sub hr (by decide))).trans (r10a r (not_mem_of_sub hr (by decide)))
  have hm10 : MsSafeMem t10 := (hm8.of_mem_eq m9).of_mem_eq m10
  have hlo_lt : (((t10.getMem sibBkt) <<< 32) >>> 32).toNat < 16384 :=
    halvesOk_lo (hm10.bkt sibBkt hsibBkt.2.1 hsibBkt.2.2 hsibBkt.1).1
  have h112_eq : t10.getMem 0xfffd60#64 = BitVec.ofNat 64 idx := by
    rw [m10, m9, m8_out _ (Or.inr (Or.inr (by decide))), m7, m1, if_pos rfl]
  have h136_eq : t10.getMem 0xfffd78#64 = s.getReg .x1 := by
    rw [m10, m9, m8_out _ (Or.inr (Or.inr (by decide))), m7, m1, if_neg (by decide), if_pos rfl]
  set v8 := t10.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 8)) + 1#64
  set v24 := ((t10.getMem sibBkt) <<< 32) >>> 32
  have hm10a : ∀ p, t10a.getMem p =
      if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 24) then v24
      else if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 16) then BitVec.ofNat 64 idx
      else if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 8) then v8
      else t10.getMem p := fun p => by
    simp only [ht10a, Result.toState, SymState.toState_getMem, rd6aSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h2_10, h5_10, h6_10, h8_10, h15_10, h22_10, h30_10, hsh_mod, sh_1, sh_5, sh_32, hdiv2, h32p, hst8_eq, hst16_eq, hst24_eq, BitVec.add_zero,
      show (0xfffcf0#64 + 112#64 : Word) = 0xfffd60#64 by decide, h112_eq, v8, v24]; rfl
  have hm11 : ∀ p, t11.getMem p =
      if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 24) then v24
      else if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 16) then BitVec.ofNat 64 idx
      else if p = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 8) then v8
      else t10.getMem p := fun p => (SymState.memEq_of_nil rfl t10a _ p).trans (hm10a p)
  have hmt11 : MsSafeMem t11 := hm10.of_set_mem fun a => by
    by_cases h1 : a = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 24)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i / 2, hpar_lt, h1, by rw [hm11, if_pos h1]; exact hlo_lt⟩))))
    · by_cases h2 : a = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 16)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i / 2, hpar_lt, h2, by rw [hm11, if_neg h1, if_pos h2]; simp only [wof]; omega⟩)))
      · by_cases h3 : a = 0x110000#64 + BitVec.ofNat 64 (32 * (i / 2) + 8)
        · exact Or.inr (Or.inr (Or.inl ⟨i / 2, hpar_lt, h3⟩))
        · exact Or.inl (by rw [hm11, if_neg h1, if_neg h2, if_neg h3])
  have hlog_div : Nat.log2 (i / 2) + 1 = Nat.log2 i := by
    have : 2 * (i / 2) = i ∨ 2 * (i / 2) + 1 = i := by omega
    have hpar_pos : 1 ≤ i / 2 := by omega
    have hpar_lt' : i / 2 < 412 := by omega
    have hrb' := row_bounds.2.2.1 (i / 2) hpar_pos hpar_lt'
    rcases this with h | h
    · exact (h ▸ hrb'.2.1).symm
    · exact (h ▸ hrb'.2.2.1).symm
  have h9_11 : t11.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 (i / 2)) := by
    rw [r10b .x9 (by decide)]
    simp only [ht10a, Result.toState_getReg, rd6aSym.res, RegFile.get, E.eval, BinOp.eval, h9_10]
    apply BitVec.eq_of_toNat_eq
    simp only [wadd, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl, show (0xffffffffffffffc0#64 : Word).toNat = 2 ^ 64 - 64 from rfl, wof]
    omega
  have hst0_eq_s : ∀ j < 824, t10.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) := fun j hj => by
    rw [m10, m9, m8_out _ (Or.inl (by simp only [wadd, wof]; omega)), m7, m1,
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
  have hx25_eq : t11.getReg .x25 = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) := by
    have h1 : t11.getReg .x25 = t10a.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2))) := by
      simp only [ht11, Result.toState_getReg, rd6bSym.res, RegFile.get, E.eval, BinOp.eval, h24_10a, BitVec.add_zero]
    rw [h1, hm10a,
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
    exact hst0_eq_s (i / 2) hpar_lt
  have h136_10a : t10a.getMem 0xfffd78#64 = s.getReg .x1 := by
    rw [hm10a,
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      h136_eq]
  refine ⟨t11, 3 + 5 + 2 + k4 + 2 + k6 + 1 + k8 + 2 + k10 + 16 + 3, 3 + 8 + 2 + k4 + 2 + k6 + 1 + k8 + 2 + k10 + 16 + 3, by omega,
    ((((((((((s0.trans sBase).trans s1).trans s4).trans s3).trans sF8).trans s4').trans sLk).trans s5).trans sF5).trans s6a).trans s6b,
    by simp only [ht11, Result.toState_pc, rd6bSym.res, E.eval, BinOp.eval, h2_10a,
        show (0xfffcf0#64 + 136#64 : Word) = 0xfffd78#64 by decide, h136_10a, not_one_64],
    ⟨by rw [r10b .x8 (by decide)]; simp only [ht10a, Result.toState_getReg, rd6aSym.res, RegFile.get, E.eval, BinOp.eval, h8_10, sh_1, hdiv2], h9_11⟩,
    (r10b .x24 (by decide)).trans h24_10a,
    hx25_eq, by rw [hx25_eq]; exact m.st0 (i / 2) hpar_lt,
    (he9.of_preserved r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_preserved r11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hmt11, ?_, ?_⟩
  · intro j hj
    rw [hm11, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
    exact hst0_eq_s j hj
  · intro j hj hne
    rw [hm11, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      m10, m9, m8_out _ (Or.inl (by simp only [wadd, wof]; omega)), m7, m1,
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
      if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]

/-! ### Part 3: Safety Proofs for All 5 `ms_search` Phases -/

private theorem sh_45 : ((45#64 : Word).toNat % 64) = 45 := by decide
private theorem sh_6  : ((6#64 : Word).toNat % 64) = 6 := by decide

private theorem lanesOk_lane0_shl3 {w : Word} (h : LanesOk w) :
    ((w <<< 48) >>> 45).toNat < 0x20000 ∧ ((w <<< 48) >>> 45).toNat % 8 = 0 := by
  have heq : (w <<< 48) >>> 45 = ((w <<< 48) >>> 48) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h1 : j < 3
    · have ha : 45 + j < 48 := by omega
      simp [h1, ha]
    · by_cases h2 : 45 + j < 64
      · have ha : ¬ (45 + j < 48) := by omega
        have hb : 48 + (j - 3) < 64 := by omega
        have hc : ¬ (48 + (j - 3) < 48) := by omega
        have hd : 45 + j - 48 = 48 + (j - 3) - 48 := by omega
        simp [h1, h2, ha, hb, hc, hd, hj]
      · have hb : ¬ (48 + (j - 3) < 64) := by omega
        simp [h1, h2, hb]
  rw [heq]
  have hl0 := lanesOk_lane0 h
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem or_one_even {i : Nat} (_hi : i < 412) :
    (BitVec.ofNat 64 (2 * i) ||| 1#64) = BitVec.ofNat 64 (2 * i + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
  cases j with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
    rw [h1, Bool.or_false]
    simp [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega, show (2 * i) / 2 = i by omega]

private theorem part3_bounds :
    (∀ j, 412 ≤ j → j < 824 → 5 ≤ roomOf j) ∧
    (∀ i, 2 ≤ i → i < 824 →
      1 ≤ Nat.log2 i ∧ Nat.log2 i ≤ 9 ∧
      (i + 1 < 824 →
        if i + 1 = 2 ^ Nat.log2 (i + 1) then
          2 ^ (Nat.log2 i + 1) = i + 1 ∧ Nat.log2 (i + 1) - 1 = Nat.log2 i
        else Nat.log2 (i + 1) = Nat.log2 i)) ∧
    ((ubOf 2).toNat % 8 = 0 ∧ 0x5b8000 ≤ (ubOf 2).toNat ∧ (ubOf 2).toNat < 0xdd3000 ∧
      ubOf 2 = (2#64 <<< (rowW 1 5).toNat) + rowW 1 7 ∧
      (ubOf 3).toNat % 8 = 0 ∧ 0x5b8000 ≤ (ubOf 3).toNat ∧ (ubOf 3).toNat + 8 * (maskOf 3 + 1) ≤ 0xdd3000 ∧
      ubOf 3 = (3#64 <<< (rowW 1 5).toNat) + rowW 1 7 ∧
      maskOf 3 = (rowW 1 3).toNat ∧ (rowW 1 5).toNat < 64) := by
  decide +kernel

-- #### 3a. `ms_epilogue` (`MS 346 .. MS 360`, 15 words -> `0x1008` -> `post_ms_safeExec`)
shrincs_block msEpiSym := symRun {} ((CODE_ms_search.drop 346).take 15) (MS 346) 20

private theorem ms_epilogue_safe {s : MachineState} {fuel : Nat}
    (hpc : s.pc = MS 346) (e : MsEnv s) (m : MsSafeMem s) :
    SafeExec kgGuestImage fuel s := by
  have s0 := symRun_psteps_sound msEpiSym (CodeAt.sub codeAt_search 346 15 (by decide))
    (live_take (live_ms1 346 15 (by decide) (by decide))) s hpc
    (by simp only [Result.obligsSafe, msEpiSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
  refine SafeExec.of_psteps s0 ?_
  set t := msEpiSym.res.toState s with ht
  have hp : t.pc = 0x1008#64 := by
    simp only [ht, Result.toState_pc, msEpiSym.res, E.eval, BinOp.eval, e.sp, BitVec.add_zero, m.ra, not_one_64]; decide
  exact post_ms_safeExec _ t hp

-- #### 3b. `ms_copy_out` (`MS 82 .. MS 115`)
def HpOk (s : MachineState) (i : Nat) : Prop :=
  ∀ j, i ≤ j → j < min (2 * i) 824 → (s.getMem (0x50000#64 + BitVec.ofNat 64 (32 * j + 24))).toNat < 16384

def ScanRowInv (s : MachineState) (i : Nat) : Prop :=
  s.getReg .x8 = BitVec.ofNat 64 i ∧
  if i = 2 ^ Nat.log2 i then
    s.getReg .x27 = BitVec.ofNat 64 i ∧ s.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * (Nat.log2 i - 1))
  else
    s.getReg .x27 = BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) ∧ s.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i)

shrincs_block msCoInit := symRun {} ((CODE_ms_search.drop 83).take 2) (MS 83) 5
shrincs_block msCoRow0 := symRun {} ((CODE_ms_search.drop 85).take 1) (MS 85) 5
shrincs_block msCoRow1 := symRun {} ((CODE_ms_search.drop 86).take 2) (MS 86) 5
shrincs_block msCoCall := symRun {} ((CODE_ms_search.drop 88).take 1) (MS 88) 5
shrincs_block msCoBody := symRun {} ((CODE_ms_search.drop 89).take 14) (MS 89) 18
shrincs_block msCoKids := symRun {} ((CODE_ms_search.drop 103).take 8) (MS 103) 12
shrincs_block msCoStep := symRun {} ((CODE_ms_search.drop 111).take 3) (MS 111) 6
shrincs_block msCoExit := symRun {} ((CODE_ms_search.drop 114).take 2) (MS 114) 5
shrincs_block msGo2Jmp := symRun {} ((CODE_ms_search.drop 82).take 1) (MS 82) 5

private theorem ms_copy_out_loop_safe :
    ∀ fuel s i, 2 ≤ i → i < 824 → s.pc = MS 85 →
      MsEnv s → MsSafeMem s → ScanRowInv s i → HpOk s i →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i hi1 hi2 hpc e m hrow hhp
    cases fuel with
    | zero => trivial
    | succ f =>
      have hpb := part3_bounds.2.1 i hi1 hi2
      have sR0 := symRun_psteps_sound msCoRow0 (CodeAt.sub codeAt_search 85 1 (by decide))
        (live_take (live_ms1 85 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sR0 ?_
      set t0 := msCoRow0.res.toState s with ht0
      have r0 : ∀ r, t0.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m0 : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨t1, k1, sR1, p1, hat1, h27_1, r1, m1⟩ :
          ∃ t1 k1, PSteps kgGuestImage LivePC t0 k1 k1 t1 ∧ t1.pc = MS 88 ∧
            AtNode i t1 ∧ t1.getReg .x27 = BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) ∧
            RegsPreserved [.x9, .x27] s t1 ∧ (∀ a, t1.getMem a = s.getMem a) := by
        by_cases hpow : i = 2 ^ Nat.log2 i
        · have hinv := hrow.2; rw [if_pos hpow] at hinv
          have p0 : t0.pc = MS 86 := by
            simp only [ht0, Result.toState_pc, msCoRow0.res, E.eval, CmpOp.eval, hrow.1, hinv.1, bne_self_eq_false]; decide
          have s1 := symRun_psteps_sound msCoRow1 (CodeAt.sub codeAt_search 86 2 (by decide))
            (live_take (live_ms1 86 2 (by decide) (by decide))) t0 p0 trivial (by decide +kernel)
          set t1 := msCoRow1.res.toState t0 with ht1
          have r1' : RegsPreserved [.x9, .x27] t0 t1 := SymState.regsPreserved rfl t0 _
          refine ⟨t1, 2, s1, rfl, ⟨(r1' .x8 (by decide)).trans ((r0 .x8).trans hrow.1), ?_⟩, ?_,
            fun r hr => (r1' r hr).trans (r0 r), fun a => (SymState.memEq_of_nil rfl t0 _ a).trans (m0 a)⟩
          · simp only [ht1, Result.toState_getReg, msCoRow1.res, RegFile.get, E.eval, BinOp.eval, r0, hinv.2]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          · simp only [ht1, Result.toState_getReg, msCoRow1.res, RegFile.get, E.eval, BinOp.eval, r0, hinv.1, sh_1]
            have h2i : 2 ^ (Nat.log2 i + 1) = 2 * i := by rw [Nat.pow_succ, ← hpow]; omega
            rw [h2i]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        · have hinv := hrow.2; rw [if_neg hpow] at hinv
          have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) := by
            intro he; have := congrArg BitVec.toNat he; simp only [wof] at this
            have hlt1 : 2 ^ (Nat.log2 i + 1) ≤ 1024 := by
              have : Nat.log2 i + 1 ≤ 10 := by omega
              exact Nat.pow_le_pow_right (by decide) this
            have hlt2 : i < 2 ^ (Nat.log2 i + 1) := Nat.lt_log2_self
            omega
          have hb : (BitVec.ofNat 64 i != BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1))) = true := bne_iff_ne.mpr hne
          have p0 : t0.pc = MS 88 := by
            simp only [ht0, Result.toState_pc, msCoRow0.res, E.eval, CmpOp.eval, hrow.1, hinv.1, hb]; decide
          exact ⟨t0, 0, PSteps.refl t0, p0, ⟨(r0 .x8).trans hrow.1, (r0 .x9).trans hinv.2⟩, (r0 .x27).trans hinv.1,
            fun r _ => r0 r, m0⟩
      refine SafeExec.of_psteps sR1 ?_
      have sCall := symRun_psteps_sound msCoCall (CodeAt.sub codeAt_search 88 1 (by decide))
        (live_take (live_ms1 88 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
      refine SafeExec.of_psteps sCall ?_
      set t2 := msCoCall.res.toState t1 with ht2
      have r2 : RegsPreserved [.x1] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
      obtain ⟨t3, sBase, p3, h13_3, r3, m3⟩ := base_psteps hi1 hi2
        (by simp only [ht2, Result.toState_pc, msCoCall.res, E.eval]; decide) (m.of_mem_eq m2)
        ⟨(r2 .x8 (by decide)).trans hat1.1, (r2 .x9 (by decide)).trans hat1.2⟩
      refine SafeExec.of_psteps sBase ?_
      have p3' : t3.pc = MS 89 := by
        have h1_2 : t2.getReg .x1 = MS 89 := by simp only [ht2, Result.toState_getReg, msCoCall.res, RegFile.get, E.eval]; decide
        rw [p3, h1_2]; decide
      have m3s : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans (m2 a)
      have h8_3 : t3.getReg .x8 = BitVec.ofNat 64 i := (r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans hat1.1)
      have h19_3 : t3.getReg .x19 = 0x50000#64 := (r3 .x19 (by decide)).trans ((r2 .x19 (by decide)).trans ((r1 .x19 (by decide)).trans e.x19))
      have h20_3 : t3.getReg .x20 = 412#64 := (r3 .x20 (by decide)).trans ((r2 .x20 (by decide)).trans ((r1 .x20 (by decide)).trans e.x20))
      have h32i : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
      have hhp_i : (s.getMem (0x50000#64 + BitVec.ofNat 64 (32 * i + 24))).toNat < 16384 := hhp i le_rfl (by omega)
      set idx := (s.getMem (0x50000#64 + BitVec.ofNat 64 (32 * i + 24))).toNat
      have hidx_eq : s.getMem (0x50000#64 + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 idx :=
        BitVec.eq_of_toNat_eq (by simp only [wof, idx]; omega)
      have h24idx := shl24 idx hhp_i
      have ha0 := eb_addr_props hi1 hi2 (k := idx) (o := 0) hhp_i (Or.inl rfl)
      have ha8 := eb_addr_props hi1 hi2 (k := idx) (o := 8) hhp_i (Or.inr (Or.inl rfl))
      have ha16 := eb_addr_props hi1 hi2 (k := idx) (o := 16) hhp_i (Or.inr (Or.inr rfl))
      simp only [Nat.add_zero] at ha0
      have hhp24_eq : (0x50000#64 + BitVec.ofNat 64 (32 * i)) + 24#64 = 0x50000#64 + BitVec.ofNat 64 (32 * i + 24) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have hhp8_eq : (0x50000#64 + BitVec.ofNat 64 (32 * i)) + 8#64 = 0x50000#64 + BitVec.ofNat 64 (32 * i + 8) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have hhp16_eq : (0x50000#64 + BitVec.ofNat 64 (32 * i)) + 16#64 = 0x50000#64 + BitVec.ofNat 64 (32 * i + 16) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have he8_eq : (ebOf i + BitVec.ofNat 64 (24 * idx)) + 8#64 = ebOf i + BitVec.ofNat 64 (24 * idx + 8) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have he16_eq : (ebOf i + BitVec.ofNat 64 (24 * idx)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * idx + 16) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have hoblB : msCoBody.res.obligsSafe t3 := by
        simp only [Result.obligsSafe, msCoBody.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
          h8_3, h13_3, h19_3, sh_1, sh_3, sh_5, h32i, hhp24_eq, hhp8_eq, hhp16_eq, m3s, hidx_eq, h24idx, he8_eq, he16_eq, BitVec.add_zero]
        refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
          align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
          align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
          align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
          align8_safe ha8.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
          align8_safe ha0.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
          align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
      have sB := symRun_psteps_sound msCoBody (CodeAt.sub codeAt_search 89 14 (by decide))
        (live_take (live_ms1 89 14 (by decide) (by decide))) t3 p3' hoblB (by decide +kernel)
      refine SafeExec.of_psteps sB ?_
      set t4 := msCoBody.res.toState t3 with ht4
      have r4 : RegsPreserved [.x5, .x7, .x14, .x15, .x16, .x28, .x31] t3 t4 := SymState.regsPreserved rfl t3 _
      have hm4 : ∀ a, t4.getMem a =
          if a = 0x50000#64 + BitVec.ofNat 64 (32 * i + 16) then 0#64
          else if a = 0x50000#64 + BitVec.ofNat 64 (32 * i + 8) then s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 8))
          else if a = 0x50000#64 + BitVec.ofNat 64 (32 * i) then s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx))
          else s.getMem a := fun a => by
        simp only [ht4, Result.toState, SymState.toState_getMem, msCoBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h8_3, h13_3, h19_3, sh_1, sh_3, sh_5, h32i, hhp24_eq, hhp8_eq, hhp16_eq, m3s, hidx_eq, h24idx, he8_eq, he16_eq, BitVec.add_zero]
      have hmt4 : MsSafeMem t4 := m.of_scratch fun a ha => by
        rw [hm4,
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
      have h16_lanes : LanesOk (t4.getReg .x16) := by
        have h16 : t4.getReg .x16 = s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 16)) := by
          simp only [ht4, Result.toState_getReg, msCoBody.res, RegFile.get, E.eval, BinOp.eval,
            h8_3, h13_3, h19_3, sh_1, sh_3, sh_5, h32i, hhp24_eq, m3s, hidx_eq, h24idx, he16_eq]
        rw [h16]; exact m.ent _ ha16.2.1 ha16.2.2.1 (ha16.2.2.2.2.1 rfl)
      have he4 : MsEnv t4 :=
        e.of_preserved (clob := [.x1, .x5, .x6, .x7, .x9, .x13, .x14, .x15, .x16, .x27, .x28, .x31])
          (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans
            ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hhp4 : HpOk t4 i := fun j hj1 hj2 => by
        rw [hm4,
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
          if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
        exact hhp j hj1 hj2
      obtain ⟨t5, k5, s5, p5, he5, hm5, hhp5, r5⟩ :
          ∃ t5 k5, PSteps kgGuestImage LivePC t4 k5 k5 t5 ∧ t5.pc = MS 111 ∧
            MsEnv t5 ∧ MsSafeMem t5 ∧ HpOk t5 (i + 1) ∧ RegsPreserved [.x5, .x6] t4 t5 := by
        by_cases htip : 412 ≤ i
        · have hult : (BitVec.ofNat 64 i).ult 412#64 = false := by
            rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          have p4 : t4.pc = MS 111 := by
            simp only [ht4, Result.toState_pc, msCoBody.res, E.eval, CmpOp.eval, h8_3, h20_3, hult]; decide
          exact ⟨t4, 0, PSteps.refl t4, p4, he4, hmt4, fun j hj1 hj2 => hhp4 j (by omega) (by omega), fun _ _ => rfl⟩
        · have hult : (BitVec.ofNat 64 i).ult 412#64 = true := by
            rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
          have p4 : t4.pc = MS 103 := by
            simp only [ht4, Result.toState_pc, msCoBody.res, E.eval, CmpOp.eval, h8_3, h20_3, hult]; decide
          have h8_4 : t4.getReg .x8 = BitVec.ofNat 64 i := (r4 .x8 (by decide)).trans h8_3
          have h64i : BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (64 * i) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
          have h24k : (0x50000#64 + BitVec.ofNat 64 (64 * i)) + 24#64 = 0x50000#64 + BitVec.ofNat 64 (32 * (2 * i) + 24) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have h56k : (0x50000#64 + BitVec.ofNat 64 (64 * i)) + 56#64 = 0x50000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 24) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have hoblK : msCoKids.res.obligsSafe t4 := by
            simp only [Result.obligsSafe, msCoKids.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
              h8_4, he4.x19, sh_6, h64i, h24k, h56k]
            refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
              align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
          have sK := symRun_psteps_sound msCoKids (CodeAt.sub codeAt_search 103 8 (by decide))
            (live_take (live_ms1 103 8 (by decide) (by decide))) t4 p4 hoblK (by decide +kernel)
          set t5 := msCoKids.res.toState t4 with ht5
          have r5' : RegsPreserved [.x5, .x6] t4 t5 := SymState.regsPreserved rfl t4 _
          have hm5' : ∀ a, t5.getMem a =
              if a = 0x50000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 24) then (t4.getReg .x16 <<< 32) >>> 48
              else if a = 0x50000#64 + BitVec.ofNat 64 (32 * (2 * i) + 24) then (t4.getReg .x16 <<< 48) >>> 48
              else t4.getMem a := fun a => by
            simp only [ht5, Result.toState, SymState.toState_getMem, msCoKids.res, memEval, Addr.eval, E.eval, BinOp.eval,
              h8_4, he4.x19, sh_6, sh_32, sh_48, h64i, h24k, h56k]
          refine ⟨t5, 8, sK, rfl, he4.of_preserved r5' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hmt4.of_scratch (fun a ha => by
              rw [hm5',
                if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
                if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]),
            fun j hj1 hj2 => by
              rw [hm5']
              by_cases h1 : j = 2 * i + 1
              · subst h1; rw [if_pos rfl]; exact lanesOk_lane1 h16_lanes
              · rw [if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
                by_cases h2 : j = 2 * i
                · subst h2; rw [if_pos rfl]; exact lanesOk_lane0 h16_lanes
                · rw [if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
                  exact hhp4 j (by omega) (by omega),
            r5'⟩
      refine SafeExec.of_psteps s5 ?_
      have sSt := symRun_psteps_sound msCoStep (CodeAt.sub codeAt_search 111 3 (by decide))
        (live_take (live_ms1 111 3 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
      refine SafeExec.of_psteps sSt ?_
      set t6 := msCoStep.res.toState t5 with ht6
      have r6 : RegsPreserved [.x5, .x8] t5 t6 := SymState.regsPreserved rfl t5 _
      have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
      have h8_5 : t5.getReg .x8 = BitVec.ofNat 64 i := (r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans h8_3)
      have h9_5 : t5.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) :=
        (r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans hat1.2)))
      have h27_5 : t5.getReg .x27 = BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) :=
        (r5 .x27 (by decide)).trans ((r4 .x27 (by decide)).trans ((r3 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans h27_1)))
      have hi1_eq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have h824_eq : (412#64 : Word) <<< 1 = BitVec.ofNat 64 824 := by decide
      by_cases hlt : i + 1 < 824
      · have hult : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 824) = true := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), decide_eq_true hlt]
        have p6 : t6.pc = MS 85 := by
          simp only [ht6, Result.toState_pc, msCoStep.res, E.eval, BinOp.eval, CmpOp.eval, h8_5, he5.x20, sh_1, hi1_eq, h824_eq, hult]; decide
        have hrow6 : ScanRowInv t6 (i + 1) := by
          refine ⟨by simp only [ht6, Result.toState_getReg, msCoStep.res, RegFile.get, E.eval, BinOp.eval, h8_5, hi1_eq], ?_⟩
          have hstep := hpb.2.2 hlt
          rw [r6 .x27 (by decide), r6 .x9 (by decide), h27_5, h9_5]
          split_ifs with hp
          · rw [if_pos hp] at hstep; exact ⟨by rw [hstep.1], by rw [hstep.2]⟩
          · rw [if_neg hp] at hstep; exact ⟨by rw [hstep], by rw [hstep]⟩
        refine ih _ (by
            have h1 : msCoRow0.res.steps = 1 := rfl; have h2 : msCoCall.res.steps = 1 := rfl
            have h3 : msCoBody.res.steps = 14 := rfl; have h4 : msCoStep.res.steps = 3 := rfl
            clear * - h1 h2 h3 h4; omega) t6 (i + 1) (by omega) hlt p6
          (he5.of_preserved r6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hm5.of_mem_eq m6) hrow6 (fun j hj1 hj2 => by rw [m6]; exact hhp5 j hj1 hj2)
      · have hult : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 824) = false := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), decide_eq_false hlt]
        have p6 : t6.pc = MS 114 := by
          simp only [ht6, Result.toState_pc, msCoStep.res, E.eval, BinOp.eval, CmpOp.eval, h8_5, he5.x20, sh_1, hi1_eq, h824_eq, hult]; decide
        have sEx := symRun_psteps_sound msCoExit (CodeAt.sub codeAt_search 114 2 (by decide))
          (live_take (live_ms1 114 2 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
        refine SafeExec.of_psteps sEx ?_
        set t7 := msCoExit.res.toState t6 with ht7
        have r7 : RegsPreserved [.x10] t6 t7 := SymState.regsPreserved rfl t6 _
        have m7 : ∀ a, t7.getMem a = t5.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans (m6 a)
        exact ms_epilogue_safe (by simp only [ht7, Result.toState_pc, msCoExit.res, E.eval]; decide)
          ((he5.of_preserved r6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_preserved
            r7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hm5.of_mem_eq m7)

private theorem ms_copy_out_safe {s : MachineState} {fuel : Nat}
    (hpc : s.pc = MS 82) (e : MsEnv s) (m : MsSafeMem s) (hhp : HpOk s 2) :
    SafeExec kgGuestImage fuel s := by
  have sJ := symRun_psteps_sound msGo2Jmp (CodeAt.sub codeAt_search 82 1 (by decide))
    (live_take (live_ms1 82 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  refine SafeExec.of_psteps sJ ?_
  set t1 := msGo2Jmp.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t2, sG2, p2, h9_2, e2, m2, _, m2eq⟩ := go2_psteps
    (by simp only [ht1, Result.toState_pc, msGo2Jmp.res, E.eval]; decide)
    (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
  refine SafeExec.of_psteps sG2 ?_
  have sIn := symRun_psteps_sound msCoInit (CodeAt.sub codeAt_search 83 2 (by decide))
    (live_take (live_ms1 83 2 (by decide) (by decide))) t2 p2 trivial (by decide +kernel)
  refine SafeExec.of_psteps sIn ?_
  set t3 := msCoInit.res.toState t2 with ht3
  have r3 : RegsPreserved [.x8, .x27] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans ((m2eq a).trans (m1 a))
  refine ms_copy_out_loop_safe _ t3 2 le_rfl (by decide) rfl
    (e2.of_preserved r3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (m2.of_mem_eq (SymState.memEq_of_nil rfl t2 _))
    ⟨rfl, by rw [if_pos (by decide)]; exact ⟨rfl, (r3 .x9 (by decide)).trans (by rw [h9_2]; decide)⟩⟩
    (fun j hj1 hj2 => by rw [m3]; exact hhp j hj1 hj2)

-- #### 3c. `ms_root_pair` (`MS 313 .. MS 345`)
shrincs_block msRpPre   := symRun {} ((CODE_ms_search.drop 313).take 7) (MS 313) 10
shrincs_block msRpBr    := symRun {} ((CODE_ms_search.drop 320).take 2) (MS 320) 5
shrincs_block msRpCall  := symRun {} ((CODE_ms_search.drop 322).take 3) (MS 322) 6
shrincs_block msRpBodyA := symRun {} ((CODE_ms_search.drop 325).take 17) (MS 325) 22
shrincs_block msRpBodyB := symRun {} ((CODE_ms_search.drop 342).take 3) (MS 342) 6
shrincs_block msRpWin   := symRun {} ((CODE_ms_search.drop 345).take 1) (MS 345) 5

private theorem ms_root_pair_loop_safe :
    ∀ fuel s, s.pc = MS 320 → MsEnv s → MsSafeMem s → AtNode 1 s → (s.getReg .x27).toNat < 16384 →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s hpc e m hat h27
    cases fuel with
    | zero => trivial
    | succ f =>
      have sBr := symRun_psteps_sound msRpBr (CodeAt.sub codeAt_search 320 2 (by decide))
        (live_take (live_ms1 320 2 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := msRpBr.res.toState s with ht1
      have r1 : RegsPreserved [.x10] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases hz : s.getReg .x27 = 0#64
      · have p1 : t1.pc = MS 346 := by
          simp only [ht1, Result.toState_pc, msRpBr.res, E.eval, CmpOp.eval, hz]; decide
        exact ms_epilogue_safe p1 (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m1)
      · have hne : (s.getReg .x27 == 0#64) = false := beq_false_of_ne hz
        have p1 : t1.pc = MS 322 := by
          simp only [ht1, Result.toState_pc, msRpBr.res, E.eval, CmpOp.eval, hne]; decide
        have h27_pos : 0 < (s.getReg .x27).toNat := by by_contra h0; exact hz (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
        set a := (s.getReg .x27).toNat - 1
        have ha_eq : s.getReg .x27 + 0xffffffffffffffff#64 = BitVec.ofNat 64 a := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, a]; omega
        have sC := symRun_psteps_sound msRpCall (CodeAt.sub codeAt_search 322 3 (by decide))
          (live_take (live_ms1 322 3 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sC ?_
        set t2 := msRpCall.res.toState t1 with ht2
        have r2 : RegsPreserved [.x1, .x10, .x11] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        obtain ⟨t3, sK, p3, h10_3, _, r3, m3⟩ := kids_psteps (i := 1) (a := a) (b := 0) le_rfl (by decide)
          (by simp only [ht2, Result.toState_pc, msRpCall.res, E.eval]; decide) (m.of_mem_eq m2)
          ⟨(r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2)⟩
          (by simp only [ht2, Result.toState_getReg, msRpCall.res, RegFile.get, E.eval, BinOp.eval, r1 .x27 (by decide), ha_eq]) rfl
        refine SafeExec.of_psteps sK ?_
        have p3' : t3.pc = MS 325 := by
          have h1_2 : t2.getReg .x1 = MS 325 := by simp only [ht2, Result.toState_getReg, msRpCall.res, RegFile.get, E.eval]; decide
          rw [p3, h1_2]; decide
        have m3s : ∀ p, t3.getMem p = s.getMem p := fun p => (m3 p).trans (m2 p)
        have h9_3 : t3.getReg .x9 = 0xfffd80#64 :=
          ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))).trans (by decide)
        have h19_3 : t3.getReg .x19 = 0x50000#64 := (r3 .x19 (by decide)).trans ((r2 .x19 (by decide)).trans ((r1 .x19 (by decide)).trans e.x19))
        have h27_3 : t3.getReg .x27 = s.getReg .x27 := (r3 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans (r1 .x27 (by decide)))
        simp only [Nat.mul_one] at h10_3
        have ha0 := eb_addr_props (i := 2) (by decide) (by decide) (k := a) (o := 0) (by omega) (Or.inl rfl)
        have ha16 := eb_addr_props (i := 2) (by decide) (by decide) (k := a) (o := 16) (by omega) (Or.inr (Or.inr rfl))
        simp only [Nat.add_zero] at ha0
        have hrb3 := part3_bounds.2.2
        have hm88 : s.getMem (0xfffd80#64 + 88#64) = rowW 1 3 := by
          simpa using m.row_next_get (d := 0) (j := 3) (by decide) (by decide)
        have hm104 : s.getMem (0xfffd80#64 + 104#64) = rowW 1 5 := by
          simpa using m.row_next_get (d := 0) (j := 5) (by decide) (by decide)
        have hm120 : s.getMem (0xfffd80#64 + 120#64) = rowW 1 7 := by
          simpa using m.row_next_get (d := 0) (j := 7) (by decide) (by decide)
        have hsh_mod : (rowW 1 5).toNat % 64 = (rowW 1 5).toNat := Nat.mod_eq_of_lt hrb3.2.2.2.2.2.2.2.2.2
        set off3 : Word := ((s.getMem (ebOf 2 + BitVec.ofNat 64 (24 * a))) &&& rowW 1 3) <<< 3
        have hoff3 : off3.toNat ≤ 8 * maskOf 3 ∧ off3.toNat % 8 = 0 := by
          have h1 : ((s.getMem (ebOf 2 + BitVec.ofNat 64 (24 * a))) &&& rowW 1 3).toNat ≤ maskOf 3 := by
            rw [hrb3.2.2.2.2.2.2.2.2.1]; exact bv_and_le_right _ _
          have hmk : maskOf 3 < 0xdd3000 / 8 := by omega
          simp only [off3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        set bkt3 : Word := ubOf 3 + off3
        have hbkt3 : bkt3.toNat % 8 = 0 ∧ 0x5b8000 ≤ bkt3.toNat ∧ bkt3.toNat < 0xdd3000 := by
          have hto : bkt3.toNat = (ubOf 3).toNat + off3.toNat := by simp only [bkt3, wadd]; omega
          omega
        have hub3_eq : (3#64 <<< (rowW 1 5).toNat) + rowW 1 7 = ubOf 3 := hrb3.2.2.2.2.2.2.2.1.symm
        have hoblBA : msRpBodyA.res.obligsSafe t3 := by
          simp only [Result.obligsSafe, msRpBodyA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            h10_3, h9_3, h19_3, m3s, hm88, hm104, hm120, hsh_mod, sh_3, hub3_eq, BitVec.add_zero]
          refine ⟨align8_safe (by decide) (by decide) (Or.inl (by decide)),
            align8_safe (by decide) (by decide) (Or.inl (by decide)),
            by change safeAccessValid bkt3 8 = true; exact align8_safe hbkt3.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe (by decide) (by decide) (Or.inr (by decide)),
            align8_safe (by decide) (by decide) (Or.inr (by decide)),
            align8_safe (by decide) (by decide) (Or.inr (by decide)),
            align8_safe ha0.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
        have sBA := symRun_psteps_sound msRpBodyA (CodeAt.sub codeAt_search 325 17 (by decide))
          (live_take (live_ms1 325 17 (by decide) (by decide))) t3 p3' hoblBA (by decide +kernel)
        refine SafeExec.of_psteps sBA ?_
        set t4 := msRpBodyA.res.toState t3 with ht4
        have r4 : RegsPreserved [.x5, .x6, .x11, .x30, .x31] t3 t4 := SymState.regsPreserved rfl t3 _
        set w5 := ((s.getMem bkt3) <<< 32) >>> 32
        have hw5_lt : w5.toNat < 16384 := halvesOk_lo (m.bkt bkt3 hbkt3.2.1 hbkt3.2.2 hbkt3.1).1
        have hm4 : ∀ p, t4.getMem p =
            if p = 0x50058#64 then BitVec.ofNat 64 a
            else if p = 0x50078#64 then w5 + 0xffffffffffffffff#64
            else s.getMem p := fun p => by
          simp only [ht4, Result.toState, SymState.toState_getMem, msRpBodyA.res, memEval, Addr.eval, E.eval, BinOp.eval,
            h10_3, h9_3, h19_3, h27_3, m3s, hm88, hm104, hm120, hsh_mod, sh_3, sh_32, hub3_eq, ha_eq, BitVec.add_zero, w5]
          rfl
        have hmt4 : MsSafeMem t4 := m.of_scratch fun p hp => by
          rw [hm4, if_neg (by intro he; rw [he] at hp; simp at hp), if_neg (by intro he; rw [he] at hp; simp at hp)]
        have h10_4 : t4.getReg .x10 = ebOf 2 + BitVec.ofNat 64 (24 * a) := (r4 .x10 (by decide)).trans h10_3
        have h5_4 : t4.getReg .x5 = w5 := by
          simp only [ht4, Result.toState_getReg, msRpBodyA.res, RegFile.get, E.eval, BinOp.eval,
            h10_3, h9_3, m3s, hm88, hm104, hm120, hsh_mod, sh_3, sh_32, hub3_eq, BitVec.add_zero, w5]; rfl
        have h16eq : (ebOf 2 + BitVec.ofNat 64 (24 * a)) + 16#64 = ebOf 2 + BitVec.ofNat 64 (24 * a + 16) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have sBB := symRun_psteps_sound msRpBodyB (CodeAt.sub codeAt_search 342 3 (by decide))
          (live_take (live_ms1 342 3 (by decide) (by decide))) t4 rfl
          (by simp only [Result.obligsSafe, msRpBodyB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_4, h16eq]
              exact align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sBB ?_
        set t5 := msRpBodyB.res.toState t4 with ht5
        have r5 : RegsPreserved [.x27] t4 t5 := SymState.regsPreserved rfl t4 _
        have m5 : ∀ p, t5.getMem p = t4.getMem p := SymState.memEq_of_nil rfl t4 _
        have he5 : MsEnv t5 :=
          e.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11, .x27, .x28, .x29, .x30, .x31])
            (fun r hr => (r5 r (not_mem_of_sub hr (by decide))).trans ((r4 r (not_mem_of_sub hr (by decide))).trans
              ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        by_cases hw5z : w5 = 0#64
        · have p5 : t5.pc = MS 320 := by
            simp only [ht5, Result.toState_pc, msRpBodyB.res, E.eval, CmpOp.eval, h5_4, hw5z]; decide
          have h27_5 : (t5.getReg .x27).toNat < 16384 := by
            have hev : t5.getReg .x27 = (t4.getMem (ebOf 2 + BitVec.ofNat 64 (24 * a + 16))) >>> 48 := by
              simp only [ht5, Result.toState_getReg, msRpBodyB.res, RegFile.get, E.eval, BinOp.eval, h10_4, h16eq, sh_48]
            rw [hev]; exact lanesOk_lane3 (hmt4.ent _ ha16.2.1 ha16.2.2.1 (ha16.2.2.2.2.1 rfl))
          refine ih _ (by
              have h1 : msRpBr.res.steps = 2 := rfl; have h2 : msRpCall.res.steps = 3 := rfl
              have h3 : msRpBodyA.res.steps = 17 := rfl; have h4 : msRpBodyB.res.steps = 3 := rfl
              clear * - h1 h2 h3 h4; omega) t5 p5 he5 (hmt4.of_mem_eq m5)
            ⟨(r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans ((r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)))),
             (r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))))⟩
            h27_5
        · have hw5ne : (w5 == 0#64) = false := beq_false_of_ne hw5z
          have p5 : t5.pc = MS 345 := by
            simp only [ht5, Result.toState_pc, msRpBodyB.res, E.eval, CmpOp.eval, h5_4, hw5ne]; decide
          have sW := symRun_psteps_sound msRpWin (CodeAt.sub codeAt_search 345 1 (by decide))
            (live_take (live_ms1 345 1 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
          refine SafeExec.of_psteps sW ?_
          set t6 := msRpWin.res.toState t5 with ht6
          have r6 : ∀ r, t6.getReg r = t5.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t5 _ r (by simp)
          have m6 : ∀ p, t6.getMem p = t4.getMem p := fun p => (SymState.memEq_of_nil rfl t5 _ p).trans (m5 p)
          have hw5_pos : 0 < w5.toNat := by by_contra h0; exact hw5z (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
          refine ms_copy_out_safe (by simp only [ht6, Result.toState_pc, msRpWin.res, E.eval]; decide)
            (he5.of_regs (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _)) (hmt4.of_mem_eq m6) ?_
          intro j hj1 hj2
          have hj : j = 2 ∨ j = 3 := by omega
          rcases hj with rfl | rfl
          · rw [m6, hm4, if_pos (by decide)]; simp only [wof]; omega
          · rw [m6, hm4, if_neg (by decide), if_pos (by decide)]; simp only [wadd, wof]; omega

private theorem ms_root_pair_safe {s : MachineState} {fuel : Nat}
    (hpc : s.pc = MS 313) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode 1 s)
    (h6 : s.getReg .x6 = rowW 1 5) :
    SafeExec kgGuestImage fuel s := by
  have hrb3 := part3_bounds.2.2
  have h9 : s.getReg .x9 = 0xfffd80#64 := hat.2.trans (by decide)
  have hm120 : s.getMem (0xfffd80#64 + 120#64) = rowW 1 7 := by
    simpa using m.row_next_get (d := 0) (j := 7) (by decide) (by decide)
  have hsh_mod : (rowW 1 5).toNat % 64 = (rowW 1 5).toNat := Nat.mod_eq_of_lt hrb3.2.2.2.2.2.2.2.2.2
  have h2_eq : (1#64 : Word) <<< 1 = 2#64 := by decide
  have hub2_eq : (2#64 <<< (rowW 1 5).toNat) + rowW 1 7 = ubOf 2 := hrb3.2.2.2.1.symm
  have hoblP : msRpPre.res.obligsSafe s := by
    simp only [Result.obligsSafe, msRpPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      hat.1, h9, h6, hm120, sh_1, h2_eq, hsh_mod, hub2_eq, BitVec.add_zero]
    refine ⟨align8_safe hrb3.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
      align8_safe (by decide) (by decide) (Or.inr (by decide))⟩
  have sP := symRun_psteps_sound msRpPre (CodeAt.sub codeAt_search 313 7 (by decide))
    (live_take (live_ms1 313 7 (by decide) (by decide))) s hpc hoblP (by decide +kernel)
  refine SafeExec.of_psteps sP ?_
  set t1 := msRpPre.res.toState s with ht1
  have r1 : RegsPreserved [.x5, .x6, .x27] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h27_1 : (t1.getReg .x27).toNat < 16384 := by
    have hev : t1.getReg .x27 = ((s.getMem (ubOf 2)) <<< 32) >>> 32 := by
      simp only [ht1, Result.toState_getReg, msRpPre.res, RegFile.get, E.eval, BinOp.eval,
        hat.1, h9, h6, hm120, sh_1, sh_32, h2_eq, hsh_mod, hub2_eq, BitVec.add_zero]
    rw [hev]; exact halvesOk_lo (m.bkt (ubOf 2) hrb3.2.1 hrb3.2.2.1 hrb3.1).1
  exact ms_root_pair_loop_safe _ t1 rfl
    (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (m.of_mem_eq m1) ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩ h27_1

-- #### 3d. `ms_ub_phase` (`MS 271 .. MS 304`)
shrincs_block msUb0   := symRun {} ((CODE_ms_search.drop 271).take 1) (MS 271) 5
shrincs_block msUb1   := symRun {} ((CODE_ms_search.drop 272).take 1) (MS 272) 5
shrincs_block msUb2   := symRun {} ((CODE_ms_search.drop 273).take 2) (MS 273) 5
shrincs_block msUb3   := symRun {} ((CODE_ms_search.drop 275).take 1) (MS 275) 5
shrincs_block msUb4   := symRun {} ((CODE_ms_search.drop 276).take 3) (MS 276) 6
shrincs_block msUb5   := symRun {} ((CODE_ms_search.drop 279).take 2) (MS 279) 5
shrincs_block msUb6   := symRun {} ((CODE_ms_search.drop 281).take 3) (MS 281) 6
shrincs_block msUbZr  := symRun {} ((CODE_ms_search.drop 284).take 3) (MS 284) 6
shrincs_block msUb7   := symRun {} ((CODE_ms_search.drop 287).take 2) (MS 287) 5
shrincs_block msUb8   := symRun {} ((CODE_ms_search.drop 289).take 3) (MS 289) 6
shrincs_block msUbL0  := symRun {} ((CODE_ms_search.drop 292).take 1) (MS 292) 5
shrincs_block msUbL1  := symRun {} ((CODE_ms_search.drop 293).take 9) (MS 293) 12
shrincs_block msUbL2  := symRun {} ((CODE_ms_search.drop 302).take 1) (MS 302) 5
shrincs_block msUbL3  := symRun {} ((CODE_ms_search.drop 303).take 1) (MS 303) 5

private theorem ms_ub_zero_loop_safe :
    ∀ fuel s i cur lim, 2 ≤ i → i < 824 → cur ≤ lim → lim ≤ maskOf i →
      s.pc = MS 284 → MsEnv s → MsSafeMem s →
      s.getReg .x5 = ubOf i + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x6 = ubOf i + BitVec.ofNat 64 (8 * lim) →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 287 → MsEnv t → MsSafeMem t →
        RegsPreserved [.x5] s t →
        (∀ a : Word, ¬ (0x5b8000 ≤ a.toNat ∧ a.toNat < 0xdd3000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i cur lim hi1 hi2 hcl hlm hpc e m h5 h6 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i hi1 hi2
      have h5_to : (ubOf i + BitVec.ofNat 64 (8 * cur)).toNat = (ubOf i).toNat + 8 * cur := by simp only [wadd, wof]; omega
      have h5_add : (ubOf i + BitVec.ofNat 64 (8 * cur) + 8#64).toNat = (ubOf i).toNat + 8 * (cur + 1) := by simp only [wadd, wof]; omega
      have h6_to : (ubOf i + BitVec.ofNat 64 (8 * lim)).toNat = (ubOf i).toNat + 8 * lim := by simp only [wadd, wof]; omega
      have sZ := symRun_psteps_sound msUbZr (CodeAt.sub codeAt_search 284 3 (by decide))
        (live_take (live_ms1 284 3 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, msUbZr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h5, BitVec.add_zero]
            exact align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sZ ?_
      set t1 := msUbZr.res.toState s with ht1
      have r1 : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
      have hm1 : ∀ a, t1.getMem a = if a = ubOf i + BitVec.ofNat 64 (8 * cur) then 0#64 else s.getMem a := fun a => by
        simp only [ht1, Result.toState, SymState.toState_getMem, msUbZr.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
      have hmt1 : MsSafeMem t1 := m.of_set_bkt (by omega) (by omega) bktWordOk_zero hm1
      have h5_1 : t1.getReg .x5 = ubOf i + BitVec.ofNat 64 (8 * (cur + 1)) := by
        simp only [ht1, Result.toState_getReg, msUbZr.res, RegFile.get, E.eval, BinOp.eval, h5]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      by_cases hmore : cur + 1 ≤ lim
      · have hult : (ubOf i + BitVec.ofNat 64 (8 * lim)).ult (ubOf i + BitVec.ofNat 64 (8 * cur) + 8#64) = false := by
          rw [BitVec.ult, h6_to, h5_add, decide_eq_false (by omega)]
        have p1 : t1.pc = MS 284 := by
          simp only [ht1, Result.toState_pc, msUbZr.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hult]; decide
        refine ih _ (by have h1 : msUbZr.res.steps = 3 := rfl; clear * - h1; omega) t1 i (cur + 1) lim hi1 hi2 hmore hlm p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 h5_1 ((r1 .x6 (by decide)).trans h6) ?_
        intro fuel' t hfl' hpt et mt rt hmt_out
        exact hcont fuel' t (by omega) hpt et mt (fun r hr => (rt r hr).trans (r1 r hr))
          (fun a ha => (hmt_out a ha).trans (by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)]))
      · have hult : (ubOf i + BitVec.ofNat 64 (8 * lim)).ult (ubOf i + BitVec.ofNat 64 (8 * cur) + 8#64) = true := by
          rw [BitVec.ult, h6_to, h5_add, decide_eq_true (by omega)]
        have p1 : t1.pc = MS 287 := by
          simp only [ht1, Result.toState_pc, msUbZr.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hult]; decide
        exact hcont _ t1 (by have h1 : msUbZr.res.steps = 3 := rfl; clear * - h1; omega) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 r1 (fun a ha => by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)])

private theorem ms_ub_link_loop_safe :
    ∀ fuel s i cur np, 2 ≤ i → i < 824 → cur ≤ np → np ≤ 7260 →
      s.pc = MS 292 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x11 = 0x130000#64 + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x12 = 0x130000#64 + BitVec.ofNat 64 (8 * np) →
      s.getReg .x13 = ebOf i → s.getReg .x14 = 48#64 → s.getReg .x15 = ubBaseOf i →
      (s.getReg .x31).toNat ≤ maskOf i →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 304 → MsEnv t → MsSafeMem t → AtNode i t →
        (∀ a : Word, a.toNat < 0x190000 ∨ (0x58c000 ≤ a.toNat ∧ a.toNat < 0x5b8000) ∨ 0xdd3000 ≤ a.toNat → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i cur np hi1 hi2 hcn hnp hpc e m hat h11 h12 h13 h14 h15 h31 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sL0 := symRun_psteps_sound msUbL0 (CodeAt.sub codeAt_search 292 1 (by decide))
        (live_take (live_ms1 292 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sL0 ?_
      set t1 := msUbL0.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      have h11_to : (0x130000#64 + BitVec.ofNat 64 (8 * cur)).toNat = 0x130000 + 8 * cur := by simp only [wadd, wof]; omega
      have h12_to : (0x130000#64 + BitVec.ofNat 64 (8 * np)).toNat = 0x130000 + 8 * np := by simp only [wadd, wof]; omega
      by_cases hdone : cur ≥ np
      · have hult : (0x130000#64 + BitVec.ofNat 64 (8 * cur)).ult (0x130000#64 + BitVec.ofNat 64 (8 * np)) = false := by
          rw [BitVec.ult, h11_to, h12_to, decide_eq_false (by omega)]
        have p1 : t1.pc = MS 304 := by
          simp only [ht1, Result.toState_pc, msUbL0.res, E.eval, CmpOp.eval, h11, h12, hult]; decide
        exact hcont _ t1 (by have h1 : msUbL0.res.steps = 1 := rfl; clear * - h1; omega) p1
          (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
          ⟨(r1 .x8).trans hat.1, (r1 .x9).trans hat.2⟩ (fun a _ => m1 a)
      · have hlt : cur < np := by omega
        have hult : (0x130000#64 + BitVec.ofNat 64 (8 * cur)).ult (0x130000#64 + BitVec.ofNat 64 (8 * np)) = true := by
          rw [BitVec.ult, h11_to, h12_to, decide_eq_true (by omega)]
        have p1 : t1.pc = MS 293 := by
          simp only [ht1, Result.toState_pc, msUbL0.res, E.eval, CmpOp.eval, h11, h12, hult]; decide
        set idx := (s.getMem (0x130000#64 + BitVec.ofNat 64 (8 * cur))).toNat
        have hidx_lt : idx < 15360 := m.hd _ (by omega) (by omega) (by omega)
        have hidx_eq : s.getMem (0x130000#64 + BitVec.ofNat 64 (8 * cur)) = BitVec.ofNat 64 idx :=
          BitVec.eq_of_toNat_eq (by simp only [wof, idx]; omega)
        have h24i := shl24 idx (by omega)
        have ha16 := eb_addr_props hi1 hi2 (k := idx) (o := 16) (by omega) (Or.inr (Or.inr rfl))
        have h16eq : (ebOf i + BitVec.ofNat 64 (24 * idx)) + 16#64 = ebOf i + BitVec.ofNat 64 (24 * idx + 16) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h11_1 : t1.getReg .x11 = 0x130000#64 + BitVec.ofNat 64 (8 * cur) := (r1 .x11).trans h11
        have h13_1 : t1.getReg .x13 = ebOf i := (r1 .x13).trans h13
        have hobl1 : msUbL1.res.obligsSafe t1 := by
          simp only [Result.obligsSafe, msUbL1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            h11_1, h13_1, m1, hidx_eq, sh_1, sh_3, h24i, h16eq, BitVec.add_zero]
          refine ⟨align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
        have sL1 := symRun_psteps_sound msUbL1 (CodeAt.sub codeAt_search 293 9 (by decide))
          (live_take (live_ms1 293 9 (by decide) (by decide))) t1 p1 hobl1 (by decide +kernel)
        refine SafeExec.of_psteps sL1 ?_
        set t2 := msUbL1.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5, .x10, .x11] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have h11_2 : t2.getReg .x11 = 0x130000#64 + BitVec.ofNat 64 (8 * (cur + 1)) := by
          simp only [ht2, Result.toState_getReg, msUbL1.res, RegFile.get, E.eval, BinOp.eval, h11_1]
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h10_2 : t2.getReg .x10 = BitVec.ofNat 64 idx := by
          simp only [ht2, Result.toState_getReg, msUbL1.res, RegFile.get, E.eval, h11_1, m1, hidx_eq, BitVec.add_zero]
        have he2 : MsEnv t2 := e.of_preserved (clob := [.x5, .x10, .x11]) (fun r hr => (r2 r hr).trans (r1 r))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat2 : AtNode i t2 := ⟨(r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩
        by_cases htwin : (s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 16)) >>> 48) ≠ 0#64
        · have hb : ((s.getMem (ebOf i + BitVec.ofNat 64 (24 * idx + 16)) >>> 48) != 0#64) = true := bne_iff_ne.mpr htwin
          have p2 : t2.pc = MS 292 := by
            simp only [ht2, Result.toState_pc, msUbL1.res, E.eval, BinOp.eval, CmpOp.eval, h11_1, h13_1, m1, hidx_eq, sh_1, sh_3, sh_48, h24i, h16eq, BitVec.add_zero, hb]; decide
          refine ih _ (by have h1 : msUbL0.res.steps = 1 := rfl; have h2 : msUbL1.res.steps = 9 := rfl; clear * - h1 h2; omega)
            t2 i (cur + 1) np hi1 hi2 (by omega) hnp p2 he2 (m.of_mem_eq m2) hat2 h11_2
            ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12)) ((r2 .x13 (by decide)).trans h13_1)
            ((r2 .x14 (by decide)).trans ((r1 .x14).trans h14)) ((r2 .x15 (by decide)).trans ((r1 .x15).trans h15))
            (by rw [r2 .x31 (by decide), r1 .x31]; exact h31) ?_
          intro fuel' t hfl' hpt et mt hatt hmemt
          exact hcont fuel' t (by omega) hpt et mt hatt (fun a ha => (hmemt a ha).trans (m2 a))
        · push Not at htwin
          have p2 : t2.pc = MS 302 := by
            simp only [ht2, Result.toState_pc, msUbL1.res, E.eval, BinOp.eval, CmpOp.eval, h11_1, h13_1, m1, hidx_eq, sh_1, sh_3, sh_48, h24i, h16eq, BitVec.add_zero, htwin]; decide
          have sL2 := symRun_psteps_sound msUbL2 (CodeAt.sub codeAt_search 302 1 (by decide))
            (live_take (live_ms1 302 1 (by decide) (by decide))) t2 p2 trivial (by decide +kernel)
          refine SafeExec.of_psteps sL2 ?_
          set t3 := msUbL2.res.toState t2 with ht3
          have r3 : RegsPreserved [.x1] t2 t3 := SymState.regsPreserved rfl t2 _
          have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)
          obtain ⟨t4, k4, hk4, sLk, p4, _, _, he4, hm4, r4, m4_out⟩ := link_psteps hi1 hi2 hidx_lt
            (by simp only [ht3, Result.toState_pc, msUbL2.res, E.eval]; decide)
            (he2.of_preserved r3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m.of_mem_eq m3) ⟨(r3 .x8 (by decide)).trans hat2.1, (r3 .x9 (by decide)).trans hat2.2⟩
            ((r3 .x10 (by decide)).trans h10_2) ((r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans h13_1))
            (Or.inr ((r3 .x14 (by decide)).trans ((r2 .x14 (by decide)).trans ((r1 .x14).trans h14))))
            (Or.inr ((r3 .x15 (by decide)).trans ((r2 .x15 (by decide)).trans ((r1 .x15).trans h15))))
            (by rw [r3 .x31 (by decide), r2 .x31 (by decide), r1 .x31]; exact h31)
          refine SafeExec.of_psteps sLk ?_
          have p4' : t4.pc = MS 303 := by
            have h1_3 : t3.getReg .x1 = MS 303 := by simp only [ht3, Result.toState_getReg, msUbL2.res, RegFile.get, E.eval]; decide
            rw [p4, h1_3]; decide
          have sL3 := symRun_psteps_sound msUbL3 (CodeAt.sub codeAt_search 303 1 (by decide))
            (live_take (live_ms1 303 1 (by decide) (by decide))) t4 p4' trivial (by decide +kernel)
          refine SafeExec.of_psteps sL3 ?_
          set t5 := msUbL3.res.toState t4 with ht5
          have r5 : ∀ r, t5.getReg r = t4.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t4 _ r (by simp)
          have m5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
          refine ih _ (by
              have h1 : msUbL0.res.steps = 1 := rfl; have h2 : msUbL1.res.steps = 9 := rfl
              have h3 : msUbL2.res.steps = 1 := rfl; have h4 : msUbL3.res.steps = 1 := rfl
              clear * - h1 h2 h3 h4 hk4; omega) t5 i (cur + 1) np hi1 hi2 (by omega) hnp
            (by simp only [ht5, Result.toState_pc, msUbL3.res, E.eval]; decide)
            (he4.of_regs (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _)) (hm4.of_mem_eq m5)
            ⟨(r5 .x8).trans ((r4 .x8 (by decide)).trans ((r3 .x8 (by decide)).trans hat2.1)),
             (r5 .x9).trans ((r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans hat2.2))⟩
            ((r5 .x11).trans ((r4 .x11 (by decide)).trans ((r3 .x11 (by decide)).trans h11_2)))
            ((r5 .x12).trans ((r4 .x12 (by decide)).trans ((r3 .x12 (by decide)).trans ((r2 .x12 (by decide)).trans ((r1 .x12).trans h12)))))
            ((r5 .x13).trans ((r4 .x13 (by decide)).trans ((r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans h13_1))))
            ((r5 .x14).trans ((r4 .x14 (by decide)).trans ((r3 .x14 (by decide)).trans ((r2 .x14 (by decide)).trans ((r1 .x14).trans h14)))))
            ((r5 .x15).trans ((r4 .x15 (by decide)).trans ((r3 .x15 (by decide)).trans ((r2 .x15 (by decide)).trans ((r1 .x15).trans h15)))))
            (by rw [r5 .x31, r4 .x31 (by decide), r3 .x31 (by decide), r2 .x31 (by decide), r1 .x31]; exact h31) ?_
          intro fuel' t hfl' hpt et mt hatt hmemt
          exact hcont fuel' t (by omega) hpt et mt hatt (fun a ha => (hmemt a ha).trans ((m5 a).trans ((m4_out a ha).trans (m3 a))))

private theorem ms_ub_phase_safe {s : MachineState} {i n np fuel : Nat}
    (hi1 : 2 ≤ i) (hi2 : i < 824) (hn : n < 15360) (hnp : np ≤ 7260)
    (hpc : s.pc = MS 271) (e : MsEnv s) (m : MsSafeMem s) (hat : AtNode i s)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 n) (h26 : s.getReg .x26 = BitVec.ofNat 64 np)
    (hcont : ∀ fuel' t, fuel' < fuel → t.pc = MS 304 → MsEnv t → MsSafeMem t → AtNode i t →
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
      (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
      SafeExec kgGuestImage fuel' t) :
    SafeExec kgGuestImage fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    have s0 := symRun_psteps_sound msUb0 (CodeAt.sub codeAt_search 271 1 (by decide))
      (live_take (live_ms1 271 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
    refine SafeExec.of_psteps s0 ?_
    set t1 := msUb0.res.toState s with ht1
    have r1 : RegsPreserved [.x1] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    refine twins_safe hi1 hi2 hn (by simp only [ht1, Result.toState_pc, msUb0.res, E.eval]; decide)
      (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m.of_mem_eq m1) ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩ ((r1 .x25 (by decide)).trans h25) ?_
    intro fuel2 t2 hfl2 p2 e2 m2 r2 m2_out
    have p2' : t2.pc = MS 272 := by
      have h1_1 : t1.getReg .x1 = MS 272 := by simp only [ht1, Result.toState_getReg, msUb0.res, RegFile.get, E.eval]; decide
      rw [p2, h1_1]; decide
    have s1 := symRun_psteps_sound msUb1 (CodeAt.sub codeAt_search 272 1 (by decide))
      (live_take (live_ms1 272 1 (by decide) (by decide))) t2 p2' trivial (by decide +kernel)
    refine SafeExec.of_psteps s1 ?_
    set t3 := msUb1.res.toState t2 with ht3
    have r3 : RegsPreserved [.x1] t2 t3 := SymState.regsPreserved rfl t2 _
    have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    have hat3 : AtNode i t3 := ⟨(r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)),
      (r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))⟩
    obtain ⟨t4, sBase, p4, h13_4, r4, m4⟩ := base_psteps hi1 hi2
      (by simp only [ht3, Result.toState_pc, msUb1.res, E.eval]; decide) (m2.of_mem_eq m3) hat3
    refine SafeExec.of_psteps sBase ?_
    have p4' : t4.pc = MS 273 := by
      have h1_3 : t3.getReg .x1 = MS 273 := by simp only [ht3, Result.toState_getReg, msUb1.res, RegFile.get, E.eval]; decide
      rw [p4, h1_3]; decide
    have s2 := symRun_psteps_sound msUb2 (CodeAt.sub codeAt_search 273 2 (by decide))
      (live_take (live_ms1 273 2 (by decide) (by decide))) t4 p4' trivial (by decide +kernel)
    refine SafeExec.of_psteps s2 ?_
    set t5 := msUb2.res.toState t4 with ht5
    have r5 : RegsPreserved [.x31] t4 t5 := SymState.regsPreserved rfl t4 _
    have m5 : ∀ a, t5.getMem a = t2.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans ((m4 a).trans (m3 a))
    have he5 : MsEnv t5 :=
      e2.of_preserved (clob := [.x1, .x5, .x6, .x13, .x31])
        (fun r hr => (r5 r (not_mem_of_sub hr (by decide))).trans ((r4 r (not_mem_of_sub hr (by decide))).trans (r3 r (not_mem_of_sub hr (by decide)))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hat5 : AtNode i t5 := ⟨(r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans hat3.1),
      (r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans hat3.2)⟩
    have h8_4 : t4.getReg .x8 = BitVec.ofNat 64 i := (r4 .x8 (by decide)).trans hat3.1
    have h20_4 : t4.getReg .x20 = 412#64 := (r4 .x20 (by decide)).trans ((r3 .x20 (by decide)).trans e2.x20)
    obtain ⟨t6, k6, s6, p6, h31_6, r6, m6⟩ :
        ∃ t6 k6, PSteps kgGuestImage LivePC t5 k6 k6 t6 ∧ t6.pc = MS 276 ∧
          (t6.getReg .x31).toNat ≤ maskOf i ∧ RegsPreserved [.x1, .x31] t5 t6 ∧ (∀ a, t6.getMem a = t2.getMem a) := by
      by_cases htip : 412 ≤ i
      · have hult : (BitVec.ofNat 64 i).ult 412#64 = false := by
          rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
        have p5 : t5.pc = MS 276 := by simp only [ht5, Result.toState_pc, msUb2.res, E.eval, CmpOp.eval, h8_4, h20_4, hult]; decide
        exact ⟨t5, 0, PSteps.refl t5, p5, by simp only [ht5, Result.toState_getReg, msUb2.res, RegFile.get, E.eval, show (0#64 : Word).toNat = 0 from rfl]; omega,
          fun _ _ => rfl, m5⟩
      · have hult : (BitVec.ofNat 64 i).ult 412#64 = true := by
          rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
        have p5 : t5.pc = MS 275 := by simp only [ht5, Result.toState_pc, msUb2.res, E.eval, CmpOp.eval, h8_4, h20_4, hult]; decide
        have s3 := symRun_psteps_sound msUb3 (CodeAt.sub codeAt_search 275 1 (by decide))
          (live_take (live_ms1 275 1 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
        set t5a := msUb3.res.toState t5 with ht5a
        have r5a : RegsPreserved [.x1] t5 t5a := SymState.regsPreserved rfl t5 _
        have m5a : ∀ a, t5a.getMem a = t2.getMem a := fun a => (SymState.memEq_of_nil rfl t5 _ a).trans (m5 a)
        obtain ⟨t5b, k5b, _, sF3, p5b, h31b, r5b, m5b⟩ := fix3_psteps hi1 hi2
          (by simp only [ht5a, Result.toState_pc, msUb3.res, E.eval]; decide)
          (he5.of_preserved r5a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m2.of_mem_eq m5a) ⟨(r5a .x8 (by decide)).trans hat5.1, (r5a .x9 (by decide)).trans hat5.2⟩
        have p5b' : t5b.pc = MS 276 := by
          have h1a : t5a.getReg .x1 = MS 276 := by simp only [ht5a, Result.toState_getReg, msUb3.res, RegFile.get, E.eval]; decide
          rw [p5b, h1a]; decide
        exact ⟨t5b, 1 + k5b, s3.trans sF3, p5b', by rw [h31b, wof]; exact Nat.mod_le _ _,
          fun r hr => (r5b r (not_mem_of_sub hr (by decide))).trans (r5a r (not_mem_of_sub hr (by decide))),
          fun a => (m5b a).trans (m5a a)⟩
    refine SafeExec.of_psteps s6 ?_
    have s4 := symRun_psteps_sound msUb4 (CodeAt.sub codeAt_search 276 3 (by decide))
      (live_take (live_ms1 276 3 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
    refine SafeExec.of_psteps s4 ?_
    set t7 := msUb4.res.toState t6 with ht7
    have r7 : RegsPreserved [.x5, .x7, .x31] t6 t7 := SymState.regsPreserved rfl t6 _
    have m7 : ∀ a, t7.getMem a = t2.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans (m6 a)
    have h31_7 : (t7.getReg .x31).toNat ≤ maskOf i := by
      have h8_6 : t6.getReg .x8 = BitVec.ofNat 64 i := (r6 .x8 (by decide)).trans hat5.1
      have hbit : (BitVec.ofNat 64 i &&& 1#64) = 0#64 ∨ (BitVec.ofNat 64 i &&& 1#64) = 1#64 := by
        have hlt : (BitVec.ofNat 64 i &&& 1#64).toNat ≤ 1 := bv_and_le_right _ 1#64
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h | h
        · left; exact BitVec.eq_of_toNat_eq h
        · right; exact BitVec.eq_of_toNat_eq h
      simp only [ht7, Result.toState_getReg, msUb4.res, RegFile.get, E.eval, BinOp.eval, h8_6]
      rcases hbit with h | h <;> rw [h]
      · simp
      · simp; exact h31_6
    have he7 : MsEnv t7 :=
      he5.of_preserved (clob := [.x1, .x5, .x7, .x31])
        (fun r hr => (r7 r (not_mem_of_sub hr (by decide))).trans (r6 r (not_mem_of_sub hr (by decide))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hat7 : AtNode i t7 := ⟨(r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans hat5.1),
      (r7 .x9 (by decide)).trans ((r6 .x9 (by decide)).trans hat5.2)⟩
    obtain ⟨t8, k8, _, sF5, p8, h6_8, r8, m8⟩ := fix5_psteps hi1 hi2
      (by simp only [ht7, Result.toState_pc, msUb4.res, E.eval]; decide) he7 (m2.of_mem_eq m7) hat7
    refine SafeExec.of_psteps sF5 ?_
    have p8' : t8.pc = MS 279 := by
      have h7_7 : t7.getReg .x7 = MS 279 := by simp only [ht7, Result.toState_getReg, msUb4.res, RegFile.get, E.eval]; decide
      rw [p8, h7_7]; decide
    have s5 := symRun_psteps_sound msUb5 (CodeAt.sub codeAt_search 279 2 (by decide))
      (live_take (live_ms1 279 2 (by decide) (by decide))) t8 p8' trivial (by decide +kernel)
    refine SafeExec.of_psteps s5 ?_
    set t9 := msUb5.res.toState t8 with ht9
    have r9 : RegsPreserved [.x1, .x5] t8 t9 := SymState.regsPreserved rfl t8 _
    have m9 : ∀ a, t9.getMem a = t2.getMem a := fun a => (SymState.memEq_of_nil rfl t8 _ a).trans ((m8 a).trans (m7 a))
    have he9 : MsEnv t9 :=
      he7.of_preserved (clob := [.x1, .x5, .x6])
        (fun r hr => (r9 r (not_mem_of_sub hr (by decide))).trans (r8 r (not_mem_of_sub hr (by decide))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hat9 : AtNode i t9 := ⟨(r9 .x8 (by decide)).trans ((r8 .x8 (by decide)).trans hat7.1),
      (r9 .x9 (by decide)).trans ((r8 .x9 (by decide)).trans hat7.2)⟩
    obtain ⟨t10, k10, _, sF6, p10, h6_10, r10, m10⟩ := fix6_psteps hi1 hi2
      (by simp only [ht9, Result.toState_pc, msUb5.res, E.eval]; decide) he9 (m2.of_mem_eq m9) hat9
    refine SafeExec.of_psteps sF6 ?_
    have p10' : t10.pc = MS 281 := by
      have h1_9 : t9.getReg .x1 = MS 281 := by simp only [ht9, Result.toState_getReg, msUb5.res, RegFile.get, E.eval]; decide
      rw [p10, h1_9]; decide
    have s6' := symRun_psteps_sound msUb6 (CodeAt.sub codeAt_search 281 3 (by decide))
      (live_take (live_ms1 281 3 (by decide) (by decide))) t10 p10' trivial (by decide +kernel)
    refine SafeExec.of_psteps s6' ?_
    set t11 := msUb6.res.toState t10 with ht11
    have r11 : RegsPreserved [.x5, .x6] t10 t11 := SymState.regsPreserved rfl t10 _
    have m11 : ∀ a, t11.getMem a = t2.getMem a := fun a => (SymState.memEq_of_nil rfl t10 _ a).trans ((m10 a).trans (m9 a))
    have hrb := row_bounds.2.1 i hi1 hi2
    have h5_10 : t10.getReg .x5 = BitVec.ofNat 64 i <<< shiftOf i := by
      rw [r10 .x5 (by decide)]
      have hsh_m : (BitVec.ofNat 64 (shiftOf i)).toNat % 64 = shiftOf i := by simp only [wof]; omega
      simp only [ht9, Result.toState_getReg, msUb5.res, RegFile.get, E.eval, BinOp.eval, (r8 .x8 (by decide)).trans hat7.1, h6_8, hsh_m]
    have h5_11 : t11.getReg .x5 = ubOf i + BitVec.ofNat 64 (8 * 0) := by
      simp only [ht11, Result.toState_getReg, msUb6.res, RegFile.get, E.eval, BinOp.eval, h5_10, h6_10]
      unfold ubOf; rw [BitVec.add_comm]; simp
    have h31_10 : t10.getReg .x31 = t7.getReg .x31 := (r10 .x31 (by decide)).trans ((r9 .x31 (by decide)).trans (r8 .x31 (by decide)))
    set lim := (t7.getReg .x31).toNat
    have h6_11 : t11.getReg .x6 = ubOf i + BitVec.ofNat 64 (8 * lim) := by
      simp only [ht11, Result.toState_getReg, msUb6.res, RegFile.get, E.eval, BinOp.eval, h5_10, h6_10, h31_10, sh_3]
      have hmk : maskOf i ≤ 1811967 := by have := hrb.2.2.2.2.2.2.2.2.2.1; omega
      have h8l : t7.getReg .x31 <<< 3 = BitVec.ofNat 64 (8 * lim) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq, lim]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [h8l, BitVec.add_comm (BitVec.ofNat 64 i <<< shiftOf i)]; rfl
    have he11 : MsEnv t11 :=
      he9.of_preserved (clob := [.x5, .x6, .x28])
        (fun r hr => (r11 r (not_mem_of_sub hr (by decide))).trans (r10 r (not_mem_of_sub hr (by decide))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ms_ub_zero_loop_safe _ t11 i 0 lim hi1 hi2 (Nat.zero_le _) h31_7 rfl he11 (m2.of_mem_eq m11) h5_11 h6_11 ?_
    intro fuel12 t12 hfl12 p12 e12 m12 r12 m12_out
    have s7 := symRun_psteps_sound msUb7 (CodeAt.sub codeAt_search 287 2 (by decide))
      (live_take (live_ms1 287 2 (by decide) (by decide))) t12 p12 trivial (by decide +kernel)
    refine SafeExec.of_psteps s7 ?_
    set t13 := msUb7.res.toState t12 with ht13
    have r13 : RegsPreserved [.x1, .x14] t12 t13 := SymState.regsPreserved rfl t12 _
    have m13 : ∀ a, t13.getMem a = t12.getMem a := SymState.memEq_of_nil rfl t12 _
    have hat13 : AtNode i t13 :=
      ⟨(r13 .x8 (by decide)).trans ((r12 .x8 (by decide)).trans ((r11 .x8 (by decide)).trans ((r10 .x8 (by decide)).trans hat9.1))),
       (r13 .x9 (by decide)).trans ((r12 .x9 (by decide)).trans ((r11 .x9 (by decide)).trans ((r10 .x9 (by decide)).trans hat9.2)))⟩
    obtain ⟨t14, k14, _, sF7, p14, h15_14, r14, m14⟩ := fix7_psteps hi1 hi2
      (by simp only [ht13, Result.toState_pc, msUb7.res, E.eval]; decide)
      (e12.of_preserved r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m12.of_mem_eq m13) hat13
    refine SafeExec.of_psteps sF7 ?_
    have p14' : t14.pc = MS 289 := by
      have h1_13 : t13.getReg .x1 = MS 289 := by simp only [ht13, Result.toState_getReg, msUb7.res, RegFile.get, E.eval]; decide
      rw [p14, h1_13]; decide
    have s8 := symRun_psteps_sound msUb8 (CodeAt.sub codeAt_search 289 3 (by decide))
      (live_take (live_ms1 289 3 (by decide) (by decide))) t14 p14' trivial (by decide +kernel)
    refine SafeExec.of_psteps s8 ?_
    set t15 := msUb8.res.toState t14 with ht15
    have r15 : RegsPreserved [.x11, .x12] t14 t15 := SymState.regsPreserved rfl t14 _
    have m15 : ∀ a, t15.getMem a = t12.getMem a := fun a => (SymState.memEq_of_nil rfl t14 _ a).trans ((m14 a).trans (m13 a))
    have h26_14 : t14.getReg .x26 = BitVec.ofNat 64 np :=
      (r14 .x26 (by decide)).trans ((r13 .x26 (by decide)).trans ((r12 .x26 (by decide)).trans ((r11 .x26 (by decide)).trans
        ((r10 .x26 (by decide)).trans ((r9 .x26 (by decide)).trans ((r8 .x26 (by decide)).trans ((r7 .x26 (by decide)).trans
          ((r6 .x26 (by decide)).trans ((r5 .x26 (by decide)).trans ((r4 .x26 (by decide)).trans ((r3 .x26 (by decide)).trans
            ((r2 .x26 (by decide)).trans ((r1 .x26 (by decide)).trans h26)))))))))))))
    have h13_15 : t15.getReg .x13 = ebOf i :=
      (r15 .x13 (by decide)).trans ((r14 .x13 (by decide)).trans ((r13 .x13 (by decide)).trans ((r12 .x13 (by decide)).trans
        ((r11 .x13 (by decide)).trans ((r10 .x13 (by decide)).trans ((r9 .x13 (by decide)).trans ((r8 .x13 (by decide)).trans
          ((r7 .x13 (by decide)).trans ((r6 .x13 (by decide)).trans ((r5 .x13 (by decide)).trans h13_4))))))))))
    have h14_15 : t15.getReg .x14 = 48#64 := (r15 .x14 (by decide)).trans ((r14 .x14 (by decide)).trans rfl)
    have h31_15 : (t15.getReg .x31).toNat ≤ maskOf i := by
      rw [r15 .x31 (by decide), r14 .x31 (by decide), r13 .x31 (by decide), r12 .x31 (by decide), r11 .x31 (by decide), h31_10]; exact h31_7
    refine ms_ub_link_loop_safe _ t15 i 0 np hi1 hi2 (Nat.zero_le _) hnp rfl
      (e12.of_preserved (clob := [.x1, .x11, .x12, .x14, .x15, .x28])
        (fun r hr => (r15 r (not_mem_of_sub hr (by decide))).trans ((r14 r (not_mem_of_sub hr (by decide))).trans (r13 r (not_mem_of_sub hr (by decide)))))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (m12.of_mem_eq m15)
      ⟨(r15 .x8 (by decide)).trans ((r14 .x8 (by decide)).trans hat13.1),
       (r15 .x9 (by decide)).trans ((r14 .x9 (by decide)).trans hat13.2)⟩
      (by simp only [ht15, Result.toState_getReg, msUb8.res, RegFile.get, E.eval]; decide)
      (by simp only [ht15, Result.toState_getReg, msUb8.res, RegFile.get, E.eval, BinOp.eval, h26_14, shl3_8 np (by omega), BitVec.add_comm _ 0x130000#64])
      h13_15 h14_15 ((r15 .x15 (by decide)).trans h15_14) h31_15 ?_
    intro fuel' t hfl' hpt et mt hatt hmemt
    have hst : ∀ a : Word, 0x110000 ≤ a.toNat → a.toNat < 0x118000 → t.getMem a = s.getMem a := fun a h1 h2 => by
      rw [hmemt a (Or.inl (by omega)), m15, m12_out a (by omega), m11, m2_out a (by omega) (by omega) (by omega) (by intro he; rw [he] at h2; simp at h2), m1]
    exact hcont fuel' t (by omega) hpt et mt hatt
      (fun j hj => hst _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega))
      (fun j hj => hst _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega))

-- #### 3e. `ms_batch_subtree` (`MS 118 .. MS 304`, tip + internal)
def InSub (i j : Nat) : Prop := j < 824 ∧ ∃ d, j / 2 ^ d = i

private theorem inSub_refl {i : Nat} (hi : i < 824) : InSub i i := ⟨hi, 0, by simp⟩

private theorem inSub_child_left {i j : Nat} (h : InSub (2 * i) j) : InSub i j := by
  obtain ⟨hj, d, hd⟩ := h
  exact ⟨hj, d + 1, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hd]; omega⟩

private theorem inSub_child_right {i j : Nat} (h : InSub (2 * i + 1) j) : InSub i j := by
  obtain ⟨hj, d, hd⟩ := h
  exact ⟨hj, d + 1, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hd]; omega⟩

private theorem not_inSub_self_of_child {i : Nat} (hi : 1 ≤ i) : ¬ InSub (2 * i) i ∧ ¬ InSub (2 * i + 1) i := by
  constructor <;> (rintro ⟨_, d, hd⟩; have := Nat.div_le_self i (2 ^ d); omega)

private theorem not_inSub_sib {i j : Nat} (hi : 1 ≤ i) (h : InSub (2 * i + 1) j) : ¬ InSub (2 * i) j := by
  rintro ⟨_, d1, h1⟩; obtain ⟨_, d2, h2⟩ := h
  have hge : ∀ a b d, a / 2 ^ d = b → b * 2 ^ d ≤ a ∧ a < (b + 1) * 2 ^ d := fun a b d hab => by
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have h1' := Nat.div_mul_le_self a (2 ^ d)
    have h2' := Nat.lt_mul_div_succ a hpos
    rw [hab] at h1' h2'
    rw [Nat.mul_comm (2 ^ d) (b + 1)] at h2'
    exact ⟨h1', h2'⟩
  have ha := hge j (2 * i) d1 h1
  have hb := hge j (2 * i + 1) d2 h2
  by_cases hd : d1 ≤ d2
  · have hpow : 2 ^ d1 ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hd
    have h1' : (2 * i + 1) * 2 ^ d1 ≤ (2 * i + 1) * 2 ^ d2 := Nat.mul_le_mul_left _ hpow
    omega
  · have hd' : d2 + 1 ≤ d1 := by omega
    have hpow : 2 ^ d2 * 2 ≤ 2 ^ d1 := by
      calc 2 ^ d2 * 2 = 2 ^ (d2 + 1) := (Nat.pow_succ 2 d2).symm
        _ ≤ 2 ^ d1 := Nat.pow_le_pow_right (by decide) hd'
    have h0' : (2 * i) * (2 ^ d2 * 2) ≤ (2 * i) * 2 ^ d1 := Nat.mul_le_mul_left _ hpow
    have h1' : (2 * i + 1 + 1) * 2 ^ d2 ≤ (2 * i) * (2 ^ d2 * 2) := by
      calc (2 * i + 1 + 1) * 2 ^ d2 ≤ (4 * i) * 2 ^ d2 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * i) * (2 ^ d2 * 2) := by
          rw [show 4 * i = (2 * i) * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d2)]
    omega

private theorem not_inSub_sib_sym {i j : Nat} (hi : 1 ≤ i) (h : InSub (2 * i) j) : ¬ InSub (2 * i + 1) j :=
  fun h2 => not_inSub_sib hi h2 h

shrincs_block msBtChk   := symRun {} ((CODE_ms_search.drop 118).take 1) (MS 118) 5
shrincs_block msBtDesc  := symRun {} ((CODE_ms_search.drop 119).take 3) (MS 119) 6
shrincs_block msTipPre  := symRun {} ((CODE_ms_search.drop 122).take 3) (MS 122) 6
shrincs_block msTipBr   := symRun {} ((CODE_ms_search.drop 125).take 1) (MS 125) 5
shrincs_block msTipH    := symRun {} ((CODE_ms_search.drop 126).take 1) (MS 126) 5
shrincs_block msTipApp  := symRun {} ((CODE_ms_search.drop 127).take 1) (MS 127) 5
shrincs_block msTipBk   := symRun {} ((CODE_ms_search.drop 128).take 1) (MS 128) 5
shrincs_block msTipP0   := symRun {} ((CODE_ms_search.drop 129).take 3) (MS 129) 6
shrincs_block msTipLp   := symRun {} ((CODE_ms_search.drop 132).take 4) (MS 132) 8
shrincs_block msTipJmp  := symRun {} ((CODE_ms_search.drop 136).take 1) (MS 136) 5
shrincs_block msBtRet0  := symRun {} ((CODE_ms_search.drop 304).take 3) (MS 304) 6
shrincs_block msBtRet1  := symRun {} ((CODE_ms_search.drop 307).take 5) (MS 307) 8
shrincs_block msBtGo3   := symRun {} ((CODE_ms_search.drop 312).take 1) (MS 312) 5
shrincs_block msDrPre   := symRun {} ((CODE_ms_search.drop 137).take 3) (MS 137) 6
shrincs_block msDrF2    := symRun {} ((CODE_ms_search.drop 140).take 1) (MS 140) 5
shrincs_block msDrBr0   := symRun {} ((CODE_ms_search.drop 141).take 1) (MS 141) 5
shrincs_block msDrBr1   := symRun {} ((CODE_ms_search.drop 142).take 2) (MS 142) 5
shrincs_block msDrChk   := symRun {} ((CODE_ms_search.drop 144).take 7) (MS 144) 10
shrincs_block msDrSide0 := symRun {} ((CODE_ms_search.drop 151).take 3) (MS 151) 6
shrincs_block msDrSide1 := symRun {} ((CODE_ms_search.drop 154).take 1) (MS 154) 5
shrincs_block msDrCmp   := symRun {} ((CODE_ms_search.drop 155).take 1) (MS 155) 5
shrincs_block msDrSkip  := symRun {} ((CODE_ms_search.drop 156).take 3) (MS 156) 6
shrincs_block msDrRd    := symRun {} ((CODE_ms_search.drop 159).take 4) (MS 159) 8
shrincs_block msDrRdBk  := symRun {} ((CODE_ms_search.drop 163).take 1) (MS 163) 5
shrincs_block msDrPair  := symRun {} ((CODE_ms_search.drop 164).take 1) (MS 164) 5
shrincs_block msDrNext  := symRun {} ((CODE_ms_search.drop 165).take 1) (MS 165) 5
shrincs_block msDrApp   := symRun {} ((CODE_ms_search.drop 166).take 1) (MS 166) 5
shrincs_block msDrAppBk := symRun {} ((CODE_ms_search.drop 167).take 1) (MS 167) 5
shrincs_block msHdA     := symRun {} ((CODE_ms_search.drop 168).take 1) (MS 168) 5
shrincs_block msHdB     := symRun {} ((CODE_ms_search.drop 169).take 6) (MS 169) 10
shrincs_block msHdZr    := symRun {} ((CODE_ms_search.drop 175).take 3) (MS 175) 6
shrincs_block msHdBase  := symRun {} ((CODE_ms_search.drop 178).take 1) (MS 178) 5
shrincs_block msHdPrep  := symRun {} ((CODE_ms_search.drop 179).take 9) (MS 179) 12
shrincs_block msHdBr    := symRun {} ((CODE_ms_search.drop 188).take 1) (MS 188) 5
shrincs_block msHdLp    := symRun {} ((CODE_ms_search.drop 189).take 11) (MS 189) 15
shrincs_block msOfInit  := symRun {} ((CODE_ms_search.drop 200).take 5) (MS 200) 8
shrincs_block msOfLd    := symRun {} ((CODE_ms_search.drop 205).take 4) (MS 205) 8
shrincs_block msOfOutBr := symRun {} ((CODE_ms_search.drop 209).take 1) (MS 209) 5
shrincs_block msOfMk1   := symRun {} ((CODE_ms_search.drop 210).take 2) (MS 210) 5
shrincs_block msOfK1    := symRun {} ((CODE_ms_search.drop 212).take 3) (MS 212) 6
shrincs_block msOfM0    := symRun {} ((CODE_ms_search.drop 215).take 3) (MS 215) 6
shrincs_block msOfM1    := symRun {} ((CODE_ms_search.drop 218).take 1) (MS 218) 5
shrincs_block msOfR0    := symRun {} ((CODE_ms_search.drop 219).take 7) (MS 219) 10
shrincs_block msOfR1    := symRun {} ((CODE_ms_search.drop 226).take 6) (MS 226) 10
shrincs_block msOfIn0   := symRun {} ((CODE_ms_search.drop 232).take 2) (MS 232) 5
shrincs_block msOfInF2  := symRun {} ((CODE_ms_search.drop 234).take 1) (MS 234) 5
shrincs_block msOfInBr  := symRun {} ((CODE_ms_search.drop 235).take 1) (MS 235) 5
shrincs_block msOfInA   := symRun {} ((CODE_ms_search.drop 236).take 5) (MS 236) 8
shrincs_block msOfInB   := symRun {} ((CODE_ms_search.drop 241).take 5) (MS 241) 8
shrincs_block msOfInC   := symRun {} ((CODE_ms_search.drop 246).take 5) (MS 246) 8
shrincs_block msOfInHj  := symRun {} ((CODE_ms_search.drop 251).take 1) (MS 251) 5
shrincs_block msOfInAp  := symRun {} ((CODE_ms_search.drop 252).take 2) (MS 252) 5
shrincs_block msOfInSub := symRun {} ((CODE_ms_search.drop 254).take 1) (MS 254) 5
shrincs_block msOfInSt  := symRun {} ((CODE_ms_search.drop 255).take 6) (MS 255) 10
shrincs_block msOfMk0   := symRun {} ((CODE_ms_search.drop 261).take 2) (MS 261) 5
shrincs_block msOfOutF2 := symRun {} ((CODE_ms_search.drop 263).take 1) (MS 263) 5
shrincs_block msOfOutFl := symRun {} ((CODE_ms_search.drop 264).take 1) (MS 264) 5
shrincs_block msOfK2    := symRun {} ((CODE_ms_search.drop 265).take 3) (MS 265) 6
shrincs_block msOfNext  := symRun {} ((CODE_ms_search.drop 268).take 3) (MS 268) 6

private theorem ms_tip_fill_safe :
    ∀ fuel s i n, 412 ≤ i → i < 824 → n ≤ roomOf i →
      s.pc = MS 125 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
      s.getReg .x25 = BitVec.ofNat 64 n →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 129 → MsEnv t → MsSafeMem t → AtNode i t →
        t.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
        (∃ n', 1 ≤ n' ∧ n' ≤ 7260 ∧ t.getReg .x25 = BitVec.ofNat 64 n') →
        (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
        (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n hi1 hi2 hn hpc e m hat h24 h25 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i (by omega) hi2
      have hr5 := part3_bounds.1 i hi1 hi2
      have sBr := symRun_psteps_sound msTipBr (CodeAt.sub codeAt_search 125 1 (by decide))
        (live_take (live_ms1 125 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := msTipBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases hdone : 5 ≤ n
      · have hult : (BitVec.ofNat 64 n).ult 5#64 = false := by
          rw [BitVec.ult, wof, show (5#64 : Word).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
        have p1 : t1.pc = MS 129 := by simp only [ht1, Result.toState_pc, msTipBr.res, E.eval, CmpOp.eval, h25, e.x21, hult]; decide
        exact hcont _ t1 (by have h1 : msTipBr.res.steps = 1 := rfl; clear * - h1; omega) p1
          (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
          ⟨(r1 .x8).trans hat.1, (r1 .x9).trans hat.2⟩ ((r1 .x24).trans h24) ⟨n, by omega, by omega, (r1 .x25).trans h25⟩
          (fun j _ _ => m1 _) (fun j _ => m1 _)
      · have hult : (BitVec.ofNat 64 n).ult 5#64 = true := by
          rw [BitVec.ult, wof, show (5#64 : Word).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
        have p1 : t1.pc = MS 126 := by simp only [ht1, Result.toState_pc, msTipBr.res, E.eval, CmpOp.eval, h25, e.x21, hult]; decide
        have sH := symRun_psteps_sound msTipH (CodeAt.sub codeAt_search 126 1 (by decide))
          (live_take (live_ms1 126 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sH ?_
        set t2 := msTipH.res.toState t1 with ht2
        have r2 : RegsPreserved [.x1] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        refine htip_safe hi1 hi2 (by simp only [ht2, Result.toState_pc, msTipH.res, E.eval]; decide)
          (e.of_preserved (clob := [.x1]) (fun r hr => (r2 r hr).trans (r1 r)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) ⟨(r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩ ?_
        intro fuel3 t3 hfl3 p3 x12_3 e3 m3 r3 m3_out
        have p3' : t3.pc = MS 127 := by
          have h1_2 : t2.getReg .x1 = MS 127 := by simp only [ht2, Result.toState_getReg, msTipH.res, RegFile.get, E.eval]; decide
          rw [p3, h1_2]; decide
        have sA := symRun_psteps_sound msTipApp (CodeAt.sub codeAt_search 127 1 (by decide))
          (live_take (live_ms1 127 1 (by decide) (by decide))) t3 p3' trivial (by decide +kernel)
        refine SafeExec.of_psteps sA ?_
        set t4 := msTipApp.res.toState t3 with ht4
        have r4 : RegsPreserved [.x1] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
        have hat4 : AtNode i t4 :=
          ⟨(r4 .x8 (by decide)).trans ((r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1))),
           (r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)))⟩
        have h24_4 : t4.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r4 .x24 (by decide)).trans ((r3 .x24 (by decide)).trans ((r2 .x24 (by decide)).trans ((r1 .x24).trans h24)))
        have h25_4 : t4.getReg .x25 = BitVec.ofNat 64 n :=
          (r4 .x25 (by decide)).trans ((r3 .x25 (by decide)).trans ((r2 .x25 (by decide)).trans ((r1 .x25).trans h25)))
        obtain ⟨t5, sAp, p5, h25_5, e5, m5, r5, _, m5_st0, m5_st8, _⟩ := append_psteps (by omega) hi2 (by omega)
          (by simp only [ht4, Result.toState_pc, msTipApp.res, E.eval]; decide)
          (e3.of_preserved r4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m3.of_mem_eq m4) hat4 h24_4 h25_4 (by rw [r4 .x12 (by decide), x12_3]; exact lanesOk_zero)
        refine SafeExec.of_psteps sAp ?_
        have p5' : t5.pc = MS 128 := by
          have h1_4 : t4.getReg .x1 = MS 128 := by simp only [ht4, Result.toState_getReg, msTipApp.res, RegFile.get, E.eval]; decide
          rw [p5, h1_4]; decide
        have sBk := symRun_psteps_sound msTipBk (CodeAt.sub codeAt_search 128 1 (by decide))
          (live_take (live_ms1 128 1 (by decide) (by decide))) t5 p5' trivial (by decide +kernel)
        refine SafeExec.of_psteps sBk ?_
        set t6 := msTipBk.res.toState t5 with ht6
        have r6 : ∀ r, t6.getReg r = t5.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t5 _ r (by simp)
        have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
        refine ih _ (by have h1 : msTipBr.res.steps = 1 := rfl; have h2 : msTipH.res.steps = 1 := rfl; clear * - h1 h2 hfl3; omega)
          t6 i (n + 1) hi1 hi2 (by omega) (by simp only [ht6, Result.toState_pc, msTipBk.res, E.eval]; decide)
          (e5.of_regs (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _)) (m5.of_mem_eq m6)
          ⟨(r6 .x8).trans ((r5 .x8 (by decide)).trans hat4.1), (r6 .x9).trans ((r5 .x9 (by decide)).trans hat4.2)⟩
          ((r6 .x24).trans ((r5 .x24 (by decide)).trans h24_4)) ((r6 .x25).trans h25_5) ?_
        intro fuel' t hfl' hpt et mt hatt h24t hn't hst0t hst8t
        refine hcont fuel' t (by omega) hpt et mt hatt h24t hn't ?_ ?_
        · intro j hj hne
          rw [hst0t j hj hne, m6, m5_st0 j hj hne, m4, m3_out _ (by simp only [wadd, wof]; omega), m2]
        · intro j hj
          rw [hst8t j hj, m6, m5_st8 j hj, m4, m3_out _ (by simp only [wadd, wof]; omega), m2]

private theorem ms_tip_p0_loop_safe :
    ∀ fuel s cur n, cur < n → n ≤ 7260 →
      s.pc = MS 132 → MsEnv s → MsSafeMem s →
      s.getReg .x5 = 0x130000#64 + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x25 = BitVec.ofNat 64 n → s.getReg .x26 = BitVec.ofNat 64 cur →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 136 → MsEnv t → MsSafeMem t →
        t.getReg .x25 = BitVec.ofNat 64 n → t.getReg .x26 = BitVec.ofNat 64 n →
        RegsPreserved [.x5, .x26] s t →
        (∀ a : Word, ¬ (0x130000 ≤ a.toNat ∧ a.toNat < 0x146000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s cur n hcn hn hpc e m h5 h25 h26 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have h5_to : (0x130000#64 + BitVec.ofNat 64 (8 * cur)).toNat = 0x130000 + 8 * cur := by simp only [wadd, wof]; omega
      have sLp := symRun_psteps_sound msTipLp (CodeAt.sub codeAt_search 132 4 (by decide))
        (live_take (live_ms1 132 4 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, msTipLp.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h5, BitVec.add_zero]
            exact align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sLp ?_
      set t1 := msTipLp.res.toState s with ht1
      have r1 : RegsPreserved [.x5, .x26] s t1 := SymState.regsPreserved rfl s _
      have hm1 : ∀ a, t1.getMem a = if a = 0x130000#64 + BitVec.ofNat 64 (8 * cur) then BitVec.ofNat 64 cur else s.getMem a := fun a => by
        simp only [ht1, Result.toState, SymState.toState_getMem, msTipLp.res, memEval, Addr.eval, E.eval, h5, h26, BitVec.add_zero]
      have hmt1 : MsSafeMem t1 := m.of_set_hd (by omega) (by omega) (by simp only [wof]; omega) hm1
      have hcur1_eq : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have h5_1 : t1.getReg .x5 = 0x130000#64 + BitVec.ofNat 64 (8 * (cur + 1)) := by
        simp only [ht1, Result.toState_getReg, msTipLp.res, RegFile.get, E.eval, BinOp.eval, h5]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have h26_1 : t1.getReg .x26 = BitVec.ofNat 64 (cur + 1) := by
        simp only [ht1, Result.toState_getReg, msTipLp.res, RegFile.get, E.eval, BinOp.eval, h26, hcur1_eq]
      by_cases hlt : cur + 1 < n
      · have hult : (BitVec.ofNat 64 (cur + 1)).ult (BitVec.ofNat 64 n) = true := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true hlt]
        have p1 : t1.pc = MS 132 := by
          simp only [ht1, Result.toState_pc, msTipLp.res, E.eval, BinOp.eval, CmpOp.eval, h25, h26, hcur1_eq, hult]; decide
        refine ih _ (by have h1 : msTipLp.res.steps = 4 := rfl; clear * - h1; omega) t1 (cur + 1) n hlt hn p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 h5_1 ((r1 .x25 (by decide)).trans h25) h26_1 ?_
        intro fuel' t hfl' hpt et mt h25t h26t rt hmt_out
        exact hcont fuel' t (by omega) hpt et mt h25t h26t (fun r hr => (rt r hr).trans (r1 r hr))
          (fun a ha => (hmt_out a ha).trans (by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)]))
      · have hcur_eq : cur + 1 = n := by omega
        have hult : (BitVec.ofNat 64 (cur + 1)).ult (BitVec.ofNat 64 n) = false := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false hlt]
        have p1 : t1.pc = MS 136 := by
          simp only [ht1, Result.toState_pc, msTipLp.res, E.eval, BinOp.eval, CmpOp.eval, h25, h26, hcur1_eq, hult]; decide
        exact hcont _ t1 (by have h1 : msTipLp.res.steps = 4 := rfl; clear * - h1; omega) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 ((r1 .x25 (by decide)).trans h25) (by rw [h26_1, hcur_eq]) r1
          (fun a ha => by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)])

private theorem ms_drain_loop_safe :
    ∀ fuel s i n, 2 ≤ i → i < 412 → n ≤ roomOf i →
      s.pc = MS 140 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
      s.getReg .x25 = BitVec.ofNat 64 n →
      s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) = BitVec.ofNat 64 n →
      (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i) + 8))).toNat ≤ 7260 →
      (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 8))).toNat ≤ 7260 →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 168 → MsEnv t → MsSafeMem t → AtNode i t →
        t.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
        (∃ n', n' ≤ roomOf i ∧ t.getReg .x25 = BitVec.ofNat 64 n') →
        (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
        (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n hi1 hi2 hn hpc e m hat h24 h25 h25_mem hL8 hR8 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i hi1 (by omega)
      have hrbc := row_bounds.2.2.1 i (by omega) hi2
      have sF := symRun_psteps_sound msDrF2 (CodeAt.sub codeAt_search 140 1 (by decide))
        (live_take (live_ms1 140 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sF ?_
      set t1 := msDrF2.res.toState s with ht1
      have r1 : RegsPreserved [.x1] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨t2, k2, hk2, sF2, p2, h5_2, r2, m2⟩ := fix2_psteps hi1 (by omega)
        (by simp only [ht1, Result.toState_pc, msDrF2.res, E.eval]; decide)
        (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (m.of_mem_eq m1) ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
      refine SafeExec.of_psteps sF2 ?_
      have p2' : t2.pc = MS 141 := by
        have h1_1 : t1.getReg .x1 = MS 141 := by simp only [ht1, Result.toState_getReg, msDrF2.res, RegFile.get, E.eval]; decide
        rw [p2, h1_1]; decide
      have sB0 := symRun_psteps_sound msDrBr0 (CodeAt.sub codeAt_search 141 1 (by decide))
        (live_take (live_ms1 141 1 (by decide) (by decide))) t2 p2' trivial (by decide +kernel)
      refine SafeExec.of_psteps sB0 ?_
      set t3 := msDrBr0.res.toState t2 with ht3
      have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t2 _ r (by simp)
      have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans ((m2 a).trans (m1 a))
      have h25_2 : t2.getReg .x25 = BitVec.ofNat 64 n := (r2 .x25 (by decide)).trans ((r1 .x25 (by decide)).trans h25)
      have h24_2 : t2.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)
      have he3 : MsEnv t3 :=
        e.of_preserved (clob := [.x1, .x5]) (fun r hr => (r3 r).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide)))))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hat3 : AtNode i t3 :=
        ⟨(r3 .x8).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1)),
         (r3 .x9).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2))⟩
      by_cases hfull : n ≥ roomOf i
      · have hult : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (roomOf i)) = false := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
        have p3 : t3.pc = MS 168 := by simp only [ht3, Result.toState_pc, msDrBr0.res, E.eval, CmpOp.eval, h25_2, h5_2, hult]; decide
        exact hcont _ t3 (by have h1 : msDrF2.res.steps = 1 := rfl; have h2 : msDrBr0.res.steps = 1 := rfl; clear * - h1 h2 hk2; omega)
          p3 he3 (m.of_mem_eq m3) hat3 ((r3 .x24).trans h24_2) ⟨n, hn, (r3 .x25).trans h25_2⟩
          (fun _ _ _ => m3 _) (fun _ _ _ => m3 _)
      · have hn_lt : n < roomOf i := by omega
        have hult : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (roomOf i)) = true := by
          rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true hn_lt]
        have p3 : t3.pc = MS 142 := by simp only [ht3, Result.toState_pc, msDrBr0.res, E.eval, CmpOp.eval, h25_2, h5_2, hult]; decide
        have h24_3 : t3.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r3 .x24).trans h24_2
        have hst24_eq : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have sB1 := symRun_psteps_sound msDrBr1 (CodeAt.sub codeAt_search 142 2 (by decide))
          (live_take (live_ms1 142 2 (by decide) (by decide))) t3 p3
          (by simp only [Result.obligsSafe, msDrBr1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_3, hst24_eq]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sB1 ?_
        set t4 := msDrBr1.res.toState t3 with ht4
        have r4 : RegsPreserved [.x7] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
        have he4 : MsEnv t4 := he3.of_preserved r4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat4 : AtNode i t4 := ⟨(r4 .x8 (by decide)).trans hat3.1, (r4 .x9 (by decide)).trans hat3.2⟩
        by_cases hnz : s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 24)) ≠ 0#64
        · have hb : (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 24)) != 0#64) = true := bne_iff_ne.mpr hnz
          have p4 : t4.pc = MS 164 := by
            simp only [ht4, Result.toState_pc, msDrBr1.res, E.eval, BinOp.eval, CmpOp.eval, h24_3, hst24_eq, m3, hb]; decide
          have sPa := symRun_psteps_sound msDrPair (CodeAt.sub codeAt_search 164 1 (by decide))
            (live_take (live_ms1 164 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
          refine SafeExec.of_psteps sPa ?_
          set t5 := msDrPair.res.toState t4 with ht5
          have r5 : RegsPreserved [.x1] t4 t5 := SymState.regsPreserved rfl t4 _
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          obtain ⟨t6, k6, hk6, sPr, p6, h10_6, h11_6, r6, m6⟩ := pair_psteps (by omega)
            (by simp only [ht5, Result.toState_pc, msDrPair.res, E.eval]; decide) (m.of_mem_eq m5)
            ((r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans h24_3)) (by rw [m5]; exact hnz)
          refine SafeExec.of_psteps sPr ?_
          have p6' : t6.pc = MS 165 := by
            have h1_5 : t5.getReg .x1 = MS 165 := by simp only [ht5, Result.toState_getReg, msDrPair.res, RegFile.get, E.eval]; decide
            rw [p6, h1_5]; decide
          have sNx := symRun_psteps_sound msDrNext (CodeAt.sub codeAt_search 165 1 (by decide))
            (live_take (live_ms1 165 1 (by decide) (by decide))) t6 p6' trivial (by decide +kernel)
          refine SafeExec.of_psteps sNx ?_
          set t7 := msDrNext.res.toState t6 with ht7
          have r7 : RegsPreserved [.x1] t6 t7 := SymState.regsPreserved rfl t6 _
          have m7 : ∀ a, t7.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans ((m6 a).trans (m5 a))
          set a10 := (t6.getReg .x10).toNat
          set b11 := (t6.getReg .x11).toNat
          refine next_pair_safe hi1 hi2 h10_6 h11_6 (by simp only [ht7, Result.toState_pc, msDrNext.res, E.eval]; decide)
            (he4.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11])
              (fun r hr => (r7 r (not_mem_of_sub hr (by decide))).trans ((r6 r (not_mem_of_sub hr (by decide))).trans (r5 r (not_mem_of_sub hr (by decide)))))
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m.of_mem_eq m7)
            ⟨(r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1)),
             (r7 .x9 (by decide)).trans ((r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2))⟩
            (by rw [r7 .x10 (by decide)]; exact BitVec.eq_of_toNat_eq (by simp only [wof, a10]; omega))
            (by rw [r7 .x11 (by decide)]; exact BitVec.eq_of_toNat_eq (by simp only [wof, b11]; omega))
            ((r7 .x24 (by decide)).trans ((r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans h24_3)))) ?_
          intro fuel8 t8 hfl8 p8 x12_8 e8 m8 r8 m8_st0 m8_st8
          have p8' : t8.pc = MS 166 := by
            have h1_7 : t7.getReg .x1 = MS 166 := by simp only [ht7, Result.toState_getReg, msDrNext.res, RegFile.get, E.eval]; decide
            rw [p8, h1_7]; decide
          have sAp0 := symRun_psteps_sound msDrApp (CodeAt.sub codeAt_search 166 1 (by decide))
            (live_take (live_ms1 166 1 (by decide) (by decide))) t8 p8' trivial (by decide +kernel)
          refine SafeExec.of_psteps sAp0 ?_
          set t9 := msDrApp.res.toState t8 with ht9
          have r9 : RegsPreserved [.x1] t8 t9 := SymState.regsPreserved rfl t8 _
          have m9 : ∀ a, t9.getMem a = t8.getMem a := SymState.memEq_of_nil rfl t8 _
          have hat9 : AtNode i t9 :=
            ⟨(r9 .x8 (by decide)).trans ((r8 .x8 (by decide)).trans ((r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1)))),
             (r9 .x9 (by decide)).trans ((r8 .x9 (by decide)).trans ((r7 .x9 (by decide)).trans ((r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2))))⟩
          have h24_9 : t9.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
            (r9 .x24 (by decide)).trans ((r8 .x24 (by decide)).trans ((r7 .x24 (by decide)).trans ((r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans h24_3)))))
          have h25_9 : t9.getReg .x25 = BitVec.ofNat 64 n :=
            (r9 .x25 (by decide)).trans ((r8 .x25 (by decide)).trans ((r7 .x25 (by decide)).trans ((r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans ((r4 .x25 (by decide)).trans ((r3 .x25).trans h25_2))))))
          obtain ⟨t10, sAp, p10, h25_10, e10, m10, r10, m10_st0i, m10_st0, m10_st8, _⟩ := append_psteps hi1 (by omega) (by omega)
            (by simp only [ht9, Result.toState_pc, msDrApp.res, E.eval]; decide)
            (e8.of_preserved r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m8.of_mem_eq m9) hat9 h24_9 h25_9 (by rw [r9 .x12 (by decide)]; exact x12_8)
          refine SafeExec.of_psteps sAp ?_
          have p10' : t10.pc = MS 167 := by
            have h1_9 : t9.getReg .x1 = MS 167 := by simp only [ht9, Result.toState_getReg, msDrApp.res, RegFile.get, E.eval]; decide
            rw [p10, h1_9]; decide
          have sBk := symRun_psteps_sound msDrAppBk (CodeAt.sub codeAt_search 167 1 (by decide))
            (live_take (live_ms1 167 1 (by decide) (by decide))) t10 p10' trivial (by decide +kernel)
          refine SafeExec.of_psteps sBk ?_
          set t11 := msDrAppBk.res.toState t10 with ht11
          have r11 : ∀ r, t11.getReg r = t10.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t10 _ r (by simp)
          have m11 : ∀ a, t11.getMem a = t10.getMem a := SymState.memEq_of_nil rfl t10 _
          have hst8_11 : ∀ j < 824, t11.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) := fun j hj => by
            rw [m11, m10_st8 j hj, m9, m8_st8 j hj, m7]
          refine ih _ (by have h1 : msDrF2.res.steps = 1 := rfl; have h2 : msDrBr0.res.steps = 1 := rfl; clear * - h1 h2 hk2 hfl8; omega)
            t11 i (n + 1) hi1 hi2 (by omega) (by simp only [ht11, Result.toState_pc, msDrAppBk.res, E.eval]; decide)
            (e10.of_regs (r11 _) (r11 _) (r11 _) (r11 _) (r11 _) (r11 _) (r11 _)) (m10.of_mem_eq m11)
            ⟨(r11 .x8).trans ((r10 .x8 (by decide)).trans hat9.1), (r11 .x9).trans ((r10 .x9 (by decide)).trans hat9.2)⟩
            ((r11 .x24).trans ((r10 .x24 (by decide)).trans h24_9)) ((r11 .x25).trans h25_10)
            ((m11 _).trans m10_st0i)
            (by rw [hst8_11 (2 * i) (by omega)]; exact hL8) (by rw [hst8_11 (2 * i + 1) (by omega)]; exact hR8) ?_
          intro fuel' t hfl' hpt et mt hatt h24t hn't hst0t hst8t
          refine hcont fuel' t (by omega) hpt et mt hatt h24t hn't ?_ ?_
          · intro j hj hne; rw [hst0t j hj hne, m11, m10_st0 j hj hne, m9, m8_st0 j hj, m7]
          · intro j hj hne; rw [hst8t j hj hne, hst8_11 j hj]
        · push Not at hnz
          have p4 : t4.pc = MS 144 := by
            simp only [ht4, Result.toState_pc, msDrBr1.res, E.eval, BinOp.eval, CmpOp.eval, h24_3, hst24_eq, m3, hnz]; decide
          have h24_4 : t4.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r4 .x24 (by decide)).trans h24_3
          have h64i : BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (64 * i) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
          have hst8i : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have hst8L : (0x110000#64 + BitVec.ofNat 64 (64 * i)) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * (2 * i) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have hst8R : (0x110000#64 + BitVec.ofNat 64 (64 * i)) + 40#64 = 0x110000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have hoblC : msDrChk.res.obligsSafe t4 := by
            simp only [Result.obligsSafe, msDrChk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
              h24_4, hat4.1, he4.x22, sh_6, h64i, hst8i, hst8L, hst8R]
            refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
              align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega)),
              align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))⟩
          have sCk := symRun_psteps_sound msDrChk (CodeAt.sub codeAt_search 144 7 (by decide))
            (live_take (live_ms1 144 7 (by decide) (by decide))) t4 p4 hoblC (by decide +kernel)
          refine SafeExec.of_psteps sCk ?_
          set t5 := msDrChk.res.toState t4 with ht5
          have r5 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] t4 t5 := SymState.regsPreserved rfl t4 _
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          have he5 : MsEnv t5 := he4.of_preserved r5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hat5 : AtNode i t5 := ⟨(r5 .x8 (by decide)).trans hat4.1, (r5 .x9 (by decide)).trans hat4.2⟩
          set w5 := s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 8))
          set wL := s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i) + 8))
          set wR := s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 8))
          have hwLR_to : (wL + wR).toNat = wL.toNat + wR.toNat := by rw [wadd, Nat.mod_eq_of_lt (by omega)]
          by_cases hge : w5.toNat ≥ wL.toNat + wR.toNat
          · have hult : w5.ult (wL + wR) = false := by rw [BitVec.ult, hwLR_to, decide_eq_false (by omega)]
            have p5 : t5.pc = MS 168 := by
              simp only [ht5, Result.toState_pc, msDrChk.res, E.eval, BinOp.eval, CmpOp.eval, h24_4, hat4.1, he4.x22, sh_6, h64i, hst8i, hst8L, hst8R, m4, w5, wL, wR, hult]; decide
            exact hcont _ t5 (by have h1 : msDrF2.res.steps = 1 := rfl; have h2 : msDrBr0.res.steps = 1 := rfl; clear * - h1 h2 hk2; omega)
              p5 he5 (m.of_mem_eq m5) hat5 ((r5 .x24 (by decide)).trans h24_4) ⟨n, hn, (r5 .x25 (by decide)).trans ((r4 .x25 (by decide)).trans ((r3 .x25).trans h25_2))⟩
              (fun _ _ _ => m5 _) (fun _ _ _ => m5 _)
          · have hw5_lt : w5.toNat < wL.toNat + wR.toNat := by omega
            have hult : w5.ult (wL + wR) = true := by rw [BitVec.ult, hwLR_to, decide_eq_true hw5_lt]
            have p5 : t5.pc = MS 151 := by
              simp only [ht5, Result.toState_pc, msDrChk.res, E.eval, BinOp.eval, CmpOp.eval, h24_4, hat4.1, he4.x22, sh_6, h64i, hst8i, hst8L, hst8R, m4, w5, wL, wR, hult]; decide
            have h5_5 : t5.getReg .x5 = w5 := by simp only [ht5, Result.toState_getReg, msDrChk.res, RegFile.get, E.eval, BinOp.eval, h24_4, hst8i, m4, w5]
            have h7_5 : t5.getReg .x7 = wL := by simp only [ht5, Result.toState_getReg, msDrChk.res, RegFile.get, E.eval, BinOp.eval, hat4.1, he4.x22, sh_6, h64i, hst8L, m4, wL]
            have h28_5 : t5.getReg .x28 = wR := by simp only [ht5, Result.toState_getReg, msDrChk.res, RegFile.get, E.eval, BinOp.eval, hat4.1, he4.x22, sh_6, h64i, hst8R, m4, wR]
            have sS0 := symRun_psteps_sound msDrSide0 (CodeAt.sub codeAt_search 151 3 (by decide))
              (live_take (live_ms1 151 3 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
            refine SafeExec.of_psteps sS0 ?_
            set t6a := msDrSide0.res.toState t5 with ht6a
            have r6a : RegsPreserved [.x6, .x10] t5 t6a := SymState.regsPreserved rfl t5 _
            have m6a : ∀ a, t6a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t5 _ a).trans (m5 a)
            have h6_6a : t6a.getReg .x6 = w5 &&& 1#64 := by simp only [ht6a, Result.toState_getReg, msDrSide0.res, RegFile.get, E.eval, BinOp.eval, h5_5]
            obtain ⟨t6, k6, sS1, p6, h7_6, h6_6, r6, m6⟩ :
                ∃ t6 k6, PSteps kgGuestImage LivePC t6a k6 k6 t6 ∧ t6.pc = MS 155 ∧
                  (t6.getReg .x7).toNat ≤ 7260 ∧ (t6.getReg .x6 = 0#64 ∨ t6.getReg .x6 = 1#64) ∧
                  RegsPreserved [.x7] t6a t6 ∧ (∀ a, t6.getMem a = s.getMem a) := by
              by_cases hev : (w5 &&& 1#64) = 0#64
              · have p6a : t6a.pc = MS 155 := by simp only [ht6a, Result.toState_pc, msDrSide0.res, E.eval, BinOp.eval, CmpOp.eval, h5_5, hev]; decide
                exact ⟨t6a, 0, PSteps.refl t6a, p6a, by rw [r6a .x7 (by decide), h7_5]; exact hL8, Or.inl (h6_6a.trans hev), fun _ _ => rfl, m6a⟩
              · have hne : ((w5 &&& 1#64) == 0#64) = false := beq_false_of_ne hev
                have hbit1 : (w5 &&& 1#64) = 1#64 := by
                  have hle : (w5 &&& 1#64).toNat ≤ 1 := bv_and_le_right w5 1#64
                  have hpos : 0 < (w5 &&& 1#64).toNat := by by_contra h0; exact hev (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
                  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
                have p6a : t6a.pc = MS 154 := by simp only [ht6a, Result.toState_pc, msDrSide0.res, E.eval, BinOp.eval, CmpOp.eval, h5_5, hne]; decide
                have s1 := symRun_psteps_sound msDrSide1 (CodeAt.sub codeAt_search 154 1 (by decide))
                  (live_take (live_ms1 154 1 (by decide) (by decide))) t6a p6a trivial (by decide +kernel)
                set t6 := msDrSide1.res.toState t6a with ht6
                have r6' : RegsPreserved [.x7] t6a t6 := SymState.regsPreserved rfl t6a _
                exact ⟨t6, 1, s1, rfl, by simp only [ht6, Result.toState_getReg, msDrSide1.res, RegFile.get, E.eval, BinOp.eval, r6a .x28 (by decide), h28_5, BitVec.add_zero]; exact hR8,
                  Or.inr ((r6' .x6 (by decide)).trans (h6_6a.trans hbit1)), r6', fun a => (SymState.memEq_of_nil rfl t6a _ a).trans (m6a a)⟩
            refine SafeExec.of_psteps sS1 ?_
            have sCm := symRun_psteps_sound msDrCmp (CodeAt.sub codeAt_search 155 1 (by decide))
              (live_take (live_ms1 155 1 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
            refine SafeExec.of_psteps sCm ?_
            set t7 := msDrCmp.res.toState t6 with ht7
            have r7 : ∀ r, t7.getReg r = t6.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t6 _ r (by simp)
            have m7 : ∀ a, t7.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans (m6 a)
            have he7 : MsEnv t7 :=
              he5.of_preserved (clob := [.x6, .x7, .x10])
                (fun r hr => (r7 r).trans ((r6 r (not_mem_of_sub hr (by decide))).trans (r6a r (not_mem_of_sub hr (by decide)))))
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hat7 : AtNode i t7 :=
              ⟨(r7 .x8).trans ((r6 .x8 (by decide)).trans ((r6a .x8 (by decide)).trans hat5.1)),
               (r7 .x9).trans ((r6 .x9 (by decide)).trans ((r6a .x9 (by decide)).trans hat5.2))⟩
            by_cases hlt10 : (t6.getReg .x10).toNat < (t6.getReg .x7).toNat
            · have hult : (t6.getReg .x10).ult (t6.getReg .x7) = true := by rw [BitVec.ult, decide_eq_true hlt10]
              have p7 : t7.pc = MS 159 := by simp only [ht7, Result.toState_pc, msDrCmp.res, E.eval, CmpOp.eval, hult]; decide
              have sRd0 := symRun_psteps_sound msDrRd (CodeAt.sub codeAt_search 159 4 (by decide))
                (live_take (live_ms1 159 4 (by decide) (by decide))) t7 p7 trivial (by decide +kernel)
              refine SafeExec.of_psteps sRd0 ?_
              set t8 := msDrRd.res.toState t7 with ht8
              have r8 : RegsPreserved [.x1, .x8, .x9] t7 t8 := SymState.regsPreserved rfl t7 _
              have m8 : ∀ a, t8.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t7 _ a).trans (m7 a)
              set cbit : Nat := if t6.getReg .x6 = 0#64 then 0 else 1
              have hcbit_eq : t6.getReg .x6 = BitVec.ofNat 64 cbit := by rcases h6_6 with h | h <;> simp [cbit, h]
              have hc_lt : 2 * i + cbit < 824 := by rcases h6_6 with h | h <;> simp [cbit, h] <;> omega
              have hclog : Nat.log2 (2 * i + cbit) = Nat.log2 i + 1 := by
                rcases h6_6 with h | h <;> simp only [cbit, h, ↓reduceIte, Nat.add_zero]
                · exact hrbc.2.1
                · exact hrbc.2.2.1
              have hcdiv : (2 * i + cbit) / 2 = i := by simp only [cbit]; split <;> omega
              have hat8 : AtNode (2 * i + cbit) t8 := by
                refine ⟨?_, ?_⟩
                · simp only [ht8, Result.toState_getReg, msDrRd.res, RegFile.get, E.eval, BinOp.eval, hat7.1, r7 .x6, hcbit_eq, sh_1]
                  apply BitVec.eq_of_toNat_eq; simp only [wadd, BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
                · simp only [ht8, Result.toState_getReg, msDrRd.res, RegFile.get, E.eval, BinOp.eval, hat7.2, hclog]
                  apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
              set idx := (t6.getReg .x10).toNat
              have hidx_lt : idx < 15360 := by omega
              obtain ⟨t9, k9, c9, hk9, sRd, p9, hat9, h24_9, h25_9, _, e9, m9, m9_st0, m9_st8⟩ := read_psteps (i := 2 * i + cbit) (idx := idx)
                (by omega) hc_lt hidx_lt (by simp only [ht8, Result.toState_pc, msDrRd.res, E.eval]; decide)
                (he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (m.of_mem_eq m8) hat8 (by rw [r8 .x10 (by decide), r7 .x10]; exact BitVec.eq_of_toNat_eq (by simp only [wof, idx]; omega))
              refine SafeExec.of_psteps sRd ?_
              have p9' : t9.pc = MS 163 := by
                have h1_8 : t8.getReg .x1 = MS 163 := by simp only [ht8, Result.toState_getReg, msDrRd.res, RegFile.get, E.eval]; decide
                rw [p9, h1_8]; decide
              have sBk := symRun_psteps_sound msDrRdBk (CodeAt.sub codeAt_search 163 1 (by decide))
                (live_take (live_ms1 163 1 (by decide) (by decide))) t9 p9' trivial (by decide +kernel)
              refine SafeExec.of_psteps sBk ?_
              set t10 := msDrRdBk.res.toState t9 with ht10
              have r10 : ∀ r, t10.getReg r = t9.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t9 _ r (by simp)
              have m10 : ∀ a, t10.getMem a = t9.getMem a := SymState.memEq_of_nil rfl t9 _
              rw [hcdiv] at hat9 h24_9 h25_9 m9_st8
              have h25_10 : t10.getReg .x25 = BitVec.ofNat 64 n := by rw [r10 .x25, h25_9, m8, h25_mem]
              have h25_mem10 : t10.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) = BitVec.ofNat 64 n := by
                rw [m10, m9_st0 i (by omega), m8, h25_mem]
              refine ih _ (by have h1 : msDrF2.res.steps = 1 := rfl; clear * - h1 hk2 hk9; omega)
                t10 i n hi1 hi2 hn (by simp only [ht10, Result.toState_pc, msDrRdBk.res, E.eval]; decide)
                (e9.of_regs (r10 _) (r10 _) (r10 _) (r10 _) (r10 _) (r10 _) (r10 _)) (m9.of_mem_eq m10)
                ⟨(r10 .x8).trans hat9.1, (r10 .x9).trans hat9.2⟩ ((r10 .x24).trans h24_9) h25_10 h25_mem10
                (by rw [m10, m9_st8 (2 * i) (by omega) (by omega), m8]; exact hL8)
                (by rw [m10, m9_st8 (2 * i + 1) (by omega) (by omega), m8]; exact hR8) ?_
              intro fuel' t hfl' hpt et mt hatt h24t hn't hst0t hst8t
              refine hcont fuel' t (by omega) hpt et mt hatt h24t hn't ?_ ?_
              · intro j hj hne; rw [hst0t j hj hne, m10, m9_st0 j hj, m8]
              · intro j hj hne; rw [hst8t j hj hne, m10, m9_st8 j hj hne, m8]
            · have hult : (t6.getReg .x10).ult (t6.getReg .x7) = false := by rw [BitVec.ult, decide_eq_false hlt10]
              have p7 : t7.pc = MS 156 := by simp only [ht7, Result.toState_pc, msDrCmp.res, E.eval, CmpOp.eval, hult]; decide
              have h24_7 : t7.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r7 .x24).trans ((r6 .x24 (by decide)).trans ((r6a .x24 (by decide)).trans ((r5 .x24 (by decide)).trans h24_4)))
              have sSk := symRun_psteps_sound msDrSkip (CodeAt.sub codeAt_search 156 3 (by decide))
                (live_take (live_ms1 156 3 (by decide) (by decide))) t7 p7
                (by simp only [Result.obligsSafe, msDrSkip.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_7, hst8i]
                    exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
              refine SafeExec.of_psteps sSk ?_
              set t8 := msDrSkip.res.toState t7 with ht8
              have r8 : RegsPreserved [.x5] t7 t8 := SymState.regsPreserved rfl t7 _
              have hm8 : ∀ a, t8.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) then t7.getReg .x5 + 1#64 else s.getMem a := fun a => by
                simp only [ht8, Result.toState, SymState.toState_getMem, msDrSkip.res, memEval, Addr.eval, E.eval, BinOp.eval, h24_7, hst8i, m7]
              have hmt8 : MsSafeMem t8 := m.of_set_st8 (by omega) hm8
              refine ih _ (by have h1 : msDrF2.res.steps = 1 := rfl; have h2 : msDrSkip.res.steps = 3 := rfl; clear * - h1 h2 hk2; omega)
                t8 i n hi1 hi2 hn (by simp only [ht8, Result.toState_pc, msDrSkip.res, E.eval]; decide)
                (he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                hmt8 ⟨(r8 .x8 (by decide)).trans hat7.1, (r8 .x9 (by decide)).trans hat7.2⟩
                ((r8 .x24 (by decide)).trans h24_7) ((r8 .x25 (by decide)).trans ((r7 .x25).trans ((r6 .x25 (by decide)).trans ((r6a .x25 (by decide)).trans ((r5 .x25 (by decide)).trans ((r4 .x25 (by decide)).trans ((r3 .x25).trans h25_2)))))))
                (by rw [hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]; exact h25_mem)
                (by rw [hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]; exact hL8)
                (by rw [hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]; exact hR8) ?_
              intro fuel' t hfl' hpt et mt hatt h24t hn't hst0t hst8t
              refine hcont fuel' t (by omega) hpt et mt hatt h24t hn't ?_ ?_
              · intro j hj hne; rw [hst0t j hj hne, hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
              · intro j hj hne; rw [hst8t j hj hne, hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]

private theorem ms_hd_zero_loop_safe :
    ∀ fuel s cur lim, lim < 15360 → (cur = 0 ∨ cur < lim) →
      s.pc = MS 175 → MsEnv s → MsSafeMem s →
      s.getReg .x6 = 0x118000#64 + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x5 = 0x118000#64 + BitVec.ofNat 64 (8 * lim) →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 178 → MsEnv t → MsSafeMem t →
        RegsPreserved [.x6] s t →
        (∀ a : Word, ¬ (0x118000 ≤ a.toNat ∧ a.toNat < 0x146000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s cur lim hlim hcur hpc e m h6 h5 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hcur_lt : cur < 15360 := by omega
      have h6_to : (0x118000#64 + BitVec.ofNat 64 (8 * cur)).toNat = 0x118000 + 8 * cur := by simp only [wadd, wof]; omega
      have h6_add : (0x118000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).toNat = 0x118000 + 8 * (cur + 1) := by simp only [wadd, wof]; omega
      have h5_to : (0x118000#64 + BitVec.ofNat 64 (8 * lim)).toNat = 0x118000 + 8 * lim := by simp only [wadd, wof]; omega
      have sZ := symRun_psteps_sound msHdZr (CodeAt.sub codeAt_search 175 3 (by decide))
        (live_take (live_ms1 175 3 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, msHdZr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h6, BitVec.add_zero]
            exact align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sZ ?_
      set t1 := msHdZr.res.toState s with ht1
      have r1 : RegsPreserved [.x6] s t1 := SymState.regsPreserved rfl s _
      have hm1 : ∀ a, t1.getMem a = if a = 0x118000#64 + BitVec.ofNat 64 (8 * cur) then 0#64 else s.getMem a := fun a => by
        simp only [ht1, Result.toState, SymState.toState_getMem, msHdZr.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero]
      have hmt1 : MsSafeMem t1 := m.of_set_hd (by omega) (by omega) (by decide) hm1
      have h6_1 : t1.getReg .x6 = 0x118000#64 + BitVec.ofNat 64 (8 * (cur + 1)) := by
        simp only [ht1, Result.toState_getReg, msHdZr.res, RegFile.get, E.eval, BinOp.eval, h6]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      by_cases hlt : cur + 1 < lim
      · have hult : (0x118000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).ult (0x118000#64 + BitVec.ofNat 64 (8 * lim)) = true := by
          rw [BitVec.ult, h6_add, h5_to, decide_eq_true (by omega)]
        have p1 : t1.pc = MS 175 := by
          simp only [ht1, Result.toState_pc, msHdZr.res, E.eval, BinOp.eval, CmpOp.eval, h6, h5, hult]; decide
        refine ih _ (by have h1 : msHdZr.res.steps = 3 := rfl; clear * - h1; omega) t1 (cur + 1) lim hlim (Or.inr hlt) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 h6_1 ((r1 .x5 (by decide)).trans h5) ?_
        intro fuel' t hfl' hpt et mt rt hmt_out
        exact hcont fuel' t (by omega) hpt et mt (fun r hr => (rt r hr).trans (r1 r hr))
          (fun a ha => (hmt_out a ha).trans (by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)]))
      · have hult : (0x118000#64 + BitVec.ofNat 64 (8 * cur) + 8#64).ult (0x118000#64 + BitVec.ofNat 64 (8 * lim)) = false := by
          rw [BitVec.ult, h6_add, h5_to, decide_eq_false (by omega)]
        have p1 : t1.pc = MS 178 := by
          simp only [ht1, Result.toState_pc, msHdZr.res, E.eval, BinOp.eval, CmpOp.eval, h6, h5, hult]; decide
        exact hcont _ t1 (by have h1 : msHdZr.res.steps = 3 := rfl; clear * - h1; omega) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt1 r1 (fun a ha => by rw [hm1, if_neg (by intro he; rw [he] at ha; omega)])

private theorem ms_hd_build_loop_safe :
    ∀ fuel s i cur, 2 ≤ i → i < 412 → cur < 15360 →
      s.pc = MS 188 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x5 = BitVec.ofNat 64 cur →
      s.getReg .x6 = ebOf i + BitVec.ofNat 64 (24 * cur) →
      s.getReg .x30 = 0x172000#64 + BitVec.ofNat 64 (8 * cur) →
      s.getReg .x31 = 0x118000#64 →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 200 → MsEnv t → MsSafeMem t → AtNode i t →
        RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t →
        (∀ a : Word, ¬ (0x118000 ≤ a.toNat ∧ a.toNat < 0x146000) → ¬ (0x172000 ≤ a.toNat ∧ a.toNat < 0x190000) → t.getMem a = s.getMem a) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i cur hi1 hi2 hcur hpc e m hat h5 h6 h30 h31 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have sBr := symRun_psteps_sound msHdBr (CodeAt.sub codeAt_search 188 1 (by decide))
        (live_take (live_ms1 188 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := msHdBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      cases cur with
      | zero =>
        have p1 : t1.pc = MS 200 := by simp only [ht1, Result.toState_pc, msHdBr.res, E.eval, CmpOp.eval, h5]; decide
        exact hcont _ t1 (by have h1 : msHdBr.res.steps = 1 := rfl; clear * - h1; omega) p1
          (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
          ⟨(r1 .x8).trans hat.1, (r1 .x9).trans hat.2⟩ (fun r _ => r1 r) (fun a _ _ => m1 a)
      | succ k =>
        have hne : (BitVec.ofNat 64 (k + 1) == 0#64) = false :=
          beq_false_of_ne (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
        have p1 : t1.pc = MS 189 := by simp only [ht1, Result.toState_pc, msHdBr.res, E.eval, CmpOp.eval, h5, hne]; decide
        have h5_1 : t1.getReg .x5 = BitVec.ofNat 64 (k + 1) := (r1 .x5).trans h5
        have h6_1 : t1.getReg .x6 = ebOf i + BitVec.ofNat 64 (24 * (k + 1)) := (r1 .x6).trans h6
        have h30_1 : t1.getReg .x30 = 0x172000#64 + BitVec.ofNat 64 (8 * (k + 1)) := (r1 .x30).trans h30
        have h31_1 : t1.getReg .x31 = 0x118000#64 := (r1 .x31).trans h31
        have hrb := row_bounds.2.1 i hi1 (by omega)
        have h6_sub : (ebOf i + BitVec.ofNat 64 (24 * (k + 1))) + 0xffffffffffffffe8#64 = ebOf i + BitVec.ofNat 64 (24 * k) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h6_m8 : (ebOf i + BitVec.ofNat 64 (24 * (k + 1))) + 0xfffffffffffffff8#64 = ebOf i + BitVec.ofNat 64 (24 * k + 16) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h30_sub : (0x172000#64 + BitVec.ofNat 64 (8 * (k + 1))) + 0xfffffffffffffff8#64 = 0x172000#64 + BitVec.ofNat 64 (8 * k) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have ha16 := eb_addr_props hi1 (by omega) (k := k) (o := 16) (by omega) (Or.inr (Or.inr rfl))
        have hlanes : LanesOk (s.getMem (ebOf i + BitVec.ofNat 64 (24 * k + 16))) :=
          m.ent _ ha16.2.1 ha16.2.2.1 (ha16.2.2.2.2.1 rfl)
        have hshl := lanesOk_lane0_shl3 hlanes
        set hdA : Word := 0x118000#64 + ((s.getMem (ebOf i + BitVec.ofNat 64 (24 * k + 16)) <<< 48) >>> 45)
        have hhdA : 0x118000 ≤ hdA.toNat ∧ hdA.toNat < 0x146000 ∧ hdA.toNat % 8 = 0 := by
          simp only [hdA, wadd, show (0x118000#64 : Word).toNat = 0x118000 from rfl]; omega
        have hnxA : (0x172000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x172000 + 8 * k := by simp only [wadd, wof]; omega
        have hoblLp : msHdLp.res.obligsSafe t1 := by
          simp only [Result.obligsSafe, msHdLp.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            h6_1, h30_1, h31_1, m1, h6_sub, h6_m8, h30_sub, sh_48, sh_45, BitVec.add_zero]
          change safeAccessValid (0x172000#64 + BitVec.ofNat 64 (8 * k)) 8 = true ∧ safeAccessValid hdA 8 = true ∧
            safeAccessValid (ebOf i + BitVec.ofNat 64 (24 * k + 16)) 8 = true
          refine ⟨align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe hhdA.2.2 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega)),
            align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩
        have sLp := symRun_psteps_sound msHdLp (CodeAt.sub codeAt_search 189 11 (by decide))
          (live_take (live_ms1 189 11 (by decide) (by decide))) t1 p1 hoblLp (by decide +kernel)
        refine SafeExec.of_psteps sLp ?_
        set t2 := msHdLp.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] t1 t2 := SymState.regsPreserved rfl t1 _
        have hm2 : ∀ a, t2.getMem a =
            if a = hdA then BitVec.ofNat 64 (k + 1)
            else if a = 0x172000#64 + BitVec.ofNat 64 (8 * k) then s.getMem hdA
            else s.getMem a := fun a => by
          simp only [ht2, Result.toState, SymState.toState_getMem, msHdLp.res, memEval, Addr.eval, E.eval, BinOp.eval,
            h5_1, h6_1, h30_1, h31_1, m1, h6_sub, h6_m8, h30_sub, sh_48, sh_45, BitVec.add_zero, hdA]
        have hmt2 : MsSafeMem t2 := m.of_set_mem fun a => by
          by_cases h1 : a = hdA
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1 ▸ hhdA.1, h1 ▸ hhdA.2.1, by rw [hm2, if_pos h1, wof]; omega⟩)))))
          · by_cases h2 : a = 0x172000#64 + BitVec.ofNat 64 (8 * k)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h2]; omega, by rw [h2]; omega,
                by rw [hm2, if_neg h1, if_pos h2]; exact m.hd hdA hhdA.1 hhdA.2.1 hhdA.2.2⟩))))))
            · exact Or.inl (by rw [hm2, if_neg h1, if_neg h2])
        have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 k := by
          simp only [ht2, Result.toState_getReg, msHdLp.res, RegFile.get, E.eval, BinOp.eval, h5_1]
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h6_2 : t2.getReg .x6 = ebOf i + BitVec.ofNat 64 (24 * k) := by
          simp only [ht2, Result.toState_getReg, msHdLp.res, RegFile.get, E.eval, BinOp.eval, h6_1, h6_sub]
        have h30_2 : t2.getReg .x30 = 0x172000#64 + BitVec.ofNat 64 (8 * k) := by
          simp only [ht2, Result.toState_getReg, msHdLp.res, RegFile.get, E.eval, BinOp.eval, h30_1, h30_sub]
        refine ih _ (by have h1 : msHdBr.res.steps = 1 := rfl; have h2 : msHdLp.res.steps = 11 := rfl; clear * - h1 h2; omega)
          t2 i k hi1 hi2 (by omega) (by simp only [ht2, Result.toState_pc, msHdLp.res, E.eval]; decide)
          (e.of_preserved (clob := [.x5, .x6, .x7, .x28, .x29, .x30]) (fun r hr => (r2 r hr).trans (r1 r))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt2 ⟨(r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩
          h5_2 h6_2 h30_2 ((r2 .x31 (by decide)).trans h31_1) ?_
        intro fuel' t hfl' hpt et mt hatt rt hmt_out
        exact hcont fuel' t (by omega) hpt et mt hatt (fun r hr => (rt r hr).trans ((r2 r hr).trans (r1 r)))
          (fun a ha1 ha2 => (hmt_out a ha1 ha2).trans (by
            rw [hm2, if_neg (by intro he; rw [he] at ha1; omega), if_neg (by intro he; rw [he] at ha2; omega)]))

private theorem ms_offer_inner_safe :
    ∀ fuel s i n np, 2 ≤ i → i < 412 → n ≤ roomOf i + np → np ≤ roomOf i →
      s.pc = MS 232 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
      s.getReg .x25 = BitVec.ofNat 64 n → s.getReg .x26 = BitVec.ofNat 64 np →
      0 < (s.getReg .x27).toNat → (s.getReg .x27).toNat < 16384 →
      (s.getMem 0xfffd60#64).toNat < 16384 →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 261 → MsEnv t → MsSafeMem t → AtNode i t →
        t.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
        t.getReg .x27 = s.getReg .x27 →
        (∃ n' np', n' ≤ roomOf i + np' ∧ np' ≤ roomOf i ∧ t.getReg .x25 = BitVec.ofNat 64 n' ∧ t.getReg .x26 = BitVec.ofNat 64 np') →
        (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
        (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n np hi1 hi2 hn hnp hpc e m hat h24 h25 h26 h27p h27l hm112 hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i hi1 (by omega)
      have s0 := symRun_psteps_sound msOfIn0 (CodeAt.sub codeAt_search 232 2 (by decide))
        (live_take (live_ms1 232 2 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, msOfIn0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.sp]; decide) (by decide +kernel)
      refine SafeExec.of_psteps s0 ?_
      set t1 := msOfIn0.res.toState s with ht1
      have r1 : RegsPreserved [.x7] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      set w7 := s.getMem 0xfffd60#64
      have hw7_eq : s.getMem (0xfffcf0#64 + 112#64) = w7 := rfl
      by_cases hw7z : w7 = 0#64
      · have p1 : t1.pc = MS 261 := by simp only [ht1, Result.toState_pc, msOfIn0.res, E.eval, BinOp.eval, CmpOp.eval, e.sp, hw7_eq, hw7z]; decide
        exact hcont _ t1 (by have h1 : msOfIn0.res.steps = 2 := rfl; clear * - h1; omega) p1
          (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m1) ⟨(r1 .x8 (by decide)).trans hat.1, (r1 .x9 (by decide)).trans hat.2⟩
          ((r1 .x24 (by decide)).trans h24) (r1 .x27 (by decide))
          ⟨n, np, hn, hnp, (r1 .x25 (by decide)).trans h25, (r1 .x26 (by decide)).trans h26⟩
          (fun _ _ _ => m1 _) (fun _ _ => m1 _)
      · have hw7ne : (w7 == 0#64) = false := beq_false_of_ne hw7z
        have hw7p : 0 < w7.toNat := by by_contra h0; exact hw7z (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
        have p1 : t1.pc = MS 234 := by simp only [ht1, Result.toState_pc, msOfIn0.res, E.eval, BinOp.eval, CmpOp.eval, e.sp, hw7_eq, hw7ne]; decide
        have h7_1 : t1.getReg .x7 = w7 := by simp only [ht1, Result.toState_getReg, msOfIn0.res, RegFile.get, E.eval, BinOp.eval, e.sp, hw7_eq]
        have sF := symRun_psteps_sound msOfInF2 (CodeAt.sub codeAt_search 234 1 (by decide))
          (live_take (live_ms1 234 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sF ?_
        set t2 := msOfInF2.res.toState t1 with ht2
        have r2 : RegsPreserved [.x1] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        obtain ⟨t3, k3, hk3, sF2, p3, h5_3, r3, m3⟩ := fix2_psteps hi1 (by omega)
          (by simp only [ht2, Result.toState_pc, msOfInF2.res, E.eval]; decide)
          (e.of_preserved (clob := [.x1, .x7]) (fun r hr => (r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2)
          ⟨(r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2)⟩
        refine SafeExec.of_psteps sF2 ?_
        have p3' : t3.pc = MS 235 := by
          have h1_2 : t2.getReg .x1 = MS 235 := by simp only [ht2, Result.toState_getReg, msOfInF2.res, RegFile.get, E.eval]; decide
          rw [p3, h1_2]; decide
        have sBr := symRun_psteps_sound msOfInBr (CodeAt.sub codeAt_search 235 1 (by decide))
          (live_take (live_ms1 235 1 (by decide) (by decide))) t3 p3' trivial (by decide +kernel)
        refine SafeExec.of_psteps sBr ?_
        set t4 := msOfInBr.res.toState t3 with ht4
        have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
        have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans ((m3 a).trans (m2 a))
        have h26_3 : t3.getReg .x26 = BitVec.ofNat 64 np := (r3 .x26 (by decide)).trans ((r2 .x26 (by decide)).trans ((r1 .x26 (by decide)).trans h26))
        have he4 : MsEnv t4 :=
          e.of_preserved (clob := [.x1, .x5, .x7])
            (fun r hr => (r4 r).trans ((r3 r (not_mem_of_sub hr (by decide))).trans ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat4 : AtNode i t4 :=
          ⟨(r4 .x8).trans ((r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1))),
           (r4 .x9).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2)))⟩
        have h24_4 : t4.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r4 .x24).trans ((r3 .x24 (by decide)).trans ((r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)))
        have h25_4 : t4.getReg .x25 = BitVec.ofNat 64 n :=
          (r4 .x25).trans ((r3 .x25 (by decide)).trans ((r2 .x25 (by decide)).trans ((r1 .x25 (by decide)).trans h25)))
        have h26_4 : t4.getReg .x26 = BitVec.ofNat 64 np := (r4 .x26).trans h26_3
        have h27_4 : t4.getReg .x27 = s.getReg .x27 :=
          (r4 .x27).trans ((r3 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans (r1 .x27 (by decide))))
        by_cases hfull : np = roomOf i
        · subst hfull
          have p4 : t4.pc = MS 261 := by simp only [ht4, Result.toState_pc, msOfInBr.res, E.eval, CmpOp.eval, h26_3, h5_3, beq_self_eq_true]; decide
          exact hcont _ t4 (by have h1 : msOfIn0.res.steps = 2 := rfl; clear * - h1 hk3; omega) p4 he4 (m.of_mem_eq m4) hat4 h24_4 h27_4
            ⟨n, roomOf i, hn, le_rfl, h25_4, h26_4⟩ (fun _ _ _ => m4 _) (fun _ _ => m4 _)
        · have hnp_lt : np < roomOf i := by omega
          have hne_np : (BitVec.ofNat 64 np == BitVec.ofNat 64 (roomOf i)) = false :=
            beq_false_of_ne (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
          have p4 : t4.pc = MS 236 := by simp only [ht4, Result.toState_pc, msOfInBr.res, E.eval, CmpOp.eval, h26_3, h5_3, hne_np]; decide
          have h7_4 : t4.getReg .x7 = w7 := (r4 .x7).trans ((r3 .x7 (by decide)).trans ((r2 .x7 (by decide)).trans h7_1))
          set a := (s.getReg .x27).toNat - 1
          set b := w7.toNat - 1
          have ha_eq : s.getReg .x27 + 0xffffffffffffffff#64 = BitVec.ofNat 64 a := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, a]; omega
          have hb_eq : w7 + 0xffffffffffffffff#64 = BitVec.ofNat 64 b := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, b]; omega
          set pack := BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 16)
          have hpack_ok : LanesOk pack := lanesOk_pair (by simp only [wof]; omega) (by simp only [wof]; omega)
          have sA := symRun_psteps_sound msOfInA (CodeAt.sub codeAt_search 236 5 (by decide))
            (live_take (live_ms1 236 5 (by decide) (by decide))) t4 p4
            (by simp only [Result.obligsSafe, msOfInA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, he4.sp]; decide) (by decide +kernel)
          refine SafeExec.of_psteps sA ?_
          set t5 := msOfInA.res.toState t4 with ht5
          have r5 : RegsPreserved [.x6, .x10, .x11] t4 t5 := SymState.regsPreserved rfl t4 _
          have hm5 : ∀ p, t5.getMem p = if p = 0xfffd70#64 then pack else s.getMem p := fun p => by
            simp only [ht5, Result.toState, SymState.toState_getMem, msOfInA.res, memEval, Addr.eval, E.eval, BinOp.eval,
              he4.sp, h27_4, h7_4, ha_eq, hb_eq, sh_16, m4, pack]; rfl
          have hmt5 : MsSafeMem t5 := m.of_scratch fun p hp => by rw [hm5, if_neg (by intro he; rw [he] at hp; simp at hp)]
          have h10_5 : t5.getReg .x10 = BitVec.ofNat 64 a := by simp only [ht5, Result.toState_getReg, msOfInA.res, RegFile.get, E.eval, BinOp.eval, h27_4, ha_eq]
          have h11_5 : t5.getReg .x11 = BitVec.ofNat 64 b := by simp only [ht5, Result.toState_getReg, msOfInA.res, RegFile.get, E.eval, BinOp.eval, h7_4, hb_eq]
          have h8b : BitVec.ofNat 64 b <<< 3 = BitVec.ofNat 64 (8 * b) := shl3_8 b (by omega)
          have hmkA : (0x124000#64 + BitVec.ofNat 64 (8 * b)).toNat = 0x124000 + 8 * b := by simp only [wadd, wof]; omega
          have sB := symRun_psteps_sound msOfInB (CodeAt.sub codeAt_search 241 5 (by decide))
            (live_take (live_ms1 241 5 (by decide) (by decide))) t5 rfl
            (by simp only [Result.obligsSafe, msOfInB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h11_5, sh_3, h8b, BitVec.add_zero, BitVec.add_comm _ 0x124000#64]
                exact align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
          refine SafeExec.of_psteps sB ?_
          set t6 := msOfInB.res.toState t5 with ht6
          have r6 : RegsPreserved [.x1, .x5, .x6] t5 t6 := SymState.regsPreserved rfl t5 _
          have m6 : ∀ p, t6.getMem p = t5.getMem p := SymState.memEq_of_nil rfl t5 _
          have h5_6 : (t6.getReg .x5).toNat < 15360 := by
            have hev : t6.getReg .x5 = t5.getMem (0x124000#64 + BitVec.ofNat 64 (8 * b)) := by
              simp only [ht6, Result.toState_getReg, msOfInB.res, RegFile.get, E.eval, BinOp.eval, h11_5, sh_3, h8b, BitVec.add_zero, BitVec.add_comm _ 0x124000#64]
            rw [hev]; exact hmt5.hd _ (by omega) (by omega) (by omega)
          obtain ⟨t7, sK, p7, h10_7, h11_7, r7, m7⟩ := kids_psteps (by omega) hi2
            (by simp only [ht6, Result.toState_pc, msOfInB.res, E.eval]; decide) (hmt5.of_mem_eq m6)
            ⟨(r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1), (r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2)⟩
            ((r6 .x10 (by decide)).trans h10_5) ((r6 .x11 (by decide)).trans h11_5)
          refine SafeExec.of_psteps sK ?_
          have p7' : t7.pc = MS 246 := by
            have h1_6 : t6.getReg .x1 = MS 246 := by simp only [ht6, Result.toState_getReg, msOfInB.res, RegFile.get, E.eval]; decide
            rw [p7, h1_6]; decide
          have m7_5 : ∀ p, t7.getMem p = t5.getMem p := fun p => (m7 p).trans (m6 p)
          have hmt7 : MsSafeMem t7 := hmt5.of_mem_eq m7_5
          have he7 : MsEnv t7 :=
            he4.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11, .x28, .x29])
              (fun r hr => (r7 r (not_mem_of_sub hr (by decide))).trans ((r6 r (not_mem_of_sub hr (by decide))).trans (r5 r (not_mem_of_sub hr (by decide)))))
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hat7 : AtNode i t7 :=
            ⟨(r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1)),
             (r7 .x9 (by decide)).trans ((r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2))⟩
          have hb16 := eb_addr_props (i := 2 * i + 1) (by omega) (by omega) (k := b) (o := 16) (by omega) (Or.inr (Or.inr rfl))
          have hb16eq : (ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b)) + 16#64 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b + 16) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have sC := symRun_psteps_sound msOfInC (CodeAt.sub codeAt_search 246 5 (by decide))
            (live_take (live_ms1 246 5 (by decide) (by decide))) t7 p7'
            (by simp only [Result.obligsSafe, msOfInC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, he7.sp, h11_7, hb16eq]
                refine ⟨align8_safe (by decide) (by decide) (Or.inr (by decide)),
                  align8_safe hb16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩) (by decide +kernel)
          refine SafeExec.of_psteps sC ?_
          set t8 := msOfInC.res.toState t7 with ht8
          have r8 : RegsPreserved [.x6] t7 t8 := SymState.regsPreserved rfl t7 _
          set nxt := (t7.getMem (ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b + 16))) >>> 48
          have hnxt_lt : nxt.toNat < 16384 := lanesOk_lane3 (hmt7.ent _ hb16.2.1 hb16.2.2.1 (hb16.2.2.2.2.1 rfl))
          have hm8 : ∀ p, t8.getMem p = if p = 0xfffd60#64 then nxt else t5.getMem p := fun p => by
            simp only [ht8, Result.toState, SymState.toState_getMem, msOfInC.res, memEval, Addr.eval, E.eval, BinOp.eval,
              he7.sp, h11_7, hb16eq, sh_48, m7_5, nxt]; rfl
          have hmt8 : MsSafeMem t8 := hmt5.of_scratch fun p hp => by rw [hm8, if_neg (by intro he; rw [he] at hp; simp at hp)]
          have he8 : MsEnv t8 := he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hat8 : AtNode i t8 := ⟨(r8 .x8 (by decide)).trans hat7.1, (r8 .x9 (by decide)).trans hat7.2⟩
          have h5_7 : t7.getReg .x5 = t6.getReg .x5 := r7 .x5 (by decide)
          have h24_8 : t8.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
            (r8 .x24 (by decide)).trans ((r7 .x24 (by decide)).trans ((r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans h24_4)))
          have h25_8 : t8.getReg .x25 = BitVec.ofNat 64 n :=
            (r8 .x25 (by decide)).trans ((r7 .x25 (by decide)).trans ((r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans h25_4)))
          have h26_8 : t8.getReg .x26 = BitVec.ofNat 64 np :=
            (r8 .x26 (by decide)).trans ((r7 .x26 (by decide)).trans ((r6 .x26 (by decide)).trans ((r5 .x26 (by decide)).trans h26_4)))
          have h27_8 : t8.getReg .x27 = s.getReg .x27 :=
            (r8 .x27 (by decide)).trans ((r7 .x27 (by decide)).trans ((r6 .x27 (by decide)).trans ((r5 .x27 (by decide)).trans h27_4)))
          have hjoin_255 : ∀ (fuel9 : Nat) (t9 : MachineState) (n9 : Nat),
              fuel9 < f + 1 → n9 ≤ roomOf i + (np + 1) → t9.pc = MS 255 →
              MsEnv t9 → MsSafeMem t9 → AtNode i t9 →
              t9.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
              t9.getReg .x25 = BitVec.ofNat 64 n9 → t9.getReg .x26 = BitVec.ofNat 64 np →
              t9.getReg .x27 = s.getReg .x27 → (t9.getReg .x6).toNat < 15360 →
              (t9.getMem 0xfffd60#64).toNat < 16384 →
              (∀ j < 824, j ≠ i → t9.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
              (∀ j < 824, t9.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
              SafeExec kgGuestImage fuel9 t9 := by
            intro fuel9 t9 n9 hfl9 hn9 p9 e9 m9 hat9 h24_9 h25_9 h26_9 h27_9 h6_9 hm112_9 hst0_9 hst8_9
            have h8np : BitVec.ofNat 64 np <<< 3 = BitVec.ofNat 64 (8 * np) := shl3_8 np (by omega)
            have hdst_to : (0x130000#64 + BitVec.ofNat 64 (8 * np)).toNat = 0x130000 + 8 * np := by simp only [wadd, wof]; omega
            have sSt := symRun_psteps_sound msOfInSt (CodeAt.sub codeAt_search 255 6 (by decide))
              (live_take (live_ms1 255 6 (by decide) (by decide))) t9 p9
              (by simp only [Result.obligsSafe, msOfInSt.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h26_9, sh_3, h8np, BitVec.add_zero, BitVec.add_comm _ 0x130000#64]
                  exact align8_safe (by omega) (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
            refine SafeExec.of_psteps sSt ?_
            set t10 := msOfInSt.res.toState t9 with ht10
            have r10 : RegsPreserved [.x5, .x7, .x26] t9 t10 := SymState.regsPreserved rfl t9 _
            have hm10 : ∀ p, t10.getMem p = if p = 0x130000#64 + BitVec.ofNat 64 (8 * np) then t9.getReg .x6 else t9.getMem p := fun p => by
              simp only [ht10, Result.toState, SymState.toState_getMem, msOfInSt.res, memEval, Addr.eval, E.eval, BinOp.eval, h26_9, sh_3, h8np, BitVec.add_zero, BitVec.add_comm _ 0x130000#64]
            have hmt10 : MsSafeMem t10 := m9.of_set_hd (by omega) (by omega) h6_9 hm10
            have h26_10 : t10.getReg .x26 = BitVec.ofNat 64 (np + 1) := by
              simp only [ht10, Result.toState_getReg, msOfInSt.res, RegFile.get, E.eval, BinOp.eval, h26_9]
              apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
            refine ih _ (by have h1 : msOfInSt.res.steps = 6 := rfl; clear * - h1 hfl9; omega) t10 i n9 (np + 1) hi1 hi2 hn9 (by omega)
              (by simp only [ht10, Result.toState_pc, msOfInSt.res, E.eval]; decide)
              (e9.of_preserved r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              hmt10 ⟨(r10 .x8 (by decide)).trans hat9.1, (r10 .x9 (by decide)).trans hat9.2⟩
              ((r10 .x24 (by decide)).trans h24_9) ((r10 .x25 (by decide)).trans h25_9) h26_10
              (by rw [r10 .x27 (by decide), h27_9]; exact h27p) (by rw [r10 .x27 (by decide), h27_9]; exact h27l)
              (by rw [hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; rw [hdst_to] at this; simp at this; omega)]; exact hm112_9) ?_
            intro fuel' t hfl' hpt et mt hatt h24t h27t hres hst0t hst8t
            refine hcont fuel' t (by omega) hpt et mt hatt h24t (h27t.trans ((r10 .x27 (by decide)).trans h27_9)) hres ?_ ?_
            · intro j hj hne
              rw [hst0t j hj hne, hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof, hdst_to] at this; omega)]
              exact hst0_9 j hj hne
            · intro j hj
              rw [hst8t j hj, hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof, hdst_to] at this; omega)]
              exact hst8_9 j hj
          by_cases h5nz : t6.getReg .x5 ≠ 0#64
          · have hb : (t6.getReg .x5 != 0#64) = true := bne_iff_ne.mpr h5nz
            have p8 : t8.pc = MS 255 := by simp only [ht8, Result.toState_pc, msOfInC.res, E.eval, CmpOp.eval, h5_7, hb]; decide
            have h5_pos : 0 < (t6.getReg .x5).toNat := by by_contra h0; exact h5nz (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
            have h6_8 : (t8.getReg .x6).toNat < 15360 := by
              have hev : t8.getReg .x6 = t6.getReg .x5 + 0xffffffffffffffff#64 := by
                simp only [ht8, Result.toState_getReg, msOfInC.res, RegFile.get, E.eval, BinOp.eval, h5_7]
              rw [hev, wadd, wof]; omega
            refine hjoin_255 _ t8 n (by have h1 : msOfIn0.res.steps = 2 := rfl; clear * - h1 hk3; omega) (by omega)
              p8 he8 hmt8 hat8 h24_8 h25_8 h26_8 h27_8 h6_8 (by rw [hm8, if_pos rfl]; exact hnxt_lt)
              (fun j hj _ => by rw [hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), hm5, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])
              (fun j hj => by rw [hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), hm5, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])
          · push Not at h5nz
            have p8 : t8.pc = MS 251 := by simp only [ht8, Result.toState_pc, msOfInC.res, E.eval, CmpOp.eval, h5_7, h5nz]; decide
            have sHj0 := symRun_psteps_sound msOfInHj (CodeAt.sub codeAt_search 251 1 (by decide))
              (live_take (live_ms1 251 1 (by decide) (by decide))) t8 p8 trivial (by decide +kernel)
            refine SafeExec.of_psteps sHj0 ?_
            set t9a := msOfInHj.res.toState t8 with ht9a
            have r9a : RegsPreserved [.x1] t8 t9a := SymState.regsPreserved rfl t8 _
            have m9a : ∀ p, t9a.getMem p = t8.getMem p := SymState.memEq_of_nil rfl t8 _
            have ha0 := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 0) (by omega) (Or.inl rfl)
            have ha16' := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 16) (by omega) (Or.inr (Or.inr rfl))
            have hb0 := eb_addr_props (i := 2 * i + 1) (by omega) (by omega) (k := b) (o := 0) (by omega) (Or.inl rfl)
            have hb16' := eb_addr_props (i := 2 * i + 1) (by omega) (by omega) (k := b) (o := 16) (by omega) (Or.inr (Or.inr rfl))
            simp only [Nat.add_zero] at ha0 hb0
            have h10_9a : t9a.getReg .x10 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a) := (r9a .x10 (by decide)).trans ((r8 .x10 (by decide)).trans h10_7)
            have h11_9a : t9a.getReg .x11 = ebOf (2 * i + 1) + BitVec.ofNat 64 (24 * b) := (r9a .x11 (by decide)).trans ((r8 .x11 (by decide)).trans h11_7)
            refine hjoin_safe (by omega) hi2 (by simp only [ht9a, Result.toState_pc, msOfInHj.res, E.eval]; decide)
              (he8.of_preserved r9a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (hmt8.of_mem_eq m9a) ⟨(r9a .x8 (by decide)).trans hat8.1, (r9a .x9 (by decide)).trans hat8.2⟩
              (by rw [h10_9a]; exact ha0.2.1) (by rw [h10_9a]; omega) (by rw [h10_9a]; exact ha0.2.2.2.1)
              (by rw [h11_9a]; exact hb0.2.1) (by rw [h11_9a]; omega) (by rw [h11_9a]; exact hb0.2.2.2.1) ?_
            intro fuel9b t9b hfl9b p9b e9b m9b r9b _ m9b_out
            have p9b' : t9b.pc = MS 252 := by
              have h1_9a : t9a.getReg .x1 = MS 252 := by simp only [ht9a, Result.toState_getReg, msOfInHj.res, RegFile.get, E.eval]; decide
              rw [p9b, h1_9a]; decide
            have sAp0 := symRun_psteps_sound msOfInAp (CodeAt.sub codeAt_search 252 2 (by decide))
              (live_take (live_ms1 252 2 (by decide) (by decide))) t9b p9b'
              (by simp only [Result.obligsSafe, msOfInAp.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e9b.sp]; decide) (by decide +kernel)
            refine SafeExec.of_psteps sAp0 ?_
            set t9c := msOfInAp.res.toState t9b with ht9c
            have r9c : RegsPreserved [.x1, .x12] t9b t9c := SymState.regsPreserved rfl t9b _
            have m9c : ∀ p, t9c.getMem p = t9b.getMem p := SymState.memEq_of_nil rfl t9b _
            have hat9c : AtNode i t9c :=
              ⟨(r9c .x8 (by decide)).trans ((r9b .x8 (by decide)).trans ((r9a .x8 (by decide)).trans hat8.1)),
               (r9c .x9 (by decide)).trans ((r9b .x9 (by decide)).trans ((r9a .x9 (by decide)).trans hat8.2))⟩
            have h24_9c : t9c.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
              (r9c .x24 (by decide)).trans ((r9b .x24 (by decide)).trans ((r9a .x24 (by decide)).trans h24_8))
            have h25_9c : t9c.getReg .x25 = BitVec.ofNat 64 n :=
              (r9c .x25 (by decide)).trans ((r9b .x25 (by decide)).trans ((r9a .x25 (by decide)).trans h25_8))
            have h12_9c : t9c.getReg .x12 = pack := by
              have h1 : t9c.getReg .x12 = t9b.getMem 0xfffd70#64 := by
                simp only [ht9c, Result.toState_getReg, msOfInAp.res, RegFile.get, E.eval, e9b.sp]; rfl
              rw [h1, m9b_out _ (by decide) (by decide), m9a, hm8, if_neg (by decide), hm5, if_pos rfl]
            obtain ⟨t9d, sAp, p9d, h25_9d, e9d, m9d, r9d, _, m9d_st0, m9d_st8, m9d_112⟩ := append_psteps hi1 (by omega) (by omega)
              (by simp only [ht9c, Result.toState_pc, msOfInAp.res, E.eval]; decide)
              (e9b.of_preserved r9c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (m9b.of_mem_eq m9c) hat9c h24_9c h25_9c (h12_9c ▸ hpack_ok)
            refine SafeExec.of_psteps sAp ?_
            have p9d' : t9d.pc = MS 254 := by
              have h1_9c : t9c.getReg .x1 = MS 254 := by simp only [ht9c, Result.toState_getReg, msOfInAp.res, RegFile.get, E.eval]; decide
              rw [p9d, h1_9c]; decide
            have sSub := symRun_psteps_sound msOfInSub (CodeAt.sub codeAt_search 254 1 (by decide))
              (live_take (live_ms1 254 1 (by decide) (by decide))) t9d p9d' trivial (by decide +kernel)
            refine SafeExec.of_psteps sSub ?_
            set t9 := msOfInSub.res.toState t9d with ht9
            have r9 : RegsPreserved [.x6] t9d t9 := SymState.regsPreserved rfl t9d _
            have m9 : ∀ p, t9.getMem p = t9d.getMem p := SymState.memEq_of_nil rfl t9d _
            have h6_9 : (t9.getReg .x6).toNat < 15360 := by
              have hev : t9.getReg .x6 = BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 := by
                simp only [ht9, Result.toState_getReg, msOfInSub.res, RegFile.get, E.eval, BinOp.eval, h25_9d]
              rw [hev]; simp only [wadd, wof]; omega
            refine hjoin_255 _ t9 (n + 1) (by have h1 : msOfIn0.res.steps = 2 := rfl; clear * - h1 hk3 hfl9b; omega) (by omega)
              rfl (e9d.of_preserved r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (m9d.of_mem_eq m9) ⟨(r9 .x8 (by decide)).trans ((r9d .x8 (by decide)).trans hat9c.1), (r9 .x9 (by decide)).trans ((r9d .x9 (by decide)).trans hat9c.2)⟩
              ((r9 .x24 (by decide)).trans ((r9d .x24 (by decide)).trans h24_9c)) ((r9 .x25 (by decide)).trans h25_9d)
              ((r9 .x26 (by decide)).trans ((r9d .x26 (by decide)).trans ((r9c .x26 (by decide)).trans ((r9b .x26 (by decide)).trans ((r9a .x26 (by decide)).trans h26_8)))))
              ((r9 .x27 (by decide)).trans ((r9d .x27 (by decide)).trans ((r9c .x27 (by decide)).trans ((r9b .x27 (by decide)).trans ((r9a .x27 (by decide)).trans h27_8)))))
              h6_9 (by rw [m9, m9d_112, m9c, m9b_out _ (by decide) (by decide), m9a, hm8, if_pos rfl]; exact hnxt_lt)
              (fun j hj hne => by rw [m9, m9d_st0 j hj hne, m9c, m9b_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m9a, hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), hm5, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])
              (fun j hj => by rw [m9, m9d_st8 j hj, m9c, m9b_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m9a, hm8, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), hm5, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)])

private theorem ms_offer_outer_safe :
    ∀ fuel s i n np, 2 ≤ i → i < 412 → n ≤ roomOf i + np → np ≤ roomOf i →
      s.pc = MS 209 → MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
      s.getReg .x25 = BitVec.ofNat 64 n → s.getReg .x26 = BitVec.ofNat 64 np →
      (s.getReg .x27).toNat < 16384 →
      (∀ fuel' t, fuel' < fuel → t.pc = MS 271 → MsEnv t → MsSafeMem t → AtNode i t →
        (∃ n' np', n' < 15360 ∧ np' ≤ 7260 ∧ t.getReg .x25 = BitVec.ofNat 64 n' ∧ t.getReg .x26 = BitVec.ofNat 64 np') →
        (∀ j < 824, j ≠ i → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
        (∀ j < 824, t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
        SafeExec kgGuestImage fuel' t) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i n np hi1 hi2 hn hnp hpc e m hat h24 h25 h26 h27l hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i hi1 (by omega)
      have hrbc := row_bounds.2.2.1 i (by omega) hi2
      have hrbR := row_bounds.2.1 (2 * i + 1) (by omega) (by omega)
      have sBr := symRun_psteps_sound msOfOutBr (CodeAt.sub codeAt_search 209 1 (by decide))
        (live_take (live_ms1 209 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t1 := msOfOutBr.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases h27z : s.getReg .x27 = 0#64
      · have p1 : t1.pc = MS 271 := by simp only [ht1, Result.toState_pc, msOfOutBr.res, E.eval, CmpOp.eval, h27z]; decide
        exact hcont _ t1 (by have h1 : msOfOutBr.res.steps = 1 := rfl; clear * - h1; omega) p1
          (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
          ⟨(r1 .x8).trans hat.1, (r1 .x9).trans hat.2⟩
          ⟨n, np, by omega, by omega, (r1 .x25).trans h25, (r1 .x26).trans h26⟩
          (fun _ _ _ => m1 _) (fun _ _ => m1 _)
      · have h27ne : (s.getReg .x27 == 0#64) = false := beq_false_of_ne h27z
        have h27p : 0 < (s.getReg .x27).toNat := by by_contra h0; exact h27z (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
        have p1 : t1.pc = MS 210 := by simp only [ht1, Result.toState_pc, msOfOutBr.res, E.eval, CmpOp.eval, h27ne]; decide
        have sMk1 := symRun_psteps_sound msOfMk1 (CodeAt.sub codeAt_search 210 2 (by decide))
          (live_take (live_ms1 210 2 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sMk1 ?_
        set t2 := msOfMk1.res.toState t1 with ht2
        have r2 : RegsPreserved [.x1, .x14] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        refine mark_safe hi1 (by omega) (by simp only [ht2, Result.toState_pc, msOfMk1.res, E.eval]; decide)
          (e.of_preserved (clob := [.x1, .x14]) (fun r hr => (r2 r hr).trans (r1 r))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) ⟨(r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1), (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩
          (by rw [r2 .x27 (by decide), r1 .x27]; exact h27p) (by rw [r2 .x27 (by decide), r1 .x27]; exact h27l) ?_
        intro fuel3 t3 hfl3 p3 e3 m3 r3 m3_out
        have p3' : t3.pc = MS 212 := by
          have h1_2 : t2.getReg .x1 = MS 212 := by simp only [ht2, Result.toState_getReg, msOfMk1.res, RegFile.get, E.eval]; decide
          rw [p3, h1_2]; decide
        have h27_3 : t3.getReg .x27 = s.getReg .x27 := (r3 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans (r1 .x27))
        set a := (s.getReg .x27).toNat - 1
        have ha_eq : s.getReg .x27 + 0xffffffffffffffff#64 = BitVec.ofNat 64 a := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, a]; omega
        have sK1 := symRun_psteps_sound msOfK1 (CodeAt.sub codeAt_search 212 3 (by decide))
          (live_take (live_ms1 212 3 (by decide) (by decide))) t3 p3' trivial (by decide +kernel)
        refine SafeExec.of_psteps sK1 ?_
        set t4 := msOfK1.res.toState t3 with ht4
        have r4 : RegsPreserved [.x1, .x10, .x11] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ p, t4.getMem p = t3.getMem p := SymState.memEq_of_nil rfl t3 _
        have hat3 : AtNode i t3 := ⟨(r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8).trans hat.1)),
          (r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2))⟩
        obtain ⟨t5, sK, p5, h10_5, _, r5, m5⟩ := kids_psteps (a := a) (b := 0) (by omega) hi2
          (by simp only [ht4, Result.toState_pc, msOfK1.res, E.eval]; decide) (m3.of_mem_eq m4)
          ⟨(r4 .x8 (by decide)).trans hat3.1, (r4 .x9 (by decide)).trans hat3.2⟩
          (by simp only [ht4, Result.toState_getReg, msOfK1.res, RegFile.get, E.eval, BinOp.eval, h27_3, ha_eq]) rfl
        refine SafeExec.of_psteps sK ?_
        have p5' : t5.pc = MS 215 := by
          have h1_4 : t4.getReg .x1 = MS 215 := by simp only [ht4, Result.toState_getReg, msOfK1.res, RegFile.get, E.eval]; decide
          rw [p5, h1_4]; decide
        have sM0 := symRun_psteps_sound msOfM0 (CodeAt.sub codeAt_search 215 3 (by decide))
          (live_take (live_ms1 215 3 (by decide) (by decide))) t5 p5' trivial (by decide +kernel)
        refine SafeExec.of_psteps sM0 ?_
        set t6 := msOfM0.res.toState t5 with ht6
        have r6 : RegsPreserved [.x5, .x31] t5 t6 := SymState.regsPreserved rfl t5 _
        have m6 : ∀ p, t6.getMem p = t3.getMem p := fun p => (SymState.memEq_of_nil rfl t5 _ p).trans ((m5 p).trans (m4 p))
        have h8_5 : t5.getReg .x8 = BitVec.ofNat 64 i := (r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans hat3.1)
        have h20_5 : t5.getReg .x20 = 412#64 := (r5 .x20 (by decide)).trans ((r4 .x20 (by decide)).trans e3.x20)
        have h2i_eq : BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have he6 : MsEnv t6 :=
          e3.of_preserved (clob := [.x1, .x5, .x6, .x10, .x11, .x28, .x29, .x31])
            (fun r hr => (r6 r (not_mem_of_sub hr (by decide))).trans ((r5 r (not_mem_of_sub hr (by decide))).trans (r4 r (not_mem_of_sub hr (by decide)))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat6 : AtNode i t6 := ⟨(r6 .x8 (by decide)).trans h8_5, (r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans hat3.2))⟩
        have h5_6 : t6.getReg .x5 = BitVec.ofNat 64 (2 * i) := by
          simp only [ht6, Result.toState_getReg, msOfM0.res, RegFile.get, E.eval, BinOp.eval, h8_5, sh_1, h2i_eq]
        obtain ⟨t7, k7, sM1, p7, h31_7, r7, m7⟩ :
            ∃ t7 k7, PSteps kgGuestImage LivePC t6 k7 k7 t7 ∧ t7.pc = MS 219 ∧
              (t7.getReg .x31).toNat ≤ maskOf (2 * i + 1) ∧ RegsPreserved [.x1, .x31] t6 t7 ∧ (∀ p, t7.getMem p = t3.getMem p) := by
          by_cases hge : 412 ≤ 2 * i
          · have hult : (BitVec.ofNat 64 (2 * i)).ult 412#64 = false := by
              rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
            have p6 : t6.pc = MS 219 := by simp only [ht6, Result.toState_pc, msOfM0.res, E.eval, BinOp.eval, CmpOp.eval, h8_5, h20_5, sh_1, h2i_eq, hult]; decide
            exact ⟨t6, 0, PSteps.refl t6, p6, by simp only [ht6, Result.toState_getReg, msOfM0.res, RegFile.get, E.eval, show (0#64 : Word).toNat = 0 from rfl]; omega, fun _ _ => rfl, m6⟩
          · have hult : (BitVec.ofNat 64 (2 * i)).ult 412#64 = true := by
              rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
            have p6 : t6.pc = MS 218 := by simp only [ht6, Result.toState_pc, msOfM0.res, E.eval, BinOp.eval, CmpOp.eval, h8_5, h20_5, sh_1, h2i_eq, hult]; decide
            have s1 := symRun_psteps_sound msOfM1 (CodeAt.sub codeAt_search 218 1 (by decide))
              (live_take (live_ms1 218 1 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
            set t6a := msOfM1.res.toState t6 with ht6a
            have r6a : RegsPreserved [.x1] t6 t6a := SymState.regsPreserved rfl t6 _
            have m6a : ∀ p, t6a.getMem p = t3.getMem p := fun p => (SymState.memEq_of_nil rfl t6 _ p).trans (m6 p)
            obtain ⟨t6b, k6b, _, sF4, p6b, h31b, r6b, m6b⟩ := fix4_psteps (by omega) hi2
              (by simp only [ht6a, Result.toState_pc, msOfM1.res, E.eval]; decide)
              (he6.of_preserved r6a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (m3.of_mem_eq m6a) ⟨(r6a .x8 (by decide)).trans hat6.1, (r6a .x9 (by decide)).trans hat6.2⟩
            have p6b' : t6b.pc = MS 219 := by
              have h1a : t6a.getReg .x1 = MS 219 := by simp only [ht6a, Result.toState_getReg, msOfM1.res, RegFile.get, E.eval]; decide
              rw [p6b, h1a]; decide
            exact ⟨t6b, 1 + k6b, s1.trans sF4, p6b', by rw [h31b, wof]; exact Nat.mod_le _ _,
              fun r hr => (r6b r (not_mem_of_sub hr (by decide))).trans (r6a r (not_mem_of_sub hr (by decide))),
              fun p => (m6b p).trans (m6a p)⟩
        refine SafeExec.of_psteps sM1 ?_
        have h10_7 : t7.getReg .x10 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a) := (r7 .x10 (by decide)).trans ((r6 .x10 (by decide)).trans h10_5)
        have h5_7 : t7.getReg .x5 = BitVec.ofNat 64 (2 * i) := (r7 .x5 (by decide)).trans h5_6
        have hat7 : AtNode i t7 := ⟨(r7 .x8 (by decide)).trans hat6.1, (r7 .x9 (by decide)).trans hat6.2⟩
        have he7 : MsEnv t7 := he6.of_preserved r7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have ha0 := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 0) (by omega) (Or.inl rfl)
        simp only [Nat.add_zero] at ha0
        have hm104 : t7.getMem (t7.getReg .x9 + 104#64) = rowW (Nat.log2 i + 1) 5 := by
          rw [m7, hat7.2]; exact m3.row_next_get hrbc.1 (j := 5) (by decide)
        have hsh_lt : (rowW (Nat.log2 i + 1) 5).toNat < 64 := by
          have := (row_bounds.2.1 (2 * i) (by omega) (by omega)).2.2.2.2.2.2.1
          rwa [hrbc.2.1] at this
        have hsh_mod : (rowW (Nat.log2 i + 1) 5).toNat % 64 = (rowW (Nat.log2 i + 1) 5).toNat := Nat.mod_eq_of_lt hsh_lt
        have sR0 := symRun_psteps_sound msOfR0 (CodeAt.sub codeAt_search 219 7 (by decide))
          (live_take (live_ms1 219 7 (by decide) (by decide))) t7 p7
          (by simp only [Result.obligsSafe, msOfR0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10_7, hat7.2, BitVec.add_zero]
              refine ⟨align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega)),
                align8_safe ha0.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩) (by decide +kernel)
        refine SafeExec.of_psteps sR0 ?_
        set t8 := msOfR0.res.toState t7 with ht8
        have r8 : RegsPreserved [.x1, .x5, .x6, .x28, .x30] t7 t8 := SymState.regsPreserved rfl t7 _
        have m8 : ∀ p, t8.getMem p = t3.getMem p := fun p => (SymState.memEq_of_nil rfl t7 _ p).trans (m7 p)
        have h28_8 : t8.getReg .x28 = BitVec.ofNat 64 (2 * i + 1) := by
          simp only [ht8, Result.toState_getReg, msOfR0.res, RegFile.get, E.eval, BinOp.eval, h5_7, or_one_even hi2]
        have h5_8 : t8.getReg .x5 = BitVec.ofNat 64 (2 * i + 1) <<< (rowW (Nat.log2 i + 1) 5).toNat := by
          simp only [ht8, Result.toState_getReg, msOfR0.res, RegFile.get, E.eval, BinOp.eval, h5_7, or_one_even hi2, hm104, hsh_mod]
        have h30_8 : (t8.getReg .x30).toNat ≤ 8 * maskOf (2 * i + 1) ∧ (t8.getReg .x30).toNat % 8 = 0 := by
          have hev : t8.getReg .x30 = (t7.getMem (t7.getReg .x10) &&& t7.getReg .x31) <<< 3 := by
            simp only [ht8, Result.toState_getReg, msOfR0.res, RegFile.get, E.eval, BinOp.eval, sh_3, BitVec.add_zero]
          have hle : (t7.getMem (t7.getReg .x10) &&& t7.getReg .x31).toNat ≤ maskOf (2 * i + 1) :=
            le_trans (bv_and_le_right _ _) h31_7
          have hmk : maskOf (2 * i + 1) < 0xdd3000 / 8 := by omega
          rw [hev, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        obtain ⟨t9, k9, _, sF9, p9, hsum9, r9, m9⟩ := fix9_psteps (i := i) (c := 2 * i + 1) (by omega) hi2 (Or.inr rfl)
          (by simp only [ht8, Result.toState_pc, msOfR0.res, E.eval]; decide)
          (he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m3.of_mem_eq m8) ⟨(r8 .x8 (by decide)).trans hat7.1, (r8 .x9 (by decide)).trans hat7.2⟩ h28_8 h5_8
        refine SafeExec.of_psteps sF9 ?_
        have p9' : t9.pc = MS 226 := by
          have h1_8 : t8.getReg .x1 = MS 226 := by simp only [ht8, Result.toState_getReg, msOfR0.res, RegFile.get, E.eval]; decide
          rw [p9, h1_8]; decide
        have m9_3 : ∀ p, t9.getMem p = t3.getMem p := fun p => (m9 p).trans (m8 p)
        have h30_9 : t9.getReg .x30 = t8.getReg .x30 := r9 .x30 (by decide)
        have h2_9 : t9.getReg .x2 = 0xfffcf0#64 := (r9 .x2 (by decide)).trans ((r8 .x2 (by decide)).trans he7.sp)
        set bktR : Word := ubOf (2 * i + 1) + t8.getReg .x30
        have hbktR : bktR.toNat % 8 = 0 ∧ 0x5b8000 ≤ bktR.toNat ∧ bktR.toNat < 0xdd3000 := by
          have hto : bktR.toNat = (ubOf (2 * i + 1)).toNat + (t8.getReg .x30).toNat := by simp only [bktR, wadd]; omega
          omega
        have sR1 := symRun_psteps_sound msOfR1 (CodeAt.sub codeAt_search 226 6 (by decide))
          (live_take (live_ms1 226 6 (by decide) (by decide))) t9 p9'
          (by simp only [Result.obligsSafe, msOfR1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2_9, hsum9, h30_9, BitVec.add_zero]
              refine ⟨align8_safe (by decide) (by decide) (Or.inr (by decide)),
                by change safeAccessValid bktR 8 = true; exact align8_safe hbktR.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))⟩) (by decide +kernel)
        refine SafeExec.of_psteps sR1 ?_
        set t10 := msOfR1.res.toState t9 with ht10
        have r10 : RegsPreserved [.x5] t9 t10 := SymState.regsPreserved rfl t9 _
        set w112 := ((t3.getMem bktR) <<< 32) >>> 32
        have hw112_lt : w112.toNat < 16384 := halvesOk_lo (m3.bkt bktR hbktR.2.1 hbktR.2.2 hbktR.1).1
        have hm10 : ∀ p, t10.getMem p = if p = 0xfffd60#64 then w112 else t3.getMem p := fun p => by
          simp only [ht10, Result.toState, SymState.toState_getMem, msOfR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
            h2_9, hsum9, h30_9, sh_32, m9_3, BitVec.add_zero, w112]; rfl
        have hmt10 : MsSafeMem t10 := m3.of_scratch fun p hp => by rw [hm10, if_neg (by intro he; rw [he] at hp; simp at hp)]
        have he10 : MsEnv t10 :=
          (he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_preserved
            (clob := [.x5, .x6, .x28]) (fun r hr => (r10 r (not_mem_of_sub hr (by decide))).trans (r9 r hr))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat10 : AtNode i t10 :=
          ⟨(r10 .x8 (by decide)).trans ((r9 .x8 (by decide)).trans ((r8 .x8 (by decide)).trans hat7.1)),
           (r10 .x9 (by decide)).trans ((r9 .x9 (by decide)).trans ((r8 .x9 (by decide)).trans hat7.2))⟩
        have h24_10 : t10.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r10 .x24 (by decide)).trans ((r9 .x24 (by decide)).trans ((r8 .x24 (by decide)).trans ((r7 .x24 (by decide)).trans
            ((r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans ((r3 .x24 (by decide)).trans
              ((r2 .x24 (by decide)).trans ((r1 .x24).trans h24)))))))))
        have h25_10 : t10.getReg .x25 = BitVec.ofNat 64 n :=
          (r10 .x25 (by decide)).trans ((r9 .x25 (by decide)).trans ((r8 .x25 (by decide)).trans ((r7 .x25 (by decide)).trans
            ((r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans ((r4 .x25 (by decide)).trans ((r3 .x25 (by decide)).trans
              ((r2 .x25 (by decide)).trans ((r1 .x25).trans h25)))))))))
        have h26_10 : t10.getReg .x26 = BitVec.ofNat 64 np :=
          (r10 .x26 (by decide)).trans ((r9 .x26 (by decide)).trans ((r8 .x26 (by decide)).trans ((r7 .x26 (by decide)).trans
            ((r6 .x26 (by decide)).trans ((r5 .x26 (by decide)).trans ((r4 .x26 (by decide)).trans ((r3 .x26 (by decide)).trans
              ((r2 .x26 (by decide)).trans ((r1 .x26).trans h26)))))))))
        have h27_10 : t10.getReg .x27 = s.getReg .x27 :=
          (r10 .x27 (by decide)).trans ((r9 .x27 (by decide)).trans ((r8 .x27 (by decide)).trans ((r7 .x27 (by decide)).trans
            ((r6 .x27 (by decide)).trans ((r5 .x27 (by decide)).trans ((r4 .x27 (by decide)).trans h27_3))))))
        refine ms_offer_inner_safe _ t10 i n np hi1 hi2 hn hnp rfl he10 hmt10 hat10 h24_10 h25_10 h26_10
          (by rw [h27_10]; exact h27p) (by rw [h27_10]; exact h27l) (by rw [hm10, if_pos rfl]; exact hw112_lt) ?_
        intro fuel11 t11 hfl11 p11 e11 m11 hat11 h24_11 h27_11 ⟨n1, np1, hn1, hnp1, h25_11, h26_11⟩ m11_st0 m11_st8
        have h27_11' : t11.getReg .x27 = s.getReg .x27 := h27_11.trans h27_10
        have sMk0 := symRun_psteps_sound msOfMk0 (CodeAt.sub codeAt_search 261 2 (by decide))
          (live_take (live_ms1 261 2 (by decide) (by decide))) t11 p11 trivial (by decide +kernel)
        refine SafeExec.of_psteps sMk0 ?_
        set t12 := msOfMk0.res.toState t11 with ht12
        have r12 : RegsPreserved [.x1, .x14] t11 t12 := SymState.regsPreserved rfl t11 _
        have m12 : ∀ p, t12.getMem p = t11.getMem p := SymState.memEq_of_nil rfl t11 _
        refine mark_safe hi1 (by omega) (by simp only [ht12, Result.toState_pc, msOfMk0.res, E.eval]; decide)
          (e11.of_preserved r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m11.of_mem_eq m12) ⟨(r12 .x8 (by decide)).trans hat11.1, (r12 .x9 (by decide)).trans hat11.2⟩
          (by rw [r12 .x27 (by decide), h27_11']; exact h27p) (by rw [r12 .x27 (by decide), h27_11']; exact h27l) ?_
        intro fuel13 t13 hfl13 p13 e13 m13 r13 m13_out
        have p13' : t13.pc = MS 263 := by
          have h1_12 : t12.getReg .x1 = MS 263 := by simp only [ht12, Result.toState_getReg, msOfMk0.res, RegFile.get, E.eval]; decide
          rw [p13, h1_12]; decide
        have hat13 : AtNode i t13 := ⟨(r13 .x8 (by decide)).trans ((r12 .x8 (by decide)).trans hat11.1),
          (r13 .x9 (by decide)).trans ((r12 .x9 (by decide)).trans hat11.2)⟩
        have sF2_0 := symRun_psteps_sound msOfOutF2 (CodeAt.sub codeAt_search 263 1 (by decide))
          (live_take (live_ms1 263 1 (by decide) (by decide))) t13 p13' trivial (by decide +kernel)
        refine SafeExec.of_psteps sF2_0 ?_
        set t14 := msOfOutF2.res.toState t13 with ht14
        have r14 : RegsPreserved [.x1] t13 t14 := SymState.regsPreserved rfl t13 _
        have m14 : ∀ p, t14.getMem p = t13.getMem p := SymState.memEq_of_nil rfl t13 _
        obtain ⟨t15, k15, hk15, sF2, p15, h5_15, r15, m15⟩ := fix2_psteps hi1 (by omega)
          (by simp only [ht14, Result.toState_pc, msOfOutF2.res, E.eval]; decide)
          (e13.of_preserved r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m13.of_mem_eq m14) ⟨(r14 .x8 (by decide)).trans hat13.1, (r14 .x9 (by decide)).trans hat13.2⟩
        refine SafeExec.of_psteps sF2 ?_
        have p15' : t15.pc = MS 264 := by
          have h1_14 : t14.getReg .x1 = MS 264 := by simp only [ht14, Result.toState_getReg, msOfOutF2.res, RegFile.get, E.eval]; decide
          rw [p15, h1_14]; decide
        have sFl := symRun_psteps_sound msOfOutFl (CodeAt.sub codeAt_search 264 1 (by decide))
          (live_take (live_ms1 264 1 (by decide) (by decide))) t15 p15' trivial (by decide +kernel)
        refine SafeExec.of_psteps sFl ?_
        set t16 := msOfOutFl.res.toState t15 with ht16
        have r16 : ∀ r, t16.getReg r = t15.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t15 _ r (by simp)
        have m16 : ∀ p, t16.getMem p = t13.getMem p := fun p => (SymState.memEq_of_nil rfl t15 _ p).trans ((m15 p).trans (m14 p))
        have h24_15 : t15.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r15 .x24 (by decide)).trans ((r14 .x24 (by decide)).trans ((r13 .x24 (by decide)).trans ((r12 .x24 (by decide)).trans h24_11)))
        have h25_15 : t15.getReg .x25 = BitVec.ofNat 64 n1 :=
          (r15 .x25 (by decide)).trans ((r14 .x25 (by decide)).trans ((r13 .x25 (by decide)).trans ((r12 .x25 (by decide)).trans h25_11)))
        have h26_15 : t15.getReg .x26 = BitVec.ofNat 64 np1 :=
          (r15 .x26 (by decide)).trans ((r14 .x26 (by decide)).trans ((r13 .x26 (by decide)).trans ((r12 .x26 (by decide)).trans h26_11)))
        have h27_15 : t15.getReg .x27 = s.getReg .x27 :=
          (r15 .x27 (by decide)).trans ((r14 .x27 (by decide)).trans ((r13 .x27 (by decide)).trans ((r12 .x27 (by decide)).trans h27_11')))
        have he16 : MsEnv t16 :=
          e13.of_preserved (clob := [.x1, .x5])
            (fun r hr => (r16 r).trans ((r15 r (not_mem_of_sub hr (by decide))).trans (r14 r (not_mem_of_sub hr (by decide)))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat16 : AtNode i t16 :=
          ⟨(r16 .x8).trans ((r15 .x8 (by decide)).trans ((r14 .x8 (by decide)).trans hat13.1)),
           (r16 .x9).trans ((r15 .x9 (by decide)).trans ((r14 .x9 (by decide)).trans hat13.2))⟩
        have hst0_13 : ∀ j < 824, j ≠ i → t13.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) := fun j hj hne => by
          rw [m13_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m12, m11_st0 j hj hne, hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m3_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2]
        have hst8_13 : ∀ j < 824, t13.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) := fun j hj => by
          rw [m13_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m12, m11_st8 j hj, hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m3_out _ (by simp only [wadd, wof]; omega) (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2]
        by_cases hfull : np1 = roomOf i
        · subst hfull
          have p16 : t16.pc = MS 271 := by simp only [ht16, Result.toState_pc, msOfOutFl.res, E.eval, CmpOp.eval, h26_15, h5_15, beq_self_eq_true]; decide
          exact hcont _ t16 (by clear * - hfl3 hfl11 hfl13; omega) p16 he16 (m13.of_mem_eq m16) hat16
            ⟨n1, roomOf i, by omega, by omega, (r16 .x25).trans h25_15, (r16 .x26).trans h26_15⟩
            (fun j hj hne => (m16 _).trans (hst0_13 j hj hne)) (fun j hj => (m16 _).trans (hst8_13 j hj))
        · have hne_np1 : (BitVec.ofNat 64 np1 == BitVec.ofNat 64 (roomOf i)) = false :=
            beq_false_of_ne (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
          have p16 : t16.pc = MS 265 := by simp only [ht16, Result.toState_pc, msOfOutFl.res, E.eval, CmpOp.eval, h26_15, h5_15, hne_np1]; decide
          have sK2 := symRun_psteps_sound msOfK2 (CodeAt.sub codeAt_search 265 3 (by decide))
            (live_take (live_ms1 265 3 (by decide) (by decide))) t16 p16 trivial (by decide +kernel)
          refine SafeExec.of_psteps sK2 ?_
          set t17 := msOfK2.res.toState t16 with ht17
          have r17 : RegsPreserved [.x1, .x10, .x11] t16 t17 := SymState.regsPreserved rfl t16 _
          have m17 : ∀ p, t17.getMem p = t13.getMem p := fun p => (SymState.memEq_of_nil rfl t16 _ p).trans (m16 p)
          obtain ⟨t18, sK', p18, h10_18, _, r18, m18⟩ := kids_psteps (a := a) (b := 0) (by omega) hi2
            (by simp only [ht17, Result.toState_pc, msOfK2.res, E.eval]; decide) (m13.of_mem_eq m17)
            ⟨(r17 .x8 (by decide)).trans hat16.1, (r17 .x9 (by decide)).trans hat16.2⟩
            (by simp only [ht17, Result.toState_getReg, msOfK2.res, RegFile.get, E.eval, BinOp.eval, (r16 .x27).trans h27_15, ha_eq]) rfl
          refine SafeExec.of_psteps sK' ?_
          have p18' : t18.pc = MS 268 := by
            have h1_17 : t17.getReg .x1 = MS 268 := by simp only [ht17, Result.toState_getReg, msOfK2.res, RegFile.get, E.eval]; decide
            rw [p18, h1_17]; decide
          have m18_13 : ∀ p, t18.getMem p = t13.getMem p := fun p => (m18 p).trans (m17 p)
          have ha16 := eb_addr_props (i := 2 * i) (by omega) (by omega) (k := a) (o := 16) (by omega) (Or.inr (Or.inr rfl))
          have ha16eq : (ebOf (2 * i) + BitVec.ofNat 64 (24 * a)) + 16#64 = ebOf (2 * i) + BitVec.ofNat 64 (24 * a + 16) := by
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          have sNx := symRun_psteps_sound msOfNext (CodeAt.sub codeAt_search 268 3 (by decide))
            (live_take (live_ms1 268 3 (by decide) (by decide))) t18 p18'
            (by simp only [Result.obligsSafe, msOfNext.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h10_18, ha16eq]
                exact align8_safe ha16.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
          refine SafeExec.of_psteps sNx ?_
          set t19 := msOfNext.res.toState t18 with ht19
          have r19 : RegsPreserved [.x27] t18 t19 := SymState.regsPreserved rfl t18 _
          have m19 : ∀ p, t19.getMem p = t13.getMem p := fun p => (SymState.memEq_of_nil rfl t18 _ p).trans (m18_13 p)
          have h27_19 : (t19.getReg .x27).toNat < 16384 := by
            have hev : t19.getReg .x27 = (t13.getMem (ebOf (2 * i) + BitVec.ofNat 64 (24 * a + 16))) >>> 48 := by
              simp only [ht19, Result.toState_getReg, msOfNext.res, RegFile.get, E.eval, BinOp.eval, h10_18, ha16eq, sh_48, m18_13]
            rw [hev]; exact lanesOk_lane3 (m13.ent _ ha16.2.1 ha16.2.2.1 (ha16.2.2.2.2.1 rfl))
          refine ih _ (by clear * - hfl3 hfl11 hfl13; omega) t19 i n1 np1 hi1 hi2 hn1 hnp1
            (by simp only [ht19, Result.toState_pc, msOfNext.res, E.eval]; decide)
            (he16.of_preserved (clob := [.x1, .x6, .x10, .x11, .x27, .x28, .x29])
              (fun r hr => (r19 r (not_mem_of_sub hr (by decide))).trans ((r18 r (not_mem_of_sub hr (by decide))).trans (r17 r (not_mem_of_sub hr (by decide)))))
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m13.of_mem_eq m19)
            ⟨(r19 .x8 (by decide)).trans ((r18 .x8 (by decide)).trans ((r17 .x8 (by decide)).trans hat16.1)),
             (r19 .x9 (by decide)).trans ((r18 .x9 (by decide)).trans ((r17 .x9 (by decide)).trans hat16.2))⟩
            ((r19 .x24 (by decide)).trans ((r18 .x24 (by decide)).trans ((r17 .x24 (by decide)).trans ((r16 .x24).trans h24_15))))
            ((r19 .x25 (by decide)).trans ((r18 .x25 (by decide)).trans ((r17 .x25 (by decide)).trans ((r16 .x25).trans h25_15))))
            ((r19 .x26 (by decide)).trans ((r18 .x26 (by decide)).trans ((r17 .x26 (by decide)).trans ((r16 .x26).trans h26_15))))
            h27_19 ?_
          intro fuel' t hfl' hpt et mt hatt hres hst0t hst8t
          refine hcont fuel' t (by omega) hpt et mt hatt hres ?_ ?_
          · intro j hj hne; rw [hst0t j hj hne, m19, hst0_13 j hj hne]
          · intro j hj; rw [hst8t j hj, m19, hst8_13 j hj]

private theorem ms_batch_subtree_safe :
    ∀ k i, 824 - i ≤ k → 2 ≤ i → i < 824 →
      ∀ fuel s, s.pc = MS 118 → MsEnv s → MsSafeMem s → AtNode i s →
        (∀ j, InSub i j → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) →
        (∀ fuel' t, fuel' < fuel → t.pc = MS 304 → MsEnv t → MsSafeMem t → AtNode i t →
          (t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 8))).toNat ≤ 7260 →
          (∀ j < 824, ¬ InSub i j → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))) →
          (∀ j < 824, ¬ InSub i j → t.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j + 8))) →
          SafeExec kgGuestImage fuel' t) →
        SafeExec kgGuestImage fuel s := by
  intro k
  induction k with
  | zero => intro i hk _ hi2; omega
  | succ k ih =>
    intro i hk hi1 hi2 fuel s hpc e m hat hroom hcont
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrb := row_bounds.2.1 i hi1 hi2
      have sChk := symRun_psteps_sound msBtChk (CodeAt.sub codeAt_search 118 1 (by decide))
        (live_take (live_ms1 118 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sChk ?_
      set t1 := msBtChk.res.toState s with ht1
      have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      by_cases htip : 412 ≤ i
      · -- Tip case (`412 ≤ i < 824`)
        have hult : (BitVec.ofNat 64 i).ult 412#64 = false := by
          rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
        have p1 : t1.pc = MS 122 := by simp only [ht1, Result.toState_pc, msBtChk.res, E.eval, CmpOp.eval, hat.1, e.x20, hult]; decide
        have h8_1 : t1.getReg .x8 = BitVec.ofNat 64 i := (r1 .x8).trans hat.1
        have h22_1 : t1.getReg .x22 = 0x110000#64 := (r1 .x22).trans e.x22
        have h32i : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have sPre := symRun_psteps_sound msTipPre (CodeAt.sub codeAt_search 122 3 (by decide))
          (live_take (live_ms1 122 3 (by decide) (by decide))) t1 p1
          (by simp only [Result.obligsSafe, msTipPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h8_1, h22_1, sh_5, h32i, BitVec.add_zero]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sPre ?_
        set t2 := msTipPre.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5, .x24, .x25] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        set n0 := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i))).toNat
        have hn0_le : n0 ≤ roomOf i := hroom i (inSub_refl hi2)
        have h24_2 : t2.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := by
          simp only [ht2, Result.toState_getReg, msTipPre.res, RegFile.get, E.eval, BinOp.eval, h8_1, h22_1, sh_5, h32i]
        have h25_2 : t2.getReg .x25 = BitVec.ofNat 64 n0 := by
          simp only [ht2, Result.toState_getReg, msTipPre.res, RegFile.get, E.eval, BinOp.eval, h8_1, h22_1, sh_5, h32i, BitVec.add_zero, m1]
          exact BitVec.eq_of_toNat_eq (by simp only [wof, n0]; omega)
        refine ms_tip_fill_safe _ t2 i n0 htip hi2 hn0_le rfl
          (e.of_preserved (clob := [.x5, .x24, .x25]) (fun r hr => (r2 r hr).trans (r1 r))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) ⟨(r2 .x8 (by decide)).trans h8_1, (r2 .x9 (by decide)).trans ((r1 .x9).trans hat.2)⟩
          h24_2 h25_2 ?_
        intro fuel3 t3 hfl3 p3 e3 m3 hat3 h24_3 ⟨n1, hn1_1, hn1_2, h25_3⟩ m3_st0 m3_st8
        have hst8i : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have sP0 := symRun_psteps_sound msTipP0 (CodeAt.sub codeAt_search 129 3 (by decide))
          (live_take (live_ms1 129 3 (by decide) (by decide))) t3 p3
          (by simp only [Result.obligsSafe, msTipP0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_3, hst8i]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sP0 ?_
        set t4 := msTipP0.res.toState t3 with ht4
        have r4 : RegsPreserved [.x5, .x26] t3 t4 := SymState.regsPreserved rfl t3 _
        have hm4 : ∀ a, t4.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) then BitVec.ofNat 64 n1 else t3.getMem a := fun a => by
          simp only [ht4, Result.toState, SymState.toState_getMem, msTipP0.res, memEval, Addr.eval, E.eval, h24_3, h25_3, hst8i]
        have hmt4 : MsSafeMem t4 := m3.of_set_st8 hi2 hm4
        refine ms_tip_p0_loop_safe _ t4 0 n1 (by omega) hn1_2 rfl
          (e3.of_preserved r4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hmt4 (by simp only [ht4, Result.toState_getReg, msTipP0.res, RegFile.get, E.eval]; decide)
          ((r4 .x25 (by decide)).trans h25_3) rfl ?_
        intro fuel5 t5 hfl5 p5 e5 m5 h25_5 h26_5 r5 m5_out
        have sJ := symRun_psteps_sound msTipJmp (CodeAt.sub codeAt_search 136 1 (by decide))
          (live_take (live_ms1 136 1 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
        refine SafeExec.of_psteps sJ ?_
        set t6 := msTipJmp.res.toState t5 with ht6
        have r6 : ∀ r, t6.getReg r = t5.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t5 _ r (by simp)
        have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
        refine ms_ub_phase_safe hi1 hi2 (by omega) hn1_2 (by simp only [ht6, Result.toState_pc, msTipJmp.res, E.eval]; decide)
          (e5.of_regs (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _) (r6 _)) (m5.of_mem_eq m6)
          ⟨(r6 .x8).trans ((r5 .x8 (by decide)).trans ((r4 .x8 (by decide)).trans hat3.1)),
           (r6 .x9).trans ((r5 .x9 (by decide)).trans ((r4 .x9 (by decide)).trans hat3.2))⟩
          ((r6 .x25).trans h25_5) ((r6 .x26).trans h26_5) ?_
        intro fuel' t hfl' hpt et mt hatt m_st0 m_st8
        refine hcont fuel' t (by have h1 : msBtChk.res.steps = 1 := rfl; clear * - h1 hfl3 hfl5 hfl'; omega) hpt et mt hatt ?_ ?_ ?_
        · rw [m_st8 i hi2, m6, m5_out _ (by simp only [wadd, wof]; omega), hm4, if_pos rfl, wof]; omega
        · intro j hj hnot
          have hne : j ≠ i := fun he => hnot (by subst he; exact inSub_refl hi2)
          rw [m_st0 j hj, m6, m5_out _ (by simp only [wadd, wof]; omega), hm4,
            if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m3_st0 j hj hne, m2]
        · intro j hj hnot
          have hne : j ≠ i := fun he => hnot (by subst he; exact inSub_refl hi2)
          rw [m_st8 j hj, m6, m5_out _ (by simp only [wadd, wof]; omega), hm4,
            if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m3_st8 j hj, m2]
      · -- Internal case (`2 ≤ i < 412`)
        have hi_lt : i < 412 := by omega
        have hrbc := row_bounds.2.2.1 i (by omega) hi_lt
        have hult : (BitVec.ofNat 64 i).ult 412#64 = true := by
          rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true hi_lt]
        have p1 : t1.pc = MS 119 := by simp only [ht1, Result.toState_pc, msBtChk.res, E.eval, CmpOp.eval, hat.1, e.x20, hult]; decide
        have sD := symRun_psteps_sound msBtDesc (CodeAt.sub codeAt_search 119 3 (by decide))
          (live_take (live_ms1 119 3 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sD ?_
        set t2 := msBtDesc.res.toState t1 with ht2
        have r2 : RegsPreserved [.x8, .x9] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        have hatL : AtNode (2 * i) t2 := by
          refine ⟨?_, ?_⟩
          · simp only [ht2, Result.toState_getReg, msBtDesc.res, RegFile.get, E.eval, BinOp.eval, r1 .x8, hat.1, sh_1]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
          · simp only [ht2, Result.toState_getReg, msBtDesc.res, RegFile.get, E.eval, BinOp.eval, r1 .x9, hat.2, hrbc.2.1]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        -- Recurse on left child `2 * i`
        refine ih (2 * i) (by omega) (by omega) (by omega) _ t2
          (by simp only [ht2, Result.toState_pc, msBtDesc.res, E.eval]; decide)
          (e.of_preserved (clob := [.x8, .x9]) (fun r hr => (r2 r hr).trans (r1 r))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m.of_mem_eq m2) hatL (fun j hj => by rw [m2]; exact hroom j (inSub_child_left hj)) ?_
        intro fuel3 t3 hfl3 p3 e3 m3 hat3 hL8_3 m3_st0 m3_st8
        have sR0 := symRun_psteps_sound msBtRet0 (CodeAt.sub codeAt_search 304 3 (by decide))
          (live_take (live_ms1 304 3 (by decide) (by decide))) t3 p3 trivial (by decide +kernel)
        refine SafeExec.of_psteps sR0 ?_
        set t4 := msBtRet0.res.toState t3 with ht4
        have r4 : RegsPreserved [.x5, .x8] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
        have h2i_ev : (BitVec.ofNat 64 (2 * i) &&& 1#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, wof, show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]; omega
        have p4 : t4.pc = MS 118 := by simp only [ht4, Result.toState_pc, msBtRet0.res, E.eval, BinOp.eval, CmpOp.eval, hat3.1, h2i_ev]; decide
        have hatR : AtNode (2 * i + 1) t4 := by
          refine ⟨?_, ?_⟩
          · simp only [ht4, Result.toState_getReg, msBtRet0.res, RegFile.get, E.eval, BinOp.eval, hat3.1]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          · rw [r4 .x9 (by decide), hat3.2, hrbc.2.1, hrbc.2.2.1]
        -- Recurse on right child `2 * i + 1`
        refine ih (2 * i + 1) (by omega) (by omega) (by omega) _ t4 p4
          (e3.of_preserved r4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m3.of_mem_eq m4) hatR (fun j hj => by
            rw [m4, m3_st0 j hj.1 (not_inSub_sib (by omega) hj), m2]; exact hroom j (inSub_child_right hj)) ?_
        intro fuel5 t5 hfl5 p5 e5 m5 hat5 hR8_5 m5_st0 m5_st8
        have sR0b := symRun_psteps_sound msBtRet0 (CodeAt.sub codeAt_search 304 3 (by decide))
          (live_take (live_ms1 304 3 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
        refine SafeExec.of_psteps sR0b ?_
        set t6 := msBtRet0.res.toState t5 with ht6
        have r6 : RegsPreserved [.x5, .x8] t5 t6 := SymState.regsPreserved rfl t5 _
        have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
        have h2i1_odd : (BitVec.ofNat 64 (2 * i + 1) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, wof, show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]; omega
        have p6 : t6.pc = MS 307 := by simp only [ht6, Result.toState_pc, msBtRet0.res, E.eval, BinOp.eval, CmpOp.eval, hat5.1, h2i1_odd]; decide
        have h8_6 : t6.getReg .x8 = BitVec.ofNat 64 (2 * i + 2) := by
          simp only [ht6, Result.toState_getReg, msBtRet0.res, RegFile.get, E.eval, BinOp.eval, hat5.1]
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h9_6 : t6.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * (Nat.log2 i + 1)) := by
          rw [r6 .x9 (by decide), hat5.2, hrbc.2.2.1]
        have sR1 := symRun_psteps_sound msBtRet1 (CodeAt.sub codeAt_search 307 5 (by decide))
          (live_take (live_ms1 307 5 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
        refine SafeExec.of_psteps sR1 ?_
        set t7 := msBtRet1.res.toState t6 with ht7
        have r7 : RegsPreserved [.x5, .x8, .x9] t6 t7 := SymState.regsPreserved rfl t6 _
        have m7 : ∀ a, t7.getMem a = t5.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans (m6 a)
        have hsub_sr : ((BitVec.ofNat 64 (2 * i + 2) + 0xffffffffffffffff#64) >>> 1) = BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, wadd, wof, Nat.shiftRight_eq_div_pow]; omega
        have hi_ne1 : (BitVec.ofNat 64 i != 1#64) = true :=
          bne_iff_ne.mpr (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
        have p7 : t7.pc = MS 137 := by
          simp only [ht7, Result.toState_pc, msBtRet1.res, E.eval, BinOp.eval, CmpOp.eval, h8_6, sh_1, hsub_sr, hi_ne1]; decide
        have hat7 : AtNode i t7 := by
          refine ⟨?_, ?_⟩
          · simp only [ht7, Result.toState_getReg, msBtRet1.res, RegFile.get, E.eval, BinOp.eval, h8_6, sh_1, hsub_sr]
          · simp only [ht7, Result.toState_getReg, msBtRet1.res, RegFile.get, E.eval, BinOp.eval, h9_6]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have he7 : MsEnv t7 :=
          e5.of_preserved (clob := [.x5, .x8, .x9])
            (fun r hr => (r7 r hr).trans (r6 r (not_mem_of_sub hr (by decide))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        -- Drain at internal node `i` (`MS 137 .. MS 168`)
        have h32i : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have sDrP := symRun_psteps_sound msDrPre (CodeAt.sub codeAt_search 137 3 (by decide))
          (live_take (live_ms1 137 3 (by decide) (by decide))) t7 p7
          (by simp only [Result.obligsSafe, msDrPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hat7.1, he7.x22, sh_5, h32i, BitVec.add_zero]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sDrP ?_
        set t8 := msDrPre.res.toState t7 with ht8
        have r8 : RegsPreserved [.x5, .x24, .x25] t7 t8 := SymState.regsPreserved rfl t7 _
        have m8 : ∀ a, t8.getMem a = t5.getMem a := fun a => (SymState.memEq_of_nil rfl t7 _ a).trans (m7 a)
        have hnot_self := not_inSub_self_of_child (i := i) (by omega)
        have hst0_i_eq : t5.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) := by
          rw [m5_st0 i hi2 hnot_self.2, m4, m3_st0 i hi2 hnot_self.1, m2]
        set n0 := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i))).toNat
        have hn0_le : n0 ≤ roomOf i := hroom i (inSub_refl hi2)
        have h24_8 : t8.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := by
          simp only [ht8, Result.toState_getReg, msDrPre.res, RegFile.get, E.eval, BinOp.eval, hat7.1, he7.x22, sh_5, h32i]
        have h25_8 : t8.getReg .x25 = BitVec.ofNat 64 n0 := by
          simp only [ht8, Result.toState_getReg, msDrPre.res, RegFile.get, E.eval, BinOp.eval, hat7.1, he7.x22, sh_5, h32i, BitVec.add_zero, m7, hst0_i_eq]
          exact BitVec.eq_of_toNat_eq (by simp only [wof, n0]; omega)
        have h25_mem8 : t8.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i)) = BitVec.ofNat 64 n0 := by
          rw [m8, hst0_i_eq]; exact BitVec.eq_of_toNat_eq (by simp only [wof, n0]; omega)
        have hL8_8 : (t8.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i) + 8))).toNat ≤ 7260 := by
          rw [m8, m5_st8 (2 * i) (by omega) (not_inSub_sib_sym (by omega) (inSub_refl (by omega))), m4]; exact hL8_3
        have hR8_8 : (t8.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i + 1) + 8))).toNat ≤ 7260 := by
          rw [m8]; exact hR8_5
        refine ms_drain_loop_safe _ t8 i n0 hi1 hi_lt hn0_le rfl
          (he7.of_preserved r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m5.of_mem_eq m8) ⟨(r8 .x8 (by decide)).trans hat7.1, (r8 .x9 (by decide)).trans hat7.2⟩
          h24_8 h25_8 h25_mem8 hL8_8 hR8_8 ?_
        intro fuel9 t9 hfl9 p9 e9 m9 hat9 h24_9 ⟨n1, hn1_le, h25_9⟩ m9_st0 m9_st8
        -- `msHdA` (`MS 168`, store `x25` -> `MS_STATE[i].8`) + `msHdB` (`MS 169..174`) + zero HD + build HD
        have hst8i : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have sHdA := symRun_psteps_sound msHdA (CodeAt.sub codeAt_search 168 1 (by decide))
          (live_take (live_ms1 168 1 (by decide) (by decide))) t9 p9
          (by simp only [Result.obligsSafe, msHdA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_9, hst8i]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sHdA ?_
        set t10 := msHdA.res.toState t9 with ht10
        have r10 : ∀ r, t10.getReg r = t9.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t9 _ r (by simp)
        have hm10 : ∀ a, t10.getMem a = if a = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) then BitVec.ofNat 64 n1 else t9.getMem a := fun a => by
          simp only [ht10, Result.toState, SymState.toState_getMem, msHdA.res, memEval, Addr.eval, E.eval, h24_9, h25_9, hst8i]
        have hmt10 : MsSafeMem t10 := m9.of_set_st8 hi2 hm10
        have he10 : MsEnv t10 := e9.of_regs (r10 _) (r10 _) (r10 _) (r10 _) (r10 _) (r10 _) (r10 _)
        have hat10 : AtNode i t10 := ⟨(r10 .x8).trans hat9.1, (r10 .x9).trans hat9.2⟩
        have h64i : BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (32 * (2 * i)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have sHdB := symRun_psteps_sound msHdB (CodeAt.sub codeAt_search 169 6 (by decide))
          (live_take (live_ms1 169 6 (by decide) (by decide))) t10 rfl
          (by simp only [Result.obligsSafe, msHdB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hat10.1, he10.x22, sh_6, h64i, BitVec.add_zero]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sHdB ?_
        set t11 := msHdB.res.toState t10 with ht11
        have r11 : RegsPreserved [.x5, .x6] t10 t11 := SymState.regsPreserved rfl t10 _
        have m11 : ∀ a, t11.getMem a = t10.getMem a := SymState.memEq_of_nil rfl t10 _
        set limL := (t10.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i)))).toNat
        have hlimL : limL < 15360 := hmt10.st0 (2 * i) (by omega)
        have h5_11 : t11.getReg .x5 = 0x118000#64 + BitVec.ofNat 64 (8 * limL) := by
          have hmem_eq : t10.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (2 * i))) = BitVec.ofNat 64 limL :=
            BitVec.eq_of_toNat_eq (by simp only [wof, limL]; omega)
          simp only [ht11, Result.toState_getReg, msHdB.res, RegFile.get, E.eval, BinOp.eval, hat10.1, he10.x22, sh_6, h64i, BitVec.add_zero, hmem_eq, shl3_8 limL (by omega), BitVec.add_comm _ 0x118000#64]
        refine ms_hd_zero_loop_safe _ t11 0 limL hlimL (Or.inl rfl) rfl
          (he10.of_preserved r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hmt10.of_mem_eq m11) (by simp only [ht11, Result.toState_getReg, msHdB.res, RegFile.get, E.eval]; decide) h5_11 ?_
        intro fuel12 t12 hfl12 p12 e12 m12 r12 m12_out
        have sBase0 := symRun_psteps_sound msHdBase (CodeAt.sub codeAt_search 178 1 (by decide))
          (live_take (live_ms1 178 1 (by decide) (by decide))) t12 p12 trivial (by decide +kernel)
        refine SafeExec.of_psteps sBase0 ?_
        set t13 := msHdBase.res.toState t12 with ht13
        have r13 : RegsPreserved [.x1] t12 t13 := SymState.regsPreserved rfl t12 _
        have m13 : ∀ a, t13.getMem a = t12.getMem a := SymState.memEq_of_nil rfl t12 _
        have hat13 : AtNode i t13 :=
          ⟨(r13 .x8 (by decide)).trans ((r12 .x8 (by decide)).trans ((r11 .x8 (by decide)).trans hat10.1)),
           (r13 .x9 (by decide)).trans ((r12 .x9 (by decide)).trans ((r11 .x9 (by decide)).trans hat10.2))⟩
        obtain ⟨t14, sBase, p14, h13_14, r14, m14⟩ := base_psteps hi1 hi2
          (by simp only [ht13, Result.toState_pc, msHdBase.res, E.eval]; decide) (m12.of_mem_eq m13) hat13
        refine SafeExec.of_psteps sBase ?_
        have p14' : t14.pc = MS 179 := by
          have h1_13 : t13.getReg .x1 = MS 179 := by simp only [ht13, Result.toState_getReg, msHdBase.res, RegFile.get, E.eval]; decide
          rw [p14, h1_13]; decide
        have sPrep := symRun_psteps_sound msHdPrep (CodeAt.sub codeAt_search 179 9 (by decide))
          (live_take (live_ms1 179 9 (by decide) (by decide))) t14 p14' trivial (by decide +kernel)
        refine SafeExec.of_psteps sPrep ?_
        set t15 := msHdPrep.res.toState t14 with ht15
        have r15 : RegsPreserved [.x5, .x6, .x7, .x30, .x31] t14 t15 := SymState.regsPreserved rfl t14 _
        have m15 : ∀ a, t15.getMem a = t12.getMem a := fun a => (SymState.memEq_of_nil rfl t14 _ a).trans ((m14 a).trans (m13 a))
        have h25_14 : t14.getReg .x25 = BitVec.ofNat 64 n1 :=
          (r14 .x25 (by decide)).trans ((r13 .x25 (by decide)).trans ((r12 .x25 (by decide)).trans ((r11 .x25 (by decide)).trans ((r10 .x25).trans h25_9))))
        have h24_14 : t14.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r14 .x24 (by decide)).trans ((r13 .x24 (by decide)).trans ((r12 .x24 (by decide)).trans ((r11 .x24 (by decide)).trans ((r10 .x24).trans h24_9))))
        have he15 : MsEnv t15 :=
          e12.of_preserved (clob := [.x1, .x5, .x6, .x7, .x13, .x30, .x31])
            (fun r hr => (r15 r (not_mem_of_sub hr (by decide))).trans ((r14 r (not_mem_of_sub hr (by decide))).trans (r13 r (not_mem_of_sub hr (by decide)))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat15 : AtNode i t15 :=
          ⟨(r15 .x8 (by decide)).trans ((r14 .x8 (by decide)).trans hat13.1),
           (r15 .x9 (by decide)).trans ((r14 .x9 (by decide)).trans hat13.2)⟩
        refine ms_hd_build_loop_safe _ t15 i n1 hi1 hi_lt (by omega) rfl he15 (m12.of_mem_eq m15) hat15
          (by simp only [ht15, Result.toState_getReg, msHdPrep.res, RegFile.get, E.eval, BinOp.eval, h25_14, BitVec.add_zero])
          (by simp only [ht15, Result.toState_getReg, msHdPrep.res, RegFile.get, E.eval, BinOp.eval, h25_14, h13_14, sh_1, sh_3, shl24 n1 (by omega)])
          (by simp only [ht15, Result.toState_getReg, msHdPrep.res, RegFile.get, E.eval, BinOp.eval, h25_14, shl3_8 n1 (by omega), BitVec.add_comm _ 0x172000#64])
          rfl ?_
        intro fuel16 t16 hfl16 p16 e16 m16 hat16 r16 m16_out
        -- `msOfInit` (`MS 200..204`) -> `fix9_psteps (c := 2*i)` -> `msOfLd` (`MS 205..208`) -> `ms_offer_outer_safe` -> `ms_ub_phase_safe`
        have hm104 : t16.getMem (t16.getReg .x9 + 104#64) = rowW (Nat.log2 i + 1) 5 := by
          rw [hat16.2]; exact m16.row_next_get hrbc.1 (j := 5) (by decide)
        have hsh_lt : (rowW (Nat.log2 i + 1) 5).toNat < 64 := by
          have := (row_bounds.2.1 (2 * i) (by omega) (by omega)).2.2.2.2.2.2.1
          rwa [hrbc.2.1] at this
        have hsh_mod : (rowW (Nat.log2 i + 1) 5).toNat % 64 = (rowW (Nat.log2 i + 1) 5).toNat := Nat.mod_eq_of_lt hsh_lt
        have h2i_eq : BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have sOI := symRun_psteps_sound msOfInit (CodeAt.sub codeAt_search 200 5 (by decide))
          (live_take (live_ms1 200 5 (by decide) (by decide))) t16 p16
          (by simp only [Result.obligsSafe, msOfInit.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hat16.2]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inr (by simp only [wadd, wof, VM_HI]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sOI ?_
        set t17 := msOfInit.res.toState t16 with ht17
        have r17 : RegsPreserved [.x1, .x5, .x6, .x26, .x28] t16 t17 := SymState.regsPreserved rfl t16 _
        have m17 : ∀ a, t17.getMem a = t16.getMem a := SymState.memEq_of_nil rfl t16 _
        obtain ⟨t18, k18, _, sF9, p18, hsum18, r18, m18⟩ := fix9_psteps (i := i) (c := 2 * i) (by omega) hi_lt (Or.inl rfl)
          (by simp only [ht17, Result.toState_pc, msOfInit.res, E.eval]; decide)
          (e16.of_preserved r17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m16.of_mem_eq m17) ⟨(r17 .x8 (by decide)).trans hat16.1, (r17 .x9 (by decide)).trans hat16.2⟩
          (by simp only [ht17, Result.toState_getReg, msOfInit.res, RegFile.get, E.eval, BinOp.eval, hat16.1, sh_1, h2i_eq])
          (by simp only [ht17, Result.toState_getReg, msOfInit.res, RegFile.get, E.eval, BinOp.eval, hat16.1, sh_1, h2i_eq, hm104, hsh_mod])
        refine SafeExec.of_psteps sF9 ?_
        have p18' : t18.pc = MS 205 := by
          have h1_17 : t17.getReg .x1 = MS 205 := by simp only [ht17, Result.toState_getReg, msOfInit.res, RegFile.get, E.eval]; decide
          rw [p18, h1_17]; decide
        have m18_16 : ∀ a, t18.getMem a = t16.getMem a := fun a => (m18 a).trans (m17 a)
        have hrbL := row_bounds.2.1 (2 * i) (by omega) (by omega)
        have sOL := symRun_psteps_sound msOfLd (CodeAt.sub codeAt_search 205 4 (by decide))
          (live_take (live_ms1 205 4 (by decide) (by decide))) t18 p18'
          (by simp only [Result.obligsSafe, msOfLd.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hsum18, BitVec.add_zero]
              exact align8_safe hrbL.2.2.2.2.2.2.2.2.2.2.1 (by simp only [MEMORY_BYTES]; omega) (Or.inl (by simp only [VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sOL ?_
        set t19 := msOfLd.res.toState t18 with ht19
        have r19 : RegsPreserved [.x5, .x27] t18 t19 := SymState.regsPreserved rfl t18 _
        have m19 : ∀ a, t19.getMem a = t16.getMem a := fun a => (SymState.memEq_of_nil rfl t18 _ a).trans (m18_16 a)
        have h27_19 : (t19.getReg .x27).toNat < 16384 := by
          have hev : t19.getReg .x27 = ((t16.getMem (ubOf (2 * i))) <<< 32) >>> 32 := by
            simp only [ht19, Result.toState_getReg, msOfLd.res, RegFile.get, E.eval, BinOp.eval, hsum18, sh_32, m18_16, BitVec.add_zero]
          rw [hev]; exact halvesOk_lo (m16.bkt (ubOf (2 * i)) hrbL.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hrbL.2.2.2.2.2.2.2.2.2.2.1).1
        have h24_19 : t19.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
          (r19 .x24 (by decide)).trans ((r18 .x24 (by decide)).trans ((r17 .x24 (by decide)).trans ((r16 .x24 (by decide)).trans ((r15 .x24 (by decide)).trans h24_14))))
        have h25_19 : t19.getReg .x25 = BitVec.ofNat 64 n1 :=
          (r19 .x25 (by decide)).trans ((r18 .x25 (by decide)).trans ((r17 .x25 (by decide)).trans ((r16 .x25 (by decide)).trans ((r15 .x25 (by decide)).trans h25_14))))
        have h26_19 : t19.getReg .x26 = BitVec.ofNat 64 0 :=
          (r19 .x26 (by decide)).trans ((r18 .x26 (by decide)).trans rfl)
        refine ms_offer_outer_safe _ t19 i n1 0 hi1 hi_lt (by omega) (Nat.zero_le _) rfl
          (e16.of_preserved (clob := [.x1, .x5, .x6, .x26, .x27, .x28])
            (fun r hr => (r19 r (not_mem_of_sub hr (by decide))).trans ((r18 r (not_mem_of_sub hr (by decide))).trans (r17 r (not_mem_of_sub hr (by decide)))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m16.of_mem_eq m19)
          ⟨(r19 .x8 (by decide)).trans ((r18 .x8 (by decide)).trans ((r17 .x8 (by decide)).trans hat16.1)),
           (r19 .x9 (by decide)).trans ((r18 .x9 (by decide)).trans ((r17 .x9 (by decide)).trans hat16.2))⟩
          h24_19 h25_19 h26_19 h27_19 ?_
        intro fuel20 t20 hfl20 p20 e20 m20 hat20 ⟨n2, np2, hn2, hnp2, h25_20, h26_20⟩ m20_st0 m20_st8
        refine ms_ub_phase_safe hi1 hi2 hn2 hnp2 p20 e20 m20 hat20 h25_20 h26_20 ?_
        intro fuel' t hfl' hpt et mt hatt m_st0 m_st8
        have h16_10 : ∀ a : Word, 0x110000 ≤ a.toNat → a.toNat < 0x118000 → t16.getMem a = t10.getMem a := fun a ha1 ha2 => by
          rw [m16_out a (by omega) (by omega), m15, m12_out a (by omega), m11]
        refine hcont fuel' t (by clear * - hfl3 hfl5 hfl9 hfl12 hfl16 hfl20 hfl'; omega) hpt et mt hatt ?_ ?_ ?_
        · rw [m_st8 i hi2, m20_st8 i hi2, m19, h16_10 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega), hm10, if_pos rfl, wof]; omega
        · intro j hj hnot
          have hne : j ≠ i := fun he => hnot (by subst he; exact inSub_refl hi2)
          have hnotL : ¬ InSub (2 * i) j := fun h => hnot (inSub_child_left h)
          have hnotR : ¬ InSub (2 * i + 1) j := fun h => hnot (inSub_child_right h)
          rw [m_st0 j hj, m20_st0 j hj hne, m19, h16_10 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega),
            hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m9_st0 j hj hne, m8, m5_st0 j hj hnotR, m4, m3_st0 j hj hnotL, m2]
        · intro j hj hnot
          have hne : j ≠ i := fun he => hnot (by subst he; exact inSub_refl hi2)
          have hnotL : ¬ InSub (2 * i) j := fun h => hnot (inSub_child_left h)
          have hnotR : ¬ InSub (2 * i + 1) j := fun h => hnot (inSub_child_right h)
          rw [m_st8 j hj, m20_st8 j hj, m19, h16_10 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega),
            hm10, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega),
            m9_st8 j hj hne, m8, m5_st8 j hj hnotR, m4, m3_st8 j hj hnotL, m2]

-- #### 3f. `ms_batch_start` (`MS 116 .. MS 313 -> ms_root_pair_safe`)
shrincs_block msGo1Jmp := symRun {} ((CODE_ms_search.drop 116).take 1) (MS 116) 5
shrincs_block msBtOne  := symRun {} ((CODE_ms_search.drop 117).take 1) (MS 117) 5

private theorem ms_batch_start_safe {s : MachineState} {fuel : Nat}
    (hpc : s.pc = MS 116) (e : MsEnv s) (m : MsSafeMem s)
    (hroom : ∀ j, 2 ≤ j → j < 824 → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) :
    SafeExec kgGuestImage fuel s := by
  have sJ := symRun_psteps_sound msGo1Jmp (CodeAt.sub codeAt_search 116 1 (by decide))
    (live_take (live_ms1 116 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
  refine SafeExec.of_psteps sJ ?_
  set t1 := msGo1Jmp.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t2, sG1, p2, h9_2, e2, m2, _, m2eq⟩ := go1_psteps
    (by simp only [ht1, Result.toState_pc, msGo1Jmp.res, E.eval]; decide)
    (e.of_regs (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _) (r1 _)) (m.of_mem_eq m1)
  refine SafeExec.of_psteps sG1 ?_
  have sOne := symRun_psteps_sound msBtOne (CodeAt.sub codeAt_search 117 1 (by decide))
    (live_take (live_ms1 117 1 (by decide) (by decide))) t2 p2 trivial (by decide +kernel)
  refine SafeExec.of_psteps sOne ?_
  set t3 := msBtOne.res.toState t2 with ht3
  have r3 : RegsPreserved [.x8] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans ((m2eq a).trans (m1 a))
  have sChk := symRun_psteps_sound msBtChk (CodeAt.sub codeAt_search 118 1 (by decide))
    (live_take (live_ms1 118 1 (by decide) (by decide))) t3 rfl trivial (by decide +kernel)
  refine SafeExec.of_psteps sChk ?_
  set t4 := msBtChk.res.toState t3 with ht4
  have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
  have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
  have p4 : t4.pc = MS 119 := by
    have h8_3 : t3.getReg .x8 = 1#64 := rfl
    have h20_3 : t3.getReg .x20 = 412#64 := (r3 .x20 (by decide)).trans e2.x20
    simp only [ht4, Result.toState_pc, msBtChk.res, E.eval, CmpOp.eval, h8_3, h20_3]; decide
  have sDesc := symRun_psteps_sound msBtDesc (CodeAt.sub codeAt_search 119 3 (by decide))
    (live_take (live_ms1 119 3 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
  refine SafeExec.of_psteps sDesc ?_
  set t5 := msBtDesc.res.toState t4 with ht5
  have r5 : RegsPreserved [.x8, .x9] t4 t5 := SymState.regsPreserved rfl t4 _
  have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
  have h8_4 : t4.getReg .x8 = 1#64 := (r4 .x8).trans rfl
  have h9_4 : t4.getReg .x9 = 0xfffd80#64 := (r4 .x9).trans ((r3 .x9 (by decide)).trans h9_2)
  have hat2 : AtNode 2 t5 := by
    refine ⟨?_, ?_⟩
    · simp only [ht5, Result.toState_getReg, msBtDesc.res, RegFile.get, E.eval, BinOp.eval, h8_4]; decide
    · simp only [ht5, Result.toState_getReg, msBtDesc.res, RegFile.get, E.eval, BinOp.eval, h9_4]; decide
  have hin2 : ∀ j, InSub 2 j → 2 ≤ j := by
    rintro j ⟨_, d, hd⟩; have := Nat.div_le_self j (2 ^ d); omega
  have hin3 : ∀ j, InSub 3 j → 2 ≤ j := by
    rintro j ⟨_, d, hd⟩; have := Nat.div_le_self j (2 ^ d); omega
  -- Run `ms_batch_subtree_safe` on node 2
  refine ms_batch_subtree_safe 824 2 (by decide) le_rfl (by decide) _ t5
    (by simp only [ht5, Result.toState_pc, msBtDesc.res, E.eval]; decide)
    (e2.of_preserved (clob := [.x8, .x9]) (fun r hr => (r5 r hr).trans ((r4 r).trans (r3 r (not_mem_of_sub hr (by decide)))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (m.of_mem_eq m5) hat2 (fun j hj => by rw [m5]; exact hroom j (hin2 j hj) hj.1) ?_
  intro fuel6 t6 hfl6 p6 e6 m6 hat6 _ m6_st0 _
  have sR0 := symRun_psteps_sound msBtRet0 (CodeAt.sub codeAt_search 304 3 (by decide))
    (live_take (live_ms1 304 3 (by decide) (by decide))) t6 p6 trivial (by decide +kernel)
  refine SafeExec.of_psteps sR0 ?_
  set t7 := msBtRet0.res.toState t6 with ht7
  have r7 : RegsPreserved [.x5, .x8] t6 t7 := SymState.regsPreserved rfl t6 _
  have m7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
  have p7 : t7.pc = MS 118 := by simp only [ht7, Result.toState_pc, msBtRet0.res, E.eval, BinOp.eval, CmpOp.eval, hat6.1]; decide
  have hat3 : AtNode 3 t7 := by
    refine ⟨?_, ?_⟩
    · simp only [ht7, Result.toState_getReg, msBtRet0.res, RegFile.get, E.eval, BinOp.eval, hat6.1]; decide
    · rw [r7 .x9 (by decide), hat6.2]; decide
  -- Run `ms_batch_subtree_safe` on node 3
  refine ms_batch_subtree_safe 824 3 (by decide) (by decide) (by decide) _ t7 p7
    (e6.of_preserved r7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (m6.of_mem_eq m7) hat3 (fun j hj => by
      have hnot2 : ¬ InSub (2 * 1) j := not_inSub_sib (i := 1) le_rfl hj
      rw [m7, m6_st0 j hj.1 hnot2, m5]; exact hroom j (hin3 j hj) hj.1) ?_
  intro fuel8 t8 hfl8 p8 e8 m8 hat8 _ _ _
  have sR0b := symRun_psteps_sound msBtRet0 (CodeAt.sub codeAt_search 304 3 (by decide))
    (live_take (live_ms1 304 3 (by decide) (by decide))) t8 p8 trivial (by decide +kernel)
  refine SafeExec.of_psteps sR0b ?_
  set t9 := msBtRet0.res.toState t8 with ht9
  have r9 : RegsPreserved [.x5, .x8] t8 t9 := SymState.regsPreserved rfl t8 _
  have m9 : ∀ a, t9.getMem a = t8.getMem a := SymState.memEq_of_nil rfl t8 _
  have p9 : t9.pc = MS 307 := by simp only [ht9, Result.toState_pc, msBtRet0.res, E.eval, BinOp.eval, CmpOp.eval, hat8.1]; decide
  have h8_9 : t9.getReg .x8 = 4#64 := by simp only [ht9, Result.toState_getReg, msBtRet0.res, RegFile.get, E.eval, BinOp.eval, hat8.1]; decide
  have h9_9 : t9.getReg .x9 = 0xfffdc0#64 := by rw [r9 .x9 (by decide), hat8.2]; decide
  have sR1 := symRun_psteps_sound msBtRet1 (CodeAt.sub codeAt_search 307 5 (by decide))
    (live_take (live_ms1 307 5 (by decide) (by decide))) t9 p9 trivial (by decide +kernel)
  refine SafeExec.of_psteps sR1 ?_
  set t10 := msBtRet1.res.toState t9 with ht10
  have r10 : RegsPreserved [.x5, .x8, .x9] t9 t10 := SymState.regsPreserved rfl t9 _
  have m10 : ∀ a, t10.getMem a = t8.getMem a := fun a => (SymState.memEq_of_nil rfl t9 _ a).trans (m9 a)
  have p10 : t10.pc = MS 312 := by simp only [ht10, Result.toState_pc, msBtRet1.res, E.eval, BinOp.eval, CmpOp.eval, h8_9]; decide
  have hat1_10 : AtNode 1 t10 := by
    refine ⟨?_, ?_⟩
    · simp only [ht10, Result.toState_getReg, msBtRet1.res, RegFile.get, E.eval, BinOp.eval, h8_9]; decide
    · simp only [ht10, Result.toState_getReg, msBtRet1.res, RegFile.get, E.eval, BinOp.eval, h9_9]; decide
  have sG3_0 := symRun_psteps_sound msBtGo3 (CodeAt.sub codeAt_search 312 1 (by decide))
    (live_take (live_ms1 312 1 (by decide) (by decide))) t10 p10 trivial (by decide +kernel)
  refine SafeExec.of_psteps sG3_0 ?_
  set t11 := msBtGo3.res.toState t10 with ht11
  have r11 : ∀ r, t11.getReg r = t10.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t10 _ r (by simp)
  have m11 : ∀ a, t11.getMem a = t8.getMem a := fun a => (SymState.memEq_of_nil rfl t10 _ a).trans (m10 a)
  obtain ⟨t12, sG3, p12, h6_12, e12, m12, r12, _⟩ := go3_psteps
    (by simp only [ht11, Result.toState_pc, msBtGo3.res, E.eval]; decide)
    (e8.of_preserved (clob := [.x5, .x8, .x9]) (fun r hr => (r11 r).trans ((r10 r hr).trans (r9 r (not_mem_of_sub hr (by decide)))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (m8.of_mem_eq m11) (((r11 .x9).trans hat1_10.2).trans (by decide))
  refine SafeExec.of_psteps sG3 ?_
  exact ms_root_pair_safe p12 e12 m12
    ⟨(r12 .x8 (by decide)).trans ((r11 .x8).trans hat1_10.1), (r12 .x9 (by decide)).trans ((r11 .x9).trans hat1_10.2)⟩
    (h6_12.trans row_bounds.1.2.2.1.symm)

-- #### 3g. `ms_win_check` (`MS 68 .. MS 82`)
shrincs_block msWcInit := symRun {} ((CODE_ms_search.drop 68).take 3) (MS 68) 6
shrincs_block msWcRow0 := symRun {} ((CODE_ms_search.drop 71).take 1) (MS 71) 5
shrincs_block msWcRow1 := symRun {} ((CODE_ms_search.drop 72).take 2) (MS 72) 5
shrincs_block msWcCall := symRun {} ((CODE_ms_search.drop 74).take 4) (MS 74) 8
shrincs_block msWcBr   := symRun {} ((CODE_ms_search.drop 78).take 1) (MS 78) 5
shrincs_block msWcStep := symRun {} ((CODE_ms_search.drop 79).take 3) (MS 79) 6

private theorem ms_win_check_loop_safe :
    ∀ fuel s i, 2 ≤ i → i < 824 → s.pc = MS 71 →
      MsEnv s → MsSafeMem s → ScanRowInv s i → HpOk s 2 →
      (∀ j, 2 ≤ j → j < 824 → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i hi1 hi2 hpc e m hrow hhp hroom
    cases fuel with
    | zero => trivial
    | succ f =>
      have hpb := part3_bounds.2.1 i hi1 hi2
      have sR0 := symRun_psteps_sound msWcRow0 (CodeAt.sub codeAt_search 71 1 (by decide))
        (live_take (live_ms1 71 1 (by decide) (by decide))) s hpc trivial (by decide +kernel)
      refine SafeExec.of_psteps sR0 ?_
      set t0 := msWcRow0.res.toState s with ht0
      have r0 : ∀ r, t0.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
      have m0 : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨t1, k1, sR1, p1, hat1, h27_1, r1, m1⟩ :
          ∃ t1 k1, PSteps kgGuestImage LivePC t0 k1 k1 t1 ∧ t1.pc = MS 74 ∧
            AtNode i t1 ∧ t1.getReg .x27 = BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) ∧
            RegsPreserved [.x9, .x27] s t1 ∧ (∀ a, t1.getMem a = s.getMem a) := by
        by_cases hpow : i = 2 ^ Nat.log2 i
        · have hinv := hrow.2; rw [if_pos hpow] at hinv
          have p0 : t0.pc = MS 72 := by
            simp only [ht0, Result.toState_pc, msWcRow0.res, E.eval, CmpOp.eval, hrow.1, hinv.1, bne_self_eq_false]; decide
          have s1 := symRun_psteps_sound msWcRow1 (CodeAt.sub codeAt_search 72 2 (by decide))
            (live_take (live_ms1 72 2 (by decide) (by decide))) t0 p0 trivial (by decide +kernel)
          set t1 := msWcRow1.res.toState t0 with ht1
          have r1' : RegsPreserved [.x9, .x27] t0 t1 := SymState.regsPreserved rfl t0 _
          refine ⟨t1, 2, s1, rfl, ⟨(r1' .x8 (by decide)).trans ((r0 .x8).trans hrow.1), ?_⟩, ?_,
            fun r hr => (r1' r hr).trans (r0 r), fun a => (SymState.memEq_of_nil rfl t0 _ a).trans (m0 a)⟩
          · simp only [ht1, Result.toState_getReg, msWcRow1.res, RegFile.get, E.eval, BinOp.eval, r0, hinv.2]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
          · simp only [ht1, Result.toState_getReg, msWcRow1.res, RegFile.get, E.eval, BinOp.eval, r0, hinv.1, sh_1]
            have h2i : 2 ^ (Nat.log2 i + 1) = 2 * i := by rw [Nat.pow_succ, ← hpow]; omega
            rw [h2i]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        · have hinv := hrow.2; rw [if_neg hpow] at hinv
          have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) := by
            intro he; have := congrArg BitVec.toNat he; simp only [wof] at this
            have hlt1 : 2 ^ (Nat.log2 i + 1) ≤ 1024 := by
              have : Nat.log2 i + 1 ≤ 10 := by omega
              exact le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
            have hlt2 : i < 2 ^ (Nat.log2 i + 1) := Nat.lt_log2_self
            omega
          have hb : (BitVec.ofNat 64 i != BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1))) = true := bne_iff_ne.mpr hne
          have p0 : t0.pc = MS 74 := by
            simp only [ht0, Result.toState_pc, msWcRow0.res, E.eval, CmpOp.eval, hrow.1, hinv.1, hb]; decide
          exact ⟨t0, 0, PSteps.refl t0, p0, ⟨(r0 .x8).trans hrow.1, (r0 .x9).trans hinv.2⟩, (r0 .x27).trans hinv.1, fun r _ => r0 r, m0⟩
      refine SafeExec.of_psteps sR1 ?_
      have h22_1 : t1.getReg .x22 = 0x110000#64 := (r1 .x22 (by decide)).trans e.x22
      have h32i : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
      have sCall := symRun_psteps_sound msWcCall (CodeAt.sub codeAt_search 74 4 (by decide))
        (live_take (live_ms1 74 4 (by decide) (by decide))) t1 p1
        (by simp only [Result.obligsSafe, msWcCall.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hat1.1, h22_1, sh_5, h32i, BitVec.add_zero]
            exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sCall ?_
      set t2 := msWcCall.res.toState t1 with ht2
      have r2 : RegsPreserved [.x1, .x5, .x25] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
      set n0 := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i))).toNat
      have hn0 : n0 < 15360 := m.st0 i hi2
      have h25_2 : t2.getReg .x25 = BitVec.ofNat 64 n0 := by
        simp only [ht2, Result.toState_getReg, msWcCall.res, RegFile.get, E.eval, BinOp.eval, hat1.1, h22_1, sh_5, h32i, BitVec.add_zero, m1]
        exact BitVec.eq_of_toNat_eq (by simp only [wof, n0]; omega)
      refine twins_safe hi1 hi2 hn0 (by simp only [ht2, Result.toState_pc, msWcCall.res, E.eval]; decide)
        (e.of_preserved (clob := [.x1, .x5, .x9, .x25, .x27])
          (fun r hr => (r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (m.of_mem_eq m2) ⟨(r2 .x8 (by decide)).trans hat1.1, (r2 .x9 (by decide)).trans hat1.2⟩ h25_2 ?_
      intro fuel3 t3 hfl3 p3 e3 m3 r3 m3_out
      have p3' : t3.pc = MS 78 := by
        have h1_2 : t2.getReg .x1 = MS 78 := by simp only [ht2, Result.toState_getReg, msWcCall.res, RegFile.get, E.eval]; decide
        rw [p3, h1_2]; decide
      have sBr := symRun_psteps_sound msWcBr (CodeAt.sub codeAt_search 78 1 (by decide))
        (live_take (live_ms1 78 1 (by decide) (by decide))) t3 p3' trivial (by decide +kernel)
      refine SafeExec.of_psteps sBr ?_
      set t4 := msWcBr.res.toState t3 with ht4
      have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
      have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
      have hroom4 : ∀ j, 2 ≤ j → j < 824 → (t4.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j := fun j hj1 hj2 => by
        rw [m4, m3_out _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)
          (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2]
        exact hroom j hj1 hj2
      have hhp4 : HpOk t4 2 := fun j hj1 hj2 => by
        rw [m4, m3_out _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)
          (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m2]
        exact hhp j hj1 hj2
      by_cases h17nz : t3.getReg .x17 ≠ 0#64
      · have hb : (t3.getReg .x17 != 0#64) = true := bne_iff_ne.mpr h17nz
        have p4 : t4.pc = MS 116 := by simp only [ht4, Result.toState_pc, msWcBr.res, E.eval, CmpOp.eval, hb]; decide
        exact ms_batch_start_safe p4 (e3.of_regs (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _)) (m3.of_mem_eq m4) hroom4
      · push Not at h17nz
        have p4 : t4.pc = MS 79 := by simp only [ht4, Result.toState_pc, msWcBr.res, E.eval, CmpOp.eval, h17nz]; decide
        have sSt := symRun_psteps_sound msWcStep (CodeAt.sub codeAt_search 79 3 (by decide))
          (live_take (live_ms1 79 3 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
        refine SafeExec.of_psteps sSt ?_
        set t5 := msWcStep.res.toState t4 with ht5
        have r5 : RegsPreserved [.x5, .x8] t4 t5 := SymState.regsPreserved rfl t4 _
        have m5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
        have h8_4 : t4.getReg .x8 = BitVec.ofNat 64 i := (r4 .x8).trans ((r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans hat1.1))
        have h9_4 : t4.getReg .x9 = 0xfffd80#64 + BitVec.ofNat 64 (64 * Nat.log2 i) :=
          (r4 .x9).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans hat1.2))
        have h27_4 : t4.getReg .x27 = BitVec.ofNat 64 (2 ^ (Nat.log2 i + 1)) :=
          (r4 .x27).trans ((r3 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans h27_1))
        have h20_4 : t4.getReg .x20 = 412#64 := (r4 .x20).trans e3.x20
        have hi1_eq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have h824_eq : (412#64 : Word) <<< 1 = BitVec.ofNat 64 824 := by decide
        have he5 : MsEnv t5 := (e3.of_regs (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _)).of_preserved
          r5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        by_cases hlt : i + 1 < 824
        · have hult : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 824) = true := by
            rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), decide_eq_true hlt]
          have p5 : t5.pc = MS 71 := by
            simp only [ht5, Result.toState_pc, msWcStep.res, E.eval, BinOp.eval, CmpOp.eval, h8_4, h20_4, sh_1, hi1_eq, h824_eq, hult]; decide
          have hrow5 : ScanRowInv t5 (i + 1) := by
            refine ⟨by simp only [ht5, Result.toState_getReg, msWcStep.res, RegFile.get, E.eval, BinOp.eval, h8_4, hi1_eq], ?_⟩
            have hstep := hpb.2.2 hlt
            rw [r5 .x27 (by decide), r5 .x9 (by decide), h27_4, h9_4]
            split_ifs with hp
            · rw [if_pos hp] at hstep; exact ⟨by rw [hstep.1], by rw [hstep.2]⟩
            · rw [if_neg hp] at hstep; exact ⟨by rw [hstep], by rw [hstep]⟩
          refine ih _ (by have h1 : msWcRow0.res.steps = 1 := rfl; clear * - h1 hfl3; omega) t5 (i + 1) (by omega) hlt p5
            he5 ((m3.of_mem_eq m4).of_mem_eq m5) hrow5
            (fun j hj1 hj2 => by rw [m5]; exact hhp4 j hj1 hj2)
            (fun j hj1 hj2 => by rw [m5]; exact hroom4 j hj1 hj2)
        · have hult : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 824) = false := by
            rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), decide_eq_false hlt]
          have p5 : t5.pc = MS 82 := by
            simp only [ht5, Result.toState_pc, msWcStep.res, E.eval, BinOp.eval, CmpOp.eval, h8_4, h20_4, sh_1, hi1_eq, h824_eq, hult]; decide
          exact ms_copy_out_safe p5 he5 ((m3.of_mem_eq m4).of_mem_eq m5) (fun j hj1 hj2 => by rw [m5]; exact hhp4 j hj1 hj2)

private theorem ms_win_check_safe {s : MachineState} {fuel : Nat}
    (hpc : s.pc = MS 68) (e : MsEnv s) (m : MsSafeMem s)
    (h9 : s.getReg .x9 = 0xfffd80#64)
    (hm88 : (s.getMem 0x50058#64).toNat < 16384)
    (h11 : (s.getReg .x11).toNat < 16384)
    (hroom : ∀ j, 2 ≤ j → j < 824 → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) :
    SafeExec kgGuestImage fuel s := by
  have sIn := symRun_psteps_sound msWcInit (CodeAt.sub codeAt_search 68 3 (by decide))
    (live_take (live_ms1 68 3 (by decide) (by decide))) s hpc
    (by simp only [Result.obligsSafe, msWcInit.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e.x19]; decide) (by decide +kernel)
  refine SafeExec.of_psteps sIn ?_
  set t1 := msWcInit.res.toState s with ht1
  have r1 : RegsPreserved [.x8, .x27] s t1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, t1.getMem a = if a = 0x50078#64 then s.getReg .x11 else s.getMem a := fun a => by
    simp only [ht1, Result.toState, SymState.toState_getMem, msWcInit.res, memEval, Addr.eval, E.eval, e.x19]; rfl
  have hmt1 : MsSafeMem t1 := m.of_scratch fun a ha => by rw [hm1, if_neg (by intro he; rw [he] at ha; simp at ha)]
  refine ms_win_check_loop_safe _ t1 2 le_rfl (by decide) rfl
    (e.of_preserved r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hmt1
    ⟨rfl, by rw [if_pos (by decide)]; exact ⟨rfl, (r1 .x9 (by decide)).trans (by rw [h9]; decide)⟩⟩
    (fun j hj1 hj2 => by
      have hj : j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl
      · rw [hm1, if_neg (by decide)]; exact hm88
      · rw [hm1, if_pos (by decide)]; exact h11)
    (fun j hj1 hj2 => by
      rw [hm1, if_neg (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega)]
      exact hroom j hj1 hj2)

-- #### 3h. `ms_lazy_loop` (`MS 42 .. MS 67`)
def LazyRoom (s : MachineState) (i : Nat) : Prop :=
  (∀ j, 2 ≤ j → j < 824 → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) ∧
  (∀ k, 2 ≤ i / 2 ^ k → (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * (i / 2 ^ k)))).toNat < roomOf (i / 2 ^ k))

shrincs_block msLzLoad   := symRun {} ((CODE_ms_search.drop 42).take 3) (MS 42) 6
shrincs_block msLzTipBr  := symRun {} ((CODE_ms_search.drop 45).take 1) (MS 45) 5
shrincs_block msLzF1     := symRun {} ((CODE_ms_search.drop 46).take 1) (MS 46) 5
shrincs_block msLzFull   := symRun {} ((CODE_ms_search.drop 47).take 1) (MS 47) 5
shrincs_block msLzTop    := symRun {} ((CODE_ms_search.drop 48).take 2) (MS 48) 5
shrincs_block msLzDown   := symRun {} ((CODE_ms_search.drop 50).take 6) (MS 50) 10
shrincs_block msLzPair   := symRun {} ((CODE_ms_search.drop 56).take 1) (MS 56) 5
shrincs_block msLzRootBr := symRun {} ((CODE_ms_search.drop 57).take 2) (MS 57) 5
shrincs_block msLzNext   := symRun {} ((CODE_ms_search.drop 59).take 1) (MS 59) 5
shrincs_block msLzJmpApp := symRun {} ((CODE_ms_search.drop 60).take 1) (MS 60) 5
shrincs_block msLzTipChk := symRun {} ((CODE_ms_search.drop 61).take 1) (MS 61) 5
shrincs_block msLzHtip   := symRun {} ((CODE_ms_search.drop 62).take 1) (MS 62) 5
shrincs_block msLzApp    := symRun {} ((CODE_ms_search.drop 63).take 1) (MS 63) 5
shrincs_block msLzRd     := symRun {} ((CODE_ms_search.drop 64).take 2) (MS 64) 5
shrincs_block msLzBack   := symRun {} ((CODE_ms_search.drop 66).take 1) (MS 66) 5
shrincs_block msLzGo0    := symRun {} ((CODE_ms_search.drop 67).take 1) (MS 67) 5

private theorem ms_lazy_loop_safe :
    ∀ fuel s i, 1 ≤ i → i < 412 → s.pc = MS 48 →
      MsEnv s → MsSafeMem s → AtNode i s →
      s.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) →
      (2 ≤ i → s.getReg .x25 = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i))) →
      LazyRoom s i →
      SafeExec kgGuestImage fuel s := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro s i hi1 hi2 hpc e m hat h24 h25 hlr
    cases fuel with
    | zero => trivial
    | succ f =>
      have hrbc := row_bounds.2.2.1 i hi1 hi2
      have hst24_eq : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 24#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 24) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have sTop := symRun_psteps_sound msLzTop (CodeAt.sub codeAt_search 48 2 (by decide))
        (live_take (live_ms1 48 2 (by decide) (by decide))) s hpc
        (by simp only [Result.obligsSafe, msLzTop.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24, hst24_eq]
            exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
      refine SafeExec.of_psteps sTop ?_
      set t1 := msLzTop.res.toState s with ht1
      have r1 : RegsPreserved [.x7] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      -- Shared `MS 63` helper: given `2 ≤ c < 824`, `n < roomOf c`, `LanesOk x12`, appends & reads back to `c / 2` at `MS 48`
      have h_app_read : ∀ (fuelA : Nat) (sA : MachineState) (c n : Nat),
          fuelA < f + 1 → 2 ≤ c → c < 824 → n < roomOf c → sA.pc = MS 63 →
          MsEnv sA → MsSafeMem sA → AtNode c sA →
          sA.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * c) →
          sA.getReg .x25 = BitVec.ofNat 64 n → LanesOk (sA.getReg .x12) →
          (∀ j, 2 ≤ j → j < 824 → (sA.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j))).toNat ≤ roomOf j) →
          (∀ k, 2 ≤ (c / 2) / 2 ^ k → (sA.getMem (0x110000#64 + BitVec.ofNat 64 (32 * ((c / 2) / 2 ^ k)))).toNat < roomOf ((c / 2) / 2 ^ k)) →
          SafeExec kgGuestImage fuelA sA := by
        intro fuelA sA c n hflA hc1 hc2 hn_lt pA eA mA hatA h24A h25A h12A hrmA hancA
        have hrb_c := row_bounds.2.1 c hc1 hc2
        have sAp0 := symRun_psteps_sound msLzApp (CodeAt.sub codeAt_search 63 1 (by decide))
          (live_take (live_ms1 63 1 (by decide) (by decide))) sA pA trivial (by decide +kernel)
        refine SafeExec.of_psteps sAp0 ?_
        set u1 := msLzApp.res.toState sA with hu1
        have ru1 : RegsPreserved [.x1] sA u1 := SymState.regsPreserved rfl sA _
        have mu1 : ∀ a, u1.getMem a = sA.getMem a := SymState.memEq_of_nil rfl sA _
        obtain ⟨u2, sAp, p2, h25_2, e2, m2, r2, m2_st0c, m2_st0, _, _⟩ := append_psteps hc1 hc2 (by omega)
          (by simp only [hu1, Result.toState_pc, msLzApp.res, E.eval]; decide)
          (eA.of_preserved ru1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (mA.of_mem_eq mu1) ⟨(ru1 .x8 (by decide)).trans hatA.1, (ru1 .x9 (by decide)).trans hatA.2⟩
          ((ru1 .x24 (by decide)).trans h24A) ((ru1 .x25 (by decide)).trans h25A) ((ru1 .x12 (by decide)).symm ▸ h12A)
        refine SafeExec.of_psteps sAp ?_
        have p2' : u2.pc = MS 64 := by
          have h1_1 : u1.getReg .x1 = MS 64 := by simp only [hu1, Result.toState_getReg, msLzApp.res, RegFile.get, E.eval]; decide
          rw [p2, h1_1]; decide
        have sRd0 := symRun_psteps_sound msLzRd (CodeAt.sub codeAt_search 64 2 (by decide))
          (live_take (live_ms1 64 2 (by decide) (by decide))) u2 p2' trivial (by decide +kernel)
        refine SafeExec.of_psteps sRd0 ?_
        set u3 := msLzRd.res.toState u2 with hu3
        have ru3 : RegsPreserved [.x1, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
        have mu3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
        have h10_3 : u3.getReg .x10 = BitVec.ofNat 64 n := by
          simp only [hu3, Result.toState_getReg, msLzRd.res, RegFile.get, E.eval, BinOp.eval, h25_2]
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        obtain ⟨u4, k4, _, hk4, sRd, p4, hat4, h24_4, h25_4, _, e4, m4, m4_st0, _⟩ := read_psteps (i := c) (idx := n)
          hc1 hc2 (by omega) (by simp only [hu3, Result.toState_pc, msLzRd.res, E.eval]; decide)
          (e2.of_preserved ru3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (m2.of_mem_eq mu3)
          ⟨(ru3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((ru1 .x8 (by decide)).trans hatA.1)),
           (ru3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((ru1 .x9 (by decide)).trans hatA.2))⟩ h10_3
        refine SafeExec.of_psteps sRd ?_
        have p4' : u4.pc = MS 66 := by
          have h1_3 : u3.getReg .x1 = MS 66 := by simp only [hu3, Result.toState_getReg, msLzRd.res, RegFile.get, E.eval]; decide
          rw [p4, h1_3]; decide
        have sBk := symRun_psteps_sound msLzBack (CodeAt.sub codeAt_search 66 1 (by decide))
          (live_take (live_ms1 66 1 (by decide) (by decide))) u4 p4' trivial (by decide +kernel)
        refine SafeExec.of_psteps sBk ?_
        set u5 := msLzBack.res.toState u4 with hu5
        have ru5 : ∀ r, u5.getReg r = u4.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u4 _ r (by simp)
        have mu5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
        have hst0_u5 : ∀ j < 824, u5.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) =
            if j = c then BitVec.ofNat 64 (n + 1) else sA.getMem (0x110000#64 + BitVec.ofNat 64 (32 * j)) := fun j hj => by
          rw [mu5, m4_st0 j hj, mu3]
          split_ifs with hjc
          · subst hjc; exact m2_st0c
          · rw [m2_st0 j hj hjc, mu1]
        refine ih _ (by have h1 : msLzApp.res.steps = 1 := rfl; clear * - h1 hflA; omega) u5 (c / 2) (by omega) (by omega)
          (by simp only [hu5, Result.toState_pc, msLzBack.res, E.eval]; decide)
          (e4.of_regs (ru5 _) (ru5 _) (ru5 _) (ru5 _) (ru5 _) (ru5 _) (ru5 _)) (m4.of_mem_eq mu5)
          ⟨(ru5 .x8).trans hat4.1, (ru5 .x9).trans hat4.2⟩ ((ru5 .x24).trans h24_4)
          (fun _ => by rw [ru5 .x25, h25_4, mu5, m4_st0 (c / 2) (by omega)]) ?_
        refine ⟨fun j hj1 hj2 => ?_, fun k hk => ?_⟩
        · rw [hst0_u5 j hj2]; split_ifs with hjc
          · subst hjc; simp only [wof]; omega
          · exact hrmA j hj1 hj2
        · have hle_k : (c / 2) / 2 ^ k ≤ c / 2 := Nat.div_le_self _ _
          have hne_c : (c / 2) / 2 ^ k ≠ c := by omega
          rw [hst0_u5 _ (by omega), if_neg hne_c]; exact hancA k hk
      by_cases hnz : s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 24)) ≠ 0#64
      · -- Ready pair at node `i` (`MS 56 ..`)
        have hb : (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 24)) != 0#64) = true := bne_iff_ne.mpr hnz
        have p1 : t1.pc = MS 56 := by simp only [ht1, Result.toState_pc, msLzTop.res, E.eval, BinOp.eval, CmpOp.eval, h24, hst24_eq, hb]; decide
        have sPa0 := symRun_psteps_sound msLzPair (CodeAt.sub codeAt_search 56 1 (by decide))
          (live_take (live_ms1 56 1 (by decide) (by decide))) t1 p1 trivial (by decide +kernel)
        refine SafeExec.of_psteps sPa0 ?_
        set t2 := msLzPair.res.toState t1 with ht2
        have r2 : RegsPreserved [.x1] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        obtain ⟨t3, k3, _, sPa, p3, h10_3, h11_3, r3, m3⟩ := pair_psteps (by omega)
          (by simp only [ht2, Result.toState_pc, msLzPair.res, E.eval]; decide) (m.of_mem_eq m2)
          ((r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)) (by rw [m2]; exact hnz)
        refine SafeExec.of_psteps sPa ?_
        have p3' : t3.pc = MS 57 := by
          have h1_2 : t2.getReg .x1 = MS 57 := by simp only [ht2, Result.toState_getReg, msLzPair.res, RegFile.get, E.eval]; decide
          rw [p3, h1_2]; decide
        have sRb := symRun_psteps_sound msLzRootBr (CodeAt.sub codeAt_search 57 2 (by decide))
          (live_take (live_ms1 57 2 (by decide) (by decide))) t3 p3' trivial (by decide +kernel)
        refine SafeExec.of_psteps sRb ?_
        set t4 := msLzRootBr.res.toState t3 with ht4
        have r4 : RegsPreserved [.x6] t3 t4 := SymState.regsPreserved rfl t3 _
        have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans ((m3 a).trans (m2 a))
        have h8_3 : t3.getReg .x8 = BitVec.ofNat 64 i := (r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans hat.1))
        have he4 : MsEnv t4 :=
          e.of_preserved (clob := [.x1, .x5, .x6, .x7, .x10, .x11])
            (fun r hr => (r4 r (not_mem_of_sub hr (by decide))).trans ((r3 r (not_mem_of_sub hr (by decide))).trans
              ((r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hat4 : AtNode i t4 :=
          ⟨(r4 .x8 (by decide)).trans h8_3,
           (r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans ((r2 .x9 (by decide)).trans ((r1 .x9 (by decide)).trans hat.2)))⟩
        by_cases hi_one : i = 1
        · subst hi_one
          have p4 : t4.pc = MS 67 := by simp only [ht4, Result.toState_pc, msLzRootBr.res, E.eval, CmpOp.eval, h8_3]; decide
          have sG0 := symRun_psteps_sound msLzGo0 (CodeAt.sub codeAt_search 67 1 (by decide))
            (live_take (live_ms1 67 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
          refine SafeExec.of_psteps sG0 ?_
          set t5 := msLzGo0.res.toState t4 with ht5
          have r5 : ∀ r, t5.getReg r = t4.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t4 _ r (by simp)
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          obtain ⟨t6, sGo0, p6, e6, m6, r6, hm88_6, hm6_ne⟩ := go0_psteps
            (by simp only [ht5, Result.toState_pc, msLzGo0.res, E.eval]; decide)
            (he4.of_regs (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _)) (m.of_mem_eq m5) (((r5 .x9).trans hat4.2).trans (by decide))
          refine SafeExec.of_psteps sGo0 ?_
          exact ms_win_check_safe p6 e6 m6 (((r6 .x9 (by decide)).trans ((r5 .x9).trans hat4.2)).trans (by decide))
            (by rw [hm88_6, r5 .x10, r4 .x10 (by decide)]; exact h10_3)
            (by rw [r6 .x11 (by decide), r5 .x11, r4 .x11 (by decide)]; exact h11_3)
            (fun j hj1 hj2 => by
              rw [hm6_ne _ (by intro he; have := congrArg BitVec.toNat he; simp only [wadd, wof] at this; omega), m5]
              exact hlr.1 j hj1 hj2)
        · have hi_ge2 : 2 ≤ i := by omega
          have hne1 : (BitVec.ofNat 64 i == 1#64) = false :=
            beq_false_of_ne (by intro he; have := congrArg BitVec.toNat he; simp only [wof] at this; omega)
          have p4 : t4.pc = MS 59 := by simp only [ht4, Result.toState_pc, msLzRootBr.res, E.eval, CmpOp.eval, h8_3, hne1]; decide
          have sNx0 := symRun_psteps_sound msLzNext (CodeAt.sub codeAt_search 59 1 (by decide))
            (live_take (live_ms1 59 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
          refine SafeExec.of_psteps sNx0 ?_
          set t5 := msLzNext.res.toState t4 with ht5
          have r5 : RegsPreserved [.x1] t4 t5 := SymState.regsPreserved rfl t4 _
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          set a10 := (t3.getReg .x10).toNat
          set b11 := (t3.getReg .x11).toNat
          have h24_5 : t5.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) :=
            (r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans ((r3 .x24 (by decide)).trans ((r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24))))
          refine next_pair_safe hi_ge2 hi2 h10_3 h11_3 (by simp only [ht5, Result.toState_pc, msLzNext.res, E.eval]; decide)
            (he4.of_preserved r5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m.of_mem_eq m5) ⟨(r5 .x8 (by decide)).trans hat4.1, (r5 .x9 (by decide)).trans hat4.2⟩
            (by rw [r5 .x10 (by decide), r4 .x10 (by decide)]; exact BitVec.eq_of_toNat_eq (by simp only [wof, a10]; omega))
            (by rw [r5 .x11 (by decide), r4 .x11 (by decide)]; exact BitVec.eq_of_toNat_eq (by simp only [wof, b11]; omega)) h24_5 ?_
          intro fuel6 t6 hfl6 p6 x12_6 e6 m6 r6 m6_st0 _
          have p6' : t6.pc = MS 60 := by
            have h1_5 : t5.getReg .x1 = MS 60 := by simp only [ht5, Result.toState_getReg, msLzNext.res, RegFile.get, E.eval]; decide
            rw [p6, h1_5]; decide
          have sJA := symRun_psteps_sound msLzJmpApp (CodeAt.sub codeAt_search 60 1 (by decide))
            (live_take (live_ms1 60 1 (by decide) (by decide))) t6 p6' trivial (by decide +kernel)
          refine SafeExec.of_psteps sJA ?_
          set t7 := msLzJmpApp.res.toState t6 with ht7
          have r7 : ∀ r, t7.getReg r = t6.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t6 _ r (by simp)
          have m7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
          set n0 := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i))).toNat
          have hn0_lt : n0 < roomOf i := by simpa using hlr.2 0 (by simpa using hi_ge2)
          have h25_7 : t7.getReg .x25 = BitVec.ofNat 64 n0 := by
            rw [r7 .x25, r6 .x25 (by decide), r5 .x25 (by decide), r4 .x25 (by decide), r3 .x25 (by decide), r2 .x25 (by decide), r1 .x25 (by decide), h25 hi_ge2]
            exact BitVec.eq_of_toNat_eq (by simp only [wof, n0]; omega)
          refine h_app_read _ t7 i n0 (by have h1 : msLzTop.res.steps = 2 := rfl; clear * - h1 hfl6; omega) hi_ge2 (by omega) hn0_lt
            (by simp only [ht7, Result.toState_pc, msLzJmpApp.res, E.eval]; decide)
            (e6.of_regs (r7 _) (r7 _) (r7 _) (r7 _) (r7 _) (r7 _) (r7 _)) (m6.of_mem_eq m7)
            ⟨(r7 .x8).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1)),
             (r7 .x9).trans ((r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2))⟩
            ((r7 .x24).trans ((r6 .x24 (by decide)).trans h24_5)) h25_7 (by rw [r7 .x12]; exact x12_6)
            (fun j hj1 hj2 => by rw [m7, m6_st0 j hj2, m5]; exact hlr.1 j hj1 hj2)
            (fun k hk => by
              have hdiv : (i / 2) / 2 ^ k = i / 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
              rw [m7, m6_st0 _ (by have := Nat.div_le_self (i / 2) (2 ^ k); omega), m5, hdiv]
              exact hlr.2 (k + 1) (hdiv ▸ hk))
      · -- Descend to child `c = 2 * i + cbit` (`MS 50 .. MS 55 -> MS 42`)
        push Not at hnz
        have p1 : t1.pc = MS 50 := by simp only [ht1, Result.toState_pc, msLzTop.res, E.eval, BinOp.eval, CmpOp.eval, h24, hst24_eq, hnz]; decide
        have h24_1 : t1.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * i) := (r1 .x24 (by decide)).trans h24
        have hst8_eq : (0x110000#64 + BitVec.ofNat 64 (32 * i)) + 8#64 = 0x110000#64 + BitVec.ofNat 64 (32 * i + 8) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have sDn := symRun_psteps_sound msLzDown (CodeAt.sub codeAt_search 50 6 (by decide))
          (live_take (live_ms1 50 6 (by decide) (by decide))) t1 p1
          (by simp only [Result.obligsSafe, msLzDown.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h24_1, hst8_eq]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sDn ?_
        set t2 := msLzDown.res.toState t1 with ht2
        have r2 : RegsPreserved [.x5, .x8, .x9] t1 t2 := SymState.regsPreserved rfl t1 _
        have m2 : ∀ a, t2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
        set cbit : Nat := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 8)) &&& 1#64).toNat
        have hcbit_le : cbit ≤ 1 := bv_and_le_right _ 1#64
        have hcbit_eq : s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * i + 8)) &&& 1#64 = BitVec.ofNat 64 cbit :=
          BitVec.eq_of_toNat_eq (by simp only [wof, cbit]; omega)
        set c := 2 * i + cbit
        have hc1 : 2 ≤ c := by omega
        have hc2 : c < 824 := by omega
        have hcdiv : c / 2 = i := by omega
        have hclog : Nat.log2 c = Nat.log2 i + 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcbit_le with h0 | h1
          · show Nat.log2 (2 * i + cbit) = _; rw [h0, Nat.add_zero]; exact hrbc.2.1
          · show Nat.log2 (2 * i + cbit) = _; rw [h1]; exact hrbc.2.2.1
        have hatC : AtNode c t2 := by
          refine ⟨?_, ?_⟩
          · simp only [ht2, Result.toState_getReg, msLzDown.res, RegFile.get, E.eval, BinOp.eval, r1 .x8 (by decide), hat.1, h24_1, hst8_eq, m1, hcbit_eq, sh_1]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq, c]; omega
          · simp only [ht2, Result.toState_getReg, msLzDown.res, RegFile.get, E.eval, BinOp.eval, r1 .x9 (by decide), hat.2, hclog]
            apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        have he2 : MsEnv t2 :=
          e.of_preserved (clob := [.x5, .x7, .x8, .x9]) (fun r hr => (r2 r (not_mem_of_sub hr (by decide))).trans (r1 r (not_mem_of_sub hr (by decide))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h32c : BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]; omega
        have sLd := symRun_psteps_sound msLzLoad (CodeAt.sub codeAt_search 42 3 (by decide))
          (live_take (live_ms1 42 3 (by decide) (by decide))) t2 (by simp only [ht2, Result.toState_pc, msLzDown.res, E.eval]; decide)
          (by simp only [Result.obligsSafe, msLzLoad.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hatC.1, he2.x22, sh_5, h32c, BitVec.add_zero]
              exact align8_safe (by simp only [wadd, wof]; omega) (by simp only [wadd, wof, MEMORY_BYTES]; omega) (Or.inl (by simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
        refine SafeExec.of_psteps sLd ?_
        set t3 := msLzLoad.res.toState t2 with ht3
        have r3 : RegsPreserved [.x5, .x24, .x25] t2 t3 := SymState.regsPreserved rfl t2 _
        have m3 : ∀ a, t3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m2 a)
        have h24_3 : t3.getReg .x24 = 0x110000#64 + BitVec.ofNat 64 (32 * c) := by
          simp only [ht3, Result.toState_getReg, msLzLoad.res, RegFile.get, E.eval, BinOp.eval, hatC.1, he2.x22, sh_5, h32c]
        set nc := (s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * c))).toNat
        have hnc_le : nc ≤ roomOf c := hlr.1 c hc1 hc2
        have hrb_c := row_bounds.2.1 c hc1 hc2
        have h25_3 : t3.getReg .x25 = BitVec.ofNat 64 nc := by
          simp only [ht3, Result.toState_getReg, msLzLoad.res, RegFile.get, E.eval, BinOp.eval, hatC.1, he2.x22, sh_5, h32c, BitVec.add_zero, m2]
          exact BitVec.eq_of_toNat_eq (by simp only [wof, nc]; omega)
        have h25_3m : t3.getReg .x25 = s.getMem (0x110000#64 + BitVec.ofNat 64 (32 * c)) := by
          rw [h25_3]; exact BitVec.eq_of_toNat_eq (by simp only [wof, nc]; omega)
        have sTB := symRun_psteps_sound msLzTipBr (CodeAt.sub codeAt_search 45 1 (by decide))
          (live_take (live_ms1 45 1 (by decide) (by decide))) t3 rfl trivial (by decide +kernel)
        refine SafeExec.of_psteps sTB ?_
        set t4 := msLzTipBr.res.toState t3 with ht4
        have r4 : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
        have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
        have he4 : MsEnv t4 := (he2.of_preserved r3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regs
          (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _) (r4 _)
        have hat4 : AtNode c t4 := ⟨(r4 .x8).trans ((r3 .x8 (by decide)).trans hatC.1), (r4 .x9).trans ((r3 .x9 (by decide)).trans hatC.2)⟩
        have h8_3 : t3.getReg .x8 = BitVec.ofNat 64 c := (r3 .x8 (by decide)).trans hatC.1
        have h20_3 : t3.getReg .x20 = 412#64 := (r3 .x20 (by decide)).trans he2.x20
        by_cases hctip : 412 ≤ c
        · -- Child `c` is a tip (`412 ≤ c < 824`, `MS 61 ..`)
          have hult : (BitVec.ofNat 64 c).ult 412#64 = false := by
            rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
          have p4 : t4.pc = MS 61 := by simp only [ht4, Result.toState_pc, msLzTipBr.res, E.eval, CmpOp.eval, h8_3, h20_3, hult]; decide
          have sTC := symRun_psteps_sound msLzTipChk (CodeAt.sub codeAt_search 61 1 (by decide))
            (live_take (live_ms1 61 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
          refine SafeExec.of_psteps sTC ?_
          set t5 := msLzTipChk.res.toState t4 with ht5
          have r5 : ∀ r, t5.getReg r = t4.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t4 _ r (by simp)
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          have h25_4 : t4.getReg .x25 = BitVec.ofNat 64 nc := (r4 .x25).trans h25_3
          by_cases hnc5 : 5 ≤ nc
          · have hult5 : (BitVec.ofNat 64 nc).ult 5#64 = false := by
              rw [BitVec.ult, wof, show (5#64 : Word).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
            have p5 : t5.pc = MS 116 := by simp only [ht5, Result.toState_pc, msLzTipChk.res, E.eval, CmpOp.eval, h25_4, he4.x21, hult5]; decide
            exact ms_batch_start_safe p5 (he4.of_regs (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _)) (m.of_mem_eq m5)
              (fun j hj1 hj2 => by rw [m5]; exact hlr.1 j hj1 hj2)
          · have hult5 : (BitVec.ofNat 64 nc).ult 5#64 = true := by
              rw [BitVec.ult, wof, show (5#64 : Word).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]
            have p5 : t5.pc = MS 62 := by simp only [ht5, Result.toState_pc, msLzTipChk.res, E.eval, CmpOp.eval, h25_4, he4.x21, hult5]; decide
            have sHt := symRun_psteps_sound msLzHtip (CodeAt.sub codeAt_search 62 1 (by decide))
              (live_take (live_ms1 62 1 (by decide) (by decide))) t5 p5 trivial (by decide +kernel)
            refine SafeExec.of_psteps sHt ?_
            set t6 := msLzHtip.res.toState t5 with ht6
            have r6 : RegsPreserved [.x1] t5 t6 := SymState.regsPreserved rfl t5 _
            have m6 : ∀ a, t6.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t5 _ a).trans (m5 a)
            have hat6 : AtNode c t6 := ⟨(r6 .x8 (by decide)).trans ((r5 .x8).trans hat4.1), (r6 .x9 (by decide)).trans ((r5 .x9).trans hat4.2)⟩
            refine htip_safe hctip hc2 (by simp only [ht6, Result.toState_pc, msLzHtip.res, E.eval]; decide)
              ((he4.of_regs (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _) (r5 _)).of_preserved r6
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (m.of_mem_eq m6) hat6 ?_
            intro fuel7 t7 hfl7 p7 x12_7 e7 m7 r7 m7_out
            have p7' : t7.pc = MS 63 := by
              have h1_6 : t6.getReg .x1 = MS 63 := by simp only [ht6, Result.toState_getReg, msLzHtip.res, RegFile.get, E.eval]; decide
              rw [p7, h1_6]; decide
            have hr5 := part3_bounds.1 c hctip hc2
            refine h_app_read _ t7 c nc (by have h1 : msLzTop.res.steps = 2 := rfl; clear * - h1 hfl7; omega) hc1 hc2 (by omega) p7' e7 m7
              ⟨(r7 .x8 (by decide)).trans hat6.1, (r7 .x9 (by decide)).trans hat6.2⟩
              ((r7 .x24 (by decide)).trans ((r6 .x24 (by decide)).trans ((r5 .x24).trans ((r4 .x24).trans h24_3))))
              ((r7 .x25 (by decide)).trans ((r6 .x25 (by decide)).trans ((r5 .x25).trans h25_4)))
              (x12_7 ▸ lanesOk_zero)
              (fun j hj1 hj2 => by rw [m7_out _ (by simp only [wadd, wof]; omega), m6]; exact hlr.1 j hj1 hj2)
              (fun k hk => by have hle : c / 2 / 2 ^ k ≤ c / 2 := Nat.div_le_self _ _; rw [m7_out _ (by simp only [wadd, wof]; omega), m6, hcdiv]; exact hlr.2 k (hcdiv ▸ hk))
        · -- Child `c` is internal (`2 ≤ c < 412`, `MS 46 .. MS 47 -> MS 48 or MS 116`)
          have hc_lt : c < 412 := by omega
          have hult : (BitVec.ofNat 64 c).ult 412#64 = true := by
            rw [BitVec.ult, wof, show (412#64 : Word).toNat = 412 from rfl, Nat.mod_eq_of_lt (by omega), decide_eq_true hc_lt]
          have p4 : t4.pc = MS 46 := by simp only [ht4, Result.toState_pc, msLzTipBr.res, E.eval, CmpOp.eval, h8_3, h20_3, hult]; decide
          have sF1_0 := symRun_psteps_sound msLzF1 (CodeAt.sub codeAt_search 46 1 (by decide))
            (live_take (live_ms1 46 1 (by decide) (by decide))) t4 p4 trivial (by decide +kernel)
          refine SafeExec.of_psteps sF1_0 ?_
          set t5 := msLzF1.res.toState t4 with ht5
          have r5 : RegsPreserved [.x1] t4 t5 := SymState.regsPreserved rfl t4 _
          have m5 : ∀ a, t5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)
          obtain ⟨t6, k6, hk6, sF1, p6, h6_6, r6, m6⟩ := fix1_psteps hc1 hc2
            (by simp only [ht5, Result.toState_pc, msLzF1.res, E.eval]; decide)
            (he4.of_preserved r5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (m.of_mem_eq m5) ⟨(r5 .x8 (by decide)).trans hat4.1, (r5 .x9 (by decide)).trans hat4.2⟩
          refine SafeExec.of_psteps sF1 ?_
          have p6' : t6.pc = MS 47 := by
            have h1_5 : t5.getReg .x1 = MS 47 := by simp only [ht5, Result.toState_getReg, msLzF1.res, RegFile.get, E.eval]; decide
            rw [p6, h1_5]; decide
          have sFl := symRun_psteps_sound msLzFull (CodeAt.sub codeAt_search 47 1 (by decide))
            (live_take (live_ms1 47 1 (by decide) (by decide))) t6 p6' trivial (by decide +kernel)
          refine SafeExec.of_psteps sFl ?_
          set t7 := msLzFull.res.toState t6 with ht7
          have r7 : ∀ r, t7.getReg r = t6.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t6 _ r (by simp)
          have m7 : ∀ a, t7.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans ((m6 a).trans (m5 a))
          have h25_6 : t6.getReg .x25 = BitVec.ofNat 64 nc := (r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans ((r4 .x25).trans h25_3))
          have he7 : MsEnv t7 :=
            he4.of_preserved (clob := [.x1, .x6]) (fun r hr => (r7 r).trans ((r6 r (not_mem_of_sub hr (by decide))).trans (r5 r (not_mem_of_sub hr (by decide)))))
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          by_cases hfull : nc ≥ roomOf c
          · have hult_r : (BitVec.ofNat 64 nc).ult (BitVec.ofNat 64 (roomOf c)) = false := by
              rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
            have p7 : t7.pc = MS 116 := by simp only [ht7, Result.toState_pc, msLzFull.res, E.eval, CmpOp.eval, h25_6, h6_6, hult_r]; decide
            exact ms_batch_start_safe p7 he7 (m.of_mem_eq m7) (fun j hj1 hj2 => by rw [m7]; exact hlr.1 j hj1 hj2)
          · have hnc_lt : nc < roomOf c := by omega
            have hult_r : (BitVec.ofNat 64 nc).ult (BitVec.ofNat 64 (roomOf c)) = true := by
              rw [BitVec.ult, wof, wof, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true hnc_lt]
            have p7 : t7.pc = MS 48 := by simp only [ht7, Result.toState_pc, msLzFull.res, E.eval, CmpOp.eval, h25_6, h6_6, hult_r]; decide
            refine ih _ (by have h1 : msLzTop.res.steps = 2 := rfl; clear * - h1 hk6; omega) t7 c (by omega) hc_lt p7 he7 (m.of_mem_eq m7)
              ⟨(r7 .x8).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans hat4.1)),
               (r7 .x9).trans ((r6 .x9 (by decide)).trans ((r5 .x9 (by decide)).trans hat4.2))⟩
              ((r7 .x24).trans ((r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans ((r4 .x24).trans h24_3))))
              (fun _ => by rw [r7 .x25, r6 .x25 (by decide), r5 .x25 (by decide), r4 .x25, h25_3m, m7]) ?_
            refine ⟨fun j hj1 hj2 => by rw [m7]; exact hlr.1 j hj1 hj2, fun k hk => ?_⟩
            rw [m7]
            cases k with
            | zero => simpa using hnc_lt
            | succ k' =>
              have hdiv : c / 2 ^ (k' + 1) = i / 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hcdiv]
              rw [hdiv] at hk ⊢; exact hlr.2 k' hk

/-! ### Part 4: Full Guest `SafeExec` & Final Certified `emu_keygen_ok` -/

/-- Complete `SafeExec` proof for `kgGuestImage` starting from `natKgInit sk`. -/
theorem guest_all_safeExec (sk : SecretKey) :
    SafeExec kgGuestImage (KG_STEPS_G + 1) (natKgInit sk) := by
  obtain ⟨u0, _, _, _, _, s0, p0, u0_2, u0_3, hseed0, htab0, hz0⟩ := KgDecG.guest_start sk
  refine SafeExec.of_psteps s0 ?_
  have s1 := symRun_psteps_sound shCallHtSym_g (CodeAt.sub codeAt_g_start_head 1 1 (by decide))
    (live_take (live_sh_sub 1 1 (by decide))) u0 (p0.trans (by decide)) trivial (by decide +kernel)
  refine SafeExec.of_psteps s1 ?_
  set u1 := shCallHtSym_g.res.toState u0 with hu1
  have r1 : RegsPreserved [.x1] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  refine (kg_htTree_live (skSeedOf sk) u1 rfl
    ((r1 .x2 (by decide)).trans u0_2) ((r1 .x3 (by decide)).trans u0_3)
    ⟨(m1 _).trans hseed0.1, (m1 _).trans hseed0.2⟩
    ((m1 _).trans (hz0 0x1740 (by decide) (by decide) rfl))
    ((m1 _).trans (hz0 0x1748 (by decide) (by decide) rfl))).safeExec _ ?_
  rintro u2 lv c2 ⟨p2, u2_1, u2_2, _, hends2, m2, _⟩ _
  have htab2 : MsTabAt u2 0xfffd80#64 3 := fun k hk => by
    have hk' : k < 80 := hk
    exact (m2 _ (by simp only [kgHtScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, wadd, wof, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]; omega)).trans ((m1 _).trans (htab0 k hk))
  have hz2 : ∀ a, 0x110000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u2.getMem (BitVec.ofNat 64 a) = 0#64 := fun a h1 h2 h8 =>
    (m2 _ (by simp only [kgHtScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, wof]; omega)).trans ((m1 _).trans (hz0 a (by omega) h2 h8))
  obtain ⟨s1, h1_st, h1_pc, _, E1, a8, a9, a24, hgm0, hgm104, _, _, m12⟩ :=
    kg_ms_enter_live lv.1 u2 p2 u2_1 u2_2 htab2 hends2 hz2
  refine SafeExec.of_psteps h1_st ?_
  have hz_s1 : ∀ a : Word, 0x110000 ≤ a.toNat → a.toNat < 0xdd3000 → a.toNat % 8 = 0 → s1.getMem a = 0#64 := fun a h1 h2 h8 => by
    have heq : a = BitVec.ofNat 64 a.toNat := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    rw [m12 a (by simp only [List.forall_mem_singleton]; omega), heq]
    exact hz2 a.toNat h1 h2 h8
  have htab_s1 : MsTabAt s1 0xfffd80#64 3 := fun k hk => by
    have hk' : k < 80 := hk
    exact (m12 _ (by simp only [List.forall_mem_singleton, wadd, wof, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]; omega)).trans (htab2 k hk)
  have hm_s1 : MsSafeMem s1 :=
    ⟨htab_s1, hgm0, hgm104,
      fun j hj => by rw [hz_s1 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)]; decide,
      fun j hj => by rw [hz_s1 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)]; decide,
      fun j hj => by rw [hz_s1 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)]; decide,
      fun a h1 h2 h8 => by rw [hz_s1 a (by omega) (by omega) h8]; decide,
      fun a h1 h2 h8 => by rw [hz_s1 a (by omega) (by omega) h8]; decide,
      fun a h1 h2 h24 => by rw [hz_s1 a (by omega) (by omega) (by omega)]; exact lanesOk_zero,
      fun a h1 h2 h8 => by rw [hz_s1 a (by omega) (by omega) h8]; exact bktWordOk_zero⟩
  have he_s1 : MsEnv s1 := ⟨E1.sp, E1.s2, E1.s3, E1.s4, E1.s5, E1.s6, E1.s7⟩
  have hlr_s1 : LazyRoom s1 1 :=
    ⟨fun j _ hj2 => by rw [hz_s1 _ (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega)]; simp,
     fun k hk => by have := Nat.div_le_self 1 (2 ^ k); omega⟩
  exact ms_lazy_loop_safe _ s1 1 le_rfl (by decide) h1_pc he_s1 hm_s1
    ⟨a8, a9.trans (by decide)⟩ (a24.trans (by decide)) (fun h => by omega) hlr_s1

end ShrincsGolfCandidate.S2769.Machine.MsSafe

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem emu_keygen_cycles_lt :
    30 * (KgSafe.KG_STEPS_G + 1) + ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + (htShape 3).hard + 3) + 26 + 2500000 < CYCLE_LIMIT := by
  decide +kernel

/-- Certified correctness, compression fidelity, hash-call fidelity, and cycle bound (`< 2^36`)
for the `2,956 B` compressed Keygen VM image (`KgVm.emuKeygenImage`). -/
theorem emu_keygen_ok :
    ∀ {img : Program → Image}, img .keygen = KgVm.emuKeygenImage → ProgOkP layout69 img .keygen := by
  intro img himg h sk
  let sub := sub69 layout69 img
  have ho := eval_run_output sub .keygen sk h
  have hb := eval_run_compressions sub .keygen sk h
  have hy := eval_run_cycles sub .keygen sk h
  have hc := hashCalls_run sub .keygen sk h
  have hinit : initialState sub .keygen sk = KgVm.emuKgInit sk := by
    simp only [initialState, KgVm.emuKgInit, sub, sub69, himg, inputBuffers, layout69, List.foldl]
  have hg_exec : ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ blks ≤ trBl 3 + (htShape 3).hard + 3)
      (Riscv.execute KgVm.kgGuestImage (KgSafe.KG_STEPS_G + 1) (KgVm.natKgInit sk))
      (keygenIdealS searchP sk) :=
    (KgSafe.guest_keygen_sim sk).halt (Nat.lt_succ_self _) fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ =>
      ⟨h1, h2, by rw [h3]; rfl, h4, rfl, h5.2⟩
  obtain ⟨hg_ok, hg_pk, hg_comp, hg_blks⟩ := hg_exec.eval h
  have hg_calls := hg_exec.hashCalls_eq h
  obtain ⟨h0, kboot, hkboot, stboot, hm0⟩ := KgVm.boot_unpack sk
  have hlim := emu_keygen_cycles_lt
  have hboot_fuel : (CYCLE_LIMIT - kboot) + kboot = CYCLE_LIMIT := by omega
  have hexec_eq : Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk) =
      (fun r => r.charge kboot 0) <$> Riscv.execute KgVm.emuKeygenImage (CYCLE_LIMIT - kboot) h0 := by
    change Riscv.execute (img .keygen) CYCLE_LIMIT (initialState sub .keygen sk) = _
    rw [himg, hinit]
    conv_lhs => rw [← hboot_fuel]
    exact stboot.execute (CYCLE_LIMIT - kboot)
  obtain ⟨he_ok, he_pk, he_comp, he_calls, he_cyc⟩ :=
    KgSafe.execute_emulate_eval h (KgSafe.KG_STEPS_G + 1) (CYCLE_LIMIT - kboot) h0 (KgVm.natKgInit sk)
      hm0 (MsSafe.guest_all_safeExec sk) (by omega) hg_ok
  have h1 : (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).exit = .success := by
    rw [hexec_eq, evalWithAnswerFn_map]; exact he_ok
  have h2 : readBuffer (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).state 32 16 =
      evalWithAnswerFn h (keygenIdealS searchP sk) := by
    rw [hexec_eq, evalWithAnswerFn_map]; exact he_pk.trans hg_pk
  have h3 : (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).compressions =
      Scheme.compBlocks h (keygenIdealS searchP sk) := by
    rw [hexec_eq, evalWithAnswerFn_map]
    simp only [Execution.charge, Nat.zero_add, he_comp, hg_comp]
  have h4 : (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).cycles < CYCLE_LIMIT := by
    rw [hexec_eq, evalWithAnswerFn_map]
    simp only [Execution.charge]
    have hmul := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES (hg_comp.symm ▸ hg_blks)
    omega
  have h5 : hashCalls h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk)) =
      hashCalls h (keygenIdealS searchP sk) := by
    rw [hexec_eq, Base.hashCalls_map]; exact he_calls.trans hg_calls
  refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm,
    (hc.trans h5).trans (Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end ShrincsGolfCandidate.S2769.Machine

end EmuKeygenVm
