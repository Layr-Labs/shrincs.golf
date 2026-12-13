import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb
import ShrincsGolfCandidate.Match.Machine.HtSignSearch

/-! # `ht_tree` for trees 0 to 2 (Hybrid VM): `HtTreeUSpecHyb` from `hyb_ms_search_u` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000

def HtTreeUSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (pre : Pre) (opn : Nat) (ds : List Nat) (m mu tab : Word), s.pc = SG_PC_ht_tree →
    l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → pre.lf < htN l → InLeaf l pre.nd → NodeAt s ADDR_AUTH0 pre.nd → CoefAt s 0x6000#64 pre.coefs →
    opn < htN l → opn ≠ pre.lf → WDigs s ds (htL l) → (∀ c, ds.getD c 0 < htW l) → StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP →
    s.getReg .x13 = BitVec.ofNat 64 pre.lf → s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (htTreeU fullUP seed l tree (some pre) ds tr lf cr) (trCycHyb l + msCyc l + PC_NAT * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), TreeT.opR l (some opn),
        (0x100000 + 64, 0x100000 + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 304]) ∧
      Cost c (trCycHyb l + msCyc l + PC_NAT * mTop l) (trBl l + mTop l) ∧ LeavesAt t ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

namespace TreeT

/-- Memory that the leaf loop and the search change. -/
def treeUW (F l : Nat) (opn : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), TreeT.opR l (some opn), (0x100000 + 64, 0x100000 + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), (F - 192, F + 112)]

theorem treeU_run_hyb {s : MachineState} {F l tree M tr lf cr opn : Nat} {pr op mu tab : Word} {seed : BitVec 128} {pre : Option Pre} {ds : List Nat}
    (C : ShrincsGolfCandidate.S2769.Machine.TreeT.TreeCtx s F l tree 0x100000 M pr op seed pre (some opn) ds) (hl3 : l < 3) (hFs : VM_HI + 192 ≤ F) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64) (hlf : lf < htN (l + 1))
    (hcr : cr < htCarryT (l + 1)) (hub : UBAt s l tr lf cr mu) (hup : UpAt s l mu)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x100000) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    HybRun s (htTreeU fullUP seed l tree pre ds tr lf cr) (trCycHyb l + msCyc l + PC_NAT * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (treeUW F l opn) ∧
      Cost c (trCycHyb l + msCyc l + PC_NAT * mTop l) (trBl l + mTop l) ∧ LeavesAt t (BitVec.ofNat 64 0x100000) l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x100000) (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  have hT := treeAt_SG
  obtain ⟨H, hHdef⟩ : ∃ H, H = 0x100000 := ⟨_, rfl⟩
  rw [← hHdef] at C ha2 ⊢
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  have hoR := opR_bd C.hl (some opn)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = PC_NAT * mTop l := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_cold s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op (some opn) s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeU
  have hbody : HybRun t1 (htLeavesM seed l tree pre ds >>= fun x =>
      fullUP (upCtx (htCtx l tree (x.map Prod.fst)) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) >>=
      fun t => pure (⟨x.map Prod.fst, x.map Prod.snd, t⟩ : TreeU))
      (nGrps l * GRP_STEPS_HYB + (4 * 27 + (42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 13 * 27))
      (fun t r c => Ret s t callerClob (treeUW F l opn) ∧
        Cost c (nGrps l * GRP_CYC_HYB + 1400 + msCyc l + Y) (trBl l + mTop l) ∧ LeavesAt t (BitVec.ofNat 64 H) l r.nds ∧
        (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
        match r.top with
        | none => t.getReg .x10 = 0#64
        | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
    refine (HybRun.bind (leaves_run_hyb C (lowRouteCold hl3) t1 I1 p1) (m₂ := 4 * 27 + (42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 13 * 27)
      (P₂ := fun _ _ _ u r c => Ret s u callerClob (treeUW F l opn) ∧
        Cost c (msCyc l + Y + 1400) (mTop l + (htShape l).hard) ∧ LeavesAt u (BitVec.ofNat 64 H) l r.nds ∧
        (∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
        match r.top with
        | none => u.getReg .x10 = 0#64
        | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) ?_).conseq le_rfl ?_
    · rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
      obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_cold t2 p2 I2.regs C.F8 (by omega) C.Fhi
      obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold hT.ht_tree_c3 (sgTree_cold 73 (by decide)) t3 p3
      have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
      have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
      have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
      have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
      have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
      have hlen := I2.len
      obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
      have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
      have hnt : ∀ x ∈ nds, InLeaf l x := by
        rw [← hnds]; intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact I2.lt y hy
      have hnd : ∀ i < htN l, NodeAt t4 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
        have h := I2.nodes i hi
        rw [← fst_getD, hnds] at h
        exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
      have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
      have htab4 : MsTabAt t4 tab l := fun i hi => by
        have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [M4, I2.mem _ (by
          simp only [treeW]; rngs; rw [hn]
          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
          · rcases hoR with ⟨_, e⟩ | ⟨e1, e2, _⟩
            · rw [e]; exact Or.inr (Nat.zero_le _)
            · omega
          · have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
            omega)]
        exact htab i hi
      have hmu := hup.lo
      rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hmu
      have hmh := hup.hi
      have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t4.getMem b = s.getMem b := fun b hb => by
        rw [M4, I2.mem _ (by
          simp only [treeW]; rngs
          have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
          rcases hoR with ⟨h, _⟩ | ⟨e1, e2, _⟩
          · cases h
          · omega)]
      have ub : ∀ i < 0xb8, t4.getMem (ubA i) = s.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB]; omega)
      have hub4 : UBAt t4 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0, (ub _ (by decide)).trans hub.z1,
        (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row, (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
      have hup4 : UpAt t4 l mu := ⟨fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (hup.row i hi), hup.al, by rw [sp4n]; omega, hmh, fun k hk x hx => by
        have := HtS.dp_addr (l := l + 1) (by omega) hk hx
        exact (out _ (by rw [BitVec.toNat_ofNat]; omega)).trans (hup.dp k hk x hx)⟩
      have run := hyb_ms_search_u t4 l tree tr lf cr nds mu tab (BitVec.ofNat 64 H) p4 hl3 htr hrt hlf hcr hub4 hup4 htab4 ht8 (by rw [sp4n]; omega) hthi
        (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
        (fun i h1 h2 => by
          obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
          have g1 := hnd _ b1
          have g2 := hnd _ b3
          rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
          rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
          exact ⟨g1, g2⟩)
        ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩
        ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
      simp only [hnds]
      have run' := HybRun.bind (m₂ := 13 * 27)
        (P₂ := fun _ _ _ t6 (r : TreeU) c6 => Ret s t6 callerClob (treeUW F l opn) ∧
          Cost c6 (13 * 27) 0 ∧ LeavesAt t6 (BitVec.ofNat 64 H) l r.nds ∧
          (∀ c < htL l, NodeAt t6 (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
          match r.top with
          | none => t6.getReg .x10 = 0#64
          | some (p, a) => t6.getReg .x10 = 1#64 ∧ PairAt t6 (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs t6 ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))
        run (fun t5 top c5 ⟨⟨p5, r5, m5⟩, hc5, q5⟩ _ => by
        rw [hHn, stk, sp4n] at m5
        obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_cold t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
        have M6 : MemEqOutside (uMem ++ [(H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
        simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END] at M6 ⊢
        have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
          have h104 : p.2 ≤ 80 := by revert p; decide
          rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
          exact I2.saved p hp
        refine (HybRun.steps_then a6 (HybRun.ret (⟨nds, xs.map Prod.snd, top⟩ : TreeU))).conseq (by omega) ?_
        rintro _ _ c6 ⟨ca, cb, _, hca, hba, _, ⟨rfl, rfl, hcb⟩, _, rfl⟩ _
        refine ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ⟨by simp only [ExecCost.add, hcb, hba, Nat.add_zero] at *; omega, by simp only [ExecCost.add, hcb, hba, Nat.add_zero] at *; exact Nat.zero_le _⟩, ⟨hnl, hnt, fun i hi => ?_⟩, fun c hc => ?_, ?_⟩
        · rw [p6, sv (.x1, 0) (by decide)]
        · by_cases h2 : r = .x2
          · rw [h2, z2, hsp]
          by_cases hs : r ∈ treeSave.map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
            exact sv p hp
          · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
            have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
            rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
        · have hb' := hb
          simp only [treeUW, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END, ← hHdef] at hb'
          rngs at hb'
          rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; obtain ⟨h1, _, _, h4, h5, h6, h7, h8, h9, _, h10⟩ := hb'; exact ⟨h1, h4, h5, h6, h7, h8, h9, by omega⟩)]
        · have hb := leafSlot_bd C.hl hi
          have hb2 := leafSlot_tip C.hl hi
          have h := I2.nodes i hi
          rw [← fst_getD, hnds] at h
          rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
          refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
        · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
          have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
          have h := I2.opened opn rfl (C.hopn opn rfl).1 c hc
          rw [snd_getD]
          refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
        · have x6 := r6 .x10 (by decide)
          cases top with
          | none => exact x6.trans q5
          | some p => exact ⟨x6.trans q5.1, q5.2.1.congr m6, fun k hk => (m6 _).trans (q5.2.2 k hk)⟩)
      refine (HybRun.steps_then (a3.trans a4) run').conseq (by rw [hY]; omega) ?_
      rintro u r c ⟨c0, c1, _, hc0c, hc0b, _, ⟨_, _, c5, c6, ⟨_, hc5, _⟩, _, ⟨hret, hc6, hlv, hop, htop⟩, _, rfl⟩, _, rfl⟩ _
      exact ⟨hret, cost_mono (cost_add (K := 108) (B := 0) ⟨by rw [hc0b, Nat.mul_zero, Nat.zero_add]; omega, by omega⟩ (cost_add hc5 hc6)) (by rw [hY]; omega) (by omega), hlv, hop, htop⟩
    · rintro u r c ⟨_, _, c2, c3, ⟨_, _, hc2⟩, _, ⟨hret, hc3, hlv, hop, htop⟩, _, rfl⟩ _
      exact ⟨hret, cost_mono (cost_add hc2 hc3) (by omega) (by unfold trBl; omega), hlv, hop, htop⟩
  have hgs : nGrps l * GRP_STEPS_HYB ≤ nGrps l * GRP_CYC_HYB := Nat.mul_le_mul_left _ (by decide)
  refine (HybRun.steps_then a1 hbody).conseq (by unfold trCycHyb trBl; omega) ?_
  rintro u r c ⟨c0, c1, _, hc0c, hc0b, _, ⟨hret, hc1, hlv, hop, htop⟩, _, rfl⟩ _
  exact ⟨hret, cost_mono (cost_add (K := 540) (B := 0) ⟨by rw [hc0b, Nat.mul_zero, Nat.zero_add]; omega, by omega⟩ hc1) (by unfold trCycHyb; omega) (by omega), hlv, hop, htop⟩

end TreeT

/-- **`ht_tree` for trees 0 to 2 (Hybrid VM).** -/
theorem htTreeU_spec_hyb : HtTreeUSpecHyb := by
  intro s seed l tree tr lf cr pre opn ds m mu tab hpc hl3 htr hrt hlf hcr hub hup hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hp1 hp2 hp3 hp4 ho1 ho2 hwd hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have C : ShrincsGolfCandidate.S2769.Machine.TreeT.TreeCtx s F l tree 0x100000 m.toNat (BitVec.ofNat 64 pre.lf) (BitVec.ofNat 64 opn) seed (some pre) (some opn) ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, ?_, ?_, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · rintro p ⟨⟩
      exact ⟨hp1, hp2, hp3, hp4⟩
    · rintro x ⟨⟩
      exact ⟨ho1, by rintro p ⟨⟩; exact ho2.symm, hwd⟩
    · refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · rw [VfCommonHelpers.rv64_divu_ofNat pre.lf 12 (by omega) (by decide) (by decide)]
      refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.treeU_run_hyb C hl3 (by omega) htr hrt hlf hcr hub hup hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 304 = F - 192 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine
