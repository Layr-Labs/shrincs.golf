import ShrincsGolfCandidate.Match.Machine.TreeAllRun
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.HtSignGrind

/-!
# `ht_tree` for trees 0 to 2: `HtTreeUSpec` from `MsUSpec`

The leaves are those of `TreeAllRun.lean`; the joint search also finds the word of the leaf above.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

namespace TreeT

/-- Memory that the leaf loop and the search change. -/
def treeUW (F l : Nat) (opn : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), opR l (some opn), (0x100000 + 64, 0x100000 + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), (F - 192, F + 112)]

theorem treeU_run (hMs : MsUSpec) {s : MachineState} {F l tree M tr lf cr opn : Nat} {pr op mu tab : Word} {seed : BitVec 128} {pre : Option Pre} {ds : List Nat}
    (C : TreeCtx s F l tree 0x100000 M pr op seed pre (some opn) ds) (hl3 : l < 3) (hFs : 0xe10000 + 192 ≤ F) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64) (hlf : lf < htN (l + 1))
    (hcr : cr < htCarryT (l + 1)) (hub : UBAt s l tr lf cr mu) (hup : UpAt s l mu)
    (hpc : s.pc = SG_PC_ht_tree) (hgp : s.getReg .x3 = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x100000) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    HybridSimRun s (htTreeU fullUP seed l tree pre ds tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (treeUW F l opn) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ LeavesAt t (BitVec.ofNat 64 0x100000) l r.nds ∧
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
  have hoR := opR_bd C.hl (some opn)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = PC * mTop l := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨t1, k1, hk1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec hT treeP_SG s hpc hgp hsp C.F8 (by dsimp only [VM_HI]; omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op (some opn) s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeU
  refine HybridSimRun.steps_run (m := nGrps l * 392360 + (120 + (msCyc l + Y + (mTop l + (htShape l).hard) + 24 + 450))) a1 ?_ (by unfold trCyc trBl; omega)
  refine HybridSimRun.bind_flat (leaves_run hT C (by decide) (by decide) t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 (by dsimp only [VM_HI]; omega) C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := safeCall_step hT.ht_tree_c3 t3 p3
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
  have hnat : HybridSimRun t4 (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + Y + (mTop l + (htShape l).hard) + 24) (fun t5 top c5 =>
      Ret t4 t5 callerClob (uMem ++ [(H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) ∧
      Cost c5 (msCyc l + Y + 24) (mTop l + (htShape l).hard) ∧
      match top with
      | none => t5.getReg .x10 = 0#64
      | some (p, a) => t5.getReg .x10 = 1#64 ∧ PairAt t5 (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs t5 ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
    refine HybridSimRun.of_native (p4 ▸ (by decide : entSG.ms_search.toNat < SG_PC_COLD_BASE.toNat)) fun h_nat hp_n h1_n h2_n h3_n _ hin_n hmem_n => ?_
    have hsp_n : (h_nat.getReg .x2).toNat = F := by rw [h2_n, sp4n]
    have hub_n : UBAt h_nat l tr lf cr mu :=
      ⟨(hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.hdr,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.tree,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.z0,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.z1,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.carry,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.row,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.offers,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.refused,
       (hmem_n _ (by dsimp only [SafeWord, VM_LO, ubA, ADDR_UB]; decide)).trans hub4.state⟩
    have hup_n : UpAt h_nat l mu :=
      ⟨fun i hi => (hmem_n _ (by dsimp only [SafeWord, VM_HI]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (hup4.row i hi),
       hup4.al, by rw [hsp_n]; omega, hmh, fun k hk x hx => by
        have := HtS.dp_addr (l := l + 1) (by omega) hk hx
        exact (hmem_n _ (by dsimp only [SafeWord, VM_LO]; rw [BitVec.toNat_ofNat]; omega)).trans (hup4.dp k hk x hx)⟩
    have htab_n : MsTabAt h_nat tab l := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hmem_n _ (by dsimp only [SafeWord, VM_HI]; omega)]
      exact htab4 i hi
    have hrun := hMs h_nat l tree tr lf cr nds mu tab (BitVec.ofNat 64 H) (hp_n.trans p4) (h3_n.trans ((R4 _ (by decide)).trans I2.regs.r3)) hl3 htr hrt hlf hcr hub_n hup_n htab_n ht8 (by rw [hsp_n]; omega) hthi
      (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
      (fun i h1 h2 => by
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
        have g1 := hnd _ b1
        have g2 := hnd _ b3
        rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
        rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        all_goals (rw [hmem_n _ (by dsimp only [SafeWord, VM_LO]; natw; omega)]; first | exact g1.1 | exact g1.2.1 | exact g1.2.2 | exact g2.1 | exact g2.2.1 | exact g2.2.2))
      ⟨by rw [hsp_n]; exact hF8, by rw [hsp_n]; omega, by rw [hsp_n]; omega⟩
      ((hin_n .x10 (by decide)).trans ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))))
      ((hin_n .x11 (by decide)).trans ((k4 _ (by decide)).trans x11))
      ((hin_n .x12 (by decide)).trans ((k4 _ (by decide)).trans x12))
    rw [← hY] at hrun
    refine hrun.conseq le_rfl ?_
    rintro t_nat top c5 ⟨⟨p5, r5, m5⟩, hc5, q5⟩ _
    rw [hHn, stk, hsp_n] at m5
    have hvm : ∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a := by
      refine memEqOutside_preserves_vm m5 fun r hr => ?_
      simp only [uMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · left; dsimp only [VM_LO]; omega
      · left; dsimp only [VM_LO]; omega
      · left; dsimp only [VM_LO, ADDR_UB]; omega
      · left; dsimp only [VM_LO]; omega
      · left; dsimp only [VM_LO, MS_TAB_END]; omega
      · right; dsimp only [VM_HI]; omega
    refine ⟨by rw [p5, h1_n]; decide, r5, hvm, guestAfterNative_ret t4 h_nat t_nat callerClob _ nativeOutRegs_sub_callerClob hmem_n m5,
      ⟨by have := hc5.1; dsimp only; omega, hc5.2⟩, ?_⟩
    cases top with
    | none => exact (guestAfterNative_getReg_out t4 t_nat (by decide)).trans q5
    | some pa =>
      have hms_bd : trMaxSlot (htShape l) 1 ≤ 2048 := by rcases layer_cases C.hl with rfl | rfl | rfl | rfl <;> decide
      have hL1 : htL (l + 1) ≤ 35 := by interval_cases l <;> decide
      refine ⟨(guestAfterNative_getReg_out t4 t_nat (by decide)).trans q5.1,
        q5.2.1.congr_safe (fun a hsa => guestAfterNative_getMem_safe t4 t_nat hsa) (by rw [hHn]; dsimp only [VM_LO]; omega),
        fun k hk => (guestAfterNative_getMem_safe t4 t_nat (by dsimp only [SafeWord, VM_LO]; natw; omega)).trans (q5.2.2 k hk)⟩
  simp only [hnds]
  refine HybridSimRun.steps_run (m := msCyc l + Y + (mTop l + (htShape l).hard) + 24 + 450) (a3.trans a4) ?_ (by omega)
  have run' := hnat.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeU))
  rw [map_eq_bind_pure_comp] at run'
  refine (HybridSimRun.then_steps_var (M := 15) run' ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  obtain ⟨t6, k6, hk6, a6, p6, r6, m6, z2, zs⟩ := trX_spec hT treeX_SG t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by dsimp only [VM_HI]; omega) C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside (uMem ++ [(H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp
  refine ⟨k6, k6, t6, hk6, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, fun c hc => ?_, ?_⟩
  · rw [p6, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, fun h => hr (h ▸ by decide), hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
  · have hb' := hb
    simp only [treeUW, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END, ← hHdef] at hb'
    rngs at hb'
    rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; obtain ⟨h1, _, _, h4, h5, h6, h7, h8, h9, _, h10⟩ := hb'; exact ⟨h1, h4, h5, h6, h7, h8, h9, by omega⟩)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_ <;> (try unfold trCyc) <;> (try unfold trBl) <;> omega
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
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.1.congr m6, fun k hk => (m6 _).trans (q5.2.2 k hk)⟩

end TreeT

/-- **`ht_tree` for trees 0 to 2.** -/
theorem htTreeU_spec (hMs : MsUSpec) : HtTreeUSpec := by
  intro s seed l tree tr lf cr pre opn ds m mu tab hpc hgp hl3 htr hrt hlf hcr hub hup hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hp1 hp2 hp3 hp4 ho1 ho2 hwd hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have C : TreeT.TreeCtx s F l tree 0x100000 m.toNat (BitVec.ofNat 64 pre.lf) (BitVec.ofNat 64 opn) seed (some pre) (some opn) ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, ?_, ?_, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · rintro p ⟨⟩
      exact ⟨hp1, hp2, hp3, hp4.pos, hp4.len, fun x hx => lt_of_lt_of_le (hp4.lt x hx) (by norm_num [P_F, S2795.P_F]), hp4.mem, hp4.last⟩
    · rintro x ⟨⟩
      exact ⟨ho1, by rintro p ⟨⟩; exact ho2, hwd⟩
    · refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · rw [TreeT.shr_ofNat pre.lf 2 (by omega)]
      refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.treeU_run hMs C hl3 (by omega) htr hrt hlf hcr hub hup hpc hgp hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 304 = F - 192 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine
