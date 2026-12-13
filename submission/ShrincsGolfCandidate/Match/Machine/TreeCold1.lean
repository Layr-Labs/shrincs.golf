import ShrincsGolfCandidate.Match.Machine.OpenCold
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.SgCache

set_option Elab.async false

/-!
# Guest-VM Tree Helpers (`TreeCold1.lean`)

Provides `GuestRun` / `ColdSteps` specifications for the cold guest tree routines:
- Native hot-call wrappers: `hyb_run_fold`, `hyb_poly_at`, `hyb_dblExit`
- Cold leaf helpers: `cold_leaf_pos`, `cold_fold_buf`, `guest_dbl`
- Cold `open_pad`: `guest_open_pad_low` (`l < 3`), `guest_open_pad_sparse` (`l = 3`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.TreeCold

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.Open3
open FtsOwn

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev W (n : Nat) := BitVec.ofNat 64 n

/-! ### Section 1: Native Hot-Call Wrappers (`hyb_run_fold`, `hyb_poly_at`, `hyb_dblExit`) -/

/-- 1-way native call to `NAT_PC_run_fold` (`idx 2711`, `SG_PC_run_fold = 0x3a5c`). -/
theorem hyb_run_fold (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat}
    (hR : TreeT.Rt l c r a b) (hl : l < 4) (hc : c < htL l) (hb : start + steps ≤ htW l - 1)
    (hargs : ChainArgs g l tree lf c start steps nd) (hpre : TreeT.FoldPre g l tree c es) :
    GuestRun g (TreeT.runM l tree lf c es start steps nd) (60 + r + b * steps) steps (fun u res =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 res ∧
      Ret g u callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧
      (foldA l ≤ c → PairBlk u l tree es)) := by
  have hW : htW l ≤ 54 := by interval_cases l <;> decide
  have hba : a ≤ b := by rcases hR with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> omega
  have hab : a * steps ≤ b * steps := Nat.mul_le_mul_right steps hba
  refine (HybRun.of_nat_sim (idx := 2711) (npc := NAT_PC_run_fold) (m := r + b * steps)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 hn hm hnpc hx1 hs0 hs1 _ hs4 reg mem => ?_).conseq (by omega)
    fun u res k hk _ => hk
  have me : MemEqOutside [(VM_LO, VM_HI)] g hn := fun z hz => h_nat_mem_safe hm mem (hz _ List.mem_cons_self)
  have hpre' : TreeT.FoldPre hn l tree c es := hpre.keep (t := hn) hl (reg .x24 (by decide)) me (by decide)
  have A : ChainArgs hn l tree lf c start steps nd :=
    ⟨⟨(reg _ (by decide)).trans hargs.node.1, (reg _ (by decide)).trans hargs.node.2.1,
      (reg _ (by decide)).trans hargs.node.2.2⟩,
     (reg _ (by decide)).trans hargs.hdr, (reg _ (by decide)).trans hargs.tree,
     (reg _ (by decide)).trans hargs.st, (reg _ (by decide)).trans hargs.n,
     (reg _ (by decide)).trans hargs.z⟩
  have run : SimRun emuSignImage hn (TreeT.runM l tree lf c es start steps nd) (r + b * steps) (fun t res k =>
      t.pc = SG_PC_NAT_RET ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob hn t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] hn t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (r + b * steps) steps) := by
    unfold TreeT.runM
    by_cases h0 : c < foldA l
    · rw [if_pos h0]
      rcases hR with ⟨_, rfl, rfl, rfl⟩ | ⟨hge, _⟩ | ⟨hgt, _⟩
      · refine (SgNat.runFoldLow_nat hn l tree lf c start steps nd hnpc hl h0 (by omega) A).conseq (by omega) ?_
        rintro t res k ⟨nd', ⟨p, pr, m⟩, kc⟩ _
        exact ⟨p.trans (by rw [hx1]; decide), nd', pr.mono (by decide),
          fun z hz => m z fun q hq => hz q (by simp_all), fun h => absurd h (by omega),
          ⟨by have := kc.1; omega, by have := kc.2; omega⟩⟩
      all_goals omega
    · rw [if_neg h0]
      obtain ⟨p1, p2⟩ := hpre' (by omega)
      have hC : r = 1 + SharedSign.foldCycles l c ∧ a = 26 ∧ b = 28 := by
        unfold SharedSign.foldCycles
        rcases hR with ⟨hlt, _⟩ | ⟨heq, rfl, rfl, rfl⟩ | ⟨hgt, rfl, rfl, rfl⟩
        · omega
        · rw [if_pos heq]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (SgNat.runFoldHigh_nat hn l tree lf c start steps nd es hnpc hl (by omega) hc hb p1 A p2).conseq (by omega) ?_
      rintro t res k ⟨nd', pb, ⟨p, pr, m⟩, kc⟩ _
      exact ⟨p.trans (by rw [hx1]; decide), nd', pr.mono (by decide), m, fun _ => pb,
        ⟨by have := kc.1; omega, by have := kc.2; omega⟩⟩
  refine run.conseq le_rfl fun t res k ⟨p, n, pr, m, q, kc⟩ _ => ?_
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret pr (by decide) hs0 hs1 hs4
  have ret := natPostGuest_ret hm reg mem pr m
  have out : MemEqOutside [(VM_LO, VM_HI)] t (natPostGuest g t) := fun z hz => natPostGuest_getMem_safe (hz _ List.mem_cons_self)
  refine ⟨p, r8, r9, r20, memEqOutside_vm_safe m (by decide), fun ke hke => ?_⟩
  refine ⟨⟨natPostGuest_pc g t,
    ⟨(natPostGuest_getReg_clob (by decide)).trans n.1,
     (natPostGuest_getReg_clob (by decide)).trans n.2.1,
     (natPostGuest_getReg_clob (by decide)).trans n.2.2⟩,
    ret, fun hge => TreeT.pairKeep hl (q hge) out (by decide)⟩, ?_, ?_⟩
  · have := kc.1; simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; omega
  · have := kc.2; simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; omega

/-- Lift `NodeAt` through a safe-memory equality (`a + 24 ≤ VM_LO`). -/
private theorem nodeAt_safe {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

private theorem coefAt_safe {s t : MachineState} {a : Word} {cs : List Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : CBuf a) (hcs : CoefAt s a cs) : CoefAt t a cs := by
  have halo : a.toNat ≤ 0x6400 := by rcases ha with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, ?_⟩
  · apply nodeAt_safe hmem _ (hcs.mem i hi)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega
  · have hsf : SafeWord (a + 800#64) := Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega)
    exact (hmem _ hsf).trans hcs.last

/-- 1-way native call to `NAT_PC_poly_at` (`idx 1094`, `SG_PC_poly_at = 0x2118`). -/
theorem hyb_poly_at (g : MachineState) (hpc : g.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt g a cs)
    (hsp : StackOK g 32) (hvm_sp : VM_HI + 32 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 x) (ha1 : g.getReg .x11 = a) :
    GuestRun g (pure ()) 2080 0 (fun u _ =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret g u callerClob [stk g 32]) := by
  refine (HybRun.of_nat_steps (idx := 1094) (npc := NAT_PC_poly_at) (k := 1420) (cyc := 2020)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 hn hm hnpc hx1 hs0 hs1 _ hs4 reg mem => ?_).conseq (by decide)
    fun u r c hc _ => hc
  have hsp_eq : hn.getReg .x2 = g.getReg .x2 := reg .x2 (by decide)
  have hcs_n : CoefAt hn a cs := coefAt_safe (fun w hw => h_nat_mem_safe hm mem hw) ha hcs
  obtain ⟨h_ret, k, cyc, hk, hcyc, st, hnd, hret⟩ :=
    polyAt_spec SgNat.fieldAt_nat hn (hnpc.trans (by decide)) x a cs hx ha hcs_n
      (by rwa [StackOK, hsp_eq]) ((reg .x10 (by decide)).trans ha0) ((reg .x11 (by decide)).trans ha1)
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
    rw [List.mem_singleton.mp hr]; right; simp only [stk, hsp_eq]; omega)
  have hret_g : Ret g (natPostGuest g h_ret) callerClob [stk g 32] := by
    simpa only [stk, hsp_eq] using natPostGuest_ret hm reg mem hret.2.1 hret.2.2
  refine ⟨h_ret, k, cyc, hk, hcyc, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
    ⟨⟨natPostGuest_pc g h_ret,
      ⟨(natPostGuest_getReg_clob (by decide)).trans hnd.1,
       (natPostGuest_getReg_clob (by decide)).trans hnd.2.1,
       (natPostGuest_getReg_clob (by decide)).trans hnd.2.2⟩,
      hret_g⟩, by simp; omega, by simp⟩⟩

shrincs_block dblExitSym := symRun {} NAT_CODE_dblExit 0x1d7c#64 10

/-- 1-way native tail call to `0x1d7c` (`idx 863`, `dblExit -> hout_nodem + 4`). -/
theorem hyb_dblExit (g : MachineState) (hpc : g.pc = 0x1d7c#64)
    (l : Nat) (hl : l < 4) (ans : BitVec 256)
    (h12 : g.getReg .x12 = ADDR_HOUT) (hA : HoutAt g ans) :
    GuestRun g (pure ()) 80 0 (fun u _ =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 (leafNodeOf l ans) ∧
      InLeaf l (leafNodeOf l ans) ∧
      Ret g u houtNodeC1Clob []) := by
  refine (HybRun.of_nat_steps (idx := 863) (npc := 0x1d7c#64) (k := 14) (cyc := 17)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 hn hm hnpc hx1 hs0 hs1 _ hs4 reg mem => ?_).conseq (by decide)
    fun u r c hc _ => hc
  have st1 : Steps emuSignImage hn 2 2 (dblExitSym.res.toState hn) :=
    symRun_sound dblExitSym codeAt_NAT_dblExit hn hnpc trivial
  let u1 := dblExitSym.res.toState hn
  have hu1_pc : u1.pc = NAT_PC_hout_nodem + 4#64 := rfl
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := (reg .x12 (by decide)).trans h12
  have hu1_7 : u1.getReg .x7 = 9#64 := rfl
  have hm0 : u1.getMem ADDR_HOUT = ans.extractLsb' 0 64 := by
    have h0' := hA 0 (by decide); simp only [Nat.mul_zero, BitVec.add_zero] at h0'
    exact (h_nat_mem_safe hm mem (Or.inl (by unfold ADDR_HOUT VM_LO; decide))).trans h0'
  have hm8 : u1.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 :=
    (h_nat_mem_safe hm mem (Or.inl (by unfold ADDR_HOUT VM_LO; decide))).trans (hA 1 (by decide))
  have hm16 : u1.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 :=
    (h_nat_mem_safe hm mem (Or.inl (by unfold ADDR_HOUT VM_LO; decide))).trans (hA 2 (by decide))
  obtain ⟨h_ret, st2, hpc2, r10, r11, r12, hr2, hm2⟩ :=
    SignOut.houtCore_spec codeAt_NAT_hout_nodem u1 hu1_pc hu1_12 9 hu1_7 ans hm0 hm8 hm16
  have hr_all : RegsPreserved houtNodeC1Clob hn h_ret :=
    (SymState.regsPreserved (clob := [.x7]) rfl hn _).trans hr2 (by decide) (fun _ h => h)
  have hm_all : MemEqOutside [] hn h_ret := fun a _ => hm2 a
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc2.trans (by rw [show u1.getReg .x1 = hn.getReg .x1 from rfl, hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hr_all (by decide) hs0 hs1 hs4
  have hvm := memEqOutside_vm_safe hm_all (by simp)
  have hd : DBL l = true := HtVer.dbl_all hl
  have hq : (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat = (ans.extractLsb' 128 64).toNat % HI_A :=
    rv64_remu_toNat _ _ (by decide)
  have hqlt : (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat < 135 := hq.trans_lt (Nat.mod_lt _ (by decide))
  have hlw := HtVer.leaf_words hd ans
  have hmn := merkleNodeOf_parts ans
  have he10 : h_ret.getReg .x10 = nodeLo0 (leafNodeOf l ans) := by
    rw [r10, hlw.1, hmn.1]
  have he11 : h_ret.getReg .x11 = nodeLo1 (leafNodeOf l ans) := by
    rw [r11]
    have h9 : (BitVec.ofNat 64 9 : Word).toNat % 64 = 9 := rfl
    have h55 : (0#64 - BitVec.ofNat 64 9 : Word).toNat % 64 = 55 := rfl
    rw [h9, h55]
    have eL : leafNodeOf l ans = BitVec.ofNat 129 ((ans.extractLsb' 0 119).toNat + (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat * 2 ^ 119) := by
      simp [leafNodeOf, hd, hq]
    have he : ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< 55).toNat = (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat <<< 55 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [eL, HtVer.lo1_119 ans _ hqlt, BitVec.toNat_or, bv_shl_shr_toNat _ 9 (by decide), he,
      show (64 - 9 : Nat) = 55 from rfl, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)),
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have he12 : h_ret.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l ans)) := by
    rw [r12, merkle_hiBit_zero (inLeaf_leafNodeOf l ans).inMerkle]
    have h9 : (BitVec.ofNat 64 9 : Word).toNat % 64 = 9 := rfl
    rw [h9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (show (rv64_remu (ans.extractLsb' 128 64) 135#64).toNat < 2 ^ 9 by omega)
  refine ⟨h_ret, 14, 17, le_rfl, le_rfl, st1.trans st2, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
    ⟨⟨natPostGuest_pc g h_ret,
      ⟨(natPostGuest_getReg_clob (by decide)).trans he10,
       (natPostGuest_getReg_clob (by decide)).trans he11,
       (natPostGuest_getReg_clob (by decide)).trans he12⟩,
      inLeaf_leafNodeOf l ans,
      natPostGuest_ret hm reg mem hr_all hm_all⟩, by simp; omega, by simp⟩⟩

/-! ### Section 2: Cold Leaf Helpers (`cold_leaf_pos`, `cold_fold_buf`, `guest_dbl`) -/

shrincs_block lpAllSym := symRun {} CODE_leaf_pos SG_PC_leaf_pos 15

theorem cold_leaf_pos (s : MachineState) (hpc : s.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf) (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, ColdSteps s 7 7 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret s t [.x5, .x10, .x11] [] := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have st := symRun_cold_sound lpAllSym codeAt_SG_leaf_pos s hpc trivial
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st, ?_, ?_, rfl, SymState.regsPreserved (clob := [.x5, .x10, .x11]) rfl s _,
    fun a _ => SymState.memEq_of_nil rfl s _ a⟩
  · simp only [Result.toState_getReg, lpAllSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]; simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide,
        BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · simp only [Result.toState_getReg, lpAllSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]; simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]; simp only [h, decide_false, Bool.false_eq_true, if_false]; decide

shrincs_block fbAllSym := symRun {} CODE_fold_buf SG_PC_fold_buf 15

theorem cold_fold_buf (s : MachineState) (L : Nat) (hpc : s.pc = SG_PC_fold_buf)
    (h7 : 18 ≤ L) (h22 : L ≤ 22) (h10 : s.getReg .x10 = BitVec.ofNat 64 L) :
    ∃ t, ColdSteps s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      RegsPreserved [.x5, .x6, .x10, .x24] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have st := symRun_cold_sound fbAllSym codeAt_SG_fold_buf s hpc trivial
  refine ⟨_, st, rfl, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, fbAllSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · simp only [Result.toState_getReg, fbAllSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl

shrincs_block dblPreSym := symRun { noAlias := true } (CODE_SG_dbl.take 17) SG_PC_dbl 30
shrincs_block dblJmpSym := symRun {} ((CODE_SG_dbl.drop 18).take 1) (SG_PC_dbl + 72#64) 4

theorem guest_dbl (s : MachineState) (hpc : s.pc = SG_PC_dbl)
    (l tree lf : Nat) (ans : BitVec 256)
    (hl : l < 4) (hlf : lf < 4096)
    (h8 : s.getReg .x8 = W l) (h9 : s.getReg .x9 = W tree) (h18 : s.getReg .x18 = W lf)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = W (0x15d0 + 16 * htL l))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hA : HoutAt s ans) :
    GuestRun s (Scheme.Fold.leafFinM l tree lf ans) 660 1 (fun u nd =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1600, 0x1780), (0x1040, 0x1060)] s u) := by
  have hd : DBL l = true := HtVer.dbl_all hl
  have hbufl : 0x15d0 + 16 * htL l = 0x1720 ∨ 0x15d0 + 16 * htL l = 0x1730 := by
    interval_cases l <;> decide
  generalize hB : 0x15d0 + 16 * htL l = B at h10 hbufl
  have hst1 : ColdSteps s 17 17 (dblPreSym.res.toState s) :=
    symRun_cold_sound dblPreSym (CodeAt.sub codeAt_SG_dbl 0 17 (by decide)) s hpc (by
      simp only [Result.obligsSafe, dblPreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, h12]
      rcases hbufl with rfl | rfl <;> decide)
  let u1 := dblPreSym.res.toState s
  have hu1_pc : u1.pc = SG_PC_dbl + 68#64 := rfl
  have hf_ec : fetch signImage u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_SG_dbl 17 0x00000073#32 rfl u1 hu1_pc]; rfl
  have hu1_5 : u1.getReg .x5 = 0#64 := h5
  have hu1_10 : u1.getReg .x10 = W B := h10
  have hu1_11 : u1.getReg .x11 = 64#64 := h11
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := h12
  have hv_ec : hashArgumentsValid u1 = true := by
    unfold hashArgumentsValid
    rw [hu1_10, hu1_11, hu1_12]
    rcases hbufl with rfl | rfl <;> decide
  have hsafe_ec : SafeHash u1 := by
    unfold SafeHash
    rw [hu1_10, hu1_11, hu1_12]
    rcases hbufl with rfl | rfl <;> decide
  have hcold_ec : ColdPC u1.pc := by unfold ColdPC; rw [hu1_pc]; decide
  have hA0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := by simpa using hA 0 (by decide)
  have hA1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := hA 1 (by decide)
  have hA2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := hA 2 (by decide)
  have hA3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 := hA 3 (by decide)
  have hhdr : ((W l <<< 4 ||| 9#64) <<< 8) ||| (W lf <<< 16) = packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 :=
    HtVer.hdr_rep l lf (by omega) hlf
  let ws : Nat → Word := fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0
    else if w = 1 then W tree
    else if w = 2 then ans.extractLsb' 0 64
    else if w = 3 then ans.extractLsb' 64 64
    else if w = 4 then ans.extractLsb' 128 64
    else if w = 5 then ans.extractLsb' 192 64
    else 0#64
  have hu1_mem : ∀ j < 8, u1.getMem (W B + BitVec.ofNat 64 (8 * j)) = ws j := by
    intro j hj
    rcases hbufl with rfl | rfl <;> (
      interval_cases j <;> (
        simp only [u1, Result.toState_getMem, dblPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h8, h9, h18, h10, h12, W, ws, ADDR_HOUT]
        simp (config := { decide := true }) only [↓reduceIte]
        try rw [show (4160#64 : Word) = ADDR_HOUT from rfl]
        try rw [hA0]
        try rw [hA1]
        try rw [hA2]
        try rw [hA3]
        try exact hhdr
        try rfl))
  have hq_ec : hashInput u1 = Scheme.Fold.wireLeaf2 l tree lf ans := by
    have hmk : mkQuery 1 le_rfl ws = Scheme.Fold.wireLeaf2 l tree lf ans := rfl
    rw [← hmk]
    exact hashInput_eq_mkQuery u1 (W B) 1 (by decide) ws hu1_10 hu1_11
      (by rcases hbufl with rfl | rfl <;> decide)
      (by rcases hbufl with rfl | rfl <;> decide)
      (fun j hj => by simpa only [show BitVec.ofNat 64 (8 * j) = W (8 * j) from rfl] using hu1_mem j hj)
  have hfin : Scheme.Fold.leafFinM l tree lf ans =
      (hQuery (Scheme.Fold.wireLeaf2 l tree lf ans) >>= fun a2 => pure (leafNodeOf l a2)) := by
    simp [Scheme.Fold.leafFinM, hd]
  rw [hfin]
  have hr_ec : GuestRun u1 (hQuery (Scheme.Fold.wireLeaf2 l tree lf ans)) 26 1 (fun u2 a2 => u2 = writeHash u1 a2) :=
    (HybRun.of_hash hf_ec hu1_5 hv_ec hsafe_ec hcold_ec hq_ec).conseq le_rfl fun u2 a2 c ⟨h1, _, h3, h4, _⟩ _ =>
      ⟨h1, by rw [h4]; omega, by rw [h4]; exact le_rfl⟩
  have hmem1 : MemEqOutside [(0x1600, 0x1780)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [dblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval, E.eval, h10, W] at h0 <;>
      (rcases hbufl with rfl | rfl <;> simp at h0 <;> omega)
  have hr1 : RegsPreserved [.x6, .x7] s u1 := SymState.regsPreserved rfl s _
  refine (GuestRun.steps hst1 le_rfl (GuestRun.bind (K' := 110) (B' := 0) hr_ec fun u2 a2 hu2 => ?_)).mono (by decide) le_rfl (fun _ _ h => h)
  subst hu2
  have hu2_pc : (writeHash u1 a2).pc = SG_PC_dbl + 72#64 := by
    simp [writeHash, hu1_pc]; decide
  have hst2 : ColdSteps (writeHash u1 a2) 1 1 (dblJmpSym.res.toState (writeHash u1 a2)) :=
    symRun_cold_sound dblJmpSym (CodeAt.sub codeAt_SG_dbl 18 1 (by decide)) (writeHash u1 a2) hu2_pc trivial
  let u3 := dblJmpSym.res.toState (writeHash u1 a2)
  have hu3_pc : u3.pc = 0x1d7c#64 := rfl
  have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by
    change (writeHash u1 a2).getReg .x12 = _
    rw [writeHash_getReg, hu1_12]
  have hu3_A : HoutAt u3 a2 := by
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u1 a2
    rw [hu1_12] at w0 w1 w2 w3
    intro j hj
    have hjm : u3.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) = (writeHash u1 a2).getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) := rfl
    rw [hjm]
    interval_cases j
    · simpa using w0
    · simpa using w1
    · simpa using w2
    · simpa using w3
  have htail := hyb_dblExit u3 hu3_pc l hl a2 hu3_12 hu3_A
  have h1_eq : u3.getReg .x1 = s.getReg .x1 := by
    change (writeHash u1 a2).getReg .x1 = _
    rw [writeHash_getReg]
    exact hr1 .x1 (by decide)
  have hrun2 : GuestRun (writeHash u1 a2) (pure () >>= fun _ => pure (leafNodeOf l a2)) (110 + 0) (0 + 0) (fun u4 nd =>
      u4.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs u4 .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved callerClob s u4 ∧ MemEqOutside [(0x1600, 0x1780), (0x1040, 0x1060)] s u4) :=
    GuestRun.bind (GuestRun.steps hst2 le_rfl htail) fun u4 _ ⟨hpc4, hnd4, hlf4, hret4⟩ =>
      GuestRun.ret (by
        have hr_all : RegsPreserved callerClob s u4 :=
          ((hr1.trans (writeHash_regsPreserved [] u1 a2) (c := [.x6, .x7]) (by decide) (by decide)).trans
            (SymState.regsPreserved (clob := []) rfl (writeHash u1 a2) _) (c := [.x6, .x7]) (by decide) (by decide)).trans
            hret4.2.1 (by decide) (by decide)
        have hm_all : MemEqOutside [(0x1600, 0x1780), (0x1040, 0x1060)] s u4 := fun a ha => by
          rw [hret4.2.2 a (by simp)]
          change (writeHash u1 a2).getMem a = _
          have haH := ha (0x1040, 0x1060) (by simp)
          have hne : ∀ o ∈ [0, 8, 16, 24], a ≠ ADDR_HOUT + W o := fun o ho heq => by
            subst heq; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;>
              (simp only [ADDR_HOUT, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at haH; omega)
          have hw_out : (writeHash u1 a2).getMem a = u1.getMem a :=
            writeHash_getMem_ne u1 a2 a
              (by rw [hu1_12]; simpa [W] using hne 0 (by simp))
              (by rw [hu1_12]; simpa [W] using hne 8 (by simp))
              (by rw [hu1_12]; simpa [W] using hne 16 (by simp))
              (by rw [hu1_12]; simpa [W] using hne 24 (by simp))
          rw [hw_out]
          exact hmem1 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact ha _ (by simp))
        exact ⟨hpc4.trans (by rw [h1_eq]), hnd4, hlf4, hr_all, hm_all⟩)
  simpa only [pure_bind, Nat.add_zero] using hrun2

/-! ### Section 3: Cold `open_pad` (`guest_open_pad_low` and `guest_open_pad_sparse`) -/

private abbrev opP (i : Nat) : Word := SG_PC_open_pad + W (4 * i)
private abbrev opC (i n : Nat) : List (BitVec 32) := (CODE_open_pad.drop i).take n

private theorem opBlock {i n : Nat} {r : Result} (b : symRun {} (opC i n) (opP i) 60 = some r)
    (len : i + n ≤ CODE_open_pad.length) (s : MachineState) (hp : s.pc = opP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (opC i n) (opP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (opP i) (opC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_open_pad i n len) s hp h hc hcold

private theorem opBlockNA {i n : Nat} {r : Result} (b : symRun { noAlias := true } (opC i n) (opP i) 60 = some r)
    (len : i + n ≤ CODE_open_pad.length) (s : MachineState) (hp : s.pc = opP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe { noAlias := true } (opC i n) (opP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (opP i) (opC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_open_pad i n len) s hp h hc hcold

shrincs_block opCheckSym := symRun {} (opC 0 2) (opP 0) 60
shrincs_block opLowJmpSym := symRun {} (opC 2 1) (opP 2) 60
shrincs_block opInitSym := symRun { noAlias := true } (opC 3 11) (opP 3) 60
shrincs_block opSaveSym := symRun {} (opC 14 3) (opP 14) 60
shrincs_block opDoneSym := symRun {} (opC 17 2) (opP 17) 60
shrincs_block opLoadSym := symRun {} (opC 19 7) (opP 19) 60
shrincs_block opClipSym := symRun {} (opC 26 1) (opP 26) 60
shrincs_block opCallSym := symRun {} (opC 27 3) (opP 27) 60
shrincs_block opLoopSym := symRun {} (opC 30 1) (opP 30) 60
shrincs_block opExitSym := symRun {} (opC 31 4) (opP 31) 60

/-- Cold `open_pad` for `l < 3`: 3 cold steps jumping to native `hyb_run_fold`. -/
theorem guest_open_pad_low (g : MachineState) (hpc : g.pc = SG_PC_open_pad)
    (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat}
    (hR : TreeT.Rt l c r a b) (hl3 : l < 3) (hc : c < htL l) (hb : start + steps ≤ htW l - 1)
    (h8 : g.getReg .x8 = W l)
    (hargs : ChainArgs g l tree lf c start steps nd) (hpre : TreeT.FoldPre g l tree c es) :
    GuestRun g (TreeT.runM l tree lf c es start steps nd) (150 + r + b * steps) steps (fun u res =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 res ∧
      Ret g u callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧
      (foldA l ≤ c → PairBlk u l tree es)) := by
  have st1 : ColdSteps g 2 2 (opCheckSym.res.toState g) :=
    opBlock opCheckSym (by decide) g (hpc.trans (by decide)) trivial
  let u1 := opCheckSym.res.toState g
  have hu1_pc : u1.pc = opP 2 := by
    simp only [u1, Result.toState_pc, opCheckSym.res, E.eval, CmpOp.eval, h8, W]
    interval_cases l <;> decide
  have st2 : ColdSteps u1 1 1 (opLowJmpSym.res.toState u1) :=
    opBlock opLowJmpSym (by decide) u1 hu1_pc trivial
  let u2 := opLowJmpSym.res.toState u1
  have hu2_pc : u2.pc = SG_PC_run_fold := rfl
  have hr12 : RegsPreserved [.x5] g u2 :=
    (SymState.regsPreserved (clob := [.x5]) rfl g _).trans (SymState.regsPreserved (clob := []) rfl u1 _) (by decide) (by decide)
  have hm12 : ∀ z, u2.getMem z = g.getMem z := fun z => rfl
  have hargs2 : ChainArgs u2 l tree lf c start steps nd :=
    ⟨⟨(hr12 _ (by decide)).trans hargs.node.1, (hr12 _ (by decide)).trans hargs.node.2.1,
      (hr12 _ (by decide)).trans hargs.node.2.2⟩,
     (hr12 _ (by decide)).trans hargs.hdr, (hr12 _ (by decide)).trans hargs.tree,
     (hr12 _ (by decide)).trans hargs.st, (hr12 _ (by decide)).trans hargs.n,
     (hr12 _ (by decide)).trans hargs.z⟩
  have hpre2 : TreeT.FoldPre u2 l tree c es := hpre.keep (rs := []) (by omega) (hr12 _ (by decide)) (fun z _ => hm12 z) (by simp)
  have hrf := hyb_run_fold u2 hu2_pc l tree lf c start steps nd es hR (by omega) hc hb hargs2 hpre2
  refine (GuestRun.steps (st1.trans st2) le_rfl hrf).mono (by omega) le_rfl fun u res ⟨hpc', hnd', hret', hpb'⟩ => ?_
  exact ⟨hpc'.trans (by rw [hr12 .x1 (by decide)]), hnd',
    ⟨hpc'.trans (by rw [hr12 .x1 (by decide)]),
     hr12.trans hret'.2.1 (by decide) (fun _ h => h),
     fun z hz => (hret'.2.2 z hz).trans (hm12 z)⟩, hpb'⟩

/-- One chunk step (`st -> st + n`) inside sparse `open_pad` (`l = 3`), starting at `opP 14` and returning to `opP 14`. -/
private theorem op_sparse_chunk {F lf c k j n : Nat} {es : List Node} {x : Node} {r a b : Nat}
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hlf : lf < htN 3) (hc : c < htL 3) (hk : k < 6) (hj : j = 8 * k) (hn : n = min 8 (42 - j))
    (hR : TreeT.Rt 3 c r a b)
    (s : MachineState) (hpc : s.pc = opP 14)
    (hsp : s.getReg .x2 = W F) (h19 : s.getReg .x19 = W (SparseAt.addr lf c k))
    (h25 : s.getReg .x25 = W j)
    (hhdr : s.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0)
    (hnd : NodeRegs s .x10 .x11 .x12 x)
    (hpre : TreeT.FoldPre s 3 0 c es) :
    GuestRun s (TreeT.runM 3 0 lf c es j n x) (600 + r + b * n) n (fun u y =>
      u.pc = opP 14 ∧
      u.getReg .x19 = W (SparseAt.addr lf c (k + 1)) ∧
      u.getReg .x25 = W (j + n) ∧
      NodeRegs u .x10 .x11 .x12 y ∧
      Nd u (SparseAt.addr lf c k) x ∧
      (foldA 3 ≤ c → PairBlk u 3 0 es) ∧
      Fr (.x19 :: .x25 :: callerClob)
        [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)] s u) := by
  have hbnd := SparseAt.bounds hlf hc (show k < 7 by omega)
  have ha_lo : SparseAt.addr lf c k < 0xfd0000 := by unfold SparseAt.addr at *; omega
  have ha_al : SparseAt.addr lf c k % 8 = 0 := by omega
  have h1 : ColdSteps s 3 3 (opSaveSym.res.toState s) :=
    opBlock opSaveSym (by decide) s hpc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, opSaveSym.res, h19, W, bv_ofNat_add]
      refine ⟨?_, ?_, ?_⟩ <;> exact safe8 (by omega) (by omega) (Or.inl (by omega)))
  let u1 := opSaveSym.res.toState s
  have hm1 := store3 (s := s) (t := u1) (a := SparseAt.addr lf c k) (nd := x) (fun _ => rfl)
    (by omega) (by ev [h19, W, bv_ofNat_add, Nat.add_zero]) (by ev [h19, W, bv_ofNat_add])
    (by ev [h19, W, bv_ofNat_add]) hnd.1 hnd.2.1 hnd.2.2
  have h2 : ColdSteps u1 2 2 (opDoneSym.res.toState u1) :=
    opBlock opDoneSym (by decide) u1 rfl trivial
  let u2 := opDoneSym.res.toState u1
  have hu1_25 : u1.getReg .x25 = W j := h25
  have hu2_25 : u2.getReg .x25 = W j := h25
  have hu2_5 : u2.getReg .x5 = 42#64 := rfl
  have hu2_sp : u2.getReg .x2 = W F := hsp
  have hu2_pc : u2.pc = opP 19 := by
    ev [u2, opDoneSym.res, hu1_25, W]
    subst hj; interval_cases k <;> decide
  have h3 : ColdSteps u2 7 7 (opLoadSym.res.toState u2) :=
    opBlock opLoadSym (by decide) u2 hu2_pc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, opLoadSym.res, hu2_sp, W, bv_ofNat_add]
      exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let u3 := opLoadSym.res.toState u2
  have hu3_pc : u3.pc = if 42 - j < 8 then opP 27 else opP 26 := by
    ev [u3, opLoadSym.res, hu2_5, hu2_25, W]
    subst hj; interval_cases k <;> decide
  have hu3_13 : u3.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := by
    have hmem_stk : u2.getMem (W (F + 112)) = s.getMem (W (F + 112)) :=
      hm1.2 _ (by simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]; unfold SparseAt.addr VM_HI at *; omega)
    ev [u3, opLoadSym.res, hu2_sp, W, bv_ofNat_add]
    exact hmem_stk.trans hhdr
  have hu3_16 : u3.getReg .x16 = W (42 - j) := by
    ev [u3, opLoadSym.res, hu2_5, hu2_25, W]; subst hj; interval_cases k <;> decide
  have hclip : ∃ u4 m, m ≤ 1 ∧ ColdSteps u3 m m u4 ∧ u4.pc = opP 27 ∧
      u4.getReg .x16 = W n ∧ Fr [.x16] [] u3 u4 := by
    by_cases hlt : 42 - j < 8
    · rw [if_pos hlt] at hu3_pc
      exact ⟨u3, 0, by decide, PSteps.refl _, hu3_pc, by rw [hu3_16, hn, Nat.min_eq_right (by omega)], Fr.refl ..⟩
    · rw [if_neg hlt] at hu3_pc
      exact ⟨_, 1, le_rfl, opBlock opClipSym (by decide) u3 hu3_pc trivial, rfl,
        by rw [hn, Nat.min_eq_left (by omega)]; rfl, frR rfl rfl _⟩
  obtain ⟨u4, m, hm_le, h4, hu4_pc, hu4_16, hf4⟩ := hclip
  have h5 : ColdSteps u4 3 3 (opCallSym.res.toState u4) :=
    opBlock opCallSym (by decide) u4 hu4_pc trivial
  let u5 := opCallSym.res.toState u4
  have hpre_st : ColdSteps s (15 + m) (15 + m) u5 :=
    PSteps.of_eq ((((h1.trans h2).trans h3).trans h4).trans h5) (by omega) (by omega)
  have hfr_pre0 : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x19, .x25] [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24)] s u5 := by
    have f1 : Fr [] [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24)] s u1 := ⟨SymState.regsPreserved rfl _ _, hm1.2⟩
    have f2 : Fr [.x5] [] u1 u2 := frR rfl rfl _
    have f3 : Fr [.x6, .x13, .x14, .x15, .x16, .x17] [] u2 u3 := frR rfl rfl _
    have f5 : Fr [.x1, .x19, .x25] [] u4 u5 := frR rfl rfl _
    exact ((f1.weaken (by decide) (FtsOwn.Sub.refl _)).trans
      ((f2.weaken (by decide) (by simp [FtsOwn.Sub])).trans
      ((f3.weaken (by decide) (by simp [FtsOwn.Sub])).trans
      ((hf4.weaken (by decide) (by simp [FtsOwn.Sub])).trans
      (f5.weaken (by decide) (by simp [FtsOwn.Sub]))))))
  have hfr_pre : Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24)] s u5 :=
    hfr_pre0.weaken (by decide) (FtsOwn.Sub.refl _)
  have hu5_pc : u5.pc = SG_PC_run_fold := rfl
  have hu5_ra : u5.getReg .x1 = opP 30 := rfl
  have hu5_19 : u5.getReg .x19 = W (SparseAt.addr lf c (k + 1)) := by
    have h4_19 : u4.getReg .x19 = W (SparseAt.addr lf c k) := (hf4.1 _ (by decide)).trans h19
    ev [u5, opCallSym.res, h4_19, W, bv_ofNat_add, SparseAt.addr]; congr 1; try omega
  have hu5_25 : u5.getReg .x25 = W (j + n) := by
    have h4_25 : u4.getReg .x25 = W j := (hf4.1 _ (by decide)).trans h25
    ev [u5, opCallSym.res, h4_25, hu4_16, W, bv_ofNat_add]
  have hu5_args : ChainArgs u5 3 0 lf c j n x := by
    have h4_13 : u4.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (hf4.1 _ (by decide)).trans hu3_13
    have h4_14 : u4.getReg .x14 = 0#64 := (hf4.1 _ (by decide)).trans rfl
    have h4_15 : u4.getReg .x15 = W j := (hf4.1 _ (by decide)).trans (by ev [u3, opLoadSym.res, hu2_25, BitVec.add_zero])
    have h4_17 : u4.getReg .x17 = 0#64 := (hf4.1 _ (by decide)).trans rfl
    exact ⟨⟨(hfr_pre0.1 _ (by decide)).trans hnd.1, (hfr_pre0.1 _ (by decide)).trans hnd.2.1,
        (hfr_pre0.1 _ (by decide)).trans hnd.2.2⟩,
      h4_13, h4_14, h4_15, hu4_16, h4_17⟩
  have hu5_pre : TreeT.FoldPre u5 3 0 c es :=
    hpre.keep (by decide) (hfr_pre0.1 _ (by decide)) hfr_pre0.2 (by simp; unfold SparseAt.addr; omega)
  have hrf := hyb_run_fold u5 hu5_pc 3 0 lf c j n x es hR (by decide) hc (by change j + n ≤ 42; omega) hu5_args hu5_pre
  refine (GuestRun.andThen (c := 1) (GuestRun.steps hpre_st le_rfl hrf) fun u6 y ⟨hpc6, hnd6, hret6, hpb6⟩ => ?_).mono
    (by omega) le_rfl (fun _ _ h => h)
  have hu6_pc : u6.pc = opP 30 := hpc6.trans (by rw [hu5_ra]; decide)
  have h6 : ColdSteps u6 1 1 (opLoopSym.res.toState u6) := opBlock opLoopSym (by decide) u6 hu6_pc trivial
  let u7 := opLoopSym.res.toState u6
  have hf6 : Fr callerClob [(0x1000, 0x1060), (0x3600, 0x38d0)] u5 u6 := ⟨hret6.2.1, hret6.2.2⟩
  have hf7 : Fr [] [] u6 u7 := frR rfl rfl _
  have hfr_all : Fr (.x19 :: .x25 :: callerClob)
      [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)] s u7 :=
    (hfr_pre.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
      ((hf6.weaken (by decide) (by simp [FtsOwn.Sub])).trans
       (hf7.weaken (by decide) (by simp [FtsOwn.Sub])))
  have hm_u1_u7 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] u1 u7 := fun z hz =>
    (hret6.2.2 z hz).trans (hf4.2 z (by simp))
  refine ⟨u7, 1, le_rfl, h6, rfl,
    (hret6.2.1 _ (by decide)).trans hu5_19,
    (hret6.2.1 _ (by decide)).trans hu5_25,
    hnd6,
    hm1.1.frame hm_u1_u7 (by omega) (by simp; unfold SparseAt.addr; omega),
    fun hge => TreeT.pairKeep (by decide) (hpb6 hge) hf7.2 (by simp),
    hfr_all⟩

/-- Cold `open_pad` for `l = 3` (`Sparse.saveM`): runs all 6 chunks, stores all 7 sparse checkpoints, and returns. -/
theorem guest_open_pad_sparse {F lf c : Nat} {es : List Node} {x : Node} {r a b : Nat}
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hlf : lf < htN 3) (hc : c < htL 3) (hR : TreeT.Rt 3 c r a b)
    (g : MachineState) (hpc : g.pc = SG_PC_open_pad)
    (hsp : g.getReg .x2 = W F) (h8 : g.getReg .x8 = 3#64) (h18 : g.getReg .x18 = W lf)
    (h27 : g.getReg .x27 = W c) (h13 : g.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0)
    (hnd : NodeRegs g .x10 .x11 .x12 x) (hpre : TreeT.FoldPre g 3 0 c es) :
    GuestRun g (Sparse.saveM (TreeT.runM 3 0 lf c es) x) (4800 + 6 * r + b * 42) 42 (fun u res =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧
      NodeRegs u .x10 .x11 .x12 res.1 ∧
      u.getReg .x19 = 0#64 ∧
      (∀ k < 7, Nd u (SparseAt.addr lf c k) (res.2.getD k 0)) ∧
      (foldA 3 ≤ c → PairBlk u 3 0 es) ∧
      Fr (.x19 :: callerClob)
        [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] g u) := by
  have st1 : ColdSteps g 2 2 (opCheckSym.res.toState g) := opBlock opCheckSym (by decide) g (hpc.trans (by decide)) trivial
  let u1 := opCheckSym.res.toState g
  have hu1_pc : u1.pc = opP 3 := by ev [u1, opCheckSym.res, h8]; decide
  have hu1_sp : u1.getReg .x2 = W F := hsp
  have hu1_18 : u1.getReg .x18 = W lf := h18
  have hu1_27 : u1.getReg .x27 = W c := h27
  have hu1_13 : u1.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := h13
  have st2 : ColdSteps u1 11 17 (opInitSym.res.toState u1) :=
    opBlockNA opInitSym (by decide) u1 hu1_pc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, opInitSym.res, hu1_sp, W, bv_ofNat_add]
      refine ⟨safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)),
              safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)),
              safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))⟩)
  let s0 := opInitSym.res.toState u1
  have hst0 : ColdSteps g 13 19 s0 := st1.trans st2
  have hq : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → W (F + i) ≠ W (F + j) := fun i j hi hj hij => by
    rw [ne_eq, W, W, ofNat_inj (by omega) (by omega)]; omega
  have hm0 : MemEqOutside [(F + 104, F + 128)] g s0 := by
    apply SymState.memEqOutside u1 _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [opInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, hu1_sp, W, bv_ofNat_add, BitVec.toNat_ofNat] at h0 <;> omega
  have hr0 : RegsPreserved [.x5, .x6, .x19, .x25] g s0 :=
    (SymState.regsPreserved (clob := [.x5]) rfl g _).trans (SymState.regsPreserved (clob := [.x5, .x6, .x19, .x25]) rfl u1 _) (by decide) (by decide)
  have hs0_pc : s0.pc = opP 14 := rfl
  have hs0_sp : s0.getReg .x2 = W F := (hr0 _ (by decide)).trans hsp
  have hs0_19 : s0.getReg .x19 = W (SparseAt.addr lf c 0) := by
    ev [s0, opInitSym.res, hu1_18, hu1_27, W, SparseAt.addr, bv_ofNat_mul, bv_ofNat_add]; congr 1; omega
  have hs0_25 : s0.getReg .x25 = W 0 := rfl
  have hs0_ra : s0.getMem (W (F + 104)) = g.getReg .x1 := by
    simp only [s0, Result.toState_getMem, opInitSym.res, memEval, Addr.eval, E.eval, hu1_sp, W, bv_ofNat_add]
    simp [hq]; rfl
  have hs0_hdr : s0.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := by
    simp only [s0, Result.toState_getMem, opInitSym.res, memEval, Addr.eval, E.eval, hu1_sp, W, bv_ofNat_add]
    simp [hq, hu1_13]
  have hs0_25sv : s0.getMem (W (F + 120)) = g.getReg .x25 := by
    simp only [s0, Result.toState_getMem, opInitSym.res, memEval, Addr.eval, E.eval, hu1_sp, W, bv_ofNat_add, if_true]
    rfl
  have hs0_nd : NodeRegs s0 .x10 .x11 .x12 x :=
    ⟨(hr0 _ (by decide)).trans hnd.1, (hr0 _ (by decide)).trans hnd.2.1, (hr0 _ (by decide)).trans hnd.2.2⟩
  have hs0_pre : TreeT.FoldPre s0 3 0 c es := hpre.keep (by decide) (hr0 _ (by decide)) hm0 (by simp; unfold VM_HI at hFlo; omega)
  have hrow_sub : ∀ k < 7, FtsOwn.Sub [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)]
      [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] := fun k hk => by
    simp [FtsOwn.Sub, SparseAt.addr]; omega
  -- Helper to chain one chunk while preserving earlier slots & stack saves
  have keep_stk : ∀ {u v : MachineState} {k : Nat}, k < 6 →
      Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)] u v →
      (∀ o < 24, v.getMem (W (F + 104 + o)) = u.getMem (W (F + 104 + o))) := fun {u v k} hk hf o ho => by
    have hbnd := SparseAt.bounds hlf hc (show k < 7 by omega)
    exact hf.2 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W, BitVec.toNat_ofNat]; unfold SparseAt.addr VM_HI at *; omega)
  have keep_nd : ∀ {u v : MachineState} {k m : Nat} {z : Node}, k < 6 → m < k → Nd u (SparseAt.addr lf c m) z →
      Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)] u v →
      Nd v (SparseAt.addr lf c m) z := fun {u v k m z} hk hm hndm hf => by
    have hbnd := SparseAt.bounds hlf hc (show m < 7 by omega)
    exact hndm.frame hf.2 (by omega) (by simp [SparseAt.addr]; omega)
  have step_pre : ∀ {u v : MachineState} {k : Nat}, k < 6 → TreeT.FoldPre u 3 0 c es →
      (foldA 3 ≤ c → PairBlk v 3 0 es) →
      Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c k, SparseAt.addr lf c k + 24), (0x1000, 0x1060), (0x3600, 0x38d0)] u v →
      TreeT.FoldPre v 3 0 c es := fun {u v k} hk hpu hpb hf hc' => by
    obtain ⟨h1, h2⟩ := hpu hc'
    refine ⟨h1, ?_⟩
    split_ifs at h2 ⊢
    · exact TreeT.endsKeep (by decide) h2 (hf.1 _ (by decide)) hf.2 (by
        have hbnd := SparseAt.bounds hlf hc (show k < 7 by omega)
        simp; unfold SparseAt.addr; omega)
    · exact hpb hc'
  -- Run the 6 chunks of Sparse.saveM
  unfold Sparse.saveM
  have c0 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 0) (j := 0) (n := 8) (by decide) rfl rfl hR s0 hs0_pc hs0_sp hs0_19 hs0_25 hs0_hdr hs0_nd hs0_pre
  refine (GuestRun.steps hst0 (by decide)
    (GuestRun.bind (K' := 5 * 600 + 5 * r + b * 34 + 30 * 9) (B' := 34) c0 fun s1 a ⟨p1, r19_1, r25_1, nd1, nd0_1, pb1, fr1⟩ =>
    let sp1 : s1.getReg .x2 = W F := (fr1.1 _ (by decide)).trans hs0_sp
    let hdr1 : s1.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (keep_stk (by decide) fr1 8 (by decide)).trans hs0_hdr
    let pre1 := step_pre (by decide) hs0_pre pb1 fr1
    let c1 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 1) (j := 8) (n := 8) (by decide) rfl rfl hR s1 p1 sp1 r19_1 r25_1 hdr1 nd1 pre1
    (GuestRun.bind (K' := 4 * 600 + 4 * r + b * 26 + 30 * 9) (B' := 26) c1 fun s2 b_nd ⟨p2, r19_2, r25_2, nd2, nd1_2, pb2, fr2⟩ =>
    let sp2 : s2.getReg .x2 = W F := (fr2.1 _ (by decide)).trans sp1
    let hdr2 : s2.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (keep_stk (by decide) fr2 8 (by decide)).trans hdr1
    let pre2 := step_pre (by decide) pre1 pb2 fr2
    let c2 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 2) (j := 16) (n := 8) (by decide) rfl rfl hR s2 p2 sp2 r19_2 r25_2 hdr2 nd2 pre2
    (GuestRun.bind (K' := 3 * 600 + 3 * r + b * 18 + 30 * 9) (B' := 18) c2 fun s3 cc ⟨p3, r19_3, r25_3, nd3, nd2_3, pb3, fr3⟩ =>
    let sp3 : s3.getReg .x2 = W F := (fr3.1 _ (by decide)).trans sp2
    let hdr3 : s3.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (keep_stk (by decide) fr3 8 (by decide)).trans hdr2
    let pre3 := step_pre (by decide) pre2 pb3 fr3
    let c3 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 3) (j := 24) (n := 8) (by decide) rfl rfl hR s3 p3 sp3 r19_3 r25_3 hdr3 nd3 pre3
    (GuestRun.bind (K' := 2 * 600 + 2 * r + b * 10 + 30 * 9) (B' := 10) c3 fun s4 d ⟨p4, r19_4, r25_4, nd4, nd3_4, pb4, fr4⟩ =>
    let sp4 : s4.getReg .x2 = W F := (fr4.1 _ (by decide)).trans sp3
    let hdr4 : s4.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (keep_stk (by decide) fr4 8 (by decide)).trans hdr3
    let pre4 := step_pre (by decide) pre3 pb4 fr4
    let c4 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 4) (j := 32) (n := 8) (by decide) rfl rfl hR s4 p4 sp4 r19_4 r25_4 hdr4 nd4 pre4
    (GuestRun.bind (K' := 600 + r + b * 2 + 30 * 9) (B' := 2) c4 fun s5 e ⟨p5, r19_5, r25_5, nd5, nd4_5, pb5, fr5⟩ =>
    let sp5 : s5.getReg .x2 = W F := (fr5.1 _ (by decide)).trans sp4
    let hdr5 : s5.getMem (W (F + 112)) = packHdr0 0 KIND_F_HT 3 lf c 0 0 := (keep_stk (by decide) fr5 8 (by decide)).trans hdr4
    let pre5 := step_pre (by decide) pre4 pb5 fr5
    let c5 := op_sparse_chunk hF8 hFlo hFhi hlf hc (k := 5) (j := 40) (n := 2) (by decide) rfl rfl hR s5 p5 sp5 r19_5 r25_5 hdr5 nd5 pre5
    (GuestRun.bind (K' := 30 * 9) (B' := 0) c5 fun s6 y ⟨p6, r19_6, r25_6, nd6, nd5_6, pb6, fr6⟩ => by
      have hbnd6 := SparseAt.bounds hlf hc (by decide : 6 < 7)
      have r19_6' : s6.getReg .x19 = W (SparseAt.addr lf c 6) := r19_6
      have hsave6 : ColdSteps s6 3 3 (opSaveSym.res.toState s6) :=
        opBlock opSaveSym (by decide) s6 p6 (by
          ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, opSaveSym.res, r19_6', W, bv_ofNat_add]
          refine ⟨?_, ?_, ?_⟩ <;> exact safe8 (by omega) (by omega) (Or.inl (by unfold SparseAt.addr at *; omega)))
      let s7 := opSaveSym.res.toState s6
      have hm6 := store3 (s := s6) (t := s7) (a := SparseAt.addr lf c 6) (nd := y) (fun _ => rfl)
        (by omega) (by ev [r19_6', W, bv_ofNat_add, Nat.add_zero]) (by ev [r19_6', W, bv_ofNat_add])
        (by ev [r19_6', W, bv_ofNat_add]) nd6.1 nd6.2.1 nd6.2.2
      have hdone6 : ColdSteps s7 2 2 (opDoneSym.res.toState s7) := opBlock opDoneSym (by decide) s7 rfl trivial
      let s8 := opDoneSym.res.toState s7
      have hs7_25 : s7.getReg .x25 = W 42 := r25_6
      have hs8_pc : s8.pc = opP 31 := by ev [s8, opDoneSym.res, hs7_25, W]; decide
      have sp6 : s6.getReg .x2 = W F := (fr6.1 _ (by decide)).trans sp5
      have sp8 : s8.getReg .x2 = W F := sp6
      have hexit : ColdSteps s8 4 4 (opExitSym.res.toState s8) :=
        opBlock opExitSym (by decide) s8 hs8_pc (by
          ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, opExitSym.res, sp8, W, bv_ofNat_add]
          exact ⟨safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)),
                 safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))⟩)
      let sf := opExitSym.res.toState s8
      have hstk_s6 : ∀ o < 24, s6.getMem (W (F + 104 + o)) = s0.getMem (W (F + 104 + o)) := fun o ho =>
        (keep_stk (by decide) fr6 o ho).trans ((keep_stk (by decide) fr5 o ho).trans
          ((keep_stk (by decide) fr4 o ho).trans ((keep_stk (by decide) fr3 o ho).trans
            ((keep_stk (by decide) fr2 o ho).trans (keep_stk (by decide) fr1 o ho)))))
      have hstk_s7 : ∀ o < 24, s7.getMem (W (F + 104 + o)) = s0.getMem (W (F + 104 + o)) := fun o ho =>
        (hm6.2 _ (by simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]; unfold SparseAt.addr VM_HI at *; omega)).trans (hstk_s6 o ho)
      have hfr_all_25 : Fr (.x19 :: .x25 :: callerClob)
          [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] g sf := by
        have f0 : Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] g s0 :=
          ⟨hr0.mono (by decide), fun z hz => hm0 z (fun r hr => by rw [List.mem_singleton.mp hr]; exact hz _ (by simp))⟩
        have fr6_7 : RegsPreserved [.x1, .x5, .x19, .x25] s6 sf :=
          ((SymState.regsPreserved (clob := []) rfl s6 _).trans (SymState.regsPreserved (clob := [.x5]) rfl s7 _) (c := [.x5]) (by decide) (by decide)).trans
            (SymState.regsPreserved (clob := [.x1, .x19, .x25]) rfl s8 _) (by decide) (by decide)
        have f6' : Fr (.x19 :: .x25 :: callerClob) [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] s6 sf :=
          ⟨fr6_7.mono (by decide),
           fun z hz => hm6.2 z (fun r hr => by rw [List.mem_singleton.mp hr]; have := hz _ List.mem_cons_self; simp [SparseAt.addr] at this ⊢; omega)⟩
        exact ((((((f0.trans (fr1.weaken (fun _ h => h) (hrow_sub 0 (by decide)))).trans
          (fr2.weaken (fun _ h => h) (hrow_sub 1 (by decide)))).trans
          (fr3.weaken (fun _ h => h) (hrow_sub 2 (by decide)))).trans
          (fr4.weaken (fun _ h => h) (hrow_sub 3 (by decide)))).trans
          (fr5.weaken (fun _ h => h) (hrow_sub 4 (by decide)))).trans
          (fr6.weaken (fun _ h => h) (hrow_sub 5 (by decide)))).trans f6'
      have h25_rest : sf.getReg .x25 = g.getReg .x25 := by
        change s7.getMem (s6.getReg .x2 + 120#64) = _
        rw [sp6, show W F + 120#64 = W (F + 104 + 16) from by rw [W, bv_ofNat_add]]
        exact (hstk_s7 16 (by decide)).trans hs0_25sv
      have hfr_final : Fr (.x19 :: callerClob)
          [(SparseAt.addr lf c 0, SparseAt.addr lf c 0 + 224), (F + 104, F + 128), (0x1000, 0x1060), (0x3600, 0x38d0)] g sf :=
        ⟨fun reg hreg => by
           by_cases h25 : reg = .x25
           · subst h25; exact h25_rest
           · exact hfr_all_25.1 reg (by simp_all),
         hfr_all_25.2⟩
      have hsf_pc : sf.pc = g.getReg .x1 &&& ~~~1#64 := by
        change (s7.getMem (s6.getReg .x2 + 104#64)) &&& ~~~1#64 = _
        rw [sp6, show W F + 104#64 = W (F + 104 + 0) from by simp [W, bv_ofNat_add]]
        rw [(hstk_s7 0 (by decide)).trans hs0_ra]
      have hnd_all : ∀ k < 7, Nd sf (SparseAt.addr lf c k) (([x, a, b_nd, cc, d, e, y]).getD k 0) := by
        have knd : ∀ {m : Nat} {z : Node}, m < 6 → Nd s6 (SparseAt.addr lf c m) z → Nd sf (SparseAt.addr lf c m) z := fun {m z} hm hnm =>
          hnm.frame hm6.2 (by have := SparseAt.bounds hlf hc (show m < 7 by omega); omega) (by simp [SparseAt.addr]; omega)
        intro k hk
        interval_cases k
        · exact knd (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) nd0_1 fr2) fr3) fr4) fr5) fr6)
        · exact knd (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) nd1_2 fr3) fr4) fr5) fr6)
        · exact knd (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) nd2_3 fr4) fr5) fr6)
        · exact knd (by decide) (keep_nd (by decide) (by decide) (keep_nd (by decide) (by decide) nd3_4 fr5) fr6)
        · exact knd (by decide) (keep_nd (by decide) (by decide) nd4_5 fr6)
        · exact knd (by decide) nd5_6
        · exact hm6.1
      refine (GuestRun.steps ((hsave6.trans hdone6).trans hexit) le_rfl (GuestRun.ret ?_)).mono (by omega) le_rfl (fun _ _ h => h)
      exact ⟨hsf_pc, nd6, rfl, hnd_all,
        fun hge => TreeT.pairKeep (by decide) (pb6 hge) hm6.2 (by simp; unfold SparseAt.addr; omega),
        hfr_final⟩).mono (by omega) (by omega) (fun _ _ h => h)).mono (by omega) (by omega) (fun _ _ h => h)).mono (by omega) (by omega) (fun _ _ h => h)).mono (by omega) (by omega) (fun _ _ h => h)).mono (by omega) (by omega) (fun _ _ h => h))).mono (by omega) (by decide) (fun _ _ h => h)

end ShrincsGolfCandidate.S2769.Machine.TreeCold
