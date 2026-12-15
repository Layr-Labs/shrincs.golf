import ShrincsGolfCandidate.Match.Machine.TreeColdLeaf
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.HtSignSearch

set_option Elab.async false

/-!
# Guest-VM `ht_tree` Proofs (`TreeColdTree.lean`, PR 898 port)

Cold guest `CODE_ht_tree` (`SG_PC_ht_tree = 0x233c`) for trees 0..2 (PR 898 `HtTreeU` as cold guest code):
- `hyb_coefs_g`: native `NAT_PC_coefs` (`idx 1014`)
- `guest_ht_tree_u`: `htTreeU fullUP seed l tree opn tr lf cr` (leaves stage their ends; leaf `opn` is recorded),
  given `Trace.TraceD` and the native search as `ColdMsU Km`.
- `guest_ht_tree_3`: the top tree (`Sparse.treeM searchP seed`): staged ends + sparse checkpoints, search as `ColdMs3 K3`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.TreeCold

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolfCandidate.S2795.Machine.TreeT (Saved below_sp)
open ShrincsGolfCandidate.S2769.Machine.TreeT
open FtsOwn

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

-- NATFIELD-VAR
variable [hFN : Fact NatField]
include hFN

private theorem guestAndThen {α : Type} {s : MachineState} {K B c : Nat}
    {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop}
    (h : GuestRun s p K B P) (h' : ∀ t a, P t a → ∃ u k cy, k ≤ cy ∧ cy ≤ c ∧ ColdSteps t k cy u ∧ Q u a) :
    GuestRun s p (K + 30 * c) B Q := by
  have h2 : GuestRun s (p >>= pure) (K + 30 * c) (B + 0) Q := GuestRun.bind h fun t a ha => by
    obtain ⟨u, k, cy, hkc, hcy, hs, hq⟩ := h' t a ha
    exact (GuestRun.steps hs hkc (GuestRun.ret hq)).mono (by omega) le_rfl (fun _ _ x => x)
  rwa [bind_pure] at h2

/-! ### Section 1: Safe-Memory Lifts & Native Hot-Call Wrappers -/

private theorem nodeAt_safe_l {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + W o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

private theorem coefAt_safe_l {s t : MachineState} {a : Word} {cs : List Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : CBuf a) (hcs : CoefAt s a cs) : CoefAt t a cs := by
  have halo : a.toNat ≤ 0x6400 := by rcases ha with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, ?_⟩
  · apply nodeAt_safe_l hmem _ (hcs.mem i hi)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega
  · have hsf : SafeWord (a + 800#64) := Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega)
    exact (hmem _ hsf).trans hcs.last

/-- 1-way native call to `NAT_PC_coefs` (`idx 1014`, `SG_PC_mulmod + FIELD_coefs = 0x1fd8`). -/
theorem hyb_coefs_g (g : MachineState) (hpc : g.pc = SG_PC_mulmod + FIELD_coefs)
    (seed : BitVec 128) (l tree grp : Nat) (dst : Word) (hl : l < 4) (hg : grp < nGrps l) (hdst : CBuf dst)
    (hsp : StackOK g 80) (hvm_sp : VM_HI + 80 ≤ (g.getReg .x2).toNat) (hseed : SkSeedInMem g seed)
    (ha0 : g.getReg .x10 = W l) (ha1 : g.getReg .x11 = W tree)
    (ha2 : g.getReg .x12 = W grp) (ha3 : g.getReg .x13 = W (htN l)) (ha4 : g.getReg .x14 = dst) :
    GuestRun g (coefsM seed l tree grp) 210060 13 (fun u cs =>
      Ret g u callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] ∧
      CoefAt u dst cs ∧ cs.length = grpCoefs l grp) := by
  refine (HybRun.of_nat_sim (idx := 1014) (npc := NAT_PC_coefs) (m := 210000)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have hseed_n : SkSeedInMem h_nat seed :=
    ⟨(h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.1,
     (h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.2⟩
  have hrun := coefs_spec hFN.out h_nat (hnpc.trans (by decide)) seed l tree grp dst hl hg hdst
    (by rwa [StackOK, hsp_eq]) hseed_n
    ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
    ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
    ((hregs .x14 (by decide)).trans ha4)
  refine hrun.conseq le_rfl fun h_ret cs c ⟨hret, hco, hlen, hcost⟩ _ => ?_
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hdst_lo : dst.toNat + 808 ≤ VM_LO := by
    have : dst.toNat ≤ 0x6400 := by rcases hdst with rfl | rfl | rfl <;> decide
    unfold VM_LO; omega
  have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; unfold VM_LO; decide
    · left; unfold VM_LO; decide
    · left; exact hdst_lo
    · right; simp only [stk, hsp_eq]; omega)
  have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] := by
    simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
  refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
    ⟨⟨hret_g, coefAt_safe_l (fun w hw => natPostGuest_getMem_safe hw) hdst hco, hlen⟩,
      by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩

/-! ### Section 2: Cold `CODE_ht_tree` Straight-Line Blocks (`87w` @ `SG_PC_ht_tree = 0x233c`) -/

private abbrev trP (i : Nat) : Word := SG_PC_ht_tree + W (4 * i)
private abbrev trC (i n : Nat) : List (BitVec 32) := (CODE_ht_tree.drop i).take n

private theorem trBlock {i n : Nat} {r : Result} (b : symRun {} (trC i n) (trP i) 60 = some r)
    (len : i + n ≤ CODE_ht_tree.length) (s : MachineState) (hp : s.pc = trP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (trC i n) (trP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (trP i) (trC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_tree i n len) s hp h hc hcold

private theorem trBlockNA {i n : Nat} {r : Result} (b : symRun { noAlias := true } (trC i n) (trP i) 60 = some r)
    (len : i + n ≤ CODE_ht_tree.length) (s : MachineState) (hp : s.pc = trP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe { noAlias := true } (trC i n) (trP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (trP i) (trC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_tree i n len) s hp h hc hcold

shrincs_block trProlSym := symRun { noAlias := true } (trC 0 20) (trP 0) 60
shrincs_block trASym    := symRun {} (trC 20 3) (trP 20) 60
shrincs_block trBSym    := symRun {} (trC 23 4) (trP 23) 60
shrincs_block trCSym    := symRun {} (trC 27 6) (trP 27) 60
shrincs_block trDSym    := symRun {} (trC 33 1) (trP 33) 60
shrincs_block trESym    := symRun {} (trC 34 6) (trP 34) 60
shrincs_block trFSym    := symRun {} (trC 40 2) (trP 40) 60
shrincs_block trGSym    := symRun {} (trC 42 1) (trP 42) 60
shrincs_block trHSym    := symRun {} (trC 43 8) (trP 43) 60
shrincs_block trRSym    := symRun {} (trC 51 1) (trP 51) 60
shrincs_block trSSym    := symRun {} (trC 67 3) (trP 67) 60
shrincs_block trTSym    := symRun {} (trC 70 4) (trP 70) 60
shrincs_block trExitSym := symRun {} (trC 74 13) (trP 74) 60

private theorem tr_prol {F l tree H M : Nat} {pr op : Word} (s : MachineState)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = W (F + 112))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree) (ha2 : s.getReg .x12 = W H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = W M) :
    ∃ t, ColdSteps s 20 20 t ∧ t.pc = trP 20 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (W (F + 96)) = s.getReg .x16 := by
  obtain ⟨e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96⟩ := treeFrame F
  have h1 : ColdSteps s 20 20 (trProlSym.res.toState s) :=
    trBlockNA trProlSym (by decide) s (hpc.trans (by decide)) (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trProlSym.res, hsp, W,
          e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let t := trProlSym.res.toState s
  have hmem : MemEqOutside [(F, F + 112)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [trProlSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, hsp, W, e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96, BitVec.toNat_ofNat] at h0 <;> omega
  have hsaved : Saved treeSave F s t := by
    intro p hp
    simp only [treeSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [t, Result.toState_getMem, trProlSym.res, memEval, Addr.eval, E.eval, hsp, W,
        e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
      memw)
  have htab : t.getMem (W (F + 96)) = s.getReg .x16 := by
    simp only [t, Result.toState_getMem, trProlSym.res, memEval, Addr.eval, E.eval, hsp, W,
      e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
    memw
  refine ⟨t, h1, rfl, (SymState.regsPreserved (clob := [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]) rfl s _).mono (by decide),
    hmem, ⟨by ev [t, trProlSym.res, hsp, W, e0, Nat.add_zero], ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, hsaved, htab⟩

private theorem tr_exit {F : Nat} (s : MachineState) (hpc : s.pc = trP 74)
    (hsp : s.getReg .x2 = W F) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = s.getMem (W F) &&& ~~~1#64 ∧
      RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = W (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (W (F + p.2)) := by
  have h1 : ColdSteps s 13 13 (trExitSym.res.toState s) :=
    trBlock trExitSym (by decide) s hpc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trExitSym.res, hsp, W, BitVec.add_zero, bv_ofNat_add]
      repeat first
        | constructor
        | exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let t := trExitSym.res.toState s
  refine ⟨t, h1,
    by simp only [t, Result.toState_pc, trExitSym.res, E.eval, BinOp.eval, hsp, W, BitVec.add_zero]; rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by simp only [t, Result.toState_getReg, trExitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, W, bv_ofNat_add], ?_⟩
  intro p hp
  simp only [treeSave, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [t, Result.toState_getReg, trExitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, W, BitVec.add_zero, bv_ofNat_add, Nat.add_zero]

private theorem tr_A {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 20)
    (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, ColdSteps s 3 6 t ∧ t.pc = (if i % 12 = 0 then trP 23 else trP 33) ∧
      RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, trBlock trASym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  ev [trASym.res, h.r22, rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; decide
  · have hne : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by decide) h0)
    rw [hne, if_neg h0]; decide

private theorem tr_B {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 23)
    (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, ColdSteps s 4 10 t ∧ t.pc = (if W (i / 12) = rv64_divu pr 12#64 then trP 33 else trP 27) ∧
      RegsPreserved [.x5, .x12, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x12 = W (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (W i) 12#64 = W (i / 12) := rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, trBlock trBSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by ev [trBSym.res, h.r22, h6, e], rfl⟩
  ev [trBSym.res, h.r22, h.r19, h6, e]
  by_cases h0 : W (i / 12) = rv64_divu pr 12#64
  · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; decide
  · rw [if_neg h0, if_neg (fun h' => h0 (beq_iff_eq.mp h'))]; decide

private theorem tr_C {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 27)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x1 = trP 33 ∧
      RegsPreserved [.x1, .x10, .x11, .x13, .x14, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W tree ∧ t.getReg .x13 = W (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  refine ⟨_, trBlock trCSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trCSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))),
    by simp only [Result.toState_pc, trCSym.res, E.eval]; decide, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    h.r8, h.r9, by ev [trCSym.res, h.r21, hm.m8],
    by ev [trCSym.res, h23]; decide, by ev [trCSym.res, h23]; decide⟩

private theorem tr_D {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 33)
    (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if W i = pr then trP 34 else trP 40) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, trBlock trDSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [trDSym.res, h.r22, h.r19]
  by_cases h0 : W i = pr
  · rw [if_pos h0, if_neg (fun h' => bne_iff_ne.mp h' h0)]; decide
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; decide

private theorem tr_E (s : MachineState) (hpc : s.pc = trP 34) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = trP 51 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) :=
  ⟨_, trBlock trESym (by decide) s hpc (by ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trESym.res]),
    by simp only [Result.toState_pc, trESym.res, E.eval]; decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩

private theorem tr_F {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 40)
    (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if W i = op then trP 42 else trP 43) ∧
      RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = 0#64 := by
  refine ⟨_, trBlock trFSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  ev [trFSym.res, h.r22, h.r20]
  by_cases h0 : W i = op
  · rw [if_pos h0, if_neg (fun h' => bne_iff_ne.mp h' h0)]; decide
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; decide

private theorem tr_G {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 42)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = trP 43 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = W (slotA (1 + htChainOff l)) :=
  ⟨_, trBlock trGSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trGSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, by ev [trGSym.res, h.r21, hm.m112]⟩

private theorem tr_H {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 43)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = trP 51 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W tree ∧ t.getReg .x12 = W i ∧
      t.getReg .x14 = W (htL l) ∧ t.getReg .x15 = W (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  refine ⟨_, trBlock trHSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trHSym.res, h.r21, W, bv_ofNat_add]
    refine ⟨safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega)),
            safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))⟩),
    by simp only [Result.toState_pc, trHSym.res, E.eval], rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    h.r8, h.r9, h.r22, by ev [trHSym.res, h.r21, hm.m24], ?_, rfl⟩
  ev [trHSym.res, h.r21, hm.m32]
  interval_cases l <;> decide

private theorem tr_T {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 70)
    (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_ms_search ∧ t.getReg .x1 = trP 74 ∧
      RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (W (F + 96)) ∧ t.getReg .x11 = W H ∧ t.getReg .x12 = W tree :=
  ⟨_, trBlock trTSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trTSym.res, h.r2, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))),
    by simp only [Result.toState_pc, trTSym.res, E.eval], rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by ev [trTSym.res, h.r2, W, bv_ofNat_add], h.r18, h.r9⟩

/-- PR 898 word 51: `j +0x40` (no heap store of the leaf any more; the ends stay staged at `0x70000 + 96 * i`). -/
private theorem tr_R (s : MachineState) (hpc : s.pc = trP 51) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = trP 67 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, trBlock trRSym (by decide) s hpc trivial, by simp only [Result.toState_pc, trRSym.res, E.eval]; decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Words 67..69: next leaf, back to the group test or on to the search (PR 898 `trS_spec`). -/
private theorem tr_S {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 67)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) (hi : i < 1000) (hN : htN l ≤ 992) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if i + 1 < htN l then trP 20 else trP 70) ∧ RegsPreserved [.x5, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = W (i + 1) := by
  have e4 : (W i + 1#64 : Word) = W (i + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, trBlock trSSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trSSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4,
      ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  · simp only [Result.toState_getReg, trSSym.res, RegFile.get, E.eval, BinOp.eval, h.r22]
    exact e4

/-! ### Section 3: Low-layer tree loop (`l < 3`), PR 898 `HtTreeU` as cold guest code

The search is a hypothesis (`ColdMsU Km`): the native search wrapper (`hyb_ms_search_u`, on SRCH's
`Sr.UO.msU : MsUSpecNat`) discharges it once the sign image is in place. -/

/-- The cold-guest form of 898's `MsUSpec` (one native call from the guest `ht_tree`); `Km l` is its cycle budget. -/
def ColdMsU (Km : Nat → Nat) : Prop :=
  ∀ (g : MachineState) (l tree tr lf cr : Nat) (nds : List (List Node)) (mu tab : Word), g.pc = SG_PC_ms_search → l < 3 →
    tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt g l tr lf cr mu → UpAt g l mu →
    MsTabAt g tab l → tab.toNat % 8 = 0 → (g.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES →
    EndsAt g l nds → StackMS g 192 → VM_HI + 192 ≤ (g.getReg .x2).toNat →
    g.getReg .x10 = tab → g.getReg .x11 = ADDR_HT_HEAP → g.getReg .x12 = W tree →
    GuestRun g (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (Km l) (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) (fun u r =>
      Ret g u callerClob (uMem ++ [(ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk g 192]) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_HT_HEAP (htShape l) p ∧
          WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-- Cold per-leaf budget: the inactive leaf (`guest_ht_leaf_low`, 116,200) plus the tree words around it; the active
    leaf adds `ACT ≥ KA l`. -/
abbrev ACT : Nat := 2030000
def cprice (opn i : Nat) : Nat := 118000 * i + if opn < i then ACT else 0
theorem cprice_delta (opn i : Nat) : cprice opn (i + 1) - cprice opn i = 118000 + if opn = i then ACT else 0 := by
  unfold cprice; split_ifs <;> omega
theorem cprice_inc (opn : Nat) : Monotone (cprice opn) := by
  intro i j h; unfold cprice; split_ifs <;> omega
theorem KA_le {l : Nat} (hl : l < 3) : KA l ≤ ACT := by
  unfold KA Trace.Kc; interval_cases l <;> decide
def gbudget (l opn g : Nat) : Nat := 211000 * g + cprice opn (min (12 * g) (htN l))
theorem gbudget_inc (l opn : Nat) : Monotone (gbudget l opn) := by
  intro i j h
  exact Nat.add_le_add (by omega) (cprice_inc opn (by omega))
/-- Cycles of the cold leaf loop of tree `l` (all groups, all leaves, one active leaf). -/
def trCycCold (l : Nat) : Nat := nGrps l * 211000 + 118000 * htN l + ACT
theorem gbudget_room {l opn : Nat} (ho : opn < htN l) : gbudget l opn (nGrps l) ≤ trCycCold l := by
  unfold gbudget cprice trCycCold
  have : min (12 * nGrps l) (htN l) = htN l := by unfold nGrps; omega
  rw [this]; split_ifs <;> omega
/-- Blocks of the cold leaf loop. -/
def trBlCold (l : Nat) : Nat := nGrps l * (12 * (htL l * (htW l - 1)) + 13)

private theorem guest_seqCost {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n B : Nat}
    (K : Nat → Nat) (inc : Monotone K)
    (hstep : ∀ i xs s, i < n → I i xs s → GuestRun s (f i) (K (i + 1) - K i) B (fun t a => I (i + 1) (xs ++ [a]) t)) :
    ∀ k i xs s, i + k = n → I i xs s → GuestRun s (seqM f k i) (K n - K i) (k * B) (fun t as => I n (xs ++ as) t) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    obtain rfl : i = n := by omega
    exact (GuestRun.ret (P := fun t as => I i (xs ++ as) t) (a := []) (by simpa using hI)).mono (Nat.zero_le _) (Nat.zero_le _)
      (fun _ _ h => h)
  | succ k ih =>
    intro i xs s hi hI
    have a1 := inc (show i ≤ i + 1 by omega)
    have a2 := inc (show i + 1 ≤ n by omega)
    have h1 := GuestRun.bind (hstep i xs s (by omega) hI)
      (f := fun a => seqM f k (i + 1) >>= fun as => pure (a :: as)) (K' := K n - K (i + 1)) (B' := k * B)
      (Q := fun t as => I n (xs ++ as) t) fun t a ha => by
        have h2 := GuestRun.bind (ih (i + 1) (xs ++ [a]) t (by omega) ha)
          (f := fun as => pure (a :: as)) (K' := 0) (B' := 0)
          (Q := fun t as => I n (xs ++ as) t) fun t as h => GuestRun.ret (by simpa using h)
        simpa only [Nat.add_zero] using h2
    exact h1.mono (by omega) (by rw [Nat.succ_mul]; omega) (fun _ _ h => h)

/-- What holds at the entry of `ht_tree` (cold form of 898's `TreeT.Live.TreeCtx`, frame above the VM). -/
structure UCtx (s : MachineState) (F l tree H M opn : Nat) (pr op : Word) (seed : BitVec 128) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : VM_HI + 192 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpr : ∀ i < 1000, W i ≠ pr
  hprg : ∀ g < 1000, W g ≠ rv64_divu pr 12#64
  low : l < 3
  live : opn < htN l
  target : op = W opn

def uW (F l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400),
    (activeBase l, activeBase (l + 1)), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done (cold form of 898's `LeavesInv`). -/
structure UInv (F l tree H M opn : Nat) (pr op : Word) (s : MachineState) (i : Nat) (xs : List (List Node × Active)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (uW F l) s t
  saved : Saved treeSave F s t
  tab : t.getMem (W (F + 96)) = s.getReg .x16
  len : xs.length = i
  nodes : ∀ j < i, TreeT.staged t j (xs.getD j ([], [])).1 ∧ ∀ x ∈ (xs.getD j ([], [])).1, InChain x
  trace : if opn < i then ActiveAt t l (xs.flatMap Prod.snd) else xs.flatMap Prod.snd = []

private theorem act_bounds {l : Nat} (hl : l < 3) :
    0x620000 ≤ activeBase l ∧ activeBase (l + 1) ≤ 0x640000 ∧ activeBase l + 32 * htL l * htW l = activeBase (l + 1) := by
  interval_cases l <;> decide

private theorem act_keep {s t : MachineState} {l : Nat} {xs : Active} (hl : l < 3)
    (h : ActiveAt s l xs) (m : ∀ a : Word, activeBase l ≤ a.toNat → a.toNat < activeBase (l + 1) → t.getMem a = s.getMem a) :
    ActiveAt t l xs := by
  obtain ⟨_, hi, eq⟩ := act_bounds hl
  refine ⟨h.len, h.size, fun i h1 j h2 => ?_⟩
  have b := Nat.mul_le_mul_right (htW l) h1
  rw [Nat.succ_mul] at b
  rw [Nat.mul_assoc 32] at eq
  obtain ⟨x, y, z⟩ := h.mem i h1 j h2
  refine ⟨(m _ ?_ ?_).trans x, (m _ ?_ ?_).trans y, (m _ ?_ ?_).trans z⟩ <;>
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega

private theorem staged_keep {s t : MachineState} {j : Nat} {ys : List Node} (h : TreeT.staged s j ys) (hj : j < 992)
    (m : ∀ a : Word, 0x70000 + 96 * j ≤ a.toNat → a.toNat < 0x70000 + 96 * j + 96 → t.getMem a = s.getMem a) :
    TreeT.staged t j ys := by
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨e0, e8, e16⟩ := h.2 k hk
  refine ⟨(m _ ?_ ?_).trans e0, (m _ ?_ ?_).trans e8, (m _ ?_ ?_).trans e16⟩ <;>
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega

section
variable {s : MachineState} {F l tree H M opn : Nat} {pr op : Word} {seed : BitVec 128}

theorem UCtx.still (C : UCtx s F l tree H M opn pr op seed) {t : MachineState} (hm : MemEqOutside (uW F l) s t) :
    MetaR t M l ∧ SkSeedInMem t seed := by
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi
  obtain ⟨alo, ahi, _⟩ := act_bounds C.low
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat) → t.getMem a = s.getMem a :=
    fun a ha => hm a (by simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hF; omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2

/-- Leaf `i` (active or not), from `trP 33` to the next round (cold form of 898's `getLeaf_spec` + `leaf_step`). -/
private theorem cold_leaf_step (hD : Trace.TraceD) (C : UCtx s F l tree H M opn pr op seed)
    (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : UInv F l tree H M opn pr op s i xs t) (hpc : t.pc = trP 33) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    GuestRun t (htLeafM l tree i co (some opn == some i)) (cprice opn (i + 1) - cprice opn i - 200) (htL l * (htW l - 1)) (fun u a =>
      u.pc = (if i + 1 < htN l then trP 20 else trP 70) ∧
      UInv F l tree H M opn pr op s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) := by
  have hN := TreeT.htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by unfold VM_HI at hF ⊢; omega
  obtain ⟨alo, ahi, _⟩ := act_bounds C.low
  have hroom := (staging_room.1 l C.hl).1
  obtain ⟨S1, _⟩ := C.still I.mem
  obtain ⟨t1, a1, p1, r1, m1⟩ := tr_D t hpc I.regs
  rw [if_neg (C.hpr i (by omega))] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x13⟩ := tr_F t1 p1 R1
  have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
    ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  have eq : W i = op ↔ opn = i := by
    rw [C.target]
    have := C.live
    exact ⟨fun h => by have := congrArg BitVec.toNat h; simp only [W, BitVec.toNat_ofNat] at this; omega, fun h => by rw [h]⟩
  rw [if_congr eq rfl rfl] at p2
  obtain ⟨t3, kk, hkk, a3, p3, r3, m3, y13⟩ : ∃ t3 kk, kk ≤ 1 ∧ ColdSteps t2 kk kk t3 ∧
      t3.pc = trP 43 ∧ RegsPreserved [.x13] t2 t3 ∧ (∀ b, t3.getMem b = t2.getMem b) ∧
      t3.getReg .x13 = (if opn = i then W (slotA (1 + htChainOff l)) else 0#64) := by
    split_ifs at p2 ⊢ with h
    · obtain ⟨u, a, p, r, m, x⟩ := tr_G t2 p2 (I.regs.keep R2 (by decide)) (mk M2) C.M8 hMvm (by omega)
      exact ⟨u, 1, le_rfl, a, p, r, m, x⟩
    · exact ⟨_, 0, by decide, PSteps.refl _, p2, fun _ _ => rfl, fun _ => rfl, x13⟩
  have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans (M2 a)
  have R3 : RegsPreserved [.x13] t t3 := R2.trans r3 (c := [.x13]) (fun _ h => h) (fun _ h => h)
  obtain ⟨t4, a4, p4, ra4, r4, m4, x10, x11, x12, x14, x15, x16⟩ :=
    tr_H t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 hMvm (by omega)
  have M4 : ∀ a, t4.getMem a = t.getMem a := fun a => (m4 a).trans (M3 a)
  have R4 : RegsPreserved callerClob t t4 := R3.trans r4 (by decide) (by decide)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [(I.regs.keep R4 (by decide)).r2, BitVec.toNat_ofNat]; omega
  have co4 : CoefAt t4 cb co := TreeT.coef_keep (rs := []) (fun a _ => M4 a) hco (cbuf hcb) (by simp)
  have sp : StackOK t4 160 := ⟨by rw [sp4]; exact hF8, by rw [sp4]; unfold VM_HI at hF; omega, by rw [sp4]; omega⟩
  have spv : VM_HI + 160 ≤ (t4.getReg .x2).toNat := by rw [sp4]; omega
  have y13' : t4.getReg .x13 = (if opn = i then W (slotA (1 + htChainOff l)) else 0#64) := (r4 _ (by decide)).trans y13
  have z16 : t4.getReg .x16 = cb := x16.trans ((R3 _ (by decide)).trans h23)
  have hsteps := ((a1.trans a2).trans a3).trans a4
  -- the leaf, then words 51 and 67..69
  have after : ∀ (u : MachineState) (a : List Node × Active), u.pc = trP 51 → RegsPreserved callerClob t4 u →
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96),
        (activeBase l, activeBase (l + 1)), (F - 160, F)] t4 u →
      TreeT.staged u i a.1 → (∀ x ∈ a.1, InChain x) →
      (if opn < i + 1 then ActiveAt u l ((xs ++ [a]).flatMap Prod.snd) else (xs ++ [a]).flatMap Prod.snd = []) →
      ∃ v k cy, k ≤ cy ∧ cy ≤ 4 ∧ ColdSteps u k cy v ∧ (v.pc = (if i + 1 < htN l then trP 20 else trP 70) ∧
        UInv F l tree H M opn pr op s (i + 1) (xs ++ [a]) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co) := by
    intro u a p1 r1 m1 v1 lt1 tr1
    have R5 : RegsPreserved callerClob t u := R4.trans r1 (fun _ h => h) (fun _ h => h)
    have mem1 : MemEqOutside (uW F l) s u := fun b hb => by
      rw [m1 b, M4 b, I.mem b hb]
      simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, hb.2.2.2.2.2.2.1, by omega⟩
      have := hb.2.2.2.2.2.1; omega
    obtain ⟨t5, a5, p5, r5, m5⟩ := tr_R u p1
    obtain ⟨t6, a6, p6, r6, m6, z22⟩ := tr_S t5 p5 ((I.regs.keep R5 (by decide)).keep r5 (by decide))
      (C.still (fun b hb => (m5 b).trans (mem1 b hb))).1 C.M8 hMvm (by omega) (by omega) hN
    have R6 : RegsPreserved (.x22 :: callerClob) t t6 :=
      (R5.trans r5 (c := callerClob) (fun _ h => h) (by decide)).trans r6 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    have M6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96),
        (activeBase l, activeBase (l + 1)), (F - 160, F)] t t6 :=
      fun b hb => (m6 b).trans ((m5 b).trans ((m1 b hb).trans (M4 b)))
    have hlen := I.len
    refine ⟨t6, 4, 4, le_rfl, le_rfl, PSteps.of_eq (a5.trans a6) (by decide) (by decide), p6, ?_, (R6 _ (by decide)).trans h23, ?_⟩
    · have S := I.regs
      refine ⟨⟨(R6 _ (by decide)).trans S.r2, (R6 _ (by decide)).trans S.r8, (R6 _ (by decide)).trans S.r9,
        (R6 _ (by decide)).trans S.r18, (R6 _ (by decide)).trans S.r19, (R6 _ (by decide)).trans S.r20,
        (R6 _ (by decide)).trans S.r21, z22⟩,
        I.keep.trans R6 (fun _ h => h) (by decide), fun b hb => (m6 b).trans ((m5 b).trans (mem1 b hb)), fun p hp => ?_, ?_,
        by simp [hlen], fun j hj => ?_, ?_⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [M6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; unfold VM_HI at hF; omega)]
        exact I.saved p hp
      · rw [M6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; unfold VM_HI at hF; omega)]
        exact I.tab
      · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · obtain ⟨st, lt⟩ := I.nodes j h
          refine ⟨staged_keep st (by omega) fun b h1 h2 => M6 b ?_, lt⟩
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          refine ⟨by omega, by omega, by omega, ?_, by omega, by unfold VM_HI at hF; omega⟩
          have : 96 * j + 96 ≤ 96 * i := by have := Nat.mul_le_mul_left 96 (show j + 1 ≤ i by omega); omega
          omega
        · obtain rfl : j = i := by omega
          exact ⟨staged_keep v1 (by omega) fun b _ _ => (m6 b).trans (m5 b), lt1⟩
      · split_ifs at tr1 ⊢
        · exact act_keep C.low tr1 (fun b _ _ => (m6 b).trans (m5 b))
        · exact tr1
    · have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
      have hcl := hco.len
      refine TreeT.coef_keep M6 hco (cbuf hcb) ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by unfold VM_HI at hF; omega⟩
  by_cases h : opn = i
  · rw [if_pos h] at y13'
    have hb : (some opn == some i) = true := by simp [h]
    rw [hb]
    have run := guest_ht_leaf_active hD t4 p4 l tree i co cb C.low hi (cbuf hcb) co4 sp spv x10 x11 x12 y13' x14 x15 z16
    refine (guestAndThen (c := 4) (GuestRun.steps hsteps (by omega) run) fun u a ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ => ?_).mono
      (by rw [cprice_delta, if_pos h]; have := KA_le C.low; omega) le_rfl (fun _ _ h => h)
    refine after u a (q1.trans (by rw [ra4]; decide)) q2 (fun b hb => q3 b (by
      simp only [stk, sp4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢; exact hb)) q4 q5 ?_
    have tr := I.trace
    rw [if_neg (by omega)] at tr
    rw [if_pos (by omega), List.flatMap_append, tr, List.nil_append, List.flatMap_singleton]
    exact q6
  · rw [if_neg h] at y13'
    have hb : (some opn == some i) = false := by simp [h]
    rw [hb]
    have run := guest_ht_leaf_low t4 p4 l tree i co cb C.low hi (cbuf hcb) co4 sp spv x10 x11 x12 y13' x14 x15 z16
    refine (guestAndThen (c := 4) (GuestRun.steps hsteps (by omega) run) fun u a ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ => ?_).mono
      (by rw [cprice_delta, if_neg h]; omega) le_rfl (fun _ _ h => h)
    refine after u a (q1.trans (by rw [ra4]; decide)) q2 (fun b hb => q3 b (by
      simp only [stk, sp4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2⟩)) q4 q5 ?_
    have tr := I.trace
    rw [List.flatMap_append, List.flatMap_singleton, q6, List.append_nil]
    split_ifs at tr ⊢ with h1 h2 h2
    · exact act_keep C.low tr (fun b lo hi => (q3 b (by
        simp only [stk, sp4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨by omega, by omega, by omega, by omega, by unfold VM_HI at hF; omega⟩)).trans (M4 b))
    · omega
    · omega
    · exact tr

/-- Group head: the coefficients of group `g` (cold form of 898's `group_head`). -/
private theorem cold_group_head (C : UCtx s F l tree H M opn pr op seed)
    (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l)
    (I : UInv F l tree H M opn pr op s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coefsM seed l tree g) 210720 13 (fun u co =>
      u.pc = trP 33 ∧ UInv F l tree H M opn pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co)) := by
  have hN := TreeT.htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by unfold VM_HI at hF ⊢; omega
  obtain ⟨alo, ahi, _⟩ := act_bounds C.low
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u →
      UInv F l tree H M opn pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len,
      fun j hj => ?_, ?_⟩
    · have hb'' := hb
      simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb''
      rw [hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; unfold VM_HI at hF; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; unfold VM_HI at hF; omega) (by natw; omega)]; exact I.tab
    · obtain ⟨st, lt⟩ := I.nodes j hj
      have hroom := (staging_room.1 l C.hl).1
      have : j < htN l := by omega
      exact ⟨staged_keep st (by omega) fun b h1 h2 => K b (by omega) (by unfold VM_HI at hF; omega), lt⟩
    · have tr := I.trace
      split_ifs at tr ⊢
      · exact act_keep C.low tr (fun b lo hi => K b (by omega) (by unfold VM_HI at hF; omega))
      · exact tr
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := tr_A t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := tr_B t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  rw [if_neg (C.hprg g (by omega))] at p2
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x13, x14, y23⟩ := tr_C t2 p2 I2.regs (C.still I2.mem).1 C.M8 hMvm (by omega) x23
  have R3 : RegsPreserved (.x23 :: callerClob) t t3 := R12.trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ b, t3.getMem b = t.getMem b := fun b => (m3 b).trans (M2 b)
  have I3 := keepI t3 R3 (fun b _ => M3 b)
  have sp3 : (t3.getReg .x2).toNat = F := by rw [I3.regs.r2, BitVec.toNat_ofNat]; omega
  have hrun := hyb_coefs_g t3 p3 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp3]; exact hF8, by rw [sp3]; unfold VM_HI at hF; omega, by rw [sp3]; omega⟩ (by rw [sp3]; omega) (C.still I3.mem).2
    x10 x11 ((r3 _ (by decide)).trans x12) x13 x14
  refine (GuestRun.steps ((a1.trans a2).trans a3) (by decide) hrun).mono (by decide) le_rfl fun u co ⟨⟨q1, q2, q3⟩, q4, _⟩ => ?_
  refine ⟨q1.trans (by rw [ra3]; decide),
    keepI u (R3.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) fun b hb => ?_,
    _, Or.inl rfl, (q2 _ (by decide)).trans y23, q4⟩
  rw [q3 b, M3]
  simp only [stk, sp3, show coefBufA.toNat = 0x5c00 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
  omega

private theorem cold_group_step (hD : Trace.TraceD) (C : UCtx s F l tree H M opn pr op seed)
    (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l)
    (I : UInv F l tree H M opn pr op s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0)
      (gbudget l opn (g + 1) - gbudget l opn g) (13 + grpLeaves l g * (htL l * (htW l - 1))) (fun u ys =>
      u.pc = (if 12 * g + grpLeaves l g < htN l then trP 20 else trP 70) ∧
      UInv F l tree H M opn pr op s (12 * g + grpLeaves l g) (xs ++ ys) u) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  let K := fun j => cprice opn (12 * g + j)
  have inc : Monotone K := fun _ _ h => cprice_inc opn (Nat.add_le_add_left h _)
  have hK := inc (Nat.zero_le (grpLeaves l g))
  have eq : gbudget l opn (g + 1) - gbudget l opn g = 211000 + (K (grpLeaves l g) - K 0) := by
    unfold gbudget
    rw [show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega, Nat.min_eq_left (by omega : 12 * g ≤ htN l)]
    simp only [K, Nat.add_zero] at hK ⊢
    omega
  rw [eq]
  refine (GuestRun.bind (K' := K (grpLeaves l g) - K 0) (B' := grpLeaves l g * (htL l * (htW l - 1)))
    (cold_group_head C g xs t hg I hpc) fun t1 co ⟨p1, I1, cb, hcb, h23, hco⟩ => ?_).mono (by omega) le_rfl (fun _ _ h => h)
  let J := fun j ys u => u.pc = (if j < grpLeaves l g then trP 33 else if 12 * g + j < htN l then trP 20 else trP 70) ∧
    UInv F l tree H M opn pr op s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co
  have loop := guest_seqCost (f := fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (n := grpLeaves l g)
    (B := htL l * (htW l - 1)) (I := J) K inc (fun j ys u hj ⟨q1, q2, q3, q4⟩ => by
      rw [if_pos hj] at q1
      have dK : K (j + 1) - K j = cprice opn (12 * g + j + 1) - cprice opn (12 * g + j) := by simp only [K, Nat.add_assoc]
      rw [dK]
      have dd := cprice_delta opn (12 * g + j)
      refine (guestAndThen (c := 6) (cold_leaf_step hD C co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4)
        fun v a ⟨e1, e2, e3, e4⟩ => ?_).mono (by omega) le_rfl (fun _ _ h => h)
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves l g
      · rw [if_pos (by omega)] at e1
        obtain ⟨w, b1, b2, b3, _, b4⟩ := tr_A v e1 e2.regs (by have := TreeT.htN_bd C.hl; omega)
        rw [if_neg (by omega)] at b2
        exact ⟨w, 3, 6, by decide, le_rfl, b1, by rw [b2, if_pos hj'],
          ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
           fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len,
           fun j' hj'' => ⟨staged_keep (e2.nodes j' hj'').1 (by have := TreeT.htN_bd C.hl; omega) (fun b _ _ => b4 b), (e2.nodes j' hj'').2⟩,
           by have tr := e2.trace; split_ifs at tr ⊢ <;> first | exact act_keep C.low tr (fun b _ _ => b4 b) | exact tr | omega⟩,
          (b3 _ (by decide)).trans e3, TreeT.coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩
      · exact ⟨v, 0, 0, le_rfl, by decide, PSteps.refl _, by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩)
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  refine loop.mono le_rfl le_rfl fun u ys ⟨q1, q2, _, _⟩ => ?_
  rw [if_neg (by omega)] at q1
  exact ⟨q1, by simpa using q2⟩

private theorem cold_leaves (hD : Trace.TraceD) (C : UCtx s F l tree H M opn pr op seed)
    (t : MachineState) (I : UInv F l tree H M opn pr op s 0 [] t) (hpc : t.pc = trP 20) :
    GuestRun t (htLeavesM seed l tree (some opn)) (trCycCold l) (trBlCold l) (fun u lv =>
      u.pc = trP 70 ∧ ∃ ys, UInv F l tree H M opn pr op s (htN l) ys u ∧ lv.1 = ys.map Prod.fst ∧ ActiveAt u l lv.2) := by
  let collect := fun gs : List (List (List Node × Active)) => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)
  have e : htLeavesM seed l tree (some opn) = collect <$> seqM (fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    rfl
  have hN0 : 0 < htN l := by rcases TreeT.layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := guest_seqCost (gbudget l opn) (gbudget_inc l opn) (n := nGrps l) (B := 12 * (htL l * (htW l - 1)) + 13)
    (f := fun g => coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = (if 12 * g < htN l then trP 20 else trP 70) ∧ UInv F l tree H M opn pr op s (min (12 * g) (htN l)) xss.flatten u)
    (fun g xss u hg ⟨q1, q2⟩ => by
      have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
      rw [if_pos (by omega)] at q1
      rw [Nat.min_eq_left (by omega)] at q2
      refine (cold_group_step hD C g _ u (by omega) q2 q1).mono le_rfl (by
        have : grpLeaves l g * (htL l * (htW l - 1)) ≤ 12 * (htL l * (htW l - 1)) := Nat.mul_le_mul_right _ (by omega)
        omega) fun v ys ⟨e1, e2⟩ => ⟨?_, ?_⟩
      · rw [e1]
        by_cases h : 12 * g + grpLeaves l g < htN l
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]
        exact e2)
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  rw [e]
  have cap := gbudget_room (l := l) C.live
  have g0 : gbudget l opn 0 = 0 := by unfold gbudget cprice; simp
  refine (guestRun_map collect loop).mono (by omega) (by unfold trBlCold; rw [Nat.mul_comm]) ?_
  rintro u ys ⟨xss, ⟨q1, q2⟩, rfl⟩
  rw [if_neg (by omega)] at q1
  rw [Nat.min_eq_right (by omega), List.nil_append] at q2
  have tr := q2.trace
  rw [if_pos C.live] at tr
  exact ⟨q1, _, q2, rfl, tr⟩

end

/-- Memory that the leaf loop and the search change. -/
def treeUWCold (F l : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400),
    (activeBase l, activeBase (l + 1)), (0x100000 + 64, 0x100000 + 64 * tip0 l), (MS_STATE, RETRY_END), (F - 192, F + 112)]

/-- **Cold guest `CODE_ht_tree` for trees 0..2** (PR 898 `htTreeU_spec` as cold guest code): the leaf loop stages every
    leaf's ends, records the active leaf `opn`, and the native search (`hMs`) builds the tree with lazy leaf hashes. -/
theorem guest_ht_tree_u (hD : Trace.TraceD) {Km : Nat → Nat} (hMs : ColdMsU Km)
    (g : MachineState) (seed : BitVec 128) (l tree tr lf cr opn : Nat) (m mu tab : Word)
    (hpc : g.pc = SG_PC_ht_tree) (hl3 : l < 3) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64)
    (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt g l tr lf cr mu) (hup : UpAt g l mu)
    (hm : MetaAt g m l) (hm8 : m.toNat % 8 = 0) (hmlo : (g.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt g tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat)
    (hthi : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES) (hseed : SkSeedInMem g seed) (hop : opn < htN l)
    (hsp : StackMS g 304) (hvm_sp : VM_HI + 304 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = W l) (ha1 : g.getReg .x11 = W tree)
    (ha2 : g.getReg .x12 = ADDR_HT_HEAP) (ha3 : g.getReg .x13 = (-1))
    (ha4 : g.getReg .x14 = W opn) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    GuestRun g (htTreeU fullUP seed l tree opn tr lf cr) (600 + trCycCold l + 120 + (Km l + 390))
      (trBlCold l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l))) (fun u r =>
      Ret g u callerClob (treeUWCold ((g.getReg .x2).toNat - 112) l) ∧ ActiveAt u l r.active ∧
      match r.top with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_HT_HEAP (htShape l) p ∧
          WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (g.getReg .x2).toNat = F + 112 := ⟨(g.getReg .x2).toNat - 112, by omega⟩
  have hx2 : g.getReg .x2 = W (F + 112) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : W m.toNat = m := by rw [W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hFvm : VM_HI + 192 ≤ F := by omega
  have htp := (staging_room.1 l hl).2
  have hng : ∀ i < 1000, W i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [W, BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : UCtx g F l tree 0x100000 m.toNat opn (-1) (W opn) seed := by
    refine ⟨hl, by omega, hFvm, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, hng, fun g' hg => ?_, hl3, hop, rfl⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg g.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide),
        hm.get hl (i := 3) (by decide), hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h
      have := congrArg BitVec.toNat h
      rw [W, BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
  obtain ⟨alo, ahi, _⟩ := act_bounds hl3
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := tr_prol g hpc hx2 C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm)
  have I1 : UInv F l tree 0x100000 m.toNat opn (-1) (W opn) g 0 [] t1 :=
    ⟨R1, r1, fun b hb => m1 b (by simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢; omega),
      S1, z1, rfl, fun _ hj => absurd hj (by omega), by simp⟩
  unfold htTreeU
  refine (GuestRun.steps a1 le_rfl (GuestRun.bind (cold_leaves hD C t1 I1 p1)
    (K' := 120 + (Km l + 390)) (B' := mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) fun t2 lv ⟨p2, xs, I2, hnds, act⟩ => ?_)).mono
    (by omega) le_rfl (fun _ _ h => h)
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x12⟩ := tr_T t2 p2 I2.regs C.F8 (by unfold VM_HI at hFvm ⊢; omega) C.Fhi
  have sp3 : t3.getReg .x2 = W F := (r3 _ (by decide)).trans I2.regs.r2
  have sp3n : (t3.getReg .x2).toNat = F := by rw [sp3, W, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  have ends : EndsAt t3 l lv.1 := by
    have HN : ∀ i < htN l, TreeT.staged t2 i (lv.1.getD i []) ∧ ∀ x ∈ lv.1.getD i [], InChain x := by
      intro i hi
      rw [hnds, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
      have h := I2.nodes i hi
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      exact h
    refine ⟨by rw [hnds, List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
    obtain ⟨a, b, c⟩ := (HN i hi).1.2 j hj
    exact ⟨(m3 _).trans a, (m3 _).trans b, (m3 _).trans c⟩
  have hFhi := C.Fhi; rw [hmb] at hFhi
  have hMhi := hup.hi; rw [hmb] at hMhi
  have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t3.getMem b = g.getMem b := fun b hb => by
    rw [m3, I2.mem _ (by simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  have htab3 : MsTabAt t3 tab l := fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (htab i hi)
  have ub : ∀ i < 0xb8, t3.getMem (ubA i) = g.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB, Nat.reducePow]; omega)
  have hub3 : UBAt t3 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0, (ub _ (by decide)).trans hub.z1,
    (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row, (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
  have hmu := hup.lo; rw [hF] at hmu
  have hup3 : UpAt t3 l mu := ⟨fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (hup.row i hi),
    hup.al, by rw [sp3n]; omega, hup.hi, fun k hk x hx => by
      have := HtS.dp_addr (l := l + 1) (by omega) hk hx
      exact (out _ (by rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (hup.dp k hk x hx)⟩
  have hrun := hMs t3 l tree tr lf cr lv.1 mu tab p3 hl3 htr hrt hlf hcr hub3 hup3 htab3 ht8 (by rw [sp3n]; omega) hthi ends
    ⟨by rw [sp3n]; exact C.F8, by rw [sp3n]; unfold VM_HI at hFvm; omega, by rw [sp3n]; omega⟩ (by rw [sp3n]; exact hFvm)
    (x10.trans (I2.tab.trans ha6)) x11 x12
  show GuestRun t2 (fullUP (upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l)
    (htHeight l) >>= fun t => pure (⟨lv.2, t⟩ : TreeU)) _ _ _
  refine (GuestRun.steps a3 le_rfl (GuestRun.bind (f := fun t => (pure (⟨lv.2, t⟩ : TreeU) : OracleComp HashSpec TreeU))
    (K' := 390) (B' := 0) hrun fun t4 top ⟨⟨p4, r4, m4⟩, q4⟩ => ?_)).mono le_rfl (Nat.le_of_eq (Nat.add_zero _)) (fun _ _ h => h)
  rw [stk, sp3n] at m4
  obtain ⟨t5, a5, p5, r5, m5, z2, zs⟩ := tr_exit t4 (p4.trans (by rw [ra3]; decide)) ((r4 _ (by decide)).trans sp3) C.F8 (by unfold VM_HI at hFvm ⊢; omega) C.Fhi
  have M5 : MemEqOutside (uMem ++ [(0x100000 + 64, 0x100000 + 64 * tip0 l), (MS_STATE, RETRY_END), (F - 192, F)]) t2 t5 := fun b hb => by
    rw [m5, m4 b (by simpa only [show ADDR_HT_HEAP.toNat = 0x100000 from rfl] using hb), m3]
  simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END] at M5 ⊢
  have sv : ∀ p ∈ treeSave, t5.getReg p.1 = g.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    exact I2.saved p hp
  refine GuestRun.steps a5 le_rfl (GuestRun.ret ⟨⟨?_, fun reg hreg => ?_, fun b hb => ?_⟩, ?_, ?_⟩)
  · rw [p5, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    have := I2.saved (.x1, 0) (by decide)
    rw [Nat.add_zero] at this
    exact congrArg (· &&& ~~~1#64) this
  · by_cases h2 : reg = .x2
    · rw [h2, z2, hx2]
    by_cases hs : reg ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : reg ∉ treeAll := fun h => (h1 reg h).elim hreg (fun h => h.elim h2 hs)
      have hcl3 : ∀ r : Reg, r ∉ callerClob → r ∉ [Reg.x1, .x10, .x11, .x12] := fun r => by cases r <;> decide
      rw [r5 reg (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r4 reg hreg, r3 reg (hcl3 reg hreg), I2.keep reg hA]
  · have hb' := hb
    simp only [treeUWCold, uMem, ADDR_UB, MS_STATE, RETRY_END, hF, Nat.add_sub_cancel, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
    rw [M5 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        I2.mem b (by simp only [uW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · exact act_keep hl3 act (fun b lo hi => (m5 b).trans ((m4 b (by
      simp only [uMem, ADDR_UB, show ADDR_HT_HEAP.toNat = 0x100000 from rfl, MS_STATE, RETRY_END, stk, sp3n, List.cons_append,
        List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      have := (staging_room.1 l hl).2
      omega)).trans (m3 b)))
  · have x5 : t5.getReg .x10 = t4.getReg .x10 := r5 _ (by decide)
    cases top with
    | none => exact x5.trans q4
    | some p => exact ⟨x5.trans q4.1, q4.2.1.congr m5, fun k hk => (m5 _).trans (q4.2.2 k hk)⟩

/-! ### Section 4: Layer 3 top tree (`Sparse.treeM`, PR 898: staged ends + sparse checkpoints; lazy leaf hashes in the search) -/

/-- The cold-guest form of 898's `MsSpec3` at `ADDR_L3_HEAP`, tree word `0` (one native call from the guest `ht_tree`). -/
def ColdMs3 (K3 : Nat) : Prop :=
  ∀ (g : MachineState) (nds : List (List Node)) (tab : Word), g.pc = SG_PC_ms_search →
    MsTabAt g tab 3 → tab.toNat % 8 = 0 → (g.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES →
    EndsAt g 3 nds → StackMS g 144 → VM_HI + 144 ≤ (g.getReg .x2).toNat →
    g.getReg .x10 = tab → g.getReg .x11 = ADDR_L3_HEAP → g.getReg .x12 = 0#64 →
    GuestRun g (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3)) K3 (htShape 3).hard (fun u r =>
      Ret g u callerClob [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p)

structure TCtx (s : MachineState) (F M : Nat) (pr op : Word) (seed : BitVec 128) : Prop where
  F8 : F % 8 = 0
  Flo : VM_HI + 160 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  row : MetaR s M 3
  seedm : SkSeedInMem s seed
  hpr : ∀ i < 1000, W i ≠ pr
  hprg : ∀ g < 1000, W g ≠ rv64_divu pr 12#64
  hop : ∀ i < 1000, W i ≠ op

def tW (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400),
    (0xde0000, 0xfcfb00), (F - 160, F + 112)]

structure TInv (F M : Nat) (pr op : Word) (s : MachineState) (i : Nat) (xs : List (List Node × Sparse.Slots)) (t : MachineState) : Prop where
  regs : TreeRegs t F 3 0 0x50000 M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (tW F) s t
  saved : Saved treeSave F s t
  tab : t.getMem (W (F + 96)) = s.getReg .x16
  len : xs.length = i
  nodes : ∀ j < i, TreeT.staged t j (xs.getD j ([], [])).1 ∧ ∀ x ∈ (xs.getD j ([], [])).1, InChain x
  slots : ∀ j < i, SparseSlotsAt t j (xs.getD j ([], [])).2

private theorem slots_keep {s t : MachineState} {j : Nat} {cs : Sparse.Slots}
    (hj : j < htN 3) (old : SparseSlotsAt s j cs)
    (keep : ∀ a : Word, SparseAt.addr j 0 0 ≤ a.toNat → a.toNat < SparseAt.addr (j + 1) 0 0 → t.getMem a = s.getMem a) :
    SparseSlotsAt t j cs := fun c hc k hk => by
  obtain ⟨h, nd⟩ := old c hc k hk
  change j < 412 at hj; change c < 22 at hc
  refine ⟨h, (keep _ ?_ ?_).trans nd.1, (keep _ ?_ ?_).trans nd.2.1, (keep _ ?_ ?_).trans nd.2.2⟩ <;>
    (simp only [BitVec.toNat_ofNat, SparseAt.addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

section
variable {s : MachineState} {F M : Nat} {pr op : Word} {seed : BitVec 128}

theorem TCtx.still (C : TCtx s F M pr op seed) {t : MachineState} (hm : MemEqOutside (tW F) s t) :
    MetaR t M 3 ∧ SkSeedInMem t seed := by
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat) → t.getMem a = s.getMem a :=
    fun a ha => hm a (by simp only [tW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hF; omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2

/-- Leaf `i` of the top tree, from `trP 33` to the next round. -/
private theorem cold_top_leaf (C : TCtx s F M pr op seed)
    (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Sparse.Slots)) (t : MachineState)
    (hi : i < htN 3) (I : TInv F M pr op s i xs t) (hpc : t.pc = trP 33) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    GuestRun t (Sparse.leafM i co) 211000 924 (fun u a =>
      u.pc = (if i + 1 < htN 3 then trP 20 else trP 70) ∧
      TInv F M pr op s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) := by
  have hN : htN 3 = 412 := rfl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by unfold VM_HI at hF ⊢; omega
  have hroom := (staging_room.1 3 (by decide)).1
  obtain ⟨S1, _⟩ := C.still I.mem
  obtain ⟨t1, a1, p1, r1, m1⟩ := tr_D t hpc I.regs
  rw [if_neg (C.hpr i (by omega))] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x13⟩ := tr_F t1 p1 R1
  rw [if_neg (C.hop i (by omega))] at p2
  have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M 3 := fun hv =>
    ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  obtain ⟨t4, a4, p4, ra4, r4, m4, x10, x11, x12, x14, x15, x16⟩ :=
    tr_H t2 p2 (I.regs.keep R2 (by decide)) (mk M2) (by decide) C.M8 hMvm (by omega)
  have M4 : ∀ a, t4.getMem a = t.getMem a := fun a => (m4 a).trans (M2 a)
  have R4 : RegsPreserved callerClob t t4 := R2.trans r4 (by decide) (by decide)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [(I.regs.keep R4 (by decide)).r2, BitVec.toNat_ofNat]; omega
  have co4 : CoefAt t4 cb co := TreeT.coef_keep (rs := []) (fun a _ => M4 a) hco (cbuf hcb) (by simp)
  have sp : StackOK t4 160 := ⟨by rw [sp4]; exact hF8, by rw [sp4]; unfold VM_HI at hF; omega, by rw [sp4]; omega⟩
  have spv : VM_HI + 160 ≤ (t4.getReg .x2).toNat := by rw [sp4]; omega
  have y13 : t4.getReg .x13 = 0#64 := (r4 _ (by decide)).trans x13
  have z16 : t4.getReg .x16 = cb := x16.trans ((R2 _ (by decide)).trans h23)
  have run := guest_ht_leaf_sparse t4 p4 i co cb hi (cbuf hcb) co4 sp spv x10 x11 x12 y13 x14 x15 z16
  refine (guestAndThen (c := 4) (GuestRun.steps ((a1.trans a2).trans a4) (by decide) run)
    fun u a ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ => ?_).mono (by decide) le_rfl (fun _ _ h => h)
  have R5 : RegsPreserved callerClob t u := R4.trans q2 (fun _ h => h) (fun _ h => h)
  have mem1 : MemEqOutside (tW F) s u := fun b hb => by
    rw [q3 b (by
        simp only [tW, stk, sp4, sparseLeafArea, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hb ⊢
        refine ⟨hb.1, hb.2.1, hb.2.2.1, by omega, by omega, by omega⟩), M4 b, I.mem b hb]
  obtain ⟨t5, a5, p5, r5, m5⟩ := tr_R u (q1.trans (by rw [ra4]; decide))
  obtain ⟨t6, a6, p6, r6, m6, z22⟩ := tr_S t5 p5 ((I.regs.keep R5 (by decide)).keep r5 (by decide))
    (C.still (fun b hb => (m5 b).trans (mem1 b hb))).1 C.M8 hMvm (by omega) (by omega) (by rw [hN]; decide)
  have R6 : RegsPreserved (.x22 :: callerClob) t t6 :=
    (R5.trans r5 (c := callerClob) (fun _ h => h) (by decide)).trans r6 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M6 : ∀ b : Word, (b.toNat < 0x1000 ∨ 0x1060 ≤ b.toNat) → (b.toNat < 0x1600 ∨ 0x1780 ≤ b.toNat) →
      (b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < SparseAt.addr i 0 0 ∨ SparseAt.addr (i + 1) 0 0 ≤ b.toNat) →
      (b.toNat < 0x70000 + 96 * i ∨ 0x70000 + 96 * i + 96 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      t6.getMem b = t.getMem b := fun b h1 h2 h3 h4 h5 h6 => by
    rw [m6, m5, q3 b (by
        simp only [stk, sp4, sparseLeafArea, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨h1, h2, h3, h4, h5, h6⟩), M4]
  have hlen := I.len
  refine ⟨t6, 4, 4, le_rfl, le_rfl, PSteps.of_eq (a5.trans a6) (by decide) (by decide), p6, ?_, (R6 _ (by decide)).trans h23, ?_⟩
  · have S := I.regs
    refine ⟨⟨(R6 _ (by decide)).trans S.r2, (R6 _ (by decide)).trans S.r8, (R6 _ (by decide)).trans S.r9,
      (R6 _ (by decide)).trans S.r18, (R6 _ (by decide)).trans S.r19, (R6 _ (by decide)).trans S.r20,
      (R6 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R6 (fun _ h => h) (by decide), fun b hb => (m6 b).trans ((m5 b).trans (mem1 b hb)), fun p hp => ?_, ?_,
      by simp [hlen], fun j hj => ?_, fun j hj => ?_⟩
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [M6 _ (by natw; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega)
        (by natw; unfold SparseAt.addr; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [M6 _ (by natw; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega)
        (by natw; unfold SparseAt.addr; unfold VM_HI at hF; omega) (by natw; unfold VM_HI at hF; omega) (by natw; omega)]
      exact I.tab
    · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨st, lt⟩ := I.nodes j h
        have : 96 * j + 96 ≤ 96 * i := by have := Nat.mul_le_mul_left 96 (show j + 1 ≤ i by omega); omega
        exact ⟨staged_keep st (by omega) fun b h1 h2 => M6 b (by omega) (by omega) (by omega)
          (by unfold SparseAt.addr; omega) (by omega) (by unfold VM_HI at hF; omega), lt⟩
      · obtain rfl : j = i := by omega
        exact ⟨staged_keep q4 (by omega) fun b _ _ => (m6 b).trans (m5 b), q5⟩
    · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hsep : SparseAt.addr (j + 1) 0 0 ≤ SparseAt.addr i 0 0 := by unfold SparseAt.addr; omega
        exact slots_keep (by omega) (I.slots j h) fun b h1 h2 => M6 b (by unfold SparseAt.addr at h1; omega)
          (by unfold SparseAt.addr at h1; omega) (by unfold SparseAt.addr at h1; omega) (by omega)
          (by unfold SparseAt.addr at h1; omega) (by unfold SparseAt.addr at h2; unfold VM_HI at hF; omega)
      · obtain rfl : j = i := by omega
        exact slots_keep (by omega) q6 fun b _ _ => (m6 b).trans (m5 b)
  · have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    have hcl := hco.len
    refine TreeT.coef_keep (rs := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (SparseAt.addr i 0 0, SparseAt.addr (i + 1) 0 0),
      (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (F - 160, F)]) (fun b hb => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
        exact M6 b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2) hco (cbuf hcb) ?_
    simp only [SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by unfold VM_HI at hF; omega⟩

private theorem cold_top_group_head (C : TCtx s F M pr op seed)
    (g : Nat) (xs : List (List Node × Sparse.Slots)) (t : MachineState) (hg : 12 * g < htN 3)
    (I : TInv F M pr op s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coefsM seed 3 0 g) 210720 13 (fun u co =>
      u.pc = trP 33 ∧ TInv F M pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co)) := by
  have hN : htN 3 = 412 := rfl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by unfold VM_HI at hF ⊢; omega
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u →
      TInv F M pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len,
      fun j hj => ?_, fun j hj => ?_⟩
    · have hb'' := hb
      simp only [tW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb''
      rw [hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; unfold VM_HI at hF; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; unfold VM_HI at hF; omega) (by natw; omega)]; exact I.tab
    · obtain ⟨st, lt⟩ := I.nodes j hj
      have hroom := (staging_room.1 3 (by decide)).1
      exact ⟨staged_keep st (by omega) fun b h1 h2 => K b (by omega) (by unfold VM_HI at hF; omega), lt⟩
    · exact slots_keep (by omega) (I.slots j hj) fun b h1 h2 => K b (by unfold SparseAt.addr at h1; omega)
        (by unfold SparseAt.addr at h2; unfold VM_HI at hF; omega)
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := tr_A t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := tr_B t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  rw [if_neg (C.hprg g (by omega))] at p2
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x13, x14, y23⟩ := tr_C t2 p2 I2.regs (C.still I2.mem).1 C.M8 hMvm (by omega) x23
  have R3 : RegsPreserved (.x23 :: callerClob) t t3 := R12.trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ b, t3.getMem b = t.getMem b := fun b => (m3 b).trans (M2 b)
  have I3 := keepI t3 R3 (fun b _ => M3 b)
  have sp3 : (t3.getReg .x2).toNat = F := by rw [I3.regs.r2, BitVec.toNat_ofNat]; omega
  have hrun := hyb_coefs_g t3 p3 seed 3 0 g coefBufA (by decide) (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp3]; exact hF8, by rw [sp3]; unfold VM_HI at hF; omega, by rw [sp3]; omega⟩ (by rw [sp3]; omega) (C.still I3.mem).2
    x10 x11 ((r3 _ (by decide)).trans x12) x13 x14
  refine (GuestRun.steps ((a1.trans a2).trans a3) (by decide) hrun).mono (by decide) le_rfl fun u co ⟨⟨q1, q2, q3⟩, q4, _⟩ => ?_
  refine ⟨q1.trans (by rw [ra3]; decide),
    keepI u (R3.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) fun b hb => ?_,
    _, Or.inl rfl, (q2 _ (by decide)).trans y23, q4⟩
  rw [q3 b, M3]
  simp only [stk, sp3, show coefBufA.toNat = 0x5c00 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
  omega

private theorem cold_top_group (C : TCtx s F M pr op seed)
    (g : Nat) (xs : List (List Node × Sparse.Slots)) (t : MachineState) (hg : 12 * g < htN 3)
    (I : TInv F M pr op s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0)
      (210720 + 12 * 211180) (13 + 12 * 924) (fun u ys =>
      u.pc = (if 12 * g + grpLeaves 3 g < htN 3 then trP 20 else trP 70) ∧
      TInv F M pr op s (12 * g + grpLeaves 3 g) (xs ++ ys) u) := by
  have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
  refine GuestRun.bind (cold_top_group_head C g xs t hg I hpc) fun t1 co ⟨p1, I1, cb, hcb, h23, hco⟩ => ?_
  let J := fun j ys u => u.pc = (if j < grpLeaves 3 g then trP 33 else if 12 * g + j < htN 3 then trP 20 else trP 70) ∧
    TInv F M pr op s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co
  have hloop := GuestRun.seq (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g) (K := 211180) (B := 924) J
    (fun j ys u hj _ ⟨q1, q2, q3, q4⟩ => by
      rw [if_pos hj] at q1
      refine (guestAndThen (c := 6) (cold_top_leaf C co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4)
        fun v a ⟨e1, e2, e3, e4⟩ => ?_).mono (by decide) le_rfl (fun _ _ h => h)
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves 3 g
      · rw [if_pos (by omega)] at e1
        obtain ⟨w, b1, b2, b3, _, b4⟩ := tr_A v e1 e2.regs (by have : htN 3 = 412 := rfl; omega)
        rw [if_neg (by omega)] at b2
        exact ⟨w, 3, 6, by decide, le_rfl, b1, by rw [b2, if_pos hj'],
          ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
           fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len,
           fun j' hj'' => ⟨staged_keep (e2.nodes j' hj'').1 (by have : htN 3 = 412 := rfl; omega) (fun b _ _ => b4 b), (e2.nodes j' hj'').2⟩,
           fun j' hj'' => slots_keep (by omega) (e2.slots j' hj'') (fun b _ _ => b4 b)⟩,
          (b3 _ (by decide)).trans e3, TreeT.coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩
      · exact ⟨v, 0, 0, le_rfl, by decide, PSteps.refl _, by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩)
    ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  refine hloop.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) fun u ys ⟨_, q1, q2, _, _⟩ => ?_
  rw [if_neg (by omega)] at q1
  exact ⟨q1, by simpa using q2⟩

end

/-- Cycles and blocks of the cold top-tree leaf loop. -/
def trCycCold3 : Nat := 35 * 2744880
def trBlCold3 : Nat := 35 * 11101

set_option maxRecDepth 200000 in
/-- **Cold guest `CODE_ht_tree` for the top tree** (`Sparse.treeM`, PR 898): every leaf stages its ends and its sparse
    checkpoints; the native search (`hMs`) builds the tree, hashing leaves lazily. -/
theorem guest_ht_tree_3 {K3 : Nat} (hMs : ColdMs3 K3) (g : MachineState) (seed : BitVec 128) (m tab : Word)
    (hpc : g.pc = SG_PC_ht_tree)
    (hm : MetaAt g m 3) (hm8 : m.toNat % 8 = 0) (hmlo : (g.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt g tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat)
    (hthi : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem g seed) (hsp : StackMS g 272) (hvm_sp : VM_HI + 272 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = 3#64) (ha1 : g.getReg .x11 = 0#64) (ha2 : g.getReg .x12 = ADDR_L3_HEAP)
    (ha3 : g.getReg .x13 = (-1)) (ha4 : g.getReg .x14 = (-1)) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    GuestRun g (Sparse.treeM searchP seed) (600 + trCycCold3 + 120 + (K3 + 390)) (trBlCold3 + (htShape 3).hard) (fun u r =>
      Ret g u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (0x70000, 0x87400), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk g 272] ∧
      (∀ lf < htN 3, SparseSlotsAt u lf (r.2.getD lf [])) ∧
      match r.1.top with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p) := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (g.getReg .x2).toNat = F + 112 := ⟨(g.getReg .x2).toNat - 112, by omega⟩
  have hx2 : g.getReg .x2 = W (F + 112) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : W m.toNat = m := by rw [W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hFvm : VM_HI + 160 ≤ F := by omega
  have hN : htN 3 = 412 := rfl
  have htp := (staging_room.1 3 (by decide)).2
  have htp3 := staging_room.2.1
  have hng : ∀ i < 1000, W i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [W, BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TCtx g F m.toNat (-1) (-1) seed := by
    refine ⟨by omega, hFvm, by omega, hm8, by omega, hmhi, ?_, hseed, hng, fun g' hg => ?_, hng⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg g.getMem (BitVec.add_zero _).symm).trans (hm.get (by decide) (i := 0) (by decide)), hm.get (by decide) (i := 1) (by decide),
        hm.get (by decide) (i := 3) (by decide), hm.get (by decide) (i := 4) (by decide), hm.get (by decide) (i := 13) (by decide),
        hm.get (by decide) (i := 14) (by decide)⟩
    · intro h
      have := congrArg BitVec.toNat h
      rw [W, BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := tr_prol (l := 3) (tree := 0) (H := 0x50000) g hpc hx2 C.F8 (by unfold VM_HI at hFvm ⊢; omega)
    C.Fhi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm)
  have I1 : TInv F m.toNat (-1) (-1) g 0 [] t1 :=
    ⟨R1, r1, fun b hb => m1 b (by simp only [tW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢; omega),
      S1, z1, rfl, fun _ hj => absurd hj (by omega), fun _ hj => absurd hj (by omega)⟩
  have hleaves : GuestRun t1 (Sparse.leavesM seed) (35 * 2744880) (35 * 11101)
      (fun u xs => u.pc = trP 70 ∧ TInv F m.toNat (-1) (-1) g (htN 3) xs u) := by
    have hloop := GuestRun.seq (n := nGrps 3) (K := 210720 + 12 * 211180) (B := 13 + 12 * 924)
      (f := fun grp => coefsM seed 3 0 grp >>= fun co => seqM (fun j => Sparse.leafM (12 * grp + j) co) (grpLeaves 3 grp) 0)
      (fun grp xss u => u.pc = (if 12 * grp < htN 3 then trP 20 else trP 70) ∧ TInv F m.toNat (-1) (-1) g (min (12 * grp) (htN 3)) xss.flatten u)
      (fun grp xss u hg _ ⟨q1, q2⟩ => by
        have hgl : grpLeaves 3 grp = min 12 (htN 3 - 12 * grp) := rfl
        have hgn : nGrps 3 = 35 := rfl
        rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
        refine (cold_top_group C grp _ u (by omega) q2 q1).mono le_rfl le_rfl fun v ys ⟨e1, e2⟩ => ⟨?_, ?_⟩
        · rw [e1]
          by_cases h : 12 * grp + grpLeaves 3 grp < htN 3
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [List.flatten_append, List.flatten_singleton, show min (12 * (grp + 1)) (htN 3) = 12 * grp + grpLeaves 3 grp by omega]
          exact e2)
      ⟨by rw [p1, if_pos (by decide)], by rw [Nat.mul_zero, Nat.zero_min]; exact I1⟩
    have e : Sparse.leavesM seed = List.flatten <$> seqM (fun grp => coefsM seed 3 0 grp >>= fun co =>
        seqM (fun j => Sparse.leafM (12 * grp + j) co) (grpLeaves 3 grp) 0) (nGrps 3) 0 := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine (guestRun_map List.flatten hloop).mono (Nat.le_of_eq (by rw [show nGrps 3 = 35 from rfl])) (Nat.le_of_eq (by rw [show nGrps 3 = 35 from rfl])) fun u ys ⟨xss, ⟨_, q1, q2⟩, hfl⟩ => ?_
    subst hfl
    have hgn : nGrps 3 = 35 := rfl
    rw [if_neg (by omega)] at q1; rw [Nat.min_eq_right (by omega)] at q2
    exact ⟨q1, q2⟩
  unfold Sparse.treeM
  refine (GuestRun.steps a1 le_rfl (GuestRun.bind hleaves
    (K' := 120 + (K3 + 390)) (B' := (htShape 3).hard) fun t2 lv ⟨p2, I2⟩ => ?_)).mono
    (by unfold trCycCold3; omega) (Nat.le_of_eq (by unfold trBlCold3; rfl)) (fun _ _ h => h)
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x12⟩ := tr_T t2 p2 I2.regs C.F8 (by unfold VM_HI at hFvm ⊢; omega) C.Fhi
  have sp3 : t3.getReg .x2 = W F := (r3 _ (by decide)).trans I2.regs.r2
  have sp3n : (t3.getReg .x2).toNat = F := by rw [sp3, W, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  have ends : EndsAt t3 3 (lv.map Prod.fst) := by
    have HN : ∀ i < htN 3, TreeT.staged t2 i ((lv.map Prod.fst).getD i []) ∧ ∀ x ∈ (lv.map Prod.fst).getD i [], InChain x := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
      have h := I2.nodes i hi
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      exact h
    refine ⟨by rw [List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
    obtain ⟨a, b, c⟩ := (HN i hi).1.2 j hj
    exact ⟨(m3 _).trans a, (m3 _).trans b, (m3 _).trans c⟩
  have hFhi := C.Fhi; rw [hmb] at hFhi
  have htab3 : MsTabAt t3 tab 3 := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [m3, I2.mem _ (by simp only [tW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [hn]; omega)]
    exact htab i hi
  have hrun := hMs t3 (lv.map Prod.fst) tab p3 htab3 ht8 (by rw [sp3n]; omega) hthi ends
    ⟨by rw [sp3n]; exact C.F8, by rw [sp3n]; unfold VM_HI at hFvm; omega, by rw [sp3n]; omega⟩ (by rw [sp3n]; omega)
    (x10.trans (I2.tab.trans ha6)) x11 x12
  show GuestRun t2 (searchP (htCtx 3 0 (lv.map Prod.fst)) (htShape 3) (htHeight 3) >>= fun t =>
    pure ((⟨t⟩ : TreeOut), lv.map Prod.snd)) _ _ _
  refine (GuestRun.steps a3 le_rfl (GuestRun.bind (f := fun t => (pure ((⟨t⟩ : TreeOut), lv.map Prod.snd) : OracleComp HashSpec _))
    (K' := 390) (B' := 0) hrun fun t4 top ⟨⟨p4, r4, m4⟩, q4⟩ => ?_)).mono le_rfl (Nat.le_of_eq (Nat.add_zero _)) (fun _ _ h => h)
  rw [stk, sp3n] at m4
  obtain ⟨t5, a5, p5, r5, m5, z2, zs⟩ := tr_exit t4 (p4.trans (by rw [ra3]; decide)) ((r4 _ (by decide)).trans sp3) C.F8
    (by unfold VM_HI at hFvm ⊢; omega) C.Fhi
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t5 :=
    fun b hb => by rw [m5, m4 b hb, m3]
  simp only [MS_STATE, MS_TAB_END] at M5 ⊢
  have sv : ∀ p ∈ treeSave, t5.getReg p.1 = g.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    exact I2.saved p hp
  refine GuestRun.steps a5 le_rfl (GuestRun.ret ⟨⟨?_, fun reg hreg => ?_, fun b hb => ?_⟩, fun lf hlf => ?_, ?_⟩)
  · rw [p5, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    have := I2.saved (.x1, 0) (by decide)
    rw [Nat.add_zero] at this
    exact congrArg (· &&& ~~~1#64) this
  · by_cases h2 : reg = .x2
    · rw [h2, z2, hx2]
    by_cases hs : reg ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : reg ∉ treeAll := fun h => (h1 reg h).elim hreg (fun h => h.elim h2 hs)
      have hcl3 : ∀ r : Reg, r ∉ callerClob → r ∉ [Reg.x1, .x10, .x11, .x12] := fun r => by cases r <;> decide
      rw [r5 reg (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r4 reg hreg, r3 reg (hcl3 reg hreg), I2.keep reg hA]
  · have hb' := hb
    simp only [stk, hF, Nat.add_sub_cancel, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
    rw [M5 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        I2.mem b (by simp only [tW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · have e : (lv.map Prod.snd).getD lf [] = (lv.getD lf ([], [])).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases lv[lf]? <;> rfl
    rw [e]
    exact slots_keep hlf (I2.slots lf hlf) fun b h1 h2 => M5 b (by
      simp only [SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2 ⊢
      unfold VM_HI at hFvm; omega)
  · have x5 : t5.getReg .x10 = t4.getReg .x10 := r5 _ (by decide)
    cases top with
    | none => exact x5.trans q4
    | some p => exact ⟨x5.trans q4.1, q4.2.congr m5⟩

end ShrincsGolfCandidate.S2769.Machine.TreeCold
