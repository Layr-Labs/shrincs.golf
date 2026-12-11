import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Hash

/-!
S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790).

# `bgs_verify`: tools

`Sim` is `SimRun` in the verify image with one number for steps and for cycles besides the hash calls. `Env` holds what the routine reads and never
writes; `Fr` is what stays true all the way; `Lv` adds what stays true within one round.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

/-! ### `hout_node_c1` of the verifier (10 insns: 9 body + 1 `ret`): its own list, the offset 64 in its three loads, based on `gp = 0x1000`.
From bal7hazar's PR #785 (submission 785fa04e). -/

private def hnc1VfBlk : List (BitVec 32) := CODE_VF_hout_node_c1.take 9
shrincs_block hnc1VfSym := symRun {} hnc1VfBlk 0x1000#64 20
private theorem hnc1VfIndep : allPcIndep hnc1VfBlk = true := rfl
private theorem hnc1VfPres : regFilePreserved houtNodeC1Clob hnc1VfSym.res.st.regs = true := rfl
private theorem hnc1VfMemNil : hnc1VfSym.res.st.mem = [] := rfl

theorem houtNodeC1Vf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_VF_hout_node_c1) (s : MachineState) (hpc : s.pc = base) (hx3 : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 H)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    ∃ t : MachineState,
      Steps image s 10 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 nd ∧
      t.getReg .x11 = nodeLo1 nd ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro nd
  have hsub : CodeAt image base hnc1VfBlk := by
    simpa [hnc1VfBlk] using CodeAt.sub hcode 0 9 (by decide)
  have hobl : hnc1VfSym.res.obligs s := by
    simp only [Result.obligs, hnc1VfSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, and_true] <;> decide
  have hst := symRun_reloc hnc1VfSym hnc1VfIndep hsub s hpc hobl
  set u := hnc1VfSym.res.st.toState s (hnc1VfSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu, SymState.toState_pc, hnc1VfSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 9 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnc1VfPres s _
  obtain ⟨hp0, hp1, hp2⟩ := node_c1_parts ans H hH0 hH256
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, hnc1VfSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hx3]
    exact (show s.getMem 4160#64 = ans.extractLsb' 0 64 from hm0).trans hp0.symm
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1VfSym.res, RegFile.get,
      E.eval, Addr.eval, BinOp.eval, hx3]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 7) >>> 7) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) <<< 57)) = _
    rw [hm8, hm16, ha3, hp1]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1VfSym.res, RegFile.get,
      E.eval, Addr.eval, BinOp.eval, hx3]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) >>> 7 = _
    rw [hm16, ha3, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnc1VfMemNil s _ a

theorem houtNodeChainVf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_VF_hout_node_c1) (s : MachineState) (hpc : s.pc = base) (hx3 : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256) (ha3 : s.getReg .x13 = 135#64)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 10 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) :=
  houtNodeC1Vf_spec hcode s hpc hx3 ans HI_A (by decide) (by decide) ha3 hm0 hm8 hm16

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Simulation with one bound -/

def Sim (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (K B : Nat) (Q : MachineState → α → Prop) : Prop :=
  SimRun verifyImage s ideal K (fun t r c => Q t r ∧ Cost c K B)

theorem Sim.mono {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K B K' B' : Nat} {Q Q' : MachineState → α → Prop}
    (h : Sim s i K B Q) (hK : K ≤ K') (hB : B ≤ B') (hQ : ∀ t a, Q t a → Q' t a) : Sim s i K' B' Q' :=
  SimRun.conseq h hK fun t a c ⟨hq, h1, h2⟩ _ => ⟨hQ t a hq, by omega, h2.trans hB⟩

theorem Sim.pure {s : MachineState} {α : Type} {a : α} {Q : MachineState → α → Prop} (h : Q s a) : Sim s (pure a) 0 0 Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨h, by simp [Cost]⟩

theorem Sim.steps {s t : MachineState} {k cyc : Nat} {α : Type} {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Prop}
    (hs : Steps verifyImage s k cyc t) (K1 : Nat) (h1 : k ≤ K1) (h2 : cyc ≤ K1) (h : Sim t i K B Q) : Sim s i (K1 + K) B Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨hq, h3, h4⟩, _, hc⟩ _ => by
    subst hc; exact ⟨hq, by simp only [Cost, ExecCost.add, Nat.zero_add]; constructor <;> omega⟩

theorem Sim.bind {s : MachineState} {α β : Type} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K B K' B' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Sim s i K B P) (h' : ∀ t a, P t a → Sim t (j a) K' B' Q) : Sim s (i >>= j) (K + K') (B + B') Q :=
  SimRun.bind_flat h fun t a c ⟨hp, h1, h2⟩ _ => (h' t a hp).conseq le_rfl fun u b c' ⟨hq, h3, h4⟩ _ =>
    ⟨hq, by simp only [Cost, ExecCost.add, Nat.mul_add] at *; constructor <;> omega⟩

/-! ### Blocks of the routine -/

theorem blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg ((CODE_bgs_verify.drop off).take n) pc fuel = some r) (hp : pc = VF_PC_bgs_verify + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_bgs_verify.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_VF_bgs_verify off n hl) s hpc ho

theorem resRegs {clob : List Reg} {r : Result} (h : regFilePreserved clob r.st.regs = true) (s : MachineState) : RegsPreserved clob s (r.toState s) :=
  SymState.regsPreserved h s _
theorem resMem {r : Result} (h : r.st.mem = []) (s : MachineState) (a : Word) : (r.toState s).getMem a = s.getMem a := SymState.memEq_of_nil h s _ a

/-- Symbolic start state with `x3 = 0x1000` (set once in the prologue). -/
def σG : SymState := ⟨RegFile.init.set .x3 (.c 0x1000#64), [], []⟩

theorem σG_toState (s : MachineState) (h3 : s.getReg .x3 = 0x1000#64) : σG.toState s s.pc = s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> first | rfl | exact h3.symm

/-- A block that reads the base `x3 = 0x1000`. -/
theorem blkG (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRunAux cfg ((CODE_bgs_verify.drop off).take n) pc fuel σG = some r) (hp : pc = VF_PC_bgs_verify + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_bgs_verify.length)
    (s : MachineState) (hpc : s.pc = pc) (h3 : s.getReg .x3 = 0x1000#64) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_sound cfg verifyImage s _ _ _ _ r h (by rw [hp]; exact CodeAt.sub codeAt_VF_bgs_verify off n hl) ((Oblig.all_iff s _).mp ho)).1
  rwa [← hpc, σG_toState s h3] at this

theorem resRegsG {clob : List Reg} {r : Result} (h : regFilePreserved (.x3 :: clob) r.st.regs = true) (hk : r.st.regs.get .x3 = .c 0x1000#64)
    (s : MachineState) (h3 : s.getReg .x3 = 0x1000#64) : RegsPreserved clob s (r.toState s) := by
  intro x hx
  by_cases e : x = .x3
  · subst e; rw [Result.toState_getReg, hk, h3]; rfl
  · exact resRegs h s x (by simp [e, hx])

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-! ### What stays true -/

structure Env (gd : GoodDigest) (p : ParsedSig) where
  s0 : MachineState
  sp : Word
  ra : Word
  ro : RodataAt s0
  sig : SigInMem s0 p
  dg : DigMem s0 gd
  sl : SlotsInMem s0 gd.pos p
  hd : ∀ j, p.hi j < 135
  non : p.non 4 < 128
  al : sp.toNat % 8 = 0
  lo : 0x200000 ≤ sp.toNat
  hi : sp.toNat + 144 ≤ RODATA_LO

variable {gd : GoodDigest} {p : ParsedSig}

def Env.rg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260), (e.sp.toNat, e.sp.toNat + 144)]

structure Fr (e : Env gd p) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = e.sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 gd.pos.nat
  mem : MemEqOutside e.rg e.s0 s
  ra : s.getMem e.sp = e.ra
  gp : RegsPreserved (.x3 :: .x2 :: allClob) e.s0 s
  x3 : s.getReg .x3 = 0x1000#64

/-- The stack slot at offset `k`. -/
theorem Env.slot (e : Env gd p) {k : Nat} (hk : k < 144) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at this; omega)]

theorem Env.slotOk (e : Env gd p) {k : Nat} (hk : k + 8 ≤ 144) (h8 : k % 8 = 0) : accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al
  exact accessValid_of_nat _ 8 (by rw [e.slot (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [e.slot (by omega)]; omega)

theorem Fr.get {e : Env gd p} {s : MachineState} (h : Fr e s) (a : Nat)
    (ha : (0x1060 ≤ a ∧ a < 0x1240) ∨ (0x1260 ≤ a ∧ a < 0x200000) ∨ (RODATA_LO ≤ a ∧ a < 2 ^ 64)) :
    s.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := by
  have h1 := e.lo; have h2 := e.hi
  refine h.mem _ fun rng hr => ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> unfold RODATA_LO at * <;> omega

/-- Memory changes of the called routines. -/
def callRg : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260)]

theorem callRg_slot (e : Env gd p) {k : Nat} (hk : k < 144) :
    ∀ rng ∈ callRg, (e.sp + BitVec.ofNat 64 k).toNat < rng.1 ∨ rng.2 ≤ (e.sp + BitVec.ofNat 64 k).toNat := by
  have h1 := e.lo
  intro rng hr
  rw [e.slot hk]
  simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only <;> omega

theorem hash_callRg {s t : MachineState} (h : MemEqOutside hashBufRange s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [hashBufRange, List.mem_singleton] at hr; subst hr; simp [callRg])
theorem digs_callRg {s t : MachineState} (h : MemEqOutside [(0x1240, 0x1260)] s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [List.mem_singleton] at hr; subst hr; simp [callRg])
theorem memAll {rg : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rg s t := fun a _ => h a

theorem Fr.step {e : Env gd p} {s t : MachineState} (h : Fr e s) {c : List Reg} (hr : RegsPreserved c s t) (hm : MemEqOutside callRg s t)
    (hc : ∀ r ∈ [Reg.x2, .x8], r ∉ c) (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Fr e t where
  gp := h.gp.trans hr (fun _ h => h) (fun r hm => List.mem_cons_of_mem _ (hg r hm))
  x3 := (hr _ (fun hm => absurd (hg _ hm) (by decide))).trans h.x3
  x2 := (hr _ (hc _ (by simp))).trans h.x2
  x8 := (hr _ (hc _ (by simp))).trans h.x8
  mem := h.mem.trans (hm.mono fun a ha rng hr => ha rng (by
    simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [Env.rg]))
  ra := by
    have := hm (e.sp + BitVec.ofNat 64 0) (callRg_slot e (by omega))
    rw [BitVec.add_zero] at this; exact this.trans h.ra

structure Lv (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Fr e s where
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)

theorem caps_le (r : Nat) : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide

theorem Lv.step {e : Env gd p} {r : Nat} {s t : MachineState} (h : Lv e r s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Lv e r t where
  toFr := h.toFr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x9 := (hr _ (hc _ (by simp))).trans h.x9
  x24 := (hr _ (hc _ (by simp))).trans h.x24
  x21 := (hr _ (hc _ (by simp))).trans h.x21
  rnd := (hash_callRg hm _ (callRg_slot e (k := 104) (by omega))).trans h.rnd
  digs := fun d hd => by
    have := caps_le r
    refine (hm _ fun rng hr => ?_).trans (h.digs d hd)
    simp only [hashBufRange, List.mem_singleton] at hr; subst hr
    right; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega

/-! ### Constants, addresses and bounds -/

theorem rnd_cap : ∀ r < 15, ∀ d < roundL r, (extractByte (roWords.getD (89 + r) 0) d).zeroExtend 64 = BitVec.ofNat 64 (S2795.cap r d) := by decide +kernel
theorem rnd_lvl : ∀ r < 14, (extractByte (roWords.getD (89 + r) 0) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r) := by decide +kernel
theorem rnd_off : ∀ r < 15, (extractByte (roWords.getD (89 + r) 0) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem Fr.rndW {e : Env gd p} {s : MachineState} (h : Fr e s) {r : Nat} (hr : r < 15) :
    s.getMem (BitVec.ofNat 64 (RO_RND + 8 * r)) = roWords.getD (89 + r) 0 := by
  rw [h.get _ (by unfold RO_RND RODATA_LO; omega), ← e.ro (89 + r) (by omega)]
  congr 2; unfold RO_RND RODATA_LO; omega

theorem roundL_le (r : Nat) : 2 ≤ roundL r ∧ roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
theorem roundL_caps : ∀ r < 15, roundL r ≤ (S2795.caps r).length := by decide
theorem cap_le : ∀ r < 15, ∀ d < 4, S2795.cap r d ≤ 19 := by decide
theorem edge_le : ∀ r < 15, ∀ d < roundL r, 1 + ftsEdgeOff r + d < 133 := by decide

theorem owner_lt (gd : GoodDigest) (r : Nat) : gd.owner r < 512 := by
  unfold GoodDigest.owner
  cases r with
  | zero =>
    have h1 : gd.pos.U ≤ 64 := by
      unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
    have h2 : 0 < gd.pos.U := Nat.two_pow_pos _
    exact lt_of_lt_of_le (Nat.mod_lt _ h2) (by omega)
  | succ r => unfold CodeW.owner; split_ifs
              · exact Nat.mod_lt _ (by decide)
              · decide

theorem leaf_lt (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.leaf r < 2 ^ roundL r := by
  rw [Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt

theorem digits_mem (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.digits r ∈ CodeW.words r := by
  rw [Choice.digits, dif_pos hr, CodeW.digitsOf]
  have h : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem digit_le (gd : GoodDigest) {r d : Nat} (hr : r < 15) (hd : d < (S2795.caps r).length) : (gd.ch.digits r).getD d 0 ≤ S2795.cap r d := by
  obtain ⟨h1, _, h3⟩ := CodeW.words_spec r hr _ (digits_mem gd hr)
  have ec : CodeW.caps r = S2795.caps r := rfl
  have ed : CodeW.cap r d = S2795.cap r d := by unfold CodeW.cap; rw [ec]; rfl
  rw [ec] at h1
  exact ed ▸ h3 d (by omega)

theorem word1 (pos ow : Nat) (hpos : pos < 2 ^ 40) (how : ow < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 ow <<< 48) = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
  rw [bv_or_shift_eq_add (k := 48) (by omega) (by decide) (by omega)]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hpos, Nat.mod_eq_of_lt how]; simp

/-- Headers as the code builds them. -/
theorem hdrGuard (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    ((768#64 ||| (BitVec.ofNat 64 r <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_GUARD, show (3#64 <<< 8 : Word) = 768#64 from rfl] using h
theorem hdrGuard' (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 r <<< 12) ||| 768#64) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 768#64]; exact hdrGuard r idx d hr hi hd
theorem hdrNode (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 r <<< 12) ||| 1280#64) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_NODE r idx d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 1280#64]
  have h := packHdr0_or_fields 0 KIND_BGS_NODE r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_NODE, show (5#64 <<< 8 : Word) = 1280#64 from rfl] using h
theorem hdrLeaf (r lf : Nat) (hr : r < 16) (hi : lf < 4096) :
    ((BitVec.ofNat 64 r <<< 12) ||| 1024#64) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 1024#64]
  have h := packHdr0_or_fields 0 KIND_BGS_LEAF r lf 0 0 (by decide) (by decide) hr hi (by decide) (by decide)
  simpa [KIND_BGS_LEAF, show (4#64 <<< 8 : Word) = 1024#64 from rfl] using h
theorem hdrMerkle (idx k : Nat) (hi : idx < 4096) (hk : k < 32) :
    ((BitVec.ofNat 64 idx <<< 16) ||| 1536#64) ||| (BitVec.ofNat 64 k <<< 28) = packHdr0 0 KIND_BGS_MERKLE 0 idx k 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx <<< 16) 1536#64]
  have h := packHdr0_or_fields 0 KIND_BGS_MERKLE 0 idx k 0 (by decide) (by decide) (by decide) hi hk (by decide)
  simpa [KIND_BGS_MERKLE, show (6#64 <<< 8 : Word) = 1536#64 from rfl] using h
theorem hdrLast (lf : Nat) (hi : lf < 4096) : 536929024#64 ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_GUARD 14 lf 2 0 0 := by
  rw [← hdrGuard 14 lf 2 (by decide) hi (by decide), BitVec.or_assoc (768#64 ||| _), BitVec.or_comm (BitVec.ofNat 64 lf <<< 16), ← BitVec.or_assoc]
  rfl

/-- `andi x, 1` as a test of the parity. -/
theorem and1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]
theorem xor1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have h : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow hn (by decide)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt h]
theorem shr1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]

/-! ### The called routines -/

theorem chainCall (s : MachineState) (hpc : s.pc = VF_PC_run_chain) (pos r ow d idx start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h3 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0)
    (h4 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) (h7 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (26 + 21 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside hashBufRange s t) := by
  have h := runChain_spec codeAt_VF_run_chain s hpc KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) start steps _ nd hb hn.1 hn.2.1 hn.2.2 h3 h4 h5 h6 h7
  rw [chainIdeal_eq_ftsChainM] at h
  refine h.conseq (by omega) ?_
  rintro t a c ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ _
  refine ⟨⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩, ?_, by omega⟩
  rw [h9, Nat.add_mul] at *; omega

theorem mergeCall (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (h0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0) (h1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hl : NodeRegs s .x12 .x13 .x14 l) (hr : NodeRegs s .x15 .x16 .x17 r) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 20 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside hashBufRange s t) := by
  refine (hashMergeN_spec codeAt_VF_hash_merge_m s hpc kind layer word1 idx1 idx2 step l r h0 h1 hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2).conseq le_rfl ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
