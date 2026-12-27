-- Modified 2026-12-22 (Yukon, MG: one `sgS` for the walk's packet+hash and F2's; ours): `batchFreshCode` is `jal x15,S; j`, `sgS`, `prepH3`, the save, `j` to the exit (`fExit`, in the walk's words at pc-2532) and `Lz.bR1`; `fresh_run` 58; x15 in `freshClob`/`workClob`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.UOne
import ShrincsGolfCandidate.Match.Machine.SrChain

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
variable {im : Image} {pc : Word}
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def freshSetup : List (BitVec 32) := [
  0x00060c13#32, 0x000c8813#32, 0x00038c93#32, 0x000b0d93#32, 0x00001b37#32, 0x00020693#32,
  0xfff38713#32, 0x00171313#32, 0x00670733#32, 0x00371713#32, 0x01370733#32]

def freshAddr : List (BitVec 32) := [
  0x000a8313#32]

def freshExit : List (BitVec 32) := [
  0x000c0613#32, 0x000c8393#32, 0x00080c93#32, 0x000d8b13#32, 0x000a0313#32, 0x001a0a13#32,
  0x018a8a93#32]

/-- Yukon MG (ours): the walk's packet + hash and F2's batch-fresh copy merged into `sgS` (S's exit beq is the
walk's, to 0x3420; F2's is never taken, `node ≠ 1`), `jalr x0,0(x15)` returning to the caller. -/
def packetCodeS : List (BitVec 32) := packetCodeW.take 13 ++ [0xdc640a63#32]
def sgS : List (BitVec 32) := packetCodeS ++ askCode ++ ecallCode ++ reduceCode ++ [0x00078067#32]

/-- MG: F2 at pc+220: setup, `jal x15,S; j pc+396`, S (pc+272), 3 prepare words, the save (pc+396), `j` to F2's
exit (pc-2532), `Lz.bR1`; the exit (`freshExit`, `jalr x0,0(x1)`) is in the walk's freed words. -/
def batchFreshCode := freshSetup ++ [0x008007ef#32,0x0800006f#32] ++ sgS ++
  [0xfe000893#32,0x9d1fe0ef#32,0x2e80106f#32] ++ freshAddr ++ saveCode ++ [0xc78ff06f#32,0xf89fe06f#32]

abbrev fExit := freshExit ++ [0x00008067#32]

structure FreshBlocks (image : Image) (b : Word) : Prop where
  setup : CodeAt image (b+220) freshSetup
  call : CodeAt image (b+264) [0x008007ef#32,0x0800006f#32]
  shared : CodeAt image (b+8+264) sgS
  addr : CodeAt image (b+396) freshAddr
  save : CodeAt image (b+400) saveCode
  link : CodeAt image (b+420) [0xc78ff06f#32]
  finish : CodeAt image (b+220+0xfffffffffffff540#64) fExit

theorem fresh_blocks (hc : CodeAt im (pc+220) batchFreshCode)
    (ex : CodeAt im (pc+220+0xfffffffffffff540#64) fExit) : FreshBlocks im pc := by
  refine ⟨?_,?_,?_,?_,?_,?_,ex⟩
  · rw [show pc+220 = pc+220+0 from (BitVec.add_zero _).symm]; exact CodeAt.sub hc 0 11 (by decide)
  · rw [show pc+264 = pc+220+44 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hc 11 2 (by decide)
  · rw [show pc+8+264 = pc+220+52 by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl]; exact CodeAt.sub hc 13 28 (by decide)
  · rw [show pc+396 = pc+220+176 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hc 44 1 (by decide)
  · rw [show pc+400 = pc+220+180 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hc 45 5 (by decide)
  · rw [show pc+420 = pc+220+200 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hc 50 1 (by decide)

/-! C18: the walk packet's symbolic facts (copies of SrLazyEnd's private `packet_*W` lemmas). -/

theorem packet_obligS (s : MachineState) (i x y : Nat)
    (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES) :
    packetBlockW.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,packetBlockW.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,l,r,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

theorem packet_memS (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (packetStateW s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [packetBlockW.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

theorem packet_wordsS (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := packetStateW s z
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ∧
    t.getMem 4112#64 = s.getMem (s.getReg .x13) ∧
    t.getMem 4120#64 = s.getMem (s.getReg .x13+8#64) ∧
    t.getMem 4128#64 = s.getMem (s.getReg .x14) ∧
    t.getMem 4136#64 = s.getMem (s.getReg .x14+8#64) ∧
    t.getMem 4144#64 = 0 ∧ t.getMem 4152#64 = 0 := by
  simp [packetStateW,SymState.toState_getMem,packetBlockW.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

shrincs_block packetBlockS := symRun { noAlias := true } packetCodeS 0x1000#64 14

/-- MG: S's packet (`packet_atW`'s run, exit beq to pc-2288). -/
theorem packet_atS (c : CodeAt im (pc+264) sgS) (s : MachineState) (hp : s.pc = pc+264)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT layer j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+0xfffffffffffff710#64 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w)) := by
  have a := symRun_reloc packetBlockS rfl (CodeAt.sub c 0 14 (by decide)) s (by rw [hp]; simp)
    (packet_obligS s i x y hi node base l r ax lx bx ay ly by')
  let z := packetBlockS.res.pc.eval s + (pc+264+BitVec.ofNat 64 (4*0)-4096#64)
  have mem := packet_memS s z base
  refine ⟨packetStateW s z,a,?_,SymState.regsPreserved rfl s _,mem,?_⟩
  · change (if s.getReg .x8 == 1#64 then 1544#64 else 4152#64) + (pc+264+BitVec.ofNat 64 (4*0)-4096#64) = _
    have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
      rw [node.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    rw [show pc+264+BitVec.ofNat 64 (4*0) = pc+264 from BitVec.add_zero _]
    by_cases h : s.getReg .x8 = 1#64
    · simpa [h,eq.mp h] using bv_reloc_off pc 264 1544 0xfffffffffffff710#64 rfl
    · simpa [h,mt eq.mpr h] using bv_reloc_off pc 264 4152 320 rfl
  · intro hn
    obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := packet_wordsS s z base
    rw [node.row,bv_ofNat_add (stateAddr i) 16,header hn] at w0
    rw [l,vl.1] at w2
    rw [l,bv_ofNat_add x 8,vl.2.1] at w3
    rw [r,vr.1] at w4
    rw [r,bv_ofNat_add y 8,vr.2.1] at w5
    have mask : hiMaskOf [v,w] = 0 := by rw [hiMaskOf_pair,vl.2.2,vr.2.2]
    unfold wireHN wireCircuit
    rw [mask]
    refine ⟨_,rfl,?_⟩
    intro n h
    interval_cases n
    · exact w0
    · exact (mem 4104#64 (by decide)).trans tree
    exacts [w2,w3,w4,w5,w6,w7]

theorem hash_blocksS (hS : CodeAt im (pc+264) sgS) : HashBlocks im pc := by
  refine ⟨?_,?_,?_⟩
  · rw [show pc+320 = pc+264+56 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hS 14 4 (by decide)
  · rw [show pc+336 = pc+264+72 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hS 18 1 (by decide)
  · rw [show pc+340 = pc+264+76 by rw [BitVec.add_assoc]; rfl]; exact CodeAt.sub hS 19 8 (by decide)

shrincs_block setupFresh := symRun {} freshSetup 0x1000#64 11
shrincs_block addrFresh := symRun {} freshAddr 0x1000#64 1
shrincs_block exitFresh := symRun {} freshExit 0x1000#64 7

def preFreshClob : List Reg := [.x6,.x13,.x14,.x16,.x22,.x24,.x25,.x27]

theorem fresh_start (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+220)
    {eb y : Nat} (eb' : s.getReg .x19 = BitVec.ofNat 64 eb)
    (hy : s.getReg .x7 = BitVec.ofNat 64 (y+1)) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+264 ∧ RegsPreserved preFreshClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = s.getReg .x4 ∧
      t.getReg .x14 = BitVec.ofNat 64 (eb+24*y) ∧ t.getReg .x22 = 0x1000 ∧
      t.getReg .x24 = s.getReg .x12 ∧ t.getReg .x25 = s.getReg .x7 ∧
      t.getReg .x16 = s.getReg .x25 ∧ t.getReg .x27 = s.getReg .x22 := by
  have a := symRun_reloc setupFresh rfl hc.setup s hp trivial
  refine ⟨_,a,bv_reloc_off pc 220 4140 264 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  have sub : s.getReg .x7 + (-1 : Word) = BitVec.ofNat 64 y := by
    rw [hy,← bv_ofNat_add y 1,BitVec.add_assoc]; exact BitVec.add_zero _
  change (((s.getReg .x7 + (-1 : Word)) + ((s.getReg .x7 + (-1 : Word)) <<< 1)) <<< 3)
    + s.getReg .x19 = _
  rw [sub,eb']
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]
  omega
shrincs_block linkFresh := symRun {} [0xc78ff06f#32] 0x1000#64 1

theorem fresh_return (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+420) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x6,.x7,.x12,.x20,.x21,.x22,.x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = s.getReg .x20 ∧
      t.getReg .x7 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x24 ∧
      t.getReg .x20 = s.getReg .x20+1 ∧ t.getReg .x21 = s.getReg .x21+24 ∧
      t.getReg .x22 = s.getReg .x27 ∧ t.getReg .x25 = s.getReg .x16 := by
  have fin : CodeAt im (pc+0xfffffffffffff61c#64) fExit := by
    rw [show pc+0xfffffffffffff61c#64 = pc+220+0xfffffffffffff540#64 by bv_omega]; exact hc.finish
  have l := symRun_reloc linkFresh rfl hc.link s hp trivial
  let s' := linkFresh.res.st.toState s (linkFresh.res.pc.eval s + (pc+420-4096#64))
  have ps : s'.pc = pc+0xfffffffffffff61c#64 := bv_reloc_off pc 420 1144 0xfffffffffffff61c#64 rfl
  have a := symRun_reloc exitFresh rfl (CodeAt.sub fin 0 7 (by decide)) s' (by rw [ps]; simp) trivial
  let u := exitFresh.res.st.toState s' (exitFresh.res.pc.eval s' + (pc+0xfffffffffffff61c#64+BitVec.ofNat 64 (4*0)-4096#64))
  have pu : u.pc = pc+0xfffffffffffff61c#64+BitVec.ofNat 64 (4*7) := by
    change (4124#64 : Word) + (pc+0xfffffffffffff61c#64+BitVec.ofNat 64 (4*0)-4096#64) = _
    bv_omega
  have hf : fetch im u = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at fin 7 0x00008067#32 rfl u pu).trans rfl
  have hs : ordinaryStep u (.base (.JALR .x0 .x1 0)) =
      some (u.setPC (u.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  have g1 : RegsPreserved [] s s' := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s'.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have e (r : Reg) : s'.getReg r = s.getReg r := g1 r (by simp)
  have g2 : RegsPreserved [.x6,.x7,.x12,.x20,.x21,.x22,.x25] s' u := SymState.regsPreserved rfl s' _
  have st : Steps im s 9 9 (u.setPC (u.getReg .x1 &&& ~~~1#64)) := l.trans (a.trans (Steps.step hf hs (Steps.refl _)))
  have m2 : ∀ a, u.getMem a = s'.getMem a := SymState.memEq_of_nil rfl s' _
  refine ⟨_,st,by
      show u.getReg .x1 &&& ~~~1#64 = _; rw [g2 _ (by decide),e],
    fun r hr => by rw [MachineState.getReg_setPC]; exact (g2 r hr).trans (e r),
    fun a => by rw [MachineState.getMem_setPC]; exact (m2 a).trans (m1 a),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [MachineState.getReg_setPC]
  all_goals first
    | exact (show _ = s'.getReg .x20 from rfl).trans (e _)
    | exact (show _ = s'.getReg .x25 from rfl).trans (e _)
    | exact (show _ = s'.getReg .x24 from rfl).trans (e _)
    | exact (show _ = s'.getReg .x20+1 from rfl).trans (by rw [e])
    | exact (show _ = s'.getReg .x21+24 from rfl).trans (by rw [e])
    | exact (show _ = s'.getReg .x27 from rfl).trans (e _)
    | exact (show _ = s'.getReg .x16 from rfl).trans (e _)

def freshClob : List Reg := [.x5,.x6,.x10,.x11,.x13,.x14,.x15,.x16,.x20,.x21,.x24,.x27,.x28,.x29]

def freshRange (P j : Nat) := [(0x1000,0x1008),(0x1010,0x1060),(P+24*j,P+24*(j+1))]

def workClob : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x22,.x24,.x25,.x27,.x28,.x29]

theorem fresh_store (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+396)
    {P j : Nat} (pa : P%8 = 0) (pe : P+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x21 = BitVec.ofNat 64 (P+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+420 ∧ RegsPreserved [.x6,.x7] s t ∧
      MemEqOutside [(P+24*j,P+24*(j+1))] s t ∧ EntAt t P j e ∧ fld 48 t P j = 0 := by
  have a := symRun_reloc addrFresh rfl hc.addr s hp trivial
  let u := addrFresh.res.st.toState s (addrFresh.res.pc.eval s + (pc+396-4096#64))
  have g : RegsPreserved [.x6] s u := SymState.regsPreserved rfl s _
  obtain ⟨t,z,pt,gt,mt,ent,_,zero⟩ := save_run hc.save u (bv_reloc_off pc 396 4100 400 rfl)
    P j pa pe e ptr lo hi top l r hl hr
  exact ⟨t,a.trans z,by rw [pt,BitVec.add_assoc]; rfl,g.trans gt (by decide) (by decide),
    mt,ent,zero⟩

theorem jal15 {s : MachineState} {off : BitVec 21} (hf : fetch im s = some (.base (.JAL .x15 off))) :
    Steps im s 1 1 ((s.setReg .x15 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  Steps.step hf (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]) (Steps.refl _)

/-- MG: F2's `jal x15,S` and S's packet (node ≠ 1: on to S's hash at pc+328, x15 = pc+268). -/
theorem fresh_packet (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+264)
    {i x y : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = 0) {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 j (k-1) 0 0) (ne : i ≠ 1) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = pc+8+320 ∧ t.getReg .x15 = pc+268 ∧
      RegsPreserved [.x6,.x7,.x15,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧ Packet t (wireHN 3 0 j (k-1) 0 v w) := by
  have hf : fetch im s = some (.base (.JAL .x15 8#21)) :=
    (CodeAt.fetch_at hc.call 0 0x008007ef#32 rfl s (by rw [hp]; simp)).trans rfl
  have st := jal15 hf
  let u := (s.setReg .x15 (s.pc + 4#64)).setPC (s.pc + signExtend21 8#21)
  have pu : u.pc = pc+8+264 := by
    change s.pc + signExtend21 8#21 = _; rw [hp,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have gu : RegsPreserved [.x15] s u := fun r hr => by
    change ((s.setReg .x15 _).setPC _).getReg r = _
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne s .x15 r _ (fun e => hr (by simp [e]))]
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => by
    change ((s.setReg .x15 _).setPC _).getMem a = _; rw [MachineState.getMem_setPC]; rfl
  have u15 : u.getReg .x15 = pc+268 := by
    change ((s.setReg .x15 _).setPC _).getReg .x15 = _
    rw [MachineState.getReg_setPC,hp,BitVec.add_assoc]; rfl
  obtain ⟨t,st2,pt,gt,mt,pkt⟩ := packet_atS hc.shared u pu hi
    (node.keep gu (by decide)) ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans l)
    ((gu _ (by decide)).trans r) ax lx bx ay ly by' ((mu _).trans tree)
    ⟨(mu _).trans vl.1,(mu _).trans vl.2.1,vl.2.2⟩ ⟨(mu _).trans vr.1,(mu _).trans vr.2.1,vr.2.2⟩
    (fun h => (mu _).trans (header h))
  rw [if_neg ne] at pt
  exact ⟨t,st.trans st2,pt,(gt _ (by decide)).trans u15,gu.trans gt (by decide) (by decide),
    fun a ha => (mt a ha).trans (mu a),pkt ne⟩

shrincs_block backFresh := symRun {} [0x0800006f#32] 0x1000#64 1

/-- MG: S's hash from pc+328, `jalr x0,0(x15)` to pc+268, `j pc+396`. -/
theorem fresh_hash (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+8+320)
    (x15 : s.getReg .x15 = pc+268)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 17 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+396 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t := by
  have z := hash_at (hash_blocksS hc.shared) s hp base m pkt
  rw [← bind_pure (hQuery q)]
  refine Amt.bind z (by decide) ?_
  rintro t a k c hk ⟨rfl,pt,lo,hi,gt,mt⟩
  have hf : fetch im t = some (.base (.JALR .x0 .x15 0)) :=
    (CodeAt.fetch_at hc.shared 27 0x00078067#32 rfl t (by rw [pt]; bv_omega)).trans rfl
  have hs : ordinaryStep t (.base (.JALR .x0 .x15 0)) =
      some (t.setPC (t.getReg .x15 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  have ev : (pc+268) &&& ~~~1#64 = pc+268 := by
    apply bv_and_not_one_of_even
    have h4 := hc.call.2.1
    rw [show pc+268 = pc+264+4#64 by rw [BitVec.add_assoc]; rfl,BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]; omega
  rw [(gt _ (by decide)).trans x15,ev] at hs
  have b := symRun_reloc backFresh rfl (CodeAt.sub hc.call 1 1 (by decide)) (t.setPC (pc+268))
    (by show pc+268 = _; bv_omega) trivial
  let v := backFresh.res.st.toState (t.setPC (pc+268)) (backFresh.res.pc.eval (t.setPC (pc+268)) +
    (pc+264+BitVec.ofNat 64 (4*1)-4096#64))
  have pv : v.pc = pc+396 := by
    change 4224#64 + (pc+264+BitVec.ofNat 64 (4*1)-4096#64) = _
    bv_omega
  refine (Amt.steps (k1 := 2) (K := 0) ((Steps.step hf hs (Steps.refl _)).trans b) le_rfl le_rfl
    (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  have gv : RegsPreserved [] (t.setPC (pc+268)) v := SymState.regsPreserved rfl _ _
  exact ⟨rfl,pv,(gv _ (by simp)).trans lo,(gv _ (by simp)).trans hi,
    fun x hx => (gv x (by simp)).trans (gt x hx),fun a ha => (mt a ha)⟩

theorem fresh_run (hc : FreshBlocks im pc) (s : MachineState) (hp : s.pc = pc+220)
    {node k i x y L R P j : Nat} {l r : PSt} {ends : List (List Node)}
    (hn : node < 412) (ne : node ≠ 1) (here : Here s node) (tree : s.getMem 0x1008 = 0)
    (ht : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*i))
    (hdr : s.getMem (BitVec.ofNat 64 (stateAddr node+16)) = packHdr0 0 KIND_H_HT 3 i (k-1) 0 0)
    (base : s.getReg .x4 = BitVec.ofNat 64 L) (eb : s.getReg .x19 = BitVec.ofNat 64 R)
    (lx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) (ry : s.getReg .x7 = BitVec.ofNat 64 (y+1))
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (P+24*j)) (mod : s.getReg .x23 = 135)
    (la : L%8 = 0) (ll : 0x700000 ≤ L) (le : L+16 ≤ MEMORY_BYTES)
    (ra : R%8 = 0) (rl : 0x700000 ≤ R) (re : R+24*y+16 ≤ MEMORY_BYTES)
    (pa : P%8 = 0) (pe : P+24*(j+1) ≤ MEMORY_BYTES)
    (vl : Val s L (l.at' x)) (vr : Val s (R+24*y) (r.at' y))
    (hx : x < 65535) (hy : y < 65535) :
    Amt im s (askP (htCtx 3 0 ends) k i l r (x,y)) 58 fun t e _ calls =>
      calls = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved freshClob s t ∧
      MemEqOutside (freshRange P j) s t ∧ EntAt t P j (record false j e) ∧ fld 48 t P j = 0 ∧
      t.getReg .x6 = s.getReg .x20 ∧ t.getReg .x20 = s.getReg .x20+1 ∧
      t.getReg .x21 = s.getReg .x21+24 := by
  obtain ⟨u,a,pu,gu,mu,u13,u14,u22,u24,u25,u16,u27⟩ := fresh_start hc s hp eb ry
  have hu : Here u node := ⟨(gu _ (by decide)).trans here.id,(gu _ (by decide)).trans here.row,
    (gu _ (by decide)).trans here.base⟩
  obtain ⟨v,b,pv,v15,gv,mv,pkt⟩ := fresh_packet hc u pu (by omega) hu u22 (u13.trans base)
    u14 la ll le (by omega) (by omega) re ((mu _).trans tree)
    (v := l.at' x) (w := r.at' y)
    ⟨(mu _).trans vl.1,(mu _).trans vl.2.1,vl.2.2⟩
    ⟨(mu _).trans vr.1,(mu _).trans vr.2.1,vr.2.2⟩ (k := k) (j := i) (fun _ => (mu _).trans hdr) ne
  have z := fresh_hash hc v pv v15 ((gv _ (by decide)).trans u22)
    (by rw [gv _ (by decide),gu _ (by decide),mod]) pkt
  simp only [askP,htCtx,if_neg ht,pure_bind]
  refine Amt.steps (k1 := 26) (K := 32) (a.trans b) le_rfl le_rfl (Amt.bind z (by decide) ?_)
  rintro w ans cost calls hcost ⟨rfl,pw,lo,hi,gw,mw⟩
  have right (r : Reg) (hr : r ∉ [Reg.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x28,.x29]) :
      w.getReg r = u.getReg r := (gv.trans gw (by decide) (by decide) r hr)
  let e : PEnt := ⟨merkleNodeOf ans,x,y,default⟩
  obtain ⟨f,c,pf,gf,mf,ent,zero⟩ := fresh_store hc w pw pa pe (record false j e)
    (by rw [right _ (by decide),gu _ (by decide),ptr]) lo hi (merkle_hiBit_zero (inMerkle_merkleNodeOf ans))
    ((right _ (by decide)).trans (u24.trans lx)) ((right _ (by decide)).trans (u25.trans ry))
    (by simp [e,record]; omega) (by simp [e,record]; omega)
  obtain ⟨t,d,pt,gt,mt,t6,t7,t12,t20,t21,t22,t25⟩ := fresh_return hc f pf
  have g : RegsPreserved workClob s f :=
    (gu.trans (show RegsPreserved [Reg.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x28,.x29] u w from right)
      (by decide) (by decide) : RegsPreserved workClob s w).trans gf (by decide) (by decide)
  refine (Amt.steps (k1 := 15) (K := 0) (c.trans d) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨rfl,by rw [pt,g _ (by decide)],?_,?_,?_,?_,t6.trans (g _ (by decide)),
    by rw [t20,g _ (by decide)],by rw [t21,g _ (by decide)]⟩
  · intro r hr
    by_cases hr7 : r = .x7
    · subst r; rw [t7,gf _ (by decide),right _ (by decide),u25]
    by_cases hr12 : r = .x12
    · subst r; rw [t12,gf _ (by decide),right _ (by decide),u24]
    by_cases hr22 : r = .x22
    · subst r; rw [t22,gf _ (by decide),right _ (by decide),u27]
    by_cases hr25 : r = .x25
    · subst r; rw [t25,gf _ (by decide),right _ (by decide),u16]
    rw [gt,g] <;> simp_all only [freshClob,workClob,List.mem_cons,List.not_mem_nil,or_false,not_or]
    all_goals tauto
  · intro a ha
    rw [mt,mf,mw,mv,mu]
    all_goals
      simp only [freshRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
      omega
  · simp only [EntAt,Val,lw,mt]; exact ent
  · unfold fld lw; rw [mt]; exact zero

structure FreshPlan where
  node : Nat
  k : Nat
  i : Nat
  x : Nat
  L : Nat
  R : Nat
  P : Nat
  dst : Nat
  limit : Nat
  marks : Nat
  l : PSt
  r : PSt
  F : List PEnt

namespace FreshPlan
variable (d : FreshPlan)

def stop := d.P+24*(d.F.length+d.limit)
def destEnd := d.dst+8*d.limit
def free (b e : Nat) := 0x1060 ≤ b ∧ e ≤ MEMORY_BYTES ∧
  (e ≤ d.P ∨ d.stop ≤ b) ∧ (e ≤ d.dst ∨ d.destEnd ≤ b)

structure Valid : Prop where
  hn : d.node < 412
  ne : d.node ≠ 1
  ht : ¬ (d.k = 0 ∨ d.k = 1 ∧ htDeep 3 ≤ 2*d.i)
  hx : d.x < 65535
  hy : d.r.es.length ≤ 65535
  left : d.L%8 = 0 ∧ 0x700000 ≤ d.L ∧ d.free d.L (d.L+16)
  right : d.R%8 = 0 ∧ 0x700000 ≤ d.R ∧ d.free d.R (d.R+24*d.r.es.length)
  parent : d.P%8 = 0 ∧ 0x700000 ≤ d.P ∧ d.stop ≤ MEMORY_BYTES
  output : 0x60000 ≤ d.dst ∧ d.destEnd ≤ MEMORY_BYTES ∧ (d.destEnd ≤ d.P ∨ d.stop ≤ d.dst)
  markTable : d.free d.marks (d.marks+8*d.r.es.length)

def changed : List Reg := [.x1,.x7,.x15,.x22,.x26] ++ freshClob

def modified (n : Nat) := [(0x1000,0x1008),(0x1010,0x1060),(d.P,d.P+24*n),(d.dst,d.destEnd)]

structure Source (s : MachineState) (fresh : Word) : Prop where
  here : Here s d.node
  tree : s.getMem 0x1008 = 0
  hdr : s.getMem (BitVec.ofNat 64 (stateAddr d.node+16)) = packHdr0 0 KIND_H_HT 3 d.i (d.k-1) 0 0
  base : s.getReg .x4 = BitVec.ofNat 64 d.L
  mod : s.getReg .x23 = 135
  vl : Val s d.L (d.l.at' d.x)
  vr : ∀ y < d.r.es.length, Val s (d.R+24*y) (d.r.at' y)
  table : s.getReg .x25 = BitVec.ofNat 64 d.marks
  branch : s.getReg .x30 &&& ~~~1#64 = fresh
  words : Wds s d.marks d.r.es.length (mark d.F d.x)

structure Parent (orig s : MachineState) (es : List PEnt) : Prop where
  len : es.length ≤ d.F.length+d.limit
  count : s.getReg .x20 = BitVec.ofNat 64 es.length
  next : s.getReg .x21 = BitVec.ofNat 64 (d.P+24*es.length)
  saved : Saved s d.P false es
  regs : RegsPreserved changed orig s
  mem : MemEqOutside (d.modified es.length) orig s

variable {d} {s t orig : MachineState} {es : List PEnt}

theorem Parent.frame {rs : List Reg} (h : d.Parent orig s es)
    (sub : ∀ r ∈ rs, r ∈ changed) (keep : Reg.x20 ∉ rs ∧ Reg.x21 ∉ rs)
    (g : RegsPreserved rs s t) (m : MemEqOutside [(d.dst,d.destEnd)] s t)
    (hd : d.Valid) : d.Parent orig t es := by
  have len := h.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := hd.parent.2.2
  have sep := hd.output.2.2
  unfold stop at bound sep
  have pay : Payload s t d.P es.length := by
    intro i hi
    have eq (j : Nat) (hj : j ≤ 16) :
        t.getMem (BitVec.ofNat 64 (d.P+24*i+j)) = s.getMem (BitVec.ofNat 64 (d.P+24*i+j)) := by
      apply m
      simp only [List.mem_singleton,forall_eq]
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact ⟨eq 0 (by decide),eq 8 (by decide),by unfold lw; rw [eq 16 le_rfl],
      by unfold fld lw; rw [eq 16 le_rfl]; exact id⟩
  refine ⟨len,(g _ keep.1).trans h.count,(g _ keep.2).trans h.next,
    pay.entries (by simp) h.saved,h.regs.trans g (fun _ x => x) sub,?_⟩
  intro a ha
  exact (m _ (fun b hb => ha b (by simp only [List.mem_singleton] at hb; simp [modified,hb]))).trans (h.mem a ha)

theorem Parent.read (h : d.Parent orig s es) (len : es.length ≤ d.F.length+d.limit)
    {b e : Nat} (free : d.free b e) (j : Nat) (lo : b ≤ j) (hi : j < e) :
    s.getMem (BitVec.ofNat 64 j) = orig.getMem (BitVec.ofNat 64 j) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨_,_,_,_⟩ := free
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [modified,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold stop at *
  omega

theorem Parent.source (h : d.Parent orig s es) (hd : d.Valid) (len : es.length ≤ d.F.length+d.limit)
    {fresh : Word} (a : d.Source orig fresh) : d.Source s fresh := by
  have ll := hd.left.2.2
  have rr := hd.right.2.2
  have head : d.free (stateAddr d.node+16) (stateAddr d.node+24) := by
    have := hd.hn
    have := hd.parent.2.1
    have := hd.output.1
    unfold free stateAddr
    have hm : MEMORY_BYTES = 2^24 := rfl
    omega
  refine ⟨⟨(h.regs _ (by decide)).trans a.here.id,(h.regs _ (by decide)).trans a.here.row,
    (h.regs _ (by decide)).trans a.here.base⟩,?_,(h.read len head _ le_rfl (by omega)).trans a.hdr,
    (h.regs _ (by decide)).trans a.base,(h.regs _ (by decide)).trans a.mod,
    ⟨(h.read len ll _ le_rfl (by omega)).trans a.vl.1,(h.read len ll _ (by omega) (by omega)).trans a.vl.2.1,a.vl.2.2⟩,
    ?_,(h.regs _ (by decide)).trans a.table,by rw [h.regs _ (by decide),a.branch],?_⟩
  · rw [h.mem,a.tree]
    have := hd.parent.2.1
    have := hd.output.1
    simp only [modified,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < 4096 ∨ 4104 ≤ 4104) ∧ (4104 < 4112 ∨ 4192 ≤ 4104) ∧
      (4104 < d.P ∨ _ ≤ 4104) ∧ (4104 < d.dst ∨ _ ≤ 4104)
    omega
  · intro y hy
    exact ⟨(h.read len rr _ (by omega) (by omega)).trans (a.vr y hy).1,
      (h.read len rr _ (by omega) (by omega)).trans (a.vr y hy).2.1,(a.vr y hy).2.2⟩
  · intro y hy
    exact (h.read len hd.markTable _ (by omega) (by omega)).trans (a.words y hy)
end FreshPlan

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open ShrincsGolfCandidate.S2769.Machine.Survive.Link

def partnersCode : List (BitVec 32) := [
  0x00005db7#32, 0x900d8d93#32, 0x01c4e283#32, 0x0484e303#32, 0x0884e383#32, 0x00028e63#32,
  0x010d8f13#32, 0x020d8f93#32, 0x000c8413#32, 0xfe838c93#32, 0xfffc0393#32, 0x01c0006f#32,
  0x020d8f13#32, 0x010d8f93#32, 0x000c0413#32, 0xfffc8393#32, 0xfe830c93#32, 0x0884e303#32,
  0x00139513#32, 0x00750533#32, 0x00351513#32, 0x00650533#32, 0x00053283#32, 0x00853303#32,
  0x005f3023#32, 0x006f3423#32, 0x087db023#32, 0x09fdb423#32, 0x070dbd03#32, 0x8d9ff0ef#32,
  0x00141393#32, 0x008383b3#32, 0x00339393#32, 0x01938ab3#32, 0x014ad403#32, 0x8f5ff0ef#32,
  0xa20d02e3#32, 0xfe0412e3#32, 0x07adb823#32, 0x00100413#32, 0x000404b7#32, 0x04048493#32,
  0x0204b023#32, 0x08700b93#32]

abbrev rootPC : Word := startPC + 12
abbrev u1P (i : Nat) : Word := rootPC + BitVec.ofNat 64 (4 * i)
abbrev u1C (i n : Nat) := (partnersCode.drop i).take n


def test (ok : List Nat → Bool) (l cr : Nat) : Judge :=
  ⟨fun a => (Clipped.readTarget l cr a).any ok,
   fun a => (Clipped.readTarget l cr a).any fun ds => !ok ds⟩
theorem layer_zero (t : Nat) : test (Clipped.admitWord 0) 0 t = PairedVerify.choose0 t := by
  have h : Clipped.admitWord 0 = HT0.accepted := by
    funext x
    simp only [Clipped.admitWord,if_true]
  rw [h]
  simp only [test,Clipped.readTarget,if_true]
  have a : (fun u => (HT0.checked t u).any HT0.accepted) = (PairedVerify.choose0 t).ok :=
    funext fun u => (HT0.judge_word t u).1.symm
  have b : (fun u => (HT0.checked t u).any (fun ds => !HT0.accepted ds)) = (PairedVerify.choose0 t).bad :=
    funext fun u => (HT0.judge_word t u).2.symm
  exact congrArg₂ Judge.mk a b
theorem layer_higher (l : Nat) (hl : l ≠ 0) (t : Nat) :
    test (Clipped.admitWord l) l t = Scheme.accU (skipOK l) l t := by
  have h : Clipped.admitWord l = skipOK l := by
    funext x
    simp only [Clipped.admitWord,hl,if_false]
  simp only [test,h,Clipped.readTarget,hl,if_false,Scheme.accU]
theorem check_none {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} (h : Clipped.readTarget y cr a = none) (j : Nat) :
    test ok y cr a = false ∧ (test ok y cr).stop j a = false ∧ (test ok y cr).left j a = j := by
  simp [test, Judge.stop, Judge.left, h]
theorem check_some {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} {ds : List Nat} (h : Clipped.readTarget y cr a = some ds) (j : Nat) :
    test ok y cr a = ok ds ∧ (ok ds = false → (test ok y cr).stop j a = (j == 0) ∧ (test ok y cr).left j a = j - 1) := by
  refine ⟨by simp [test, h], fun e => ?_⟩
  simp [test, Judge.stop, Judge.left, h, e]
def PartnersAt (im : Image) (cl : Prop := Clipped.Installed im) := OfferAt im cl ∧ CodeAt im rootPC partnersCode
variable {im : Image}
theorem u1_steps (hc : PartnersAt im) (i n : Nat) {r : Result} (h : symRun {} (u1C i n) (u1P i) 60 = some r) (hin : i + n ≤ partnersCode.length) (s : MachineState)
    (hpc : s.pc = u1P i) (ho : r.obligs s) : Steps im s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub hc.2 i n hin) s hpc ho
shrincs_block sideBlock := symRun {} (u1C 0 6) (u1P 0) 60
shrincs_block sideLeft := symRun {} (u1C 6 6) (u1P 6) 60
shrincs_block sideRight := symRun {} (u1C 12 6) (u1P 12) 60
shrincs_block fixedPtr := symRun {} (u1C 18 4) (u1P 18) 60
shrincs_block offerInit := symRun {} (u1C 28 2) (u1P 28) 60
shrincs_block offerEnd := symRun {} (u1C 38 6) (u1P 38) 60
shrincs_block pF := symRun {} (u1C 22 4) (u1P 22) 60
shrincs_block pG := symRun {} (u1C 26 2) (u1P 26) 60
shrincs_block lA := symRun {} (u1C 30 6) (u1P 30) 60
shrincs_block lB := symRun {} (u1C 36 1) (u1P 36) 60
shrincs_block lC := symRun {} (u1C 37 1) (u1P 37) 60
structure LP (U : Up) (F pt EB N : Nat) (P : Nat → Node) (v : Node) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : OfferFix U s
  oc : OC U pt s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s EB ps
  fx : Val s (fixA pt) v
  pt : ub s 136 = BitVec.ofNat 64 pt
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ x < N, Val s (EB + 24 * x) (P x)
structure GP (U : Up) (F pt EB N : Nat) : Prop where
  up : UpOK U
  pt : pt = UB + 16 ∨ pt = UB + 32
  F8 : F % 8 = 0
  F2 : F + 144 ≤ WDp.Dual.metaBase
  F1 : MS_TAB_END + 64 ≤ F
  E8 : EB % 8 = 0
  E1 : 0x110000 ≤ EB
  E2 : EB + 24 * N ≤ MS_TAB_END
  N1 : N < 2 ^ 16
def luClob : List Reg := .x8 :: .x21 :: offClob
theorem lhu2 (w : Word) : (extractHalfword w 2).zeroExtend 64 = (w <<< 16) >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
theorem lA_run (hc : PartnersAt im) (s : MachineState) (hpc : s.pc = u1P 30) (EB x : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (x + 1))
    (h8 : EB % 8 = 0) (hE : EB + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps im s 6 6 t ∧ t.pc = offerPC ∧ t.getReg .x1 = u1P 36 ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) ∧
      t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : (s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * x) := by
    rw [h0, t24, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * x) + 16#64 = BitVec.ofNat 64 (EB + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps hc 30 6 lA (by decide) s hpc ?_, by simp only [Result.toState_pc, lA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, lA.res, RegFile.get, E.eval] <;> decide, e, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have v2 : accessValid ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 20#64) 2 = true := by
      have hm : MEMORY_BYTES = 2 ^ 24 := rfl
      rw [e, show BitVec.ofNat 64 (EB + 24 * x) + 20#64 = BitVec.ofNat 64 (EB + 24 * x + 20) from (BitVec.ofNat_add ..).symm]
      exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have al : ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25).toNat % 8 = 0 := by rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, v2⟩
  · change (extractHalfword (s.getMem ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 16#64)) 2).zeroExtend 64 = _
    rw [lhu2, e, e16, fld32]; rfl
theorem lB_run (hc : PartnersAt im) (s : MachineState) (hpc : s.pc = u1P 36) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.pc = (if n = 0 then failPC else if q = 0 then u1P 38 else u1P 30) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps im s 1 1 _ := u1_steps hc 36 1 lB (by decide) s hpc (by simp [Result.obligs, lB.res, Oblig.all])
  have pB : (lB.res.toState s).pc = if n = 0 then failPC else u1P 37 := by
    simp only [Result.toState_pc, lB.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (lB.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (lB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize lB.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps im u 1 1 _ := u1_steps hc 37 1 lC (by decide) u pB (by simp [Result.obligs, lC.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, lC.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide
theorem lp_out {U : Up} {F pt EB N : Nat} (g : GP U F pt EB N) {s t : MachineState} (hm : MemEqOutside (offR64 F pt) s t) (a : Nat)
    (ha : UB + 128 ≤ a ∧ a < F - 64 ∨ fixA pt ≤ a ∧ a < fixA pt + 16) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.F2; have h2 := (show WDp.Dual.metaBase ≤ 2 ^ 24 by decide); have h3 := g.up.m; have h4 := g.up.y; have h5 := g.F1; have h6 := tabE
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases g.pt with h | h <;> rw [h]
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine hm _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
theorem chain_hd {ps : List Nat} (h : ∀ x ∈ ps, x < 2 ^ 16) : hd1 ps ≤ 2 ^ 16 := by
  cases ps with
  | nil => simp [hd1]
  | cons x l => have := h x (by simp); simp only [hd1]; omega
variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}
theorem LP.next (g : GP U F pt EB N) {x : Nat} {ps : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : LP U F pt EB N P v (x :: ps) n j s) (hx : ∀ y ∈ x :: ps, y < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x)) (hm : MemEqOutside (offR64 F pt) s t) (oc : OC U pt t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : LP U F pt EB N P v ps n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have o := lp_out g hm
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun y hy => o _ (by omega)) ps (fun y hy => hx y (by simp [hy])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun y hy => ⟨(o _ (by omega)).trans (h.vs y hy).1, (o _ (by omega)).trans (h.vs y hy).2.1, (h.vs y hy).2.2⟩⟩
def LPost (U : Up) (F pt EB : Nat) (f : Nat → Nat × Nat) (ps : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved luClob s t ∧ MemEqOutside (offR64 F pt) s t ∧
  match r with
  | .inr (n', j') => t.pc = u1P 38 ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ m = ps.length ∧ j' ≤ j ∧ κ ≤ 58 * m + 13800 * (j - j')
  | .inl none => t.pc = failPC ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = hitPC ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1) ∧ (∃ x ∈ ps, p = f x ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x)) ∧
      ∃ ds, Clipped.readTarget U.y U.cr a = some ds ∧ Clipped.admitWord U.y ds = true ∧ WDigs t ds (htL U.y)
theorem LPost.next {f : Nat → Nat × Nat} {x : Nat} {ps : List Nat} {n j j1 : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR64 F pt) s s1) (hj : j1 ≤ j) (hκ : κ1 ≤ 58 + 13800 * (j - j1)) (h : LPost U F pt EB f ps n j1 s1 t r κ m) :
    LPost U F pt EB f (x :: ps) (n + 1) j s t r (κ1 + κ) (1 + m) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun y hy => (a2 y hy).trans (hm y hy), ?_⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨b1, b2, b3⟩ := a3; exact ⟨b1, by omega, by omega⟩
  · obtain ⟨b1, b2, b3, ⟨y, b4, b5⟩, b6⟩ := a3; exact ⟨b1, by omega, by omega, ⟨y, by simp [b4], b5⟩, b6⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a3; exact ⟨b1, b2, b3, b4, by omega, by simp; omega, by omega, by omega⟩
theorem bud {L j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 13800 * (j - j1)) : 2 + (58 * L + 13800 * (j1 + 1)) ≤ 58 * (L + 1) + 13800 * (j + 1) - 8 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega
theorem loop_run (hc : PartnersAt im) (g : GP U F pt EB N) {c : Ctx} {k : Nat} {l r : PSt} {f : Nat → Nat × Nat} (hq : ∀ x < N, c.ask k 0 0 (l.at' (f x).1) (r.at' (f x).2) = msgQ U pt v (P x)) :
    ∀ (ps : List Nat) (n j : Nat) (s : MachineState), ps ≠ [] → s.pc = u1P 30 → LP U F pt EB N P v ps n j s → (∀ x ∈ ps, x < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt im s (offP c (test (Clipped.admitWord U.y) U.y U.cr) k l r (ps.map f) n j) (58 * ps.length + 13800 * (j + 1)) (LPost U F pt EB f ps n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | x :: ps, 0, _, _, _, _, _, _, h, _, _ => by omega
  | x :: ps, n + 1, j, s, _, hpc, h, hx, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := (show WDp.Dual.metaBase ≤ 2 ^ 24 by decide); have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have x1 := hx x (by simp)
    obtain ⟨u, su, pu, u1, u21, u8, ru, mu⟩ := lA_run hc s hpc EB x h.s9 h.s0 (by omega) (by omega)
    have mu' : MemEqOutside (offR64 F pt) s u := fun a _ => mu a
    have oc := h.oc
    have k1 : ∀ r, r ∉ [Reg.x1, .x7, .x8, .x21] → u.getReg r = s.getReg r := ru
    have ocu : OC U pt u := ⟨(k1 _ (by decide)).trans oc.t0, (k1 _ (by decide)).trans oc.a0, (k1 _ (by decide)).trans oc.a1, (k1 _ (by decide)).trans oc.a2, (k1 _ (by decide)).trans oc.a3,
      (k1 _ (by decide)).trans oc.a4, (k1 _ (by decide)).trans oc.a5, (k1 _ (by decide)).trans oc.a6, (k1 _ (by decide)).trans oc.a7, (k1 _ (by decide)).trans oc.s1,
      (k1 _ (by decide)).trans oc.s7, (k1 _ (by decide)).trans oc.s11⟩
    have one := oneSpec_of hc.1 u U F pt (EB + 24 * x) n j v (P x) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((k1 _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs x x1).1, (mu _).trans (h.vs x x1).2.1, (h.vs x x1).2.2⟩ ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩
      ((k1 _ (by decide)).trans h.n) (by omega) ((mu _).trans h.j) hj
    have hc1 : cW1 = 13800 := rfl
    simp only [List.map_cons, offP, hq x x1]
    have hfin : ∀ (t : MachineState) (a : BitVec 256) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR64 F pt) u t → j1 ≤ j → κ ≤ 48 + 13800 * (j - j1) →
        t.pc = u.getReg .x1 → OC U pt t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt im t (if (n + 1 == 1) = true then pure (.inl none) else offP c (test (Clipped.admitWord U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j1)
          (58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ) fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m') := fun t a κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR64 F pt) s t := fun y hy => (mt y hy).trans (mu y)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by rw [rt _ (by decide), u8, h.ch.1]
      have hps : ∀ y ∈ ps, y < 2 ^ 16 := fun y hy => (hx y (by simp [hy])).trans g6
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := lB_run hc t (pt'.trans u1) n (hd1 ps) (by omega) (lt_of_le_of_lt (chain_hd hps) (by decide)) t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR64 F pt) s w := fun y hy => (mw y).trans (mst y hy)
      have hb : 2 + (58 * ps.length + 13800 * (j1 + 1)) ≤ 58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ := bud hj1 hκ
      refine Amt.mono (Q := fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 58 * ps.length + 13800 * (j1 + 1)) sw hkw hkw ?_) hb (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw, msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      have ocw : OC U pt w := ⟨(rw' _).trans oct.t0, (rw' _).trans oct.a0, (rw' _).trans oct.a1, (rw' _).trans oct.a2, (rw' _).trans oct.a3, (rw' _).trans oct.a4, (rw' _).trans oct.a5, (rw' _).trans oct.a6,
        (rw' _).trans oct.a7, (rw' _).trans oct.s1, (rw' _).trans oct.s7, (rw' _).trans oct.s11⟩
      by_cases e : ps = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, by simp, hj1, by omega⟩
      · rw [if_neg (by cases ps with | nil => exact absurd rfl e | cons y l => simp [hd1])] at pw
        have hl := h.next g hx rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (loop_run hc g hq ps n j1 w e pw hl (fun y hy => hx y (by simp [hy])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := LPost.next (x := x) (κ1 := 8 + κ + 2) rsw msw hj1 (by omega) h'
        rwa [show 8 + (κ + (2 + κ')) = 8 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 8) (K := 58 * (ps.length + 1) + 13800 * (j + 1) - 8) su (by decide) (by decide) (Amt.bind one (by omega) ?_)).mono (by simp only [List.length_cons]; omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, rt, mt, H⟩
    cases hd : Clipped.readTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := check_none (ok := Clipped.admitWord U.y) hd j
      rw [a1, a2, a3]
      exact hfin t a κ j rt mt le_rfl (by omega) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := check_some (ok := Clipped.admitWord U.y) hd j
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR64 F pt) s t := fun y hy => (mt y hy).trans (mu y)
      rw [a1]
      by_cases ok : Clipped.admitWord U.y ds = true
      · simp only [if_pos ok] at H ⊢
        exact Amt.pure ⟨rst, mst, H.1, by omega, by omega, ⟨x, by simp, rfl, by rw [rt _ (by decide), u21]⟩, ds, hd, ok, H.2.1⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          exact Amt.pure ⟨rst, mst, H, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          exact hfin t a κ (j - 1) rt mt (by omega) (by omega) H.1 H.2.1 H.2.2.1 H.2.2.2
abbrev ptU (st : Nat) : Nat := if st % 2 = 1 then UB + 32 else UB + 16
theorem pF_run (hc : PartnersAt im) (s : MachineState) (hpc : s.pc = u1P 22) (A q pt e : Nat) (hA : A % 8 = 0 ∧ A + 16 ≤ 2 ^ 24) (hq : q % 8 = 0 ∧ q + 16 ≤ 2 ^ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 q) (h31 : s.getReg .x31 = BitVec.ofNat 64 pt) (h7 : s.getReg .x7 = BitVec.ofNat 64 e)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps im s 6 6 t ∧ t.pc = u1P 28 ∧ RegsPreserved [.x5, .x6] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 pt else if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 e else
      if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := by
  have e1 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h10]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (q + 8) := by rw [h30]; exact (BitVec.ofNat_add ..).symm
  have e3 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 q := by rw [h30, BitVec.add_zero]
  have e4 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 A := by rw [h10, BitVec.add_zero]
  have sF : Steps im s 4 4 _ := u1_steps hc 22 4 pF (by decide) s hpc (by
    simp only [Result.obligs, pF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3, e4, av hA.1 (by omega), av hq.1 (by omega), av (n := A + 8) (by omega) (by omega),
      av (n := q + 8) (by omega) (by omega), and_true])
  have fP : (pF.res.toState s).pc = u1P 26 := by simp only [Result.toState_pc, pF.res, E.eval] <;> decide
  have fR : RegsPreserved [.x5, .x6] s (pF.res.toState s) := SymState.regsPreserved rfl s _
  have fM : ∀ a, (pF.res.toState s).getMem a = if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := fun a => by
    rw [← e1, ← e2, ← e3, ← h10]; rfl
  generalize pF.res.toState s = u at *
  have g27 := (fR .x27 (by decide)).trans h27
  refine ⟨_, sF.trans (u1_steps hc 26 2 pG (by decide) u fP ?_), by simp only [Result.toState_pc, pG.res, E.eval] <;> decide,
    fun r hr => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (fR r hr), fun a => ?_⟩
  · simp only [Result.obligs, pG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g27]; decide
  · rw [← fM a, ← ubA, ← ubA, ← g27, ← h31, ← h7, ← fR .x31 (by decide), ← fR .x7 (by decide)]; rfl
open Packed
def sideClob : List Reg := [.x5,.x6,.x7,.x8,.x10,.x25,.x27,.x30,.x31]
structure First (s : MachineState) (st e x A B : Nat) : Prop where
  row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1)
  sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 1+24))) 1).toNat = st%2
  left : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 2+8))) 0).toNat =
    if st%2 = 1 then A else B
  right : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 3+8))) 0).toNat =
    if st%2 = 1 then B else A
  l : s.getReg .x24 = BitVec.ofNat 64 ((prU st e x).1+1)
  r : s.getReg .x25 = BitVec.ofNat 64 ((prU st e x).2+1)
structure Selected (s : MachineState) (st e x A B : Nat) : Prop where
  dest : s.getReg .x30 = BitVec.ofNat 64 (fixA (ptU st))
  pt : s.getReg .x31 = BitVec.ofNat 64 (ptU st)
  base : s.getReg .x6 = BitVec.ofNat 64 A
  idx : s.getReg .x7 = BitVec.ofNat 64 e
  head : s.getReg .x8 = BitVec.ofNat 64 (x+1)
  other : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B
  ub : s.getReg .x27 = BitVec.ofNat 64 UB
theorem side_run (hc : PartnersAt im) (s : MachineState) (hp : s.pc = u1P 0)
    {st e x A B : Nat} (h : First s st e x A B) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = u1P 18 ∧ Selected t st e x A B ∧
      RegsPreserved sideClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨row,sel,left,right,l,r⟩ := h
  have step : Steps im s 6 6 _ := u1_steps hc 0 6 sideBlock (by decide) s hp (by
    simp only [Result.obligs,sideBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row]
    decide)
  have f : (extractWord32 (s.getMem (s.getReg .x9+24#64)) 1).zeroExtend 64 =
      BitVec.ofNat 64 (st%2) := by
    rw [row,← sel]
    apply BitVec.eq_of_toNat_eq
    simp; rfl
  have lbase : (sideBlock.res.toState s).getReg .x6 = BitVec.ofNat 64 (if st%2 = 1 then A else B) := by
    change (extractWord32 (s.getMem (s.getReg .x9+72#64)) 0).zeroExtend 64 = _
    rw [row,← left]
    apply BitVec.eq_of_toNat_eq
    simp; rfl
  have rbase : (sideBlock.res.toState s).getReg .x7 = BitVec.ofNat 64 (if st%2 = 1 then B else A) := by
    change (extractWord32 (s.getMem (s.getReg .x9+136#64)) 0).zeroExtend 64 = _
    rw [row,← right]
    apply BitVec.eq_of_toNat_eq
    simp; rfl
  have pc : (sideBlock.res.toState s).pc = if st%2 = 1 then u1P 6 else u1P 12 := by
    change (if (extractWord32 (s.getMem (s.getReg .x9+24#64)) 1).zeroExtend 64 == 0#64
      then u1P 12 else u1P 6) = _
    rw [f]
    rcases Nat.mod_two_eq_zero_or_one st with h|h <;> rw [h] <;> decide
  have gu : RegsPreserved [.x5,.x6,.x7,.x27] s (sideBlock.res.toState s) := SymState.regsPreserved rfl s _
  have mu : ∀ a, (sideBlock.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have ub : (sideBlock.res.toState s).getReg .x27 = BitVec.ofNat 64 UB := rfl
  generalize sideBlock.res.toState s = u at *
  have l' := (gu .x24 (by decide)).trans l
  have r' := (gu .x25 (by decide)).trans r
  have back (n : Word) : n + 18446744073709551592#64 + 24#64 = n := by
    rw [BitVec.add_assoc,show 18446744073709551592#64 + 24#64 = 0#64 by decide,BitVec.add_zero]
  by_cases side : st%2 = 1
  · simp only [prU,if_pos side] at pc left right lbase rbase l' r'
    have run : Steps im u 6 6 _ := u1_steps hc 6 6 sideLeft (by decide) u pc (by simp [Result.obligs,sideLeft.res,Oblig.all])
    have g : RegsPreserved sideClob u (sideLeft.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_,step.trans run,rfl,?_,gu.trans g (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)⟩
    constructor <;> simp only [Result.toState_getReg,sideLeft.res,RegFile.get,E.eval,BinOp.eval,ub,
      lbase,rbase,l',r',ptU,if_pos side,ofN_dec,BitVec.add_zero,back] <;> rfl
  · simp only [prU,if_neg side] at pc left right lbase rbase l' r'
    have r9 := (gu .x9 (by decide)).trans row
    have run : Steps im u 6 6 _ := u1_steps hc 12 6 sideRight (by decide) u pc (by
      simp only [Result.obligs,sideRight.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r9]
      decide)
    have g : RegsPreserved sideClob u (sideRight.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_,step.trans run,rfl,?_,gu.trans g (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)⟩
    have same : (sideRight.res.toState u).getReg .x6 = u.getReg .x7 := by
      change (extractWord32 (u.getMem (u.getReg .x9+136#64)) 0).zeroExtend 64 = _
      rw [mu,r9,rbase,← right]
      apply BitVec.eq_of_toNat_eq
      simp; rfl
    constructor
    · rw [ptU,if_neg side]; change u.getReg .x27 + 32#64 = _; rw [ub]; rfl
    · rw [ptU,if_neg side]; change u.getReg .x27 + 16#64 = _; rw [ub]; rfl
    · exact same.trans rbase
    all_goals simp only [Result.toState_getReg,sideRight.res,RegFile.get,E.eval,BinOp.eval,ub,
      lbase,rbase,l',r',ofN_dec,BitVec.add_zero,back]
def startClob : List Reg := [.x1,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
  .x16,.x17,.x23,.x25,.x26,.x27,.x30,.x31]
def placed : List (Nat × Nat) := [(UB+16,UB+48),(UB+128,UB+144)]
theorem OfferFix.placed {U : Up} {s t : MachineState} (fx : OfferFix U s)
    (m : MemEqOutside Sr.UO.placed s t) : OfferFix U t := by
  have keep (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) :
      t.getMem a = s.getMem a := m a (by
    simp only [Sr.UO.placed,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    have base : 0x5000 ≤ WDp.Dual.metaBase := by decide
    have ubv : UB = 0x4900 := rfl
    omega)
  have ht : Survive.DataAt WDp.Dual.tables WDp.Dual.metaBase t := by
    intro j hj
    have max := hj
    rw [WDp.Dual.lengths.2.1] at max
    have small : WDp.Dual.metaBase < 2 ^ 24 := by decide
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact fx.tables j hj
  refine ⟨?_,?_,?_,?_,?_,?_,fx.addr,ro_frame fx.ro m (by
    simp only [Sr.UO.placed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    decide),ht,
    (keep _ (by decide)).trans fx.clip.1,(keep _ (by decide)).trans fx.clip.2⟩
  all_goals unfold ub; rw [m _ (by simp only [Sr.UO.placed,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]; decide)]
  exacts [fx.hd,fx.tree,fx.z6,fx.z7,fx.cr,fx.m]
theorem fixed_run (hc : PartnersAt im) (s : MachineState) (hp : s.pc = u1P 18)
    {st e x A B : Nat} (h : Selected s st e x A B) (hA : A%8 = 0)
    (hEnd : A+24*e+16 ≤ 2^24) {v : Node} (hv : Val s (A+24*e) v) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = u1P 28 ∧ t.getReg .x8 = BitVec.ofNat 64 (x+1) ∧
      t.getReg .x25 + 24#64 = BitVec.ofNat 64 B ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧
      ub t 128 = BitVec.ofNat 64 e ∧ ub t 136 = BitVec.ofNat 64 (ptU st) ∧
      Val t (fixA (ptU st)) v ∧ RegsPreserved [.x5,.x6,.x10] s t ∧ MemEqOutside placed s t := by
  have step : Steps im s 4 4 _ := u1_steps hc 18 4 fixedPtr (by decide) s hp (by simp [Result.obligs,fixedPtr.res,Oblig.all])
  have ptr : (fixedPtr.res.toState s).getReg .x10 = BitVec.ofNat 64 (A+24*e) := by
    change (s.getReg .x7 <<< 1 + s.getReg .x7) <<< 3 + s.getReg .x6 = _
    rw [h.idx,h.base,t24,BitVec.add_comm,bv_ofNat_add]
  have pc : (fixedPtr.res.toState s).pc = u1P 22 := rfl
  have reg : RegsPreserved [.x10] s (fixedPtr.res.toState s) := SymState.regsPreserved rfl s _
  have mem : ∀ a, (fixedPtr.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize fixedPtr.res.toState s = u at *
  have range : fixA (ptU st)%8 = 0 ∧ UB+16 ≤ fixA (ptU st) ∧ fixA (ptU st)+16 ≤ UB+48 := by
    unfold ptU; split <;> decide
  have base : UB = 0x4900 := rfl
  obtain ⟨t,run,pt,rt,mt⟩ := pF_run hc u pc (A+24*e) (fixA (ptU st)) (ptU st) e
    ⟨by omega,hEnd⟩ ⟨range.1,by omega⟩ ptr ((reg _ (by decide)).trans h.dest)
    ((reg _ (by decide)).trans h.pt) ((reg _ (by decide)).trans h.idx) ((reg _ (by decide)).trans h.ub)
  refine ⟨_,step.trans run,pt,by rw [rt _ (by decide),reg _ (by decide),h.head],
    by rw [rt _ (by decide),reg _ (by decide),h.other],by rw [rt _ (by decide),reg _ (by decide),h.ub],
    by unfold ub; rw [mt,if_neg (by decide),if_pos rfl],by unfold ub; rw [mt,if_pos rfl],?_,
    reg.trans rt (by decide) (by decide),?_⟩
  · exact ⟨by rw [mt,if_neg (ofN_ne (by omega) (by omega) (by omega)),
        if_neg (ofN_ne (by omega) (by omega) (by omega)),if_neg (ofN_ne (by omega) (by omega) (by omega)),
        if_pos rfl,mem,hv.1],
      by rw [mt,if_neg (ofN_ne (by omega) (by omega) (by omega)),
        if_neg (ofN_ne (by omega) (by omega) (by omega)),if_pos rfl,mem,hv.2.1],hv.2.2⟩
  · intro a ha
    simp only [placed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha
    rw [mt,if_neg,if_neg,if_neg,if_neg,mem] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
theorem init_const (hc : PartnersAt im) (s : MachineState) (hp : s.pc = u1P 28)
    {U : Up} {pt n : Nat} (up : UpOK U) (fix : OfferFix U s) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (place : ub s 136 = BitVec.ofNat 64 pt) (offers : ub s 112 = BitVec.ofNat 64 n) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = u1P 30 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧
      RegsPreserved (.x1 :: .x26 :: ucClob) s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have step : Steps im s 2 2 _ := u1_steps hc 28 2 offerInit (by decide) s hp (by
    simp only [Result.obligs,offerInit.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h27]; decide)
  have pc : (offerInit.res.toState s).pc = constPC := rfl
  have ra : (offerInit.res.toState s).getReg .x1 = u1P 30 := rfl
  have n' : (offerInit.res.toState s).getReg .x26 = BitVec.ofNat 64 n := by
    change s.getMem (s.getReg .x27+112#64) = _
    rw [h27]; exact offers
  have g : RegsPreserved [.x1,.x26] s (offerInit.res.toState s) := SymState.regsPreserved rfl s _
  have m : ∀ a, (offerInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize offerInit.res.toState s = u at *
  obtain ⟨t,run,pt',oc,rt,mt⟩ := const_run hc.1 u pc U pt up ((g _ (by decide)).trans h27)
    (fix.placed (fun a _ => m a)) ((m _).trans place)
  exact ⟨_,step.trans run,by rw [pt',ra]; rfl,oc,(rt _ (by decide)).trans n',
    g.trans rt (by decide) (by decide),fun a => (mt a).trans (m a)⟩
theorem partners_start (hc : PartnersAt im) (s : MachineState) (hp : s.pc = u1P 0)
    {U : Up} {F st e x A B N n j : Nat} {ps : List Nat} {v : Node} {P : Nat → Node}
    (gp : GP U F (ptU st) B N) (first : First s st e x A B) (fix : OfferFix U s)
    (sp : s.getReg .x2 = BitVec.ofNat 64 F) (offers : ub s 112 = BitVec.ofNat 64 n)
    (budget : ub s 120 = BitVec.ofNat 64 j) (ha : A%8 = 0) (endA : A+24*e+16 ≤ 2^24)
    (fixed : Val s (A+24*e) v) (vals : ∀ i < N, Val s (B+24*i) (P i))
    (chain : Chain 32 s B (x::ps)) (bound : ∀ i ∈ x::ps, i < N) :
    ∃ t, Steps im s 37 37 t ∧ t.pc = u1P 30 ∧ LP U F (ptU st) B N P v (x::ps) n j t ∧
      ub t 128 = BitVec.ofNat 64 e ∧ RegsPreserved startClob s t ∧ MemEqOutside placed s t := by
  obtain ⟨u,su,pu,sel,gu,mu⟩ := side_run hc s hp first
  obtain ⟨a,sa,pa,a8,a25,a27,a128,a136,av',ga,ma⟩ := fixed_run hc u pu sel ha endA
    (v := v) ⟨(mu _).trans fixed.1,(mu _).trans fixed.2.1,fixed.2.2⟩
  have msa : MemEqOutside placed s a := fun p h => (ma p h).trans (mu p)
  obtain ⟨t,run,pt,oc,t26,gt,mt⟩ := init_const hc a pa gp.up (fix.placed msa) a27 a136
    ((msa _ (by simp only [placed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; decide)).trans offers)
  have gs : RegsPreserved startClob s t :=
    (gu.trans (c := startClob) ga (by decide) (by decide)).trans gt (by decide) (by decide)
  have ms : MemEqOutside placed s t := fun p h => (mt p).trans (msa p h)
  have low := gp.E1
  have high := gp.E2
  have lim : MS_TAB_END ≤ 2^24 := by decide
  have ubv : UB = 0x4900 := rfl
  have out (i : Nat) (hi : i < N) (k : Nat) (hk : k ≤ 16) :
      t.getMem (BitVec.ofNat 64 (B+24*i+k)) = s.getMem (BitVec.ofNat 64 (B+24*i+k)) := by
    apply ms
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [placed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  refine ⟨_,(su.trans sa).trans run,pt,⟨fix.placed ms,oc,(gs _ (by decide)).trans sp,
    by rw [gt _ (by decide),a25],(gt _ (by decide)).trans a8,
    Chain.frameZ (fun i hi => out i hi 16 le_rfl) _ bound chain,
    ⟨(mt _).trans av'.1,(mt _).trans av'.2.1,av'.2.2⟩,
    (mt _).trans a136,t26,?_,fun i hi => ⟨(out i hi 0 (by decide)).trans (vals i hi).1,
      (out i hi 8 (by decide)).trans (vals i hi).2.1,(vals i hi).2.2⟩⟩,(mt _).trans a128,gs,ms⟩
  exact (ms _ (by simp only [placed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; decide)).trans budget
def endRange := [(UB+112,UB+120),(stateAddr 1+32,stateAddr 1+40)]
theorem partners_end (hc : PartnersAt im) (s : MachineState) (hp : s.pc = u1P 38)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (n : Nat) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = u1P 44 ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) ∧
      t.getReg .x23 = 135 ∧ ub t 112 = BitVec.ofNat 64 n ∧ t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0 ∧
      RegsPreserved [.x8,.x9,.x23] s t ∧ MemEqOutside endRange s t := by
  have step : Steps im s 6 6 _ := u1_steps hc 38 6 offerEnd (by decide) s hp (by
    simp only [Result.obligs,offerEnd.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h27]; decide)
  have mem (a : Word) : (offerEnd.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (stateAddr 1+32) then 0 else
      if a = BitVec.ofNat 64 (UB+112) then BitVec.ofNat 64 n else s.getMem a := by
    rw [← h26,← ubA,← h27]
    rfl
  refine ⟨_,step,rfl,rfl,rfl,rfl,by rw [ub,mem,if_neg (by decide),if_pos rfl],
    by rw [mem,if_pos rfl],SymState.regsPreserved rfl s _,?_⟩
  intro a ha
  simp only [endRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha
  rw [mem,if_neg,if_neg] <;> (rintro rfl; revert ha; decide)
def rootClob : List Reg := .x21 :: .x28 :: .x29 :: startClob
def rootRange (F : Nat) := [(UB+16,UB+48),(UB+64,UB+96),(UB+112,UB+144),
  (0x1260,0x1310),(F-64,F),(F+136,F+144),(stateAddr 1+32,stateAddr 1+40)]
def RootPost (U : Up) (F B n j : Nat) (h : HalfP) (s t : MachineState)
    (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved rootClob s t ∧ MemEqOutside (rootRange F) s t ∧ m ≤ n ∧
  match r with
  | .inr (n',j') =>
    t.pc = u1P 44 ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) ∧
    t.getReg .x23 = 135 ∧ t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0 ∧
    ub t 112 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧
    1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧ κ ≤ 43 + 58*m + 13800*(j-j')
  | .inl none => t.pc = failPC ∧ κ ≤ 37 + 58*m + 13800*(j+1)
  | .inl (some (p,a)) =>
    t.pc = hitPC ∧ κ ≤ 37 + 58*m + 13800*(j+1) ∧ p ∈ h.q ∧
    t.getReg .x25 + 24#64 = BitVec.ofNat 64 B ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧
    ub t 136 = BitVec.ofNat 64 (ptU h.s) ∧
    (∃ e y, p = prU h.s e y ∧ ub t 128 = BitVec.ofNat 64 e ∧
      t.getReg .x21 = BitVec.ofNat 64 (B+24*y)) ∧
    ∃ ds, Clipped.readTarget U.y U.cr a = some ds ∧ Clipped.admitWord U.y ds = true ∧ WDigs t ds (htL U.y)
def fixedList (h : HalfP) := if h.s%2 = 1 then h.l else h.r
def otherList (h : HalfP) := if h.s%2 = 1 then h.r else h.l
theorem partners_run (hc : PartnersAt im) {s : MachineState} (hp : s.pc = u1P 0)
    {U : Up} {F e x A B n j k : Nat} {ps : List Nat} {c : Ctx} {h : HalfP}
    (gp : GP U F (ptU h.s) B (otherList h).es.length)
    (first : First s h.s e x A B) (fix : OfferFix U s)
    (sp : s.getReg .x2 = BitVec.ofNat 64 F) (offers : ub s 112 = BitVec.ofNat 64 n)
    (budget : ub s 120 = BitVec.ofNat 64 j) (ha : A%8 = 0) (endA : A+24*e+16 ≤ 2^24)
    (fixed : Val s (A+24*e) ((fixedList h).at' e))
    (vals : ∀ i < (otherList h).es.length, Val s (B+24*i) ((otherList h).at' i))
    (chain : Chain 32 s B (x::ps)) (bound : ∀ i ∈ x::ps, i < (otherList h).es.length)
    (pairs : h.q = (x::ps).map (prU h.s e))
    (ask : ∀ a b, c.ask k 0 0 a b = wireHWots U.y U.tree U.lf 0 a b)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (test (Clipped.admitWord U.y) U.y U.cr) k h.l h.r h.q n j)
      (43 + 58*h.q.length + 13800*(j+1)) (RootPost U F B n j h s) := by
  obtain ⟨u,su,pu,lp,u128,ru,mu⟩ := partners_start hc s hp gp first fix sp offers budget ha endA
    fixed vals chain bound
  have key := loop_run hc gp (c := c) (k := k) (l := h.l) (r := h.r) (f := prU h.s e)
    (fun y _ => (msgQ_ask ask h e y).symm) (x::ps) n j u (by simp) pu lp bound nz hn hj
  rw [← pairs] at key
  have len : h.q.length = (x::ps).length := by rw [pairs,List.length_map]
  rw [← bind_pure (offP c (test (Clipped.admitWord U.y) U.y U.cr) k h.l h.r h.q n j)]
  refine Amt.mono (Q := RootPost U F B n j h s)
    (Amt.steps (k1 := 37) (K := 58*(x::ps).length+13800*(j+1)+6) su le_rfl le_rfl
      (Amt.bind key (Nat.le_add_right _ _) ?_)) (by omega) (fun _ _ _ _ _ h => h)
  rintro t r κ m hκ ⟨rt,mt,H⟩
  have rst : RegsPreserved rootClob s t := ru.trans rt (by decide) (by decide)
  have mst : MemEqOutside (rootRange F) s t := by
    intro a ha
    have pt := gp.pt
    rw [mt,mu]
    all_goals
      simp only [rootRange,placed,offR64,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at ha ⊢
      omega
  have t27 := (rt .x27 (by decide)).trans lp.oc.s11
  rcases r with (_ | ⟨p,a⟩) | ⟨n',j'⟩
  · obtain ⟨pc,b1,b2⟩ := H
    exact Amt.pure ⟨rst,mst,b1,pc,by omega⟩
  · obtain ⟨pc,b1,b2,⟨y,hy,eq,addr⟩,ds⟩ := H
    have out := lp_out gp mt
    have lo := gp.F1
    have lim := tabE
    have base : UB = 0x4900 := rfl
    exact Amt.pure ⟨rst,mst,b1,pc,by omega,by rw [pairs,eq]; exact List.mem_map_of_mem hy,
      by rw [rt _ (by decide)]; exact lp.s9,t27,(out _ (by omega)).trans lp.pt,
      ⟨e,y,eq,(out _ (by omega)).trans u128,addr⟩,ds⟩
  · obtain ⟨pc,t26,tj,h1,h2,h3,h4,h5⟩ := H
    obtain ⟨w,sw,pw,w8,w9,w23,wn,empty,rw',mw⟩ := partners_end hc t pc t27 n' t26
    refine (Amt.steps (k1 := 6) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨rst.trans rw' (by decide) (by decide),?_,by omega,pw,w8,w9,w23,empty,wn,
      (mw _ (by simp only [endRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; decide)).trans tj,
      h1,h2,by omega,h4,by omega⟩
    intro a ha
    apply Eq.trans _ (mst a ha)
    apply mw
    simp only [rootRange,endRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at ha ⊢
    omega
structure RootSlab (s : MachineState) (a : Nat) (l : PSt) : Prop where
  align : a%8 = 0
  low : 0x700000 ≤ a
  high : a+24*l.es.length ≤ MS_TAB_END
  short : l.es.length < 65536
  values : ∀ i < l.es.length, Val s (a+24*i) (l.at' i)
theorem RootSlab.of_saved {s : MachineState} {a : Nat} {l : PSt} {tip : Bool}
    (saved : Saved s a tip l.es) (align : a%8 = 0) (low : 0x700000 ≤ a)
    (high : a+24*l.es.length ≤ MS_TAB_END) (short : l.es.length < 65536) :
    RootSlab s a l := ⟨align,low,high,short,fun _ lt => saved.val lt⟩
theorem packed_offers (hc : PartnersAt im) {s u : MachineState} (hp : s.pc = u1P 0)
    {d : Plan} {U : Up} {F n j k : Nat} {c : Ctx} {h : HalfP}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (cur : Cursor d u 1 h.s h.q) (mem : MemEqOutside (takeRange 1) u s)
    (pq : h.q = p::q) (bounds : ∀ y ∈ h.q, y.1 < h.l.es.length ∧ y.2 < h.r.es.length)
    (row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1))
    (xl : s.getReg .x24 = BitVec.ofNat 64 (p.1+1))
    (xr : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (left : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 2+8))) 0).toNat = d.entry 2)
    (right : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 3+8))) 0).toNat = d.entry 3)
    (sl : RootSlab s (d.entry 2) h.l) (sr : RootSlab s (d.entry 3) h.r)
    (up : UpOK U) (fix : OfferFix U s)
    (sp : s.getReg .x2 = BitVec.ofNat 64 F) (fa : F%8 = 0) (fl : MS_TAB_END+64 ≤ F)
    (fh : F+144 ≤ WDp.Dual.metaBase) (offers : ub s 112 = BitVec.ofNat 64 n)
    (budget : ub s 120 = BitVec.ofNat 64 j)
    (ask : ∀ a b, c.ask k 0 0 a b = wireHWots U.y U.tree U.lf 0 a b)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (test (Clipped.admitWord U.y) U.y U.cr) k h.l h.r h.q n j)
      (43 + 58*h.q.length + 13800*(j+1)) (RootPost U F (d.entry (2+h.s%2)) n j h s) := by
  let e := (h.s-1)/2
  obtain ⟨sel,xs,_,ch,eq⟩ := cur
  have ps : h.q = xs.map (prU h.s e) := by
    have test : ((h.s+1)%2 = 0) = (h.s%2 = 1) := by apply propext; omega
    simp only [partners,test] at eq
    exact eq
  cases xs with
  | nil => rw [pq] at ps; contradiction
  | cons x xs =>
    have head : p = prU h.s e x := (List.cons.inj (pq.symm.trans ps)).1
    let A := d.entry (3-h.s%2)
    let B := d.entry (2+h.s%2)
    have sel' : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 1+24))) 1).toNat = h.s%2 := by
      rw [mem _ (by decide),sel]; omega
    have vals : RootSlab s A (fixedList h) ∧ RootSlab s B (otherList h) ∧
        First s h.s e x A B := by
      rw [head] at xl xr
      rcases Nat.mod_two_eq_zero_or_one h.s with hh|hh
      · simp only [A,B,fixedList,otherList,hh,if_neg (show (0:Nat) ≠ 1 by decide)]
        exact ⟨sr,sl,⟨row,sel',by simpa [hh] using left,by simpa [hh] using right,xl,xr⟩⟩
      · simp only [A,B,fixedList,otherList,hh,if_true]
        exact ⟨sl,sr,⟨row,sel',by simpa [hh] using left,by simpa [hh] using right,xl,xr⟩⟩
    obtain ⟨va,vb,first⟩ := vals
    have ref (z : Nat) (hz : z ∈ x::xs) :
        e < (fixedList h).es.length ∧ z < (otherList h).es.length := by
      have hh := bounds (prU h.s e z) (by rw [ps]; exact List.mem_map_of_mem hz)
      by_cases odd : h.s%2 = 1
      · simpa [prU,odd,fixedList,otherList] using hh
      · simpa [prU,odd,fixedList,otherList] using hh.symm
    have le := (ref x List.mem_cons_self).1
    have ok : ∀ z ∈ x::xs, z < (otherList h).es.length := fun z hz => (ref z hz).2
    have stop : MS_TAB_END ≤ 2^24 := by decide
    have lo := vb.low
    have hi := vb.high
    have chain : Chain 32 s B (x::xs) := by
      refine Chain.frameZ (n := (otherList h).es.length) ?_ _ ok ch
      intro i hi'
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [takeRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    have gp : GP U F (ptU h.s) B (otherList h).es.length :=
      ⟨up,by unfold ptU; split <;> simp,fa,fh,fl,vb.align,by omega,hi,vb.short⟩
    exact partners_run hc hp gp first fix sp offers budget va.align (by have := va.high; omega)
      (va.values e le) vb.values chain ok ps ask nz hn hj
structure Exits where
  main : BitVec 32
  hit : BitVec 32
  fail : BitVec 32
  again : BitVec 32
  scan : BitVec 32

def batchLookupUseCodeU : List (BitVec 32) := [
  0x0044e303#32, 0x0304b383#32, 0x0266f6b3#32, 0x02677733#32, 0x02770733#32, 0x00d70733#32,
  0x02677733#32, 0x00c4e303#32, 0x00371713#32, 0x00e30333#32, 0x00289393#32, 0x00730e33#32,
  0x0043c393#32, 0x00730333#32, 0x00035383#32, 0x020d0a63#32, 0x02038863#32, 0x000f80e7#32,
  0x006b3023#32, 0x008b0b13#32, 0xfffd0d13#32, 0xfff38393#32, 0x00139793#32, 0x007787b3#32,
  0x00379793#32, 0x00f987b3#32, 0x0147d383#32, 0xfd1ff06f#32]

def signPost (e : Exits) (rest : List (BitVec 32)) :=
  [e.main,e.hit,e.fail] ++ (partnersCode ++ ([e.again] ++ (batchLookupUseCodeU ++
    ([e.scan] ++ (batchUseMarkCode ++ (batchFreshCode ++ rest))))))

abbrev scanPC : Word := 0x1f90#64
abbrev markPC : Word := 0x2004#64
abbrev freshPC : Word := 0x2024#64
abbrev restPC : Word := 0x20f4#64

section SignLink
variable (resume exits : List (BitVec 32)) (e : Exits) (rest : List (BitVec 32)) (extra : List Byte)

def packedImage := offerImage (fallbackMid resume exits) (signPost e rest) extra

theorem post_length : (signPost e rest).length = 137 + rest.length := by
  simp only [signPost,List.length_append,show partnersCode.length = 44 from rfl,
    show batchLookupUseCodeU.length = 28 from rfl,show batchUseMarkCode.length = 8 from rfl,
    show batchFreshCode.length = 52 from rfl,List.length_cons,List.length_nil]
  omega

theorem packed_size (space : resume.length+exits.length = 53) :
    (packedImage resume exits e rest extra).byteSize = 130756 + 4*rest.length + extra.length := by
  rw [packedImage,offer_byteSize _ _ _ (fallback_length _ _ space),post_length]
  omega

theorem packed_valid (space : resume.length+exits.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 130756 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (packedImage resume exits e rest extra).Valid ⟨2753⟩ layout69 := by
  apply offer_valid _ _ _ (fallback_length _ _ space) he ha
  rw [post_length]; omega

theorem packed_code (space : resume.length+exits.length = 53) (hb : 564+rest.length < 2^32) :
    let im := packedImage resume exits e rest extra
    (∀ {cl : Prop}, cl → PartnersAt im cl) ∧ CodeAt im startPC [e.main,e.hit,e.fail] ∧ CodeAt im (u1P 44) [e.again] ∧
    CodeAt im scanPC batchLookupUseCodeU ∧ CodeAt im (scanPC+112) [e.scan] ∧
    CodeAt im markPC batchUseMarkCode ∧ CodeAt im freshPC batchFreshCode ∧
    CodeAt im restPC rest ∧ CodeAt im (fallbackSort offerPre) CODE_sort ∧
    CodeAt im (fallbackScan offerPre) batchUsableCode ∧ CodeAt im (fallbackScan offerPre+60) resume ∧
    CodeAt im (fallbackRoot offerPre resume) batchMatchCodeU ∧
    CodeAt im (fallbackRoot offerPre resume+268) exits := by
  have bound : 427+(signPost e rest).length < 2^32 := by rw [post_length]; omega
  obtain ⟨hc,post⟩ := offer_code _ _ extra (fallback_length _ _ space) bound
  obtain ⟨sort,scan,cont,root,exit,_⟩ := fallback_code offerPre _ extra resume exits space bound
  have len := post_length e rest
  refine ⟨fun hcl => ⟨hc hcl,CodeAt.sub post 3 44 (by omega)⟩,CodeAt.sub post 0 3 (by omega),
    CodeAt.sub post 47 1 (by omega),CodeAt.sub post 48 28 (by omega),
    CodeAt.sub post 76 1 (by omega),CodeAt.sub post 77 8 (by omega),
    CodeAt.sub post 85 52 (by omega),?_,sort,scan,cont,root,exit⟩
  have r := CodeAt.sub post 137 rest.length (by omega)
  have cut : (signPost e rest).drop 137 = rest := by rfl
  rw [cut,List.take_length] at r
  exact r

end SignLink

abbrev ufP : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * 7)
theorem roLo : RODATA_LO % 8 = 0 ∧ RODATA_LO + 512 ≤ 2 ^ 24 := by decide
structure GU (T : Tab) (U : Up) : Prop where
  ok : TabOK T
  tu : TabU T
  up : UpOK U
  F : MS_TAB_END + 48 ≤ T.F
  F2 : T.F + 144 ≤ U.m
  tb : T.F + 144 ≤ T.tb
  hp : 0x5000 ≤ T.hp

theorem GU.nums {T : Tab} {U : Up} (g : GU T U) : T.F % 8 = 0 ∧ T.F + 144 ≤ U.m ∧ RODATA_LO + 512 ≤ 2 ^ 24 ∧ U.m + 128 ≤ 2 ^ 24 ∧ 0x200000 ≤ MS_TAB_END ∧ T.tb % 8 = 0 ∧ T.tb + 64 * (2 + T.extra) ≤ 2 ^ 24 ∧
    T.hp % 8 = 0 ∧ T.hp + 64 * T.tip0 ≤ 0x110000 ∧ 2 ≤ T.tip0 := by
  have h1 := g.up.m; have h2 := roLo; have h3 := g.F2; have h4 := tabE
  have h5 : T.tb + 64 * (2 + T.extra) ≤ 2 ^ 24 := g.ok.tb.2
  exact ⟨g.ok.F.1, by omega, by omega, by omega, h4, g.ok.tb.1, h5, g.ok.hp.1, g.ok.hp.2, g.ok.tip0.1⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
