-- Modified 2026-12-22 (Yukon, P6d: msg copy calls memcpySub @ 0x1410, leaving prepH6 (3w @ 0x4190); linked 12500 -> 12484 (16 B data gap, idea: stutxo a33b1f98); +18 steps/cycles; ours).
-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `samplerCode` 45w -> 44w (`Begin.code` 66w), `sample` +184, `salt0_run` +264, `linked` +336 / 12500, `first_run` +300.
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): sample/salt0_run/first_run step & cycle counts updated (+9) for shared mod91Sub.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): the signer size constant follows the smaller data segment
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 160 bytes shorter (`linked` size).
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): the stored segment is 560 bytes shorter (`linked` size).
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): the image size constant (-288 B).
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the inputs carry the route table.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `linked`: 13,440 + 4 * words (400 bytes smaller than PR 1016's). This file is the PR 1017 version, unchanged.
-- Modified 2026-12-17 (Yukon, gen in holes on PR 1008): `linked`: the signer image is 400 bytes smaller (13,440 + 4 * words).
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 1,584 bytes smaller than PR 1006's (fold tables from RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a)).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 1,072 bytes smaller (PR 996 rank generator, level-l data).
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Include the compressed fold table in the image size.
-- Modified 2026-12-16 by PiHiker. Restore compressed rank tables before entering the unchanged readers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
-- Modified 2026-12-16 (Yukon, packed data): signer image size with the packed data segment.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolfCandidate.Match.Machine.SgCache

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Begin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RodInit (prf_lo prf_hi)
open ShrincsGolfCandidate.S2769.Scheme
open Starts (Parts)
open StrideRun
open ShrincsGolfCandidate.S54 (seedOf)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def prepH6 : List (BitVec 32) := [0x03971313#32,0x0065e5b3#32,0x5f00006f#32]
def packetPre : List (BitVec 32) := [
  0x00001b37#32,0x00200313#32,0x006b3023#32,0x00003303#32,0x006b3423#32,
  0x00803303#32,0x006b3823#32,0x03000513#32,0x018b0593#32,0x05000613#32]
def packetJal : List (BitVec 32) := [0xa8cfd0ef#32]
def packetMid : List (BitVec 32) := [0x020b3c23#32,0x0100006f#32]
def packetPost : List (BitVec 32) := [
  0x000b0513#32,0x04000593#32,0x040b0613#32,0x00000293#32]
def packet : List (BitVec 32) := packetPre ++ packetJal ++ packetMid ++ prepH6 ++ packetPost
def ask : List (BitVec 32) := [0x00000073#32,0x00060513#32]
def code := packet ++ (ask ++ samplerCode)
shrincs_block packetPreBlock := symRun { noAlias := true } packetPre 0x1000#64 10
shrincs_block packetMidBlock := symRun { noAlias := true } packetMid 0x1000#64 2
shrincs_block packetPostBlock := symRun { noAlias := true } packetPost 0x1000#64 4
shrincs_block pointer := symRun {} (ask.drop 1) 0x1000#64 1

variable {im : Image} {p : Parts} {pc : Word} {s : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top}

def privateFrame := [(0x1000,0x1060)]

structure Prepared (s : MachineState) (sk : SecretKey) (msg : Message) : Prop where
  x5 : s.getReg .x5 = 0
  x10 : s.getReg .x10 = 0x1000
  x11 : s.getReg .x11 = 64
  x12 : s.getReg .x12 = 0x1040
  x22 : s.getReg .x22 = 0x1000
  query : hashInput s = wirePrfMsg (skPrfOf sk) msg
  msgAt : Suffix s msg

theorem prepare (hcpy : CodeAt im 0x1410 Link.memcpySub)
    (hc : CodeAt im 0x415c packet) (hp : s.pc = 0x415c) (inp : p.Inputs s sk msg) :
    ∃ t, Steps im s 38 38 t ∧ t.pc = 0x415c+80 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  have hPre : CodeAt im 0x415c packetPre := CodeAt.sub hc 0 10 (by decide)
  have hJal : CodeAt im 0x4184 packetJal := CodeAt.sub hc 10 1 (by decide)
  have hMid : CodeAt im 0x4188 packetMid := CodeAt.sub hc 11 2 (by decide)
  have hPost : CodeAt im 0x419c packetPost := CodeAt.sub hc 16 4 (by decide)
  obtain ⟨hmc, hmr⟩ := Fold91.split_code (a := DpBoot.routeCopyCode) (b := [0x00008067#32]) hcpy
  change CodeAt im 0x1424 [0x00008067#32] at hmr
  let u1 := packetPreBlock.res.st.toState s (packetPreBlock.res.pc.eval s + (0x415c#64 - 0x1000#64))
  have s1 : Steps im s 10 10 u1 := symRun_reloc packetPreBlock rfl hPre s hp (by
    simp only [Result.obligs,packetPreBlock.res,Oblig.all])
  have m1 : MemEqOutside privateFrame s u1 := SymState.memEqOutside _ _ fun kv hkv a ha => by
    have out := ha _ (List.mem_singleton.2 rfl)
    simp only [packetPreBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at out
  have hfJal : fetch im u1 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-0x2d74)))) :=
    (CodeAt.fetch_at hJal 0 0xa8cfd0ef#32 rfl u1 rfl).trans rfl
  let u1' := (u1.setReg .x1 0x4188#64).setPC 0x1410#64
  have sJal : Steps im u1 1 1 u1' := by
    simpa only [show u1.pc = 0x4184#64 from rfl,
      show (0x4184#64 : Word) + 4#64 = 0x4188#64 from rfl,
      show (0x4184#64 : Word) + signExtend21 (BitVec.ofInt 21 (-0x2d74)) = 0x1410#64 from rfl] using Steps.of_jal_ra hfJal
  have hr1 : RegsPreserved [.x1] u1 u1' := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (fun e => hr (by simp [e]))))
  obtain ⟨u2, sCp, u2pc, u2r, u2m, u2c⟩ := DpBoot.routeCopy_run (a := 48) (b := 0x1018) (n := 4)
    hmc rfl (by decide)
    ((hr1 .x10 (by decide)).trans rfl) ((hr1 .x11 (by decide)).trans rfl) ((hr1 .x12 (by decide)).trans rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have sRet := Steps.of_ret hmr 0 rfl u2 (u2pc.trans (by decide))
  rw [u2r .x1 (by decide), show u1'.getReg .x1 = 0x4188#64 from
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide)),
    show (0x4188#64 : Word) &&& ~~~1#64 = 0x4188#64 by decide] at sRet
  let u2' := u2.setPC 0x4188#64
  let u3 := packetMidBlock.res.st.toState u2' (packetMidBlock.res.pc.eval u2' + (0x4188#64 - 0x1000#64))
  have s3 : Steps im u2' 2 2 u3 := symRun_reloc packetMidBlock rfl hMid u2' rfl (by
    simp only [Result.obligs,packetMidBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show u2'.getReg .x22 = 0x1000#64 from (u2r .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans rfl)]
    decide)
  have u2'_22 : u2'.getReg .x22 = 0x1000#64 :=
    (u2r .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans rfl)
  have u3pc : u3.pc = 0x419c#64 := by
    simp only [u3, SymState.toState_pc, packetMidBlock.res, E.eval]; decide
  have u3_22 : u3.getReg .x22 = 0x1000#64 := by
    simp only [u3, SymState.toState_getReg, packetMidBlock.res, RegFile.get, E.eval, u2'_22]
  let u := packetPostBlock.res.st.toState u3 (packetPostBlock.res.pc.eval u3 + (0x419c#64 - 0x1000#64))
  have s4 : Steps im u3 4 4 u := symRun_reloc packetPostBlock rfl hPost u3 u3pc (by
    simp only [Result.obligs,packetPostBlock.res,Oblig.all])
  have mAll : MemEqOutside privateFrame s u := by
    intro a ha
    have hout := ha _ (List.mem_singleton.2 rfl)
    have hu3 : u.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _ a
    have hu2 : u3.getMem a = u2.getMem a := by
      simp only [u3, SymState.toState_getMem, packetMidBlock.res, memEval, Addr.eval, E.eval,
        u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl,
        if_neg (show a ≠ 0x1038#64 from fun e => by rw [e] at hout; simp at hout)]
      exact MachineState.getMem_setPC
    have hcu := u2m a (by intro r hr; rw [List.mem_singleton.1 hr]; omega)
    rw [hu3, hu2, hcu]
    exact (MachineState.getMem_setPC (s := u1.setReg .x1 0x4188#64)).trans (m1 a ha)
  have tail : Suffix u msg := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have hne : BitVec.ofNat 64 (0x1018 + 8 * i) ≠ 0x1038#64 := by
        interval_cases i <;> decide
      have hm : u.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = u2.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) := by
        change u3.getMem _ = u2.getMem _
        simp only [u3,SymState.toState_getMem,packetMidBlock.res,memEval,Addr.eval,E.eval,
          u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, hne, if_false]
        exact MachineState.getMem_setPC
      rw [hm]
      have hc := u2c i hi
      rw [show u2.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = u1'.getMem (BitVec.ofNat 64 (48 + 8 * i)) from hc]
      exact (m1 _ (by intro r hr; rw [List.mem_singleton.1 hr]; interval_cases i <;> decide)).trans (inp.2.2.1 i hi)
    · change u3.getMem 0x1038#64 = 0#64
      simp only [u3,SymState.toState_getMem,packetMidBlock.res,memEval,Addr.eval,E.eval,
        u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, if_true]
  have hx10 : u.getReg .x10 = 0x1000#64 := by
    simp only [u, SymState.toState_getReg, packetPostBlock.res, RegFile.get, E.eval, u3_22]
  have hx12 : u.getReg .x12 = 0x1040#64 := by
    simp only [u, SymState.toState_getReg, packetPostBlock.res, RegFile.get, E.eval, BinOp.eval, u3_22]; rfl
  refine ⟨u, Steps.of_eq (((s1.trans sJal).trans sCp).trans (sRet.trans (s3.trans s4))) (by omega) (by omega),
    by simp only [u, SymState.toState_pc, packetPostBlock.res, E.eval]; decide,
    ⟨rfl, hx10, rfl, hx12, u3_22, ?_, tail⟩,
    (u2r .x2 (by decide)).trans ((hr1 .x2 (by decide)).trans rfl), mAll⟩
  unfold wirePrfMsg
  apply hashInput_eq_mkQuery u 0x1000 1 le_rfl _ hx10 rfl (by decide) (by decide)
  intro i hi
  have le : i < 8 := hi
  interval_cases i
  · exact (show u.getMem 0x1000#64 = u2.getMem 0x1000#64 by
      change u3.getMem 0x1000#64 = _
      simp only [u3,SymState.toState_getMem,packetMidBlock.res,memEval,Addr.eval,E.eval,
        u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, show (0x1000#64 : Word) ≠ 0x1038#64 by decide, if_false]
      exact MachineState.getMem_setPC).trans (by rw [u2m _ (by decide)]; rfl)
  · exact (show u.getMem 0x1008#64 = s.getMem 0#64 by
      have : u.getMem 0x1008#64 = u2.getMem 0x1008#64 := by
        change u3.getMem 0x1008#64 = _
        simp only [u3,SymState.toState_getMem,packetMidBlock.res,memEval,Addr.eval,E.eval,
          u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, show (0x1008#64 : Word) ≠ 0x1038#64 by decide, if_false]
        exact MachineState.getMem_setPC
      rw [this, u2m _ (by decide)]; rfl).trans ((inp.2.1 0 (by decide)).trans (prf_lo sk))
  · exact (show u.getMem 0x1010#64 = s.getMem 8#64 by
      have : u.getMem 0x1010#64 = u2.getMem 0x1010#64 := by
        change u3.getMem 0x1010#64 = _
        simp only [u3,SymState.toState_getMem,packetMidBlock.res,memEval,Addr.eval,E.eval,
          u2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, show (0x1010#64 : Word) ≠ 0x1038#64 by decide, if_false]
        exact MachineState.getMem_setPC
      rw [this, u2m _ (by decide)]; rfl).trans ((inp.2.1 1 (by decide)).trans (prf_hi sk))
  · exact tail.1 0 (by decide)
  · exact tail.1 1 (by decide)
  · exact tail.1 2 (by decide)
  · exact tail.1 3 (by decide)
  · exact tail.2

theorem sample (hc : CodeAt im pc (ask ++ samplerCode)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 56 fun t x c =>
      t.pc = pc+184 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨56,191,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 55) ?_
  rintro _ x _ ⟨rfl,rfl⟩ _
  have wr := writeHash_getMem_words s x
  rw [pre.x12] at wr
  have out : MemEqOutside [(0x1040,0x1060)] s (writeHash s x) := by
    intro q hq
    have off := hq _ (List.mem_singleton.2 rfl)
    apply writeHash_getMem_ne <;> rw [pre.x12] <;> rintro rfl <;> revert off <;> decide
  have pos : (writeHash s x).pc = pc+4 := by rw [writeHash_pc,hp]; rfl
  have step := symRun_reloc pointer rfl (CodeAt.sub a 1 1 (by decide)) _ pos trivial
  let u := pointer.res.st.toState (writeHash s x) (pointer.res.pc.eval (writeHash s x) + (pc+4 - 0x1000#64))
  have ans : Reply u x := ⟨⟨wr.1,wr.2.1,wr.2.2.1,wr.2.2.2⟩,(writeHash_getReg s x _).trans pre.x12⟩
  obtain ⟨t,run,last,salt,reg,mem⟩ := sampler_run b u
    ((bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc pc 4 4)) x ans
  refine ⟨55,61,_,le_rfl,step.trans run,last.trans (BitVec.add_assoc pc 8 176),salt,?_,
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x22),
    (reg _ (by decide)).trans (writeHash_getReg s x .x2),?_,rfl⟩
  · refine ⟨fun i hi => (mem _).trans ((out _ ?_).trans (pre.msgAt.1 i hi)),
      (mem _).trans ((out _ (by decide)).trans pre.msgAt.2)⟩
    interval_cases i <;> decide
  · intro q hq
    exact (mem _).trans (out _ (by simp [privateFrame] at hq ⊢; omega))

structure First (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) : Prop extends Release.Ready p s sk msg top where
  salt : Holds s (seedOf x) 0
  suffixAt : Suffix s msg
  base : s.getReg .x22 = 0x1000

theorem salt0_run (h : p.Fits) (hc : CodeAt p.image 0x415c code)
    (hp : s.pc = 0x415c) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 94 fun t x c =>
      t.pc = 0x415c+264 ∧ First p t sk msg top x ∧ c = ⟨94,229,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨u,su,pos,pre,sp,fr⟩ := prepare p.memcpySub_at a hp r.inp
  refine (SimRun.steps_then su (sample b pos pre)).conseq le_rfl ?_
  rintro t x _ ⟨_,⟨last,salt,msgAt,base,stack,mem,rfl⟩,_,rfl⟩ _
  exact ⟨last.trans (BitVec.add_assoc 0x415c#64 80 184),
    ⟨r.keep h (stack.trans sp) (fun q hq => (mem q (by simpa [privateFrame])).trans
      (fr q (by simpa [privateFrame]))),salt,msgAt,base⟩,rfl⟩

theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (Release.code ++ (code ++ tail))) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    Release.At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) code ∧ CodeAt p.image (base+336) tail ∧
    p.image.byteSize = 12484 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,body⟩ := Release.linked h children (code ++ tail) rest d dec target
  obtain ⟨init,last⟩ := Fold91.split_code body
  refine ⟨rel,child,init,?_,?_⟩
  · change CodeAt p.image (Release.entry children+72+264) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [Release.size h children (code ++ tail) rest,List.length_append,show code.length = 66 from rfl]
    omega

theorem first_run (h : p.Fits) (hc : CodeAt p.image 0x415c (code ++ trialCode))
    (hp : s.pc = 0x415c) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (do
      let x ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let y ← hQuery (wireHMsg (widen (saltAt (saltSeed x) 0)) msg)
      pure (x,y)) 103 fun t xy c =>
      t.pc = 0x415c+300 ∧ First p t sk msg top xy.1 ∧ Answer t xy.2 ∧ c = ⟨103,367,2,2⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (m₂ := 9)
    (salt0_run h a hp r) ?_
  rintro u x c ⟨pos,first,rfl⟩ _
  have dig := (trial_run b u pos first.base x 0 first.salt msg first.suffixAt).map (fun y => (x,y))
  rw [map_eq_bind_pure_comp] at dig
  refine dig.conseq le_rfl ?_
  rintro t _ k ⟨y,⟨rfl,last,ans,salt,suf,reg,fr⟩,rfl⟩ _
  refine ⟨last.trans (BitVec.add_assoc 0x415c#64 264 36),
    ⟨first.toReady.keep h (reg _ (by decide)) ?_,salt,suf,(reg _ (by decide)).trans first.base⟩,ans,rfl⟩
  intro q hq
  apply fr
  simp [trialWrites]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
