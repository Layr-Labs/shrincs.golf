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

def packet : List (BitVec 32) := [
  0x00001b37#32,0x00200313#32,0x006b3023#32,0x00003303#32,0x006b3423#32,
  0x00803303#32,0x006b3823#32,0x03003303#32,0x006b3c23#32,0x03803303#32,
  0x026b3023#32,0x04003303#32,0x026b3423#32,0x04803303#32,0x026b3823#32,
  0x020b3c23#32,0x000b0513#32,0x04000593#32,0x040b0613#32,0x00000293#32]
def ask : List (BitVec 32) := [0x00000073#32,0x00060513#32]
def code := packet ++ (ask ++ samplerCode)
shrincs_block packetBlock := symRun { noAlias := true } packet 0x1000#64 20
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

theorem prepare (hc : CodeAt im pc packet) (hp : s.pc = pc) (inp : p.Inputs s sk msg) :
    ∃ t, Steps im s 20 20 t ∧ t.pc = pc+80 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  let u := packetBlock.res.st.toState s (packetBlock.res.pc.eval s + (pc - 0x1000#64))
  have run : Steps im s 20 20 u := symRun_reloc packetBlock rfl hc s hp (by
    simp only [Result.obligs,packetBlock.res,Oblig.all])
  have tail : Suffix u msg := by
    refine ⟨?_,rfl⟩
    intro i hi
    interval_cases i
    exacts [inp.2.2.1 0 (by decide),inp.2.2.1 1 (by decide),inp.2.2.1 2 (by decide),inp.2.2.1 3 (by decide)]
  refine ⟨u,run,bv_reloc_pc0 pc 80,⟨rfl,rfl,rfl,rfl,rfl,?_,tail⟩,rfl,?_⟩
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery u 0x1000 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro i hi
    have le : i < 8 := hi
    interval_cases i
    exacts [rfl,(inp.2.1 0 (by decide)).trans (prf_lo sk),(inp.2.1 1 (by decide)).trans (prf_hi sk),
      tail.1 0 (by decide),tail.1 1 (by decide),tail.1 2 (by decide),tail.1 3 (by decide),tail.2]
  · exact SymState.memEqOutside _ _ fun kv hkv a ha => by
      have out := ha _ (List.mem_singleton.2 rfl)
      simp only [packetBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rintro rfl <;> simp [Addr.eval] at out

theorem sample (hc : CodeAt im pc (ask ++ samplerCode)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 47 fun t x c =>
      t.pc = pc+188 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨47,182,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 46) ?_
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
  refine ⟨46,52,_,le_rfl,step.trans run,last.trans (BitVec.add_assoc pc 8 180),salt,?_,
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

theorem salt0_run (h : p.Fits) (hc : CodeAt p.image pc code)
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 67 fun t x c =>
      t.pc = pc+268 ∧ First p t sk msg top x ∧ c = ⟨67,202,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨u,su,pos,pre,sp,fr⟩ := prepare a hp r.inp
  refine (SimRun.steps_then su (sample b pos pre)).conseq le_rfl ?_
  rintro t x _ ⟨_,⟨last,salt,msgAt,base,stack,mem,rfl⟩,_,rfl⟩ _
  exact ⟨last.trans (BitVec.add_assoc pc 80 188),
    ⟨r.keep h (stack.trans sp) (fun q hq => (mem q (by simpa [privateFrame])).trans
      (fr q (by simpa [privateFrame]))),salt,msgAt,base⟩,rfl⟩

theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (Release.code ++ (code ++ tail))) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    Release.At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) code ∧ CodeAt p.image (base+340) tail ∧
    p.image.byteSize = 12488 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,body⟩ := Release.linked h children (code ++ tail) rest d dec target
  obtain ⟨init,last⟩ := Fold91.split_code body
  refine ⟨rel,child,init,?_,?_⟩
  · change CodeAt p.image (Release.entry children+72+268) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [Release.size h children (code ++ tail) rest,List.length_append,show code.length = 67 from rfl]
    omega

theorem first_run (h : p.Fits) (hc : CodeAt p.image pc (code ++ trialCode))
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (do
      let x ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let y ← hQuery (wireHMsg (widen (saltAt (saltSeed x) 0)) msg)
      pure (x,y)) 76 fun t xy c =>
      t.pc = pc+304 ∧ First p t sk msg top xy.1 ∧ Answer t xy.2 ∧ c = ⟨76,340,2,2⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (m₂ := 9)
    (salt0_run h a hp r) ?_
  rintro u x c ⟨pos,first,rfl⟩ _
  have dig := (trial_run b u pos first.base x 0 first.salt msg first.suffixAt).map (fun y => (x,y))
  rw [map_eq_bind_pure_comp] at dig
  refine dig.conseq le_rfl ?_
  rintro t _ k ⟨y,⟨rfl,last,ans,salt,suf,reg,fr⟩,rfl⟩ _
  refine ⟨last.trans (BitVec.add_assoc pc 268 36),
    ⟨first.toReady.keep h (reg _ (by decide)) ?_,salt,suf,(reg _ (by decide)).trans first.base⟩,ans,rfl⟩
  intro q hq
  apply fr
  simp [trialWrites]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
