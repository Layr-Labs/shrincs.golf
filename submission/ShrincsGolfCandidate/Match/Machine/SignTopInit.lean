-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 160 bytes shorter (`linked` size).
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): the image size constant (-288 B).
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `linked`: 13,440 + 4 * words (400 bytes smaller than PR 1016's). This file is the PR 1017 version, unchanged.
-- Modified 2026-12-17 (Yukon, gen in holes on PR 1008): `linked`: the signer image is 400 bytes smaller (13,440 + 4 * words).
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 1,584 bytes smaller than PR 1006's (fold tables from RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a)).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 1,072 bytes smaller (PR 996 rank generator, level-l data).
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
section
open ShrincsGolfCandidate.S54
/-- Both callers finish the same reduction. Only x7 carries the link. -/
def reduce45 : List (BitVec 32) := [
  0x006484b3#32, 0xfd343313#32, 0x00134313#32, 0x00648333#32, 0x01b35313#32,
  0x40600333#32, 0x02d37313#32, 0x00640433#32, 0x00643333#32, 0x006484b3#32,
  0x02549493#32, 0x0254d493#32, 0x00038067#32]

def sampleLo : List (BitVec 32) := [
  0x00063403#32, 0x00863483#32, 0x01b4d313#32, 0x02549493#32, 0x0254d493#32,
  0x02d00393#32, 0x02730333#32, 0x00640433#32, 0x00643333#32, 0x12c003ef#32]

def sampleHi : List (BitVec 32) := [
  0x01063903#32, 0x01863983#32, 0x01b9d313#32, 0x02599993#32,
  0x0259d993#32, 0x02e00393#32, 0x02730333#32, 0x00690933#32, 0x00693333#32,
  0x006989b3#32, 0xfd293313#32, 0x00134313#32, 0x00698333#32, 0x01b35313#32,
  0x40600333#32, 0x02e37313#32, 0x00690933#32, 0x00693333#32, 0x006989b3#32,
  0x02599993#32, 0x0259d993#32, 0x00190913#32, 0x00193313#32, 0x006989b3#32]

def samplerCode12 := sampleLo ++ sampleHi
shrincs_block lowBlock := symRun {} sampleLo 0x41b0#64 10
shrincs_block reduceBlock := symRun {} reduce45 0x4300#64 13
shrincs_block highBlock := symRun {} sampleHi 0x41d8#64 24

private theorem carry_eq (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat ∧
    (carry x y).toNat ≤ 1 := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

structure Reply12 (s : MachineState) (x : BitVec 256) : Prop extends Answer s x where
  ptr : s.getReg .x12 = 0x1040#64

private theorem seed_eq (x : BitVec 256) (a b c d : Word)
    (lo : value a b = x.toNat % 2^128) (hi : value c d = x.toNat / 2^128) :
    let r := half a b 45
    let u := half c d 46
    value r.1 r.2 = (lineG (seedOf x) 0).val ∧
    value (u.1+1) (u.2+carry u.1 1) = (seedOf x).2.val.val := by
  intro r u
  constructor
  · rw [half_eq _ _ _ (Or.inl rfl), lo]
    simp only [lineG, seedOf, Nat.cast_zero, zero_mul, add_zero, ZMod.val_natCast]; rfl
  · have hh : value u.1 u.2 = (x.toNat / 2^128) % (modulus - 1) := by
      rw [half_eq _ _ _ (Or.inr rfl), hi]; rfl
    have hc := carry_eq u.1 1
    change _ = (ShrincsGolfCandidate.S54.step (x.toNat / 2^128)).val.val
    rw [step_val, ← hh]
    have hn := Nat.mod_lt (x.toNat / 2^128) (show 0 < modulus - 1 by decide)
    unfold value modulus at *
    rw [BitVec.toNat_add u.2]
    simp only [BitVec.reduceToNat] at hc
    omega

theorem sampler_run12 {im : Image} (shared : CodeAt im 0x4300 reduce45) (code : CodeAt im 0x41b0 samplerCode12)
    (s : MachineState) (hp : s.pc = 0x41b0) (x : BitVec 256) (hx : Reply12 s x) :
    ∃ t, Steps im s 47 53 t ∧ t.pc = 0x4238 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x18,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨lo,hi⟩ := Fold91.split_code code
  have ho : lowBlock.res.obligs s := by
    simp only [Result.obligs, lowBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx.ptr]
    decide
  let u := lowBlock.res.toState s
  let v := reduceBlock.res.toState u
  have hh : highBlock.res.obligs v := by
    have ptr : v.getReg .x12 = 0x1040#64 := hx.ptr
    simp only [Result.obligs, highBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    decide
  have su := symRun_sound lowBlock lo s hp ho
  have uv := symRun_sound reduceBlock shared u rfl trivial
  have pos : v.pc = 0x41d8#64 := by
    simp only [v, u, Result.toState_pc, reduceBlock.res, E.eval, BinOp.eval, Result.toState_getReg, lowBlock.res]
    change 0x41d8#64 &&& 18446744073709551614#64 = 0x41d8#64
    decide
  have vt := symRun_sound highBlock hi v pos hh
  refine ⟨_, (su.trans uv).trans vt, rfl, ?_, ?_, fun _ => rfl⟩
  case refine_2 =>
    intro q hq
    exact (SymState.regsPreserved (st := highBlock.res.st) (clob := [.x6,.x7,.x8,.x9,.x18,.x19])
      rfl v _ q hq).trans ((SymState.regsPreserved (st := reduceBlock.res.st)
      (clob := [.x6,.x7,.x8,.x9,.x18,.x19]) rfl u _ q hq).trans
      (SymState.regsPreserved (st := lowBlock.res.st) (clob := [.x6,.x7,.x8,.x9,.x18,.x19]) rfl s _ q hq))
  apply seed_eq x (s.getMem (s.getReg .x12)) (s.getMem (s.getReg .x12 + 8))
    (s.getMem (s.getReg .x12 + 16)) (s.getMem (s.getReg .x12 + 24))
  · rw [hx.ptr, hx.w0, show 0x1040#64 + 8 = 0x1048#64 by rfl, hx.w1]
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [hx.ptr, show 0x1040#64 + 16 = 0x1050#64 by rfl,
      show 0x1040#64 + 24 = 0x1058#64 by rfl, hx.w2, hx.w3]
    have := x.isLt
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

end

def ask : List (BitVec 32) := [0x00000073#32]
def code := packet ++ (ask ++ samplerCode12)
shrincs_block packetBlock := symRun { noAlias := true } packet 0x1000#64 20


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

theorem sample (shared : CodeAt im 0x4300 reduce45) (fixed : pc = 0x41ac) (hc : CodeAt im pc (ask ++ samplerCode12)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 48 fun t x c =>
      t.pc = pc+140 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨48,183,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 47) ?_
  rintro _ x _ ⟨rfl,rfl⟩ _
  have wr := writeHash_getMem_words s x
  rw [pre.x12] at wr
  have out : MemEqOutside [(0x1040,0x1060)] s (writeHash s x) := by
    intro q hq
    have off := hq _ (List.mem_singleton.2 rfl)
    apply writeHash_getMem_ne <;> rw [pre.x12] <;> rintro rfl <;> revert off <;> decide
  have pos : (writeHash s x).pc = pc+4 := by rw [writeHash_pc,hp]; rfl
  let u := writeHash s x
  have ans : Reply12 u x := ⟨⟨wr.1,wr.2.1,wr.2.2.1,wr.2.2.2⟩,(writeHash_getReg s x _).trans pre.x12⟩
  subst pc
  obtain ⟨t,run,last,salt,reg,mem⟩ := sampler_run12 shared b u pos x ans
  refine ⟨47,53,_,le_rfl,run,last,salt,?_,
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

theorem salt0_run (shared : CodeAt p.image 0x4300 reduce45) (fixed : pc = 0x415c) (h : p.Fits) (hc : CodeAt p.image pc code)
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 68 fun t x c =>
      t.pc = pc+220 ∧ First p t sk msg top x ∧ c = ⟨68,203,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨u,su,pos,pre,sp,fr⟩ := prepare a hp r.inp
  refine (SimRun.steps_then su (sample shared (by rw [fixed]; rfl) b pos pre)).conseq le_rfl ?_
  rintro t x _ ⟨_,⟨last,salt,msgAt,base,stack,mem,rfl⟩,_,rfl⟩ _
  exact ⟨last.trans (BitVec.add_assoc pc 80 140),
    ⟨r.keep h (stack.trans sp) (fun q hq => (mem q (by simpa [privateFrame])).trans
      (fr q (by simpa [privateFrame]))),salt,msgAt,base⟩,rfl⟩

theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (Release.code ++ (code ++ tail))) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    Release.At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) code ∧ CodeAt p.image (base+292) tail ∧
    p.image.byteSize = 12456 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,body⟩ := Release.linked h children (code ++ tail) rest d dec target
  obtain ⟨init,last⟩ := Fold91.split_code body
  refine ⟨rel,child,init,?_,?_⟩
  · change CodeAt p.image (Release.entry children+72+220) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [Release.size h children (code ++ tail) rest,List.length_append,show code.length = 55 from rfl]
    omega

theorem first_run (shared : CodeAt p.image 0x4300 reduce45) (fixed : pc = 0x415c) (h : p.Fits) (hc : CodeAt p.image pc (code ++ trialCode))
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (do
      let x ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let y ← hQuery (wireHMsg (widen (saltAt (saltSeed x) 0)) msg)
      pure (x,y)) 77 fun t xy c =>
      t.pc = pc+256 ∧ First p t sk msg top xy.1 ∧ Answer t xy.2 ∧ c = ⟨77,341,2,2⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (m₂ := 9)
    (salt0_run shared fixed h a hp r) ?_
  rintro u x c ⟨pos,first,rfl⟩ _
  have dig := (trial_run b u pos first.base x 0 first.salt msg first.suffixAt).map (fun y => (x,y))
  rw [map_eq_bind_pure_comp] at dig
  refine dig.conseq le_rfl ?_
  rintro t _ k ⟨y,⟨rfl,last,ans,salt,suf,reg,fr⟩,rfl⟩ _
  refine ⟨last.trans (BitVec.add_assoc pc 220 36),
    ⟨first.toReady.keep h (reg _ (by decide)) ?_,salt,suf,(reg _ (by decide)).trans first.base⟩,ans,rfl⟩
  intro q hq
  apply fr
  simp [trialWrites]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
