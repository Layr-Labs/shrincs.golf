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

def front : List (BitVec 32) := [
  0x00001b37,0x00200313,0x006b3023,0x00003303,0x006b3423,0x00803303,0x006b3823,0x5b0000ef]
def message : List (BitVec 32) := [0x020b3c23,0x03000513,0x018b0593,0x05000613,0x0400006f]
def finish : List (BitVec 32) := [0x000b0513,0x04000593,0x040b0613,0x00000293]
def packet := front ++ finish
section
open ShrincsGolfCandidate.S54
/-- Both callers finish the same reduction. Only x7 carries the link. -/
def reduce45 : List (BitVec 32) := [0x01b4d313#32,0x02549493#32,0x0254d493#32,0x03d30333#32,0x00640433#32,0x00643333#32,
  0x006484b3#32,0x41d00f33#32,0x01e43333#32,0x00134313#32,0x00648333#32,0x01b35313#32,
  0x40600333#32,0x01d37333#32,0x00640433#32,0x00643333#32,0x006484b3#32,0x02549493#32,
  0x0254d493#32,0x00038067#32]
def sampleHi : List (BitVec 32) := [0x01063403#32,0x01863483#32,0x02e00e93#32,0x0f0003ef#32]
def sampleLo : List (BitVec 32) := [0x00040913#32,0x00048993#32,0x00190913#32,0x00193313#32,0x006989b3#32,0x00063403#32,
  0x00863483#32,0x02d00e93#32,0x0cc003ef#32]
def samplerCode12 := sampleHi ++ sampleLo
shrincs_block highBlock := symRun {} sampleHi 0x417c#64 4
shrincs_block lowBlock := symRun {} sampleLo 0x418c#64 9
shrincs_block foldBlock := symRun {} reduce45 0x4278#64 20
shrincs_block reduceBlock := symRun {} ((reduce45.drop 6).take 14) 0x4290#64 14

abbrev sampleRegs := [Reg.x6,.x7,.x8,.x9,.x18,.x19,.x29,.x30]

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

theorem sampler_run12 {im : Image} (shared : CodeAt im 0x4278 reduce45) (code : CodeAt im 0x417c samplerCode12)
    (s : MachineState) (hp : s.pc = 0x417c) (x : BitVec 256) (hx : Reply12 s x) :
    ∃ t, Steps im s 53 59 t ∧ t.pc = 0x41b0 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved sampleRegs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hi,lo⟩ := Fold91.split_code code
  have ho : highBlock.res.obligs s := by
    simp only [Result.obligs,highBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx.ptr]
    decide
  let u := highBlock.res.toState s
  let v := foldBlock.res.toState u
  let a := lowBlock.res.toState v
  have hl : lowBlock.res.obligs v := by
    have ptr : v.getReg .x12 = 0x1040#64 := hx.ptr
    simp only [Result.obligs,lowBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    decide
  have su := symRun_sound highBlock hi s hp ho
  have uv := symRun_sound foldBlock shared u rfl trivial
  have va := symRun_sound lowBlock lo v (by change 0x418c#64 &&& 18446744073709551614#64 = 0x418c#64; decide) hl
  have at' := symRun_sound foldBlock shared a rfl trivial
  refine ⟨_,((su.trans uv).trans va).trans at',by change 0x41b0#64 &&& 18446744073709551614#64 = 0x41b0#64; decide,?_,?_,fun _ => rfl⟩
  case refine_2 =>
    intro q hq
    exact (SymState.regsPreserved (st := foldBlock.res.st) (clob := sampleRegs) rfl a _ q hq).trans
      ((SymState.regsPreserved (st := lowBlock.res.st) (clob := sampleRegs) rfl v _ q hq).trans
      ((SymState.regsPreserved (st := foldBlock.res.st) (clob := sampleRegs) rfl u _ q hq).trans
      (SymState.regsPreserved (st := highBlock.res.st) (clob := sampleRegs) rfl s _ q hq)))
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
shrincs_block packetBlock := symRun { noAlias := true } front 0x4148#64 8
shrincs_block msgBlock := symRun {} message 0x4714#64 5
shrincs_block finishBlock := symRun {} finish 0x4168#64 4

def Helpers (im : Image) := CodeAt im 0x4764 (Release.moveCode ++ [0x00008067#32]) ∧ CodeAt im 0x4714 message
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

theorem msg_run (h : Helpers im) (hp : s.pc = 0x4714) (base : s.getReg .x22 = 0x1000)
    (inp : ∀ i < 4, s.getMem (BitVec.ofNat 64 (48+8*i)) = msg.extractLsb' (64*i) 64) :
    ∃ t, Steps im s 26 26 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ Suffix t msg ∧
      RegsPreserved [.x5,.x10,.x11,.x12] s t ∧ MemEqOutside [(0x1018,0x1040)] s t := by
  let v := msgBlock.res.toState s
  have st : Steps im s 5 5 v := symRun_sound msgBlock h.2 s hp (by
    simp only [Result.obligs,msgBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
  have dst : v.getReg .x11 = 0x1018 := by change s.getReg .x22 + 24 = _; rw [base]; rfl
  have zero : v.getMem 0x1038 = 0 := by simp [v,Result.toState_getMem,msgBlock.res,memEval,Addr.eval,E.eval,base]
  have same (a : Word) (ha : a ≠ 0x1038#64) : v.getMem a = s.getMem a := by
    simp [v,Result.toState_getMem,msgBlock.res,memEval,Addr.eval,E.eval,base,ha]
  obtain ⟨u,run,pos,reg,mem,cp⟩ := Release.move_run (s := v) (a := 48) (b := 0x1018) (n := 4)
    (Fold91.split_code h.1).1 rfl (by decide) rfl dst rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have ret := Steps.of_ret h.1 5 rfl u pos
  rw [reg .x1 (by decide)] at ret
  refine ⟨_,(st.trans run).trans ret,rfl,⟨?_,(mem _ (by decide)).trans zero⟩,?_,?_⟩
  · intro i hi
    exact (cp i hi).trans ((same _ (by interval_cases i <;> decide)).trans (inp i hi))
  · intro r hr
    exact (reg r (by simp [Release.cl] at hr ⊢; exact ⟨hr.1,hr.2.1,hr.2.2.1⟩)).trans
      (SymState.regsPreserved (st := msgBlock.res.st) (clob := [.x5,.x10,.x11,.x12]) rfl s _ r hr)
  · intro q hq
    simp at hq
    exact (mem _ (by simp; omega)).trans (same _ (by rintro rfl; simp at hq))

theorem prepare (h : Helpers im) (hc : CodeAt im 0x4148 packet) (hp : s.pc = 0x4148) (inp : p.Inputs s sk msg) :
    ∃ t, Steps im s 38 38 t ∧ t.pc = 0x4178 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  let v := packetBlock.res.toState s
  have run : Steps im s 8 8 v := symRun_sound packetBlock a s hp (by
    simp only [Result.obligs,packetBlock.res,Oblig.all])
  obtain ⟨u,st,pos,tail,reg,mem⟩ := msg_run (msg := msg) (s := v) h rfl rfl (by
    intro i hi; interval_cases i; exacts [inp.2.2.1 0 (by decide),inp.2.2.1 1 (by decide),inp.2.2.1 2 (by decide),inp.2.2.1 3 (by decide)])
  have link : v.getReg .x1 = 0x4168#64 := rfl
  rw [link] at pos
  have fin := symRun_sound finishBlock b u (pos.trans (by decide)) trivial
  have r22 : u.getReg .x22 = 0x1000 := reg .x22 (by decide)
  let t := finishBlock.res.toState u
  refine ⟨t,(run.trans st).trans fin,rfl,⟨rfl,r22,rfl,?_,r22,?_,tail⟩,reg .x2 (by decide),?_⟩
  · change u.getReg .x22 + 64 = _; rw [r22]; rfl
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery t 0x1000 1 le_rfl _ r22 rfl (by decide) (by decide)
    intro i hi
    have le : i < 8 := hi
    interval_cases i
    exacts [mem _ (by decide),(mem _ (by decide)).trans ((inp.2.1 0 (by decide)).trans (prf_lo sk)),
      (mem _ (by decide)).trans ((inp.2.1 1 (by decide)).trans (prf_hi sk)),
      tail.1 0 (by decide),tail.1 1 (by decide),tail.1 2 (by decide),tail.1 3 (by decide),tail.2]
  · intro q hq
    simp [privateFrame] at hq
    refine (mem q (by simp; omega)).trans ?_
    exact SymState.memEqOutside (st := packetBlock.res.st) (ranges := privateFrame) (s := s) (pc := packetBlock.res.pc.eval s) (h := fun kv hkv a ha => by
      have out := ha _ (List.mem_singleton.2 rfl)
      simp only [packetBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at out) q (by simpa [privateFrame] using hq)

theorem sample (shared : CodeAt im 0x4278 reduce45) (fixed : pc = 0x4178) (hc : CodeAt im pc (ask ++ samplerCode12)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 54 fun t x c =>
      t.pc = pc+56 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨54,189,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 53) ?_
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
  refine ⟨53,59,_,le_rfl,run,last,salt,?_,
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

theorem salt0_run (helper : Helpers p.image) (shared : CodeAt p.image 0x4278 reduce45) (fixed : pc = 0x4148) (h : p.Fits) (hc : CodeAt p.image pc code)
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 92 fun t x c =>
      t.pc = pc+104 ∧ First p t sk msg top x ∧ c = ⟨92,227,1,1⟩ := by
  subst pc
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨u,su,pos,pre,sp,fr⟩ := prepare helper a hp r.inp
  refine (SimRun.steps_then su (sample shared rfl b pos pre)).conseq le_rfl ?_
  rintro t x _ ⟨_,⟨last,salt,msgAt,base,stack,mem,rfl⟩,_,rfl⟩ _
  exact ⟨last,
    ⟨r.keep h (stack.trans sp) (fun q hq => (mem q (by simpa [privateFrame])).trans
      (fr q (by simpa [privateFrame]))),salt,msgAt,base⟩,rfl⟩

theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (Release.code ++ (code ++ tail))) (target : Release.entry children = 0x4110) :
    let base := Release.entry children
    Release.At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+56) code ∧ CodeAt p.image (base+160) tail ∧
    p.image.byteSize = 12244 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,body⟩ := Release.linked h children (code ++ tail) rest target
  obtain ⟨init,last⟩ := Fold91.split_code body
  refine ⟨rel,child,init,?_,?_⟩
  · change CodeAt p.image (Release.entry children+56+104) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [Release.size h children (code ++ tail) rest,List.length_append,show code.length = 26 from rfl]
    omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
