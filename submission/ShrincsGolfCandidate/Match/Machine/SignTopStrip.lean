-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `Strip.code` is `strip22 ++ Lz.bR1` (52w @ `0x4264..0x4334`), calling shared `stripFillSub` @ `0x2878`.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SignTopLoop

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Strip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {im : Image} {pc : Word} {s t : MachineState}

theorem topSib_val (t3 : Scheme.Top) {lf : Nat} (h : lf < 412) : topSib t3 lf = if lf / 256 = 0 then t3.pair.2.val else t3.pair.1.val := by
  have hd : htDeep 3 = 312 := rfl
  have h9 : htHeight 3 = 9 := rfl
  have key : ∀ n i, route (n + 1) i = i.testBit n :: route n i := fun n i => by
    unfold route; rw [List.range_succ, List.reverse_append]; rfl
  have lst : ∀ (b : Bool) (bs : List Bool), (openPair t3.pair (b :: bs)).1.getLastD 0 = (if b then t3.pair.1 else t3.pair.2).val := fun b bs => by
    simp only [openPair]; rw [List.getLastD_concat]
  unfold topSib authPath leafRoute pathLen shallow leafIdx
  rw [hd, h9]
  by_cases h1 : 312 ≤ lf
  · have tb : (312 / 2 + (lf - 312)).testBit 7 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    rw [if_pos h1, if_pos h1, show 9 - 1 = 7 + 1 from rfl, key, lst, tb, if_neg (show ¬ lf / 256 = 0 by omega)]; rfl
  · rw [if_neg h1, if_neg h1, show 9 - 0 = 8 + 1 from rfl, key, lst]
    by_cases h2 : lf / 256 = 0
    · rw [if_pos h2, show lf.testBit 8 = false by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega]; rfl
    · rw [if_neg h2, show lf.testBit 8 = true by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega]; rfl

theorem reduce (nd : Node) (h : InMerkle nd) :
    rv64_divu (rv64_remu ((nodeLo0 nd >>> 19) + rv64_remu (nodeLo1 nd) 556185 * 532757) 556185) 5 =
      w (authTopStrip nd).2 := by
  have hn := lt_of_lt_of_le h (show MERKLE_RADIX ≤ 2^128 by decide)
  have e : (nodeLo0 nd >>> 19) = w (nd.toNat % 2^64 / 2^19) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,nodeLo0,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,w,BitVec.toNat_ofNat]
    omega
  have f : nodeLo1 nd = w (nd.toNat / 2^64) := by
    apply BitVec.eq_of_toNat_eq
    rw [nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,w,BitVec.toNat_ofNat]
  rw [e,f]
  change rv64_divu (rv64_remu (w _ + rv64_remu (w _) (w 556185) * w 532757) (w 556185)) (w 5) =
    w (nd.toNat / 2^19 / 5 % 111237)
  unfold w
  rw [rv64_remu_ofNat _ _ (by omega) (by decide) (by decide),← BitVec.ofNat_mul,
    bv_ofNat_add,rv64_remu_ofNat _ _ (by omega) (by decide) (by decide),
    rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)]
  congr 1
  have split : nd.toNat / 2^19 = nd.toNat % 2^64 / 2^19 + nd.toNat / 2^64 * 2^45 := by omega
  have key := Nat.mul_mod (nd.toNat / 2^64) (2^45) 556185
  rw [show 2^45 % 556185 = 532757 from rfl] at key
  rw [split]
  omega

def fillCode : List (BitVec 32) := [0x00533023#32, 0x00830313#32, 0xfe731ce3#32]
shrincs_block fillBlock := symRun {} fillCode 0x1000#64 3

theorem fill_turn (hc : CodeAt im pc fillCode) (s : MachineState) (hp : s.pc = pc)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (hl : a+8 ≤ z)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if a+8 = z then pc + 12 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (a+8) ∧ RegsPreserved [.x6] s t ∧
      t.getMem (BitVec.ofNat 64 a) = s.getReg .x5 ∧
      ∀ p, p ≠ BitVec.ofNat 64 a → t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hv : accessValid (s.getReg .x6) 8 = true := by
    rw [start]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (a+8) := by rw [start]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_reloc fillBlock (by decide) hc s hp ?_,?_,e,SymState.regsPreserved rfl s _,?_,?_⟩
  · simpa only [Result.obligs, fillBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero] using hv
  · simp only [SymState.toState_pc, fillBlock.res, E.eval, BinOp.eval, CmpOp.eval, e, stop]
    have iff : BitVec.ofNat 64 (a+8) = BitVec.ofNat 64 z ↔ a+8 = z := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [bne_iff_ne, ne_eq, iff]
    by_cases h : a+8 = z
    · rw [if_neg (by simp [h]), if_pos h]; exact bv_reloc_pc0 pc 12
    · rw [if_pos h, if_neg h]; simp
  · simp [SymState.toState_getMem,fillBlock.res,memEval,Addr.eval,E.eval,start]
  · intro p h
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv he
    simp only [fillBlock.res, List.mem_singleton] at he
    subst kv
    simpa only [Addr.eval, E.eval, start, BitVec.add_zero] using h

theorem fill_run (hc : CodeAt im pc fillCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (len : a+8*n = z)
    (s : MachineState) (hp : s.pc = pc)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, Steps im s (3*n) (3*n) t ∧ t.pc = pc + 12 ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x6] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a+8*i)) = s.getReg .x5) ∧
      MemEqOutside [(a,z)] s t := by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have hm : MEMORY_BYTES = 2^24 := rfl
    obtain ⟨u,run,pu,ru,gu,zero,mem⟩ := fill_turn hc s hp a z ha hz (by omega) start stop
    have away : ∀ p : Word, p.toNat < a ∨ z ≤ p.toNat → u.getMem p = s.getMem p := by
      intro p h
      apply mem
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      omega
    by_cases h : n = 0
    · subst n
      have e : a+8 = z := by omega
      rw [if_pos e] at pu
      refine ⟨u, run, pu, by rw [ru,e], gu, ?_, fun p h => away p (h _ (List.mem_cons_self ..))⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact zero
    rw [if_neg (by omega)] at pu
    obtain ⟨v,r,p,g,keep,cl,out⟩ := ih (by omega) (a+8) (by omega) (by omega) u pu ru
      ((gu _ (by decide)).trans stop)
    rw [show 3*(n+1) = 3+3*n by omega]
    refine ⟨v,run.trans r,p,g,gu.trans keep (by decide) (by decide),?_,?_⟩
    · rintro (_|i) hi
      · rw [out]
        · exact zero
        simp only [List.mem_singleton, forall_eq, Nat.mul_zero, Nat.add_zero]
        rw [bv_ofNat_toNat_of_lt (by omega)]
        omega
      · rw [show a+8*(i+1) = a+8+8*i by omega]
        exact (cl i (by omega)).trans (gu _ (by decide))
    · intro p h
      have he : p.toNat < a ∨ z ≤ p.toNat := h _ (List.mem_cons_self ..)
      rw [out, away _ he]
      simp only [List.mem_singleton, forall_eq]
      omega

def preCode : List (BitVec 32) := [
  0x00020537#32,0x06050513#32,0x00088637#32,0xc9960613#32,0x000826b7#32,
  0x11568693#32,0x00500713#32,0x00019337#32,0x0001a3b7#32,0x80038393#32]
def call1Code : List (BitVec 32) := [0xdecfe0ef#32]
def midCode : List (BitVec 32) := [0x4e030393#32]
def call2Code : List (BitVec 32) := [0xde4fe0ef#32]
def enter : List (BitVec 32) := [
  0x02c68a37#32,0x03da0a13#32,0x00000a93#32,0x00010bb7#32,0x040b8c13#32,
  0x00018cb7#32,0x100c8c93#32,0x00019d37#32,0x0cc0006f#32]
def table := preCode ++ (call1Code ++ (midCode ++ call2Code))
def strip22 := table ++ enter
def code := strip22 ++ Lz.bR1

def subHead : List (BitVec 32) :=
  [0x00053283#32,0x00853e03#32,0xfe050513#32,0x0132d293#32,0x02ce7e33#32,
   0x02de0e33#32,0x01c282b3#32,0x02c2f2b3#32,0x02e2d2b3#32]

shrincs_block preBlock := symRun {} preCode 0x4264#64 10
shrincs_block midBlock := symRun {} midCode 0x4290#64 1
shrincs_block subHeadBlock := symRun {} subHead 0x2878#64 9
shrincs_block enterBlock := symRun {} enter 0x4298#64 9

abbrev cl := [Reg.x1,.x5,.x6,.x7,.x10,.x12,.x13,.x14,.x28]

theorem root {v : VT} {tr : Tr} {i : Nat} (h : Fit tr v) (atV : VTAt s 0x20000 v i) :
    InMerkle v.val ∧ NodeAt s (0x20000+w (32*i)) v.val := by
  cases v <;> cases tr <;> simp only [Fit] at h <;> first | contradiction | exact ⟨h.1,atV.1⟩

private theorem stripFillSub_run
    (hsub : CodeAt im 0x2878 Fold91.Trace.Compact.stripFillSub)
    (hp : s.pc = 0x2878) {nd : Node} {src a z n : Nat}
    (hn : 0 < n) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (hlen : a + 8 * n = z)
    (hsrc : src = 0x20060 ∨ src = 0x20040)
    (h10 : s.getReg .x10 = w src) (h12 : s.getReg .x12 = 556185#64)
    (h13 : s.getReg .x13 = 532757#64) (h14 : s.getReg .x14 = 5#64)
    (h6 : s.getReg .x6 = w a) (h7 : s.getReg .x7 = w z)
    (hnd : InMerkle nd) (input : NodeAt s (w src) nd) :
    ∃ t, Steps im s (10 + 3 * n) (22 + 3 * n) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x6 = w z ∧ t.getReg .x10 = w (src - 32) ∧
      RegsPreserved [.x5,.x6,.x10,.x28] s t ∧
      (∀ i < n, t.getMem (w (a + 8 * i)) = w (authTopStrip nd).2) ∧
      MemEqOutside [(a, z)] s t := by
  have cH : CodeAt im 0x2878 subHead := by
    have r := CodeAt.sub hsub 0 9 (by decide)
    rw [show (Fold91.Trace.Compact.stripFillSub.drop 0).take 9 = subHead by decide] at r
    exact r
  have cF : CodeAt im 0x289c fillCode := by
    have r := CodeAt.sub hsub 9 3 (by decide)
    rw [show (Fold91.Trace.Compact.stripFillSub.drop 9).take 3 = fillCode by decide] at r
    exact r
  have cR : CodeAt im 0x28a8 [0x00008067#32] := CodeAt.sub hsub 12 1 (by decide)
  have s1 := symRun_sound subHeadBlock cH s hp (by
    simp only [Result.obligs,subHeadBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h10,BitVec.add_zero]
    rcases hsrc with rfl | rfl <;> decide)
  let u := subHeadBlock.res.toState s
  have ru : RegsPreserved [.x5,.x10,.x28] s u := SymState.regsPreserved rfl s _
  have mu : ∀ p, u.getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = w (authTopStrip nd).2 := by
    simp only [u,Result.toState_getReg,subHeadBlock.res,RegFile.get,E.eval,BinOp.eval,
      h10,h12,h13,h14]
    rw [input.1,input.2.1]
    exact reduce nd hnd
  have u10 : u.getReg .x10 = w (src - 32) := by
    simp only [u,Result.toState_getReg,subHeadBlock.res,RegFile.get,E.eval,BinOp.eval,h10]
    rcases hsrc with rfl | rfl <;> decide
  obtain ⟨v,sv,pv,v6,rv,arr,mv⟩ := fill_run cF n hn a z ha hz hlen u rfl
    ((ru .x6 (by decide)).trans h6) ((ru .x7 (by decide)).trans h7)
  have sRet := Steps.of_ret cR 0 rfl v (pv.trans (by decide))
  have hv1 : v.getReg .x1 = s.getReg .x1 := (rv .x1 (by decide)).trans (ru .x1 (by decide))
  rw [hv1] at sRet
  let t := v.setPC (s.getReg .x1 &&& ~~~1#64)
  refine ⟨t,((s1.trans sv).trans sRet).of_eq (by simp only [subHeadBlock.res]; omega) (by simp only [subHeadBlock.res]; omega),rfl,v6,
    (rv .x10 (by decide)).trans u10,ru.trans rv (by decide) (by decide),
    fun i hi => (arr i hi).trans u5,fun p hp => (mv p hp).trans (mu p)⟩

variable {top : Scheme.Top} {p : Parts} {sk : SecretKey} {msg : Message} {x : BitVec 256}

theorem table_run (hsub : CodeAt im 0x2878 Fold91.Trace.Compact.stripFillSub)
    (hc : CodeAt im 0x4264 table) (hp : s.pc = 0x4264)
    (heap : PairAt s 0x20000 (htShape 3) top.pair) :
    ∃ t, Steps im s 1269 1293 t ∧ t.pc = 0x4298 ∧ RegsPreserved cl s t ∧
      MemEqOutside [(0x19000,0x19ce0)] s t ∧
      ∀ lf < 412, t.getMem (w (0x19000+8*lf)) = w (Loop.target top lf) := by
  obtain ⟨cPre,r⟩ := Fold91.split_code hc
  change CodeAt im 0x428c _ at r
  obtain ⟨cC1,r⟩ := Fold91.split_code r
  change CodeAt im 0x4290 _ at r
  obtain ⟨cMid,cC2⟩ := Fold91.split_code r
  change CodeAt im 0x4294 call2Code at cC2
  obtain ⟨hr,m⟩ := root heap.fit.2 heap.right
  obtain ⟨hl,n⟩ := root heap.fit.1 heap.left
  have sPre := symRun_sound preBlock cPre s hp trivial
  let u0 := preBlock.res.toState s
  have ru0 : RegsPreserved [.x6,.x7,.x10,.x12,.x13,.x14] s u0 := SymState.regsPreserved rfl s _
  have mu0 : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hf1 : fetch im u0 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-0x1a14)))) :=
    (CodeAt.fetch_at cC1 0 0xdecfe0ef#32 rfl u0 rfl).trans rfl
  have sJ1 := Steps.of_jal_ra hf1
  let u1 := (u0.setReg .x1 0x4290#64).setPC 0x2878#64
  have hu1 : Steps im u0 1 1 u1 := by
    simpa only [show u0.pc = 0x428c#64 from rfl,
      show (0x428c#64 : Word) + 4#64 = 0x4290#64 from rfl,
      show (0x428c#64 : Word) + signExtend21 (BitVec.ofInt 21 (-0x1a14)) = 0x2878#64 from rfl] using sJ1
  have ru1 : RegsPreserved [.x1] u0 u1 := fun r hr => by
    have hne : r ≠ .x1 := fun e => hr (by simp [e])
    exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hne.symm)
  obtain ⟨v,sv,pv,v6,v10,rv,arrR,mv⟩ := stripFillSub_run hsub (s := u1) rfl (n := 256) (a := 0x19000) (z := 0x19800)
    (src := 0x20060) (by decide) (by decide) (by decide) rfl (.inl rfl)
    ((ru1 .x10 (by decide)).trans rfl) ((ru1 .x12 (by decide)).trans rfl)
    ((ru1 .x13 (by decide)).trans rfl) ((ru1 .x14 (by decide)).trans rfl)
    ((ru1 .x6 (by decide)).trans rfl) ((ru1 .x7 (by decide)).trans rfl) hr
    ⟨(mu0 _).trans m.1,(mu0 _).trans m.2.1,(mu0 _).trans m.2.2⟩
  have pv' : v.pc = 0x4290#64 := by
    rw [pv]
    have h1 : u1.getReg .x1 = 0x4290#64 :=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
    rw [h1]; decide
  have sMid := symRun_sound midBlock cMid v pv' trivial
  let y0 := midBlock.res.toState v
  have ry0 : RegsPreserved [.x7] v y0 := SymState.regsPreserved rfl v _
  have my0 : ∀ q, y0.getMem q = v.getMem q := SymState.memEq_of_nil rfl v _
  have y0_7 : y0.getReg .x7 = w 0x19ce0 := by
    simp only [y0,Result.toState_getReg,midBlock.res,RegFile.get,E.eval,BinOp.eval,v6]; decide
  have hf2 : fetch im y0 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-0x1a1c)))) :=
    (CodeAt.fetch_at cC2 0 0xde4fe0ef#32 rfl y0 rfl).trans rfl
  have sJ2 := Steps.of_jal_ra hf2
  let y1 := (y0.setReg .x1 0x4298#64).setPC 0x2878#64
  have hy1 : Steps im y0 1 1 y1 := by
    simpa only [show y0.pc = 0x4294#64 from rfl,
      show (0x4294#64 : Word) + 4#64 = 0x4298#64 from rfl,
      show (0x4294#64 : Word) + signExtend21 (BitVec.ofInt 21 (-0x1a1c)) = 0x2878#64 from rfl] using sJ2
  have ry1 : RegsPreserved [.x1] y0 y1 := fun r hr => by
    have hne : r ≠ .x1 := fun e => hr (by simp [e])
    exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hne.symm)
  have nodeL : NodeAt y1 0x20040 top.pair.1.val :=
    ⟨(my0 _).trans ((mv _ (by decide)).trans ((mu0 _).trans n.1)),
     (my0 _).trans ((mv _ (by decide)).trans ((mu0 _).trans n.2.1)),
     (my0 _).trans ((mv _ (by decide)).trans ((mu0 _).trans n.2.2))⟩
  obtain ⟨t,st,pt,_,_,rt,arrL,mt⟩ := stripFillSub_run hsub (s := y1) rfl (n := 156) (a := 0x19800) (z := 0x19ce0)
    (src := 0x20040) (by decide) (by decide) (by decide) rfl (.inr rfl)
    ((ry1 .x10 (by decide)).trans ((ry0 .x10 (by decide)).trans v10))
    ((ry1 .x12 (by decide)).trans ((ry0 .x12 (by decide)).trans ((rv .x12 (by decide)).trans ((ru1 .x12 (by decide)).trans rfl))))
    ((ry1 .x13 (by decide)).trans ((ry0 .x13 (by decide)).trans ((rv .x13 (by decide)).trans ((ru1 .x13 (by decide)).trans rfl))))
    ((ry1 .x14 (by decide)).trans ((ry0 .x14 (by decide)).trans ((rv .x14 (by decide)).trans ((ru1 .x14 (by decide)).trans rfl))))
    ((ry1 .x6 (by decide)).trans ((ry0 .x6 (by decide)).trans v6))
    ((ry1 .x7 (by decide)).trans y0_7) hl nodeL
  have pt' : t.pc = 0x4298#64 := by
    rw [pt]
    have h1 : y1.getReg .x1 = 0x4298#64 :=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
    rw [h1]; decide
  have r1 : RegsPreserved cl s v := (ru0.trans (c := cl) ru1 (by decide) (by decide)).trans rv (by decide) (by decide)
  have r2 : RegsPreserved cl v t := (ry0.trans (c := cl) ry1 (by decide) (by decide)).trans rt (by decide) (by decide)
  refine ⟨t,((((sPre.trans hu1).trans sv).trans (sMid.trans hy1)).trans st).of_eq (by decide) (by decide),
    pt',r1.trans r2 (by decide) (by decide),?_,?_⟩
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact (mt q (by simp; omega)).trans ((my0 q).trans ((mv q (by simp; omega)).trans (mu0 q)))
  · intro lf hlf
    unfold Loop.target
    rw [topSib_val top hlf]
    split
    · exact (mt _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans ((my0 _).trans (arrR lf (by omega)))
    · rw [show 0x19000+8*lf = 0x19800+8*(lf-256) by omega]
      exact arrL (lf-256) (by omega)

theorem launch (hc : CodeAt im 0x4298 enter) (hp : s.pc = 0x4298) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = 0x4384 ∧
      RegsPreserved [.x20,.x21,.x23,.x24,.x25,.x26] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = w M_FTS ∧ t.getReg .x21 = 0 ∧ t.getReg .x23 = 0x10000 ∧
      t.getReg .x24 = 0x10040 ∧ t.getReg .x25 = 0x18100 ∧ t.getReg .x26 = 0x19000 := by
  exact ⟨_,symRun_sound enterBlock hc s hp trivial,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem run (h : p.Fits) (hc : CodeAt p.image 0x4264 code) (hp : s.pc = 0x4264)
    (r : Begin.First p s sk msg top x) :
    ∃ t, Steps p.image s 1278 1302 t ∧ Loop.Head p 0x4334 sk msg top x M_FTS 0 0 {} t := by
  obtain ⟨hs22,_⟩ := Fold91.split_code hc
  obtain ⟨a,b⟩ := Fold91.split_code hs22
  obtain ⟨u,su,pos,ru,mem,arr⟩ := table_run (p.stripFillSub_at h) a hp r.heap
  obtain ⟨t,ut,last,rt,mt,n,j,hi,lo,short,ptr⟩ := launch b pos
  have regs : RegsPreserved (cl ++ [.x20,.x21,.x23,.x24,.x25,.x26]) s t :=
    ru.trans rt (by decide) (by decide)
  have fr (q : Word) (hq : q.toNat < 0x19000 ∨ 0x19ce0 ≤ q.toNat) :
      t.getMem q = s.getMem q := (mt q).trans (mem q (by simpa))
  have ready := r.toReady.preserve h (regs _ (by decide)) (fun q hq => fr q (by omega))
  refine ⟨_,su.trans ut,?_⟩
  rw [Loop.Head,if_neg (by decide)]
  refine ⟨last,ready.inp,ready.heap,ready.cache,ready.empty,fun i hi => (mt _).trans (arr i hi),
    ⟨fun i hi => (fr _ ?_).trans (r.suffixAt.1 i hi),(fr _ (by decide)).trans r.suffixAt.2⟩,?_,
    ready.stack,n,j,(regs _ (by decide)).trans r.base,hi,lo,short,ptr⟩
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold StrideRun.Holds
    rw [regs .x8 (by decide),regs .x9 (by decide),regs .x18 (by decide),regs .x19 (by decide)]
    exact r.salt

end ShrincsGolfCandidate.S2769.Machine.Survive.Strip
