import ShrincsGolfCandidate.Match.Machine.SignTopLoop
set_option debug.skipKernelTC true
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
    rv64_divu (rv64_remu ((nodeLo0 nd >>> 19) + rv64_remu (nodeLo1 nd) 490000 * 488832) 490000) 5 =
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
  change rv64_divu (rv64_remu (w _ + rv64_remu (w _) (w 490000) * w 488832) (w 490000)) (w 5) =
    w (nd.toNat / 2^19 / 5 % 98000)
  unfold w
  rw [rv64_remu_ofNat _ _ (by omega) (by decide) (by decide),← BitVec.ofNat_mul,
    bv_ofNat_add,rv64_remu_ofNat _ _ (by omega) (by decide) (by decide),
    rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)]
  congr 1
  have split : nd.toNat / 2^19 = nd.toNat % 2^64 / 2^19 + nd.toNat / 2^64 * 2^45 := by omega
  have key := Nat.mul_mod (nd.toNat / 2^64) (2^45) 490000
  rw [show 2^45 % 490000 = 488832 from rfl] at key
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
def args : List (BitVec 32) := [
  0x00020537,0x00078637,0xa1060613,0x000776b7,0x58068693,0x00500713]
def reduction : List (BitVec 32) := [
  0x0132d293,0x02ce7e33,0x02de0e33,0x01c282b3,0x02c2f2b3,0x02e2d2b3]
def rightPrep : List (BitVec 32) :=
  args ++ [0x00019337,0x0001a3b7,0x80038393,0x06053283,0x06853e03,0x024000ef]
def leftPrep : List (BitVec 32) := [0x4e038393,0x04053283,0x04853e03,0x014000ef]
def enter : List (BitVec 32) := [0x019a7a37,0x000a0a13,0x00000a93,0x0f80006f]
def retWord : List (BitVec 32) := [0x00008067]
def redFill : List (BitVec 32) := reduction ++ (fillCode ++ retWord)
def prepHoleS : List (BitVec 32) := [
  0x00048413#32, 0x00028493#32, 0xfffb0b13#32, 0x340b5663#32, 0xd04ff06f#32,
  0x00000a13#32, 0x9bdfd06f#32]
def code := rightPrep ++ (leftPrep ++ (enter ++ (redFill ++ (Begin.copy4Plus ++ prepHoleS))))
shrincs_block rightPrepBlock := symRun {} rightPrep 0x4238#64 12
shrincs_block leftPrepBlock := symRun {} leftPrep 0x4268#64 4
shrincs_block enterBlock := symRun {} enter 0x4278#64 4
shrincs_block redBlock := symRun {} reduction 0x4288#64 6
shrincs_block retBlock := symRun {} retWord 0x42ac#64 1
abbrev cl := [Reg.x1,.x5,.x6,.x7,.x10,.x12,.x13,.x14,.x28]
theorem root {v : VT} {tr : Tr} {i : Nat} (h : Fit tr v) (atV : VTAt s 0x20000 v i) :
    InMerkle v.val ∧ NodeAt s (0x20000+w (32*i)) v.val := by
  cases v <;> cases tr <;> simp only [Fit] at h <;> first | contradiction | exact ⟨h.1,atV.1⟩
private theorem redFill_run (hc : CodeAt im 0x4288 redFill) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (len : a+8*n = z)
    {nd : Node} (hnd : InMerkle nd) (s : MachineState) (hp : s.pc = 0x4288#64)
    (ret : Word) (h1 : s.getReg .x1 = ret)
    (h5 : s.getReg .x5 = nodeLo0 nd) (h28 : s.getReg .x28 = nodeLo1 nd)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 a) (h7 : s.getReg .x7 = BitVec.ofNat 64 z)
    (h12 : s.getReg .x12 = 0x77a10#64) (h13 : s.getReg .x13 = 0x77580#64) (h14 : s.getReg .x14 = 5#64) :
    ∃ t, Steps im s (7+3*n) (19+3*n) t ∧ t.pc = (ret &&& ~~~1#64) ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x5,.x6,.x28] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a+8*i)) = w (authTopStrip nd).2) ∧
      MemEqOutside [(a,z)] s t := by
  obtain ⟨cRed, cRest⟩ := Fold91.split_code hc
  obtain ⟨cFill, cRet⟩ := Fold91.split_code cRest
  let u := redBlock.res.toState s
  have su : Steps im s 6 18 u := symRun_sound redBlock cRed s hp trivial
  have ru : RegsPreserved [.x5,.x28] s u := SymState.regsPreserved rfl s _
  have hu5 : u.getReg .x5 = w (authTopStrip nd).2 := by
    rw [← reduce nd hnd]
    simp only [u, Result.toState_getReg, redBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h28, h12, h13, h14]
    rfl
  obtain ⟨v, sv, pv, v6, rv, arr, mv⟩ := fill_run cFill n hn a z ha hz len u rfl
    ((ru .x6 (by decide)).trans h6) ((ru .x7 (by decide)).trans h7)
  let t := retBlock.res.toState v
  have st : Steps im v 1 1 t := symRun_sound retBlock cRet v pv trivial
  have rt : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  have r12 : RegsPreserved [.x5,.x6,.x28] s t := by
    intro q hq
    exact (rt q List.not_mem_nil).trans ((rv q (by intro h; simp at h; subst h; exact hq (by decide))).trans
      (ru q (by intro h; simp at h; rcases h with rfl | rfl <;> exact hq (by decide))))
  have hret : v.getReg .x1 = ret := (rv .x1 (by decide)).trans ((ru .x1 (by decide)).trans h1)
  refine ⟨t, by rw [show 7+3*n = 6+3*n+1 by omega, show 19+3*n = 18+3*n+1 by omega]; exact (su.trans sv).trans st,
    ?_, (rt .x6 (by decide)).trans v6, r12,
    fun i hi => (arr i hi).trans hu5, mv⟩
  simp only [t, Result.toState_pc, retBlock.res, E.eval, BinOp.eval, hret]; rfl
variable {top : Scheme.Top} {p : Parts} {sk : SecretKey} {msg : Message} {x : BitVec 256}
theorem run (h : p.Fits) (fixed : pc = 0x4238) (hc : CodeAt p.image pc code) (hp : s.pc = pc)
    (r : Begin.First p s sk msg top x) :
    ∃ t, Steps p.image s 1270 1294 t ∧ Loop.Head p (pc+244) sk msg top x M_FTS 0 0 {} t := by
  subst pc
  obtain ⟨cR, c1⟩ := Fold91.split_code hc
  obtain ⟨cL, c2⟩ := Fold91.split_code c1
  obtain ⟨cE, c3⟩ := Fold91.split_code c2
  obtain ⟨cRF, _⟩ := Fold91.split_code c3
  obtain ⟨hr, mr⟩ := root r.heap.fit.2 r.heap.right
  obtain ⟨hl, ml⟩ := root r.heap.fit.1 r.heap.left
  let u1 := rightPrepBlock.res.toState s
  have s1 : Steps p.image s 12 12 u1 := symRun_sound rightPrepBlock cR s hp (by
    simp only [Result.obligs, rightPrepBlock.res, Oblig.all])
  have ru1 : RegsPreserved cl s u1 := SymState.regsPreserved rfl s _
  obtain ⟨u2, s2, p2, u2_6, ru2, arrR, mu2⟩ := redFill_run cRF 256 (by decide) 0x19000 0x19800
    (by decide) (by decide) rfl hr u1 rfl 0x4268#64 rfl mr.1 mr.2.1 rfl rfl rfl rfl rfl
  have p2' : u2.pc = 0x4268#64 := p2.trans (by decide)
  have u2_10 : u2.getReg .x10 = 0x20000#64 := (ru2 .x10 (by decide)).trans rfl
  have u2_7 : u2.getReg .x7 = 0x19800#64 := (ru2 .x7 (by decide)).trans rfl
  have u2_12 : u2.getReg .x12 = 0x77a10#64 := (ru2 .x12 (by decide)).trans rfl
  have u2_13 : u2.getReg .x13 = 0x77580#64 := (ru2 .x13 (by decide)).trans rfl
  have u2_14 : u2.getReg .x14 = 5#64 := (ru2 .x14 (by decide)).trans rfl
  have nodeL : NodeAt u2 0x20040 top.pair.1.val :=
    ⟨(mu2 _ (by decide)).trans ml.1, (mu2 _ (by decide)).trans ml.2.1, (mu2 _ (by decide)).trans ml.2.2⟩
  let u3 := leftPrepBlock.res.toState u2
  have s3 : Steps p.image u2 4 4 u3 := symRun_sound leftPrepBlock cL u2 p2' (by
    simp only [Result.obligs, leftPrepBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_10]; decide)
  have ru3 : RegsPreserved [.x1,.x5,.x7,.x28] u2 u3 := SymState.regsPreserved rfl u2 _
  have u3_7 : u3.getReg .x7 = 0x19ce0#64 := by
    simp only [u3, Result.toState_getReg, leftPrepBlock.res, RegFile.get, E.eval, BinOp.eval, u2_7]; decide
  have u3_5 : u3.getReg .x5 = nodeLo0 top.pair.1.val := by
    simp only [u3, Result.toState_getReg, leftPrepBlock.res, RegFile.get, E.eval, Addr.eval, u2_10]
    exact nodeL.1
  have u3_28 : u3.getReg .x28 = nodeLo1 top.pair.1.val := by
    simp only [u3, Result.toState_getReg, leftPrepBlock.res, RegFile.get, E.eval, Addr.eval, u2_10]
    exact nodeL.2.1
  obtain ⟨u4, s4, p4, _, ru4, arrL, mu4⟩ := redFill_run cRF 156 (by decide) 0x19800 0x19ce0
    (by decide) (by decide) rfl hl u3 rfl 0x4278#64 rfl u3_5 u3_28
    ((ru3 .x6 (by decide)).trans u2_6) u3_7
    ((ru3 .x12 (by decide)).trans u2_12) ((ru3 .x13 (by decide)).trans u2_13) ((ru3 .x14 (by decide)).trans u2_14)
  have p4' : u4.pc = 0x4278#64 := p4.trans (by decide)
  let t := enterBlock.res.toState u4
  have s5 : Steps p.image u4 4 4 t := symRun_sound enterBlock cE u4 p4' trivial
  have rt : RegsPreserved [.x20,.x21] u4 t := SymState.regsPreserved rfl u4 _
  have regs : RegsPreserved (cl ++ [.x20,.x21]) s t := by
    intro q hq
    have h1 : q ∉ ([.x20,.x21] : List Reg) := fun h => by
      simp at h; rcases h with rfl | rfl <;> exact hq (by decide)
    have h2 : q ∉ ([.x5,.x6,.x28] : List Reg) := fun h => by
      simp at h; rcases h with rfl | rfl | rfl <;> exact hq (by decide)
    have h3 : q ∉ ([.x1,.x5,.x7,.x28] : List Reg) := fun h => by
      simp at h; rcases h with rfl | rfl | rfl | rfl <;> exact hq (by decide)
    have h4 : q ∉ cl := fun h => hq (List.mem_append_left _ h)
    exact (rt q h1).trans ((ru4 q h2).trans ((ru3 q h3).trans ((ru2 q h2).trans (ru1 q h4))))
  have fr (q : Word) (hq : q.toNat < 0x19000 ∨ 0x19ce0 ≤ q.toNat) : t.getMem q = s.getMem q :=
    (mu4 q (by simp; omega)).trans (mu2 q (by simp; omega))
  have ready := r.toReady.preserve h (regs _ (by decide)) (fun q hq => fr q (by omega))
  refine ⟨t, (((s1.trans s2).trans s3).trans s4).trans s5, ?_⟩
  rw [Loop.Head, if_neg (by decide)]
  refine ⟨rfl, ready.inp, ready.heap, ready.cache, ready.empty, ?_,
    ⟨fun i hi => (fr _ ?_).trans (r.suffixAt.1 i hi), (fr _ (by decide)).trans r.suffixAt.2⟩,
    ?_, ready.stack, rfl, rfl, (regs _ (by decide)).trans r.base,
    (regs _ (by decide)).trans r.x23, (regs _ (by decide)).trans r.x24,
    (regs _ (by decide)).trans r.x25, (regs _ (by decide)).trans r.x26⟩
  · intro lf hlf
    unfold Loop.target
    rw [topSib_val top hlf]
    split
    · exact (mu4 _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (arrR lf (by omega))
    · rw [show 0x19000+8*lf = 0x19800+8*(lf-256) by omega]
      exact arrL (lf-256) (by omega)
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold StrideRun.Holds
    rw [regs .x8 (by decide), regs .x9 (by decide), regs .x18 (by decide), regs .x19 (by decide)]
    exact r.salt
end ShrincsGolfCandidate.S2769.Machine.Survive.Strip
