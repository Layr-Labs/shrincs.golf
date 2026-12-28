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
def right := args ++ [0x00019337,0x0001a3b7,0x80038393,0x06053283,0x06853e03] ++ reduction
def left := args ++ [0x0001a337,0x80030313,0x0001a3b7,0xce038393,0x04053283,0x04853e03] ++ reduction
def enter : List (BitVec 32) := [
  0x02c68a37,0x03da0a13,0x00000a93,0x00010bb7,0x00010c37,0x040c0c13,
  0x00018cb7,0x100c8c93,0x00019d37,0x0540006f]
shrincs_block rightBlock := symRun {} right 0x1000#64 17
shrincs_block leftBlock := symRun {} left 0x1000#64 18
shrincs_block enterBlock := symRun {} enter 0x1000#64 10
abbrev cl := [Reg.x5,.x6,.x7,.x10,.x12,.x13,.x14,.x28]
theorem root {v : VT} {tr : Tr} {i : Nat} (h : Fit tr v) (atV : VTAt s 0x20000 v i) :
    InMerkle v.val ∧ NodeAt s (0x20000+w (32*i)) v.val := by
  cases v <;> cases tr <;> simp only [Fit] at h <;> first | contradiction | exact ⟨h.1,atV.1⟩
theorem right_run (hc : CodeAt im pc right) (hp : s.pc = pc)
    {nd : Node} (h : InMerkle nd) (input : NodeAt s 0x20060 nd) :
    ∃ t, Steps im s 17 29 t ∧ t.pc = pc+68 ∧ t.getReg .x6 = 0x19000 ∧
      t.getReg .x7 = 0x19800 ∧ t.getReg .x5 = w (authTopStrip nd).2 ∧
      RegsPreserved cl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_reloc rightBlock rfl hc s hp trivial,bv_reloc_pc0 pc 68,rfl,rfl,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [← reduce nd h,← input.1,← input.2.1]
  rfl
theorem left_run (hc : CodeAt im pc left) (hp : s.pc = pc)
    {nd : Node} (h : InMerkle nd) (input : NodeAt s 0x20040 nd) :
    ∃ t, Steps im s 18 30 t ∧ t.pc = pc+72 ∧ t.getReg .x6 = 0x19800 ∧
      t.getReg .x7 = 0x19ce0 ∧ t.getReg .x5 = w (authTopStrip nd).2 ∧
      RegsPreserved cl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_reloc leftBlock rfl hc s hp trivial,bv_reloc_pc0 pc 72,rfl,rfl,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [← reduce nd h,← input.1,← input.2.1]
  rfl
variable {top : Scheme.Top} {p : Parts} {sk : SecretKey} {msg : Message} {x : BitVec 256}
def table := right ++ (fillCode ++ (left ++ fillCode))
def code := table ++ enter
section SignVmGuest
open SignVmSafe
theorem fill_turn_safe (hc : CodeAt im pc fillCode) (s : MachineState) (hp : s.pc = pc)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (hl : a+8 ≤ z)
    (ha_safe : a < VM_LO ∨ VM_HI ≤ a)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if a+8 = z then pc + 12 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (a+8) ∧ RegsPreserved [.x6] s t ∧
      t.getMem (BitVec.ofNat 64 a) = s.getReg .x5 ∧
      ∀ p, p ≠ BitVec.ofNat 64 a → t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hv : safeAccessValid (s.getReg .x6) 8 = true := by
    rw [start]; exact safeAccessValid_of_align8 ha (by omega) ha_safe
  have e : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (a+8) := by rw [start]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_safe_reloc fillBlock (by decide) hc s hp ?_,?_,e,SymState.regsPreserved rfl s _,?_,?_⟩
  · simpa only [obligsSafe, fillBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero] using hv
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
theorem fill_run_safe (hc : CodeAt im pc fillCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (len : a+8*n = z)
    (hz_safe : z ≤ VM_LO ∨ VM_HI ≤ a)
    (s : MachineState) (hp : s.pc = pc)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s (3*n) (3*n) t ∧ t.pc = pc + 12 ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x6] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a+8*i)) = s.getReg .x5) ∧
      MemEqOutside [(a,z)] s t := by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have hm : MEMORY_BYTES = 2^24 := rfl
    obtain ⟨u,run,pu,ru,gu,zero,mem⟩ := fill_turn_safe hc s hp a z ha hz (by omega) (by omega) start stop
    have away : ∀ p : Word, p.toNat < a ∨ z ≤ p.toNat → u.getMem p = s.getMem p := by
      intro p h; apply mem; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega
    by_cases h : n = 0
    · subst n
      have e : a+8 = z := by omega
      rw [if_pos e] at pu
      refine ⟨u, run, pu, by rw [ru,e], gu, ?_, fun p h => away p (h _ (List.mem_cons_self ..))⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact zero
    rw [if_neg (by omega)] at pu
    obtain ⟨v,r,p,g,keep,cl,out⟩ := ih (by omega) (a+8) (by omega) (by omega) (by omega) u pu ru
      ((gu _ (by decide)).trans stop)
    rw [show 3*(n+1) = 3+3*n by omega]
    refine ⟨v,run.trans r,p,g,gu.trans keep (by decide) (by decide),?_,?_⟩
    · rintro (_|i) hi
      · rw [out]; · exact zero
        simp only [List.mem_singleton, forall_eq, Nat.mul_zero, Nat.add_zero]
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [show a+8*(i+1) = a+8+8*i by omega]
        exact (cl i (by omega)).trans (gu _ (by decide))
    · intro p h
      have he : p.toNat < a ∨ z ≤ p.toNat := h _ (List.mem_cons_self ..)
      rw [out, away _ he]; simp only [List.mem_singleton, forall_eq]; omega
theorem right_run_safe (hc : CodeAt im pc right) (hp : s.pc = pc)
    {nd : Node} (h : InMerkle nd) (input : NodeAt s 0x20060 nd) :
    ∃ t, SafeSteps im s 17 29 t ∧ t.pc = pc+68 ∧ t.getReg .x6 = 0x19000 ∧
      t.getReg .x7 = 0x19800 ∧ t.getReg .x5 = w (authTopStrip nd).2 ∧
      RegsPreserved cl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_safe_reloc rightBlock rfl hc s hp
    (by simp only [obligsSafe, rightBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide),
    bv_reloc_pc0 pc 68,rfl,rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [← reduce nd h,← input.1,← input.2.1]; rfl
theorem left_run_safe (hc : CodeAt im pc left) (hp : s.pc = pc)
    {nd : Node} (h : InMerkle nd) (input : NodeAt s 0x20040 nd) :
    ∃ t, SafeSteps im s 18 30 t ∧ t.pc = pc+72 ∧ t.getReg .x6 = 0x19800 ∧
      t.getReg .x7 = 0x19ce0 ∧ t.getReg .x5 = w (authTopStrip nd).2 ∧
      RegsPreserved cl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_safe_reloc leftBlock rfl hc s hp
    (by simp only [obligsSafe, leftBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide),
    bv_reloc_pc0 pc 72,rfl,rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [← reduce nd h,← input.1,← input.2.1]; rfl
theorem table_run_safe (hc : CodeAt im pc table) (hp : s.pc = pc)
    (heap : PairAt s 0x20000 (htShape 3) top.pair) :
    ∃ t, SafeSteps im s 1271 1295 t ∧ t.pc = pc+164 ∧ RegsPreserved cl s t ∧
      MemEqOutside [(0x19000,0x19ce0)] s t ∧
      ∀ lf < 412, t.getMem (w (0x19000+8*lf)) = w (Loop.target top lf) := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨f,c⟩ := Fold91.split_code b
  obtain ⟨d,g⟩ := Fold91.split_code c
  obtain ⟨r,m⟩ := root heap.fit.2 heap.right
  obtain ⟨l,n⟩ := root heap.fit.1 heap.left
  obtain ⟨u,su,pos,lo,hi,valR,ru,mu⟩ := right_run_safe a hp r m
  obtain ⟨v,uv,pv,_,rv,arrR,mv⟩ := fill_run_safe f 256 (by decide)
    0x19000 0x19800 (by decide) (by decide) rfl (Or.inl (by decide)) u pos lo hi
  have node : NodeAt v 0x20040 top.pair.1.val :=
    ⟨(mv _ (by decide)).trans ((mu _).trans n.1),(mv _ (by decide)).trans ((mu _).trans n.2.1),
      (mv _ (by decide)).trans ((mu _).trans n.2.2)⟩
  obtain ⟨y,vy,py,lo',hi',valL,ry,my⟩ := left_run_safe d pv l node
  obtain ⟨t,yt,pt,_,rt,arrL,mt⟩ := fill_run_safe g 156 (by decide)
    0x19800 0x19ce0 (by decide) (by decide) rfl (Or.inl (by decide)) y py lo' hi'
  have r1 : RegsPreserved cl s v := ru.trans rv (by decide) (by decide)
  have r2 : RegsPreserved cl v t := ry.trans rt (by decide) (by decide)
  refine ⟨_,((su.trans uv).trans vy).trans yt,?_,r1.trans r2 (by decide) (by decide),?_,?_⟩
  · rw [pt]; change pc+68+12+72+12 = pc+164; rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    rw [mt q (by simp; omega),my,mv q (by simp; omega),mu]
  · intro lf hlf
    unfold Loop.target
    rw [topSib_val top hlf]
    split
    · rw [mt _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; simp; omega),my]
      exact (arrR lf (by omega)).trans valR
    · rw [show 0x19000+8*lf = 0x19800+8*(lf-256) by omega]
      exact (arrL (lf-256) (by omega)).trans valL
theorem launch_safe (hc : CodeAt im pc enter) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 10 10 t ∧ t.pc = pc+120 ∧
      RegsPreserved [.x20,.x21,.x23,.x24,.x25,.x26] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = w M_FTS ∧ t.getReg .x21 = 0 ∧ t.getReg .x23 = 0x10000 ∧
      t.getReg .x24 = 0x10040 ∧ t.getReg .x25 = 0x18100 ∧ t.getReg .x26 = 0x19000 :=
  ⟨_,symRun_safe_reloc enterBlock rfl hc s hp trivial,bv_reloc_pc0 pc 120,
    SymState.regsPreserved rfl s _,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
shrincs_block enterVmBlock := symRun {} (enter.take 9) 0x1000#64 9
theorem launch_vm_safe (hc : CodeAt im pc (enter.take 9)) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 9 9 t ∧ t.pc = pc+36 ∧
      RegsPreserved [.x20,.x21,.x23,.x24,.x25,.x26] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x20 = w M_FTS ∧ t.getReg .x21 = 0 ∧ t.getReg .x23 = 0x10000 ∧
      t.getReg .x24 = 0x10040 ∧ t.getReg .x25 = 0x18100 ∧ t.getReg .x26 = 0x19000 :=
  ⟨_,symRun_safe_reloc enterVmBlock rfl hc s hp trivial,bv_reloc_pc0 pc 36,
    SymState.regsPreserved rfl s _,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SignVmGuest
end ShrincsGolfCandidate.S2769.Machine.Survive.Strip
