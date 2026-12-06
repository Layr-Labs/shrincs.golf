import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunInitLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase stackRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder (stepAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

private def headInit (l : Fin 4) : SymState :=
  { SymState.init with regs := { RegFile.init with
    r5 := .c (word l.val), r8 := .c 0xffffffff#64, r9 := .c 0xfff7c8#64,
    r12 := .c 0x3000#64 } }

private def chooseInit (l : Fin 4) : SymState :=
  { SymState.init with regs := { RegFile.init with
    r5 := .c (word l.val), r17 := .c (word (l.val + 1)),
    r13 := .c 1#64, r14 := .c 2#64, r15 := .c 3#64 } }

private def nextInit (l : Fin 4) : SymState :=
  { SymState.init with regs := { RegFile.init with
    r11 := .c 4#64, r17 := .c (word (l.val + 1)) } }

private def nextPC (l : Fin 4) : Word :=
  if l.val = 3 then 0x26b0#64 else 0x2620#64

shrincs_block head0 := pathRun {} signImage 0x2648#64 11 0x2620#64 (headInit 0)
shrincs_block head1 := pathRun {} signImage 0x2648#64 11 0x2620#64 (headInit 1)
shrincs_block head2 := pathRun {} signImage 0x2648#64 11 0x2620#64 (headInit 2)
shrincs_block head3 := pathRun {} signImage 0x2648#64 11 0x2620#64 (headInit 3)

private def headResult (l : Fin 4) : Result := ![head0.res, head1.res, head2.res, head3.res] l
private theorem head_cert (l : Fin 4) :
    pathRun {} signImage 0x2648#64 11 0x2620#64 (headInit l) = some (headResult l) := by
  fin_cases l
  · exact head0
  · exact head1
  · exact head2
  · exact head3

shrincs_block choose0 := pathRun {} signImage 0x26a0#64 28 0x264c#64 (chooseInit 0)
shrincs_block choose1 := pathRun {} signImage 0x26a0#64 28 0x264c#64 (chooseInit 1)
shrincs_block choose2 := pathRun {} signImage 0x26a0#64 28 0x264c#64 (chooseInit 2)
shrincs_block choose3 := pathRun {} signImage 0x26a0#64 28 0x264c#64 (chooseInit 3)

private def chooseResult (l : Fin 4) : Result := ![choose0.res, choose1.res, choose2.res, choose3.res] l
private theorem choose_cert (l : Fin 4) :
    pathRun {} signImage 0x26a0#64 28 0x264c#64 (chooseInit l) = some (chooseResult l) := by
  fin_cases l
  · exact choose0
  · exact choose1
  · exact choose2
  · exact choose3

shrincs_block next0 := pathRun {} signImage (nextPC 0) 5 0x26a0#64 (nextInit 0)
shrincs_block next1 := pathRun {} signImage (nextPC 1) 5 0x26a0#64 (nextInit 1)
shrincs_block next2 := pathRun {} signImage (nextPC 2) 5 0x26a0#64 (nextInit 2)
shrincs_block next3 := pathRun {} signImage (nextPC 3) 5 0x26a0#64 (nextInit 3)

private def nextResult (l : Fin 4) : Result := ![next0.res, next1.res, next2.res, next3.res] l
private theorem next_cert (l : Fin 4) :
    pathRun {} signImage (nextPC l) 5 0x26a0#64 (nextInit l) = some (nextResult l) := by
  fin_cases l
  · exact next0
  · exact next1
  · exact next2
  · exact next3

shrincs_block zeroChoose := pathRun {} signImage 0x26a0#64 3 0x2680#64 SymState.init

structure Cursor (s : MachineState) (l : Fin 4) (bar rank : Nat) : Prop where
  pc : s.pc = 0x2620#64
  index : s.getReg .x5 = word l.val
  barReg : s.getReg .x16 = word bar
  rankReg : s.getReg .x10 = word rank
  count : s.getReg .x11 = 4#64
  ctrBase : s.getReg .x12 = 0x3000#64
  mask : s.getReg .x8 = 0xffffffff#64
  table : s.getReg .x9 = 0xfff7c8#64

private theorem zeroExtend_word (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem mask_word (n : Nat) (hn : n < 2 ^ 32) :
    word n &&& 0xffffffff#64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]
  change n &&& (2^32 - 1) = n
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

open private data_step from ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder in
private theorem roundHead (s : MachineState) (l : Fin 4) (p : Parts) (bar rank : Nat)
    (hc : Cursor s l bar rank) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hctr : p.ctr l < 2 ^ 32) (hbar : bar + p.ctr l / step l < 269) :
    let u := (headResult l).toState s
    let n := bar + p.ctr l / step l
    Steps signImage s 10 13 u ∧ u.pc = 0x2648#64 ∧
      u.getReg .x16 = word n ∧ u.getReg .x7 = word n ∧
      u.getReg .x17 = word (l.val + 1) ∧ u.getReg .x5 = word l.val ∧
      u.getReg .x10 = word rank ∧ u.getReg .x11 = 4#64 ∧
      u.getReg .x12 = 0x3000#64 ∧ u.getReg .x8 = 0xffffffff#64 ∧
      u.getReg .x9 = 0xfff7c8#64 ∧ u.mem = s.mem ∧
      RegsPreserved [.x6, .x7, .x16, .x17] s u := by
  dsimp only
  have he : (headInit l).toState s 0x2620#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hc.pc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hc.index.symm | exact hc.mask.symm |
      exact hc.table.symm | exact hc.ctrBase.symm
  have hs := (pathRun_sound {} signImage 0x2648#64 s 11 0x2620#64 _ _
    (head_cert l) (by fin_cases l <;> simp [headResult, head0.res, head1.res, head2.res, head3.res])).1
  rw [he] at hs
  have ha : ((headResult l).toState s).getReg .x16 =
      rv64_divu ((s.getWord32 (WireSlots.counterAddr l)).zeroExtend 64) (s.getMem (stepAddr l)) +
        s.getReg .x16 := by fin_cases l <;> rfl
  have hb : ((headResult l).toState s).getReg .x7 =
      ((headResult l).toState s).getReg .x16 &&& 0xffffffff#64 := by fin_cases l <;> rfl
  rw [hw.counters l, zeroExtend_word _ hctr, data_step s hr l, hc.barReg,
    rv64_divu_ofNat _ _ (by omega) (step_pos l) (by fin_cases l <;> decide),
    bv_ofNat_add, Nat.add_comm] at ha
  rw [ha, mask_word _ (by omega)] at hb
  refine ⟨?_, ?_, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (fin_cases l <;> first | exact hs | rfl | exact hc.rankReg | exact hc.count)
    | (intro r hr
       fin_cases l <;> cases r <;> simp at hr
       all_goals first | rfl | exact hc.index.symm | exact hc.mask.symm |
         exact hc.table.symm | exact hc.ctrBase.symm)

private theorem chooseBranch (s : MachineState) (hp : s.pc = 0x2648#64)
    (l : Fin 4) (n : Nat) (hl : s.getReg .x5 = word l.val)
    (hn : s.getReg .x7 = word n) (hb : n < 269) :
    Steps signImage s 1 1 (s.setPC (if n ≤ l.val then 0x2680#64 else 0x264c#64)) := by
  have hf : fetch signImage s = some (.base (.BGEU .x5 .x7 56#13)) :=
    (CodeAt.fetch_at codeAt_sign_block_2620 10 _ rfl s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.BGEU .x5 .x7 56#13)) =
    some (.branch .geu .x5 .x7 56#64) from rfl)]
  have he : CmpOp.eval .geu (word l.val) (word n) = decide (n ≤ l.val) := by
    change (!decide ((word l.val).toNat < (word n).toNat)) = _
    rw [bv_ofNat_toNat_of_lt (by have := l.isLt; omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : n ≤ l.val <;> simp [h, show l.val < n ↔ ¬ n ≤ l.val by omega]
  simp [Micro.exec, hl, hn, hp, he]

private def product (n : Nat) (l : Fin 4) : Nat :=
  ![n, (n - 1) * n, (n - 2) * ((n - 1) * n),
    (n - 3) * ((n - 2) * ((n - 1) * n))] l

private def divisor (l : Fin 4) : Nat := ![1, 2, 6, 24] l

private theorem product_bound (n : Nat) (hn : n < 269) (l : Fin 4) :
    product n l < 2 ^ 64 := by
  have h0 : n ≤ 268 := by omega
  have h1 : (n - 1) * n ≤ 268 * 268 := Nat.mul_le_mul (by omega) h0
  have h2 : (n - 2) * ((n - 1) * n) ≤ 268 * (268 * 268) := Nat.mul_le_mul (by omega) h1
  have h3 : (n - 3) * ((n - 2) * ((n - 1) * n)) ≤ 268 * (268 * (268 * 268)) :=
    Nat.mul_le_mul (by omega) h2
  fin_cases l
  · change n < 2 ^ 64; omega
  · change (n - 1) * n < 2 ^ 64; omega
  · change (n - 2) * ((n - 1) * n) < 2 ^ 64; omega
  · change (n - 3) * ((n - 2) * ((n - 1) * n)) < 2 ^ 64; omega

private theorem product_choose (n : Nat) (l : Fin 4) :
    product n l / divisor l = n.choose (l.val + 1) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  fin_cases l <;> congr 1 <;> simp [product, Nat.descFactorial]

private theorem positiveChoose (s : MachineState) (l : Fin 4) (n : Nat)
    (hp : s.pc = 0x264c#64) (hl : s.getReg .x5 = word l.val)
    (ha : s.getReg .x17 = word (l.val + 1)) (hn : s.getReg .x7 = word n)
    (h13 : s.getReg .x13 = 1#64) (h14 : s.getReg .x14 = 2#64) (h15 : s.getReg .x15 = 3#64)
    (hpos : l.val < n) (hb : n < 269) :
    let r := chooseResult l
    let u := r.toState s
    Steps signImage s r.steps r.cycles u ∧ r.cycles ≤ 40 ∧
      u.pc = 0x26a0#64 ∧ u.getReg .x5 = word (n.choose (l.val + 1)) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s u ∧ u.mem = s.mem := by
  dsimp only
  have hin : (chooseInit l).toState s 0x264c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first
      | rfl
      | exact hl.symm
      | exact ha.symm
      | exact h13.symm
      | exact h14.symm
      | exact h15.symm
  have hs := (pathRun_sound {} signImage 0x26a0#64 s 28 0x264c#64 _ _
    (choose_cert l) (by fin_cases l <;> simp [chooseResult, choose0.res, choose1.res, choose2.res, choose3.res])).1
  rw [hin] at hs
  have hm (k : Nat) (hk : k ≤ l.val) : word n - word k = word (n - k) :=
    bv_ofNat_sub (by omega) (by omega)
  have hv : ((chooseResult l).toState s).getReg .x5 =
      rv64_divu (word (product n l)) (word (divisor l)) := by
    fin_cases l
    · change rv64_divu (s.getReg .x7) 1#64 = _
      rw [hn]; rfl
    · change rv64_divu ((s.getReg .x7 + (-1#64)) * s.getReg .x7) 2#64 = _
      have h := hm 1 (by decide)
      rw [hn, ← BitVec.sub_eq_add_neg, h, ← BitVec.ofNat_mul]
      rfl
    · change rv64_divu ((s.getReg .x7 + (-2#64)) * ((s.getReg .x7 + (-1#64)) * s.getReg .x7)) 6#64 = _
      simp only [hn, ← BitVec.sub_eq_add_neg, hm 1 (by decide), hm 2 (by decide), ← BitVec.ofNat_mul]
      rfl
    · change rv64_divu ((s.getReg .x7 + (-3#64)) *
          ((s.getReg .x7 + (-2#64)) * ((s.getReg .x7 + (-1#64)) * s.getReg .x7))) 24#64 = _
      simp only [hn, ← BitVec.sub_eq_add_neg, hm 1 (by decide), hm 2 (by decide),
        hm 3 (by decide), ← BitVec.ofNat_mul]
      rfl
  rw [hv, rv64_divu_ofNat _ _ (product_bound n hb l)
      (by fin_cases l <;> decide) (by fin_cases l <;> decide), product_choose]
  refine ⟨hs, ?_, ?_, rfl, ?_, ?_⟩
  · fin_cases l <;> decide
  · fin_cases l <;> rfl
  · intro r hr
    fin_cases l <;> cases r <;> simp at hr <;>
      first | rfl | exact ha.symm | exact h13.symm | exact h14.symm | exact h15.symm
  · fin_cases l <;> rfl

private abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29]

private theorem round (s : MachineState) (p : Parts) (l : Fin 4) (bar rank : Nat)
    (hc : Cursor s l bar rank) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hctr : p.ctr l < 2 ^ 32) (hbar : bar + p.ctr l / step l < 269)
    (h13 : s.getReg .x13 = 1#64) (h14 : s.getReg .x14 = 2#64) (h15 : s.getReg .x15 = 3#64) :
    let n := bar + p.ctr l / step l
    ∃ t k c, Steps signImage s k c t ∧ c ≤ 58 ∧ t.pc = nextPC l ∧
      t.getReg .x5 = word (l.val + 1) ∧ t.getReg .x16 = word (n + 1) ∧
      t.getReg .x10 = word (rank + n.choose (l.val + 1)) ∧
      RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  let n := bar + p.ctr l / step l
  let u := (headResult l).toState s
  obtain ⟨hs, hp, hn, hb, hl, hi, hRank, hCount, hCtr, hMask, hTable, hMem, hRegs⟩ :=
    roundHead s l p bar rank hc hr hw hctr hbar
  let v := u.setPC (if n ≤ l.val then 0x2680#64 else 0x264c#64)
  have hsv : Steps signImage s 11 14 v := hs.trans (chooseBranch u hp l n hi hb hbar)
  have h_choose : ∃ w k c, Steps signImage v k c w ∧ c ≤ 40 ∧
      w.pc = 0x26a0#64 ∧ w.getReg .x5 = word (n.choose (l.val + 1)) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] u w ∧ w.mem = u.mem := by
    by_cases h : n ≤ l.val
    · have hpc : v.pc = 0x2680#64 := if_pos h
      have hh := (pathRun_sound {} signImage 0x26a0#64 v 3 0x2680#64 _ _
        zeroChoose (by simp [zeroChoose.res])).1
      rw [← hpc, SymState.init_toState] at hh
      refine ⟨zeroChoose.res.toState v, _, _, hh, by decide, rfl, ?_, ?_, rfl⟩
      · change 0#64 = word (n.choose (l.val + 1))
        rw [Nat.choose_eq_zero_of_lt (by omega)]
      · have hreg := Base.SymState.regsPreserved
          (st := zeroChoose.res.st) (clob := [.x5]) rfl v 0x26a0#64
        intro r hr
        exact (hreg r (fun hm => hr (by simpa using Or.inl (List.mem_singleton.mp hm)))).trans MachineState.getReg_setPC
    · have hpc : v.pc = 0x264c#64 := if_neg h
      have hv13 : v.getReg .x13 = 1#64 := (hRegs .x13 (by decide)).trans h13
      have hv14 : v.getReg .x14 = 2#64 := (hRegs .x14 (by decide)).trans h14
      have hv15 : v.getReg .x15 = 3#64 := (hRegs .x15 (by decide)).trans h15
      obtain ⟨hw, hcost, hpc', hval, hregs, hmem⟩ :=
        positiveChoose v l n hpc hi hl hb hv13 hv14 hv15 (by omega) hbar
      exact ⟨_, _, _, hw, hcost, hpc', hval,
        fun r hr => (hregs r hr).trans MachineState.getReg_setPC, hmem⟩
  obtain ⟨w, k, c, hw, hcost, hpc, hval, hregs, hmem⟩ := h_choose
  have hnIn : (nextInit l).toState w 0x26a0#64 = w := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first
      | rfl
      | exact ((hregs .x11 (by decide)).trans hCount).symm
      | exact ((hregs .x17 (by decide)).trans hl).symm
  have hnext := (pathRun_sound {} signImage (nextPC l) w 5 0x26a0#64 _ _
    (next_cert l) (by fin_cases l <;> simp [nextResult, next0.res, next1.res, next2.res, next3.res])).1
  rw [hnIn] at hnext
  let t := (nextResult l).toState w
  have hstep : Steps signImage w 4 4 t := by fin_cases l <;> exact hnext
  have htRank : t.getReg .x10 = w.getReg .x5 + w.getReg .x10 := by fin_cases l <;> rfl
  have htBar : t.getReg .x16 = w.getReg .x16 + 1#64 := by fin_cases l <;> rfl
  refine ⟨t, _, _, (hsv.trans hw).trans hstep, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · rw [htBar, hregs _ (by decide), hn]
    exact bv_ofNat_add n 1
  · rw [htRank, hval, hregs _ (by decide), hRank, bv_ofNat_add, Nat.add_comm]
  · intro r hr
    have hu := hRegs r (by
      intro hh
      apply hr
      simp only [clobbers, List.mem_cons, List.mem_singleton] at hh ⊢
      tauto)
    have hv := hregs r (by
      intro hh
      apply hr
      simp only [clobbers, List.mem_cons, List.mem_singleton] at hh ⊢
      tauto)
    refine Eq.trans ?_ (hv.trans hu)
    fin_cases l <;> cases r <;> simp [clobbers] at hr
    all_goals first
      | rfl
      | exact ((hregs .x11 (by decide)).trans hCount).symm
  · exact (show t.mem = w.mem by fin_cases l <;> rfl).trans (hmem.trans hMem)

private def storeInit : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c limbsBase) }

shrincs_block storeRank := pathRun {} signImage 0x26c4#64 6 0x26b0#64 storeInit

private def limbs (rank : Nat) : List (BitVec 32) :=
  BitVec.ofNat 32 rank :: List.replicate 43 0#32

private theorem zero_value (n : Nat) : value (List.replicate n 0#32) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private theorem limbs_value (rank : Nat) (hr : rank < 2 ^ 32) : value (limbs rank) = rank := by
  simp only [limbs, value, zero_value, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]

abbrev Bounded (p : Parts) : Prop :=
  p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq

def simplex (p : Parts) (h : Bounded p) : Simplex4 :=
  ⟨p.ctr 0 / step 0, p.ctr 1 / step 1, p.ctr 2 / step 2, p.ctr 3 / step 3, h⟩

theorem counter_bound (p : Parts) (h : Bounded p) (l : Fin 4) : p.ctr l < 2 ^ 32 := by
  change _ ≤ 265 at h
  change p.ctr 0 / 26570 + p.ctr 1 / 25965 + p.ctr 2 / 21556 + p.ctr 3 / 20597 ≤ 265 at h
  fin_cases l
  · change p.ctr 0 < 2 ^ 32; omega
  · change p.ctr 1 < 2 ^ 32; omega
  · change p.ctr 2 < 2 ^ 32; omega
  · change p.ctr 3 < 2 ^ 32; omega

private theorem cursor_of_round (s t : MachineState) (l : Fin 4) (bar rank : Nat) {bar' rank' : Nat}
    (hc : Cursor s l bar rank) (h : l.val + 1 < 4)
    (hp : t.pc = nextPC l) (hi : t.getReg .x5 = word (l.val + 1))
    (hb : t.getReg .x16 = word bar') (hv : t.getReg .x10 = word rank')
    (hr : RegsPreserved clobbers s t) :
    Cursor t ⟨l.val + 1, h⟩ bar' rank' := by
  refine ⟨?_, hi, hb, hv, (hr .x11 (by decide)).trans hc.count,
    (hr .x12 (by decide)).trans hc.ctrBase, (hr .x8 (by decide)).trans hc.mask,
    (hr .x9 (by decide)).trans hc.table⟩
  simpa only [nextPC, if_neg (show l.val ≠ 3 by omega)] using hp

open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory (word32_same word32_other) in
/-- Build the simplex rank and store it as limb zero, ready for the four remainders. -/
theorem run (s : MachineState) (p : Parts) (h : Bounded p)
    (hpc : s.pc = sign_pc_pack_signature) (hsp : s.getReg .x2 = SignStart.stack)
    (hr : RodataAt signImage s) (hw : WireSlots.At s p) :
    ∃ t k c xs, Steps signImage s k c t ∧ c ≤ 959 ∧
      SignPackRunRemainder.LoopArgs t 3 ∧ LimbsAt t 0xfff4d0 xs ∧ xs.length = 44 ∧
      value xs = (rankSimplex4 (simplex p h)).val ∧
      t.getReg .x19 = -1#64 ∧ t.getMem 0xfff5d8#64 = s.getReg .x1 ∧
      MemEqOutside stackRange s t := by
  let u := SignPackRunEntry.initBlock.res.toState s
  obtain ⟨hs, hp, hspu, h0, hb, hv, hc, hcb, hm, ht, hret, hf⟩ :=
    SignPackRunEntry.enter s hpc hsp
  have hr' : RodataAt signImage u := by
    intro i hi
    rw [← hr i hi, dataBase_sign]
    exact hf.getByte (by simp [stackRange]) _ (by
      intro r hrr
      simp only [stackRange, List.mem_singleton] at hrr
      subst r
      right
      change i < 2264 at hi
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega)
  have hw' : WireSlots.At u p := hw.of_frame hf (by simp [stackRange])
  have cur0 : Cursor u 0 0 0 := ⟨hp, h0, hb, hv, hc, hcb, hm, ht⟩
  let q := simplex p h
  let b₁ := q.q0 + q.q1 + 1
  let b₂ := b₁ + q.q2 + 1
  let b₃ := b₂ + q.q3 + 1
  have hlim : q.q0 + q.q1 + q.q2 + q.q3 ≤ 265 := h
  obtain ⟨u₁, n₁, c₁, h₁, hc₁, hp₁, hi₁, hb₁, hv₁, hg₁, he₁⟩ :=
    round u p 0 0 0 cur0 hr' hw' (counter_bound p h 0) (by change 0 + q.q0 < 269; omega) rfl rfl rfl
  have cur1 : Cursor u₁ 1 (q.q0 + 1) q.q0 := by
    apply cursor_of_round u u₁ 0 0 0 cur0 (by decide) hp₁ hi₁
    · change u₁.getReg .x16 = word (p.ctr 0 / step 0 + 1)
      simpa only [Nat.zero_add] using hb₁
    · change u₁.getReg .x10 = word (p.ctr 0 / step 0)
      simpa only [Fin.val_zero, Nat.zero_add, Nat.choose_one_right] using hv₁
    · exact hg₁
  have keepR (v : MachineState) (he : v.mem = u.mem) : RodataAt signImage v :=
    hr'.of_getMem_eq (fun _ => by simp only [MachineState.getMem, he])
  have keepW (v : MachineState) (he : v.mem = u.mem) : WireSlots.At v p :=
    hw'.of_mem (fun _ _ _ => by simp only [MachineState.getMem, he])
  obtain ⟨u₂, n₂, c₂, h₂, hc₂, hp₂, hi₂, hb₂, hv₂, hg₂, he₂⟩ :=
    round u₁ p 1 (q.q0 + 1) q.q0 cur1 (keepR _ he₁) (keepW _ he₁) (counter_bound p h 1)
      (by change q.q0 + 1 + q.q1 < 269; omega)
      (hg₁ _ (by decide)) (hg₁ _ (by decide)) (hg₁ _ (by decide))
  have eb₁ : q.q0 + 1 + p.ctr 1 / step 1 = b₁ := by change q.q0 + 1 + q.q1 = b₁; dsimp [b₁]; omega
  rw [eb₁] at hb₂ hv₂
  have cur2 : Cursor u₂ 2 (b₁ + 1) (q.q0 + b₁.choose 2) :=
    cursor_of_round u₁ u₂ 1 _ _ cur1 (by decide) hp₂ hi₂ hb₂ hv₂ hg₂
  have he₂' := he₂.trans he₁
  have hg₂' : RegsPreserved clobbers u u₂ :=
    hg₁.trans hg₂ (fun _ h => h) (fun _ h => h)
  obtain ⟨u₃, n₃, c₃, h₃, hc₃, hp₃, hi₃, hb₃, hv₃, hg₃, he₃⟩ :=
    round u₂ p 2 (b₁ + 1) (q.q0 + b₁.choose 2) cur2 (keepR _ he₂') (keepW _ he₂')
      (counter_bound p h 2) (by change b₁ + 1 + q.q2 < 269; dsimp [b₁]; omega)
      (hg₂' _ (by decide)) (hg₂' _ (by decide)) (hg₂' _ (by decide))
  have eb₂ : b₁ + 1 + p.ctr 2 / step 2 = b₂ := by change b₁ + 1 + q.q2 = b₂; dsimp [b₂]; omega
  rw [eb₂] at hb₃ hv₃
  have cur3 : Cursor u₃ 3 (b₂ + 1) (q.q0 + b₁.choose 2 + b₂.choose 3) :=
    cursor_of_round u₂ u₃ 2 _ _ cur2 (by decide) hp₃ hi₃ hb₃ hv₃ hg₃
  have he₃' := he₃.trans he₂'
  have hg₃' : RegsPreserved clobbers u u₃ :=
    hg₂'.trans hg₃ (fun _ h => h) (fun _ h => h)
  obtain ⟨v, n₄, c₄, h₄, hc₄, hp₄, _, _, hv₄, hg₄, he₄⟩ :=
    round u₃ p 3 (b₂ + 1) (q.q0 + b₁.choose 2 + b₂.choose 3) cur3
      (keepR _ he₃') (keepW _ he₃') (counter_bound p h 3)
      (by change b₂ + 1 + q.q3 < 269; dsimp [b₂, b₁]; omega)
      (hg₃' _ (by decide)) (hg₃' _ (by decide)) (hg₃' _ (by decide))
  have eb₃ : b₂ + 1 + p.ctr 3 / step 3 = b₃ := by change b₂ + 1 + q.q3 = b₃; dsimp [b₃]; omega
  rw [eb₃] at hv₄
  let rank := (rankSimplex4 q).val
  have hRank : v.getReg .x10 = word rank := hv₄
  have hsmall : rank < 2 ^ 32 := (rankSimplex4 q).isLt.trans (by decide)
  have hg₄' : RegsPreserved clobbers u v :=
    hg₃'.trans hg₄ (fun _ h => h) (fun _ h => h)
  have he₄' := he₄.trans he₃'
  have hstack : v.getReg .x2 = limbsBase := (hg₄' _ (by decide)).trans hspu
  have hin : storeInit.toState v 0x26b0#64 = v := by
    refine MachineState.ext' ?_ rfl rfl hp₄.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hstack.symm
  let t := storeRank.res.toState v
  have hstore : Steps signImage v 5 5 t := by
    have hh := (pathRun_sound {} signImage 0x26c4#64 v 6 0x26b0#64 _ _
      storeRank (by simp [storeRank.res])).1
    rwa [hin] at hh
  have htMem : t.mem = (v.setWord32 limbsBase ((v.getReg .x10).truncate 32)).mem := by
    funext a
    change (if a = limbsBase then replaceWord32 (v.getMem limbsBase) 0
      ((v.getReg .x10).truncate 32) else v.getMem a) = _
    have hs : (v.setWord32 limbsBase ((v.getReg .x10).truncate 32)).mem a =
        if a == limbsBase then replaceWord32 (v.getMem limbsBase) 0
          ((v.getReg .x10).truncate 32) else v.mem a := rfl
    simpa only [hs, beq_iff_eq, MachineState.getMem]
  have hframe (a : Word) (ha : a ≠ limbsBase) : t.getMem a = u.getMem a := by
    change t.mem a = u.mem a
    rw [htMem]
    change (if a == limbsBase then _ else v.mem a) = u.mem a
    simp only [beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte, he₄']
  have hval : (v.getReg .x10).truncate 32 = BitVec.ofNat 32 rank := by
    rw [hRank]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall,
      Nat.mod_eq_of_lt (by omega : rank < 2 ^ 64)]
  have hcost := SignPackRunEntry.init_cost.2
  refine ⟨t, _, _, limbs rank, ((((hs.trans h₁).trans h₂).trans h₃).trans h₄).trans hstore,
    by omega, ⟨rfl, rfl, (hg₄' _ (by decide)).trans hm, (hg₄' _ (by decide)).trans ht, rfl, rfl⟩,
    ?_, rfl, limbs_value rank hsmall, rfl, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (word32_same v t limbsBase _ htMem).trans hval
    · change t.getWord32 (SignPackRunInitLimbs.address i) = _
      rw [word32_other v t limbsBase _ htMem _ (by fin_cases i <;> decide)
        (by decide) (by fin_cases i <;> decide)]
      have hi : v.getWord32 (SignPackRunInitLimbs.address i) = 0#32 := by
        simpa only [MachineState.getWord32, MachineState.getMem, he₄'] using
          SignPackRunInitLimbs.high_limbs_zero s i
      rw [hi]
      change 0#32 = (limbs rank)[i.val + 1]'(by change i.val + 1 < 44; have hI : i.val < 43 := i.isLt; omega)
      simp only [limbs, List.getElem_cons_succ, List.getElem_replicate]
  · exact (hframe _ (by decide)).trans hret
  · apply hf.trans
    intro a ha
    apply hframe
    intro e
    subst a
    exact (by decide : ¬ (limbsBase.toNat < 0xfff4d0 ∨ 0xfff5e0 ≤ limbsBase.toNat))
      (ha (0xfff4d0, 0xfff5e0) (by simp [stackRange]))

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRank
