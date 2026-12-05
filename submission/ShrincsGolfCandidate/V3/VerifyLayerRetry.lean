import ShrincsGolfCandidate.V3.VerifyHtCore
import ShrincsGolfCandidate.V3.RetryMachine
import ShrincsGolfCandidate.V3.RetryTrace
import ShrincsGolfCandidate.V3.ShortVerify

namespace ShrincsGolfCandidate.V3.VerifyLayerRetry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Spec Requests Digits VerifyDigits VerifyHt RetryMachine

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def words (l : Fin 4) (tree : Nat) (cur : Node) (c : Nat) : Fin 8 → Word :=
  ![w0WotsDigest l.val (htLeafIdx tree l) c, htTreeAddr tree l, cur.1, cur.2, 0, 0, 0, 0]

def Packet (s : MachineState) (l : Fin 4) (tree : Nat) (cur : Node) (c : Nat) : Prop :=
  ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) = words l tree cur c i

structure Params (s : MachineState) (l : Fin 4) (tree : Nat) : Prop extends ChainRegs s l tree where
  lowCount : s.getReg .x21 = BitVec.ofNat 64 (htLLo l)
  highCount : s.getReg .x22 = BitVec.ofNat 64 (htLHi l)
  lowLimit : s.getReg .x23 = BitVec.ofNat 64 (htLimLo l)
  highLimit : s.getReg .x24 = BitVec.ofNat 64 (htLimHi l)
  sumLimit : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)

private theorem Params.copy {s t : MachineState} {l : Fin 4} {tree : Nat} (p : Params s l tree)
    (regs : ∀ r ∈ keepRegs, t.getReg r = s.getReg r)
    (memCnt : t.getMem 0x24e0 = s.getMem 0x24e0)
    (memOdd : t.getMem 0x24e8 = s.getMem 0x24e8) : Params t l tree := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memCnt.trans p.countMem, memOdd.trans p.maxOddMem, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact (regs _ (by decide)).trans p.src
    | exact (regs _ (by decide)).trans p.dst
    | exact (regs _ (by decide)).trans p.layerReg
    | exact (regs _ (by decide)).trans p.treeReg
    | exact (regs _ (by decide)).trans p.heightReg
    | exact (regs _ (by decide)).trans p.radix
    | exact (regs _ (by decide)).trans p.chainCount
    | exact (regs _ (by decide)).trans p.leafReg
    | exact (regs _ (by decide)).trans p.signature
    | exact (regs _ (by decide)).trans p.lowCount
    | exact (regs _ (by decide)).trans p.highCount
    | exact (regs _ (by decide)).trans p.lowLimit
    | exact (regs _ (by decide)).trans p.highLimit
    | exact (regs _ (by decide)).trans p.sumLimit

structure Head (start : MachineState) (l : Fin 4) (tree : Nat) (cur : Node)
    (c n : Nat) (s : MachineState) : Prop where
  call : Call .wots s n
  left : n < 9
  bound : c + n < 2 ^ 25
  params : Params s l tree
  packet : Packet s l tree cur c
  preserves : HtFrame start s

structure Accepted (start : MachineState) (l : Fin 4) (tree : Nat) (lo hi : Word) (s : MachineState) : Prop where
  pc : s.pc = 0x1c48
  regs : ChainRegs s l tree
  oddReg : s.getReg .x12 = BitVec.ofNat 64 (oddCount l lo hi)
  digits : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l lo hi j)
  passed : wotsAccept l lo hi = true
  preserves : HtFrame start s

private theorem nextHeader (l f c : Nat) (small : c + 1 < 2 ^ 25) :
    w0WotsDigest l f c + 16777216 = w0WotsDigest l f (c + 1) := by
  let base := 36 + 256 * (l % 16) + 4096 * (f % 4096)
  change BitVec.ofNat 64 (base + 16777216 * (c % 33554432)) + BitVec.ofNat 64 16777216 =
    BitVec.ofNat 64 (base + 16777216 * ((c + 1) % 33554432))
  have sc : c + 1 < 33554432 := small
  rw [ofNat64_add, Nat.mod_eq_of_lt sc, Nat.mod_eq_of_lt (by omega : c < 33554432)]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem inFrame (r : Reg) (hr : r ∈ keepRegs) : r ∈ Half.frameRegs := by
  have yes : ∀ r : Reg, r ∈ keepRegs → r ∈ Half.frameRegs := by decide
  exact yes r hr

private theorem trial (h : Hash) (start : MachineState) (l : Fin 4) (tree : Nat) (cur : Node)
    (i c n : Nat) (s : MachineState) (st : Head start l tree cur c n s) :
    let ans := h (reqWotsDigest l.val (htLeafIdx tree l) c (htTreeAddr tree l) cur)
    ∃ k cy t, k ≤ 260 ∧ cy ≤ 525 ∧ Trace Images.verifyImage (fun _ => h) i s k cy 1 1 t ∧
      (if wotsPass h tree l cur c then
          Accepted start l tree (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) t
       else if n = 0 then t.pc = 0x1edc ∧ HtFrame start t else Head start l tree cur (c + 1) (n - 1) t) := by
  intro ans
  let q := reqWotsDigest l.val (htLeafIdx tree l) c (htTreeAddr tree l) cur
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let after := writeHash s ans
  have query : hashInput s = q := by
    rw [hashInput_block1 s st.call.arg0 st.call.length]
    exact qBlock1_congr (st.packet 0) (st.packet 1) (st.packet 2) (st.packet 3)
      (st.packet 4) (st.packet 5) (st.packet 6) (st.packet 7)
  have one : Trace Images.verifyImage (fun _ => h) i s 1 130 1 1 after :=
    Trace.oneHash (call_fetch .wots s st.call.pc) st.call.selector (call_valid .wots s n st.call)
      query (by change 0 < 6; decide)
  have afterReg (r : Reg) : after.getReg r = s.getReg r := writeHash_reg s ans r
  have afterPc : after.pc = 0x1b80 := by change s.pc + 4 = _; rw [st.call.pc]; rfl
  have out := writeHash_words s ans 0x2200 st.call.arg2
  have saved (x : Word) (hx : x.toNat < 0x2200 ∨ 0x2218 < x.toNat) : after.getMem x = s.getMem x :=
    writeHash_frame_outside s ans x 0x2200 st.call.arg2 (by decide) hx
  -- Step 1: guard2 != 3 check at 0x1b80..0x1b8c
  let g := wotsGuardCheck.res.toState after
  have stGuard : Steps Images.verifyImage after 4 4 g :=
    block_steps wotsGuardCheck (codeAt_drop Images.verifyImage 0x1b80 736 rfl (by decide)) trivial
      (pin_entry (init_entry after afterPc) ((afterReg .x3).trans st.call.dst))
  have gReg (r : Reg) (hr : r ∈ keepRegs) : g.getReg r = s.getReg r := by
    simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r
    · exact st.call.dst.symm
    all_goals exact (show g.getReg _ = after.getReg _ by rfl).trans (afterReg _)
  have gX1 : g.getReg .x1 = BitVec.ofNat 64 n :=
    (show g.getReg .x1 = after.getReg .x1 by rfl).trans ((afterReg .x1).trans st.call.retry)
  have gPc : g.pc = if ans.extractLsb' 128 2 = 3#2 then 0x1c2c else 0x1b90 := by
    change (if (after.getMem 0x2210 &&& 3#64) == 3#64 then (0x1c2c : Word) else 0x1b90) = _
    have w2 : after.getMem 0x2210 = ans.extractLsb' 128 64 := out 0x2210
    rw [w2, guard2_ne3]
    by_cases h3 : ans.extractLsb' 128 2 = 3#2 <;> simp [h3]
  have gParams := st.params.copy gReg (saved _ (Or.inr (by decide))) (saved _ (Or.inr (by decide)))
  have gPreserves : HtFrame start g := fun x hx => (saved x (by omega)).trans (st.preserves x hx)
  by_cases hguard : ans.extractLsb' 128 2 = 3#2
  · have hfail : ¬ wotsPass h tree l cur c = true := by
      unfold wotsPass wotsAnswer
      change ¬ (decide (ans.extractLsb' 128 2 ≠ 3#2) && wotsAccept l lo hi) = true
      simp [hguard]
    obtain ⟨kr, cr, u, hkr, hcr, more, outside, keep, dest⟩ :=
      advance .wots g n (gPc.trans (if_pos hguard)) (by have := st.left; omega) gX1 gParams.src gParams.dst
    have hframe : HtFrame start u := by
      intro x hx
      have ne : x ≠ 0x2000 := by intro eq; rw [eq] at hx; revert hx; decide
      exact (outside x ne).trans (gPreserves x hx)
    refine ⟨_, _, u, by omega, by omega, (one.trans (.ofSteps stGuard)).trans (.ofSteps more), ?_⟩
    rw [if_neg hfail]
    by_cases zero : n = 0
    · rw [if_pos zero] at dest ⊢
      exact ⟨dest, hframe⟩
    · rw [if_neg zero] at dest ⊢
      refine ⟨dest.1, by have := st.left; omega, by have := st.bound; omega,
        gParams.copy keep (outside _ (by decide)) (outside _ (by decide)), ?_, hframe⟩
      intro v
      by_cases z : v = 0
      · subst v
        change u.getMem 0x2000 = w0WotsDigest l.val (htLeafIdx tree l) (c + 1)
        have hdr : s.getMem 0x2000 = w0WotsDigest l.val (htLeafIdx tree l) c := st.packet 0
        rw [dest.2]
        change after.getMem 0x2000 + 16777216 = _
        rw [saved _ (Or.inl (by decide)), hdr]
        exact nextHeader _ _ _ (by have := st.bound; omega)
      · let addr : Word := BitVec.ofNat 64 (0x2000 + 8 * v.val)
        have vlim := v.isLt
        have nv : 0 < v.val := by by_contra! neg; apply z; exact Fin.ext (by omega)
        have a : addr.toNat = 0x2000 + 8 * v.val := Nat.mod_eq_of_lt (by omega)
        have ne : addr ≠ 0x2000 := by
          intro eq; have h' := congrArg BitVec.toNat eq; change addr.toNat = 8192 at h'; omega
        change u.getMem addr = _
        rw [outside _ ne]
        change after.getMem addr = _
        rw [saved _ (Or.inl (by omega)), st.packet v]
        fin_cases v <;> first | rfl | exact False.elim (z rfl)
  · -- Guard passed: load lo/hi digest and run digits_check
    let b := VerifyHt.loadDigest.res.toState g
    have read : Steps Images.verifyImage g 4 4 b :=
      path_steps VerifyHt.loadDigest trivial (pin_entry (init_entry g (gPc.trans (if_neg hguard))) gParams.dst)
    have bReg (r : Reg) (hr : r ∈ keepRegs) : b.getReg r = s.getReg r := by
      have eq : b.getReg r = g.getReg r := by
        simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;>
        first | rfl | exact gParams.dst.symm
      exact eq.trans (gReg r hr)
    have bX1 : b.getReg .x1 = BitVec.ofNat 64 n := (show b.getReg .x1 = g.getReg .x1 by rfl).trans gX1
    have bParams := st.params.copy bReg (saved _ (Or.inr (by decide))) (saved _ (Or.inr (by decide)))
    have ad : DigitCheckHead b l lo hi := by
      refine ⟨rfl, ?_, ?_, bParams.radix, bParams.lowCount, bParams.highCount, bParams.lowLimit,
        bParams.highLimit, bParams.sumLimit, bParams.maxOddMem⟩
      · change ((after.getMem 0x2200 <<< (1 : Nat)) >>> (1 : Nat)) = lo
        have w0 : after.getMem 0x2200 = ans.extractLsb' 0 64 := out 0x2200
        rw [w0, wotsLoMask_shift]
      · change after.getMem 0x2208 = hi
        exact out 0x2208
    obtain ⟨kd, cd, checked, kb, cb, path, pc, frame, digits⟩ := digits_check ad
    have pre := ((one.trans (.ofSteps stGuard)).trans (.ofSteps read)).trans (.ofSteps path)
    have live (r : Reg) (hr : r ∈ keepRegs) : checked.getReg r = s.getReg r :=
      (frame.1 r (inFrame r hr)).trans (bReg r hr)
    have mem (x : Word) (h1 : x.toNat < 0x2200 ∨ 0x2218 < x.toNat)
        (h2 : x.toNat < 0x2320 ∨ 0x23d0 ≤ x.toNat) : checked.getMem x = s.getMem x :=
      (frame.2 x h2).trans (saved x h1)
    have state := st.params.copy live
      (mem _ (Or.inr (by decide)) (Or.inr (by decide)))
      (mem _ (Or.inr (by decide)) (Or.inr (by decide)))
    have preserves : HtFrame start checked := fun x hx =>
      (mem x (by omega) (by omega)).trans (st.preserves x hx)
    have hpassIff : wotsPass h tree l cur c = wotsAccept l lo hi := by
      unfold wotsPass wotsAnswer
      change (decide (ans.extractLsb' 128 2 ≠ 3#2) && wotsAccept l lo hi) = _
      have hne : decide (ans.extractLsb' 128 2 ≠ 3#2) = true := decide_eq_true hguard
      rw [hne, Bool.true_and]
    by_cases ok : wotsPass h tree l cur c = true
    · have yes : wotsAccept l lo hi = true := hpassIff.symm.trans ok
      obtain ⟨hodd, hdig⟩ := digits yes
      exact ⟨_, _, checked, by omega, by omega, pre, by
        rw [if_pos ok]
        exact ⟨pc.trans (if_pos yes), state.toChainRegs, hodd, hdig, yes, preserves⟩⟩
    · have no : ¬ wotsAccept l lo hi = true := by rwa [hpassIff] at ok
      have rr : checked.getReg .x1 = BitVec.ofNat 64 n :=
        (frame.1 _ (by decide)).trans bX1
      obtain ⟨kr, cr, u, hkr, hcr, more, outside, keep, dest⟩ :=
        advance .wots checked n (pc.trans (if_neg no)) (by have := st.left; omega) rr state.src state.dst
      have hframe : HtFrame start u := by
        intro x hx
        have ne : x ≠ 0x2000 := by intro eq; rw [eq] at hx; revert hx; decide
        exact (outside x ne).trans (preserves x hx)
      refine ⟨_, _, u, by omega, by omega, pre.trans (.ofSteps more), ?_⟩
      rw [if_neg ok]
      by_cases zero : n = 0
      · rw [if_pos zero] at dest ⊢
        exact ⟨dest, hframe⟩
      · rw [if_neg zero] at dest ⊢
        refine ⟨dest.1, by have := st.left; omega, by have := st.bound; omega,
          state.copy keep (outside _ (by decide)) (outside _ (by decide)), ?_, hframe⟩
        intro v
        by_cases z : v = 0
        · subst v
          change u.getMem 0x2000 = w0WotsDigest l.val (htLeafIdx tree l) (c + 1)
          have hdr : s.getMem 0x2000 = w0WotsDigest l.val (htLeafIdx tree l) c := st.packet 0
          rw [dest.2, mem _ (Or.inl (by decide)) (Or.inl (by decide)), hdr]
          exact nextHeader _ _ _ (by have := st.bound; omega)
        · let addr : Word := BitVec.ofNat 64 (0x2000 + 8 * v.val)
          have vlim := v.isLt
          have nv : 0 < v.val := by by_contra! neg; apply z; exact Fin.ext (by omega)
          have a : addr.toNat = 0x2000 + 8 * v.val := Nat.mod_eq_of_lt (by omega)
          have ne : addr ≠ 0x2000 := by
            intro eq; have h' := congrArg BitVec.toNat eq; change addr.toNat = 8192 at h'; omega
          change u.getMem addr = _
          rw [outside _ ne, mem _ (Or.inl (by omega)) (Or.inl (by omega)), st.packet v]
          fin_cases v <;> first | rfl | exact False.elim (z rfl)

private theorem initial (l : Fin 4) (tree ctr : Nat) (cur : Node) (s : MachineState)
    (head : LayerHead s l tree ctr cur) (ht : tree < 2 ^ 37) (bound : ctr + kHt l ≤ 2 ^ htCtrBits l) :
    let t := (layerResult l).toState s
    Head s l tree cur ctr (kHt l - 1) t := by
  intro t
  have hidx := indexReg s l tree head.treeReg ht
  have cbit : htCtrBits l = 25 := by fin_cases l <;> decide
  have room : ctr + (kHt l - 1) < 2 ^ 25 := by have := kHt_pos l; rw [cbit] at bound; omega
  have ctrLt : ctr < 2 ^ 25 := by omega
  have p : Params t l tree := by
    refine ⟨⟨?_, ?_, ?_, hidx.2, ?_, ?_, ?_, hidx.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      fin_cases l <;> rfl
  refine ⟨?_, ?_, room, p, ?_, ?_⟩
  · constructor <;> fin_cases l <;> rfl
  · fin_cases l <;> decide
  · have firstPart : t.getMem 0x2000 = ((36 : Word) ||| (BitVec.ofNat 64 l.val <<< 8) ||| (t.getReg .x26 <<< 12) |||
        (s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) <<< 24)) := by fin_cases l <;> rfl
    intro v
    fin_cases v
    · change t.getMem 0x2000 = w0WotsDigest l.val (htLeafIdx tree l) ctr
      rw [firstPart, p.leafReg, head.ctrMem, digest_header _ _ _ l.isLt (leafIndex_lt _ _) ctrLt]
    · exact (show t.getMem 0x2008 = t.getReg .x9 by fin_cases l <;> rfl).trans p.treeReg
    · fin_cases l <;> exact congrArg Prod.fst head.root
    · fin_cases l <;> exact congrArg Prod.snd head.root
    all_goals fin_cases l <;> rfl
  · intro a ha
    apply Result.toState_getMem_frame
    intro pair loc eq
    have writes : (layerResult l).st.mem.all (fun e =>
        e.1.base.isNone && ((decide (0x2000 ≤ e.1.off.toNat ∧ e.1.off.toNat < 0x2040)) ||
          e.1.off == (0x24e0 : Word) || e.1.off == (0x24e8 : Word))) = true := by
      fin_cases l <;> decide
    obtain ⟨base, value⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes pair loc)
    have noBase : pair.1.base = none := by simpa using base
    have addr : a = pair.1.off := by simpa only [Addr.eval, noBase] using eq
    rcases Bool.or_eq_true_iff.mp value with left | maxOdd
    · rcases Bool.or_eq_true_iff.mp left with range | count
      · have h := of_decide_eq_true range
        rw [addr] at ha
        omega
      · rw [addr, beq_iff_eq.mp count] at ha
        revert ha; decide
    · rw [addr, beq_iff_eq.mp maxOdd] at ha
      revert ha; decide

theorem search (h : Hash) (i : Nat) (l : Fin 4) (tree : Nat) (sig : HtLayerSig l)
    (cur : Node) (s : MachineState) (head : LayerHead s l tree sig.ctr.toNat cur) (ht : tree < 2 ^ 37)
    (bound : sig.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) :
    let tries := findCtrSteps (wotsPass h tree l cur) (kHt l) sig.ctr.toNat
    ∃ k cy t, k ≤ 2600 ∧ cy ≤ 5000 ∧ Trace Images.verifyImage (fun _ => h) i s k cy tries tries t ∧
      (match layerRecCtr h tree l sig cur with
      | none => t.pc = 0x1edc ∧ HtFrame s t
      | some c =>
        let ans := h (reqWotsDigest l.val (htLeafIdx tree l) c (htTreeAddr tree l) cur)
        Accepted s l tree (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) t) := by
  intro tries
  let t := (layerResult l).toState s
  have entry := pin_entry (hashBases_entry s _ head.pc head.src head.dst) head.layerReg
  have pre : Steps Images.verifyImage s (layerResult l).steps (layerResult l).cycles t := by
    fin_cases l
    · exact path_steps layer0 trivial entry
    · exact path_steps layer1 trivial entry
    · exact path_steps layer2 trivial entry
    · exact path_steps layer3 trivial entry
  let n := kHt l - 1
  have lim : kHt l ≤ 9 := by fin_cases l <;> decide
  have split : n + 1 = kHt l := Nat.sub_add_cancel (kHt_pos l)
  have st := initial l tree sig.ctr.toNat cur s head ht bound
  obtain ⟨k, cy, u, hk, hc, path, out⟩ := RetryTrace.firstPassing (trial h s l tree cur) n i _ t st
  rw [split] at hk hc path out
  have pk : (layerResult l).steps ≤ 160 := by fin_cases l <;> decide
  have pc : (layerResult l).cycles ≤ 200 := by fin_cases l <;> decide
  exact ⟨_, _, u, by omega, by omega, Trace.ordinary pre path, out⟩

end ShrincsGolfCandidate.V3.VerifyLayerRetry
