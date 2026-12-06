import ShrincsGolfCandidate.F139_2846.Machine.SignGlueEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignDivideRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open BgsCode Digits DigitsCarry Requests Spec
open Rv Base Images AutoLayout SignTopHeap
open SignStart (stack Inputs)
open SignDecodeHMsgFields (At)
open SignDecodeHMsgEntry (digest)
open SignDecodeHMsgRoundHead (ownerAddr leafAddr)
open SignDecodeHMsgDigit (digitAddr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def AuthNodeAt (s : MachineState) (p : Word) (node : NodeM) : Prop :=
  s.getMem p = (packNodeM node).1 ∧ s.getMem (p + 8#64) = (packNodeM node).2

def TopQuotAt (s : MachineState) (q : Fin qTopCap) : Prop :=
  (s.getMem 0x2f68#64).toNat * 2 ^ 64 + (s.getMem 0x2f60#64).toNat = q.val

def TopPathAt (s : MachineState) (nodes : Fin (htH 3) → NodeM) : Prop :=
  ∀ j : Fin 6, AuthNodeAt s (BitVec.ofNat 64 (0x2eb8 + 16 * j.val))
    (nodes ⟨j.val + 1, by have := j.isLt; change _ < 8; omega⟩)

structure CachedAt (s : MachineState) (a : Accepted) : Prop where
  salt : SaltAt s a.salt
  quotient : TopQuotAt s (topQuot (sibling a.cache (digestOf a).pos.val))
  path : TopPathAt s (auth a.cache (digestOf a).pos.val)

structure BgsEntry (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted) : Prop where
  pc : s.pc = sign_pc_bgs_sign
  link : s.getReg .x1 = 0x1278#64
  arg : s.getReg .x10 = digest
  frame : MainFrame s sk msg
  decoded : At s (digestOf a)
  cached : CachedAt s a
  authLow : s.getReg .x21 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).1
  authHigh : s.getReg .x23 = (packNodeM (auth a.cache (digestOf a).pos.val (authZero 3))).2

private def divideInit : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block topDivCall := symRunAux {} sign_block_11c0 0x11c0#64 18 divideInit

private def copyInit : SymState :=
  { SymState.init with regs :=
    (((RegFile.init.set .x2 (.c stack)).set .x19 (.c 0x3000#64)).set
      .x9 (.c 0x4000#64)).set .x18 (.c 0x4008#64) }

shrincs_block copyTop := pathRun { noAlias := true } signImage sign_pc_bgs_sign 94 0x1204#64 copyInit

private theorem slice_nat (p : Nat) (hp : p < BGS_POS) (k : Nat) :
    ((BitVec.ofNat 64 p <<< 27) >>> (27 + k)).toNat = p / 2 ^ k := by
  have hb : p < 2 ^ 64 := by change p < 2 ^ 37 at hp; omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hb,
    show (2 : Nat) ^ 64 = 2 ^ 37 * 2 ^ 27 by decide, Nat.mul_mod_mul_right,
    Nat.mod_eq_of_lt hp, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]

private theorem leaf_word (p : Nat) (hp : p < BGS_POS) :
    (BitVec.ofNat 64 p <<< 27) >>> 56 = BitVec.ofNat 64 (htLeafIdx p 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (56 : Nat) = 27 + 29 by decide, slice_nat p hp,
    bv_ofNat_toNat_of_lt ((topLeaf_lt p).trans (by decide))]
  change p / 2 ^ 29 = p / 2 ^ 29 % 256
  rw [Nat.mod_eq_of_lt (by change p < 2 ^ 37 at hp; omega)]

private theorem half_word (p : Nat) (hp : p < BGS_POS) :
    (BitVec.ofNat 64 p <<< 27) >>> 63 =
      (if p / 2 ^ 36 % 2 = 0 then 0#64 else 1#64) := by
  have hb : p / 2 ^ 36 < 2 := by change p < 2 ^ 37 at hp; omega
  apply BitVec.eq_of_toNat_eq
  rw [show (63 : Nat) = 27 + 36 by decide, slice_nat p hp, Nat.mod_eq_of_lt hb]
  split <;> simp_all <;> omega

private theorem returned_digest {s t : MachineState} {d : HMsgDecoded}
    (h : At s d) (hm : MemEqOutside [(0x2eb8, 0x2f70)] s t) : At t d := by
  have hbyte (x : Word) (hx : 0xfff650 ≤ x.toNat) : t.getByte x = s.getByte x :=
    hm.getByte (by decide) x (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      right
      omega)
  refine ⟨(hm _ (by decide)).trans h.pos, ?_, ?_⟩
  · intro j
    rw [hbyte _ (by fin_cases j <;> decide)]
    exact h.initialOwner j
  · intro r
    have hh := h.round r
    refine ⟨(hbyte _ (by rw [SignDecodeHMsgFields.owner_addr_nat]; omega)).trans hh.owner,
      (hbyte _ (by rw [SignDecodeHMsgFields.leaf_addr_nat]; omega)).trans hh.leaf, ?_⟩
    intro j hj
    have hw : SignDecodeHMsgModel.width (SignDecodeHMsgModel.shape r.val) ≤ 5 := by fin_cases r <;> decide
    have ha : 0xfff650 ≤ (digitAddr r.val j).toNat := by
      rw [SignDecodeHMsgDigitLoop.addr_nat _ _ r.isLt (by omega)]
      omega
    exact (hbyte _ ha).trans (hh.values j hj)

private theorem div_call (s : MachineState) (d : HMsgDecoded) (cache : SignTreeCache.Tree)
    (hp : s.pc = 0x11c0#64) (hsp : s.getReg .x2 = stack)
    (hd : At s d) (hc : CacheAt s 8 1 cache) :
    let t := topDivCall.res.toState s
    let node := sibling cache d.pos.val
    Steps signImage s 17 17 t ∧ t.pc = sign_pc_divide_node ∧ t.getReg .x1 = 0x1204#64 ∧
      t.getReg .x10 = (packNodeM node).1 ∧ t.getReg .x11 = (packNodeM node).2 ∧
      t.getReg .x12 = BitVec.ofNat 64 M_TOP ∧ t.getReg .x13 = 0#64 ∧
      t.getReg .x20 = BitVec.ofNat 64 (htLeafIdx d.pos.val 3) ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x4008#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x19 = s.getReg .x19 ∧ t.mem = s.mem := by
  have hpos : s.getMem 0xfff650#64 = BitVec.ofNat 64 d.pos.val := hd.pos
  have hhalf : (s.getMem 0xfff650#64 <<< 27) >>> 63 =
      (if d.pos.val / 2 ^ 36 % 2 = 0 then 0#64 else 1#64) := by
    rw [hpos, half_word _ d.pos.isLt]
  have h₀ := hc 7 (by decide) 0 (by decide)
  have h₁ := hc 7 (by decide) 1 (by decide)
  have ho : ∀ o ∈ topDivCall.res.st.obl, o.holds s := by
    intro o ho
    simp only [topDivCall.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;>
      simp (config := {decide := true}) [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hhalf] <;>
      split <;> decide
  have hinit : divideInit.toState s 0x11c0#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (symRunAux_sound {} signImage s sign_block_11c0 0x11c0#64 18 divideInit
    topDivCall.res topDivCall codeAt_sign_block_11c0 ho).1
  rw [hinit] at hs
  refine ⟨hs, rfl, rfl, ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change s.getMem ((((s.getMem 0xfff650#64 <<< 27) >>> 63 ^^^ 3#64) <<< 4) ||| 0x4000#64) = _
    rw [hhalf]
    by_cases h : d.pos.val / 2 ^ 36 % 2 = 0
    · simp only [sibling, h, if_true]
      rw [show ((0#64 ^^^ 3#64) <<< 4 ||| 0x4000#64) = 0x4030#64 by decide]
      exact h₁.1
    · simp only [sibling, h, if_false]
      rw [show ((1#64 ^^^ 3#64) <<< 4 ||| 0x4000#64) = 0x4020#64 by decide]
      exact h₀.1
  · change s.getMem ((((s.getMem 0xfff650#64 <<< 27) >>> 63 ^^^ 3#64) <<< 4) ||| 0x4008#64) = _
    rw [hhalf]
    by_cases h : d.pos.val / 2 ^ 36 % 2 = 0
    · simp only [sibling, h, if_true]
      rw [show ((0#64 ^^^ 3#64) <<< 4 ||| 0x4008#64) = 0x4038#64 by decide]
      exact h₁.2
    · simp only [sibling, h, if_false]
      rw [show ((1#64 ^^^ 3#64) <<< 4 ||| 0x4008#64) = 0x4028#64 by decide]
      exact h₀.2
  · change (s.getMem 0xfff650#64 <<< 27) >>> 56 = _
    rw [hpos, leaf_word _ d.pos.isLt]

private def heapAddr (lf : Word) (depth : Fin 7) (high : Bool) : Word :=
  let index := if depth.val = 0 then lf ^^^ 0x101#64
    else (wordResult .srl ((lf + 256#64).truncate 32) (BitVec.ofNat 32 depth.val)).signExtend 64 ^^^ 1#64
  (index <<< 4) ||| (if high then 0x4008#64 else 0x4000#64)

private theorem heap_address : ∀ (lf : Fin 256) (j : Fin 7) (hi : Bool),
    heapAddr (BitVec.ofNat 64 lf.val) j hi =
      BitVec.ofNat 64 (0x4000 + 16 * (2 ^ (8 - j.val) + ((lf.val / 2 ^ j.val) ^^^ 1)) +
        (if hi then 8 else 0)) := by decide

private theorem heap_node (s : MachineState) (d : HMsgDecoded) (cache : SignTreeCache.Tree)
    (hc : CacheAt s 8 1 cache) (j : Fin 7) (hi : Bool) :
    s.getMem (heapAddr (BitVec.ofNat 64 (htLeafIdx d.pos.val 3)) j hi) =
      let node := auth cache d.pos.val ⟨j.val, by have := j.isLt; change _ < 8; omega⟩
      if hi then (packNodeM node).2 else (packNodeM node).1 := by
  let lf : Fin 256 := ⟨htLeafIdx d.pos.val 3, topLeaf_lt _⟩
  let k : Fin 8 := ⟨j.val, by have := j.isLt; omega⟩
  have hnode := hc j.val (by have := j.isLt; omega) _ (authIndex_lt lf.val lf.isLt k)
  rw [heap_address lf j hi]
  cases hi
  · simpa only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.one_mul, auth, lf, k] using hnode.1
  · simpa only [if_true, Nat.one_mul, auth, lf, k, show ∀ n : Nat, 0x4000 + n + 8 = 0x4008 + n by omega]
      using hnode.2

private def leafState (lf : Fin 256) : MachineState :=
  initialMachine.setReg .x20 (BitVec.ofNat 64 lf.val)

private def checkObligation (s : MachineState) : Oblig → Bool
  | .valid a w => accessValid (a.eval s) w
  | .align8 e => decide ((e.eval s).toNat % 8 = 0)
  | .ne a b => decide (a.eval s ≠ b.eval s)

private theorem checked_holds (s : MachineState) (o : Oblig)
    (h : checkObligation s o = true) : o.holds s := by
  cases o <;> simpa only [checkObligation, Oblig.holds, decide_eq_true_eq] using h

private theorem copy_checked : ∀ lf : Fin 256,
    copyTop.res.st.obl.all (checkObligation (leafState lf)) = true := by decide

private theorem copy_access (lf : Fin 256) : copyTop.res.obligs (leafState lf) := by
  apply (Oblig.all_iff ..).2
  intro o ho
  exact checked_holds _ o (List.all_eq_true.mp (copy_checked lf) o ho)

private theorem copy_obligs (s : MachineState) (lf : Fin 256)
    (h : s.getReg .x20 = BitVec.ofNat 64 lf.val) : copyTop.res.obligs s := by
  have hl := copy_access lf
  have he : (leafState lf).getReg .x20 = BitVec.ofNat 64 lf.val := rfl
  simpa only [Result.obligs, copyTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h,
    he] using hl

private theorem copy_top (s : MachineState) (d : HMsgDecoded) (cache : SignTreeCache.Tree)
    (hp : s.pc = 0x1204#64) (hsp : s.getReg .x2 = stack) (h19 : s.getReg .x19 = 0x3000#64)
    (h9 : s.getReg .x9 = 0x4000#64) (h18 : s.getReg .x18 = 0x4008#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (htLeafIdx d.pos.val 3))
    (hc : CacheAt s 8 1 cache) :
    let t := copyTop.res.toState s
    Steps signImage s 94 94 t ∧ t.pc = sign_pc_bgs_sign ∧ t.getReg .x1 = 0x1278#64 ∧
      t.getReg .x10 = digest ∧ t.getReg .x2 = stack ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x21 = (packNodeM (auth cache d.pos.val (authZero 3))).1 ∧
      t.getReg .x23 = (packNodeM (auth cache d.pos.val (authZero 3))).2 ∧
      t.getMem 0x2f60#64 = s.getReg .x10 ∧ t.getMem 0x2f68#64 = s.getReg .x11 ∧
      TopPathAt t (auth cache d.pos.val) ∧ MemEqOutside [(0x2eb8, 0x2f70)] s t := by
  have hi : copyInit.toState s 0x1204#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact h19.symm | exact h9.symm | exact h18.symm
  have ho := (Oblig.all_iff ..).mp (copy_obligs s ⟨_, topLeaf_lt d.pos.val⟩ h20)
  have hs := (pathRun_sound { noAlias := true } signImage sign_pc_bgs_sign s 94 0x1204#64 copyInit
    copyTop.res copyTop ho).1
  rw [hi] at hs
  refine ⟨hs, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · change s.getMem (heapAddr (s.getReg .x20) 0 false) = _
    rw [h20]
    exact heap_node s d cache hc 0 false
  · change s.getMem (heapAddr (s.getReg .x20) 0 true) = _
    rw [h20]
    exact heap_node s d cache hc 0 true
  · intro j
    refine ⟨?_, ?_⟩
    · have h := heap_node s d cache hc ⟨j.val + 1, by omega⟩ false
      rw [← h20] at h
      fin_cases j <;> exact h
    · have h := heap_node s d cache hc ⟨j.val + 1, by omega⟩ true
      rw [← h20] at h
      fin_cases j <;> exact h
  · exact fixedStores s 0x2eb8 0x2f70 rfl

/-- Save the upper authentication values before BGS reuses the heap, then
call BGS with the decoded digest still in the main frame. -/
theorem prepare_bgs (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted)
    (hp : s.pc = 0x11c0#64) (hf : MainFrame s sk msg) (h19 : s.getReg .x19 = 0x3000#64)
    (hd : At s (digestOf a)) (hSalt : SaltAt s a.salt) (hc : CacheAt s 8 1 a.cache) :
    ∃ t, Steps signImage s 141 162 t ∧ BgsEntry t sk msg a := by
  let d := digestOf a
  let node := sibling a.cache d.pos.val
  obtain ⟨hcall, hpU, hra, hlo, hhi, hD, hptr, h20, h9, h18, hsp, hx8, hx19, hmem⟩ :=
    div_call s d a.cache hp hf.sp hd hc
  let u := topDivCall.res.toState s
  obtain ⟨v, hdiv, hvPc, hQuot, hvMem, hvRegs⟩ :=
    SignDivideRun.divide u (packNodeM node).1 (packNodeM node).2 0#64 M_TOP
      (by decide) (by decide) hpU hlo hhi hptr hD (fun h => False.elim (h rfl))
  rw [hra] at hvPc
  have hm : v.mem = s.mem := (show v.mem = u.mem from hvMem).trans hmem
  have hvCache : CacheAt v 8 1 a.cache := by
    intro j hj i hi
    have hh := hc j hj i hi
    simpa only [SignTargets.NodeAt, MachineState.getMem, hm] using hh
  obtain ⟨hcopy, htPc, htRa, htArg, htSp, ht8, ht21, ht23, hLo, hHi, hPath, hFrame⟩ :=
    copy_top v d a.cache hvPc ((hvRegs _ (by decide)).trans hsp)
      ((hvRegs _ (by decide)).trans (hx19.trans h19))
      ((hvRegs _ (by decide)).trans h9) ((hvRegs _ (by decide)).trans h18)
      ((hvRegs _ (by decide)).trans h20) hvCache
  let t := copyTop.res.toState v
  have hAll : MemEqOutside [(0x2eb8, 0x2f70)] s t := by
    intro x hx
    simpa only [MachineState.getMem, hm] using hFrame x hx
  have hqa : TopQuotAt t (topQuot node) := by
    unfold TopQuotAt
    rw [hHi, hLo, hQuot, SignDivideMath.packedNode_value]
    rfl
  refine ⟨t, hcall.trans (hdiv.trans hcopy), htPc, htRa, htArg, ?_, returned_digest hd hAll,
    ⟨?_, hqa, hPath⟩, ht21, ht23⟩
  · exact ⟨htSp, ht8.trans ((hvRegs _ (by decide)).trans (hx8.trans hf.answerPointer)),
      hf.inputs.of_frame hAll (by decide) (by decide) (by decide),
      (hAll _ (by decide)).trans hf.savedReturn⟩
  · exact ⟨(hAll _ (by decide)).trans hSalt.1, (hAll _ (by decide)).trans hSalt.2.1,
      (hAll _ (by decide)).trans hSalt.2.2⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
