import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
import ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter (Args)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls

open private smallSigned from ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

shrincs_block digitBranch := symRun {} sign_block_1f50 0x1f50#64 2
private def digitAddressCode := sign_block_1f58.take 1
private def digitSubtractCode := (sign_block_1f58.drop 2).take 1

shrincs_block digitAddress := symRun {} digitAddressCode 0x1f58#64 1
shrincs_block digitSubtract := symRun {} digitSubtractCode 0x1f60#64 1
shrincs_block firstSetup := symRun {} sign_block_1f64 0x1f64#64 21

abbrev firstSetupClobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x26, .x27]

private theorem first_setup (s : MachineState) (p : Word) (l : Fin 4) (lf ch split : Nat)
    (tree : Word) (node : NodeC) (hp : StackValid p) (hlf : lf < 4096) (hch : ch < 23)
    (hpc : s.pc = 0x1f64#64) (hsp : s.getReg .x2 = p)
    (hidx : s.getReg .x18 = BitVec.ofNat 64 ch)
    (hbase : s.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24))
    (hSplit : s.getReg .x26 = BitVec.ofNat 64 split) (hTree : s.getReg .x8 = tree)
    (hStride : s.getReg .x25 = 0x100000000#64)
    (hSeed : SlotAt s (seedSlot p ch) node) :
    ∃ t, Steps signImage s 21 24 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x1fb8#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 split ∧ t.getReg .x27 = w0WotsStep l.val lf ch 0 ∧
      t.getReg .x21 = BitVec.ofNat 64 (24 * ch) ∧
      Args t (source p) (target p) p (w0WotsStep l.val lf ch 0) 0x100000000#64 tree 0 split node ∧
      RegsPreserved firstSetupClobbers s t ∧ MemEqOutside (writes p) s t := by
  let t := firstSetup.res.toState s
  have hMul : BitVec.ofNat 64 ch * 24#64 = BitVec.ofNat 64 (24 * ch) := by
    change BitVec.ofNat 64 ch * BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm ch]
  have hAddr : p + 80#64 + BitVec.ofNat 64 ch * 24#64 = seedSlot p ch := by
    rw [hMul, BitVec.add_assoc,
      show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add]
  have hv (d : Nat) (hd : d = 0 ∨ d = 8 ∨ d = 16) :
      accessValid (seedSlot p ch + BitVec.ofNat 64 d) 8 = true := by
    rw [BitVec.add_assoc, bv_ofNat_add]
    apply word_valid p hp _ (by rcases hd with rfl | rfl | rfl <;> omega)
    rcases hd with rfl | rfl | rfl <;> omega
  have ho : ∀ o ∈ firstSetup.res.st.obl, o.holds s := by
    intro o ho
    simp only [firstSetup.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, hidx, hAddr, BitVec.add_zero]
    all_goals first
      | simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hv 0 (by decide)
      | exact hv 8 (by decide)
      | exact hv 16 (by decide)
      | exact word_valid p hp 32 (by decide) (by decide)
      | exact word_valid p hp 40 (by decide) (by decide)
      | exact word_valid p hp 48 (by decide) (by decide)
  have hs := symRun_sound firstSetup codeAt_sign_block_1f64 s hpc ((Oblig.all_iff s _).mpr ho)
  have hHeader : t.getReg .x27 = w0WotsStep l.val lf ch 0 := by
    change s.getReg .x18 <<< 24 ||| s.getReg .x20 = _
    rw [hidx, hbase]
    exact chainBase l lf ch hlf hch
  have hSlot : SlotAt t (source p) node := by
    have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    obtain ⟨h0, h1, h2⟩ := hSeed
    simp only [seedSlot, BitVec.add_assoc] at h1 h2
    unfold SlotAt
    simp (config := {decide := true}) [t, Result.toState_getMem, firstSetup.res, Addr.eval, E.eval,
      BinOp.eval, memEval, hsp, hidx, hAddr, BitVec.add_assoc, hAdd, h0, h1, h2]
  refine ⟨t, hs, rfl, rfl, hSplit, hHeader, ?_, ⟨?_, ?_, hsp, hHeader, hTree, hStride, rfl, hSplit, hSlot⟩,
    SymState.regsPreserved (st := firstSetup.res.st) rfl s _, ?_⟩
  · change s.getReg .x18 * 24#64 = _
    rw [hidx, hMul]
  · exact congrArg (· + 32#64) hsp
  · exact congrArg (· + 56#64) hsp
  · have hh := hp.2.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (p.toNat + 32, p.toNat + 56) (by simp [writes])
    rw [he] at hout
    simp only [firstSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
        MEMORY_BYTES] at * <;> omega

abbrev digitClobbers : List Reg := [.x10, .x26]

theorem splitCounter (s : MachineState) (digits : Word) (ch last d : Nat)
    (hpc : s.pc = 0x1f50#64) (hDigits : s.getReg .x22 = digits) (hNonzero : digits ≠ 0#64)
    (hCh : s.getReg .x18 = BitVec.ofNat 64 ch) (hLast : s.getReg .x23 = BitVec.ofNat 64 last)
    (hAccess : accessValid (digits + BitVec.ofNat 64 ch) 1 = true)
    (hDigit : s.getByte (digits + BitVec.ofNat 64 ch) = BitVec.ofNat 8 d)
    (hD : d ≤ last) (hMax : last ≤ 69) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x1f64#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 (last - d) ∧ RegsPreserved digitClobbers s t ∧ t.mem = s.mem := by
  let u := digitBranch.res.toState s
  have hsu := symRun_sound digitBranch codeAt_sign_block_1f50 s hpc
    (by simp [Result.obligs, digitBranch.res, Oblig.all])
  have huPc : u.pc = 0x1f58#64 := by
    change (if CmpOp.eval .eq (s.getReg .x22) 0#64 then _ else _) = _
    simp [CmpOp.eval, E.eval, hDigits, hNonzero]
  have huReg : RegsPreserved [.x26] s u :=
    SymState.regsPreserved (st := digitBranch.res.st) rfl s _
  have huMem : u.mem = s.mem := rfl
  have hAddr : u.getReg .x22 + u.getReg .x18 = digits + BitVec.ofNat 64 ch := by
    rw [huReg _ (by decide), huReg _ (by decide), hDigits, hCh]
  let v := digitAddress.res.toState u
  have huv := symRun_sound digitAddress (CodeAt.sub codeAt_sign_block_1f58 0 1 (by decide)) u huPc
    (by simp [Result.obligs, digitAddress.res, Oblig.all])
  have hvReg : RegsPreserved [.x10] u v :=
    SymState.regsPreserved (st := digitAddress.res.st) rfl u _
  have hvAddr : v.getReg .x10 + signExtend12 0#12 = digits + BitVec.ofNat 64 ch := by
    change u.getReg .x22 + u.getReg .x18 + 0#64 = _
    rw [BitVec.add_zero, hAddr]
  have hvValid : accessValid (v.getReg .x10 + signExtend12 0#12) 1 = true := by rw [hvAddr]; exact hAccess
  have hvFetch : fetch signImage v = some (.base (.LBU .x10 .x10 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_1f58 1 _ rfl v rfl
  let w := ((v.setReg .x10 ((v.getByte (v.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (v.pc + 4#64))
  have hvw : Steps signImage v 1 1 w := Steps.of_lbu hvFetch hvValid
  have hwReg : RegsPreserved [.x10] v w := by
    intro r hr
    change (v.setReg .x10 _).getReg r = _
    exact MachineState.getReg_setReg_ne v .x10 r _ (fun h => hr (by simp [h]))
  let t := digitSubtract.res.toState w
  have hwt := symRun_sound digitSubtract (CodeAt.sub codeAt_sign_block_1f58 2 1 (by decide)) w rfl
    (by simp [Result.obligs, digitSubtract.res, Oblig.all])
  have htReg : RegsPreserved [.x26] w t :=
    SymState.regsPreserved (st := digitSubtract.res.st) rfl w _
  have hWord : (BitVec.ofNat 8 d).zeroExtend 64 = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hSub : BinOp.eval (.w .sub) (BitVec.ofNat 64 last) (BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (last - d) := by
    change ((BitVec.ofNat 64 last).truncate 32 - (BitVec.ofNat 64 d).truncate 32).signExtend 64 = _
    have hTrunc (a : Nat) (ha : a ≤ 69) : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [hTrunc _ hMax, hTrunc _ (by omega)]
    have hNat : (BitVec.ofNat 32 last - BitVec.ofNat 32 d).toNat = last - d := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [smallSigned _ (by rw [hNat]; omega), hNat, bv_ofNat_toNat_of_lt (by omega)]
  have hwLast : w.getReg .x23 = BitVec.ofNat 64 last :=
    (hwReg _ (by decide)).trans ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans hLast))
  have hwDigit : w.getReg .x10 = BitVec.ofNat 64 d := by
    change (v.setReg .x10 _).getReg .x10 = _
    rw [MachineState.getReg_setReg_eq (by decide), hvAddr]
    exact (congrArg (BitVec.zeroExtend 64) hDigit).trans hWord
  refine ⟨t, ((hsu.trans huv).trans hvw).trans hwt, rfl, ?_, ?_, huMem⟩
  · change BinOp.eval (.w .sub) (w.getReg .x23) (w.getReg .x10) = _
    rw [hwLast, hwDigit, hSub]
  · have hsw : RegsPreserved digitClobbers s w :=
      (huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x)).trans hwReg (fun _ x => x)
          (fun _ x => reg_mem_of_subset (by decide) x)
    exact hsw.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)

/-- Load the selected digit, compute its signing-chain length, and call the
    chain routine on the corresponding seed. -/
theorem first (s : MachineState) (p digits : Word) (l : Fin 4) (lf ch last d : Nat)
    (tree : Word) (node : NodeC) (hp : StackValid p) (hlf : lf < 4096) (hch : ch < 23)
    (hpc : s.pc = 0x1f50#64) (hsp : s.getReg .x2 = p) (hidx : s.getReg .x18 = BitVec.ofNat 64 ch)
    (hbase : s.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24))
    (hLast : s.getReg .x23 = BitVec.ofNat 64 last) (hTree : s.getReg .x8 = tree)
    (hStride : s.getReg .x25 = 0x100000000#64) (hDigits : s.getReg .x22 = digits)
    (hNonzero : digits ≠ 0#64) (hAccess : accessValid (digits + BitVec.ofNat 64 ch) 1 = true)
    (hDigit : s.getByte (digits + BitVec.ofNat 64 ch) = BitVec.ofNat 8 d)
    (hD : d ≤ last) (hMax : last ≤ 69) (hSeed : SlotAt s (seedSlot p ch) node) :
    ∃ t, Steps signImage s 26 29 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x1fb8#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 (last - d) ∧ t.getReg .x27 = w0WotsStep l.val lf ch 0 ∧
      t.getReg .x21 = BitVec.ofNat 64 (24 * ch) ∧
      Args t (source p) (target p) p (w0WotsStep l.val lf ch 0) 0x100000000#64 tree 0 (last - d) node ∧
      RegsPreserved firstSetupClobbers s t ∧ MemEqOutside (writes p) s t := by
  obtain ⟨u, hsu, huPc, huSplit, huReg, huMem⟩ :=
    splitCounter s digits ch last d hpc hDigits hNonzero hidx hLast hAccess hDigit hD hMax
  obtain ⟨t, hut, htPc, htRa, htSplit, htHdr, htOffset, htArgs, htReg, htMem⟩ :=
    first_setup u p l lf ch (last - d) tree node hp hlf hch huPc
      ((huReg .x2 (by decide)).trans hsp) ((huReg .x18 (by decide)).trans hidx)
      ((huReg .x20 (by decide)).trans hbase) huSplit ((huReg .x8 (by decide)).trans hTree)
      ((huReg .x25 (by decide)).trans hStride) (by simpa only [SlotAt, MachineState.getMem, huMem] using hSeed)
  refine ⟨t, hsu.trans hut, htPc, htRa, htSplit, htHdr, htOffset, htArgs,
    huReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x), ?_⟩
  intro a ha
  rw [htMem a ha]
  simp only [MachineState.getMem, huMem]

shrincs_block storeBranch := symRun {} sign_block_1fb8 0x1fb8#64 1
shrincs_block storeNode := symRun {} sign_block_1fbc 0x1fbc#64 8
shrincs_block prefixBranch := symRun {} sign_block_1fdc 0x1fdc#64 1

abbrev storeClobbers : List Reg := [.x10, .x11, .x12, .x13, .x21]
abbrev slotRange (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 24)]

/-- Save the signing-chain prefix to the destination slot, then dispatch to
    either the rest of the chain or the next digit. -/
theorem store (s : MachineState) (p sig : Word) (ch : Nat) (node : NodeC) (prefixOnly : Bool)
    (hp : StackValid p) (hSig : SlotValid (sig + BitVec.ofNat 64 (24 * ch)))
    (hpc : s.pc = 0x1fb8#64) (hSp : s.getReg .x2 = p) (hDigits : s.getReg .x22 ≠ 0#64)
    (hSigBase : s.getMem (p + 24#64) = sig) (hOffset : s.getReg .x21 = BitVec.ofNat 64 (24 * ch))
    (hMode : (s.getReg .x19 ≠ 0#64) ↔ prefixOnly = true)
    (hNode : SlotAt s (target p) node) :
    let dst := sig + BitVec.ofNat 64 (24 * ch)
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = (if prefixOnly then 0x2060#64 else 0x1fe0#64) ∧
      SlotAt t dst node ∧ RegsPreserved storeClobbers s t ∧ MemEqOutside (slotRange dst) s t := by
  let dst := sig + BitVec.ofNat 64 (24 * ch)
  let u := storeBranch.res.toState s
  have hsu := symRun_sound storeBranch codeAt_sign_block_1fb8 s hpc
    (by simp [Result.obligs, storeBranch.res, Oblig.all])
  have huPc : u.pc = 0x1fbc#64 := by
    change (if CmpOp.eval .eq (s.getReg .x22) 0#64 then _ else _) = _
    simp [CmpOp.eval, E.eval, hDigits]
  have huReg : RegsPreserved [] s u := SymState.regsPreserved (st := storeBranch.res.st) rfl s _
  have huMem : u.mem = s.mem := rfl
  have huSp : u.getReg .x2 = p := (huReg _ (by decide)).trans hSp
  have huOffset : u.getReg .x21 = BitVec.ofNat 64 (24 * ch) := (huReg _ (by decide)).trans hOffset
  have huSigBase : u.getMem (p + 24#64) = sig := by simpa only [MachineState.getMem, huMem] using hSigBase
  have huDst : u.getMem (u.getReg .x2 + 24#64) + u.getReg .x21 = dst := by
    rw [huSp, huSigBase, huOffset]
  have hvalid (k : Nat) (hk : k ≤ 2) : accessValid (dst + BitVec.ofNat 64 (8 * k)) 8 = true := by
    have ha : dst.toNat % 8 = 0 := hSig.2.1
    have hh : dst.toNat + 24 ≤ MEMORY_BYTES := hSig.2.2
    apply accessValid_of_nat <;> rw [address_toNat dst _ (by omega)] <;> omega
  have ho : storeNode.res.obligs u := by
    apply (Oblig.all_iff u _).mpr
    intro o ho
    simp only [storeNode.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, huDst, huSp, huOffset, huSigBase]
    all_goals first
      | exact word_valid p hp 24 (by decide) (by decide)
      | exact word_valid p hp 56 (by decide) (by decide)
      | exact word_valid p hp 64 (by decide) (by decide)
      | exact word_valid p hp 72 (by decide) (by decide)
      | simpa only [show BitVec.ofNat 64 (8 * 0) = 0#64 by decide, BitVec.add_zero] using hvalid 0 (by decide)
      | exact hvalid 1 (by decide)
      | exact hvalid 2 (by decide)
  let v := storeNode.res.toState u
  have huv := symRun_sound storeNode codeAt_sign_block_1fbc u huPc ho
  have hvReg : RegsPreserved storeClobbers u v :=
    SymState.regsPreserved (st := storeNode.res.st) rfl u _
  obtain ⟨h0, h1, h2⟩ := hNode
  change s.getMem (p + 56#64) = _ at h0
  rw [show target p + 8#64 = p + 64#64 by change (p + 56#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl] at h1
  rw [show target p + 16#64 = p + 72#64 by change (p + 56#64) + 16#64 = _; rw [BitVec.add_assoc]; rfl] at h2
  have hAdd (x y : Word) : dst + x = dst + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (dst + ·)⟩
  have hvSlot : SlotAt v dst node := by
    have he0 : u.getMem (p + 56#64) = _ := h0
    have he1 : u.getMem (p + 64#64) = _ := h1
    have he2 : u.getMem (p + 72#64) = _ := h2
    have hDst : sig + BitVec.ofNat 64 (24 * ch) = dst := rfl
    simp (config := {decide := true}) [SlotAt, v, Result.toState_getMem, storeNode.res, Addr.eval, E.eval,
      memEval, BinOp.eval, huSp, huOffset, huSigBase, hDst, hAdd, he0, he1, he2]
  have hvMem : MemEqOutside (slotRange dst) u v := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (dst.toNat, dst.toNat + 24) (by simp)
    rw [he] at hout
    simp only [storeNode.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, huDst, huSp, huOffset, huSigBase] at hout
    all_goals
      have hh : dst.toNat + 24 ≤ MEMORY_BYTES := hSig.2.2
      have hDst : sig + BitVec.ofNat 64 (24 * ch) = dst := rfl
      simp only [hDst, Prod.fst, Prod.snd] at hout
      first
        | rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, address_toNat dst 0 (by omega)] at hout
        | rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, address_toNat dst 8 (by omega)] at hout
        | rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, address_toNat dst 16 (by omega)] at hout
      omega
  let t := prefixBranch.res.toState v
  have hvt := symRun_sound prefixBranch codeAt_sign_block_1fdc v rfl
    (by simp [Result.obligs, prefixBranch.res, Oblig.all])
  have htReg : RegsPreserved [] v t := SymState.regsPreserved (st := prefixBranch.res.st) rfl v _
  have htMem : t.mem = v.mem := rfl
  refine ⟨t, (hsu.trans huv).trans hvt, ?_, by simpa only [SlotAt, MachineState.getMem, htMem] using hvSlot,
    (huReg.trans hvReg (by simp) (fun _ x => x)).trans htReg (fun _ x => x) (by simp), ?_⟩
  · change (if CmpOp.eval .ne (v.getReg .x19) 0#64 then _ else _) = _
    rw [hvReg .x19 (by decide), huReg .x19 (by decide)]
    simp only [CmpOp.eval, E.eval, bne_iff_ne, hMode]
  · intro a ha
    have hmem : t.getMem a = v.getMem a := by simp only [MachineState.getMem, htMem]
    exact hmem.trans ((hvMem a ha).trans (by simp only [MachineState.getMem, huMem]))

shrincs_block secondSetup := symRun {} sign_block_1fe0 0x1fe0#64 15

abbrev secondSetupClobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

theorem second (s : MachineState) (p hdr tree : Word) (split last : Nat) (node : NodeC)
    (hp : StackValid p) (hpc : s.pc = 0x1fe0#64) (hsp : s.getReg .x2 = p)
    (hHdr : s.getReg .x27 = hdr) (hTree : s.getReg .x8 = tree)
    (hLast : s.getReg .x23 = BitVec.ofNat 64 last)
    (hSplit : s.getReg .x26 = BitVec.ofNat 64 split) (hStride : s.getReg .x25 = 0x100000000#64)
    (hNode : SlotAt s (target p) node) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x201c#64 ∧
      Args t (source p) (target p) p hdr 0x100000000#64 tree split last node ∧
      RegsPreserved secondSetupClobbers s t ∧ MemEqOutside (writes p) s t := by
  let t := secondSetup.res.toState s
  have ho : ∀ o ∈ secondSetup.res.st.obl, o.holds s := by
    intro o ho
    simp only [secondSetup.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, hsp]
    all_goals first
      | exact word_valid p hp 32 (by decide) (by decide)
      | exact word_valid p hp 40 (by decide) (by decide)
      | exact word_valid p hp 48 (by decide) (by decide)
      | exact word_valid p hp 56 (by decide) (by decide)
      | exact word_valid p hp 64 (by decide) (by decide)
      | exact word_valid p hp 72 (by decide) (by decide)
  have hs := symRun_sound secondSetup codeAt_sign_block_1fe0 s hpc ((Oblig.all_iff s _).mpr ho)
  have hSlot : SlotAt t (source p) node := by
    have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    obtain ⟨h0, h1, h2⟩ := hNode
    simp only [target, BitVec.add_assoc] at h0 h1 h2
    change s.getMem (p + 64#64) = _ at h1
    change s.getMem (p + 72#64) = _ at h2
    simp (config := {decide := true}) [SlotAt, t, Result.toState_getMem, secondSetup.res, Addr.eval, E.eval,
      memEval, BinOp.eval, hsp, BitVec.add_assoc, hAdd, h0, h1, h2]
  refine ⟨t, hs, rfl, rfl,
    ⟨congrArg (· + 32#64) hsp, congrArg (· + 56#64) hsp, hsp, hHdr, hTree, hStride, hSplit, hLast, hSlot⟩,
    SymState.regsPreserved (st := secondSetup.res.st) rfl s _, ?_⟩
  have hh := hp.2.2
  apply SymState.memEqOutside
  intro kv hk a ha he
  have hout := ha (p.toNat + 32, p.toNat + 56) (by simp [writes])
  rw [he] at hout
  simp only [secondSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;>
    simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
      MEMORY_BYTES] at * <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned
