import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsGuard

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel (width shape)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
open private result dest path leaf_regs no_guard from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead

private theorem guard_base (d : HMsgDecoded) (r : Fin 12) :
    roundHeader d r + leafBits d r + 4#64 = w0BgsGuard r.val (owner d r) (leaf d r) 0 := by
  have hr := r.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  have hl := leaf_lt d r
  change _ + lo 4 = _
  rw [roundHeader, leafBits, bv_ofNat_add, bv_ofNat_add, w0BgsGuard,
    Nat.mod_eq_of_lt (by omega : r.val < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hl]
  apply congrArg lo
  omega

private theorem guard_hdr (d : HMsgDecoded) (r : Fin 12) (i : Nat) (hi : i < 32) :
    header (w0BgsGuard r.val (owner d r) (leaf d r) 0) 0x1000000#64 i =
      w0BgsGuard r.val (owner d r) (leaf d r) i := by
  change lo (2 ^ 24) * lo i + w0BgsGuard r.val (owner d r) (leaf d r) 0 = _
  rw [w0BgsGuard, ← BitVec.ofNat_mul, bv_ofNat_add, w0BgsGuard, Nat.mod_eq_of_lt hi]
  apply congrArg lo
  omega

private theorem guard_ideal (d : HMsgDecoded) (r : Fin 12) (i n : Nat)
    (hi : i + n ≤ 12) (node : NodeC) :
    VerifyBgsRound.chain (fun j => VerifyChainQuery.request
      (header (w0BgsGuard r.val (owner d r) (leaf d r) 0) 0x1000000#64 j) (tree d)) i node n =
    VerifyBgsRound.chain (fun j x => reqBgsGuard r.val (owner d r) (leaf d r) j (tree d) x)
      i node n := by
  induction n generalizing i node with
  | zero => simp only [VerifyBgsRound.chain]
  | succ n ih =>
    simp only [VerifyBgsRound.chain, guard_hdr d r i (by omega)]
    have he := funext (fun a : BitVec 256 => ih (i + 1) (by omega) (loNodeC a))
    rw [he]
    rfl

private theorem guard_args (s : MachineState) (d : HMsgDecoded) (sig : Sig)
    (r : Fin 12) (child : NodeC) (hs : Saved s) (hc : Cursor s r child) (hd : At s d)
    (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) (hg : guarded r = true) :
    let t := (result r).toState s
    let cap := rowCap r.val (depth r)
    let dig := digit d r (depth r)
    ChainArgs t 0 0x1f0c#64 (w0BgsGuard r.val (owner d r) (leaf d r) 0)
      0x1000000#64 (tree d) (cap - dig) dig (guardNode sig r) := by
  dsimp only
  have hg' : r = 5 ∨ r = 11 := by simpa [guarded, Bool.or_eq_true] using hg
  have ho := owner_byte s d r (hd.round r)
  have hl := leaf_byte s d r (hd.round r)
  have hidx : depth r < width (shape r.val) := by rw [width_eq, hg]; simp
  have hi : depth r < 5 := by fin_cases r <;> decide
  have hb := digit_byte s d r (depth r) hidx (hd.round r)
  have hcap : rowCap r.val (depth r) ≤ 12 := cap_le r ⟨depth r, hi⟩
  have hle := digit_le d r (depth r) hidx
  have hn := hw.chains (nodeIndex r 0)
  have hh : ((result r).toState s).getReg .x12 =
      literalHeader d r + leafBits d r + 4#64 := by
    have hexpr : ((result r).toState s).getReg .x12 =
        ((((s.getByte (VerifyAccBgsDecodeRoundHead.ownerAddr r.val)).zeroExtend 64 <<< 12) |||
          lo (256 * r.val)) +
          ((s.getByte (VerifyAccBgsDecodeRoundHead.leafAddr r.val)).zeroExtend 64 <<< 20)) + 4#64 := by
      rcases hg' with rfl | rfl <;> rfl
    rw [hexpr, ho, hl, leaf_bits]
    rfl
  have hskip : ((result r).toState s).getReg .x15 =
      lo (rowCap r.val (depth r)) -
        (s.getByte (VerifyAccBgsDecodeDigit.digitAddr r.val (depth r))).zeroExtend 64 := by
    rcases hg' with rfl | rfl <;> rfl
  have hp := (path s r child hc hs hr).2.2.2.1
  simp only [dest, hg, if_true] at hp
  refine ⟨hp, (path s r child hc hs hr).2.2.2.2.1, ?_, ?_, ?_,
    by rw [hh, round_header, guard_base], ?_, ?_, ?_, ?_, ?_⟩
  · rcases hg' with rfl | rfl <;> rfl
  · rcases hg' with rfl | rfl <;> rfl
  · rcases hg' with rfl | rfl <;> rfl
  · rcases hg' with rfl | rfl <;> exact hd.pos
  · rcases hg' with rfl | rfl <;> rfl
  · rw [hskip, hb, bv_ofNat_sub hle (hcap.trans_lt (by decide))]
  · rw [Nat.sub_add_cancel hle]
    rcases hg' with rfl | rfl <;> rfl
  · rcases hg' with rfl | rfl <;> exact hn


shrincs_block guardReturn := pathRun {} verifyImage 0x1f44#64 2 0x1f0c#64 SymState.init

def guardCount (d : HMsgDecoded) (r : Fin 12) : Nat :=
  if guarded r then digit d r (depth r) else 0

private theorem LeafRegs.of_chain {s t : MachineState} {d : HMsgDecoded} {r : Fin 12} {child : NodeC}
    (h : LeafRegs s d r child) (hm : MemEqOutside VerifyAccBgsChain.ranges s t)
    (hr : RegsPreserved VerifyAccBgsChain.clobbers s t) : LeafRegs t d r child :=
  ⟨(hr _ (by decide)).trans h.round, (hr _ (by decide)).trans h.depthWord,
    (hr _ (by decide)).trans h.last, (hr _ (by decide)).trans h.digitHalf, (hr _ (by decide)).trans h.digitStride,
    (hr _ (by decide)).trans h.leafWord, (hr _ (by decide)).trans h.header, (hr _ (by decide)).trans h.treePtr,
    (hm _ (by decide)).trans h.capPtr, (hm _ (by decide)).trans h.sigOffset, (hm _ (by decide)).trans h.leafSlot,
    (hr _ (by decide)).trans h.child0, (hr _ (by decide)).trans h.child1, (hr _ (by decide)).trans h.child2⟩

theorem guard (s : MachineState) (d : HMsgDecoded) (sig : Sig) (r : Fin 12) (child : NodeC)
    (hs : Saved s) (hc : Cursor s r child) (hd : At s d)
    (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) :
    SimRun verifyImage s (guardProgram d sig r) 530
      (fun t g c => t.pc = 0x1f44#64 ∧ Saved t ∧ LeafRegs t d r child ∧ SlotAt t guardOut g ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 122 + 173 * guardCount d r ∧
        c.blocks = guardCount d r ∧ c.calls = guardCount d r) := by
  let u := (result r).toState s
  obtain ⟨hstep, hsteps, hcycles, hpc, hsp, hmem⟩ := path s r child hc hs hr
  have hleaf := leaf_regs s d r child hc hd
  cases hg : guarded r with
  | false =>
    simp only [guardProgram, guardCount, hg, Bool.false_eq_true, if_false, if_true]
    refine (SimRun.of_steps_val zeroNodeC hstep).conseq (by omega) ?_
    rintro t g c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa [dest, hg] using hpc, hs.of_frame hmem hsp, hleaf,
      no_guard s r hg, hmem, by change (result r).cycles ≤ _; omega, rfl, rfl⟩
  | true =>
    let n := digit d r (depth r)
    let cap := rowCap r.val (depth r)
    have hidx : depth r < width (shape r.val) := by rw [width_eq, hg]; simp
    have hj : depth r < 5 := by fin_cases r <;> decide
    have hn : n ≤ cap := digit_le d r _ hidx
    have hb : cap ≤ 12 := cap_le r ⟨depth r, hj⟩
    have hlo : (w0BgsGuard r.val (owner d r) (leaf d r) 0).toNat +
        (0x1000000#64 : Word).toNat * (cap - n + n) < 2 ^ 60 := by
      rw [Nat.sub_add_cancel hn]
      have h₀ := Nat.mod_lt r.val (by decide : 0 < 16)
      have h₁ := Nat.mod_lt (owner d r) (by decide : 0 < 256)
      have h₂ := Nat.mod_lt (leaf d r) (by decide : 0 < 16)
      simp only [w0BgsGuard, BitVec.toNat_ofNat]
      change (4 + 2 ^ 8 * (r.val % 16) + 2 ^ 12 * (owner d r % 256) +
        2 ^ 20 * (leaf d r % 16)) % 2 ^ 64 + 16777216 * cap < 2 ^ 60
      omega
    have h := call_chain (guard_args s d sig r child hs hc hd hw hr hg) (by decide) (by omega) hlo
    rw [guard_ideal d r _ _ (by omega)] at h
    simp only [guardProgram, guardCount, hg, Bool.false_eq_true, if_false, if_true]
    let Post := fun t g (c : ExecCost) =>
      t.pc = 0x1f44#64 ∧ Saved t ∧ LeafRegs t d r child ∧ SlotAt t guardOut g ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 122 + 173 * n ∧ c.blocks = n ∧ c.calls = n
    refine ((SimRun.steps_then hstep h).then_steps_var (M := 1) (Q := Post) ?_).conseq (by omega) ?_
    · rintro t a c ⟨c', ⟨htPc, htSlot, htR, htM, htCy, htB, htC⟩, _, rfl⟩ _
      let z := guardReturn.res.toState t
      have hh := (pathRun_sound {} verifyImage 0x1f44#64 t 2 0x1f0c#64 SymState.init
        guardReturn.res guardReturn (by simp [guardReturn.res])).1
      rw [show SymState.init.toState t 0x1f0c#64 = t by
        refine MachineState.ext' ?_ rfl rfl htPc.symm rfl rfl rfl rfl
        funext reg
        cases reg <;> rfl] at hh
      have hr' : RegsPreserved [] t z := SymState.regsPreserved (st := guardReturn.res.st) rfl t _
      have hmem' : MemEqOutside bodyRanges s z := hmem.trans (chain_frame htM)
      have hsp' : z.getReg .x2 = stack := (hr' _ (by decide)).trans ((htR _ (by decide)).trans hsp)
      refine ⟨1, 1, z, le_rfl, hh, rfl, hs.of_frame hmem' hsp', ?_, htSlot, hmem', ?_, ?_, ?_⟩
      · exact LeafRegs.of_chain hleaf (fun a ha => htM a ha) (fun reg hreg =>
          (hr' reg (by simp)).trans (htR reg hreg))
      · simp only [ExecCost.add]; omega
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using htB
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using htC
    · exact fun _ _ _ h _ => h

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsGuard
