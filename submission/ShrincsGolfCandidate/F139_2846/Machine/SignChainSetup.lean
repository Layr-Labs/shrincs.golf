import ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
import ShrincsGolfCandidate.F139_2846.Machine.SignChainLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignChainSetup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
open ShrincsGolfCandidate.F139_2846.Machine.SignChainQuery (Padded)

set_option maxRecDepth 8000

private def prepare := sign_block_320c.take 11
private def finish := (sign_block_320c.drop 11).take 5

shrincs_block prepareBlock := symRun {} prepare 0x320c#64 12
shrincs_block finishBlock := symRun {} finish 0x3238#64 6

/-- Execute the stores and counter multiplication before reading the node. -/
theorem prepare_steps (s : MachineState) (sp : Word)
    (hp : s.pc = 0x320c#64) (hsp : s.getReg .x2 = sp)
    (hv : accessValid (saved sp) 8 = true) :
    Steps signImage s 11 14 (prepareBlock.res.toState s) := by
  have hc : CodeAt signImage 0x320c#64 prepare :=
    Base.CodeAt.sub codeAt_sign_block_320c 0 11 (by decide)
  have ho : prepareBlock.res.obligs s := by
    simpa only [Result.obligs, prepareBlock.res, Oblig.all, Bool.and_true, Oblig.holds, Addr.eval,
      E.eval, hsp] using hv
  exact symRun_sound prepareBlock hc s hp ho

/-- Read the input node's bit, set the remaining-step counter, and select
    the HASH output buffer before entering the nonempty chain loop. -/
theorem finish_query (s : MachineState) (p header stride tree offset counter : Word)
    (node : ShrincsGolfCandidate.F139_2846.Requests.NodeC)
    (hpc : s.pc = 0x3238#64) (hread : accessValid (p + 16#64) 8 = true)
    (hp : s.getReg .x17 = p) (hreq : s.getReg .x7 = 0x1000#64)
    (ha : s.getReg .x12 = header) (hb : s.getReg .x11 = offset) (hc : s.getReg .x14 = stride)
    (hd : s.getReg .x16 - s.getReg .x15 = counter)
    (hslot : KeygenChainStep.SlotAt s p node) (hpad : Padded s tree) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x324c#64 ∧
      SignChainLoop.LoopState t p (offset + header) stride tree counter node ∧
      RegsPreserved [.x10, .x12, .x13, .x15, .x16] s t ∧ t.mem = s.mem := by
  let t := finishBlock.res.toState s
  have hcode : CodeAt signImage 0x3238#64 finish :=
    Base.CodeAt.sub codeAt_sign_block_320c 11 5 (by decide)
  have ho : finishBlock.res.obligs s := by
    simpa only [Result.obligs, finishBlock.res, Oblig.all, Bool.and_true, Oblig.holds, Addr.eval,
      E.eval, hp] using hread
  refine ⟨t, symRun_sound finishBlock hcode s hpc ho, rfl,
    ⟨hp, hreq, ?_, rfl, hc, ?_, hd, hslot, ?_, hpad⟩,
    SymState.regsPreserved (st := finishBlock.res.st) rfl s _, rfl⟩
  · change s.getReg .x7 + 384#64 = _
    rw [hreq]
    rfl
  · change s.getReg .x11 + s.getReg .x12 = _
    rw [ha, hb]
  · change s.getMem (s.getReg .x17 + 16#64) = _
    rw [hp]
    exact hslot.2.2

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev setupClobbers : List Reg := [.x2, .x7, .x10, .x11, .x12, .x13, .x15, .x16]

abbrev setupRanges (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), savedRange sp]

private theorem prepareMem (s : MachineState) (a sp : Word) (hs : s.getReg .x2 = sp) :
    (prepareBlock.res.toState s).getMem a =
      if a = 0x1038#64 then 0#64 else if a = 0x1030#64 then 0#64 else
      if a = 0x1028#64 then 0#64 else if a = 0x1020#64 then 0#64 else
      if a = 0x1008#64 then s.getReg .x13 else
      if a = saved sp then s.getReg .x8 else s.getMem a := by
  simp only [Result.toState_getMem, prepareBlock.res, memEval, Addr.eval, E.eval, hs, saved]

private theorem notAt {a w : Word} {lo hi : Nat}
    (hout : a.toNat < lo ∨ hi ≤ a.toNat) (hl : lo ≤ w.toNat) (hh : w.toNat < hi) :
    a ≠ w := fun he =>
  let eq := congrArg BitVec.toNat he
  hout.elim (fun h => (Nat.not_lt_of_ge hl) (eq ▸ h))
    (fun h => (Nat.not_le_of_lt hh) (eq ▸ h))

private def savedAddress : Addr := ⟨some (.reg .x2), 0xfffffffffffffff8#64⟩

private def insideRequest (a : Addr) : Bool :=
  a.base.isNone && decide (0x1000 ≤ a.off.toNat ∧ a.off.toNat < 0x1040)

private theorem writesValid :
    prepareBlock.res.st.mem.all (fun kv => insideRequest kv.1 || kv.1.beq savedAddress) = true := rfl

private theorem scratchOutside (s : MachineState) (sp a : Word) (hs : s.getReg .x2 = sp)
    (h : ∀ r ∈ setupRanges sp, a.toNat < r.1 ∨ r.2 ≤ a.toNat)
    (kv : Addr × E) (hk : kv ∈ prepareBlock.res.st.mem) : a ≠ kv.1.eval s := by
  have hv := List.all_eq_true.mp writesValid kv hk
  simp only [Bool.or_eq_true] at hv
  rcases hv with hr | hs'
  · obtain ⟨hb, hBounds⟩ := (Bool.and_eq_true _ _).mp hr
    have hBase : kv.1.base = none := by simpa using hb
    have hEval : kv.1.eval s = kv.1.off := by simp only [Addr.eval, hBase]
    have hOut : a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat :=
      h (0x1000, 0x1040) (List.mem_cons_self ..)
    have hRange : 0x1000 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x1040 := of_decide_eq_true hBounds
    rw [hEval]
    exact notAt hOut hRange.1 hRange.2
  · have hEval : kv.1.eval s = saved sp := by
      rw [Addr.beq_eq hs']
      change s.getReg .x2 + 0xfffffffffffffff8#64 = saved sp
      rw [hs]
    have hOut : a.toNat < (saved sp).toNat ∨ (saved sp).toNat + 8 ≤ a.toNat :=
      h (savedRange sp) (List.mem_cons.mpr (.inr (List.mem_cons_self ..)))
    rw [hEval]
    exact notAt hOut le_rfl (Nat.lt_add_of_pos_right (by decide : 0 < 8))

private theorem prepareFrame (s : MachineState) (sp : Word) (hs : s.getReg .x2 = sp) :
    MemEqOutside (setupRanges sp) s (prepareBlock.res.toState s) :=
  SymState.memEqOutside (st := prepareBlock.res.st) s _ fun kv hk a ha =>
    scratchOutside s sp a hs ha kv hk

private theorem slotFrame (s t : MachineState) (p sp : Word) (node : NodeC)
    (hp : SlotValid p) (hsep : (saved sp).toNat < p.toNat ∨ p.toNat + 24 ≤ (saved sp).toNat)
    (ha : (saved sp).toNat % 8 = 0) (hm : MemEqOutside (setupRanges sp) s t)
    (hn : SlotAt s p node) : SlotAt t p node := by
  have he (j : Fin 3) : t.getMem (p + BitVec.ofNat 64 (8 * j.val)) =
      s.getMem (p + BitVec.ofNat 64 (8 * j.val)) := by
    apply hm
    intro r hr
    have hj := j.isLt
    have ⟨hl, hal, hh⟩ := hp
    have hmem : MEMORY_BYTES < 2 ^ 64 := by decide
    rw [show (p + BitVec.ofNat 64 (8 * j.val)).toNat = p.toNat + 8 * j.val by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    simp only [setupRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr (by change 0x1040 ≤ _; omega)
    · change _ < (saved sp).toNat ∨ (saved sp).toNat + 8 ≤ _
      rcases hsep with h | h
      · right
        have hdist : (saved sp).toNat + 8 ≤ p.toNat := by omega
        omega
      · exact .inl (by omega)
  have h0 := he 0
  change t.getMem (p + 0#64) = s.getMem (p + 0#64) at h0
  rw [BitVec.add_zero] at h0
  exact ⟨h0.trans hn.1, (he 1).trans hn.2.1, (he 2).trans hn.2.2⟩

private theorem scratchNe (sp : Word) (hlo : 0x1320 ≤ (saved sp).toNat)
    (n : Nat) (hn : n < 0x1040) : saved sp ≠ BitVec.ofNat 64 n := by
  intro h
  have he := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at he
  omega

private theorem keepSaved (s : MachineState) (sp : Word) (hs : s.getReg .x2 = sp)
    (hlo : 0x1320 ≤ (saved sp).toNat) :
    (prepareBlock.res.toState s).getMem (saved sp) = s.getReg .x8 := by
  have hne := scratchNe sp hlo
  rw [prepareMem s _ sp hs, if_neg (hne 0x1038 (by decide)), if_neg (hne 0x1030 (by decide)),
    if_neg (hne 0x1028 (by decide)), if_neg (hne 0x1020 (by decide)), if_neg (hne 0x1008 (by decide)),
    if_pos rfl]

private theorem preparePadding (s : MachineState) (sp tree : Word)
    (hs : s.getReg .x2 = sp) (ht : s.getReg .x13 = tree) (hlo : 0x1320 ≤ (saved sp).toNat) :
    Padded (prepareBlock.res.toState s) tree := by
  have hne := scratchNe sp hlo
  have h0 := Ne.symm (hne 0x1008 (by decide))
  have h1 := Ne.symm (hne 0x1020 (by decide))
  have h2 := Ne.symm (hne 0x1028 (by decide))
  have h3 := Ne.symm (hne 0x1030 (by decide))
  have h4 := Ne.symm (hne 0x1038 (by decide))
  change (0x1008#64 : Word) ≠ saved sp at h0
  change (0x1020#64 : Word) ≠ saved sp at h1
  change (0x1028#64 : Word) ≠ saved sp at h2
  change (0x1030#64 : Word) ≠ saved sp at h3
  change (0x1038#64 : Word) ≠ saved sp at h4
  unfold Padded
  simp (config := {decide := true}) only [prepareMem s _ sp hs, h0, h1, h2, h3, h4, ht,
    if_false, if_true, and_self]

private theorem joinSetup (s u : MachineState) (p sp tree base stride offset counter : Word)
    (node : NodeC) (hs : Steps signImage s 11 14 u)
    (hpc : u.pc = 0x3238#64) (hread : accessValid (p + 16#64) 8 = true)
    (hp : u.getReg .x17 = p) (hreq : u.getReg .x7 = 0x1000#64)
    (ha : u.getReg .x12 = base) (hb : u.getReg .x11 = offset) (hc : u.getReg .x14 = stride)
    (hd : u.getReg .x16 - u.getReg .x15 = counter)
    (hslot : SlotAt u p node) (hpad : Padded u tree)
    (hsp : u.getReg .x2 = sp + 0xfffffffffffffff0#64)
    (hSave : u.getMem (saved sp) = s.getReg .x8)
    (hRegs : RegsPreserved [.x2, .x7, .x10, .x11] s u)
    (hMem : MemEqOutside (setupRanges sp) s u) :
    ∃ t, Steps signImage s 16 19 t ∧ t.pc = 0x324c#64 ∧
      SignChainLoop.LoopState t p (base + offset) stride tree counter node ∧
      t.getReg .x2 = sp + 0xfffffffffffffff0#64 ∧ t.getMem (saved sp) = s.getReg .x8 ∧
      RegsPreserved setupClobbers s t ∧ MemEqOutside (setupRanges sp) s t := by
  obtain ⟨t, hut, htPc, htState, htReg, htMem⟩ :=
    finish_query u p base stride tree offset counter node hpc hread hp hreq ha hb hc hd hslot hpad
  have htState' : SignChainLoop.LoopState t p (base + offset) stride tree counter node := by
    rw [BitVec.add_comm]
    exact htState
  have hsave' : t.getMem (saved sp) = s.getReg .x8 := by
    simpa only [MachineState.getMem, htMem] using hSave
  exact ⟨t, hs.trans hut, htPc, htState', (htReg .x2 (by decide)).trans hsp, hsave',
    hRegs.trans htReg (fun _ x => reg_mem_of_subset (by decide) x)
      (fun _ x => reg_mem_of_subset (by decide) x),
    fun w hw => (show t.getMem w = u.getMem w by simp only [MachineState.getMem, htMem]).trans
      (hMem w hw)⟩

/-- Set the query padding and initial counter for a nonempty signing chain. -/
theorem setup (s : MachineState) (p q sp base stride tree : Word) (start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hsp : accessValid (saved sp) 8 = true)
    (hlo : 0x1320 ≤ (saved sp).toNat)
    (hsep : (saved sp).toNat < p.toNat ∨ p.toNat + 24 ≤ (saved sp).toNat)
    (hlt : start < stop) (hstop : stop ≤ 70) (hpc : s.pc = 0x320c#64)
    (h : Args s p q sp base stride tree start stop node)
    (hi : s.getReg .x17 = p) :
    ∃ t, Steps signImage s 16 19 t ∧ t.pc = 0x324c#64 ∧
      SignChainLoop.LoopState t p (base + stride * BitVec.ofNat 64 start) stride tree
        (BitVec.ofNat 64 (stop - start)) node ∧
      t.getReg .x2 = sp + 0xfffffffffffffff0#64 ∧ t.getMem (saved sp) = s.getReg .x8 ∧
      RegsPreserved setupClobbers s t ∧ MemEqOutside (setupRanges sp) s t := by
  let u := prepareBlock.res.toState s
  have hsu := prepare_steps s sp hpc h.stack hsp
  have huFrame := prepareFrame s sp h.stack
  have hpad : Padded u tree := preparePadding s sp tree h.stack h.tree hlo
  have ha : (saved sp).toNat % 8 = 0 := by
    have hs := hsp
    simp only [accessValid, Bool.and_eq_true] at hs
    exact of_decide_eq_true hs.2
  have hslot := slotFrame s u p sp node hp hsep ha huFrame h.slot
  have hv : accessValid (p + 16#64) 8 = true := by
    have ⟨_, hal, hb⟩ := hp
    have hmem : MEMORY_BYTES < 2 ^ 64 := by decide
    apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hshift : ((BitVec.ofNat 64 start <<< 32) >>> 32) = BitVec.ofNat 64 start := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ 32 (by decide)]
    simp only [bv_ofNat_toNat_of_lt (show start < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hoff : u.getReg .x11 = stride * BitVec.ofNat 64 start := by
    change s.getReg .x14 * ((s.getReg .x15 <<< 32) >>> 32) = _
    rw [h.stride, h.start, hshift]
  have hcounter : u.getReg .x16 - u.getReg .x15 = BitVec.ofNat 64 (stop - start) := by
    change s.getReg .x16 - s.getReg .x15 = _
    rw [h.stop, h.start, bv_ofNat_sub (by omega) (by omega)]
  have huReg : RegsPreserved [.x2, .x7, .x10, .x11] s u :=
    SymState.regsPreserved (st := prepareBlock.res.st) rfl s _
  have huSp : u.getReg .x2 = sp + 0xfffffffffffffff0#64 :=
    congrArg (· + 0xfffffffffffffff0#64) h.stack
  exact joinSetup s u p sp tree base stride _ _ node hsu rfl hv hi rfl h.header hoff h.stride
    hcounter hslot hpad huSp (keepSaved s sp h.stack hlo) huReg huFrame

end ShrincsGolfCandidate.F139_2846.Machine.SignChainSetup
