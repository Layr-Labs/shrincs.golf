import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.SignVmFts
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmPrep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.SignVmFts
open ShrincsGolfCandidate.S2769.Machine.Mid
open ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open ShrincsGolfCandidate.S2769.Machine.Mid.Sign.RvsPrep
open ShrincsGolfCandidate.S2769.PairedVerify (Item signRounds)
open ShrincsGolfCandidate.S2769.Machine.FtsSignP (uLog_mem nCap nOwners_cap)
private abbrev DigMem := ShrincsGolfCandidate.S2769.Machine.Mid.DigMem
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
def sEmitCode : List (BitVec 32) := cutP 50 33 ++ [0x00008067#32]
theorem sEmitCode_length : sEmitCode.length = 34 := rfl
def prepareCodeVm (sEmitPC : Word) : List (BitVec 32) :=
  prepareCode.take 50 ++ [callNativeWord sEmitPC, 0x0840006f#32] ++
    List.replicate 31 19#32 ++ prepareCode.drop 83
theorem prepareCodeVm_length (sEmitPC : Word) : (prepareCodeVm sEmitPC).length = 424 := by
  simp [prepareCodeVm, prepare_length]
def maskCostVm (mask g : Nat) : Nat :=
  if mask.testBit (smClass (g % 512)) then 18175 else 12994
def maskSumVm (mask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => maskCostVm mask i + maskSumVm mask n (i + 1)
private theorem maskSumVm_add (mask a b i : Nat) :
    maskSumVm mask (a + b) i = maskSumVm mask a i + maskSumVm mask b (i + a) := by
  induction a generalizing i with
  | zero => simp [maskSumVm]
  | succ a ih =>
    rw [Nat.succ_add, maskSumVm, maskSumVm, ih (i + 1), show i + 1 + a = i + (a + 1) by omega, ← Nat.add_assoc]
private theorem maskSumVm_shift512 (mask n i : Nat) :
    maskSumVm mask n (i + 512) = maskSumVm mask n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [maskSumVm, maskCostVm, Nat.add_mod_right]
    rw [show i + 512 + 1 = (i + 1) + 512 by omega, ih (i + 1)]
private theorem maskSumVm_vals :
    maskSumVm 0xff 512 0 = 9305600 ∧
    maskSumVm 0x7f 512 0 = 9165713 ∧
    maskSumVm 0xd7 512 0 = 8839310 ∧
    maskSumVm 0x3f 512 0 = 8932568 ∧
    maskSumVm 0x17 512 0 = 8466278 := by decide +kernel
def rowKVm (r : Nat) : Nat :=
  if r = 0 then 90
  else if r = 14 then 6485000
  else if r = 1 then 18333000
  else if r = 2 then 8841000
  else if r = 3 ∨ r = 7 ∨ r = 11 then 8935000
  else if r = 6 ∨ r = 10 then 8468000
  else 9308000
abbrev PaVm (im : Image) (sEmitPC : Word) : Prop :=
  CodeAt im 0x5614 (prepareCodeVm sEmitPC)
def origPrep : Image := shadowImg 0x5614 prepareCode
theorem origPrep_pa : Pa origPrep :=
  shadowImg_codeAt 0x5614 prepareCode (by decide) (by decide) (by rw [prepare_length]; decide)
theorem PaVm.sub_lo {im : Image} {sEmitPC : Word} (h : PaVm im sEmitPC) (i n : Nat) (hn : i + n ≤ 50) :
    CodeAt im (pcP i) (cutP i n) := by
  have hsub := CodeAt.sub h i n (by rw [prepareCodeVm_length]; omega)
  have heq : ((prepareCodeVm sEmitPC).drop i).take n = cutP i n := by
    unfold prepareCodeVm cutP
    simp only [List.append_assoc]
    rw [List.drop_append, List.take_append_of_le_length (by simp [prepare_length]; omega),
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at hsub
theorem PaVm.sub_hi {im : Image} {sEmitPC : Word} (h : PaVm im sEmitPC) (i n : Nat)
    (hlo : 83 ≤ i) (hn : i + n ≤ 424) : CodeAt im (pcP i) (cutP i n) := by
  have hsub := CodeAt.sub h i n (by rw [prepareCodeVm_length]; omega)
  have heq : ((prepareCodeVm sEmitPC).drop i).take n = cutP i n := by
    unfold prepareCodeVm cutP
    have hlen : (prepareCode.take 50 ++ [callNativeWord sEmitPC, 0x0840006f#32] ++
        List.replicate 31 19#32).length = 83 := by simp [prepare_length]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; omega), List.nil_append, hlen, List.drop_drop]
    congr 2; omega
  rwa [heq] at hsub
theorem PaVm.call_at {im : Image} {sEmitPC : Word} (h : PaVm im sEmitPC)
    (hpos : 0 < sEmitPC.toNat) (hlt : sEmitPC.toNat < 0x8000) (hal : sEmitPC.toNat % 4 = 0) :
    CallNativeAt im (pcP 50) sEmitPC := by
  refine ⟨?_, hpos, hlt, hal⟩
  have hsub := CodeAt.sub h 50 1 (by rw [prepareCodeVm_length]; decide)
  have heq : ((prepareCodeVm sEmitPC).drop 50).take 1 = [callNativeWord sEmitPC] := by
    unfold prepareCodeVm
    have hlen : (prepareCode.take 50).length = 50 := by simp [prepare_length]
    simp only [List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen]
    rfl
  rwa [heq] at hsub
theorem PaVm.jmp_at {im : Image} {sEmitPC : Word} (h : PaVm im sEmitPC) :
    CodeAt im (pcP 51) [0x0840006f#32] := by
  have hsub := CodeAt.sub h 51 1 (by rw [prepareCodeVm_length]; decide)
  have heq : ((prepareCodeVm sEmitPC).drop 51).take 1 = [0x0840006f#32] := by
    unfold prepareCodeVm
    have hlen : (prepareCode.take 50).length = 50 := by simp [prepare_length]
    simp only [List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen]
    rfl
  rwa [heq] at hsub
theorem pavSafe {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold VM_LO MEMORY_BYTES at *; omega) (Or.inl (by unfold VM_LO at *; omega))
open Lean.Parser.Tactic in
macro "pevSafe " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [obligsSafe, obligAllSafe, obligHoldsSafe, Result.toState_getReg, Result.toState_pc,
    Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])
theorem pblk_pair_lo {cfg : Config} {i k f : Nat} {r : Result}
    (hr : symRun cfg (cutP i k) (pcP i) f = some r)
    {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC) (hk : i + k ≤ 50 := by decide)
    {s : MachineState} (hpc : s.pc = pcP i) (ho : obligsSafe r s)
    (hcs : symRunConstSafe cfg (cutP i k) (pcP i) f SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.toState s) ∧ Steps origPrep s r.steps r.cycles (r.toState s) :=
  symRun_pair hr (hc.sub_lo i k hk) (origPrep_pa.sub i k (by omega)) s hpc ho hcs
theorem pblk_pair_hi {cfg : Config} {i k f : Nat} {r : Result}
    (hr : symRun cfg (cutP i k) (pcP i) f = some r)
    {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC) (hlo : 83 ≤ i := by decide)
    (hk : i + k ≤ 424 := by decide)
    {s : MachineState} (hpc : s.pc = pcP i) (ho : obligsSafe r s)
    (hcs : symRunConstSafe cfg (cutP i k) (pcP i) f SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.toState s) ∧ Steps origPrep s r.steps r.cycles (r.toState s) :=
  symRun_pair hr (hc.sub_hi i k hlo hk) (origPrep_pa.sub i k hk) s hpc ho hcs
def PRunVm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (s : MachineState) {α : Type}
    (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  VmRun E s p K (fun t a c => P t a ∧ Cost c K B)
section PRunVmOps
variable {hostIm guestIm : Image} {retPC enterPC : Word}
variable {E : VmEngine hostIm guestIm retPC enterPC}
variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}
theorem PRunVm.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop}
    (h : PRunVm E s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    PRunVm E s p K' B' Q :=
  VmRun.conseq h hK fun t a c ⟨h1, h2, h3⟩ _ =>
    ⟨hP t a h1, by omega, by omega⟩
theorem PRunVm.ret {a : α} {P : MachineState → α → Prop} (h : P s a) :
    PRunVm E s (pure a) 0 0 P :=
  (VmRun.of_steps_val a (SafeSteps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, h1, h2, h3, _⟩ := hc
    exact ⟨h, by unfold Cost; exact ⟨by omega, by omega⟩⟩
theorem PRunVm.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k cyc : Nat}
    (hs : SafeSteps guestIm s k cyc t) (h : PRunVm E t p K B P) :
    PRunVm E s p (30 * k + K) B P :=
  (VmRun.steps_then hs h).conseq le_rfl fun u a c' hc _ => by
    obtain ⟨c0, c1, h0s, h0c, h0b, _, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, h0b, Nat.zero_add] at *; omega,
      by simp only [ExecCost.add, h0b, Nat.zero_add] at *; omega⟩
theorem PRunVm.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : PRunVm E s p K B P) (h' : ∀ t a, P t a → PRunVm E t (f a) K' B' Q) :
    PRunVm E s (p >>= f) (K + K') (B + B') Q :=
  (VmRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ Cost c K' B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩
theorem PRunVm.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {M : Nat}
    (h : PRunVm E s p K B P)
    (h' : ∀ t a, P t a → ∃ u k cyc, k ≤ M ∧ SafeSteps guestIm t k cyc u ∧ Q u a) :
    PRunVm E s p (K + 30 * M) B Q :=
  VmRun.then_steps_var (M := M) h fun t a c ⟨hp, hcc, hcb⟩ _ => by
    obtain ⟨u, k, cyc, hk, hs, hq⟩ := h' t a hp
    exact ⟨k, cyc, u, hk, hs, fun ct hts htc htb _ =>
      ⟨hq, by simp only [ExecCost.add, htb, Nat.add_zero]; omega,
        by simp only [ExecCost.add, htb, Nat.add_zero]; omega⟩⟩
theorem PRunVm.map {p : OracleComp HashSpec α} {P : MachineState → α → Prop} (f : α → β)
    (h : PRunVm E s p K B P) : PRunVm E s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) :=
  (VmRun.map f h).conseq le_rfl fun _ _ _ ⟨a, ⟨h1, h2⟩, h3⟩ _ => ⟨⟨a, h1, h3⟩, h2⟩
theorem PRunVm.seqFromVar {f : Nat → OracleComp HashSpec α} {Kf : Nat → Nat} {n i0 : Nat}
    (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i0 ≤ i → i < i0 + n → as.length = i - i0 → Inv i as u →
      PRunVm E u (f i) (Kf i) B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv i0 [] s) :
    let sumK := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih j => Kf j + ih (j + 1)) n i0
    PRunVm E s (seqM f n i0) sumK (n * B) fun t as => as.length = n ∧ Inv (i0 + n) as t := by
  intro sumK
  have key : ∀ m i as u, i + m = i0 + n → i0 ≤ i → as.length = i - i0 → Inv i as u →
      PRunVm E u (seqM f m i)
        (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih j => Kf j + ih (j + 1)) m i)
        (m * B) fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t := by
    intro m
    induction m with
    | zero =>
      intro i as u hi hi0 hl hI
      obtain rfl : i = i0 + n := by omega
      simp only [Nat.zero_mul]
      exact PRunVm.ret (by simp only [List.append_nil]; exact ⟨by omega, hI⟩)
    | succ m ih =>
      intro i as u hi hi0 hl hI
      have h1 := PRunVm.bind (h i as u hi0 (by omega) hl hI)
        (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih j => Kf j + ih (j + 1)) m (i + 1))
        (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t a ha => by
          have h2 := PRunVm.bind (ih (i + 1) (as ++ [a]) t (by omega) (by omega) (by simp [hl]; omega) ha)
            (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t bs hb =>
              PRunVm.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono le_rfl (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa [sumK] using key n i0 [] s (by omega) le_rfl (by simp) h0
theorem PRunVm.seqFrom {f : Nat → OracleComp HashSpec α} {n i0 : Nat}
    (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i0 ≤ i → i < i0 + n → as.length = i - i0 → Inv i as u →
      PRunVm E u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv i0 [] s) :
    PRunVm E s (seqM f n i0) (n * K) (n * B) fun t as => as.length = n ∧ Inv (i0 + n) as t := by
  have key : ∀ m i as u, i + m = i0 + n → i0 ≤ i → as.length = i - i0 → Inv i as u →
      PRunVm E u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t := by
    intro m
    induction m with
    | zero =>
      intro i as u hi hi0 hl hI
      obtain rfl : i = i0 + n := by omega
      simp only [Nat.zero_mul]
      exact PRunVm.ret (by simp only [List.append_nil]; exact ⟨by omega, hI⟩)
    | succ m ih =>
      intro i as u hi hi0 hl hI
      have h1 := PRunVm.bind (h i as u hi0 (by omega) hl hI)
        (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t a ha => by
          have h2 := PRunVm.bind (ih (i + 1) (as ++ [a]) t (by omega) (by omega) (by simp [hl]; omega) ha)
            (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t bs hb =>
              PRunVm.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n i0 [] s (by omega) le_rfl (by simp) h0
end PRunVmOps
section NativeSEmit
shrincs_block seEmit   := symRun {} (cutP 50 7)  0x1000#64 7
shrincs_block seRead   := symRun {} (cutP 57 4)  0x1000#64 4
shrincs_block seAdd    := symRun {} (cutP 61 17) 0x1000#64 17
shrincs_block seStoreU := symRun {} (cutP 78 4)  0x1000#64 4
shrincs_block seBackE  := symRun {} (cutP 82 1)  0x1000#64 1
private abbrev sEmitClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30]
private theorem se_sub {im : Image} {p : Word} (hc : CodeAt im p sEmitCode) (i n : Nat)
    (hn : i + n ≤ 33) : CodeAt im (p + BitVec.ofNat 64 (4 * i)) (cutP (50 + i) n) := by
  have hsub := CodeAt.sub hc i n (by rw [sEmitCode_length]; omega)
  have heq : ((sEmitCode.drop i).take n) = cutP (50 + i) n := by
    unfold sEmitCode cutP
    rw [List.drop_append, List.take_append_of_le_length (by simp [prepare_length]; omega),
      List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at hsub
private theorem sPair_step_nat {im : Image} {p : Word} (hc : CodeAt im p sEmitCode)
    {s : MachineState} (hpc : s.pc = p + 28#64) {a : Nat}
    (h10 : s.getReg .x10 = W a) (ha8 : a % 8 = 0) (ha : a + 32 ≤ 0x1000000) :
    ∃ t, Steps im s 25 25 t ∧
      t.pc = (if W (a + 16) = s.getReg .x11 then p + 128#64 else p + 28#64) ∧
      t.getReg .x10 = W (a + 16) ∧
      storePair s t (W a) (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t := by
  have st1 := symRun_reloc seRead rfl (se_sub hc 7 4 (by decide)) s hpc (by
    pev [seRead.res, h10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let u := seRead.res.st.toState s (seRead.res.pc.eval s + ((p + 28#64) - 0x1000#64))
  have hupc : u.pc = p + 44#64 := by
    simp only [u, SymState.toState_pc, seRead.res, E.eval]; exact bv_reloc_off p 28 4112 44 rfl
  have ru : RegsPreserved [.x14, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have st2 := symRun_reloc seAdd rfl (se_sub hc 11 17 (by decide)) u hupc trivial
  let v := seAdd.res.st.toState u (seAdd.res.pc.eval u + ((p + 44#64) - 0x1000#64))
  have hvpc : v.pc = p + 112#64 := by
    simp only [v, SymState.toState_pc, seAdd.res, E.eval]; exact bv_reloc_off p 44 4164 112 rfl
  have rv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
  have v10 : v.getReg .x10 = W a := (rv .x10 (by decide)).trans ((ru .x10 (by decide)).trans h10)
  have v11 : v.getReg .x11 = s.getReg .x11 := (rv .x11 (by decide)).trans (ru .x11 (by decide))
  have st3 := symRun_reloc seStoreU rfl (se_sub hc 28 4 (by decide)) v hvpc (by
    pev [seStoreU.res, v10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let t := seStoreU.res.st.toState v (seStoreU.res.pc.eval v + ((p + 112#64) - 0x1000#64))
  have rt : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have hadd : (v.getReg .x7, v.getReg .x29) = rawAddP (readPair s (W a)) (readPair s (W (a + 16))) := by
    have hu14 : u.getReg .x14 = s.getMem (W a) := by
      simp only [u, SymState.toState_getReg, seRead.res, RegFile.get, E.eval, Addr.eval, h10, BitVec.add_zero]
    have hu15 : u.getReg .x15 = s.getMem (W a + 8#64) := by
      simp only [u, SymState.toState_getReg, seRead.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h10]
    have hu16 : u.getReg .x16 = s.getMem (W (a + 16)) := by
      simp only [u, SymState.toState_getReg, seRead.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h10, bv_ofNat_add]
    have hu17 : u.getReg .x17 = s.getMem (W (a + 16) + 8#64) := by
      simp only [u, SymState.toState_getReg, seRead.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h10, bv_ofNat_add]
    simp only [v, SymState.toState_getReg, seAdd.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
      hu14, hu15, hu16, hu17]
    rfl
  refine ⟨t, (st1.trans st2).trans st3, ?_, ?_, fun x => ?_,
    (ru.trans (c := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30]) rv (by decide) (by decide)).trans
      rt (by decide) (by decide)⟩
  · simp only [t, SymState.toState_pc, seStoreU.res, E.eval, BinOp.eval, CmpOp.eval, v10, v11, bv_ofNat_add]
    by_cases e : W (a + 16) = s.getReg .x11
    · simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off p 112 4112 128 rfl
    · simp only [e, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; exact bv_reloc_off p 112 4012 28 rfl
  · simp only [t, SymState.toState_getReg, seStoreU.res, RegFile.get, E.eval, BinOp.eval, v10, bv_ofNat_add]
  · have h1 : v.getReg .x7 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).1 := congrArg Prod.fst hadd
    have h2 : v.getReg .x29 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).2 := congrArg Prod.snd hadd
    simp only [t, SymState.toState_getMem, seStoreU.res, memEval, Addr.eval, E.eval, v10, BitVec.add_zero]
    rw [show v.getMem x = s.getMem x from (SymState.memEq_of_nil rfl u _ x).trans (SymState.memEq_of_nil rfl s _ x), h1, h2]
private theorem sUpdate_loop_nat {im : Image} {p : Word} (hc : CodeAt im p sEmitCode) :
    ∀ (ps : List Pair) {s : MachineState} {a : Nat} {x y : Pair},
    s.pc = p + 28#64 → s.getReg .x10 = W a → s.getReg .x11 = W (a + 16 * (ps.length + 1)) →
    a % 8 = 0 → a + 16 * (ps.length + 2) ≤ 0x1000000 → Cells s a (x :: y :: ps) →
    ∃ t, Steps im s (25 * (ps.length + 1)) (25 * (ps.length + 1)) t ∧ t.pc = p + 128#64 ∧
      Cells t a (updateP (x :: y :: ps)) ∧
      PFr [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] [(a, a + 16 * (ps.length + 1))] s t
  | [], s, a, x, y, hpc, h10, h11, ha8, ha, hcs => by
    obtain ⟨t, st, tp, _, tsp, trg⟩ := sPair_step_nat hc hpc h10 ha8 (by omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = y := hcs.2.1
    rw [hcs.1, hq1] at tsp
    obtain ⟨hr, hm⟩ := storePair_out tsp (by omega)
    have tail := hcs.2.frame (by simp; omega) fun z _ _ => hm z (by simp; omega)
    refine ⟨t, st, ?_, ⟨hr, tail⟩, trg, hm⟩
    rw [tp, h11]; simp
  | b :: ps, s, a, x, y, hpc, h10, h11, ha8, ha, hcs => by
    simp only [List.length_cons] at ha
    obtain ⟨u, st1, up, u10, usp, urg⟩ := sPair_step_nat hc hpc h10 ha8 (by omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = y := hcs.2.1
    rw [hcs.1, hq1] at usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by omega)
    have tail := hcs.2.frame (by simp; omega) fun z _ _ => hm z (by simp; omega)
    have up' : u.pc = p + 28#64 := by
      rw [up, h11, if_neg (by rw [pinj (by simp; omega) (by simp; omega)]; simp)]
    have u11 : u.getReg .x11 = W (a + 16 + 16 * (ps.length + 1)) := by
      rw [urg .x11 (by decide), h11]; congr 1; simp only [List.length_cons]; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sUpdate_loop_nat hc ps up' u10 u11 (by omega) (by omega) tail
    have hst := st1.trans st2
    rw [show 25 + 25 * (ps.length + 1) = 25 * ((b :: ps).length + 1) by simp; omega] at hst
    refine ⟨t, hst, tp, ⟨?_, tc⟩, ?_⟩
    · unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨urg, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, le_rfl, by simp only [List.length_cons]; omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, by omega, by simp only [List.length_cons]; omega⟩))
private theorem sEmit_loop_nat {im : Image} {p : Word} (hc : CodeAt im p sEmitCode) :
    ∀ (n : Nat) {s : MachineState} {a : Nat} {ps : List Pair},
    s.pc = p → s.getReg .x11 = 0x407d0#64 → s.getReg .x12 = W a →
    s.getReg .x13 = W (a + 16 * (n + 1)) → a % 8 = 0 → 0x50000 ≤ a → a + 16 * (n + 1) ≤ 0x60000 →
    ps.length = 126 → Cells s 0x40000 ps →
    ∃ t, Steps im s (7 + 3133 * n) (7 + 3133 * n) t ∧ t.pc = p + 132#64 ∧
      Nodes t a (outputsP (n + 1) ps) ∧ PFr sEmitClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1))] s t
  | 0, s, a, ps, hpc, _, h12, h13, ha8, _, ha, hlen, hcs => by
    obtain ⟨x, y, l, rfl⟩ : ∃ x y l, ps = x :: y :: l := by
      cases ps with | nil => simp at hlen | cons x ps => cases ps with | nil => simp at hlen | cons y l => exact ⟨x, y, l, rfl⟩
    have hc0 : CodeAt im p (cutP 50 7) := by simpa using se_sub hc 0 7 (by decide)
    have st := symRun_reloc seEmit rfl hc0 s hpc (by
      pev [seEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let t := seEmit.res.st.toState s (seEmit.res.pc.eval s + (p - 0x1000#64))
    have hsp : storePair s t (W a) x := fun z => by
      simp only [t, SymState.toState_getMem, seEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    refine ⟨t, st, ?_, ⟨by rw [hr]; rfl, trivial⟩,
      PFr.weaken ⟨SymState.regsPreserved rfl s _, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (0 + 1)), by simp, le_rfl, le_rfl⟩)⟩
    simp only [t, SymState.toState_pc, seEmit.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13, bv_ofNat_add]
    simp only [Nat.zero_add, Nat.mul_one, beq_self_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 p 132
  | n + 1, s, a, ps, hpc, h11, h12, h13, ha8, hlo, ha, hlen, hcs => by
    obtain ⟨x, y, l, rfl⟩ : ∃ x y l, ps = x :: y :: l := by
      cases ps with | nil => simp at hlen | cons x ps => cases ps with | nil => simp at hlen | cons y l => exact ⟨x, y, l, rfl⟩
    have hll : l.length = 124 := by simp at hlen; omega
    have hc0 : CodeAt im p (cutP 50 7) := by simpa using se_sub hc 0 7 (by decide)
    have st1 := symRun_reloc seEmit rfl hc0 s hpc (by
      pev [seEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let u := seEmit.res.st.toState s (seEmit.res.pc.eval s + (p - 0x1000#64))
    have hsp : storePair s u (W a) x := fun z => by
      simp only [u, SymState.toState_getMem, seEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have ru : RegsPreserved [.x10, .x12, .x14, .x15] s u := SymState.regsPreserved rfl s _
    have up : u.pc = p + 28#64 := by
      simp only [u, SymState.toState_pc, seEmit.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13, bv_ofNat_add]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
      exact bv_reloc_pc0 p 28
    have u10 : u.getReg .x10 = 0x40000#64 := rfl
    have u11 : u.getReg .x11 = W (0x40000 + 16 * (l.length + 1)) := by rw [ru .x11 (by decide), h11, hll]
    have u12 : u.getReg .x12 = W (a + 16) := by
      simp only [u, SymState.toState_getReg, seEmit.res, RegFile.get, E.eval, BinOp.eval, h12, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (a + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    have ucs : Cells u 0x40000 (x :: y :: l) :=
      hcs.frame (by rw [hlen]; decide) fun z _ h2 => hm z (by simp; rw [hlen] at h2; omega)
    obtain ⟨v, st2, vp, vcs, fv⟩ := sUpdate_loop_nat hc l up u10 u11 (by decide) (by rw [hll]; decide) ucs
    rw [hll] at st2 fv
    have st3 := symRun_reloc seBackE rfl (se_sub hc 32 1 (by decide)) v vp trivial
    let w := seBackE.res.st.toState v (seBackE.res.pc.eval v + ((p + 128#64) - 0x1000#64))
    have hwpc : w.pc = p := by
      simp only [w, SymState.toState_pc, seBackE.res, E.eval]
      exact (bv_reloc_off p 128 3968 0 rfl).trans (BitVec.add_zero p)
    have fw : PFr [] [] v w := ⟨SymState.regsPreserved rfl v _, fun z _ => SymState.memEq_of_nil rfl v _ z⟩
    have hlen' : (updateP (x :: y :: l)).length = 126 := (updateP_length _).trans hlen
    have wcs : Cells w 0x40000 (updateP (x :: y :: l)) :=
      vcs.frame (by rw [hlen']; decide) fun z _ _ => fw.2 z (by simp)
    obtain ⟨t, st4, tp, tnd, ft⟩ := sEmit_loop_nat hc n (s := w) (a := a + 16) hwpc
      ((fw.1 .x11 (by decide)).trans ((fv.1 .x11 (by decide)).trans ((ru .x11 (by decide)).trans h11)))
      ((fw.1 .x12 (by decide)).trans ((fv.1 .x12 (by decide)).trans u12))
      ((fw.1 .x13 (by decide)).trans ((fv.1 .x13 (by decide)).trans u13))
      (by omega) (by omega) (by omega) hlen' wcs
    have hst := ((st1.trans st2).trans st3).trans st4
    change Steps im s (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) t at hst
    rw [show 7 + 25 * (124 + 1) + 1 + (7 + 3133 * n) = 7 + 3133 * (n + 1) by omega] at hst
    have f1 : PFr sEmitClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] s u :=
      PFr.weaken ⟨ru, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)
    have f2 : PFr sEmitClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] u v :=
      fv.weaken (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x407e0), by simp, le_rfl, by decide⟩)
    have f3 : PFr sEmitClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] v w :=
      fw.weaken (by decide) (by simp [PSub])
    have f4 : PFr sEmitClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] w t :=
      ft.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨(0x40000, 0x407e0), by simp, le_rfl, le_rfl⟩
        · exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩)
    refine ⟨t, hst, tp, ⟨?_, tnd⟩, f1.trans ((f2.trans f3).trans f4)⟩
    have ha0 : readPair t (W a) = x := by
      unfold readPair
      rw [pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), bv_ofNat_add,
        pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), ← bv_ofNat_add]
      exact hr
    rw [ha0]; rfl
theorem sEmit_native {hostIm : Image} {sEmitPC retPC : Word}
    (hc : CodeAt hostIm sEmitPC sEmitCode) (hret : retPC &&& ~~~1#64 = retPC)
    {s : MachineState} {ps : List Pair}
    (hpc : s.pc = sEmitPC) (hra : s.getReg .x1 = retPC)
    (h11 : s.getReg .x11 = 0x407d0#64) (h12 : s.getReg .x12 = 0x50000#64)
    (h13 : s.getReg .x13 = 0x58000#64) (hlen : ps.length = 126) (hcs : Cells s 0x40000 ps) :
    ∃ t, Steps hostIm s 6413259 6413259 t ∧ t.pc = retPC ∧
      Nodes t 0x50000 (outputsP 2048 ps) ∧
      PFr callerClob [(0x40000, 0x407e0), (0x50000, 0x58000)] s t := by
  obtain ⟨u, st1, up, und, fu⟩ := sEmit_loop_nat hc 2047 hpc h11 h12 h13 (by decide) le_rfl (by decide) hlen hcs
  have hret_step := SafeSteps.of_ret hc 33 rfl u up |>.toSteps
  have hu1 : u.getReg .x1 = retPC := (fu.1 .x1 (by decide)).trans hra
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), st1.trans hret_step, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = retPC; rw [hu1, hret]
  · exact und
  · exact ⟨fun r hr => (MachineState.getReg_setPC ..).trans (fu.1.mono (by decide) r hr),
      fun a ha => (MachineState.getMem_setPC ..).trans (fu.2 a ha)⟩
end NativeSEmit
section SeedsVm
theorem sInit_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hpc : s.pc = pcP 3) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    ∃ u, SafeSteps im s 20 20 u ∧ SPrfSt u seed pos 0 ∧ PFr callerClob seedR s u := by
  obtain ⟨u0, hst0, hust, hfu⟩ := sInit_run origPrep_pa hpc hpos hsk
  obtain ⟨hs, ho⟩ := pblk_pair_lo bSInit hc (by decide) hpc (by pevSafe [bSInit.res])
  have heq : u0 = bSInit.res.toState s := Steps.det hst0 ho
  subst heq
  exact ⟨_, hs, hust, hfu⟩
theorem sPrf_turn_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (eng : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s u : MachineState} {seed : BitVec 128} {pos i : Nat} {xs : List (BitVec 256)}
    (hp : pos < 2 ^ 40) (hi : i < D_CALLS) (hlen : xs.length = i) (inv : SPrfLoop s seed pos i xs u) :
    PRunVm eng u (hQuery (wireBgsPrf pos 14 0 i seed)) 143 1 fun t a =>
      SPrfLoop s seed pos (i + 1) (xs ++ [a]) t := by
  have g := inv.st
  have hpc := g.pc; rw [if_pos hi] at hpc
  obtain ⟨st1, _⟩ := pblk_pair_lo bSStore hc (by decide) hpc (by pevSafe [bSStore.res, g.x10]; decide)
  let v := bSStore.res.toState u
  have vp : v.pc = pcP 24 := rfl
  have vf : fetch guestIm v = some (.base .ECALL) :=
    (CodeAt.fetch_at (hc.sub_lo 24 1 (by decide)) 0 0x00000073#32 rfl v (by simpa using vp)).trans decode_ecall
  have vm : ∀ x, x ≠ 0x1000#64 → v.getMem x = u.getMem x := fun x hx => by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, hx, Ne.symm hx]
  have v0 : v.getMem 0x1000#64 = sHdr i := by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, g.x14]
  have v12 : v.getReg .x12 = W (sPtr i) := g.x12
  have hbnd : sPtr i + 32 ≤ 0x407e0 := by unfold D_CALLS at hi; unfold sPtr; omega
  have va := hashArgumentsValid_of v 0x1000#64 _ 1 g.x10 g.x11 v12 le_rfl (by decide) (by decide)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold sPtr; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  have hsafe : SafeHash v := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · change (u.getReg .x10).toNat + (u.getReg .x11).toNat ≤ VM_LO; rw [g.x10, g.x11]; decide
    · rw [v12, W, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega
  have hq : hashInput v = wireBgsPrf pos 14 0 i seed := by
    unfold wireBgsPrf wirePrf
    rw [show bgsWord1 pos 0 0 = pos by simp [bgsWord1]; exact hp]
    apply hashInput_eq_mkQuery v 0x1000#64 1 le_rfl _ g.x10 g.x11 (by decide) (by decide)
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact (vm _ (by decide)).trans g.w1
    · exact (vm _ (by decide)).trans g.w2
    · exact (vm _ (by decide)).trans g.w3
    · exact (vm _ (by decide)).trans g.pad.1
    · exact (vm _ (by decide)).trans g.pad.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.2
  have hrun : PRunVm eng v (hQuery (wireBgsPrf pos 14 0 i seed)) 23 1 fun z a => z = writeHash v a :=
    (VmRun.of_hash (E := eng) vf g.x5 va hsafe hq).conseq le_rfl fun _ _ _ ⟨eq, _, h2, h3, _⟩ _ => by
      simp only [wireBgsPrf, wirePrf, mkQuery_blocks] at h2 h3
      exact ⟨eq, by unfold Cost; rw [h3]; exact ⟨by omega, by omega⟩⟩
  refine (PRunVm.steps st1 (PRunVm.andThen (M := 3) hrun ?_)).mono (by decide) le_rfl fun _ _ h => h
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = pcP 25 := by rw [show z = _ from rfl, writeHash_pc, vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r =>
    (writeHash_getReg v a r).trans (SymState.regsPreserved (clob := []) rfl u _ r (by simp))
  obtain ⟨st2, _⟩ := pblk_pair_lo bSBack hc (by decide) zp trivial
  let t := bSBack.res.toState z
  have tm : ∀ x, t.getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  have tmem : ∀ x : Word, x ≠ 0x1000#64 → (x.toNat < sPtr i ∨ sPtr i + 32 ≤ x.toNat) → t.getMem x = u.getMem x := by
    intro x hx hn
    rw [tm, ← vm x hx]
    apply writeHash_getMem_ne
    all_goals rw [v12]; rintro rfl
    all_goals simp only [W, bv_ofNat_add, bv_ofNat_toNat_of_lt (show sPtr i < 2 ^ 64 by omega)] at hn
    all_goals try rw [bv_ofNat_toNat_of_lt (by omega)] at hn
    all_goals omega
  have buf : ∀ x : Word, 0x1008 ≤ x.toNat → x.toNat < 0x1040 → t.getMem x = u.getMem x :=
    fun x h1 h2 => tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr; omega)
  have h14 : sHdr i + 0x10000#64 = sHdr (i + 1) := by
    clear * - hi; unfold sHdr D_CALLS at *; revert i; decide +kernel
  refine ⟨t, 3, 3, le_rfl, st2, ⟨⟨?_, (rz _).trans g.x5, (rz _).trans g.x10, (rz _).trans g.x11, ?_,
    (rz _).trans g.x13, ?_, (rz _).trans g.x15,
    (buf _ (by decide) (by decide)).trans g.w1, (buf _ (by decide) (by decide)).trans g.w2,
    (buf _ (by decide) (by decide)).trans g.w3,
    ⟨(buf _ (by decide) (by decide)).trans g.pad.1, (buf _ (by decide) (by decide)).trans g.pad.2.1,
     (buf _ (by decide) (by decide)).trans g.pad.2.2.1, (buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩⟩,
    ?_, ?_, ?_⟩⟩
  · pev [t, bSBack.res, rz, g.x12, g.x13, bv_ofNat_add, sPtr, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · pev [t, bSBack.res, rz, g.x12, bv_ofNat_add]; apply congrArg W; unfold sPtr; omega
  · pev [t, bSBack.res, rz, g.x14, g.x15]; exact h14
  · rw [show halves (xs ++ [a]) = halves xs ++ halves [a] by simp [halves]]
    refine cells_push (inv.cells.frame (by rw [halves_length, hlen]; unfold D_CALLS at hi; omega) fun x h1 h2 =>
      tmem x (by rintro rfl; revert h1; decide) (by rw [halves_length, hlen] at h2; unfold sPtr; omega)) ?_
    rw [halves_length, hlen, show 0x40000 + 16 * (2 * i) = sPtr i by unfold sPtr; omega]
    have hw := writeHash_getMem_words v a
    rw [v12] at hw
    have ha16 : W (sPtr i + 16) = W (sPtr i) + 16#64 := (bv_ofNat_add _ 16).symm
    have ha24 : W (sPtr i) + 16#64 + 8#64 = W (sPtr i) + 24#64 := by rw [BitVec.add_assoc]; rfl
    change readPair t (W (sPtr i)) = _ ∧ readPair t (W (sPtr i + 16)) = _ ∧ True
    simp only [readPair, tm, z, ha16, ha24, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, limbs2, and_true]
  · intro r hr
    exact (SymState.regsPreserved (clob := callerClob) rfl z _ r hr).trans ((rz r).trans (inv.fr.1 r hr))
  · intro x hx
    have h1 := hx (0x1000, 0x1060) (by simp [seedR])
    have h2 := hx (0x40000, 0x60000) (by simp [seedR])
    exact (tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr at *; omega)).trans (inv.fr.2 x hx)
theorem sCmp_step_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} (hpc : s.pc = pcP 30) {a b : Nat}
    (h10 : s.getReg .x10 = W a) (h11 : s.getReg .x11 = W b)
    (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (ha : a + 16 ≤ VM_LO) (hb : b + 16 ≤ VM_LO) :
    ∃ t, SafeSteps im s 11 11 t ∧
      t.pc = (if W (a + 16) = s.getReg .x13 then pcP 41 else pcP 30) ∧
      t.getReg .x10 = W (a + 16) ∧
      t.getReg .x11 = W (b + if keepP (readPair s (W a)) then 16 else 0) ∧
      storePair s t (W b) (readPair s (W a)) ∧ RegsPreserved [.x10, .x11, .x14, .x15, .x16, .x17] s t := by
  obtain ⟨t0, hst0, hp0, h10', h11', hsp, hrg⟩ :=
    sCmp_step origPrep_pa hpc h10 h11 ha8 hb8 (by unfold VM_LO at ha; omega) (by unfold VM_LO at hb; omega)
  obtain ⟨hs, ho⟩ := pblk_pair_lo bSCmp hc (by decide) hpc (by
    pevSafe [bSCmp.res, h10, h11, bv_ofNat_add]
    exact ⟨pavSafe (by omega) (by omega), pavSafe hb8 (by omega), pavSafe (by omega) (by omega), pavSafe ha8 (by omega)⟩)
  have heq : t0 = bSCmp.res.toState s := Steps.det hst0 ho
  subst heq
  exact ⟨_, hs, hp0, h10', h11', hsp, hrg⟩
theorem sPad_loop_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC) :
    ∀ (n : Nat) {s : MachineState} {b : Nat},
    s.pc = pcP 42 → s.getReg .x11 = W b → s.getReg .x13 = W (b + 16 * (n + 1)) →
    b % 8 = 0 → b + 16 * (n + 1) ≤ VM_LO →
    ∃ t, SafeSteps im s (4 * (n + 1)) (4 * (n + 1)) t ∧ t.pc = pcP 46 ∧
      Cells t b (List.replicate (n + 1) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * (n + 1))] s t
  | 0, s, b, hpc, h11, h13, hb8, hb => by
    obtain ⟨t0, hst0, hp0, hc0, hf0⟩ := sPad_loop origPrep_pa 0 hpc h11 h13 hb8 (by unfold VM_LO at hb; omega)
    obtain ⟨hs, ho⟩ := pblk_pair_lo bSPad hc (by decide) hpc (by
      pevSafe [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pavSafe (by omega) (by omega), pavSafe hb8 (by omega)⟩)
    have heq : t0 = bSPad.res.toState s := Steps.det hst0 ho
    subst heq
    exact ⟨_, hs, hp0, hc0, hf0⟩
  | n + 1, s, b, hpc, h11, h13, hb8, hb => by
    obtain ⟨hs1, _⟩ := pblk_pair_lo bSPad hc (by decide) hpc (by
      pevSafe [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pavSafe (by omega) (by omega), pavSafe hb8 (by omega)⟩)
    let u := bSPad.res.toState s
    have ru : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
    have hsp : storePair s u (W b) (0#64, 0#64) := fun x => by
      simp only [u, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, h11, BitVec.add_zero]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by unfold VM_LO at hb; omega)
    have up : u.pc = pcP 42 := by
      pev [u, bSPad.res, h11, h13, bv_ofNat_add, pne (show b + 16 < 2 ^ 64 by unfold VM_LO at hb; omega) (show b + 16 * (n + 1 + 1) < 2 ^ 64 by unfold VM_LO at hb; omega)]
      rw [if_pos (by simp)]; rfl
    have u11 : u.getReg .x11 = W (b + 16) := by pev [u, bSPad.res, h11, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (b + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop_vm hc n up u11 u13 (by omega) (by omega)
    have hs1s : bSPad.res.steps = 4 := rfl
    have hs1c : bSPad.res.cycles = 4 := rfl
    have hsteps : SafeSteps im s (4 * (n + 1 + 1)) (4 * (n + 1 + 1)) t :=
      SafeSteps.of_eq (hs1.trans st2) (by omega) (by omega)
    refine ⟨t, hsteps, tp, ?_, ?_⟩
    · rw [List.replicate_succ, Cells]
      refine ⟨?_, tc⟩
      unfold readPair
      rw [pmem tf.2 (by unfold VM_LO at hb; omega) (by simp), bv_ofNat_add,
        pmem tf.2 (by unfold VM_LO at hb; omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨ru, hm⟩ (by decide)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩))
theorem sCompact_loop_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC) :
    ∀ (ps : List Pair) {s : MachineState} {a b n : Nat},
    s.pc = pcP (if ps = [] then 41 else 30) → s.getReg .x10 = W a → s.getReg .x11 = W b →
    s.getReg .x13 = W (b + 16 * n) → a % 8 = 0 → b % 8 = 0 → b ≤ a →
    a + 16 * ps.length = b + 16 * n → b + 16 * n ≤ VM_LO → Cells s a ps →
    ∃ t k, k ≤ 11 * ps.length + 1 + 4 * (n - (ps.filter keepP).length) ∧
      SafeSteps im s k k t ∧ t.pc = pcP 46 ∧
      Cells t b (ps.filter keepP ++ List.replicate (n - (ps.filter keepP).length) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * n)] s t
  | [], s, a, b, n, hpc, _, h11, h13, _, hb8, _, _, hb, _ => by
    simp only [if_true] at hpc
    obtain ⟨st, _⟩ := pblk_pair_lo bSPadChk hc (by decide) hpc trivial
    let u := bSPadChk.res.toState s
    have fu : PFr callerClob [(b, b + 16 * n)] s u := pfrR rfl rfl _
    cases n with
    | zero =>
      refine ⟨u, 1, by decide, st, ?_, trivial, fu⟩
      pev [u, bSPadChk.res, h11, h13]; simp; rfl
    | succ n =>
      have up : u.pc = pcP 42 := by
        pev [u, bSPadChk.res, h11, h13]
        rw [if_neg (by rw [beq_iff_eq, pinj (by unfold VM_LO at hb; omega) (by unfold VM_LO at hb; omega)]; omega)]
        rfl
      obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop_vm hc n up h11 h13 hb8 hb
      exact ⟨t, 1 + 4 * (n + 1), by simp, st.trans st2, tp, by simpa using tc, fu.trans tf⟩
  | p :: ps, s, a, b, n, hpc, h10, h11, h13, ha8, hb8, hba, heq, hb, hcs => by
    simp only [List.cons_ne_nil, if_false] at hpc
    simp only [List.length_cons] at heq
    obtain ⟨u, st1, up, u10, u11, usp, urg⟩ := sCmp_step_vm hc hpc h10 h11 ha8 hb8 (by omega) (by omega)
    rw [Cells] at hcs
    rw [hcs.1] at u11 usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by unfold VM_LO at hb; omega)
    have tail := hcs.2.frame (by unfold VM_LO at hb; omega) fun x l _ => hm x (by simp; omega)
    have up' : u.pc = pcP (if ps = [] then 41 else 30) := by
      rw [up, h13]
      by_cases e : ps = []
      · subst ps; simp only [List.length_nil] at heq
        rw [show b + 16 * n = a + 16 by omega, if_pos rfl, if_pos rfl]
      · have := List.length_pos_iff.mpr e
        rw [if_neg (by rw [pinj (by unfold VM_LO at hb; omega) (by unfold VM_LO at hb; omega)]; omega), if_neg e]
    have hfl := List.length_filter_le keepP ps
    have fu : PFr callerClob [(b, b + 16 * n)] s u :=
      PFr.weaken ⟨urg, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, le_rfl, by omega⟩)
    cases hk : keepP p with
    | false =>
      simp only [hk, Bool.false_eq_true, if_false, Nat.add_zero] at u11
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop_vm hc ps up' u10 u11 ((urg .x13 (by decide)).trans h13) (by omega) hb8 (by omega) (by omega) hb tail
      simp only [List.filter_cons, hk, Bool.false_eq_true, if_false]
      exact ⟨t, 11 + k, by simp only [List.length_cons]; omega, st1.trans st2, tp, tc, fu.trans tf⟩
    | true =>
      simp only [hk, if_true] at u11
      have en : b + 16 * n = b + 16 + 16 * (n - 1) := by omega
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop_vm hc ps (n := n - 1) up' u10 u11 (by rw [urg .x13 (by decide), h13, ← en])
          (by omega) (by omega) (by omega) (by omega) (by omega) tail
      simp only [List.filter_cons, hk, if_true, List.length_cons, List.cons_append]
      rw [show n - ((ps.filter keepP).length + 1) = n - 1 - (ps.filter keepP).length by omega]
      refine ⟨t, 11 + k, by omega, st1.trans st2, tp, ⟨?_, tc⟩,
        fu.trans (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, by omega, by omega⟩))⟩
      unfold readPair
      rw [pmem tf.2 (by unfold VM_LO at hb; omega) (by simp), bv_ofNat_add,
        pmem tf.2 (by unfold VM_LO at hb; omega) (by simp), ← bv_ofNat_add]
      exact hr
private theorem cells_transfer {s t : MachineState} {a : Nat} {ps : List Pair}
    (h : Cells s a ps) (hhi : a + 16 * ps.length ≤ VM_LO)
    (hm : ∀ x : Word, SafeWord x → t.getMem x = s.getMem x) : Cells t a ps :=
  h.frame (by unfold VM_LO at hhi; omega) fun x h1 h2 =>
    hm x (Or.inl (by omega))
private theorem nodes_transfer {s t : MachineState} {a : Nat} {ns : List Node}
    (h : Nodes s a ns) (hhi : a + 16 * ns.length ≤ VM_LO)
    (hm : ∀ x : Word, SafeWord x → t.getMem x = s.getMem x) : Nodes t a ns := by
  induction ns generalizing a with
  | nil => trivial
  | cons nd ns ih =>
    rw [Nodes] at h ⊢
    rw [List.length_cons] at hhi
    have h0 : t.getMem (W a) = s.getMem (W a) :=
      hm (W a) (Or.inl (by rw [W, bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; omega))
    have h8 : t.getMem (W a + 8#64) = s.getMem (W a + 8#64) :=
      hm (W a + 8#64) (Or.inl (by rw [W, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; omega))
    exact ⟨by unfold readPair; rw [h0, h8]; exact h.1, ih h.2 (by omega)⟩
theorem seeds_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : PaVm guestIm sEmitPC)
    (hpos : 0 < sEmitPC.toNat) (hlt : sEmitPC.toNat < 0x8000) (hal : sEmitPC.toNat % 4 = 0)
    (hret : retPC &&& ~~~1#64 = retPC) (hse : CodeAt hostIm sEmitPC sEmitCode)
    {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hp : pos < 2 ^ 40) (hpc : s.pc = pcP 3) (hposm : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    PRunVm E s (ftsSeedsM seed pos) (rowKVm 14 - 90) D_CALLS fun t seeds =>
      t.pc = pc 51 ∧ SeedsAt t seeds ∧ PFr callerClob seedR s t := by
  obtain ⟨u, st0, ust, fu⟩ := sInit_run_vm hc hpc hposm hsk
  have hlp := PRunVm.seqFrom (E := E) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (n := D_CALLS) (i0 := 0) (K := 143) (B := 1) (SPrfLoop s seed pos)
    (fun i xs v _ hi hl inv => sPrf_turn_vm E hc hp hi hl inv) ⟨ust, trivial, fu⟩
  unfold ftsSeedsM
  refine PRunVm.mono (K := 30 * 20 + (D_CALLS * 143 + 6475000)) (B := D_CALLS * 1 + 0)
    (PRunVm.steps st0 (PRunVm.bind hlp (K' := 6475000) (B' := 0) ?_))
    (by unfold rowKVm D_CALLS; decide) (by decide) fun _ _ h => h
  rintro v xs ⟨hlen, inv⟩
  have vp := inv.st.pc; rw [if_neg (by omega)] at vp
  obtain ⟨st1, _⟩ := pblk_pair_lo bSCmpStart hc (by decide) vp trivial
  let w := bSCmpStart.res.toState v
  have fw : PFr callerClob [] v w := pfrR rfl rfl _
  have hhl : (halves xs).length = 126 := by rw [halves_length, hlen]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hhl; contradiction
  obtain ⟨y, kc, hkc, st2, yp, ycs, fy⟩ := sCompact_loop_vm hc (halves xs) (s := w) (a := 0x40000) (b := 0x40000) (n := 126)
    (by rw [if_neg hne]; rfl) rfl rfl inv.st.x13 (by decide) (by decide) le_rfl (by rw [hhl]) (by decide)
    (inv.cells.frame (by rw [hhl]; decide) fun x _ _ => fw.2 x (by simp))
  obtain ⟨st3, _⟩ := pblk_pair_lo bSEmitInit hc (by decide) yp trivial
  let z := bSEmitInit.res.toState y
  have fz : PFr callerClob [] y z := pfrR rfl rfl _
  obtain ⟨hcl, hcm, hco⟩ := compactP_spec xs hlen
  change Cells y 0x40000 (compactP xs) at ycs
  have zcs : Cells z 0x40000 (compactP xs) :=
    ycs.frame (by rw [hcl]; decide) fun x _ _ => fz.2 x (by simp)
  have hbr : NativeBridge hostIm retPC sEmitPC z (pure (seedRow 2048 (seedDiffs xs))) 6413259
      (fun q a c => q.pc = pcP 51 ∧ a = seedRow 2048 (seedDiffs xs) ∧
        Nodes q 0x50000 (seedRow 2048 (seedDiffs xs)) ∧
        PFr callerClob [(0x40000, 0x407e0), (0x50000, 0x58000)] z q ∧
        c.steps ≤ 6413259 ∧ c.cycles ≤ 6413259 ∧ c.blocks = 0 ∧ c.calls = 0) := by
    refine NativeBridge.of_steps (cyc := 6413259) fun h hpc_h hra_h hregs_h hmem_h => ?_
    have hcs_h : Cells h 0x40000 (compactP xs) := cells_transfer zcs (by rw [hcl]; decide) hmem_h
    obtain ⟨h', hst_h, hpc', hnd', hf'⟩ := sEmit_native hse hret hpc_h hra_h
      (hregs_h .x11 (by decide) (by decide)) (hregs_h .x12 (by decide) (by decide))
      (hregs_h .x13 (by decide) (by decide)) hcl hcs_h
    have hpvm : PreservesVM h h' := PreservesVM.of_memEqOutside hf'.2 (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> left <;> decide)
    rw [outputsP_eq 2048 _ hco, hcm] at hnd'
    refine ⟨h', hst_h, hpc', hpvm, rfl, rfl, ?_, ?_, le_rfl, le_rfl, rfl, rfl⟩
    · exact nodes_transfer hnd' (by rw [seedRow_length]; decide) (fun _ ha => mkGuestState_getMem_safe z h' ha)
    · exact ⟨mkGuestState_regsPreserved hregs_h hf'.1, mkGuestState_memEqOutside hmem_h hf'.2⟩
  have hcall : PRunVm E z (pure (seedRow 2048 (seedDiffs xs))) (6413259 + 90) 0
      (fun q a => q.pc = pcP 51 ∧ a = seedRow 2048 (seedDiffs xs) ∧
        Nodes q 0x50000 (seedRow 2048 (seedDiffs xs)) ∧
        PFr callerClob [(0x40000, 0x407e0), (0x50000, 0x58000)] z q) :=
    (VmRun.of_native (E := E) (hc.call_at hpos hlt hal) hbr).conseq le_rfl
      fun q a c ⟨cn, ⟨hpq, haq, hndq, hfq, hs1, hc1, hb1, _⟩, hs2, hc2, hb2, _⟩ _ =>
        ⟨⟨hpq, haq, hndq, hfq⟩, by unfold Cost; exact ⟨by omega, by omega⟩⟩
  have htail := PRunVm.andThen (M := 2)
      (Q := fun t seeds => t.pc = pc 51 ∧ SeedsAt t seeds ∧ PFr callerClob seedR s t) hcall fun q a ⟨qp, haq, qnd, fq⟩ => by
    have hjf : fetch guestIm q = some (.base (.JAL .x0 132#21)) :=
      (CodeAt.fetch_at hc.jmp_at 0 0x0840006f#32 rfl q (by simpa using qp)).trans rfl
    have stJ := SafeSteps.of_j hjf
    let q1 := q.setPC (q.pc + signExtend21 132#21)
    have hq1pc : q1.pc = pcP 84 := by
      change q.pc + signExtend21 132#21 = pcP 84; rw [qp]; decide
    obtain ⟨stX, _⟩ := pblk_pair_hi bExit hc (by decide) (by decide) hq1pc trivial
    let t := bExit.res.toState q1
    have hqt_reg : RegsPreserved callerClob q t := fun reg hreg =>
      (SymState.regsPreserved (clob := callerClob) rfl q1 _ reg hreg).trans (MachineState.getReg_setPC ..)
    have hqt_mem : ∀ x, t.getMem x = q.getMem x := fun x =>
      (SymState.memEq_of_nil rfl q1 _ x).trans (MachineState.getMem_setPC ..)
    have ft : PFr callerClob seedR q t := ⟨hqt_reg, fun x _ => hqt_mem x⟩
    have hall : PFr callerClob seedR s t :=
      (((inv.fr.trans (fw.weaken (fun _ h => h) (by simp [PSub]))).trans
        (fy.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩))).trans
        (fz.weaken (fun _ h => h) (by simp [PSub]))).trans
        ((fq.weaken (fun _ h => h) (by
          intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl <;> exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩)).trans ft)
    refine ⟨t, 2, 2, le_rfl, stJ.trans stX, ⟨by pev [t, bExit.res]; rfl, ?_, hall⟩⟩
    subst haq
    intro j hj
    have := dNodes qnd (by rw [seedRow_length]; exact hj)
    exact ⟨⟨(hqt_mem _).trans this.1.1, (hqt_mem _).trans this.1.2⟩, this.2⟩
  have hpre := (st1.trans st2).trans st3
  refine (PRunVm.steps hpre htail).mono ?_ le_rfl fun _ _ h => h
  have hst1 : bSCmpStart.res.steps = 2 := rfl
  have hst3 : bSEmitInit.res.steps = 4 := rfl
  rw [hhl] at hkc; omega
end SeedsVm
section RowPassVm
theorem lcall_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {R : Word} {src g r lf pos ow : Nat} {tp : Node × Node}
    (hpc : s.pc = pcP 393) (hR : s.getReg .x1 &&& ~~~1#64 = R)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000) (h8 : s.getReg .x8 = W src)
    (h20 : s.getReg .x20 = W g) (hg : g < 1024)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 pos 0 ow)) :
    PRunVm E s (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 923 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
  have hmod : (W g &&& 511#64) = W (g % 512) := pand 9 (by omega) (by decide)
  have hptr : W src + (W g &&& 511#64) <<< 6 = W (src + 64 * (g % 512)) := by
    rw [hmod, pshl, bv_ofNat_add]; congr 1; omega
  have hlt : g % 512 < 512 := Nat.mod_lt _ (by decide)
  have hroom : src + 64 * (g % 512) + 56 ≤ VM_LO := by unfold VM_LO; omega
  obtain ⟨st1, _⟩ := pblk_pair_hi bLCall hc (by decide) (by decide) hpc (by
    pevSafe [bLCall.res, h8, h20, hptr, bv_ofNat_add]
    exact ⟨pavSafe (by omega) (by omega), pavSafe (by omega) (by omega), pavSafe (by omega) (by omega),
      pavSafe (by omega) (by omega), pavSafe (by omega) (by omega), pavSafe (by omega) (by omega)⟩)
  let u := bLCall.res.toState s
  have ru : RegsPreserved lcallClob s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hcode : CodeAt guestIm (pcP 404) CODE_hash_merge_m := by
    rw [← sub_hashm]; exact hc.sub_hi 404 20 (by decide) (by decide)
  have hhm := hashMergeM_vm E hcode u rfl KIND_BGS_LEAF r (bgsWord1 pos 0 ow) lf 0 tp.1 tp.2
    (by pev [u, bLCall.res, h28]) (by pev [u, bLCall.res, h29])
    (by pev [u, bLCall.res, h8, h20, hptr]; exact ht1.1)
    (by pev [u, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.1)
    (by pev [u, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.2)
    (by pev [u, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht2.1)
    (by pev [u, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 40 = src + 64 * (g % 512) + 32 + 8 by omega]; exact ht2.2.1)
    (by pev [u, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 48 = src + 64 * (g % 512) + 32 + 16 by omega]; exact ht2.2.2)
  have hhm' : PRunVm E u (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 593 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
    refine hhm.conseq le_rfl ?_
    rintro t ans c ⟨h1, h2, h3, h4, h5, h6, h7, hst, hcy, hbl, _⟩ _
    refine ⟨⟨h1.trans (by rw [ru .x1 (by decide), hR]), fun i hi => ?_,
      ru.trans h6 (fun _ h => h) (by decide), fun a ha => (h7 a ha).trans (mu a)⟩,
      by simp only [Cost, hbl] at hst hcy ⊢; omega, by simp only [Cost, hbl]; omega⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [h2, h3, h4, h5]
  exact (PRunVm.steps st1 hhm').mono (by decide) le_rfl fun _ _ h => h
theorem rowInit_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {gd : Item} {r : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hpc : s.pc = pcP 85)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    ∃ u k, k ≤ 21 ∧ SafeSteps im s k k u ∧ u.pc = pcP 107 ∧
      u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
      u.getReg .x3 = W (smGroups gd.pos.U r) ∧
      u.getReg .x31 = 0xb0000#64 ∧
      PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
  obtain ⟨st0, _⟩ := pblk_pair_hi bRMask0 hc (by decide) (by decide) hpc (by pevSafe [bRMask0.res])
  let u0 := bRMask0.res.toState s
  have f0 : PFr [.x4, .x5, .x6, .x7] [] s u0 := pfrR rfl rfl _
  have hm16 := (rowMask_val r h2 h1).1
  have hu0_4' : u0.getReg .x4 = W ((smMasks 16).getD r 0) := by
    pev [u0, bRMask0.res, h22]; exact hm16
  have hu0_21 : u0.getReg .x21 = W (nOwners gd.pos.U r) := (f0.1 .x21 (by decide)).trans h21
  have hu0_22 : u0.getReg .x22 = W r := (f0.1 .x22 (by decide)).trans h22
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 17 → SafeSteps im s k0 k0 v → v.pc = pcP 103 →
      v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) →
      v.getReg .x21 = W (nOwners gd.pos.U r) → v.getReg .x22 = W r →
      PFr [.x4, .x5, .x6, .x7] [] s v →
      ∃ u k, k ≤ 21 ∧ SafeSteps im s k k u ∧ u.pc = pcP 107 ∧
        u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
        u.getReg .x3 = W (smGroups gd.pos.U r) ∧
        u.getReg .x31 = 0xb0000#64 ∧
        PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
    intro v k0 hk0 stv vp v4 v21 v22 fv
    obtain ⟨stE, _⟩ := pblk_pair_hi bRMaskEnd hc (by decide) (by decide) vp trivial
    let u := bRMaskEnd.res.toState v
    have fE : PFr [.x3, .x5, .x31] [] v u := pfrR rfl rfl _
    refine ⟨u, k0 + 4, by omega, stv.trans stE, rfl, (fE.1 .x4 (by decide)).trans v4, ?_, rfl,
      (fv.weaken (by decide) (by simp [PSub])).trans (fE.weaken (by decide) (by simp [PSub]))⟩
    pev [u, bRMaskEnd.res, v21, v22]
    exact smGroups_shift h1 h2
  have hp0 : u0.pc = if gd.pos.uLog = 4 then pcP 103 else pcP 96 := by
    pev [u0, bRMask0.res, hul]
    rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
  rcases uLog_mem gd.pos with hU | hU
  · rw [if_pos hU] at hp0
    have hUeq : gd.pos.U = 16 := by unfold HTPos.U; rw [hU]; rfl
    exact hfinish (by decide) st0 hp0 (by rw [hUeq]; exact hu0_4') hu0_21 hu0_22 f0
  · have hne4 : gd.pos.uLog ≠ 4 := by rcases hU with h | h <;> omega
    rw [if_neg hne4] at hp0
    have hUeq : gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases hU with h | h <;> rw [h] <;> decide
    obtain ⟨st1, _⟩ := pblk_pair_hi bRMask1 hc (by decide) (by decide) hp0 trivial
    let u1 := bRMask1.res.toState u0
    have f1 : PFr [.x4, .x5, .x6, .x7] [] s u1 := f0.trans (pfrR rfl rfl _)
    have hp1 : u1.pc = if r = 1 then pcP 98 else pcP 100 := by
      pev [u1, bRMask1.res, hu0_22]
      clear * - h1 h2; revert r; decide +kernel
    by_cases hr1 : r = 1
    · rw [if_pos hr1] at hp1
      obtain ⟨st2, _⟩ := pblk_pair_hi bRMask1Set hc (by decide) (by decide) hp1 trivial
      let u2 := bRMask1Set.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      refine hfinish (by decide) ((st0.trans st1).trans st2) rfl ?_ ((f2.1 .x21 (by decide)).trans h21)
        ((f2.1 .x22 (by decide)).trans h22) f2
      subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
    · rw [if_neg hr1] at hp1
      obtain ⟨st2, _⟩ := pblk_pair_hi bRMask2 hc (by decide) (by decide) hp1 trivial
      let u2 := bRMask2.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      have hp2 : u2.pc = if r = 2 then pcP 102 else pcP 103 := by
        pev [u2, bRMask2.res, (f1.1 .x22 (by decide)).trans h22]
        clear * - h1 h2; revert r; decide +kernel
      by_cases hr2 : r = 2
      · rw [if_pos hr2] at hp2
        obtain ⟨st3, _⟩ := pblk_pair_hi bRMask2Set hc (by decide) (by decide) hp2 trivial
        let u3 := bRMask2Set.res.toState u2
        have f3 : PFr [.x4, .x5, .x6, .x7] [] s u3 := f2.trans (pfrR rfl rfl _)
        refine hfinish (by decide) (((st0.trans st1).trans st2).trans st3) rfl ?_
          ((f3.1 .x21 (by decide)).trans h21) ((f3.1 .x22 (by decide)).trans h22) f3
        subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
      · rw [if_neg hr2] at hp2
        refine hfinish (by decide) ((st0.trans st1).trans st2) hp2 ?_
          ((f2.1 .x21 (by decide)).trans h21) ((f2.1 .x22 (by decide)).trans h22) f2
        have hsame := (rowMask_val r h2 h1).2 hr1 hr2
        have hu2_4 : u2.getReg .x4 = W ((smMasks 16).getD r 0) := by
          have : u2.getReg .x4 = u0.getReg .x4 :=
            (SymState.regsPreserved (clob := [.x5]) rfl u1 _ .x4 (by decide)).trans
              (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x4 (by decide))
          exact this.trans hu0_4'
        rcases hUeq with h | h <;> rw [h, hu2_4]
        · rw [hsame.1]
        · rw [hsame.2]
theorem groupHead_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {gd : Item} {r g : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hpc : s.pc = pcP 107) (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    ∃ u k, k ≤ 33 ∧ SafeSteps im s k k u ∧
      u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 145 else pcP 370) ∧
      u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
      u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
      u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
      PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  obtain ⟨hst0, _⟩ := pblk_pair_hi bGrp0 hc (by decide) (by decide) hpc trivial
  let u0 := bGrp0.res.toState s
  have f0 : PFr [.x5] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 1 then pcP 114 else pcP 109 := by
    pev [u0, bGrp0.res, h22]; clear * - h1 h2; revert r; decide +kernel
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 10 → SafeSteps im s k0 k0 v → v.pc = pcP 122 →
      v.getReg .x6 = W (g % 2 ^ roundL r) → v.getReg .x7 = W (smOwnerAt r g 0) →
      v.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) →
      PFr [.x5, .x6, .x7, .x30] [] s v →
      ∃ u k, k ≤ 33 ∧ SafeSteps im s k k u ∧
        u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 145 else pcP 370) ∧
        u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
        u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
        u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
        PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
    intro v k0 hk0 stv vp v6 v7 v30 fv
    obtain ⟨stC, _⟩ := pblk_pair_hi bGrpC hc (by decide) (by decide) vp (by pevSafe [bGrpC.res])
    let u := bGrpC.res.toState v
    have fC : PFr [.x5, .x6, .x7, .x28, .x29] [] v u := pfrR rfl rfl _
    have v4 : v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) := (fv.1 .x4 (by decide)).trans h4
    have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans h20
    have v22 : v.getReg .x22 = W r := (fv.1 .x22 (by decide)).trans h22
    have vpos : v.getMem 0x10e0#64 = W gd.pos.nat := (fv.2 0x10e0#64 (by simp)).trans hpos
    have hlf : g % 2 ^ roundL r < 16 := by
      have : 2 ^ roundL r ≤ 16 := by unfold roundL; split_ifs <;> decide
      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) this
    have how : smOwnerAt r g 0 < 512 := (owner_stride h1 h2 hg hU (by decide)).2
    have hmlt : (smMasks gd.pos.U).getD r 0 < 256 := by
      rcases hU with h | h | h <;> rw [h] <;> exact smMasks_lt _ (by simp) r h2
    have hclt : smClass (g % 512) < 8 := by unfold smClass; split_ifs <;> omega
    refine ⟨u, k0 + 23, by omega, stv.trans stC, ?_, ?_, ?_, (fC.1 .x30 (by decide)).trans v30,
      (fv.weaken (by decide) (by simp [PSub])).trans (fC.weaken (by decide) (by simp [PSub]))⟩
    · have h512 : W g &&& 511#64 = W (g % 512) := pand 9 (by omega) (by decide)
      have hcls := smClass_eval (g % 512) (Nat.mod_lt _ (by decide))
      pev [u, bGrpC.res, v4, v20, h512]
      rw [hcls, show (W (smClass (g % 512))).toNat % 64 = (W (smClass (g % 512))).toNat by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega, mask_testBit_eq hmlt hclt]
      unfold smMaskedAt
      cases ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) <;> rfl
    · pev [u, bGrpC.res, v6, v22]; exact hdr_merge_eq h2 hlf
    · pev [u, bGrpC.res, v7, vpos]; exact word1_or_eq hhp how
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hp0
    obtain ⟨st1, _⟩ := pblk_pair_hi bGrpR1 hc (by decide) (by decide) hp0 trivial
    let v := bGrpR1.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · subst r; pev [v, bGrpR1.res, u0_20]; exact pand4 (by omega)
    · subst r; pev [v, bGrpR1.res, u0_20]
      rw [pand9 (by omega), pshr 4 (by omega), pshr 9 (by omega), pshl, bv_ofNat_add]
      unfold smOwnerAt; simp only [ite_true, Nat.mul_zero, Nat.add_zero]
      apply congrArg W; omega
    · subst r; rfl
  · rw [if_neg hr1] at hp0
    obtain ⟨st1, _⟩ := pblk_pair_hi bGrpMid hc (by decide) (by decide) hp0 trivial
    let v := bGrpMid.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    have hrl : roundL r = 3 := by unfold roundL; split_ifs <;> omega
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · pev [v, bGrpMid.res, u0_20]; rw [hrl]; exact pand3 (by omega)
    · pev [v, bGrpMid.res, u0_20]; rw [pshr 3 (by omega)]; unfold smOwnerAt smOwner; simp [hr1]
    · simp only [if_neg hr1]; rfl
theorem rlane_body_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj : j < 8) (hpc : s.pc = pcP 371)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, SafeSteps im s 18 21 t ∧
      t.pc = (if j + 1 < 8 then pcP 370 else pcP 389) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (chainNodeOf ans) ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  obtain ⟨t0, hst0, hpt, ht29, ht31, hnd, hfr⟩ :=
    rlane_body origPrep_pa hp h1 h2 hU hg hj hpc hout h29 h30 h31
  obtain ⟨hs, ho⟩ := pblk_pair_hi bRLBody hc (by decide) (by decide) hpc (by
    pevSafe [bRLBody.res, h31, bv_ofNat_add]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  have heq : t0 = bRLBody.res.toState s := Steps.det hst0 ho
  subst heq
  exact ⟨_, hs, hpt, ht29, ht31, hnd, hfr⟩
theorem rawGroup_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 370) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRunVm E s (seqM (fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 8 0)
      (8 * 1493) 8 fun t ns =>
        t.pc = pcP 389 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let grR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))]
  let Inv (j : Nat) (ns : List Node) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 370 else pcP 389) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k < j, PNd u (0xb0000 + 256 * g + 32 * k) (ns.getD k 0)) ∧
    PFr laneClob grR s u
  have hlp := PRunVm.seqFrom (E := E) (s := s)
    (f := fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 8) (i0 := 0) (K := 1493) (B := 1) Inv (fun j ns u _ hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      obtain ⟨stC, _⟩ := pblk_pair_hi bRLCall hc (by decide) (by decide) up trivial
      let v := bRLCall.res.toState u
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob grR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have hlc := lcall_run_vm E hc (s := v) (R := pcP 371) rfl (by pev [v, bRLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      have hstep := PRunVm.steps stC (PRunVm.andThen (M := 18)
        (Q := fun t ans => Inv (j + 1) (ns ++ [chainNodeOf ans]) t) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob grR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [grR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, ft⟩ :=
          rlane_body_vm hc hhp h1 h2 hU hg hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob grR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [grR], by omega, by omega⟩)
        refine ⟨t, 18, 21, le_rfl, stb, tp', t29, t31, fun k hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen, Nat.sub_zero]
        by_cases hkj : k < j
        · rw [if_pos hkj]
          exact (((und k hkj).frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
            ft.2 (by omega) (by simp; omega)
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd)
      refine (hstep.map chainNodeOf).mono (by decide) le_rfl ?_
      rintro t _ ⟨ans, hinv, rfl⟩; exact hinv)
    ⟨hpc, fun _ => h29, by simpa using h31, fun _ h => absurd h (Nat.not_lt_zero _), PFr.refl _ _ _⟩
  refine hlp.mono le_rfl le_rfl ?_
  rintro t ns ⟨_, tp', _, t31, tnd, ft⟩
  exact ⟨tp', t31, tnd, ft⟩
theorem mlane_body_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj3 : 3 ≤ j) (hj : j < 8) (hpc : s.pc = pcP 150)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, SafeSteps im s 47 65 t ∧
      t.pc = (if j + 1 < 8 then pcP 149 else pcP 197) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) ∧
      readPair t (W (0x40000 + 32 * j)) = rq56 ans ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24),
        (0x40000 + 32 * j, 0x40000 + 32 * j + 16)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  obtain ⟨t0, hst0, hpt, ht29, ht31, hnd, hrq, hfr⟩ :=
    mlane_body origPrep_pa hp h1 h2 hU hg hj3 hj hpc hout h29 h30 h31
  obtain ⟨st1, st1o⟩ := pblk_pair_hi bMLRed hc (by decide) (by decide) hpc (by
    pevSafe [bMLRed.res, h31, bv_ofNat_add]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u := bMLRed.res.toState s
  have ru : RegsPreserved lcallClob s u := SymState.regsPreserved rfl s _
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) := (ru .x31 (by decide)).trans h31
  have hqptr : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40000#64 = W (0x40000 + 32 * j) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have hqptr8 : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40008#64 = W (0x40000 + 32 * j + 8) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  obtain ⟨st2, st2o⟩ := pblk_pair_hi bMLQuot hc (by decide) (by decide) (s := u) rfl (by
    pevSafe [bMLQuot.res, u31, hqptr, hqptr8, bv_ofNat_add]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  have heq : t0 = bMLQuot.res.toState u := Steps.det hst0 (st1o.trans st2o)
  subst heq
  exact ⟨_, st1.trans st2, hpt, ht29, ht31, hnd, hrq, hfr⟩
theorem maskedLanes_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 145) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRunVm E s (seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3)
      (120 + 5 * 2363) 5 fun t hs =>
        hs.length = 5 ∧ t.pc = pcP 197 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j, 3 ≤ j → j < 8 →
          PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf (hs.getD (j - 3) 0)) ∧
          readPair t (W (0x40000 + 32 * j)) = rq56 (hs.getD (j - 3) 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  obtain ⟨stP, _⟩ := pblk_pair_hi bMPrep hc (by decide) (by decide) hpc trivial
  let u0 := bMPrep.res.toState s
  have f0 : PFr laneClob mgR s u0 := (pfrR (cl := [.x5, .x29, .x31]) rfl rfl []).weaken (by decide) (by simp [PSub])
  have u0_29 : u0.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 3)) := by
    pev [u0, bMPrep.res, h29, h30]; exact bgsWord1_plus3 hhp h1 h2 hU hg
  have u0_31 : u0.getReg .x31 = W (0xb0000 + 256 * g + 32 * 3) := by
    pev [u0, bMPrep.res, h31, bv_ofNat_add]
  let Inv (j : Nat) (hs : List (BitVec 256)) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 149 else pcP 197) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k, 3 ≤ k → k < j →
      PNd u (0xb0000 + 256 * g + 32 * k) (mergeNodeOf (hs.getD (k - 3) 0)) ∧
      readPair u (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0)) ∧
    PFr laneClob mgR s u
  have hlp := PRunVm.seqFrom (E := E) (s := u0)
    (f := fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 5) (i0 := 3) (K := 2363) (B := 1) Inv (fun j hs u hj3 hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      obtain ⟨stC, _⟩ := pblk_pair_hi bMLCall hc (by decide) (by decide) up trivial
      let v := bMLCall.res.toState u
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob mgR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hlc := lcall_run_vm E hc (s := v) (R := pcP 150) rfl (by pev [v, bMLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      exact (PRunVm.steps stC (PRunVm.andThen (M := 47) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob mgR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, trq, ft⟩ :=
          mlane_body_vm hc hhp h1 h2 hU hg hj3 hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob mgR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩
          · exact ⟨(0x40000, 0x40100), by simp [mgR], by omega, by omega⟩)
        refine ⟨t, 47, 65, le_rfl, stb, tp', t29, t31, fun k hk3 hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen]
        by_cases hkj : k < j
        · rw [if_pos (by omega)]
          have ⟨pnd, prq⟩ := und k hk3 hkj
          refine ⟨((pnd.frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
              ft.2 (by omega) (by simp; omega), ?_⟩
          exact ((readPair_frame ft.2 (by omega) (by simp; omega)).trans
            ((readPair_frame fw.2 (by omega) (by simp; omega)).trans
              (readPair_frame fv0.2 (by omega) (by simp)))).trans prq
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos (by omega)]; exact ⟨tnd, trq⟩)).mono (by decide) le_rfl fun _ _ h => h)
    ⟨rfl, fun _ => u0_29, u0_31, fun _ h3 hlt => by omega, f0⟩
  refine (PRunVm.steps stP hlp).mono (by decide) le_rfl ?_
  rintro t hs ⟨hlen, tp', _, t31, tnd, ft⟩
  exact ⟨hlen, tp', t31, tnd, ft⟩
theorem syn0_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {g : Nat} {h3 h4 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 197) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx4 : PNd s (0xb0000 + 256 * g + 32 * 4) (mergeNodeOf h4))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq4 : readPair s (W (0x40000 + 32 * 4)) = rq56 h4) :
    ∃ t, SafeSteps im s 57 66 t ∧ t.pc = pcP 254 ∧
      PNd t (0xb0000 + 256 * g) (smSyn (smA 0) h3 h4) ∧
      PFr synClob [(0xb0000 + 256 * g, 0xb0000 + 256 * g + 24)] s t := by
  obtain ⟨t0, hst0, hpt, hnd, hfr⟩ := syn0_run origPrep_pa hg hpc h31 hx3 hx4 hq3 hq4
  obtain ⟨sa1, sa2⟩ := pblk_pair_hi bSyn0A hc (by decide) (by decide) hpc (by pevSafe [bSyn0A.res])
  let u1 := bSyn0A.res.toState s
  have u1_31 : u1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl s _ .x31 (by decide)).trans h31
  obtain ⟨sb1, sb2⟩ := pblk_pair_hi bSyn0B hc (by decide) (by decide) (s := u1) rfl (by
    pevSafe [bSyn0B.res, u1_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u2 := bSyn0B.res.toState u1
  have u2_31 : u2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u1 _ .x31 (by decide)).trans u1_31
  obtain ⟨sc1, sc2⟩ := pblk_pair_hi bSyn0C hc (by decide) (by decide) (s := u2) rfl (by
    pevSafe [bSyn0C.res, u2_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u3 := bSyn0C.res.toState u2
  have u3_31 : u3.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u2 _ .x31 (by decide)).trans u2_31
  obtain ⟨sd1, sd2⟩ := pblk_pair_hi bSyn0D hc (by decide) (by decide) (s := u3) rfl (by
    pevSafe [bSyn0D.res, u3_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  have heq : t0 = bSyn0D.res.toState u3 := Steps.det hst0 (((sa2.trans sb2).trans sc2).trans sd2)
  subst heq
  exact ⟨_, ((sa1.trans sb1).trans sc1).trans sd1, hpt, hnd, hfr⟩
theorem syn1_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {g : Nat} {h3 h5 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 254) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx5 : PNd s (0xb0000 + 256 * g + 32 * 5) (mergeNodeOf h5))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq5 : readPair s (W (0x40000 + 32 * 5)) = rq56 h5) :
    ∃ t, SafeSteps im s 58 67 t ∧ t.pc = pcP 312 ∧
      PNd t (0xb0000 + 256 * g + 32) (smSyn (smA 1) h3 h5) ∧
      PFr synClob [(0xb0000 + 256 * g + 32, 0xb0000 + 256 * g + 56)] s t := by
  obtain ⟨t0, hst0, hpt, hnd, hfr⟩ := syn1_run origPrep_pa hg hpc h31 hx3 hx5 hq3 hq5
  obtain ⟨sa1, sa2⟩ := pblk_pair_hi bSyn1A hc (by decide) (by decide) hpc (by pevSafe [bSyn1A.res])
  let u1 := bSyn1A.res.toState s
  have u1_31 : u1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl s _ .x31 (by decide)).trans h31
  obtain ⟨sb1, sb2⟩ := pblk_pair_hi bSyn1B hc (by decide) (by decide) (s := u1) rfl (by
    pevSafe [bSyn1B.res, u1_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u2 := bSyn1B.res.toState u1
  have u2_31 : u2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u1 _ .x31 (by decide)).trans u1_31
  obtain ⟨sc1, sc2⟩ := pblk_pair_hi bSyn1C hc (by decide) (by decide) (s := u2) rfl (by
    pevSafe [bSyn1C.res, u2_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u3 := bSyn1C.res.toState u2
  have u3_31 : u3.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u2 _ .x31 (by decide)).trans u2_31
  obtain ⟨sd1, sd2⟩ := pblk_pair_hi bSyn1D hc (by decide) (by decide) (s := u3) rfl (by
    pevSafe [bSyn1D.res, u3_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  have heq : t0 = bSyn1D.res.toState u3 := Steps.det hst0 (((sa2.trans sb2).trans sc2).trans sd2)
  subst heq
  exact ⟨_, ((sa1.trans sb1).trans sc1).trans sd1, hpt, hnd, hfr⟩
theorem syn2_run_vm {im : Image} {sEmitPC : Word} (hc : PaVm im sEmitPC)
    {s : MachineState} {g : Nat} {h6 h7 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 312) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx6 : PNd s (0xb0000 + 256 * g + 32 * 6) (mergeNodeOf h6))
    (hx7 : PNd s (0xb0000 + 256 * g + 32 * 7) (mergeNodeOf h7))
    (hq6 : readPair s (W (0x40000 + 32 * 6)) = rq56 h6)
    (hq7 : readPair s (W (0x40000 + 32 * 7)) = rq56 h7) :
    ∃ t, SafeSteps im s 57 66 t ∧ t.pc = pcP 369 ∧
      PNd t (0xb0000 + 256 * g + 64) (smSyn (smA 2) h6 h7) ∧
      PFr synClob [(0xb0000 + 256 * g + 64, 0xb0000 + 256 * g + 88)] s t := by
  obtain ⟨t0, hst0, hpt, hnd, hfr⟩ := syn2_run origPrep_pa hg hpc h31 hx6 hx7 hq6 hq7
  obtain ⟨sa1, sa2⟩ := pblk_pair_hi bSyn2A hc (by decide) (by decide) hpc (by pevSafe [bSyn2A.res])
  let u1 := bSyn2A.res.toState s
  have u1_31 : u1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl s _ .x31 (by decide)).trans h31
  obtain ⟨sb1, sb2⟩ := pblk_pair_hi bSyn2B hc (by decide) (by decide) (s := u1) rfl (by
    pevSafe [bSyn2B.res, u1_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u2 := bSyn2B.res.toState u1
  have u2_31 : u2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u1 _ .x31 (by decide)).trans u1_31
  obtain ⟨sc1, sc2⟩ := pblk_pair_hi bSyn2C hc (by decide) (by decide) (s := u2) rfl (by
    pevSafe [bSyn2C.res, u2_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  let u3 := bSyn2C.res.toState u2
  have u3_31 : u3.getReg .x31 = W (0xb0000 + 256 * (g + 1)) :=
    (SymState.regsPreserved (clob := synClob) rfl u2 _ .x31 (by decide)).trans u2_31
  obtain ⟨sd1, sd2⟩ := pblk_pair_hi bSyn2D hc (by decide) (by decide) (s := u3) rfl (by
    pevSafe [bSyn2D.res, u3_31]
    rw [synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega), synNeg hg _ (by omega) (by omega)]
    exact ⟨pavSafe (by omega) (by unfold VM_LO; omega), pavSafe (by omega) (by unfold VM_LO; omega),
      pavSafe (by omega) (by unfold VM_LO; omega)⟩)
  have heq : t0 = bSyn2D.res.toState u3 := Steps.det hst0 (((sa2.trans sb2).trans sc2).trans sd2)
  subst heq
  exact ⟨_, ((sa1.trans sb1).trans sc1).trans sd1, hpt, hnd, hfr⟩
theorem maskedGroup_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 145) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRunVm E s (do
        let hs ← seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3
        pure ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)))
      17125 5 fun t ns =>
        t.pc = pcP 389 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  have hml := maskedLanes_run_vm E hc h1 h2 hg hsrc ht1 ht2 hpc h8 h20 h28 h29 h30 h31
  refine (PRunVm.bind hml (K' := 5190) (B' := 0) fun u hs ⟨_, up, u31, und, fu⟩ => by
    have hq_frame : ∀ {a b : MachineState} {lo hi k : Nat},
        MemEqOutside [(lo, hi)] a b → 0x40100 ≤ lo → 3 ≤ k → k < 8 →
        readPair a (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) →
        readPair b (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) :=
      fun hm hlo hk3 hk hq => (readPair_frame hm (by omega) (by simp; omega)).trans hq
    obtain ⟨v1, st0, v1p, nd0, f0⟩ := syn0_run_vm hc hgB up u31 (und 3 (by decide) (by decide)).1
      (und 4 (by decide) (by decide)).1 (und 3 (by decide) (by decide)).2 (und 4 (by decide) (by decide)).2
    have v1_31 : v1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans u31
    obtain ⟨v2, st1, v2p, nd1, f1⟩ := syn1_run_vm hc hgB v1p v1_31
      ((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      ((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 3 (by decide) (by decide)).2)
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 5 (by decide) (by decide)).2)
    have v2_31 : v2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f1.1 .x31 (by decide)).trans v1_31
    obtain ⟨v3, st2, v3p, nd2, f2⟩ := syn2_run_vm hc hgB v2p v2_31
      (((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 6 (by decide) (by decide)).2))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 7 (by decide) (by decide)).2))
    obtain ⟨stJ, _⟩ := pblk_pair_hi bMJump hc (by decide) (by decide) v3p trivial
    let t := bMJump.res.toState v3
    have fJ : PFr [] [] v3 t := pfrR rfl rfl _
    have hstep := ((st0.trans st1).trans st2).trans stJ
    have fall : PFr laneClob mgR s t :=
      (((fu.trans (f0.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, by omega⟩))).trans
        (f1.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩))).trans
        (f2.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩))).trans
        (fJ.weaken (by decide) (by simp [PSub]))
    refine (PRunVm.steps hstep (PRunVm.ret (a := (List.range 8).map (smValue fun j => hs.getD (j - 3) 0))
      ⟨rfl, (fJ.1 .x31 (by decide)).trans ((f2.1 .x31 (by decide)).trans v2_31), fun j hj => ?_, fall⟩)).mono
        (by decide) le_rfl fun _ _ h => h
    have hget : ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)).getD j 0 =
        smValue (fun k => hs.getD (k - 3) 0) j := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]
    interval_cases j
    · exact ((nd0.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact (nd1.frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact nd2.frame fJ.2 (by omega) (by simp)
    · exact ((((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 4 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)).mono
    (by decide) (by decide) fun _ _ h => h
abbrev grpClob : List Reg := .x20 :: .x28 :: .x30 :: laneClob
theorem group_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 107) (h3 : s.getReg .x3 = W (smGroups gd.pos.U r))
    (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    PRunVm E s (ftsGroupM gd.pos.U gd.pos.nat r g tp) (maskCostVm ((smMasks gd.pos.U).getD r 0) g) 8 fun t ns =>
      t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 107 else pcP 391) ∧
      t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
      (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
      PFr grpClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ 1024 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  obtain ⟨u, k0, hk0, stH, up, u28, u29, u30, fH⟩ := groupHead_run_vm hc h1 h2 hg hpc h4 h20 h22 hpos
  have fH' : PFr grpClob mgR s u := fH.weaken (by decide) (by simp [PSub])
  have ut1 : PNd u (src + 64 * (g % 512)) tp.1 := ht1.frame fH.2 (by omega) (by simp)
  have ut2 : PNd u (src + 64 * (g % 512) + 32) tp.2 := ht2.frame fH.2 (by omega) (by simp)
  have u8 : u.getReg .x8 = W src := (fH.1 .x8 (by decide)).trans h8
  have u20 : u.getReg .x20 = W g := (fH.1 .x20 (by decide)).trans h20
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g) := (fH.1 .x31 (by decide)).trans h31
  have finish : ∀ {K Ktot B : Nat} {p : OracleComp HashSpec (List Node)}, 30 * 33 + K + 60 ≤ Ktot → B ≤ 8 →
      PRunVm E u p K B (fun v ns =>
        v.pc = pcP 389 ∧ v.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd v (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr laneClob mgR u v) →
      PRunVm E s p Ktot 8 fun t ns =>
        t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 107 else pcP 391) ∧
        t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr grpClob mgR s t := by
    intro K Ktot B p hK hB hrun
    refine (PRunVm.steps stH (PRunVm.andThen (M := 2) hrun fun v ns ⟨vp, v31, vnd, fv⟩ => by
      obtain ⟨stN, _⟩ := pblk_pair_hi bGNext hc (by decide) (by decide) vp trivial
      let t := bGNext.res.toState v
      have fN : PFr [.x20] [] v t := pfrR rfl rfl _
      have v3 : v.getReg .x3 = W (smGroups gd.pos.U r) := (fv.1 .x3 (by decide)).trans ((fH.1 .x3 (by decide)).trans h3)
      have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans u20
      refine ⟨t, 2, 2, le_rfl, stN, ?_, ?_, (fN.1 .x31 (by decide)).trans v31,
        fun j hj => (vnd j hj).frame fN.2 (by omega) (by simp),
        (fH'.trans (fv.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
          (fN.weaken (by decide) (by simp [PSub]))⟩
      · pev [t, bGNext.res, v3, v20, bv_ofNat_add, pult (show g + 1 < 2 ^ 64 by omega) (show smGroups gd.pos.U r < 2 ^ 64 by omega)]
        by_cases hlt : g + 1 < smGroups gd.pos.U r <;> simp [hlt] <;> rfl
      · pev [t, bGNext.res, v20, bv_ofNat_add])).mono (by omega) (by omega) fun _ _ h => h
  unfold ftsGroupM maskCostVm
  by_cases hm : smMaskedAt gd.pos.U r (g % 512) = true
  · have hm' : ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) = true := hm
    rw [if_pos hm] at up ⊢; rw [if_pos hm']
    exact finish (by decide) (by decide) (maskedGroup_run_vm E hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31)
  · have hm' : ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) ≠ true := hm
    rw [if_neg hm] at up ⊢; rw [if_neg hm']
    have hraw := rawGroup_run_vm E hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31
    refine finish (by decide) le_rfl (hraw.mono le_rfl le_rfl fun v ns ⟨vp, v31, vnd, fv⟩ =>
      ⟨vp, v31, vnd, fv.weaken (fun _ h => h) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, le_rfl⟩)⟩)
private theorem maskSumVm_rec_eq (mask : Nat) : ∀ n i,
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih j => maskCostVm mask j + ih (j + 1)) n i =
      maskSumVm mask n i
  | 0, _ => rfl
  | n + 1, i => by simp only [maskSumVm]; congr 1; exact maskSumVm_rec_eq mask n (i + 1)
private theorem row_maskSumVm_le {U r : Nat} (hU : U = 16 ∨ U = 32 ∨ U = 64) (h1 : 1 ≤ r) (h2 : r < 14) :
    maskSumVm ((smMasks U).getD r 0) (smGroups U r) 0 + 810 ≤ rowKVm r := by
  have ⟨hff, h7f, hd7, h3f, h17⟩ := maskSumVm_vals
  have h1024 : maskSumVm 0x7f 1024 0 = 2 * 9165713 := by
    rw [show (1024 : Nat) = 512 + 512 by rfl, maskSumVm_add, Nat.zero_add, maskSumVm_shift512, h7f]
  have hcase : ∀ U ∈ ([16, 32, 64] : List Nat), ∀ r < 14, 1 ≤ r →
      (let m := (smMasks U).getD r 0; let n := smGroups U r
       (m = 0xff ∧ n = 512 ∧ 9305600 + 810 ≤ rowKVm r) ∨
       (m = 0x7f ∧ n = 1024 ∧ 2 * 9165713 + 810 ≤ rowKVm r) ∨
       (m = 0xd7 ∧ n = 512 ∧ 8839310 + 810 ≤ rowKVm r) ∨
       (m = 0x3f ∧ n = 512 ∧ 8932568 + 810 ≤ rowKVm r) ∨
       (m = 0x17 ∧ n = 512 ∧ 8466278 + 810 ≤ rowKVm r)) := by decide +kernel
  have hmem : U ∈ ([16, 32, 64] : List Nat) := by rcases hU with rfl | rfl | rfl <;> decide
  rcases hcase U hmem r h2 h1 with
    ⟨hm, hn, hle⟩ | ⟨hm, hn, hle⟩ | ⟨hm, hn, hle⟩ | ⟨hm, hn, hle⟩ | ⟨hm, hn, hle⟩
  · rw [hm, hn, hff]; exact hle
  · rw [hm, hn, h1024]; exact hle
  · rw [hm, hn, hd7]; exact hle
  · rw [hm, hn, h3f]; exact hle
  · rw [hm, hn, h17]; exact hle
theorem rowPass_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : PaVm guestIm sEmitPC)
    {s : MachineState} {gd : Item} {src r : Nat} {tops : List (Node × Node)}
    (h1 : 1 ≤ r) (h2 : r < 14) (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (htlen : tops.length = nOwners gd.pos.U (r + 1)) (htp : TopsAt s src tops)
    (hpc : s.pc = pcP 85) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = 0#64)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    PRunVm E s (ftsMergeRowM gd.pos.nat gd.pos.U r tops) (rowKVm r - 90) (rowB r) fun t mg =>
      t.pc = pc 51 ∧ t.getReg .x20 = 0#64 ∧ mg.length = smGroups gd.pos.U r ∧ RowAt t r mg ∧
      PFr prepClob rowR s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ if r = 1 then 1024 else 512 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsgPos : 0 < smGroups gd.pos.U r := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsg1024 : smGroups gd.pos.U r ≤ 1024 := by split_ifs at hsgB <;> omega
  have ht512 : tops.length = 512 := by
    rw [htlen]; unfold nOwners; rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨u0, k0, hk0, st0, u0p, u0_4, u0_3, u0_31, f0⟩ := rowInit_run_vm hc h1 h2 hpc h21 h22 hul
  have f0' : PFr prepClob rowR s u0 := f0.weaken (by decide) (by simp [PSub])
  let Inv (g : Nat) (mg : List (List Node)) (u : MachineState) : Prop :=
    u.pc = (if g < smGroups gd.pos.U r then pcP 107 else pcP 391) ∧
    u.getReg .x3 = W (smGroups gd.pos.U r) ∧ u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
    u.getReg .x20 = W g ∧ u.getReg .x31 = W (0xb0000 + 256 * g) ∧
    (∀ k < g, ∀ j < 8, PNd u (0xb0000 + 256 * k + 32 * j) ((mg.getD k []).getD j 0)) ∧
    PFr prepClob rowR s u
  have hlp := PRunVm.seqFromVar (E := E) (s := u0)
    (f := fun g => ftsGroupM gd.pos.U gd.pos.nat r g (tops.getD (g % 512) 0))
    (Kf := maskCostVm ((smMasks gd.pos.U).getD r 0))
    (n := smGroups gd.pos.U r) (i0 := 0) (B := 8) Inv (fun g mg u _ hg hlen hI => by
      obtain ⟨up, u3, u4, u20, u31, und, fu⟩ := hI
      have hg' : g < smGroups gd.pos.U r := by omega
      rw [if_pos hg'] at up
      have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
      have ⟨tp1, tp2⟩ := htp (g % 512) (by omega)
      have ut1 : PNd u (src + 64 * (g % 512)) (tops.getD (g % 512) 0).1 :=
        (pnd_iff.mp tp1).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have ut2 : PNd u (src + 64 * (g % 512) + 32) (tops.getD (g % 512) 0).2 :=
        (pnd_iff.mp tp2).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hgr := group_run_vm E hc h1 h2 hg' hsrc ut1 ut2 up u3 u4 ((fu.1 .x8 (by decide)).trans h8) u20
        ((fu.1 .x22 (by decide)).trans h22) u31 ((pmem fu.2 (by decide) (by simp [rowR])).trans hpos)
      refine hgr.mono le_rfl le_rfl fun t ns ⟨tp', t20, t31, tnd, ft⟩ => ?_
      have ft' : PFr prepClob rowR u t := ft.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [rowR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000, 0xf0000), by simp [rowR], by omega, by omega⟩
        · exact ⟨(0x40000, 0x60000), by simp [rowR], le_rfl, by decide⟩)
      refine ⟨tp', (ft.1 .x3 (by decide)).trans u3, (ft.1 .x4 (by decide)).trans u4, t20, t31, fun k hk j hj => ?_, fu.trans ft'⟩
      rw [getD_push, hlen, Nat.sub_zero]
      by_cases hkg : k < g
      · rw [if_pos hkg]
        exact (und k hkg j hj).frame ft.2 (by omega) (by simp; omega)
      · have hke : k = g := by omega
        subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd j hj)
    ⟨by rw [if_pos hsgPos]; exact u0p, u0_3, u0_4, (f0.1 .x20 (by decide)).trans h20, by simpa using u0_31,
      fun _ h => absurd h (Nat.not_lt_zero _), f0'⟩
  have hcostK : 30 * k0 + (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun _ ih j => maskCostVm ((smMasks gd.pos.U).getD r 0) j + ih (j + 1)) (smGroups gd.pos.U r) 0 + 30 * 3) ≤
      rowKVm r - 90 := by
    rw [maskSumVm_rec_eq]
    have hle := row_maskSumVm_le hU h1 h2
    omega
  have hcostB : smGroups gd.pos.U r * 8 ≤ rowB r := by
    unfold rowB; split_ifs at hsgB ⊢ <;> omega
  unfold ftsMergeRowM
  refine (PRunVm.steps st0 (PRunVm.andThen (M := 3) hlp fun v mg ⟨hlen, vp, _, _, _, _, vnd, fv⟩ => by
    rw [Nat.zero_add, if_neg (by omega)] at vp
    obtain ⟨stE, _⟩ := pblk_pair_hi bGExit hc (by decide) (by decide) vp trivial
    obtain ⟨stX, _⟩ := pblk_pair_hi bExit hc (by decide) (by decide) (s := bGExit.res.toState v) rfl trivial
    let t := bExit.res.toState (bGExit.res.toState v)
    have fE : PFr [.x20] [] v (bGExit.res.toState v) := pfrR rfl rfl _
    have fX : PFr [] [] (bGExit.res.toState v) t := pfrR rfl rfl _
    have ft : PFr prepClob rowR v t :=
      (fE.weaken (by decide) (by simp [PSub])).trans (fX.weaken (by decide) (by simp [PSub]))
    refine ⟨t, 3, 3, le_rfl, stE.trans stX, by pev [t, bExit.res]; rfl,
      (fX.1 .x20 (by decide)).trans (by pev [bGExit.res]), hlen, fun _ _ k hk j hj => ?_, fv.trans ft⟩
    rw [hlen] at hk
    exact pnd_iff.mpr (((vnd k (by omega) j hj).frame fE.2 (by omega) (by simp)).frame fX.2 (by omega) (by simp)))).mono
      hcostK hcostB fun _ _ h => h
theorem prepare_run_vm {hostIm guestIm : Image} {retPC enterPC sEmitPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : PaVm guestIm sEmitPC)
    (hpos : 0 < sEmitPC.toNat) (hlt : sEmitPC.toNat < 0x8000) (hal : sEmitPC.toNat % 4 = 0)
    (hret : retPC &&& ~~~1#64 = retPC) (hse : CodeAt hostIm sEmitPC sEmitCode) :
    RowRunVm E rowKVm := by
  intro s seed gd r src dst tops hr hbuf hpc _ h20 hargs hro hdig hsd htp
  have hsp : (s.getReg .x2).toNat = 0xfa0000 := by rw [hargs.sp]; rfl
  let outR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000), stk s 144]
  have hro_keep : ∀ {u}, MemEqOutside outR s u → BookMem u := fun {u} hm =>
    ro_frame hm (fun n hn => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      unfold bookBase at hn
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hro
  have hdig_keep : ∀ {u}, MemEqOutside outR s u → DigMem u gd := fun {u} hm =>
    dig_frame hm (fun n h1 h2 h3 => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hdig
  have htp_keep : ∀ {u}, MemEqOutside outR s u →
      r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt u src tops := fun {u} hm =>
    htp.imp id fun ⟨hl, ht⟩ => ⟨hl, tops_frame hm (by unfold buffers at hbuf; omega)
      (by rw [hl]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
      (fun n hn1 hn2 => by
        simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
        have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
        rintro _ (rfl | rfl | rfl | rfl) <;> omega) ht⟩
  suffices PRunVm E s (prepareM seed gd r tops) (rowKVm r) (rowB r) fun u q =>
      u.pc = pc 51 ∧ u.getReg .x20 = 0 ∧ OwEnv u q.1 gd r src dst tops q.2 ∧ MemEqOutside outR s u by
    exact this.conseq le_rfl fun u q c ⟨⟨h1, h2, h3, h4⟩, hc⟩ _ => ⟨h1, h2, h3, h4, hc⟩
  obtain ⟨st0, _⟩ := pblk_pair_lo bEntry0 hc (by decide) hpc trivial
  let u0 := bEntry0.res.toState s
  have f0 : PFr [] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 0 then pcP 84 else pcP 1 := by
    pev [u0, bEntry0.res, hargs.h22]; clear * - hr; revert r; decide +kernel
  by_cases hr0 : r = 0
  · subst r
    rw [if_pos rfl] at hp0
    obtain ⟨stX, _⟩ := pblk_pair_hi bExit hc (by decide) (by decide) hp0 trivial
    let t := bExit.res.toState u0
    have ft : PFr [] [] s t := f0.trans (pfrR rfl rfl _)
    have hme : MemEqOutside outR s t := fun a _ => ft.2 a (by simp)
    simp only [prepareM, if_neg (by decide : ¬ (0 : Nat) = 14), pure_bind, ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl, seqM]
    refine (PRunVm.steps (st0.trans stX) (PRunVm.ret (a := ([], []))
      ⟨by pev [t, bExit.res]; rfl, (ft.1 .x20 (by decide)).trans h20,
       ⟨rfl, fun h => by omega, hro_keep hme, hdig_keep hme, fun h => by omega,
        args_of_prepClob hargs (ft.1.mono (by decide)), htp_keep hme⟩, hme⟩)).mono
      (by unfold rowKVm; decide) (by unfold rowB; decide) fun _ _ h => h
  rw [if_neg hr0] at hp0
  obtain ⟨st1, _⟩ := pblk_pair_lo bEntry1 hc (by decide) hp0 trivial
  let u1 := bEntry1.res.toState u0
  have f1 : PFr [.x5] [] s u1 := (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
  have hp1 : u1.pc = if r = 14 then pcP 3 else pcP 85 := by
    pev [u1, bEntry1.res, (f0.1 .x22 (by decide)).trans hargs.h22]
    clear * - hr hr0; revert r; decide +kernel
  by_cases hr14 : r = 14
  · subst r
    rw [if_pos rfl] at hp1
    have hrun := seeds_run_vm E hc hpos hlt hal hret hse (htPos_lt gd.pos) hp1
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos)
      (seed_frame f1.2 (by simp) hsd)
    simp only [prepareM, if_pos rfl, ftsMergeRowM, show smGroups gd.pos.U 14 = 0 from rfl, seqM, pure_bind]
    refine (PRunVm.steps (st0.trans st1) (PRunVm.bind hrun (K' := 0) (B' := 0) fun t seeds ⟨tp, tsd, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (by decide) (by
            intro q hq; simp only [seedR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRunVm.ret ⟨tp, (ft.1 .x20 (by decide)).trans ((f1.1 .x20 (by decide)).trans h20),
        ⟨rfl, fun _ h => by omega, hro_keep fall.2, hdig_keep fall.2, fun _ => tsd,
         args_of_prepClob hargs fall.1, Or.inl rfl⟩, fall.2⟩)).mono
      (by unfold rowKVm; decide) (by unfold rowB D_CALLS; decide) fun _ _ h => h
  · rw [if_neg hr14] at hp1
    have h1 : 1 ≤ r := by omega
    have h2 : r < 14 := by omega
    obtain ⟨htlen, htps⟩ := htp.resolve_left hr14
    have hrun := rowPass_run_vm E hc h1 h2 hbuf.1 htlen
      (tops_frame f1.2 (by unfold buffers at hbuf; omega)
        (by rw [htlen]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
        (by simp) htps)
      hp1 ((f1.1 .x8 (by decide)).trans hargs.h8) ((f1.1 .x20 (by decide)).trans h20)
      ((f1.1 .x21 (by decide)).trans hargs.h21) ((f1.1 .x22 (by decide)).trans hargs.h22)
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos) ((f1.2 0x1118#64 (by simp)).trans hdig.uLog)
    simp only [prepareM, if_neg hr14, pure_bind]
    refine (PRunVm.steps (st0.trans st1) (PRunVm.bind hrun (K' := 0) (B' := 0) fun t mg ⟨tp, t20, hlen, hrow, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (fun _ h => h) (by
            intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0xb0000, 0xf0000), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRunVm.ret ⟨tp, t20,
        ⟨hlen, hrow, hro_keep fall.2, hdig_keep fall.2, fun h => absurd h hr14,
         args_of_prepClob hargs fall.1, htp_keep fall.2⟩, fall.2⟩)).mono
      (by have he0 : bEntry0.res.steps = 1 := rfl
          have he1 : bEntry1.res.steps = 2 := rfl
          unfold rowKVm; split_ifs <;> omega) (by omega) fun _ _ h => h
end RowPassVm
end ShrincsGolfCandidate.S2769.Machine.SignVmPrep
