import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFlags

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodeLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodes
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFlags

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

def words (p : Parts) (kind : Kind) : Fin kind.count → Node :=
  match kind with
  | .chain => fun i => nodeCWords (p.chains i)
  | .merkle => fun i => packNodeM (p.merkles i)

def payloadByte (p : Parts) (kind : Kind) (i : Fin kind.count) (j : Nat) : Byte :=
  if j < 8 then extractByte (words p kind i).1 j
  else extractByte (words p kind i).2 (j - 8)

def flag (p : Parts) (i : Fin 136) : BitVec 1 := (p.chains i).2.1.extractLsb' 56 1

def BitsAt (s : MachineState) (p : Parts) (count : Nat) : Prop :=
  ∀ i : Fin 136, (s.getByte (flagByte i.val)).getLsbD (i.val % 8) =
    (decide (i.val < count) && (flag p i).getLsbD 0)

def flagsFrame : Kind → List (Nat × Nat)
  | .chain => [(2675, 2692)]
  | .merkle => []

private def endPC : Kind → Word
  | .chain => 0x2980#64
  | .merkle => 0x2a00#64

private def copyCycles : Kind → Nat
  | .chain => 100
  | .merkle => 89

private def copySteps : Kind → Nat
  | .chain => 97
  | .merkle => 89

private theorem slot_words (s : MachineState) (p : Parts) (kind : Kind)
    (hw : WireSlots.At s p) (i : Fin kind.count) :
    s.getMem (kind.addr i.val) = (words p kind i).1 ∧
      s.getMem (kind.addr i.val + 8#64) = (words p kind i).2 := by
  cases kind
  · have he : Kind.addr .chain i.val = WireSlots.chainAddr i := by
      change word (24 * (i.val + 341) + 8) = word 0x2000 + word (24 * i.val)
      rw [bv_ofNat_add]
      congr 1
      omega
    rw [he]
    exact ⟨(hw.chains i).1, (hw.chains i).2.1⟩
  · have he : Kind.addr .merkle i.val = WireSlots.merkleAddr i := by
      change word (0x2cd8 + 16 * i.val) = word 0x2cd8 + word (16 * i.val)
      rw [bv_ofNat_add]
    rw [he]
    exact hw.merkles i

private theorem flag_word (s : MachineState) (p : Parts) (hw : WireSlots.At s p) (i : Fin 136) :
    s.getMem (flagAddr i.val) = (flag p i).zeroExtend 64 := by
  have ha : flagAddr i.val = WireSlots.chainAddr i + 16#64 := by
    unfold flagAddr WireSlots.chainAddr
    rw [bv_ofNat_add, bv_ofNat_add]
    congr 1
    omega
  rw [ha, (hw.chains i).2.2]
  apply BitVec.eq_of_toNat_eq
  have h := (p.chains i).2.1.isLt
  simp only [NodeSlots.chainSlot, nodeCBit120, flag, BitVec.toNat_ofNat, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem outside_payload (kind : Kind) (i : Fin kind.count) (a : Word)
    (h : 2660 ≤ a.toNat) :
    Outside [(kind.out i.val, kind.out i.val + 15)] a := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r
  have hi := i.isLt
  right
  cases kind <;> simp only [Kind.count, Kind.out, Kind.start] at * <;> omega

private theorem lift_frame (kind : Kind) (i : Nat) (hi : i < kind.count)
    {s t : MachineState} {k c : Nat} (hs : Steps signImage s k c t)
    (hf : ByteFrame ([(kind.out i, kind.out i + 15)] ++ flagsFrame kind) s t) :
    MemEqOutside [(80, 2696)] s t := by
  apply (hf.mono ?_).to_frame hs (by simp)
  intro x hx r hr
  have h := hx (80, 2696) (by simp)
  cases kind <;> simp only [flagsFrame, List.singleton_append, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl
    · simp only [Kind.count, Kind.out, Kind.start] at *
      omega
    · omega
  · subst r
    simp only [Kind.count, Kind.out, Kind.start] at *
    omega

private theorem one (s : MachineState) (p : Parts) (kind : Kind) (i : Fin kind.count)
    (hc : Cursor s kind i.val) (hw : WireSlots.At s p)
    (hbits : kind = .chain → BitsAt s p i.val) :
    ∃ t, Steps signImage s (copySteps kind) (copyCycles kind) t ∧
      (if i.val + 1 = kind.count then t.pc = endPC kind else Cursor t kind (i.val + 1)) ∧
      (∀ j < 15, t.getByte (word (kind.out i.val + j)) = payloadByte p kind i j) ∧
      (kind = .chain → BitsAt t p (i.val + 1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x9 = s.getReg .x9 ∧
      ByteFrame ([(kind.out i.val, kind.out i.val + 15)] ++ flagsFrame kind) s t := by
  obtain ⟨v, hstep, hpv, hv, hf, hr, h15⟩ := copyPayload kind i.val s hc i.isLt
  have hp (j : Nat) (hj : j < 15) : v.getByte (word (kind.out i.val + j)) = payloadByte p kind i j := by
    obtain ⟨h0, h1⟩ := slot_words s p kind hw i
    rw [hv j hj, h0, h1]
    rfl
  have h10 := (hr .x10 (by decide)).trans hc.index
  have h11 := (hr .x11 (by decide)).trans hc.lo
  have h12 := (hr .x12 (by decide)).trans hc.hi
  have h13 := (hr .x13 (by decide)).trans hc.count
  have h14 := (hr .x14 (by decide)).trans hc.source
  cases kind with
  | merkle =>
    obtain ⟨ht, htpc, hMem, hregs⟩ := merkle_advance v i.val i.isLt hpv h10 h11 h12 h13 h14
    let t := merkleNext.res.toState v
    have hByte (a : Word) : t.getByte a = v.getByte a := by
      change extractByte ((merkleNext.res.toState v).mem (alignToDword a)) _ = _
      rw [hMem]
      rfl
    exact ⟨t, hstep.trans ht, htpc, fun j hj => (hByte _).trans (hp j hj),
      fun h => Kind.noConfusion h, (hregs _ (by decide)).trans (hr _ (by decide)),
      (hregs _ (by decide)).trans (hr _ (by decide)), fun a ha => (hByte a).trans (hf a (by simpa [flagsFrame] using ha))⟩
  | chain =>
    obtain ⟨t, ht, htpc, hbyte, htFrame, htRegs⟩ :=
      insert v i.val i.isLt hpv (h15 rfl) h10 h11 h12 h13 h14
    have hf' : MemEqOutside [(80, 2696)] s v :=
      lift_frame .chain i.val i.isLt hstep (hf.mono (by intro a hh r hm; exact hh r (List.mem_append.mpr (.inl hm))))
    have hw' : WireSlots.At v p := hw.of_frame hf' (by simp)
    have hi : i.val < 136 := i.isLt
    refine ⟨t, hstep.trans ht, htpc, ?_, ?_,
      (htRegs _ (by decide)).trans (hr _ (by decide)),
      (htRegs _ (by decide)).trans (hr _ (by decide)), ?_⟩
    · intro j hj
      rw [htFrame _ ?_, hp j hj]
      intro r hr'
      simp only [List.mem_singleton] at hr'
      subst r
      left
      change (word (80 + 15 * i.val + j)).toNat < 2675 + i.val / 8
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    · intro _ j
      have hj := j.isLt
      have ha (k : Fin 136) : (flagByte k.val).toNat = 2675 + k.val / 8 :=
        bv_ofNat_toNat_of_lt (by have := k.isLt; omega)
      have hv : (v.getByte (flagByte j.val)).getLsbD (j.val % 8) =
          (decide (j.val < i.val) && (flag p j).getLsbD 0) := by
        rw [hf _ (outside_payload .chain i _ (by rw [ha]; omega)), hbits rfl j]
      by_cases he : j.val / 8 = i.val / 8
      · have hb : flagByte j.val = flagByte i.val := by simp only [flagByte, he]
        rw [hb, hbyte, flag_word _ _ hw' i, combine_getLsbD _ _ _ _ (by omega), ← hb, hv]
        by_cases he' : j.val % 8 = i.val % 8
        · have hij : j = i := Fin.ext (by omega)
          subst j
          simp
        · have hj' : j.val < i.val + 1 ↔ j.val < i.val := by omega
          simp [he', hj']
      · have ho : Outside [(2675 + i.val / 8, 2675 + i.val / 8 + 1)] (flagByte j.val) := by
          intro r hr'
          simp only [List.mem_singleton] at hr'
          subst r
          rw [ha]
          omega
        rw [htFrame _ ho, hv]
        simp only [show (j.val < i.val + 1) ↔ (j.val < i.val) by omega]
    · intro a ha'
      have h₁ : Outside [(2675 + i.val / 8, 2675 + i.val / 8 + 1)] a := by
        intro r hr'
        simp only [List.mem_singleton] at hr'
        subst r
        have h := ha' (2675, 2692) (by simp [flagsFrame])
        omega
      have h₂ : Outside [(Kind.out .chain i.val, Kind.out .chain i.val + 15)] a :=
        fun r hr' => ha' r (List.mem_append.mpr (.inl hr'))
      exact (htFrame a h₁).trans (hf a h₂)

private theorem loop (s : MachineState) (p : Parts) (kind : Kind) (i rem : Nat)
    (hi : i + rem = kind.count) (hc : if rem = 0 then s.pc = endPC kind else Cursor s kind i)
    (hw : WireSlots.At s p) (hbit : kind = .chain → BitsAt s p i) :
    ∃ t, Steps signImage s (copySteps kind * rem) (copyCycles kind * rem) t ∧
      t.pc = endPC kind ∧
      (∀ j : Fin kind.count, i ≤ j.val → ∀ k < 15,
        t.getByte (word (kind.out j.val + k)) = payloadByte p kind j k) ∧
      (kind = .chain → BitsAt t p kind.count) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x9 = s.getReg .x9 ∧
      ByteFrame ([(kind.out i, kind.start + 15 * kind.count)] ++ flagsFrame kind) s t := by
  induction rem generalizing i s with
  | zero =>
    exact ⟨s, Steps.refl s, hc, fun j hj => by have := j.isLt; omega,
      fun h => by simpa only [Nat.add_zero] using hi ▸ hbit h, rfl, rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    let j : Fin kind.count := ⟨i, by omega⟩
    obtain ⟨u, hstep, hp, hout, hbits, hs₂, hs₉, hfu⟩ := one s p kind j (by simpa using hc) hw hbit
    have hfu' := lift_frame kind i j.isLt hstep hfu
    have hwu : WireSlots.At u p := hw.of_frame hfu' (by simp)
    have hu : if rem = 0 then u.pc = endPC kind else Cursor u kind (i + 1) := by
      simpa only [j, show i + 1 = kind.count ↔ rem = 0 by omega] using hp
    obtain ⟨t, ht, hpc, hto, htb, ht₂, ht₉, htf⟩ :=
      ih u (i + 1) (by omega) hu hwu hbits
    refine ⟨t, (hstep.trans ht).of_eq (by simp [Nat.mul_succ, Nat.add_comm]) (by simp [Nat.mul_succ, Nat.add_comm]),
      hpc, ?_, htb, ht₂.trans hs₂, ht₉.trans hs₉, ?_⟩
    · intro k hk b hb
      by_cases h : k.val = i
      · have hek : k = j := Fin.ext h
        subst k
        rw [htf _ ?_, hout b hb]
        intro r hr
        have hh := List.mem_append.mp hr
        have hlt : (word (kind.out j.val + b)).toNat = kind.out j.val + b := by
          apply bv_ofNat_toNat_of_lt
          have hi := j.isLt
          cases kind <;> simp only [Kind.count, Kind.out, Kind.start] at * <;> omega
        rw [hlt]
        rcases hh with hh | hh
        · simp only [List.mem_singleton] at hh
          subst r
          left
          unfold Kind.out
          dsimp only [j]
          omega
        · cases kind <;> simp only [flagsFrame, List.mem_singleton, List.not_mem_nil] at hh
          subst r
          left
          change 80 + 15 * i + b < 2675
          have := j.isLt
          change i < 136 at this
          omega
      · exact hto k (by omega) b hb
    · intro a ha
      have h := ha (kind.out i, kind.start + 15 * kind.count) (by simp)
      rw [htf a ?_, hfu a ?_]
      all_goals
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_singleton] at hr
          subst r
          simp only [Kind.out, j] at *
          omega
        · exact ha r (List.mem_append.mpr (.inr hr))

private def chainInit : SymState := { SymState.init with regs := RegFile.init.set .x10 (.c 0#64) }
shrincs_block chainEnter := pathRun {} signImage 0x2900#64 6 0x28ec#64 chainInit
shrincs_block merkleEnter := pathRun {} signImage 0x29a0#64 9 0x2980#64 SymState.init

theorem chain (s : MachineState) (p : Parts) (hp : s.pc = 0x28ec#64) (h0 : s.getReg .x10 = 0#64)
    (hw : WireSlots.At s p) (hz : ∀ i : Fin 17, s.getByte (SignPackRunBitField.bitAddress i.val) = 0#8) :
    ∃ t, Steps signImage s 13197 13605 t ∧ t.pc = 0x2980#64 ∧
      (∀ i : Fin 136, ∀ j < 15, t.getByte (word (80 + 15 * i.val + j)) = payloadByte p .chain i j) ∧
      BitsAt t p 136 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x9 = s.getReg .x9 ∧
      ByteFrame [(80, 2120), (2675, 2692)] s t := by
  have hin : chainInit.toState s 0x28ec#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h0.symm
  let u := chainEnter.res.toState s
  have hs := (pathRun_sound {} signImage 0x2900#64 s 6 0x28ec#64 _ _
    chainEnter (by simp [chainEnter.res])).1
  rw [hin] at hs
  have hbit : BitsAt u p 0 := by
    intro i
    have hi := i.isLt
    change (s.getByte (flagByte i.val)).getLsbD (i.val % 8) = _
    have hz' := hz ⟨i.val / 8, by omega⟩
    change s.getByte (flagByte i.val) = 0#8 at hz'
    rw [hz']
    simp
  have hc : Cursor u .chain 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwu : WireSlots.At u p := hw.of_mem (fun _ _ _ => rfl)
  obtain ⟨t, ht, hpc, hbytes, hbits, hsp, h9, hf⟩ :=
    loop u p .chain 0 136 rfl hc hwu (fun _ => hbit)
  exact ⟨t, hs.trans ht, hpc, fun i => hbytes i (Nat.zero_le _), hbits rfl, hsp, h9, hf⟩

theorem merkle (s : MachineState) (p : Parts) (hp : s.pc = 0x2980#64) (hw : WireSlots.At s p) :
    ∃ t, Steps signImage s 3212 3212 t ∧ t.pc = 0x2a00#64 ∧
      (∀ i : Fin 36, ∀ j < 15, t.getByte (word (2120 + 15 * i.val + j)) = payloadByte p .merkle i j) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x9 = s.getReg .x9 ∧ ByteFrame [(2120, 2660)] s t := by
  let u := merkleEnter.res.toState s
  have hs := (pathRun_sound {} signImage 0x29a0#64 s 9 0x2980#64 _ _
    merkleEnter (by simp [merkleEnter.res])).1
  rw [← hp, SymState.init_toState] at hs
  have hc : Cursor u .merkle 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwu : WireSlots.At u p := hw.of_mem (fun _ _ _ => rfl)
  obtain ⟨t, ht, hpc, hbytes, _, hsp, h9, hf⟩ := loop u p .merkle 0 36 rfl hc hwu (fun h => Kind.noConfusion h)
  exact ⟨t, hs.trans ht, hpc, fun i => hbytes i (Nat.zero_le _), hsp, h9, hf⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodeLoops
