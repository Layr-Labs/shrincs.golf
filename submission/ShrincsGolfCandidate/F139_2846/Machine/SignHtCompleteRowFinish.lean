import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (NodeAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl (Fixed)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth (authOffset range slot)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame (Valid access)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13, .x21]
abbrev frame (l : Fin 4) (k : Nat) := if k < htH l then range (authOffset l + k - 1) else []

def AuthAt (s : MachineState) (l : Fin 4) (k : Nat) (node : NodeM) : Prop :=
  s.getMem (slot (authOffset l + k - 1)) = (packNodeM node).1 ∧
  s.getMem (slot (authOffset l + k - 1) + 8#64) = (packNodeM node).2

private theorem fixed_same {s t : MachineState} {p tree : Word} {l : Fin 4} {lf : Nat}
    (h : Fixed s p tree l lf) (hr : RegsPreserved clobbers s t)
    (hm : ∀ d ≤ 48, t.getMem (p + BitVec.ofNat 64 d) = s.getMem (p + BitVec.ofNat 64 d)) :
    Fixed t p tree l lf :=
  ⟨(hr .x2 (by decide)).trans h.stack, (hr .x8 (by decide)).trans h.treeReg,
    (hr .x19 (by decide)).trans h.answerReg, (hr .x22 (by decide)).trans h.radixReg,
    (hr .x23 (by decide)).trans h.strideReg, (hr .x26 (by decide)).trans h.heightReg,
    (hm 8 (by decide)).trans h.wirePtr, (hm 16 (by decide)).trans h.offsetPtr,
    (hm 24 (by decide)).trans h.childPtr, (hm 32 (by decide)).trans h.parentPtr,
    (hm 40 (by decide)).trans h.header, (hm 48 (by decide)).trans h.selectedMem⟩

theorem finish (s : MachineState) (p tree : Word) (l : Fin 4) (lf k : Nat) (node : NodeM)
    (hl : l ≠ 3) (hp : Valid p) (hStack : 0x8000 ≤ p.toNat) (hLf : lf < 1024) (hk : 0 < k ∧ k ≤ htH l)
    (hpc : s.pc = 0x2510#64) (h : Fixed s p tree l lf)
    (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hOffset : s.getByte (SignHtCompleteRowControl.offsetAddr l) = BitVec.ofNat 8 (authOffset l))
    (hNode : k < htH l → NodeAt s ((lf / 2 ^ k) ^^^ 1) node) :
    ∃ n t, n ≤ 22 ∧ Steps signImage s n n t ∧
      t.pc = (if k < htH l then 0x2470#64 else 0x2568#64) ∧ Fixed t p tree l lf ∧
      t.getReg .x21 = BitVec.ofNat 64 (k + 1) ∧
      (k < htH l → AuthAt t l k node) ∧ RegsPreserved clobbers s t ∧ MemEqOutside (frame l k) s t := by
  obtain ⟨u, hsu, huPc, huReg, huMem⟩ := SignHtCompleteRowControl.branch s l k hk.2 hpc hHeight h.heightReg
  have huvReg : RegsPreserved clobbers s u := huReg.mono (by intro r h; cases h)
  have hu := fixed_same h huvReg (by intro d _; simp only [MachineState.getMem, huMem])
  have huHeight := (huReg .x21 (by decide)).trans hHeight
  by_cases hAuth : k < htH l
  · rw [if_pos hAuth] at huPc
    have huOffset : u.getByte (SignHtCompleteRowControl.offsetAddr l) = BitVec.ofNat 8 (authOffset l) := by
      simpa only [MachineState.getByte, MachineState.getMem, huMem] using hOffset
    obtain ⟨v, huv, hvPc, hvOff, hvReg, hvMem⟩ := SignHtCompleteRowControl.read_offset u p tree l lf hp huPc hu huOffset
    have hvRegs := huvReg.trans hvReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hvsMem := hvMem.trans huMem
    have hv := fixed_same h hvRegs (by intro d _; simp only [MachineState.getMem, hvsMem])
    have hvHeight := (hvReg .x21 (by decide)).trans huHeight
    have hvNode : NodeAt v ((lf / 2 ^ k) ^^^ 1) node := by
      simpa only [NodeAt, MachineState.getMem, hvsMem] using hNode hAuth
    have hIndex : authOffset l + k - 1 < 36 := by
      fin_cases l <;> first | contradiction |
        (simp (config := {decide := true}) [authOffset, htH] at hAuth ⊢; omega)
    have hMax : k ≤ 10 := hk.2.trans (by fin_cases l <;> decide)
    obtain ⟨w, hvw, hwPc, hw0, hw1, hwReg, hwMem⟩ := SignHtCompleteRowAuth.copy v p l lf k node hLf ⟨hk.1, hMax⟩
      hIndex hvPc hv.stack (access p hp 8 (by decide) (by decide)) (access p hp 48 (by decide) (by decide))
      hvOff hvHeight hv.selectedMem hv.wirePtr hvNode
    have hwClob := hvRegs.trans hwReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hwHs (off : Nat) (ho : off ≤ 48) : w.getMem (p + BitVec.ofNat 64 off) = s.getMem (p + BitVec.ofNat 64 off) := by
      rw [hwMem _ ?_]
      · simp only [MachineState.getMem, hvsMem]
      · intro r hr
        rcases List.mem_singleton.mp hr with rfl
        right
        have hP := hp.2
        rw [address_toNat _ _ (by omega)]
        simp only [Prod.snd]
        omega
    have hw := fixed_same h hwClob hwHs
    obtain ⟨t, hwt, htPc, htHeight, htReg, htMem⟩ := SignHtCompleteRowControl.advance w l k hk.2 hwPc
      ((hwReg .x21 (by decide)).trans hvHeight) hw.heightReg
    have htRegs := hwClob.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    refine ⟨22, t, le_rfl, ((hsu.trans huv).trans hvw).trans hwt, htPc,
      fixed_same h htRegs (fun d hd => (by simp only [MachineState.getMem, htMem] :
        t.getMem (p + BitVec.ofNat 64 d) = w.getMem (p + BitVec.ofNat 64 d)).trans (hwHs d hd)),
      htHeight, ?_, htRegs, ?_⟩
    · intro _
      simpa only [AuthAt, MachineState.getMem, htMem] using And.intro hw0 hw1
    · rw [frame, if_pos hAuth]
      simpa only [MemEqOutside, MachineState.getMem, htMem, hvsMem] using hwMem
  · rw [if_neg hAuth] at huPc
    obtain ⟨t, hut, htPc, htHeight, htReg, htMem⟩ := SignHtCompleteRowControl.advance u l k hk.2 huPc huHeight hu.heightReg
    have htRegs := huvReg.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hts := htMem.trans huMem
    exact ⟨3, t, by decide, hsu.trans hut, htPc,
      fixed_same h htRegs (by intro d _; simp only [MachineState.getMem, hts]),
      htHeight, fun hh => (hAuth hh).elim, htRegs, by intro a _; simp only [MachineState.getMem, hts]⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowFinish
