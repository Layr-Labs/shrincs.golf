import ShrincsGolfCandidate.Match.Machine.VdpSchedule
namespace ShrincsGolfCandidate.S2769.Machine.Vdp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im : Image} {s t : MachineState}
def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 → s.getMem (W q) = 0#64
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x1d14) :
    ∃ u, Steps im s 5 5 u ∧ u.pc = 0x21fc ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x11 = W (scratch 0) ∧ u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have sb := symRun_sound prepareBBlock h.prepB s hp (by simp only [prepareBBlock.res,Result.obligs,Oblig.all])
  let b := prepareBBlock.res.toState s
  have b11 : b.getReg .x11 = W (scratch 0) := by
    simp only [b,Result.toState_getReg,SymState.toState_getReg,prepareBBlock.res,
      RegFile.get,E.eval,BinOp.eval]
    rfl
  have st := symRun_sound prepareBlock h.prepare b rfl (by
    simp only [prepareBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,b11]
    decide)
  let u := prepareBlock.res.toState b
  have bm : ∀ x, b.getMem x = s.getMem x := fun _ => rfl
  refine ⟨u,sb.trans st,rfl,rfl,b11,?_,?_⟩
  · rw [show u = prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b) from rfl,
        SymState.toState_getMem]
    rfl
  · have tail : MemEqOutside [(scratch 0,scratch 0+8)] b u := by
      change MemEqOutside _ b (prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b))
      apply SymState.memEqOutside
      intro kv hk c hc
      simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
      subst kv
      have out := hc _ (List.mem_cons_self ..)
      rintro rfl
      exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
        scratch 0+8 ≤ (W (scratch 0)).toNat)) out
    intro x hx
    exact (tail x hx).trans (bm x)
def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t
theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x1d14)
    (r9 : s.getReg .x9 = W 0xff4a40) (empty : Blank s)
    (ld : DataAt FoldStream.dst 0xff3c90 s) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x21fc ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ (∀ j, 0 < j → j ≤ 11 → ∀ i < 444, t.getMem (W (scratch j + 8*i)) = 0#64) ∧
      DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff3c90,0xff4a40)] s t := by
  obtain ⟨t,st,tp,t9,tr,t0,tm⟩ := init_prefix h hp
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) e,empty q l v]
  have keep : DataAt FoldStream.dst 0xff3c90 t := by
    apply DpBoot.keep_data ld _ (by rw [FoldStream.dst_len];decide)
    intro x hx _
    exact tm x (by simp [scratch];omega)
  refine ⟨t,st,tp,tr,t9.trans r9,?_,?_,?_,keep,?_⟩
  · intro w p
    change CellRow t w p 0
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact t0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro j h1 h2 i hi
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by unfold scratch;omega))
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact tm x (by simpa using hx.1)
end ShrincsGolfCandidate.S2769.Machine.Vdp
