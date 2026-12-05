import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerControl

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false

def copyClob : List Reg := [.x1,.x5,.x6,.x10,.x14,.x15,.x16,.x23]

structure CopyPost (s : MachineState) (leaf level ab : Nat) (cache : Table) (t : MachineState) : Prop where
  pc : t.pc = nextCopyPC (level+1)
  count : t.getReg .x23 = BitVec.ofNat 64 (level+1)
  regs : RegsPreserved copyClob s t
  high : HighMemEqOutside [] s t
  narr : NarrEqExcept (fun j => j = ab+level) s t
  node : NarrAt t (ab+level) (cache (level,sibling (leaf/2^level)))
  cached : CarryCache.CacheAt t cache

theorem cache_of_high {s t : MachineState} {cache : Table} (hc : CarryCache.CacheAt s cache)
    (hm : HighMemEqOutside [] s t) : CarryCache.CacheAt t cache := by
  apply hc.of_mem
  intro i off _ hi ho
  apply hm
  · right
    rw [CarryCache.addr_nat hi (by rcases ho with rfl | rfl <;> decide)]
    omega
  · simp

theorem copy_step {image : Image} (lay : Layout image) (leaf level ab : Nat)
    (hf : leaf < 512) (hl : level < 9) (hab : ab+9 ≤ N_NARR) (cache : Table)
    (s : MachineState) (hpc : s.pc = PC 153)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 level)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ab) (hc : CarryCache.CacheAt s cache) :
    ∃ t, Steps image s 23 23 t ∧ CopyPost s leaf level ab cache t := by
  obtain ⟨hs,hpcu,h10,h14,h15,h16,hru,hmu⟩ := copy_read lay leaf level ab hf hl cache s hpc h20 h23 h8 hc
  let u := copyState s
  have hj : Steps image u 1 1 ((u.setReg .x1 (PC 166)).setPC 0x1d9c#64) :=
    jal_step_of_word (w := 0xe08fe0ef#32) (off := 0x1fe608#21)
      (CodeAt.fetch_at lay.codeAt 165 _ rfl u hpcu) rfl hpcu (by decide) (by decide)
  let v := (u.setReg .x1 (PC 166)).setPC 0x1d9c#64
  have hvr : RegsPreserved [.x1] u v := by
    intro r hr
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne u .x1 r (PC 166) (by simpa [eq_comm] using hr)]
  have hvm : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
  obtain ⟨w,hw,hpcw,hn,_,hmw,hrw⟩ := writeSigNode_narr lay.writeSig v rfl (ab+level) (by omega)
    (by rw [hvr .x10 (by decide)]; exact h10) (cache (level,sibling (leaf/2^level)))
    (by rw [hvr .x14 (by decide)]; exact h14)
    (by rw [hvr .x15 (by decide)]; exact h15)
    (by rw [hvr .x16 (by decide)]; exact h16)
  have hpcw' : w.pc = PC 166 := by rw [hpcw]; change (PC 166 &&& ~~~1#64) = PC 166; decide
  have hrsw : RegsPreserved copyClob s w :=
    (hru.trans (c := copyClob) hvr (by decide) (by decide)).trans hrw (fun _ h => h) (by decide)
  have hhighsw : HighMemEqOutside [] s w :=
    ((HighMemEqOutside.of_eq hmu).trans (HighMemEqOutside.of_eq hvm)).trans
      (HighMemEqOutside.of_narrWrite (by omega) hmw)
  have hnarrsw : NarrEqExcept (fun j => j = ab+level) s w :=
    ((NarrEqExcept.of_eq hmu).trans (NarrEqExcept.of_eq hvm)).trans (NarrEqExcept.of_narrWrite rfl hmw)
  obtain ⟨t,ht,hpct,h23t,hrt,hmt⟩ := copy_advance lay level hl w hpcw'
    (by rw [hrw .x23 (by decide),hvr .x23 (by decide),hru .x23 (by decide),h23])
  have hhighst := hhighsw.trans (HighMemEqOutside.of_eq hmt)
  refine ⟨t,Steps.of_eq (((hs.trans hj).trans hw).trans ht) rfl rfl,
    hpct,h23t,hrsw.trans hrt (fun _ h => h) (by decide),hhighst,
    hnarrsw.trans (NarrEqExcept.of_eq hmt),?_,cache_of_high hc hhighst⟩
  exact ⟨(hmt _).trans hn.1,(hmt _).trans hn.2.1,(hmt _).trans hn.2.2⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
