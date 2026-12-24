import ShrincsGolfCandidate.Match.Machine.NttDispatch
import ShrincsGolfCandidate.Match.Machine.Rod
set_option debug.skipKernelTC true

/-! # From generated rows to the complete runtime byte array -/

namespace ShrincsGolfCandidate.S2769.Machine.NttBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem joinData {xs ys : List Byte} {t : MachineState} {a b : Nat}
    (hx : DataAt xs a t) (hy : DataAt ys b t) (hb : a+xs.length=b) (h8 : xs.length%8=0) :
    DataAt (xs++ys) a t := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hl : 8*i < xs.length
  · rw [Machine.drop_take_left (by omega)]
    exact hx i hl
  · have rhs := hy (i-xs.length/8) (by omega)
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega),List.nil_append]
    rw [show b+8*(i-xs.length/8) = a+8*i by omega,
      show 8*(i-xs.length/8) = 8*i-xs.length by omega] at rhs
    exact rhs

/-- The generator has an internal exit jump, with a separate displacement
for each placement. Reassemble the old padding and trailing static bytes. -/
theorem install {image : Image} {pc : Word} {exit : BitVec 32}
    {s : MachineState} {a : Nat} {suffix : List Byte}
    (hc : CodeAt image pc (driver exit))
    (jump : ∃ off, decodeInstruction exit = some (.base (.JAL .x0 off)) ∧
      pc+232#64+signExtend21 off = 0x13dc#64)
    (hp : s.pc = pc)
    (hr : s.getReg .x2 = W (a+74624)) (ha : a%8 = 0) (hb : a+74624+suffix.length ≤ MEMORY_BYTES)
    (pad : s.getMem (W (a+74616)) = 0#64) (ss : DataAt suffix (a+74624) s) :
    ∃ t steps cost, Steps image s steps cost t ∧ steps ≤ 13300000 ∧ cost ≤ 13300003 ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W a ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ suffix) a t ∧
      MemEqOutside [(a,a+74616)] s t := by
  obtain ⟨off,dec,ret⟩ := jump
  obtain ⟨t,j,st,jb,pt,rt,_,_,gen,mt⟩ :=
    NttGen.gen_run hc dec ret a ha (by omega) s hp hr
  change j ≤ 13300000 at jb
  have cb : j+3 ≤ 13300003 := by omega
  have read (i : Nat) (hi : a+74616 ≤ i) (hi' : i < MEMORY_BYTES) :
      t.getMem (W i) = s.getMem (W i) := by
    apply mt
    simp only [List.mem_singleton,forall_eq]
    right
    rw [W,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi'; omega)]
    exact hi
  have zeros : DataAt (List.replicate 8 0) (a+74616) t := by
    intro i hi
    rw [List.length_replicate] at hi
    obtain rfl : i=0 := by omega
    exact (read (a+74616) le_rfl (by omega)).trans pad
  have installed : DataAt suffix (a+74624) t := by
    intro i hi
    exact (read (a+74624+8*i) (by omega) (by omega)).trans (ss i hi)
  refine ⟨t,j,j+3,st,jb,cb,pt,rt,?_,mt⟩
  refine joinData (joinData gen zeros (by rw [Ntt.data_length])
    (by rw [Ntt.data_length])) installed ?_ ?_
  · rw [List.length_append,List.length_replicate,Ntt.data_length]
  · rw [List.length_append,List.length_replicate,Ntt.data_length]


end ShrincsGolfCandidate.S2769.Machine.NttBoot
