-- Modified 2026-12-16 by PiHiker. Exact byte layout of the unpadded rank suffix.
import ShrincsGolfCandidate.Match.Machine.TailLoop
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def limit := (part 16).take 8
def divCells := suffixDivisors.reverse.map (BitVec.ofNat 32) ++ [0#32]
def infoBlock := (part 18).take 576
def rounds := ((part 18).drop 712).take 120
def packed := limit ++ (serial divCells ++ (infoBlock ++ rounds))
def layout := part 16 ++ (part 17 ++ (infoBlock ++ (List.replicate 136 0 ++ (rounds ++ List.replicate 592 0))))

theorem hlimit : limit.length = 8 := by decide +kernel
theorem hdiv : divCells.length = 44 := by decide +kernel
theorem hdivs : (serial divCells).length = 176 := by rw [size,hdiv]
theorem hmeta : infoBlock.length = 576 := by decide +kernel
theorem hrnd : rounds.length = 120 := by decide +kernel
theorem htop : (part 16).length = 16 := by decide +kernel
theorem hwide : (part 17).length = 688 := by decide +kernel
theorem len : packed.length = 880 := by
  simp only [packed,List.length_append,hlimit,hdivs,hmeta,hrnd]
theorem output_eq : (dataSections.drop 16).flatMap Prod.snd = layout := by decide +kernel
theorem output_len : layout.length = 2128 := by
  simp only [layout,List.length_append,htop,hwide,hmeta,List.length_replicate,hrnd]

theorem div_value : ∀ i < 86,
    bytesToWordLE (((part 17).drop (8*i)).take 8) =
      if i%2=0 then (divCells.getD (i/2) 0).zeroExtend 64 else 0 := by
  decide +kernel

variable {s t : MachineState}

theorem spread_data (input : DataAt (serial divCells) 0xfffc98 s)
    (wr : Written .spread 0xfffc90 0xfff7c0 43 s t) : DataAt (part 17) 0xfff7c0 t := by
  have cells := (serial_iff divCells (a:=0xfffc98) (by decide)
    (by rw [hdiv];decide) (by rw [hdiv])).mp input
  intro i hi
  rw [hwide] at hi
  rw [div_value i (by omega)]
  have v := wr (i/2) (by omega) (i%2) (by change 8*(i%2)<16;omega)
  have vi : i/2 < divCells.length := by rw [hdiv];omega
  simp only [Op.pitch,Op.inc,Op.value,
    show 0xfff7c0+16*(i/2)+8*(i%2)=0xfff7c0+8*i by omega,
    show 0xfffc90+4*(i/2)+8=0xfffc98+4*(i/2) by omega,cells _ vi] at v
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem vi,Option.getD_some]
  exact v

theorem copy_data {a d n : Nat} {data : List Byte} (ns : data.length = 8*n)
    (input : DataAt data a s) (wr : Written .copy a d n s t) : DataAt data d t := by
  intro i hi
  have v := wr i (by omega) 0 (by decide)
  exact v.trans (input i hi)

theorem clear_data {a d n : Nat} (wr : Written .clear a d n s t) :
    DataAt (List.replicate (8*n) 0) d t := by
  intro i hi
  rw [List.length_replicate] at hi
  have v := wr i (by omega) 0 (by decide)
  rw [List.drop_replicate,List.take_replicate,min_eq_left (by omega)]
  exact v

theorem keep {a d e : Nat} {xs : List Byte}
    (hd : DataAt xs a s) (fr : MemEqOutside [(d,e)] s t)
    (hi : a+xs.length ≤ MEMORY_BYTES) (outside : a+xs.length ≤ d ∨ e ≤ a) : DataAt xs a t := by
  apply DpBoot.keep_data hd _ hi
  intro q lo hq
  exact fr q (by simp;omega)

theorem merge {s t u : MachineState} {a b c : Nat}
    (f : MemEqOutside [(a,b)] s t) (g : MemEqOutside [(b,c)] t u) (ab : a ≤ b) (bc : b ≤ c) :
    MemEqOutside [(a,c)] s u := by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact (g q (by simp;omega)).trans (f q (by simp;omega))

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail
