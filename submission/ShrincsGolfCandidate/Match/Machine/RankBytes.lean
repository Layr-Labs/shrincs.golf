-- Modified 2026-12-16 by PiHiker. Connect a stream of 32-bit cells to the 64-bit data layout.
import ShrincsGolfCandidate.Match.Machine.RankLoop
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def octets (c : Cell) : List Byte := (List.range 4).map fun j => extractByte (c.zeroExtend 64) j

def serial (xs : List Cell) := xs.flatMap octets

theorem size (xs : List Cell) : (serial xs).length = 4*xs.length := by
  simp [serial,List.length_flatMap,octets,List.sum_replicate,Nat.mul_comm]

theorem two (x y : Cell) (xs : List Cell) :
    serial (x::y::xs) = octets x ++ octets y ++ serial xs := by
  simp only [serial,List.flatMap_cons,List.append_assoc]

private theorem byte_bit (x : Cell) (i : Nat) (h : i < 32) :
    ((octets x)[i/8]?.getD 0).getLsbD (i%8) = x.getLsbD i := by
  rw [octets,List.getElem?_eq_getElem (by simp;omega),Option.getD_some,
      List.getElem_map,List.getElem_range,extractByte_getLsbD,
      show i/8*8+i%8=i by omega,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
      decide_eq_true (by omega),decide_eq_true (by omega)]
  rfl

private theorem unpack (x y : Cell) :
    extractWord32 (bytesToWordLE (octets x ++ octets y)) 0 = x ∧
    extractWord32 (bytesToWordLE (octets x ++ octets y)) 1 = y := by
  have lx : (octets x).length = 4 := rfl
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h := congrArg (fun b : Byte => b.getLsbD (i%8))
      (extractByte_bytesToWordLE (octets x ++ octets y) (i/8) (by omega))
    rw [extractByte_getLsbD,decide_eq_true (by omega),Bool.true_and,
      show i/8*8+i%8=i by omega,List.getElem?_append_left (by omega),byte_bit _ _ hi] at h
    simpa only [extractWord32,Nat.zero_mul,BitVec.ushiftRight_zero,
      BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
      decide_eq_true hi,Bool.true_and] using h
  · have h := congrArg (fun b : Byte => b.getLsbD (i%8))
      (extractByte_bytesToWordLE (octets x ++ octets y) (4+i/8) (by omega))
    rw [extractByte_getLsbD,decide_eq_true (by omega),Bool.true_and,
      show (4+i/8)*8+i%8=i+32 by omega,List.getElem?_append_right (by omega),
      lx,show 4+i/8-4=i/8 by omega,byte_bit _ _ hi] at h
    simp only [extractWord32,Nat.one_mul,BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and,BitVec.getLsbD_ushiftRight]
    simpa only [Nat.add_comm] using h

private theorem unique (w v : Word)
    (lo : extractWord32 w 0 = extractWord32 v 0)
    (hi : extractWord32 w 1 = extractWord32 v 1) : w = v := by
  have a := congrArg BitVec.toNat lo
  have b := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight] at a b
  apply BitVec.eq_of_toNat_eq
  omega

private theorem pair (x y : Cell) {s : MachineState} {a : Nat}
    (ha : a%8=0) (hb : a+8 ≤ MEMORY_BYTES) :
    DataAt (octets x ++ octets y) a s ↔ read s a = x ∧ read s (a+4) = y := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have av : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have bv : (W (a+4)).toNat = a+4 := bv_ofNat_toNat_of_lt (by omega)
  have left : alignToDword (W a) = W a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,av];omega
  have right : alignToDword (W (a+4)) = W a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,av,bv];omega
  have len : (octets x ++ octets y).length = 8 := rfl
  simp only [read,MachineState.getWord32,left,right,byteOffset_eq,av,bv,
    show a%8/4=0 by omega,show (a+4)%8/4=1 by omega]
  obtain ⟨l,r⟩ := unpack x y
  constructor
  · intro d
    have m := d 0 (by omega)
    rw [Nat.mul_zero,Nat.add_zero,List.drop_zero,List.take_of_length_le (by omega)] at m
    rw [W,m]
    exact ⟨l,r⟩
  · rintro ⟨u,v⟩ i hi
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero,List.drop_zero,List.take_of_length_le (by omega)]
    exact unique _ _ (u.trans l.symm) (v.trans r.symm)

theorem serial_iff {s : MachineState} (xs : List Cell) {a : Nat}
    (ha : a%8=0) (hb : a+4*xs.length ≤ MEMORY_BYTES) (ev : xs.length % 2 = 0) :
    DataAt (serial xs) a s ↔ Stream s a xs := by
  match xs with
  | [] =>
    constructor
    · intro _ i hi; simp at hi
    · intro _ i hi; simp [serial] at hi
  | [_] => simp at ev
  | x::y::zs =>
    simp only [List.length_cons] at hb ev
    have l : (octets x ++ octets y).length = 8 := rfl
    have ih := serial_iff (s:=s) zs (a:=a+8) (by omega) (by omega) (by omega)
    rw [two,Stream.cons,Stream.cons,show a+4+4=a+8 by omega]
    constructor
    · intro d
      obtain ⟨p,q⟩ := DpBoot.split_data (b:=a+8) d (by omega) (by omega)
      obtain ⟨u,v⟩ := (pair x y ha (by omega)).mp p
      exact ⟨u,v,ih.mp q⟩
    · rintro ⟨u,v,d⟩
      exact joinData ((pair x y ha (by omega)).mpr ⟨u,v⟩) (ih.mpr d) (by omega) (by omega)
termination_by xs.length

end ShrincsGolfCandidate.S2769.Machine.RankBoot
