-- Modified 2026-12-16 by PiHiker. Frames for writing 32-bit rank entries in order.
import ShrincsGolfCandidate.Match.Machine.DpCalls
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

/-- One four-byte slot on either side of an aligned memory word. -/
def read (s : MachineState) (p : Nat) := s.getWord32 (W p)

structure Frame (a b : Nat) (s t : MachineState) : Prop where
  slot : ∀ i, i%4=0 → i+4 ≤ MEMORY_BYTES → (i < a ∨ b ≤ i) → read t i = read s i
  mem : ∀ q : Word, (q.toNat < a-a%8 ∨ b ≤ q.toNat) → t.getMem q = s.getMem q

variable {s t u : MachineState} {a b c : Nat}

theorem Frame.link (f : Frame a b s t) (g : Frame b c t u) (h : a ≤ b) (j : b ≤ c) :
    Frame a c s u := by
  constructor
  · intro i ha hi ho
    exact (g.slot i ha hi (by omega)).trans (f.slot i ha hi (by omega))
  · intro q ho
    exact (g.mem q (by omega)).trans (f.mem q (by omega))

theorem Frame.unchanged (eq : ∀ q, t.getMem q = s.getMem q) : Frame a a s t := by
  constructor
  · intro i _ _ _
    simp only [read,MachineState.getWord32,eq]
  · exact fun q _ => eq q

theorem Frame.outside (f : Frame a b s t) (h : a%8=0) :
    MemEqOutside [(a,b)] s t := by
  intro q hq
  exact f.mem q (by simpa [h] using hq)

-- The next two bit identities come from matejbester's SrRead (#974).
private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧
    extractWord32 (replaceWord32 w 1 v) 1 = v ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32, replaceWord32, hi,
      show 32+i < 64 by omega, show i < 64 by omega]
  · rw [show 4294967295#64 = (BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32 = BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes, implies_true]

private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32, replaceWord32, hi, show 32+i < 64 by omega, show i < 64 by omega,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
  simp

theorem put (s : MachineState) (p : Nat) (v : BitVec 32)
    (ha : p%4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    let t := s.setWord32 (W p) v
    read t p = v ∧ Frame p (p+4) s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pt : (W p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  intro t
  have off : p%8/4=0 ∨ p%8/4=1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [read,t,MachineState.getWord32,MachineState.setWord32,
      MachineState.getMem_setMem_eq,byteOffset_eq,pt]
    rcases off with e|e <;> rw [e]
    · exact (halves _ _).1
    · exact (halves _ _).2.1
  · intro i hi hn ho
    have it : (W i).toNat = i := bv_ofNat_toNat_of_lt (by omega)
    simp only [read,t,MachineState.getWord32,MachineState.setWord32,byteOffset_eq,pt,it]
    by_cases he : alignToDword (W i) = alignToDword (W p)
    · have back := congrArg BitVec.toNat he
      rw [alignToDword_toNat,alignToDword_toNat,pt,it] at back
      rw [he,MachineState.getMem_setMem_eq]
      rcases off with e|e
      · rw [e,show i%8/4=1 by omega,keepHigh]
      · rw [e,show i%8/4=0 by omega,(halves _ _).2.2]
    · rw [MachineState.getMem_setMem_ne he]
  · intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
    omega

def Stream (s : MachineState) (a : Nat) (xs : List (BitVec 32)) :=
  ∀ (i : Nat) (hi : i < xs.length), read s (a+4*i) = xs[i]

theorem Stream.cons {x : BitVec 32} {xs : List (BitVec 32)} :
    Stream s a (x::xs) ↔ read s a = x ∧ Stream s (a+4) xs := by
  constructor
  · intro h
    constructor
    · have hz := h 0 (by simp)
      rw [Nat.mul_zero, Nat.add_zero] at hz
      exact hz
    · intro i hi
      rw [show a+4+4*i = a+4*(i+1) by omega]
      exact h (i+1) (by simp [hi])
  · rintro ⟨he,ht⟩ (_|i) hi
    · simpa using he
    · rw [show a+4*i.succ = a+4+4*i by omega]
      exact ht i (by simpa using hi)

theorem Stream.append {xs ys : List (BitVec 32)} (l : Stream s a xs)
    (r : Stream s b ys) (h : a+4*xs.length=b) : Stream s a (xs++ys) := by
  intro i hi
  by_cases h1 : i < xs.length
  · rw [List.getElem_append_left h1]
    exact l i h1
  · rw [List.length_append] at hi
    rw [List.getElem_append_right (by omega),show a+4*i=b+4*(i-xs.length) by omega]
    exact r _ (by omega)

theorem Stream.keep {p : Nat} {xs : List (BitVec 32)} (l : Stream s p xs)
    (f : Frame a b s t) (ha : p%4=0) (hb : p+4*xs.length ≤ MEMORY_BYTES)
    (h : p+4*xs.length ≤ a ∨ b ≤ p) : Stream t p xs := by
  intro i hi
  rw [f.slot _ (by omega) (by omega) (by omega)]
  exact l i hi

end ShrincsGolfCandidate.S2769.Machine.RankBoot
