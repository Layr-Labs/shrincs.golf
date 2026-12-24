-- Modified 2026-12-24 by Truemachinery from MikeG4936, Yukon 15256bd9.
-- Specialize the size and certificate corollaries to two 90,944-byte data images.
import ShrincsGolf

/- A zero-filled final 16-byte block needs just one stored zero byte.
   This preserves the 16-byte base and the value of both loaded words. -/
namespace ShrincsGolfCandidate.ZeroTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

set_option maxHeartbeats 1500000

def EndsZeros (xs : List Byte) : Prop := ∃ p, xs = p ++ List.replicate 16 0

theorem prepend (p : List Byte) {xs : List Byte} (h : EndsZeros xs) : EndsZeros (p ++ xs) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨p ++ q, (List.append_assoc ..).symm⟩

private theorem step (s : MachineState) (b : Word) (p t : List Byte) (h : 8 ≤ p.length) :
    s.writeBytesAsWords b (p ++ t) =
      (s.setMem b (bytesToWordLE (p.take 8))).writeBytesAsWords (b + 8) (p.drop 8 ++ t) := by
  cases p with
  | nil => simp at h
  | cons x xs =>
    rw [List.cons_append, MachineState.writeBytesAsWords]
    rw [← List.cons_append, List.take_append_of_le_length h, List.drop_append_of_le_length h]

private theorem sameWord (s : MachineState) (a : Word) (h : s.mem a = 0) :
    s.setMem a 0 = s := by
  have he : (fun b => if b == a then (0 : Word) else s.mem b) = s.mem := by
    funext b
    by_cases e : b = a
    · subst b; simp [h]
    · simp [e]
  unfold MachineState.setMem
  rw [he]

private theorem load (n : Nat) (p : List Byte) (s : MachineState) (b : Word)
    (hp : p.length = 8*n) (hb : b.toNat + p.length + 16 ≤ 2^64)
    (hz : s.mem (BitVec.ofNat 64 (b.toNat + p.length + 8)) = 0) :
    s.writeBytesAsWords b (p ++ [0]) =
      s.writeBytesAsWords b (p ++ List.replicate 16 0) := by
  induction n generalizing s b p with
  | zero =>
    have he : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    have hb' : s.mem (b+8) = 0 := by simpa [BitVec.ofNat_add] using hz
    have hne : b+8 ≠ b := by
      intro h
      have he := congrArg BitVec.toNat h
      simp [BitVec.toNat_add] at he
      omega
    have hlast : (s.setMem b 0).mem (b+8) = 0 := by
      rw [MachineState.setMem]; simp only [beq_iff_eq, if_neg hne, hb']
    have eq : (List.replicate 16 (0 : Byte)) = [0,0,0,0,0,0,0,0] ++ List.replicate 8 0 := rfl
    simp only [List.nil_append,eq]
    rw [step _ _ _ _ (by decide)]
    change s.writeBytesAsWords b [0] = (s.setMem b 0).writeBytesAsWords (b+8) [0,0,0,0,0,0,0,0]
    conv => lhs; rw [MachineState.writeBytesAsWords]
    conv => rhs; rw [MachineState.writeBytesAsWords]
    change (s.setMem b 0).writeBytesAsWords (b+8) [] =
      ((s.setMem b 0).setMem (b+8) 0).writeBytesAsWords (b+8+8) []
    rw [MachineState.writeBytesAsWords_nil, MachineState.writeBytesAsWords_nil]
    exact (sameWord _ _ hlast).symm
  | succ n ih =>
    have hlo : 8 ≤ p.length := by omega
    rw [step _ _ _ _ hlo, step _ _ _ _ hlo]
    have he : (b + 8).toNat = b.toNat + 8 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
      simp
    apply ih
    · rw [List.length_drop]; omega
    · rw [List.length_drop,he]; omega
    · rw [List.length_drop,he,show b.toNat + 8 + (p.length - 8) + 8 = b.toNat + p.length + 8 by omega]
      have hne : BitVec.ofNat 64 (b.toNat + p.length + 8) ≠ b := by
        intro h
        have he' := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at he'
        omega
      simp [MachineState.setMem,hne,hz]

def shorten (i : Image) : Image :=
  ⟨i.code, i.data.take (i.data.length - 16) ++ [0]⟩

structure Same (i j : Image) : Prop where
  code : i.code = j.code
  base : dataBase i = dataBase j
  contents : initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase i)) i.data =
    initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase j)) j.data
  size : i.byteSize ≤ j.byteSize

theorem shorten_length (i : Image) (h : 16 ≤ i.data.length) :
    (shorten i).data.length = i.data.length - 15 := by
  simp only [shorten, List.length_append,List.length_take,List.length_cons,List.length_nil]
  omega

theorem equiv (i : Image) (h : EndsZeros i.data) (align : i.data.length % 16 = 0)
    (bound : i.data.length ≤ MEMORY_BYTES) : Same (shorten i) i := by
  obtain ⟨p,hp⟩ := h
  have hl : i.data.length = p.length + 16 := by rw [hp,List.length_append,List.length_replicate]
  have hs := shorten_length i (by omega)
  have hb : dataBase (shorten i) = dataBase i := by
    unfold dataBase
    rw [hs]
    unfold MEMORY_BYTES at *
    omega
  refine ⟨rfl,hb,?_,?_⟩
  · rw [hb]
    have hd : (shorten i).data = p ++ [0] := by
      simp only [shorten,Nat.add_sub_cancel,hp,List.length_append,List.length_replicate,List.take_left]
    rw [hd,hp]
    refine load (p.length / 8) p _ _ (by omega) ?_ rfl
    unfold dataBase MEMORY_BYTES
    rw [BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at bound
    omega
  · unfold Image.byteSize
    rw [hs]
    change 4 * i.code.length + _ ≤ _
    omega

theorem exec_eq {i j : Image} (h : Same i j) (n : Nat) :
    execute i n = execute j n := by
  induction n with
  | zero => funext s; rw [execute,execute]
  | succ n ih =>
    funext s
    have hf : fetch i s = fetch j s := by unfold fetch; rw [h.code]
    conv => lhs; rw [execute]
    conv => rhs; rw [execute]
    simp only [hf,ih]

theorem valid {i j : Image} {z : Sizes} {l : Layout} (h : Same i j)
    (hj : j.Valid z l) : i.Valid z l := by
  refine ⟨lt_of_le_of_lt h.size hj.1,?_⟩
  unfold LayoutValid
  rw [h.base]
  exact hj.2

def pack (s : Submission) : Submission :=
  { s with image := fun p => match p with
    | .keygen => s.image .keygen
    | .sign => shorten (s.image .sign)
    | .verify => shorten (s.image .verify) }

theorem same_run (s : Submission) (p : Program)
    (h : Same ((pack s).image p) (s.image p)) (x : Input s.sizes p) :
    (pack s).run p x = s.run p x := by
  have hi : initialState (pack s) p x = initialState s p x := by
    unfold initialState
    dsimp only
    rw [h.contents,h.base]
    rfl
  unfold Submission.run
  rw [hi,exec_eq h]
  rfl

theorem transfer {s : Submission} {c : Nat} (h : Certificate s c)
    (hs : Same (shorten (s.image .sign)) (s.image .sign))
    (hv : Same (shorten (s.image .verify)) (s.image .verify)) : Certificate (pack s) c := by
  have hm : ∀ p, Same ((pack s).image p) (s.image p) := by
    intro p
    cases p with
    | keygen => exact ⟨rfl,rfl,rfl,le_rfl⟩
    | sign => exact hs
    | verify => exact hv
  have hr : (pack s).run = s.run := by funext p x; exact same_run s p (hm p) x
  have hh : (pack s).honest = s.honest := by
    funext sk m
    simp only [Submission.honest,hr]
    unfold Submission.honest.match_4 Submission.honest.match_1
    rfl
  have hg : (pack s).game = s.game := by
    funext adversary
    simp only [Submission.game, Submission.interact, Submission.checkForgery,
      Submission.signingOracle,hr]
    unfold Submission.game.match_6 Submission.game.match_1
    rfl
  refine ⟨⟨h.admission.1, fun p => valid (hm p) (h.admission.2 p)⟩,
    ?_,?_,?_,h.verificationCycleLimit,?_,?_,?_⟩
  · unfold Submission.Completeness Submission.everyMessageSucceeds
    rw [hh]
    exact h.completeness
  · unfold Submission.CompressionBudgets
    rw [hh]
    exact h.compressionBudgets
  · intro a x
    rw [hr]
    exact h.verificationCycles a x
  · intro a x
    rw [hr]
    exact h.verificationCompressionLimit a x
  · unfold Submission.Security Submission.securityExperiment
    rw [hg]
    exact h.security
  · intro a p x
    rw [hr]
    exact h.termination a p x


theorem reduced_size (i : Image) (h : 16 ≤ i.data.length) :
    (shorten i).byteSize + 15 = i.byteSize := by
  unfold Image.byteSize
  rw [shorten_length i h]
  change 4 * i.code.length + _ + _ = _
  omega

theorem program_sum (s : Submission) (slen : (s.image .sign).data.length = 90944)
    (vlen : (s.image .verify).data.length = 90944)
    (sum : (s.image .keygen).byteSize + (s.image .sign).byteSize +
      (s.image .verify).byteSize = 226760) :
    ((pack s).image .keygen).byteSize + ((pack s).image .sign).byteSize +
      ((pack s).image .verify).byteSize = 226730 := by
  change (s.image .keygen).byteSize + (shorten (s.image .sign)).byteSize +
    (shorten (s.image .verify)).byteSize = _
  have hs := reduced_size (s.image .sign) (by rw [slen]; decide)
  have hv := reduced_size (s.image .verify) (by rw [vlen]; decide)
  omega

theorem certified (s : Submission) (slen : (s.image .sign).data.length = 90944)
    (vlen : (s.image .verify).data.length = 90944)
    (hs : EndsZeros (s.image .sign).data) (hv : EndsZeros (s.image .verify).data)
    (c : Certificate s 550600) : Certificate (pack s) 550600 :=
  transfer c (equiv _ hs (by rw [slen]) (by rw [slen]; decide))
    (equiv _ hv (by rw [vlen]) (by rw [vlen]; decide))

theorem lastSection (parts : List (Nat × List Byte))
    (tail : EndsZeros ((parts.drop 18).flatMap Prod.snd)) :
    EndsZeros (parts.flatMap Prod.snd) := by
  rw [← List.take_append_drop 18 parts, List.flatMap_append]
  exact prepend _ tail

end ShrincsGolfCandidate.ZeroTail
