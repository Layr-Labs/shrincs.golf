import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCopy

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

/-- The six byte-store loops for the carried quotients and node payloads. -/
inductive Mode where
  | quotientLo | quotientHi | chainLo | chainHi | merkleLo | merkleHi
  deriving DecidableEq

private abbrev word := BitVec.ofNat 64

def Mode.pc : Mode → Word
  | .quotientLo => 0x2768#64
  | .quotientHi => 0x2788#64
  | .chainLo => 0x2918#64
  | .chainHi => 0x293c#64
  | .merkleLo => 0x29b8#64
  | .merkleHi => 0x29dc#64

def Mode.addr : Mode → Reg
  | .quotientLo => .x24
  | .quotientHi => .x21
  | .chainLo => .x5
  | .chainHi => .x5
  | .merkleLo => .x5
  | .merkleHi => .x17

def Mode.data : Mode → Reg
  | .quotientLo => .x23
  | .quotientHi => .x10
  | .chainLo => .x16
  | .chainHi => .x16
  | .merkleLo => .x16
  | .merkleHi => .x15

def Mode.count : Mode → Reg
  | .quotientLo => .x10
  | .quotientHi => .x11
  | .chainLo => .x17
  | .chainHi => .x17
  | .merkleLo => .x17
  | .merkleHi => .x16

shrincs_block quotientLoNext := symRun {} ((sign_block_2768).drop 1) 0x276c#64 5
shrincs_block quotientHiNext := symRun {} ((sign_block_2788).drop 1) 0x278c#64 5
shrincs_block chainLoNext := symRun {} ((sign_block_2918).drop 1) 0x291c#64 5
shrincs_block chainHiNext := symRun {} ((sign_block_293c).drop 1) 0x2940#64 5
shrincs_block merkleLoNext := symRun {} ((sign_block_29b8).drop 1) 0x29bc#64 5
shrincs_block merkleHiNext := symRun {} ((sign_block_29dc).drop 1) 0x29e0#64 5

private def next : Mode → Result
  | .quotientLo => quotientLoNext.res
  | .quotientHi => quotientHiNext.res
  | .chainLo => chainLoNext.res
  | .chainHi => chainHiNext.res
  | .merkleLo => merkleLoNext.res
  | .merkleHi => merkleHiNext.res

private theorem fetch_store (m : Mode) (s : MachineState) (hp : s.pc = m.pc) :
    fetch signImage s = some (.base (.SB m.addr m.data 0#12)) := by
  cases m
  · exact (CodeAt.fetch_at codeAt_sign_block_2768 0 _ rfl s hp).trans rfl
  · exact (CodeAt.fetch_at codeAt_sign_block_2788 0 _ rfl s hp).trans rfl
  · exact (CodeAt.fetch_at codeAt_sign_block_2918 0 _ rfl s hp).trans rfl
  · exact (CodeAt.fetch_at codeAt_sign_block_293c 0 _ rfl s hp).trans rfl
  · exact (CodeAt.fetch_at codeAt_sign_block_29b8 0 _ rfl s hp).trans rfl
  · exact (CodeAt.fetch_at codeAt_sign_block_29dc 0 _ rfl s hp).trans rfl

private theorem runNext (m : Mode) (s : MachineState) (hp : s.pc = m.pc + 4#64) :
    Steps signImage s 4 4 ((next m).toState s) := by
  cases m
  · exact symRun_sound quotientLoNext
      (CodeAt.sub codeAt_sign_block_2768 1 4 (by decide)) s hp trivial
  · exact symRun_sound quotientHiNext
      (CodeAt.sub codeAt_sign_block_2788 1 4 (by decide)) s hp trivial
  · exact symRun_sound chainLoNext
      (CodeAt.sub codeAt_sign_block_2918 1 4 (by decide)) s hp trivial
  · exact symRun_sound chainHiNext
      (CodeAt.sub codeAt_sign_block_293c 1 4 (by decide)) s hp trivial
  · exact symRun_sound merkleLoNext
      (CodeAt.sub codeAt_sign_block_29b8 1 4 (by decide)) s hp trivial
  · exact symRun_sound merkleHiNext
      (CodeAt.sub codeAt_sign_block_29dc 1 4 (by decide)) s hp trivial

private theorem counter_ne (n : Nat) (hn : 0 < n) (hb : n < 2 ^ 64) :
    word n + (-1#64) ≠ 0#64 ↔ n ≠ 1 := by
  have he : word n + (-1#64) = word (n - 1) := by
    rw [← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hb]
  rw [he]
  constructor
  · intro hn h
    subst n
    exact hn rfl
  · intro hne he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega : n - 1 < 2 ^ 64)] at this
    change n - 1 = 0 at this
    exact hne (by omega)

private theorem byte_shift (v : Word) (j : Nat) :
    extractByte (v >>> 8) j = extractByte v (j + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [extractByte_getLsbD, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and]
  congr 1
  omega

private theorem next_pc (m : Mode) (s : MachineState) :
    ((next m).toState s).pc =
      (if s.getReg m.count + 0xffffffffffffffff#64 != 0#64 then m.pc else m.pc + 20#64) := by
  cases m <;> simp only [next, quotientLoNext.res, quotientHiNext.res, chainLoNext.res, chainHiNext.res,
    merkleLoNext.res, merkleHiNext.res, Result.toState, SymState.toState, E.eval, CmpOp.eval, BinOp.eval,
    Mode.count, Mode.pc] <;> rfl

private theorem nextState (m : Mode) (s : MachineState) (a n : Nat) (v : Word)
    (hp : s.pc = m.pc) (ha : s.getReg m.addr = word a) (hv : s.getReg m.data = v)
    (hc : s.getReg m.count = word n) (hn : 0 < n) (hb : a + n ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = (if n = 1 then m.pc + 20#64 else m.pc) ∧
      t.getReg m.addr = word (a + 1) ∧ t.getReg m.data = v >>> 8 ∧
      t.getReg m.count = word (n - 1) ∧
      t.mem = (s.setByte (word a) (extractByte v 0)).mem ∧
      RegsPreserved [m.addr, m.data, m.count] s t := by
  let u := (s.setByte (word a) (extractByte v 0)).setPC (m.pc + 4#64)
  have he : v.truncate 8 = extractByte v 0 := by simp [extractByte]
  have hbyte : accessValid (s.getReg m.addr + signExtend12 0#12) 1 = true := by
    rw [ha, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by have := (by decide : MEMORY_BYTES < 2 ^ 64); omega)]
      omega
    · omega
  have hs : Steps signImage s 1 1 u := by
    simpa only [u, hp, ha, hv, he, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero] using
      Steps.of_sb (fetch_store m s hp) hbyte
  let t := (next m).toState u
  have hpc : t.pc = (if u.getReg m.count + (-1#64) != 0#64 then m.pc else m.pc + 20#64) :=
    next_pc m u
  have hptr : t.getReg m.addr = u.getReg m.addr + 1#64 := by cases m <;> rfl
  have hword : t.getReg m.data = u.getReg m.data >>> 8 := by cases m <;> rfl
  have hcnt : t.getReg m.count = u.getReg m.count + (-1#64) := by cases m <;> rfl
  have hlim : n < 2 ^ 64 := by have := (by decide : MEMORY_BYTES < 2 ^ 64); omega
  have hReg (r : Reg) : u.getReg r = s.getReg r := by cases r <;> rfl
  refine ⟨t, hs.trans (runNext m u rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, hReg, hc]
    by_cases h : n = 1
    · subst n
      have hz : (word 1 + (-1#64) != 0#64) = false := by decide
      simp only [hz, Bool.false_eq_true, if_false, if_true]
    · have hne := (counter_ne n hn hlim).mpr h
      rw [show (word n + (-1#64) != 0#64) = true from bne_iff_ne.mpr hne, if_neg h]
      rfl
  · rw [hptr, hReg, ha]
    exact bv_ofNat_add a 1
  · rw [hword, hReg, hv]
  · rw [hcnt, hReg, hc, ← BitVec.sub_eq_add_neg]
    exact bv_ofNat_sub hn hlim
  · cases m <;> rfl
  · have hh : RegsPreserved [m.addr, m.data, m.count] u t := by
      cases m <;> exact Base.SymState.regsPreserved rfl u _
    exact fun r hr => (hh r hr).trans (hReg r)

/-- Execute a little-endian word copy and characterize all bytes it changes. -/
theorem run (m : Mode) (n a : Nat) (s : MachineState) (v : Word)
    (hp : s.pc = if n = 0 then m.pc + 20#64 else m.pc)
    (ha : s.getReg m.addr = word a) (hv : s.getReg m.data = v)
    (hc : s.getReg m.count = word n) (hb : a + n ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s (5 * n) (5 * n) t ∧ t.pc = m.pc + 20#64 ∧
      (∀ j < n, t.getByte (word (a + j)) = extractByte v j) ∧
      ByteFrame [(a, a + n)] s t ∧ RegsPreserved [m.addr, m.data, m.count] s t := by
  induction n generalizing a s v with
  | zero =>
    exact ⟨s, Steps.refl s, by simpa using hp, fun j hj => by omega, fun _ _ => rfl,
      RegsPreserved.refl _ s⟩
  | succ n ih =>
    obtain ⟨u, hs, hpu, hau, hvu, hcu, hm, hr⟩ :=
      nextState m s a (n + 1) v (by simpa using hp) ha hv hc (by omega) hb
    have hp' : u.pc = if n = 0 then m.pc + 20#64 else m.pc := by
      simpa only [show n + 1 = 1 ↔ n = 0 by omega] using hpu
    obtain ⟨t, ht, hpt, hcopy, hframe, hregs⟩ :=
      ih (a + 1) u (v >>> 8) hp' hau hvu (by simpa only [Nat.add_sub_cancel] using hcu) (by omega)
    have hbyte (x : Word) : u.getByte x = (s.setByte (word a) (extractByte v 0)).getByte x :=
      by simp only [MachineState.getByte, MachineState.getMem, hm]
    refine ⟨t, (hs.trans ht).of_eq (by omega) (by omega), hpt, ?_, ?_,
      hr.trans hregs (fun _ h => h) (fun _ h => h)⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hframe _ ?_, hbyte, getByte_setByte_eq]
        intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        left
        rw [bv_ofNat_toNat_of_lt (by have := (by decide : MEMORY_BYTES < 2 ^ 64); omega)]
        omega
      | succ j =>
        rw [show a + (j + 1) = a + 1 + j by omega,
          hcopy j (by omega), byte_shift]
    · intro x hx
      have hx' := hx (a, a + (n + 1)) (by simp)
      rw [hframe _ ?_, hbyte, getByte_setByte_ne]
      · intro he
        rw [he, bv_ofNat_toNat_of_lt (by have := (by decide : MEMORY_BYTES < 2 ^ 64); omega)] at hx'
        omega
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        omega

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCopy
