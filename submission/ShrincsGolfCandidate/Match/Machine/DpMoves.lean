-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.NttLink
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
set_option debug.skipKernelTC true

/-! # Signer table initialization by sliding sums -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


/-- One shared loop computes a sliding sum. With the second pointer one
word behind the first and the accumulator initialized to that word,
the same loop copies a block. -/
def scanCode : List (BitVec 32) := [0x00043803#32, 0x00063883#32, 0x010787b3#32, 0x411787b3#32, 0x00f6b023#32, 0x00840413#32, 0x00860613#32, 0x00868693#32, 0xfff70713#32, 0xfc071ee3#32]
shrincs_block scanBlock := symRun {} scanCode 0x1000#64 11

def scanUsed : List Reg := [.x8,.x12,.x13,.x14,.x15,.x16,.x17]

structure ScanRegs (s : MachineState) (a b d n : Nat) (v : Word) : Prop where
  src : s.getReg .x8 = W a
  lag : s.getReg .x12 = W b
  dst : s.getReg .x13 = W d
  rem : s.getReg .x14 = W n
  acc : s.getReg .x15 = v

def saved (s : MachineState) (a b : Nat) (v : Word) :=
  v + s.getMem (W a) - s.getMem (W b)

variable {im : Image} {pc : Word}

theorem scan_one {s : MachineState} {a b d n : Nat} {v : Word}
    (hc : CodeAt im pc scanCode) (hp : s.pc = pc) (h : ScanRegs s a b d (n+1) v)
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (na : a+8 ≤ MEMORY_BYTES)
    (nb : b+8 ≤ MEMORY_BYTES) (nd : d+8 ≤ MEMORY_BYTES) (hn : n < 2^64) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = (if n = 0 then pc+40#64 else pc) ∧
      ScanRegs t (a+8) (b+8) (d+8) n (saved s a b v) ∧ RegsPreserved scanUsed s t ∧
      t.getMem (W d) = saved s a b v ∧ MemEqOutside [(d,d+8)] s t := by
  have run := symRun_reloc scanBlock rfl hc s hp (by
    simp only [Result.obligs,scanBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.lag,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide)
  let p := scanBlock.res.pc.eval s + (pc-0x1000#64)
  let t := scanBlock.res.st.toState s p
  have decr : s.getReg .x14 + 0xffffffffffffffff#64 = W n := by
    rw [h.rem,W,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  refine ⟨t,run,?_,?_,SymState.regsPreserved rfl s p,?_,?_⟩
  · have hz : W n = 0#64 ↔ n = 0 := by
      rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
      rfl
    dsimp only [t,SymState.toState_pc,p]
    simp only [scanBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,decr,hz]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4136#64 40#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · refine ⟨?_,?_,?_,decr,?_⟩
    · change s.getReg .x8 + 8#64 = _
      rw [h.src,W,W,BitVec.ofNat_add]
    · change s.getReg .x12 + 8#64 = _
      rw [h.lag,W,W,BitVec.ofNat_add]
    · change s.getReg .x13 + 8#64 = _
      rw [h.dst,W,W,BitVec.ofNat_add]
    · change s.getReg .x15 + s.getMem (s.getReg .x8) - s.getMem (s.getReg .x12) = _
      rw [h.acc,h.src,h.lag]
      rfl
  · rw [show t = scanBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [scanBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.dst,h.src,h.lag,h.acc,
      BitVec.add_zero,if_true,saved]
  · apply region s p .x13 h.dst (len:=8) nd
    intro kv hk
    simp only [scanBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

theorem read_away {s t : MachineState} {k m n : Nat}
    (h : MemEqOutside [(m,n)] s t) (hk : k < MEMORY_BYTES)
    (ho : k < m ∨ n ≤ k) : t.getMem (W k) = s.getMem (W k) := by
  apply h
  rintro p hp
  rw [List.mem_singleton] at hp
  subst p
  unfold W
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hk; omega)]
  exact ho

def Apart (a d n : Nat) := a+8*n ≤ d ∨ d+8*n ≤ a

/-- A loop over disjoint input and output regions. The two inputs may
overlap each other. The recurrence is an identity on 64-bit words. -/
theorem scan_run (hc : CodeAt im pc scanCode) (n : Nat)
    {s : MachineState} {a b d : Nat} {v : Nat → Word}
    (hp : s.pc = if n=0 then pc+40#64 else pc)
    (h : ScanRegs s a b d n (v 0)) (aa : a%8=0) (ab : b%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nb : b+8*n ≤ MEMORY_BYTES)
    (nd : d+8*n ≤ MEMORY_BYTES) (pa : Apart a d n) (pb : Apart b d n)
    (hv : ∀ i < n, saved s (a+8*i) (b+8*i) (v i) = v (i+1)) :
    ∃ t, Steps im s (10*n) (10*n) t ∧ t.pc = pc+40#64 ∧
      RegsPreserved scanUsed s t ∧ t.getReg .x13 = W (d+8*n) ∧
      t.getReg .x8 = W (a+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = v (i+1)) ∧ MemEqOutside [(d,d+8*n)] s t := by
  unfold Apart at pa pb
  induction n generalizing s a b d v with
  | zero =>
    refine ⟨s,Steps.refl _,hp,fun _ _ => rfl,?_,?_,fun i hi => by omega,fun _ _ => rfl⟩
    · simpa using h.dst
    · simpa using h.src
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    have hv0 : saved s a b (v 0) = v 1 := by simpa using hv 0 (by omega)
    obtain ⟨z,sz,zp,zr,pr,wr,fr⟩ := scan_one hc hp h aa ab ad (by omega) (by omega)
      (by omega) (by unfold MEMORY_BYTES at na; omega)
    rw [hv0] at zr wr
    have shift (x i : Nat) : x+8+8*i = x+8*(i+1) := by omega
    have next (i : Nat) (hi : i < n) :
        saved z (a+8+8*i) (b+8+8*i) (v (i+1)) = v (i+1+1) := by
      simp only [shift,saved]
      rw [read_away (k:=a+8*(i+1)) fr (by omega) (by omega),
        read_away (k:=b+8*(i+1)) fr (by omega) (by omega)]
      exact hv (i+1) (by omega)
    obtain ⟨t,zt,tp,tr,td,ta,tw,tf⟩ := ih (v:=fun i => v (i+1)) zp zr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) next
    rw [shift] at td ta
    rw [show 10*(n+1)=10+10*n by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans tr (fun _ h => h) (fun _ h => h),td,ta,?_,?_⟩
    · rintro (_|i) hi
      · rw [Nat.mul_zero,Nat.add_zero,read_away tf (by omega) (by omega)]
        exact wr
      · rw [← shift]
        exact tw i (by omega)
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (tf q (by simp; omega)).trans (fr q (by simp; omega))

theorem copy_run (hc : CodeAt im pc scanCode)
    {s : MachineState} {a d n : Nat} (hp : s.pc = pc)
    (h : ScanRegs s a (a-8) d n (s.getMem (W (a-8))))
    (hn : 0 < n) (ha : 8 ≤ a) (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES)
    (sep : a+8*n ≤ d ∨ d+8*n+8 ≤ a) :
    ∃ t, Steps im s (10*n) (10*n) t ∧ t.pc = pc+40#64 ∧
      RegsPreserved scanUsed s t ∧ t.getReg .x13 = W (d+8*n) ∧
      t.getReg .x8 = W (a+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  let v := fun i => s.getMem (W (a-8+8*i))
  have eq (i : Nat) : v (i+1) = s.getMem (W (a+8*i)) := by
    rw [show a+8*i = a-8+8*(i+1) by omega]
  have recu (i : Nat) (_ : i < n) :
      saved s (a+8*i) (a-8+8*i) (v i) = v (i+1) := by
    rw [eq]
    unfold saved v
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  obtain ⟨t,st,pt,rt,dt,at₁,wt,mt⟩ := scan_run hc n (v:=v) (by rw [if_neg (by omega)];exact hp)
    h aa (by omega) ad na (by omega) nd (by unfold Apart; omega) (by unfold Apart; omega) recu
  exact ⟨t,st,pt,rt,dt,at₁,fun i hi => (wt i hi).trans (eq i),mt⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
