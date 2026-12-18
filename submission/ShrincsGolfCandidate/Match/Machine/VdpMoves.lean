-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the quad loop stops when x13 reaches an end pointer in x14 (`QuadRegs`): its first word adds 1,776 to x14 once and the 24-word loop branches back to the second; build_row takes 2,665 steps (was 2,775).
-- Modified 2026-12-16 by PiHiker. Unroll the verifier sliding sum by four and separate the copy routine.
import ShrincsGolfCandidate.Match.Machine.DpInstall

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

/-- The entry adds the second half of the end offset to x14; the loop runs until x13 reaches it. -/
def quadLoop : List (BitVec 32) := [
  0x00043803#32, 0x00063883#32, 0x00843283#32, 0x00863303#32, 0x01043903#32, 0x01063983#32,
  0x01843a03#32, 0x01863a83#32, 0x010787b3#32, 0x411787b3#32, 0x00f6b023#32, 0x005787b3#32,
  0x406787b3#32, 0x00f6b423#32, 0x012787b3#32, 0x413787b3#32, 0x00f6b823#32, 0x014787b3#32,
  0x415787b3#32, 0x00f6bc23#32, 0x02040413#32, 0x02060613#32, 0x02068693#32, 0xfae692e3#32]
def quadCode : List (BitVec 32) := 0x6f070713#32 :: quadLoop
shrincs_block quadBlock := symRun {} quadLoop 0x1000#64 25
abbrev quadEntry : List (BitVec 32) := (quadCode.drop 0).take 1
shrincs_block quadEntryBlock := symRun {} quadEntry 0x1000#64 2

def moveCode : List (BitVec 32) := [
  0x00043803#32, 0x0104b023#32, 0x00840413#32, 0x00848493#32, 0xfff50513#32,
  0xfe0516e3#32]
shrincs_block moveBlock := symRun {} moveCode 0x1000#64 7

variable {im : Image} {pc : Word}

def quadUsed : List Reg := [.x5,.x6,.x8,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21]
def moveUsed : List Reg := [.x8,.x9,.x10,.x16]

private theorem plus8 (a : Nat) : W a + 8#64 = W (a+8) := by
  unfold W
  rw [BitVec.ofNat_add]

private theorem plus16 (a : Nat) : W a + 16#64 = W (a+16) := by
  unfold W
  rw [BitVec.ofNat_add]

private theorem plus24 (a : Nat) : W a + 24#64 = W (a+24) := by
  unfold W
  rw [BitVec.ofNat_add]

private theorem plus32 (a : Nat) : W a + 32#64 = W (a+32) := by
  unfold W
  rw [BitVec.ofNat_add]

private theorem isZero {n : Nat} (hn : n < 2^64) : W n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  rfl

private theorem eqW {m n : Nat} (hm : m < 2^64) (hn : n < 2^64) : W m = W n ↔ m = n := by
  rw [← BitVec.toNat_inj,W,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn]

/-- The quad loop's registers: two inputs, the output, the output end and the running sum. -/
structure QuadRegs (s : MachineState) (a b d e : Nat) (v : Word) : Prop where
  src : s.getReg .x8 = W a
  lag : s.getReg .x12 = W b
  dst : s.getReg .x13 = W d
  stop : s.getReg .x14 = W e
  acc : s.getReg .x15 = v

/-- Four consecutive sliding sums. All eight inputs are read before the
stores. The accumulator passed to the next group is the fourth output. -/
theorem quad_step {s : MachineState} {a b d e : Nat} {v : Word}
    (hc : CodeAt im pc quadLoop) (hp : s.pc = pc) (h : QuadRegs s a b d e v)
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (na : a+32 ≤ MEMORY_BYTES)
    (nb : b+32 ≤ MEMORY_BYTES) (nd : d+32 ≤ MEMORY_BYTES) (he : e < 2^64) :
    let x := saved s a b v
    let y := saved s (a+8) (b+8) x
    let z := saved s (a+16) (b+16) y
    let w := saved s (a+24) (b+24) z
    ∃ t, Steps im s 24 24 t ∧ t.pc = (if d+32 = e then pc+96#64 else pc) ∧
      QuadRegs t (a+32) (b+32) (d+32) e w ∧ RegsPreserved quadUsed s t ∧
      t.getMem (W d) = x ∧ t.getMem (W (d+8)) = y ∧
      t.getMem (W (d+16)) = z ∧ t.getMem (W (d+24)) = w ∧
      MemEqOutside [(d,d+32)] s t := by
  intro x y z w
  have run := symRun_reloc quadBlock rfl hc s hp (by
    simp only [Result.obligs,quadBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.lag,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := quadBlock.res.pc.eval s + (pc-0x1000#64)
  let t := quadBlock.res.st.toState s p
  have cond : W (d+32) = W e ↔ d+32 = e := by
    unfold MEMORY_BYTES at nd
    exact eqW (by omega) he
  have diff (i j : Nat) (hij : i < j) (hj : j ≤ 24) : W (d+i) ≠ W (d+j) := by
    intro e
    have a' := congrArg BitVec.toNat e
    unfold W at a'
    unfold MEMORY_BYTES at nd
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at a'
    omega
  have n01 := diff 0 8 (by decide) (by decide)
  have n02 := diff 0 16 (by decide) (by decide)
  have n03 := diff 0 24 (by decide) (by decide)
  have n12 := diff 8 16 (by decide) (by decide)
  have n13 := diff 8 24 (by decide) (by decide)
  have n23 := diff 16 24 (by decide) (by decide)
  simp only [Nat.add_zero] at n01 n02 n03
  refine ⟨t,run,?_,?_,SymState.regsPreserved rfl s p,?_,?_,?_,?_,?_⟩
  · dsimp only [t,SymState.toState_pc,p]
    simp only [quadBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,h.dst,h.stop,plus32,cond]
    split_ifs <;> first
      | simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4192#64 96#64 rfl
      | simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · refine ⟨?_,?_,?_,h.stop,?_⟩
    · change s.getReg .x8 + 32#64 = _
      rw [h.src,plus32]
    · change s.getReg .x12 + 32#64 = _
      rw [h.lag,plus32]
    · change s.getReg .x13 + 32#64 = _
      rw [h.dst,plus32]
    · rw [show t = quadBlock.res.st.toState s p from rfl,SymState.toState_getReg]
      simp only [quadBlock.res,RegFile.get,E.eval,BinOp.eval,h.acc,h.src,h.lag,
        BitVec.add_zero,plus8,plus16,plus24,w,z,y,x,saved]
  all_goals try
    rw [show t = quadBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [quadBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.dst,h.src,h.lag,
      h.acc,BitVec.add_zero,plus8,plus16,plus24,n01,n02,n03,n12,n13,n23,
      if_false,if_true,w,z,y,x,saved]
  apply region s p .x13 h.dst (len:=32) nd
  intro kv hk
  simp only [quadBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨24,by decide,rfl⟩
  · exact ⟨16,by decide,rfl⟩
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨0,by decide,rfl⟩

theorem quad_run (hc : CodeAt im pc quadLoop) (n : Nat)
    {s : MachineState} {a b d : Nat} {v : Nat → Word}
    (hp : s.pc = if n=0 then pc+96#64 else pc)
    (h : QuadRegs s a b d (d+32*n) (v 0)) (aa : a%8=0) (ab : b%8=0) (ad : d%8=0)
    (na : a+32*n ≤ MEMORY_BYTES) (nb : b+32*n ≤ MEMORY_BYTES)
    (nd : d+32*n ≤ MEMORY_BYTES) (pa : Apart a d (4*n)) (pb : Apart b d (4*n))
    (hv : ∀ i < 4*n, saved s (a+8*i) (b+8*i) (v i) = v (i+1)) :
    ∃ t, Steps im s (24*n) (24*n) t ∧ t.pc = pc+96#64 ∧ RegsPreserved quadUsed s t ∧
      (∀ i < 4*n, t.getMem (W (d+8*i)) = v (i+1)) ∧ MemEqOutside [(d,d+32*n)] s t := by
  unfold Apart at pa pb
  induction n generalizing s a b d v with
  | zero =>
    exact ⟨s,Steps.refl _,hp,fun _ _ => rfl,fun i hi => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    have v0 : saved s a b (v 0) = v 1 := by simpa using hv 0 (by omega)
    have v1 : saved s (a+8) (b+8) (v 1) = v 2 := by simpa using hv 1 (by omega)
    have v2 : saved s (a+16) (b+16) (v 2) = v 3 := by simpa using hv 2 (by omega)
    have v3 : saved s (a+24) (b+24) (v 3) = v 4 := by simpa using hv 3 (by omega)
    obtain ⟨z,sz,zp,zr,pr,w0,w1,w2,w3,fr⟩ := quad_step hc hp h aa ab ad (by omega) (by omega)
      (by omega) (by unfold MEMORY_BYTES at nd; omega)
    rw [v0] at zr w0 w1 w2 w3
    rw [v1] at zr w1 w2 w3
    rw [v2] at zr w2 w3
    rw [v3] at zr w3
    simp only [show d+32 = d+32*(n+1) ↔ n=0 by omega] at zp
    rw [show d+32*(n+1) = (d+32)+32*n by omega] at zr
    have shift (x i : Nat) : x+32+8*i = x+8*(i+4) := by omega
    have next (i : Nat) (hi : i < 4*n) :
        saved z (a+32+8*i) (b+32+8*i) (v (i+4)) = v (i+4+1) := by
      simp only [shift,saved]
      rw [read_away (k:=a+8*(i+4)) fr (by omega) (by omega),
        read_away (k:=b+8*(i+4)) fr (by omega) (by omega)]
      exact hv (i+4) (by omega)
    obtain ⟨t,zt,tp,tr,tw,tf⟩ := ih (v:=fun i => v (i+4)) zp zr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) next
    rw [show 24*(n+1)=24+24*n by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans tr (fun _ h => h) (fun _ h => h),?_,?_⟩
    · rintro (_|_|_|_|i) hi
      · change t.getMem (W d) = v 1
        rw [read_away tf (by omega) (by omega)]
        exact w0
      · change t.getMem (W (d+8)) = v 2
        rw [read_away tf (by omega) (by omega)]
        exact w1
      · change t.getMem (W (d+16)) = v 3
        rw [read_away tf (by omega) (by omega)]
        exact w2
      · change t.getMem (W (d+24)) = v 4
        rw [read_away tf (by omega) (by omega)]
        exact w3
      · change t.getMem (W (d+8*(i+4))) = v (i+1+4)
        rw [← shift]
        exact tw i (by omega)
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (tf q (by simp; omega)).trans (fr q (by simp; omega))

structure Copy (s : MachineState) (a d n : Nat) : Prop where
  src : s.getReg .x8 = W a
  dst : s.getReg .x9 = W d
  rem : s.getReg .x10 = W n

theorem move_step {s : MachineState} {a d n : Nat}
    (hc : CodeAt im pc moveCode) (hp : s.pc = pc) (h : Copy s a d (n+1))
    (aa : a%8=0) (ad : d%8=0) (na : a+8 ≤ MEMORY_BYTES)
    (nd : d+8 ≤ MEMORY_BYTES) (hn : n < 2^64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if n = 0 then pc+24#64 else pc) ∧
      Copy t (a+8) (d+8) n ∧ RegsPreserved moveUsed s t ∧
      t.getMem (W d) = s.getMem (W a) ∧ MemEqOutside [(d,d+8)] s t := by
  have run := symRun_reloc moveBlock rfl hc s hp (by
    simp only [Result.obligs,moveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := moveBlock.res.pc.eval s + (pc-0x1000#64)
  let t := moveBlock.res.st.toState s p
  have decr : s.getReg .x10 + 0xffffffffffffffff#64 = W n := by
    rw [h.rem,W,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  refine ⟨t,run,?_,⟨?_,?_,decr⟩,SymState.regsPreserved rfl s p,?_,?_⟩
  · dsimp only [t,SymState.toState_pc,p]
    simp only [moveBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,decr,isZero hn]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4120#64 24#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · change s.getReg .x8 + 8#64 = _
    rw [h.src,plus8]
  · change s.getReg .x9 + 8#64 = _
    rw [h.dst,plus8]
  · rw [show t = moveBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [moveBlock.res,memEval,Addr.eval,E.eval,h.dst,h.src,BitVec.add_zero,if_true]
  · apply region s p .x9 h.dst (len:=8) nd
    intro kv hk
    simp only [moveBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

theorem move_run (hc : CodeAt im pc moveCode) (n : Nat)
    {s : MachineState} {a d : Nat}
    (hp : s.pc = if n=0 then pc+24#64 else pc) (h : Copy s a d n)
    (aa : a%8=0) (ad : d%8=0) (na : a+8*n ≤ MEMORY_BYTES)
    (nd : d+8*n ≤ MEMORY_BYTES) (sep : Apart a d n) :
    ∃ t, Steps im s (6*n) (6*n) t ∧ t.pc = pc+24#64 ∧
      RegsPreserved moveUsed s t ∧ t.getReg .x9 = W (d+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  unfold Apart at sep
  induction n generalizing s a d with
  | zero =>
    refine ⟨s,Steps.refl _,hp,fun _ _ => rfl,?_,fun i hi => by omega,fun _ _ => rfl⟩
    simpa using h.dst
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    obtain ⟨z,sz,zp,zr,pr,wr,fr⟩ := move_step hc hp h aa ad (by omega)
      (by omega) (by unfold MEMORY_BYTES at na; omega)
    obtain ⟨t,zt,tp,tr,td,tw,tf⟩ := ih zp zr (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have shift (x i : Nat) : x+8+8*i = x+8*(i+1) := by omega
    rw [shift] at td
    rw [show 6*(n+1)=6+6*n by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans tr (fun _ h => h) (fun _ h => h),td,?_,?_⟩
    · rintro (_|i) hi
      · rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,read_away tf (by omega) (by omega)]
        exact wr
      · rw [← shift,← shift]
        exact (tw i (by omega)).trans (read_away fr (by omega) (by omega))
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (tf q (by simp; omega)).trans (fr q (by simp; omega))

theorem build_row {im : Image} {pc : Word} {s : MachineState} {w p k : Nat}
    (hc : CodeAt im pc quadCode) (hp : s.pc = pc)
    (start : QuadRegs s (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (scratch (k+1)+1776) 0)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 2665 2665 t ∧ t.pc = pc + 100#64 ∧ RegsPreserved quadUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  -- addi x14, x14, 1776
  have hc0 : CodeAt im (pc + W 0) quadEntry := CodeAt.sub hc 0 1 (by decide)
  have hc1 : CodeAt im (pc + 4#64) quadLoop := CodeAt.sub hc 1 24 (by decide)
  let u := quadEntryBlock.res.st.toState s (quadEntryBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have su : Steps im s 1 1 u :=
    symRun_reloc quadEntryBlock (by decide) hc0 s (by rw [hp]; exact (BitVec.add_zero pc).symm) trivial
  have up : u.pc = pc + 4#64 := by
    simp only [u, SymState.toState_pc, quadEntryBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have ur : RegsPreserved [.x14] s u := SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have u14 : u.getReg .x14 = W (scratch (k+1) + 32*111) := by
    change s.getReg .x14 + 1776#64 = _
    rw [start.stop, show scratch (k+1) + 32*111 = (scratch (k+1) + 1776) + 1776 by omega]
    exact bv_ofNat_add _ 1776
  have regs : QuadRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1))
      (scratch (k+1) + 32*111) 0 :=
    ⟨(ur .x8 (by decide)).trans start.src, (ur .x12 (by decide)).trans start.lag,
     (ur .x13 (by decide)).trans start.dst, u14, (ur .x15 (by decide)).trans start.acc⟩
  have hu : CellRow u w p k := fun i hi => (um _).trans (h i hi)
  have pu : Pad u := fun k hk j h1 h2 => (um _).trans (pad k hk j h1 h2)
  obtain ⟨t,st,pt,rt,wt,mt⟩ :=
    quad_run hc1 111 (v:=runVal w p k) (s:=u) (by rw [if_neg (by decide)]; exact up) regs
      (by unfold scratch;omega)
      (by unfold scratch;omega) (by unfold scratch;omega)
      (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch MEMORY_BYTES;omega)
      (by unfold scratch MEMORY_BYTES;omega)
      (by unfold Apart scratch;omega) (by unfold Apart scratch;omega)
      (window hu pu hw lim hk)
  refine ⟨t,su.trans st,?_,ur.trans rt (by simp [quadUsed]) (fun _ h => h),wt,?_⟩
  · rw [pt,BitVec.add_assoc]; rfl
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact (mt q (by simp only [List.forall_mem_singleton]; omega)).trans (um q)


end ShrincsGolfCandidate.S2769.Machine.Vdp
