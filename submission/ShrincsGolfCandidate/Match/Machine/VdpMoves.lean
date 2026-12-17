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

def quadCode : List (BitVec 32) := [
  0x00043803#32, 0x00063883#32, 0x00843283#32, 0x00863303#32, 0x01043903#32,
  0x01063983#32, 0x01843a03#32, 0x01863a83#32, 0x010787b3#32, 0x411787b3#32,
  0x00f6b023#32, 0x005787b3#32, 0x406787b3#32, 0x00f6b423#32, 0x012787b3#32,
  0x413787b3#32, 0x00f6b823#32, 0x014787b3#32, 0x415787b3#32, 0x00f6bc23#32,
  0x02040413#32, 0x02060613#32, 0x02068693#32, 0xffc70713#32, 0xfa0710e3#32]
shrincs_block quadBlock := symRun {} quadCode 0x1000#64 26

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

/-- Four consecutive sliding sums. All eight inputs are read before the
stores. The accumulator passed to the next group is the fourth output. -/
theorem quad_step {s : MachineState} {a b d n : Nat} {v : Word}
    (hc : CodeAt im pc quadCode) (hp : s.pc = pc) (h : ScanRegs s a b d (n+4) v)
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (na : a+32 ≤ MEMORY_BYTES)
    (nb : b+32 ≤ MEMORY_BYTES) (nd : d+32 ≤ MEMORY_BYTES) (hn : n < 2^64) :
    let x := saved s a b v
    let y := saved s (a+8) (b+8) x
    let z := saved s (a+16) (b+16) y
    let w := saved s (a+24) (b+24) z
    ∃ t, Steps im s 25 25 t ∧ t.pc = (if n = 0 then pc+100#64 else pc) ∧
      ScanRegs t (a+32) (b+32) (d+32) n w ∧ RegsPreserved quadUsed s t ∧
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
  have decr : s.getReg .x14 + 0xfffffffffffffffc#64 = W n := by
    rw [h.rem,W,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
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
    simp only [quadBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,decr,isZero hn]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4196#64 100#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · refine ⟨?_,?_,?_,decr,?_⟩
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

theorem quad_run (hc : CodeAt im pc quadCode) (n : Nat)
    {s : MachineState} {a b d : Nat} {v : Nat → Word}
    (hp : s.pc = if n=0 then pc+100#64 else pc)
    (h : ScanRegs s a b d (4*n) (v 0)) (aa : a%8=0) (ab : b%8=0) (ad : d%8=0)
    (na : a+32*n ≤ MEMORY_BYTES) (nb : b+32*n ≤ MEMORY_BYTES)
    (nd : d+32*n ≤ MEMORY_BYTES) (pa : Apart a d (4*n)) (pb : Apart b d (4*n))
    (hv : ∀ i < 4*n, saved s (a+8*i) (b+8*i) (v i) = v (i+1)) :
    ∃ t, Steps im s (25*n) (25*n) t ∧ t.pc = pc+100#64 ∧ RegsPreserved quadUsed s t ∧
      (∀ i < 4*n, t.getMem (W (d+8*i)) = v (i+1)) ∧ MemEqOutside [(d,d+32*n)] s t := by
  unfold Apart at pa pb
  induction n generalizing s a b d v with
  | zero =>
    exact ⟨s,Steps.refl _,hp,fun _ _ => rfl,fun i hi => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    rw [show 4*(n+1)=4*n+4 by omega] at h
    have v0 : saved s a b (v 0) = v 1 := by simpa using hv 0 (by omega)
    have v1 : saved s (a+8) (b+8) (v 1) = v 2 := by simpa using hv 1 (by omega)
    have v2 : saved s (a+16) (b+16) (v 2) = v 3 := by simpa using hv 2 (by omega)
    have v3 : saved s (a+24) (b+24) (v 3) = v 4 := by simpa using hv 3 (by omega)
    obtain ⟨z,sz,zp,zr,pr,w0,w1,w2,w3,fr⟩ := quad_step hc hp h aa ab ad (by omega) (by omega)
      (by omega) (by unfold MEMORY_BYTES at na; omega)
    rw [v0] at zr w0 w1 w2 w3
    rw [v1] at zr w1 w2 w3
    rw [v2] at zr w2 w3
    rw [v3] at zr w3
    simp only [show 4*n = 0 ↔ n=0 by omega] at zp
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
    rw [show 25*(n+1)=25+25*n by omega]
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

def evalQuads (w p k : Nat) : Nat :=
  min 111 ((2 * dpSpan w p (k + 1) + 7) / 4)

def evalCells (w p k : Nat) : Nat := 4 * evalQuads w p k

theorem evalQuads_pos (w p k : Nat) : 0 < evalQuads w p k := by
  unfold evalQuads
  have : 1 ≤ (2 * dpSpan w p (k + 1) + 7) / 4 := by omega
  omega

theorem evalQuads_le (w p k : Nat) : evalQuads w p k ≤ 111 := min_le_left ..

theorem count_zero_of_gt {w : Nat} (hw : 1 < w) (p : Nat) :
    ∀ k i, dpDegree w p k < i → WDp.count w p k i = 0
  | 0, i, hi => by
    rw [WDp.count, Nat.zero_sub]
    unfold dpDegree at hi
    change (if i = 0 then 1 else 0) = 0
    rw [if_neg (by omega)]
  | k + 1, i, hi => by
    rw [WDp.count_succ]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdl : d < widthAt w p k := Finset.mem_range.mp hd
    unfold WDp.dc
    split_ifs with hdi
    · apply count_zero_of_gt hw p k (i - d)
      unfold dpDegree at hi ⊢
      unfold widthAt at hdl
      rw [Nat.succ_mul] at hi
      have hkm : k ≤ k * (w - 1) := Nat.le_mul_of_pos_right k (by omega)
      split_ifs at hdl <;> omega
    · rfl

theorem dpDegree_lt_evalCells (w p k : Nat) (hlt : evalCells w p k < 444) :
    dpDegree w p (k + 1) < evalCells w p k := by
  unfold evalCells evalQuads at hlt ⊢
  have h1 : (2 * dpSpan w p (k + 1) + 7) / 4 < 111 := by omega
  have hsp : dpSpan w p (k + 1) < 219 := by omega
  unfold dpSpan at hsp ⊢
  split_ifs at hsp ⊢ <;> omega

theorem build_row {im : Image} {pc : Word} {s : MachineState} {w p k : Nat}
    (hc : CodeAt im pc quadCode) (hp : s.pc = pc)
    (start : ScanRegs s (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (evalCells w p k) 0)
    (h : CellRow s w p k) (pad : Pad s)
    (zt : ∀ i, evalCells w p k ≤ i → i < 444 → s.getMem (W (scratch (k+1) + 8*i)) = 0#64)
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (25 * evalQuads w p k) (25 * evalQuads w p k) t ∧ t.pc = pc + 100#64 ∧
      RegsPreserved quadUsed s t ∧ CellRow t w p (k+1) ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  have hpos := evalQuads_pos w p k
  have hle := evalQuads_le w p k
  obtain ⟨t,st,pt,rt,wt,mt⟩ :=
    quad_run hc (evalQuads w p k) (v:=runVal w p k) (s:=s)
      (by rw [if_neg (by omega)]; exact hp) start (by unfold scratch;omega)
      (by unfold scratch;omega) (by unfold scratch;omega)
      (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch MEMORY_BYTES;omega)
      (by unfold scratch MEMORY_BYTES;omega)
      (by unfold Apart scratch;omega) (by unfold Apart scratch;omega)
      (fun i hi => window h pad hw lim hk i (by omega))
  have mem : MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
    intro q hq
    apply mt
    simp only [List.forall_mem_singleton] at hq ⊢
    omega
  refine ⟨t,st,pt,rt,?_,mem⟩
  intro i hi
  by_cases hlt : i < evalCells w p k
  · exact wt i hlt
  · have hdeg := dpDegree_lt_evalCells w p k (by omega)
    rw [count_zero_of_gt hw p (k+1) i (by omega)]
    have := mt (W (scratch (k+1) + 8*i)) (by
      simp only [List.forall_mem_singleton, W]
      rw [bv_ofNat_toNat_of_lt (by unfold scratch; omega)]
      unfold evalCells at hlt
      omega)
    exact this.trans (zt i (by omega) hi)


end ShrincsGolfCandidate.S2769.Machine.Vdp
