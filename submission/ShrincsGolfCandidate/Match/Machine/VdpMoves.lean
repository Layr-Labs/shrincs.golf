-- Modified 2026-12-21 (v234, copy: end pointer for row copies and one final nibble mask in the verifier fold, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 B unchanged, VF_OWN -5,065
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): `quadLoop` is 25 words (`beq x15,x0` to the exit, `bne x8,x14`), `quadCode` is the loop, `quad_step`/`quad_run` stop early, `build_row` takes `quads w p k` quads (`quadCost` steps) given `Zero` above them; `count_pos` (new).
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

/-- Yukon V-r (idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915): the loop
leaves as soon as the fourth sum of a quad is zero (`beq x15,x0`), and otherwise when the source pointer
x8 reaches the end in x14 (`bne x8,x14`).  The trailing cells of a row are then already zero. -/
def quadLoop : List (BitVec 32) := [
  0x00043803#32, 0x00063883#32, 0x00843283#32, 0x00863303#32, 0x01043903#32, 0x01063983#32,
  0x01843a03#32, 0x01863a83#32, 0x010787b3#32, 0x411787b3#32, 0x00f6b023#32, 0x005787b3#32,
  0x406787b3#32, 0x00f6b423#32, 0x012787b3#32, 0x413787b3#32, 0x00f6b823#32, 0x014787b3#32,
  0x415787b3#32, 0x00f6bc23#32, 0x00078a63#32, 0x02040413#32, 0x02060613#32, 0x02068693#32,
  0xfae410e3#32]
def quadCode : List (BitVec 32) := quadLoop
abbrev quadA : List (BitVec 32) := quadLoop.take 21
abbrev quadB : List (BitVec 32) := quadLoop.drop 21
shrincs_block quadABlock := symRun {} quadA 0x1000#64 22
shrincs_block quadBBlock := symRun {} quadB 0x1000#64 5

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

structure QuadRegs (s : MachineState) (a b d e : Nat) (v : Word) : Prop where
  src : s.getReg .x8 = W a
  lag : s.getReg .x12 = W b
  dst : s.getReg .x13 = W d
  stop : s.getReg .x14 = W e
  acc : s.getReg .x15 = v

theorem quad_step {s : MachineState} {a b d e : Nat} {v : Word}
    (hc : CodeAt im pc quadLoop) (hp : s.pc = pc) (h : QuadRegs s a b d e v)
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (na : a+32 ≤ MEMORY_BYTES)
    (nb : b+32 ≤ MEMORY_BYTES) (nd : d+32 ≤ MEMORY_BYTES) (he : e < 2^64) :
    let x := saved s a b v
    let y := saved s (a+8) (b+8) x
    let z := saved s (a+16) (b+16) y
    let w := saved s (a+24) (b+24) z
    ∃ t, Steps im s (if w = 0#64 then 21 else 25) (if w = 0#64 then 21 else 25) t ∧
      t.pc = (if w = 0#64 then pc+100#64 else if a+32 = e then pc+100#64 else pc) ∧
      (w ≠ 0#64 → QuadRegs t (a+32) (b+32) (d+32) e w) ∧ RegsPreserved quadUsed s t ∧
      t.getMem (W d) = x ∧ t.getMem (W (d+8)) = y ∧
      t.getMem (W (d+16)) = z ∧ t.getMem (W (d+24)) = w ∧
      MemEqOutside [(d,d+32)] s t := by
  intro x y z w
  have hcA : CodeAt im (pc + W (4*0)) quadA := CodeAt.sub hc 0 21 (by decide)
  have hcB : CodeAt im (pc + 84#64) quadB := CodeAt.sub hc 21 4 (by decide)
  have runA := symRun_reloc quadABlock rfl hcA s (by rw [hp]; exact (BitVec.add_zero pc).symm) (by
    simp only [Result.obligs,quadABlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.lag,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let pA := quadABlock.res.pc.eval s + ((pc + W (4*0))-0x1000#64)
  let u := quadABlock.res.st.toState s pA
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
  have u15 : u.getReg .x15 = w := by
    rw [show u = quadABlock.res.st.toState s pA from rfl,SymState.toState_getReg]
    simp only [quadABlock.res,RegFile.get,E.eval,BinOp.eval,h.acc,h.src,h.lag,
      BitVec.add_zero,plus8,plus16,plus24,w,z,y,x,saved]
  have upc : u.pc = if u.getReg .x15 = 0#64 then pc+100#64 else pc+84#64 := by
    rw [show u = quadABlock.res.st.toState s pA from rfl,SymState.toState_getReg]
    dsimp only [SymState.toState_pc,pA]
    simp only [quadABlock.res,E.eval,BinOp.eval,CmpOp.eval,RegFile.get,beq_iff_eq]
    split_ifs <;> first
      | simpa only [BitVec.add_zero] using bv_reloc_off pc (W (4*0)) 4196#64 100#64 rfl
      | simpa only [BitVec.add_zero] using bv_reloc_off pc (W (4*0)) 4180#64 84#64 rfl
  rw [u15] at upc
  have um0 : u.getMem (W d) = x ∧ u.getMem (W (d+8)) = y ∧
      u.getMem (W (d+16)) = z ∧ u.getMem (W (d+24)) = w := by
    refine ⟨?_,?_,?_,?_⟩ <;>
    · rw [show u = quadABlock.res.st.toState s pA from rfl,SymState.toState_getMem]
      simp only [quadABlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.dst,h.src,h.lag,
        h.acc,BitVec.add_zero,plus8,plus16,plus24,n01,n02,n03,n12,n13,n23,
        if_false,if_true,w,z,y,x,saved]
  have uf : MemEqOutside [(d,d+32)] s u := by
    apply region s pA .x13 h.dst (len:=32) nd
    intro kv hk
    simp only [quadABlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨24,by decide,rfl⟩
    · exact ⟨16,by decide,rfl⟩
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  have ur : RegsPreserved quadUsed s u := SymState.regsPreserved rfl s pA
  by_cases w0 : w = 0#64
  · rw [if_pos w0] at upc
    refine ⟨u,?_,?_,fun hw => absurd w0 hw,ur,um0.1,um0.2.1,um0.2.2.1,um0.2.2.2,uf⟩
    · rw [if_pos w0]; exact runA
    · rw [if_pos w0]; exact upc
  · rw [if_neg w0] at upc
    have runB := symRun_reloc quadBBlock rfl hcB u upc trivial
    let pB := quadBBlock.res.pc.eval u + ((pc + 84#64)-0x1000#64)
    let t := quadBBlock.res.st.toState u pB
    have tm : ∀ q, t.getMem q = u.getMem q := SymState.memEq_of_nil rfl u pB
    have cond : W (a+32) = W e ↔ a+32 = e := by
      unfold MEMORY_BYTES at na
      exact eqW (by omega) he
    have u8 : u.getReg .x8 = W a := by change s.getReg .x8 = _; exact h.src
    have u12 : u.getReg .x12 = W b := by change s.getReg .x12 = _; exact h.lag
    have u13 : u.getReg .x13 = W d := by change s.getReg .x13 = _; exact h.dst
    have u14 : u.getReg .x14 = W e := by change s.getReg .x14 = _; exact h.stop
    refine ⟨t,?_,?_,fun _ => ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [if_neg w0]; exact runA.trans runB
    · rw [if_neg w0]
      dsimp only [t,SymState.toState_pc,pB]
      simp only [quadBBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq]
      rw [u8,u14,plus32]
      by_cases ce : a+32 = e
      · rw [if_pos ce, if_neg (by rw [cond]; exact not_not.mpr ce)]
        exact bv_reloc_off pc 84#64 4112#64 100#64 (by decide)
      · rw [if_neg ce, if_pos (by rw [cond]; exact ce)]
        simpa only [BitVec.add_zero] using bv_reloc_off pc 84#64 4012#64 0#64 (by decide)
    · change u.getReg .x8 + 32#64 = _
      rw [u8,plus32]
    · change u.getReg .x12 + 32#64 = _
      rw [u12,plus32]
    · change u.getReg .x13 + 32#64 = _
      rw [u13,plus32]
    · change u.getReg .x14 = _; exact u14
    · change u.getReg .x15 = _; exact u15
    · exact ur.trans (SymState.regsPreserved rfl u pB) (fun _ h => h) (fun _ h => h)
    · rw [tm]; exact um0.1
    · rw [tm]; exact um0.2.1
    · rw [tm]; exact um0.2.2.1
    · rw [tm]; exact um0.2.2.2
    · intro q hq; rw [tm]; exact uf q hq

theorem quad_run (hc : CodeAt im pc quadLoop) (n : Nat) (hn : 0 < n)
    {s : MachineState} {a b d e : Nat} {v : Nat → Word}
    (hp : s.pc = pc) (h : QuadRegs s a b d e (v 0)) (aa : a%8=0) (ab : b%8=0) (ad : d%8=0)
    (na : a+32*n ≤ MEMORY_BYTES) (nb : b+32*n ≤ MEMORY_BYTES)
    (nd : d+32*n ≤ MEMORY_BYTES) (he : e < 2^64) (pa : Apart a d (4*n)) (pb : Apart b d (4*n))
    (hv : ∀ i < 4*n, saved s (a+8*i) (b+8*i) (v i) = v (i+1))
    (mid : ∀ j, j+1 < n → v (4*j+4) ≠ 0#64 ∧ a+32*(j+1) ≠ e)
    (fin : v (4*n) = 0#64 ∨ a+32*n = e) :
    ∃ t, Steps im s (if v (4*n) = 0#64 then 25*n-4 else 25*n)
        (if v (4*n) = 0#64 then 25*n-4 else 25*n) t ∧ t.pc = pc+100#64 ∧
      RegsPreserved quadUsed s t ∧
      (∀ i < 4*n, t.getMem (W (d+8*i)) = v (i+1)) ∧ MemEqOutside [(d,d+32*n)] s t := by
  unfold Apart at pa pb
  induction n generalizing s a b d v with
  | zero => omega
  | succ n ih =>
    have v0 : saved s a b (v 0) = v 1 := by simpa using hv 0 (by omega)
    have v1 : saved s (a+8) (b+8) (v 1) = v 2 := by simpa using hv 1 (by omega)
    have v2 : saved s (a+16) (b+16) (v 2) = v 3 := by simpa using hv 2 (by omega)
    have v3 : saved s (a+24) (b+24) (v 3) = v 4 := by simpa using hv 3 (by omega)
    obtain ⟨z,sz,zp,zr,pr,w0,w1,w2,w3,fr⟩ := quad_step hc hp h aa ab ad (by omega) (by omega)
      (by omega) he
    simp only [v0,v1,v2,v3] at sz zp zr w0 w1 w2 w3
    have writes (t : MachineState) (tf : MemEqOutside [(d+32,d+32*(n+1))] z t)
        (tw : ∀ i < 4*n, t.getMem (W (d+32+8*i)) = v (i+4+1)) :
        ∀ i < 4*(n+1), t.getMem (W (d+8*i)) = v (i+1) := by
      rintro (_|_|_|_|i) hi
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
        rw [show d+8*(i+4) = d+32+8*i by omega]
        exact tw i (by omega)
    by_cases last : n = 0
    · subst last
      have fin' : v 4 = 0#64 ∨ a+32 = e := by simpa using fin
      refine ⟨z,?_,?_,pr,?_,?_⟩
      · by_cases e4 : v 4 = 0#64
        · simpa [e4] using sz
        · simpa [e4] using sz
      · rw [zp]
        rcases fin' with e4 | e4
        · rw [if_pos e4]
        · split_ifs <;> first | rfl | exact absurd e4 ‹_›
      · intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · exact w0
        · exact w1
        · exact w2
        · exact w3
      · simpa using fr
    · obtain ⟨m4,me⟩ := mid 0 (by omega)
      simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at m4 me
      rw [if_neg m4,if_neg me] at zp
      rw [if_neg m4] at sz
      have zr' := zr m4
      have shift (x i : Nat) : x+32+8*i = x+8*(i+4) := by omega
      have next (i : Nat) (hi : i < 4*n) :
          saved z (a+32+8*i) (b+32+8*i) (v (i+4)) = v (i+4+1) := by
        simp only [shift,saved]
        rw [read_away (k:=a+8*(i+4)) fr (by omega) (by omega),
          read_away (k:=b+8*(i+4)) fr (by omega) (by omega)]
        exact hv (i+4) (by omega)
      obtain ⟨t,zt,tp,tr,tw,tf⟩ := ih (v:=fun i => v (i+4)) (by omega) zp zr'
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) next
        (fun j hj => by
          have := mid (j+1) (by omega)
          simp only [show 4*(j+1)+4 = 4*j+4+4 by omega, show a+32*(j+1+1) = a+32+32*(j+1) by omega] at this
          exact this)
        (by simpa [show 4*(n+1) = 4*n+4 by omega, show a+32*(n+1) = a+32+32*n by omega] using fin)
      have cost : (if v (4*n+4) = 0#64 then 25*n-4 else 25*n) + 25 =
          (if v (4*(n+1)) = 0#64 then 25*(n+1)-4 else 25*(n+1)) := by
        rw [show 4*(n+1) = 4*n+4 by omega]
        split_ifs <;> omega
      refine ⟨t,?_,tp,pr.trans tr (fun _ h => h) (fun _ h => h),
        writes t ?_ (fun i hi => by simpa [Nat.add_assoc] using tw i hi),?_⟩
      · rw [← cost]
        exact Steps.of_eq (sz.trans (by simpa [show 4*n+4 = 4*n+4 from rfl] using zt)) (by omega) (by omega)
      · intro q hq
        apply tf q
        simp only [List.forall_mem_singleton] at hq ⊢
        omega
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

/-- The cursor reaches the precomputed end exactly on the last store. -/
def cursorCode : List (BitVec 32) := [0x00043803#32, 0x0104b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32]
shrincs_block cursorBlock := symRun {} cursorCode 0x1000#64 6

structure EndCopy (s : MachineState) (a d n : Nat) : Prop where
  src : s.getReg .x8 = W a
  dst : s.getReg .x9 = W d
  stop : s.getReg .x10 = W (d+8*n)

theorem cursor_step {s : MachineState} {a d n : Nat}
    (hc : CodeAt im pc cursorCode) (hp : s.pc = pc) (h : EndCopy s a d (n+1))
    (aa : a%8=0) (ad : d%8=0) (na : a+8 ≤ MEMORY_BYTES)
    (nd : d+8 ≤ MEMORY_BYTES) (hn : d+8*(n+1) < 2^64) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if n = 0 then pc+20#64 else pc) ∧
      EndCopy t (a+8) (d+8) n ∧ RegsPreserved moveUsed s t ∧
      t.getMem (W d) = s.getMem (W a) ∧ MemEqOutside [(d,d+8)] s t := by
  have run := symRun_reloc cursorBlock rfl hc s hp (by
    simp only [Result.obligs,cursorBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let p := cursorBlock.res.pc.eval s + (pc-0x1000#64)
  let t := cursorBlock.res.st.toState s p
  have stop : t.getReg .x10 = W (d+8+8*n) := by
    rw [show d+8+8*n = d+8*(n+1) by omega]
    exact h.stop
  have cmp : W (d+8) = W (d+8*(n+1)) ↔ n = 0 := by
    rw [eqW (by omega) hn]
    omega
  refine ⟨t,run,?_,⟨?_,?_,stop⟩,SymState.regsPreserved rfl s p,?_,?_⟩
  · dsimp only [t,SymState.toState_pc,p]
    simp only [cursorBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,h.dst,h.stop,plus8,cmp]
    by_cases e : n = 0
    · rw [if_pos e,if_neg (not_not.mpr e)]
      simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4116#64 20#64 rfl
    · rw [if_neg e,if_pos e]
      simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · change s.getReg .x8 + 8#64 = _
    rw [h.src,plus8]
  · change s.getReg .x9 + 8#64 = _
    rw [h.dst,plus8]
  · rw [show t = cursorBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    simp only [cursorBlock.res,memEval,Addr.eval,E.eval,h.dst,h.src,BitVec.add_zero,if_true]
  · apply region s p .x9 h.dst (len:=8) nd
    intro kv hk
    simp only [cursorBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩

theorem cursor_run (hc : CodeAt im pc cursorCode) (n : Nat)
    {s : MachineState} {a d : Nat}
    (hp : s.pc = if n=0 then pc+20#64 else pc) (h : EndCopy s a d n)
    (aa : a%8=0) (ad : d%8=0) (na : a+8*n ≤ MEMORY_BYTES)
    (nd : d+8*n ≤ MEMORY_BYTES) (sep : Apart a d n) :
    ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = pc+20#64 ∧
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
    obtain ⟨z,sz,zp,zr,pr,wr,fr⟩ := cursor_step hc hp h aa ad (by omega)
      (by omega) (by unfold MEMORY_BYTES at nd; omega)
    obtain ⟨t,zt,tp,tr,td,tw,tf⟩ := ih zp zr (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have shift (x i : Nat) : x+8+8*i = x+8*(i+1) := by omega
    rw [shift] at td
    rw [show 5*(n+1)=5+5*n by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans tr (fun _ h => h) (fun _ h => h),td,?_,?_⟩
    · rintro (_|i) hi
      · rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,read_away tf (by omega) (by omega)]
        exact wr
      · rw [← shift,← shift]
        exact (tw i (by omega)).trans (read_away fr (by omega) (by omega))
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (tf q (by simp; omega)).trans (fr q (by simp; omega))

/-- Yukon V-r: the quads that row k+1 takes (up to the first zero fourth sum, at most 111). -/
def quads (w p k : Nat) : Nat :=
  if dpDegree w p (k+1) ≤ 442 then (dpDegree w p (k+1) + 1)/4 + 1 else 111

/-- Yukon V-r: the steps of the quad loop for row k+1. -/
def quadCost (w p k : Nat) : Nat :=
  if dpDegree w p (k+1) ≤ 442 then 25 * quads w p k - 4 else 2775

def Zero (s : MachineState) (m L : Nat) : Prop :=
  ∀ i, L ≤ i → i < 444 → s.getMem (W (scratch m + 8*i)) = 0#64

theorem count_pos {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k sm, sm ≤ dpDegree w plain k → 0 < count w plain k sm
  | 0, sm, hs => by
    have e : sm = 0 := by unfold dpDegree at hs; omega
    subst e
    simp [count, cntCut, S2795.cntW]
  | k+1, sm, hs => by
    rw [degree_succ hw] at hs
    rw [count_succ]
    have hb : 1 ≤ widthAt w plain k := by unfold widthAt; split <;> omega
    have hd : sm - min sm (dpDegree w plain k) < widthAt w plain k := by omega
    refine Nat.lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => dc w plain k sm j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hd))
    simp only [dc, if_pos (show sm - min sm (dpDegree w plain k) ≤ sm by omega)]
    exact count_pos hw plain k _ (by omega)

theorem build_row {im : Image} {pc : Word} {s : MachineState} {w p k : Nat}
    (hc : CodeAt im pc quadCode) (hp : s.pc = pc)
    (start : QuadRegs s (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) (scratch k+3552) 0)
    (h : CellRow s w p k) (pad : Pad s) (zr : Zero s (k+1) (4*quads w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s (quadCost w p k) (quadCost w p k) t ∧ t.pc = pc + 100#64 ∧
      RegsPreserved quadUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  have q1 : 1 ≤ quads w p k ∧ quads w p k ≤ 111 := by unfold quads; split <;> omega
  have cnt_lt (i : Nat) : count w p (k+1) i < 2^64 := count_lt64 (by omega) (by omega) p i
  have mid : ∀ j, j+1 < quads w p k →
      runVal w p k (4*j+4) ≠ 0#64 ∧ scratch k + 32*(j+1) ≠ scratch k + 3552 := by
    intro j hj
    refine ⟨?_,by unfold quads at hj; split at hj <;> omega⟩
    rw [show 4*j+4 = (4*j+3)+1 by omega]
    change W (count w p (k+1) (4*j+3)) ≠ 0#64
    intro e
    have z := (isZero (cnt_lt _)).1 e
    have pos := count_pos hw p (k+1) (4*j+3) (by unfold quads at hj; split at hj <;> omega)
    omega
  have fin : runVal w p k (4*quads w p k) = 0#64 ∨ scratch k + 32*quads w p k = scratch k + 3552 := by
    by_cases dg : dpDegree w p (k+1) ≤ 442
    · left
      have e : 4*quads w p k = (4*quads w p k - 1)+1 := by omega
      rw [e]
      change W (count w p (k+1) _) = 0#64
      rw [count_outside hw p (k+1) _ (by unfold quads; rw [if_pos dg]; omega)]
    · right
      have q111 : quads w p k = 111 := by unfold quads; rw [if_neg dg]
      rw [q111]
  have cost : (if runVal w p k (4*quads w p k) = 0#64 then 25*quads w p k - 4 else 25*quads w p k) =
      quadCost w p k := by
    by_cases dg : dpDegree w p (k+1) ≤ 442
    · have z4 : runVal w p k (4*quads w p k) = 0#64 := by
        have e : 4*quads w p k = (4*quads w p k - 1)+1 := by omega
        rw [e]
        change W (count w p (k+1) _) = 0#64
        rw [count_outside hw p (k+1) _ (by unfold quads; rw [if_pos dg]; omega)]
      rw [if_pos z4]
      unfold quadCost; rw [if_pos dg]
    · have q111 : quads w p k = 111 := by unfold quads; rw [if_neg dg]
      have nz : runVal w p k (4*quads w p k) ≠ 0#64 := by
        rw [q111]
        change W (count w p (k+1) 443) ≠ 0#64
        intro e
        have z := (isZero (cnt_lt _)).1 e
        have pos := count_pos hw p (k+1) 443 (by omega)
        omega
      rw [if_neg nz, q111]
      unfold quadCost; rw [if_neg dg]
  obtain ⟨t,st,pt,rt,wt,mt⟩ :=
    quad_run hc (quads w p k) (by omega) (v:=runVal w p k) (s:=s) hp start
      (by unfold scratch;omega)
      (by unfold scratch;omega) (by unfold scratch;omega)
      (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch MEMORY_BYTES;omega)
      (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch; omega)
      (by unfold Apart scratch;omega) (by unfold Apart scratch;omega)
      (fun i hi => window h pad hw lim hk i (by omega)) mid fin
  rw [cost] at st
  refine ⟨t,st,pt,rt,?_,?_⟩
  · intro i hi
    by_cases lt : i < 4*quads w p k
    · exact wt i lt
    · rw [read_away mt (by unfold scratch MEMORY_BYTES;omega) (.inr (by omega)),
        zr i (by omega) hi]
      have dg : dpDegree w p (k+1) < i := by
        unfold quads at lt; split at lt <;> omega
      rw [count_outside hw p (k+1) i dg]
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact mt q (by simp only [List.forall_mem_singleton]; omega)


end ShrincsGolfCandidate.S2769.Machine.Vdp
