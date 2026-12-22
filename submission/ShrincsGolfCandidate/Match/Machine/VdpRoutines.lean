-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the end-pointer copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): runtime block 39 words (setRow, quad loop, `addi x8,x11,0`, plain copy, ret); `copyCost n = 6n+2`
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3338
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x337c
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3398
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): setRow puts x13 - 544 = scratch k + 3,552 (the source end) in x14; `evaluate` takes `Zero` for row k+1 and costs `quadCost w p k + 8` steps.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x33c8.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x33d8.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x33f0; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3408; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3414; the jump to it is re-encoded.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the bulk copy is at 0x3438; the jump to it follows; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the bulk copy is at 0x3430; the jump to it follows; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the bulk copy is at 0x3408; the jump to it follows; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the bulk copy is at 0x33c8 behind the longer rank install; the jump to it follows; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): setRow puts x13 + 1,776 in x14 for the end-pointer quad loop (evaluate 2,783 -> 2,673 steps); the bulk copy moved up by 56 words to 0x33a4 behind the longer rank install; the jump to it follows.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Verifier four-cell scan and short row copy entry points.
import ShrincsGolfCandidate.Match.Machine.VdpBulk

namespace ShrincsGolfCandidate.S2769.Machine.Vdp.Row2
open ShrincsGolf Survive WDp NttBoot
open DpBoot (scratch runVal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

/-! Byte-level packing lemma for the paired producer. The payload may be
arbitrary, even on the speculative suffix. The two seed stores have indices
0 and 14. Index 12 resumes from scratch row 9. -/

def width (i : Nat) := if i < 14 then 43 else 54
def plain (i : Nat) := if i < 12 then 11 else if i < 14 then 9 else 10
def row (i : Nat) := if i < 12 then i else if i < 14 then i-2 else i-14
def keep (i : Nat) := dpSpan (width i) (plain i) (row i)
def pairs (w p k : Nat) := min 222 ((dpDegree w p k + 1)/2 + 1)
def emit (i : Nat) := if row i = 0 then 1 else 2 * pairs (width i) (plain i) (row i)
def base : Nat → Nat
  | 0 => 0xff4a40
  | i+1 => base i + 8 * keep i

/-- Every paired test before the last is nonzero, even as an RV64 word.
The final test is zero or the source pointer has reached the row limit. -/
theorem stop (w p k : Nat) (hw : 1 < w) (hlim : w ≤ 54) (hk : k < 11) :
    let g := pairs w p (k+1)
    (∀ j, j+1 < g → runVal w p k (2*j+2) ≠ 0#64 ∧ 16*(j+1) ≠ 3552) ∧
    (runVal w p k (2*g) = 0#64 ∨ 16*g = 3552) := by
  intro g
  constructor
  · intro j hj
    unfold g pairs at hj
    refine ⟨?_, by omega⟩
    change W (count w p (k+1) (2*j+1)) ≠ 0#64
    have pos := count_pos hw p (k+1) (2*j+1) (by omega)
    have lt : count w p (k+1) (2*j+1) < 2^64 := count_lt64 (by omega) (by omega) p _
    intro e
    have a := congrArg BitVec.toNat e
    simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at a
    omega
  · by_cases h : g = 222
    · right; rw [h]
    left
    have gt : dpDegree w p (k+1) < 2*g-1 := by unfold g pairs at *; omega
    rw [show 2*g = (2*g-1)+1 by omega]
    change W (count w p (k+1) _) = 0#64
    rw [count_outside hw p _ _ gt]

theorem bounds : (∀ i < 26, 1 ≤ keep i ∧ keep i ≤ emit i ∧ emit i ≤ 444 ∧
    base i % 8 = 0 ∧ base i + 8 * emit i ≤ 0xffcf70 ∧
    scratch (row i) + 3552 < 0xff4a40) ∧
    keep 25 = 444 ∧ base 26 = 0xffcf70 := by decide +kernel

/-- The oldest scratch value remaining after each reuse is either zero
or in a cell that is rewritten. The two tail rows precede the broad pass. -/
theorem reuse : ∀ i < 26, ∀ j < i, row j = row i → row i ≠ 0 →
    emit i = 444 ∨ dpDegree (width j) (plain j) (row j) < emit i := by decide +kernel

def write (m : Nat → Byte) (v : Nat → Nat → Byte) (i n x : Nat) :=
  if base i ≤ x ∧ x < base i + 8*n then v i (x-base i) else m x

def pack (m : Nat → Byte) (v : Nat → Nat → Byte) (len : Nat → Nat) : Nat → Nat → Byte
  | 0 => m
  | i+1 => write (pack m v len i) v i (len i)

/-- Only the uncommitted interval can differ after each paired scan.
At the end that interval is empty, so all speculative bytes were overwritten. -/
theorem overstore (m : Nat → Byte) (v : Nat → Nat → Byte) :
    pack m v emit 26 = pack m v keep 26 := by
  have inv (i : Nat) (hi : i ≤ 26) (x : Nat) (hx : x < base i ∨ 0xffcf70 ≤ x) :
      pack m v emit i x = pack m v keep i x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨_,le,_,_,ub,_⟩ := bounds.1 i hi
      rw [base] at hx
      simp only [pack,write]
      split_ifs <;> first | rfl | exact ih (by omega) (by omega) | omega
  funext x
  exact inv 26 le_rfl x (by rw [bounds.2.2]; omega)

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DpBoot (saved CellRow Pad window)

def loop : List (BitVec 32) := [
  0x00043803#32,0x00063883#32,0x010787b3#32,0x411787b3#32,0x00f6b023#32,0x00f53023#32,
  0x00843803#32,0x00863883#32,0x010787b3#32,0x411787b3#32,0x00f6b423#32,0x00f53423#32,
  0x00078c63#32,0x01040413#32,0x01060613#32,0x01068693#32,0x01050513#32,0xfae41ee3#32]
shrincs_block body := symRun { noAlias := true } (loop.take 13) 0x2b3c#64 13
shrincs_block advance := symRun {} (loop.drop 13) 0x2b70#64 5
def used := [Reg.x8,.x10,.x12,.x13,.x15,.x16,.x17]
structure Regs (s : MachineState) (a b d q e : Nat) (v : Word) : Prop where
  src : s.getReg .x8 = W a
  lag : s.getReg .x12 = W b
  dst : s.getReg .x13 = W d
  packed : s.getReg .x10 = W q
  stop : s.getReg .x14 = W e
  acc : s.getReg .x15 = v

private theorem ne {m n : Nat} (hm : m < 2^64) (hn : n < 2^64) (h : m ≠ n) : W m ≠ W n := by
  intro h'
  have t := congrArg BitVec.toNat h'
  unfold W at t
  rw [bv_ofNat_toNat_of_lt hm,bv_ofNat_toNat_of_lt hn] at t
  contradiction

variable {im : Image} {s : MachineState}

theorem pair_step {a b d q e : Nat} {v : Word}
    (hc : CodeAt im 0x2b3c loop) (hp : s.pc = 0x2b3c) (h : Regs s a b d q e v)
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (aq : q%8=0)
    (na : a+16 ≤ d) (nb : b+16 ≤ d) (nd : d+16 ≤ q) (nq : q+16 ≤ MEMORY_BYTES) (he : e < 2^64) :
    let x := saved s a b v
    let y := saved s (a+8) (b+8) x
    ∃ t, Steps im s (if y = 0#64 then 13 else 18) (if y = 0#64 then 13 else 18) t ∧
      t.pc = (if y = 0#64 then 0x2b84 else if a+16 = e then 0x2b84 else 0x2b3c) ∧
      (y ≠ 0#64 → Regs t (a+16) (b+16) (d+16) (q+16) e y) ∧ RegsPreserved used s t ∧
      t.getMem (W d) = x ∧ t.getMem (W (d+8)) = y ∧
      t.getMem (W q) = x ∧ t.getMem (W (q+8)) = y ∧
      MemEqOutside [(d,d+16),(q,q+16)] s t := by
  intro x y
  have mem : MEMORY_BYTES = 2^24 := rfl
  have hb : CodeAt im 0x2b3c (loop.take 13) := CodeAt.sub hc 0 13 (by decide)
  have run := symRun_sound body hb s hp (by
    simp only [Result.obligs,body.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.lag,h.dst,h.packed,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega
                  | rw [bv_ofNat_add,bv_ofNat_add]; apply ne <;> omega)
  let u := body.res.toState s
  have up : u.pc = if y = 0#64 then 0x2b84 else 0x2b70 := by
    simp only [u,Result.toState,SymState.toState_pc,body.res,CmpOp.eval,E.eval,BinOp.eval,
      h.acc,h.src,h.lag,beq_iff_eq,x,y,saved,W,bv_ofNat_add]
    rfl
  have um : u.getMem (W d) = x ∧ u.getMem (W (d+8)) = y ∧
      u.getMem (W q) = x ∧ u.getMem (W (q+8)) = y := by
    have n01 : W d ≠ W (d+8) := ne (by omega) (by omega) (by omega)
    have n02 : W d ≠ W q := ne (by omega) (by omega) (by omega)
    have n03 : W d ≠ W (q+8) := ne (by omega) (by omega) (by omega)
    have n13 : W (d+8) ≠ W (q+8) := ne (by omega) (by omega) (by omega)
    have n21 : W q ≠ W (d+8) := ne (by omega) (by omega) (by omega)
    have n23 : W q ≠ W (q+8) := ne (by omega) (by omega) (by omega)
    simp only [u,Result.toState_getMem,body.res,memEval,Addr.eval,E.eval,BinOp.eval,h.dst,h.src,h.lag,
      h.acc,h.packed,BitVec.add_zero,show ∀ n, W n + 8#64 = W (n+8) from fun n => bv_ofNat_add n 8,
      n01,n02,n03,n13,n21,n23,if_false,if_true,x,y,saved,and_self]
  have uf : MemEqOutside [(d,d+16),(q,q+16)] s u := by
    unfold u Result.toState
    apply SymState.memEqOutside
    intro kv hk r hr
    simp only [body.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    simp at hr
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval,E.eval,h.dst,h.packed,W,bv_ofNat_add] <;>
      rintro rfl <;> rw [bv_ofNat_toNat_of_lt (by omega)] at hr <;> omega
  have ur : RegsPreserved used s u := SymState.regsPreserved rfl s _
  by_cases hy : y = 0#64
  · simp only [if_pos hy] at up ⊢
    exact ⟨u,run,up,fun hn => absurd hy hn,ur,um.1,um.2.1,um.2.2.1,um.2.2.2,uf⟩
  simp only [if_neg hy] at up ⊢
  have ha : CodeAt im 0x2b70 (loop.drop 13) := CodeAt.sub hc 13 5 (by decide)
  let t := advance.res.toState u
  have st : Steps im u 5 5 t := symRun_sound advance ha u up trivial
  have u8 : u.getReg .x8 = W a := h.src
  have u12 : u.getReg .x12 = W b := h.lag
  have u13 : u.getReg .x13 = W d := h.dst
  have u10 : u.getReg .x10 = W q := h.packed
  have u14 : u.getReg .x14 = W e := h.stop
  have u15 : u.getReg .x15 = y := by
    simp only [u,Result.toState_getReg,body.res,RegFile.get,E.eval,BinOp.eval,
      h.acc,h.src,h.lag,x,y,saved,W,bv_ofNat_add]
  have pr : RegsPreserved used u t := SymState.regsPreserved rfl u _
  refine ⟨t,run.trans st,?_,fun _ => ⟨?_,?_,?_,?_,u14,u15⟩,ur.trans pr (fun _ h => h) (fun _ h => h),
    um.1,um.2.1,um.2.2.1,um.2.2.2,uf⟩
  · simp only [t,Result.toState,SymState.toState_pc,advance.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,u8,u14,
      show W a + 16#64 = W (a+16) from bv_ofNat_add a 16]
    by_cases e1 : a+16 = e
    · simp [e1]
    · simp [e1,ne (by omega) he e1]
  all_goals
    simp only [t,Result.toState_getReg,advance.res,RegFile.get,E.eval,BinOp.eval,u8,u12,u13,u10,W,bv_ofNat_add]

private theorem away {t : MachineState} {k a b c d : Nat}
    (h : MemEqOutside [(a,b),(c,d)] s t) (hk : k < MEMORY_BYTES)
    (ho : (k < a ∨ b ≤ k) ∧ (k < c ∨ d ≤ k)) : t.getMem (W k) = s.getMem (W k) := by
  apply h
  simp [W,bv_ofNat_toNat_of_lt (show k < 2^64 by unfold MEMORY_BYTES at hk;omega),ho]

theorem pair_run (hc : CodeAt im 0x2b3c loop) (n : Nat) (hn : 0 < n)
    {a b d q e : Nat} {v : Nat → Word}
    (hp : s.pc = 0x2b3c) (h : Regs s a b d q e (v 0))
    (aa : a%8=0) (ab : b%8=0) (ad : d%8=0) (aq : q%8=0)
    (na : a+16*n ≤ d) (nb : b+16*n ≤ d) (nd : d+16*n ≤ q) (nq : q+16*n ≤ MEMORY_BYTES)
    (he : e < 2^64)
    (hv : ∀ i < 2*n, saved s (a+8*i) (b+8*i) (v i) = v (i+1))
    (mid : ∀ j, j+1 < n → v (2*j+2) ≠ 0#64 ∧ a+16*(j+1) ≠ e)
    (fin : v (2*n) = 0#64 ∨ a+16*n = e) :
    ∃ t, Steps im s (if v (2*n) = 0#64 then 18*n-5 else 18*n)
        (if v (2*n) = 0#64 then 18*n-5 else 18*n) t ∧ t.pc = 0x2b84 ∧
      RegsPreserved used s t ∧
      (∀ i < 2*n, t.getMem (W (d+8*i)) = v (i+1) ∧ t.getMem (W (q+8*i)) = v (i+1)) ∧
      MemEqOutside [(d,d+16*n),(q,q+16*n)] s t := by
  induction n generalizing s a b d q v with
  | zero => omega
  | succ n ih =>
    have v0 : saved s a b (v 0) = v 1 := by simpa using hv 0 (by omega)
    have v1 : saved s (a+8) (b+8) (v 1) = v 2 := by simpa using hv 1 (by omega)
    obtain ⟨z,sz,zp,zr,pr,w0,w1,w2,w3,fr⟩ := pair_step hc hp h aa ab ad aq
      (by omega) (by omega) (by omega) (by omega) he
    simp only [v0,v1] at sz zp zr w0 w1 w2 w3
    by_cases last : n = 0
    · subst last
      have fin' : v 2 = 0#64 ∨ a+16 = e := by simpa using fin
      refine ⟨z,?_,?_,pr,?_,fr⟩
      · by_cases e2 : v 2 = 0#64 <;> simpa [e2] using sz
      · rw [zp]
        rcases fin' with e2 | e2 <;> simp [e2]
      · intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact ⟨w0,w2⟩
        · exact ⟨w1,w3⟩
    obtain ⟨m2,me⟩ := mid 0 (by omega)
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at m2 me
    rw [if_neg m2,if_neg me] at zp
    rw [if_neg m2] at sz
    have shift (x i : Nat) : x+16+8*i = x+8*(i+2) := by omega
    have next (i : Nat) (hi : i < 2*n) :
        saved z (a+16+8*i) (b+16+8*i) (v (i+2)) = v (i+2+1) := by
      simp only [shift,saved]
      rw [away (k:=a+8*(i+2)) fr (by omega) (by omega),
        away (k:=b+8*(i+2)) fr (by omega) (by omega)]
      exact hv (i+2) (by omega)
    obtain ⟨t,zt,tp,tr,tw,tf⟩ := ih (v:=fun i => v (i+2)) (by omega) zp (zr m2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) next
      (fun j hj => by
        have := mid (j+1) (by omega)
        simp only [show 2*(j+1)+2 = 2*j+2+2 by omega, show a+16*(j+1+1) = a+16+16*(j+1) by omega] at this
        exact this)
      (by simpa [show 2*(n+1) = 2*n+2 by omega, show a+16*(n+1) = a+16+16*n by omega] using fin)
    refine ⟨t,?_,tp,pr.trans tr (fun _ h => h) (fun _ h => h),?_,?_⟩
    · refine Steps.of_eq (sz.trans zt) ?_ ?_ <;>
        rw [show 2*(n+1) = 2*n+2 by omega] <;> split_ifs <;> omega
    · rintro (_|_|i) hi
      · change t.getMem (W d) = v 1 ∧ t.getMem (W q) = v 1
        rw [away tf (by omega) (by omega),away tf (by omega) (by omega)]
        exact ⟨w0,w2⟩
      · change t.getMem (W (d+8)) = v 2 ∧ t.getMem (W (q+8)) = v 2
        rw [away tf (by omega) (by omega),away tf (by omega) (by omega)]
        exact ⟨w1,w3⟩
      · change t.getMem (W (d+8*(i+2))) = _ ∧ t.getMem (W (q+8*(i+2))) = _
        rw [← shift,← shift]
        exact tw i (by omega)
    · intro x hx
      simp at hx
      exact (tf x (by simp;omega)).trans (fr x (by simp;omega))


open DpBoot (segment emit_segment)
def pairCost (w p k : Nat) := if dpDegree w p (k+1) ≤ 442 then 18*pairs w p (k+1)-5 else 18*pairs w p (k+1)

/-- The sources are below both destinations. Commit only the required prefix
of the packed stores and frame the entire remaining packed reservation. -/
theorem build {w p k d : Nat}
    (hc : CodeAt im 0x2b3c loop) (hp : s.pc = 0x2b3c)
    (start : Regs s (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) d (scratch k+3552) 0)
    (h : CellRow s w p k) (pad : Pad s) (zr : Zero s (k+1) (2*pairs w p (k+1)))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+3552 ≤ 0xffcf70) (span : dpSpan w p (k+1) ≤ 2*pairs w p (k+1)) :
    ∃ t, Steps im s (pairCost w p k) (pairCost w p k) t ∧ t.pc = 0x2b84 ∧
      RegsPreserved used s t ∧ CellRow t w p (k+1) ∧ Pad t ∧
      DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,0xffcf70)] s t := by
  let n := pairs w p (k+1)
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  have nn : 1 ≤ n ∧ n ≤ 222 := by unfold n pairs;omega
  obtain ⟨mid,fin⟩ := stop w p k hw lim hk
  change _ ∨ 16*n = 3552 at fin
  have cost : (if runVal w p k (2*n) = 0#64 then 18*n-5 else 18*n) = pairCost w p k := by
    unfold pairCost
    by_cases dg : dpDegree w p (k+1) ≤ 442
    · have z : runVal w p k (2*n) = 0#64 := by
        rw [show 2*n = (2*n-1)+1 by omega]
        change W (count w p (k+1) _) = 0#64
        rw [count_outside hw p (k+1) _ (by unfold n pairs;omega)]
      rw [if_pos z, if_pos dg]
    · have nz : runVal w p k (2*n) ≠ 0#64 := by
        rw [show n = 222 by unfold n pairs;omega]
        change W (count w p (k+1) 443) ≠ 0#64
        exact ne (count_lt64 (by omega) (by omega) p _) (by decide) (Nat.ne_of_gt (count_pos hw p _ _ (by omega)))
      rw [if_neg nz,if_neg dg]
  obtain ⟨t,st,pt,rt,wt,mt⟩ := pair_run hc n nn.1 (v:=runVal w p k) hp start
    (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega) ad
    (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
    (by unfold MEMORY_BYTES;omega) (by unfold scratch;omega)
    (fun i hi => window h pad hw lim hk i (by omega))
    (fun j hj => ⟨(mid j hj).1,by have := (mid j hj).2;omega⟩)
    (fin.imp_right (fun h => by omega))
  rw [cost] at st
  refine ⟨t,st,pt,rt,?_,?_,emit_segment hw (fun i hi => (wt i (lt_of_lt_of_le hi span)).2),?_⟩
  · intro i hi
    by_cases lt : i < 2*n
    · exact (wt i lt).1
    · rw [away mt (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch;omega),zr i (by omega) hi]
      rw [count_outside hw p (k+1) i (by unfold n pairs at lt;omega)]
  · intro j hj i hi hi'
    rw [away mt (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch;omega)]
    exact pad j hj i hi hi'
  · intro q hq
    simp at hq
    exact mt q (by simp;omega)

end ShrincsGolfCandidate.S2769.Machine.Vdp.Row2
