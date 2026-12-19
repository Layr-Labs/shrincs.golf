-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3338
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21f0 behind `j 0x21f0`; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3338
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fd4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): the bulk copy is at 0x3338
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x3338.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the bulk copy is at 0x33d8.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x33f0.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3408; its exit jump is re-encoded.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the bulk copy is at 0x3414; its exit jump is re-encoded.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the bulk copy moved up by 2 words (0x3438, loop 0x3444, exit 0x3474); the jump back follows; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the bulk copy moved up by 10 words (0x3430, loop 0x343c, exit 0x346c); the jump back follows; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the bulk copy moved up by 16 words (0x3408, loop 0x3414, exit 0x3444); the jump back follows; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the bulk copy moved up by 9 words (0x3338, its loop at 0x3344, its exit at 0x3374); the jump back follows; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the bulk copy moved up by 56 words (0x3344, its loop at 0x33b0, its exit at 0x33e0); the jump back to the copy entry follows.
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
-- Modified 2026-12-16 by PiHiker. Four aligned word copies per iteration.
import ShrincsGolfCandidate.Match.Machine.VdpMoves

namespace ShrincsGolfCandidate.S2769.Machine.Vdp.Bulk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def headCode : List (BitVec 32) := [0x00058413#32, 0x00500893#32, 0x03156a63#32]
shrincs_block headBlock := symRun {} headCode 0x3338#64 4

def bodyCode : List (BitVec 32) := [0x00043283#32, 0x00843303#32, 0x01043383#32, 0x01843803#32,
  0x0054b023#32, 0x0064b423#32, 0x0074b823#32, 0x0104bc23#32,
  0x02040413#32, 0x02048493#32, 0xffc50513#32, 0xfd157ae3#32]
shrincs_block bodyBlock := symRun {} bodyCode 0x3344#64 13

def finishCode : List (BitVec 32) := [0xd49ff06f#32]
shrincs_block finishBlock := symRun {} finishCode 0x3374#64 2

def code := headCode ++ bodyCode ++ finishCode

def cost (n : Nat) := 6 + 12*((n-1)/4) + 6*((n-1)%4+1)

variable {im : Image}

def used : List Reg := [.x5,.x6,.x7,.x8,.x9,.x10,.x16,.x17]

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

private theorem small {n : Nat} (h : n < 2^64) : (W n).toNat < (5#64).toNat ↔ n < 5 := by
  rw [W,bv_ofNat_toNat_of_lt h]
  rfl

theorem bulk_step {s : MachineState} {a d n : Nat}
    (hc : CodeAt im 0x3344 bodyCode) (hp : s.pc = 0x3344) (h : Copy s a d (n+4))
    (five : s.getReg .x17 = 5#64)
    (aa : a%8=0) (ad : d%8=0) (na : a+32 ≤ MEMORY_BYTES)
    (nd : d+32 ≤ MEMORY_BYTES) (hn : n < 2^64) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = (if n < 5 then 0x3374 else 0x3344) ∧
      Copy t (a+32) (d+32) n ∧ t.getReg .x17 = 5#64 ∧ RegsPreserved used s t ∧
      t.getMem (W d) = s.getMem (W a) ∧
      t.getMem (W (d+8)) = s.getMem (W (a+8)) ∧
      t.getMem (W (d+16)) = s.getMem (W (a+16)) ∧
      t.getMem (W (d+24)) = s.getMem (W (a+24)) ∧
      MemEqOutside [(d,d+32)] s t := by
  have run := symRun_sound bodyBlock hc s hp (by
    simp only [Result.obligs,bodyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.src,h.dst,W]
    repeat' first | apply And.intro | apply safeWord <;> first | assumption | decide | omega)
  let t := bodyBlock.res.toState s
  have decr : s.getReg .x10 + 0xfffffffffffffffc#64 = W n := by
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
  refine ⟨t,run,?_,?_,five,SymState.regsPreserved (st:=bodyBlock.res.st) rfl s _,?_,?_,?_,?_,?_⟩
  · simp only [t,Result.toState_pc,bodyBlock.res,E.eval,BinOp.eval,CmpOp.eval,BitVec.ult,decr,five,small hn]
    by_cases hlt : n < 5 <;> simp only [hlt,if_true,if_false,decide_true,decide_false] <;> rfl
  · refine ⟨?_,?_,decr⟩
    · change s.getReg .x8 + 32#64 = _
      rw [h.src,plus32]
    · change s.getReg .x9 + 32#64 = _
      rw [h.dst,plus32]
  all_goals try
    rw [show t = bodyBlock.res.toState s from rfl,Result.toState_getMem]
    simp only [bodyBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,h.dst,h.src,
      BitVec.add_zero,plus8,plus16,plus24,n01,n02,n03,n12,n13,n23,if_false,if_true]
  apply region s _ .x9 h.dst (len:=32) nd
  intro kv hk
  simp only [bodyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨24,by decide,rfl⟩
  · exact ⟨16,by decide,rfl⟩
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨0,by decide,rfl⟩

/-- Copy groups of four and pass the final one to four words to the scalar loop. -/
theorem loop (hc : CodeAt im 0x3344 bodyCode) (hf : CodeAt im 0x3374 finishCode)
    (hs : CodeAt im 0x30bc moveCode) (m r : Nat) (hr : 0 < r) (hr' : r ≤ 4)
    {s : MachineState} {a d : Nat}
    (hp : s.pc = if m=0 then 0x3374 else 0x3344)
    (h : Copy s a d (4*m+r)) (five : s.getReg .x17 = 5#64)
    (aa : a%8=0) (ad : d%8=0) (na : a+8*(4*m+r) ≤ MEMORY_BYTES)
    (nd : d+8*(4*m+r) ≤ MEMORY_BYTES) (sep : Apart a d (4*m+r)) :
    ∃ t, Steps im s (12*m+1+6*r) (12*m+1+6*r) t ∧ t.pc = 0x30d4 ∧ RegsPreserved used s t ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*(4*m+r)) ∧
      (∀ i < 4*m+r, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*(4*m+r))] s t := by
  unfold Apart at sep
  induction m generalizing s a d with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add] at h na nd sep ⊢
    rw [if_pos rfl] at hp
    have jump := symRun_sound finishBlock hf s hp trivial
    let u := finishBlock.res.toState s
    have entry : u.pc = 0x30bc := by rfl
    obtain ⟨t,ut,tp,tr,td,tw,tf⟩ := move_run hs r (s:=u) (a:=a) (d:=d)
      (by rw [if_neg (by omega : r≠0)]; exact entry)
      ⟨h.src,h.dst,h.rem⟩ aa ad na nd sep
    have f0 : RegsPreserved used s u := SymState.regsPreserved rfl s _
    exact ⟨t,jump.trans ut,tp,f0.trans tr (fun _ h => h) (by decide),tr .x1 (by decide),
      tr .x11 (by decide),td,tw,tf⟩
  | succ m ih =>
    rw [if_neg (Nat.succ_ne_zero m)] at hp
    have add : 4*(m+1)+r = 4*m+r+4 := by omega
    rw [add] at h
    obtain ⟨z,sz,zp,zr,z5,pr,w0,w1,w2,w3,fr⟩ :=
      bulk_step hc hp h five aa ad (by omega) (by omega) (by unfold MEMORY_BYTES at na; omega)
    simp only [show 4*m+r < 5 ↔ m=0 by omega] at zp
    obtain ⟨t,zt,tp,trr,tr1,tr11,td,tw,tf⟩ := ih zp zr z5 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [show d+32+8*(4*m+r) = d+8*(4*(m+1)+r) by omega] at td
    rw [show 12*(m+1)+1+6*r=12+(12*m+1+6*r) by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans trr (fun _ h => h) (fun _ h => h),tr1.trans (pr .x1 (by decide)),tr11.trans (pr .x11 (by decide)),td,?_,?_⟩
    · intro i hi
      by_cases h4 : i < 4
      · rw [read_away tf (by omega) (.inl (by omega))]
        interval_cases i
        · exact w0
        · exact w1
        · exact w2
        · exact w3
      · have shift (x : Nat) : x+8*i=x+32+8*(i-4) := by omega
        rw [shift d,shift a]
        exact (tw (i-4) (by omega)).trans (read_away fr (by omega) (by omega))
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (tf q (by simp; omega)).trans (fr q (by simp; omega))

theorem copy_run (hc : CodeAt im 0x3338 code) (hs : CodeAt im 0x30bc moveCode)
    (n : Nat) {s : MachineState} {a d : Nat}
    (hp : s.pc = 0x3338) (ha : s.getReg .x11 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES) (sep : Apart a d n) :
    ∃ t, Steps im s (3+(12*((n-1)/4)+1+6*((n-1)%4+1))) (3+(12*((n-1)/4)+1+6*((n-1)%4+1))) t ∧
      t.pc = 0x30d4 ∧ RegsPreserved used s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  have hh : CodeAt im 0x3338 headCode := CodeAt.sub hc 0 3 (by decide)
  have hb : CodeAt im 0x3344 bodyCode := CodeAt.sub hc 3 12 (by decide)
  have hf : CodeAt im 0x3374 finishCode := CodeAt.sub hc 15 1 (by decide)
  let u := headBlock.res.toState s
  have su := symRun_sound headBlock hh s hp trivial
  have up : u.pc = if (n-1)/4=0 then 0x3374 else 0x3344 := by
    have range : n < 2^64 := by unfold MEMORY_BYTES at na; omega
    simp only [u,Result.toState_pc,headBlock.res,E.eval,BinOp.eval,CmpOp.eval,BitVec.ult,hn,small range]
    by_cases hlt : n < 5
    · rw [if_pos (show (n-1)/4=0 by omega)]
      simp only [hlt,decide_true,if_true] <;> rfl
    · rw [if_neg (show ¬(n-1)/4=0 by omega)]
      simp only [hlt,decide_false,Bool.false_eq_true,if_false] <;> rfl
  have eq : 4*((n-1)/4)+((n-1)%4+1)=n := by omega
  have row : Copy u a d (4*((n-1)/4)+((n-1)%4+1)) := by
    rw [eq]; exact ⟨ha,hd,hn⟩
  obtain ⟨t,ut,tp,trr,tr1,tr11,td,tw,tm⟩ :=
    loop hb hf hs ((n-1)/4) ((n-1)%4+1) (by omega) (by omega)
      up row rfl aa ad (by rwa [eq]) (by rwa [eq]) (by rwa [eq])
  rw [eq] at td tw tm
  have hpr : RegsPreserved used s u := SymState.regsPreserved rfl s _
  exact ⟨t,su.trans ut,tp,hpr.trans trr (fun _ h => h) (fun _ h => h),tr1,tr11,td,tw,tm⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp.Bulk
