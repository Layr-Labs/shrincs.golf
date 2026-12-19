-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Adapt the bounded verifier rows from sharpbound PR 1010 to the PR 1008 rank generator and PR 998 fold generator.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the bulk copy moved up by 56 words (0x33a4, its loop at 0x33b0, its exit at 0x33e0); the jump back to the copy entry follows.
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
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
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
shrincs_block headBlock := symRun {} headCode 0x3290#64 4

def bodyCode : List (BitVec 32) := [0x00043283#32, 0x00843303#32, 0x01043383#32, 0x01843803#32,
  0x0054b023#32, 0x0064b423#32, 0x0074b823#32, 0x0104bc23#32,
  0x02040413#32, 0x02048493#32, 0xffc50513#32, 0xfd157ae3#32]
shrincs_block bodyBlock := symRun {} bodyCode 0x329c#64 13

def finishCode : List (BitVec 32) := [0xcedff06f#32]
shrincs_block finishBlock := symRun {} finishCode 0x32cc#64 2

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
    (hc : CodeAt im 0x329c bodyCode) (hp : s.pc = 0x329c) (h : Copy s a d (n+4))
    (five : s.getReg .x17 = 5#64)
    (aa : a%8=0) (ad : d%8=0) (na : a+32 ≤ MEMORY_BYTES)
    (nd : d+32 ≤ MEMORY_BYTES) (hn : n < 2^64) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = (if n < 5 then 0x32cc else 0x329c) ∧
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
theorem loop (hc : CodeAt im 0x329c bodyCode) (hf : CodeAt im 0x32cc finishCode)
    (hs : CodeAt im 0x2fb8 moveCode) (m r : Nat) (hr : 0 < r) (hr' : r ≤ 4)
    {s : MachineState} {a d : Nat}
    (hp : s.pc = if m=0 then 0x32cc else 0x329c)
    (h : Copy s a d (4*m+r)) (five : s.getReg .x17 = 5#64)
    (aa : a%8=0) (ad : d%8=0) (na : a+8*(4*m+r) ≤ MEMORY_BYTES)
    (nd : d+8*(4*m+r) ≤ MEMORY_BYTES) (sep : Apart a d (4*m+r)) :
    ∃ t, Steps im s (12*m+1+6*r) (12*m+1+6*r) t ∧ t.pc = 0x2fd0 ∧
      RegsPreserved used s t ∧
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
    have entry : u.pc = 0x2fb8 := by rfl
    obtain ⟨t,ut,tp,tr,td,tw,tf⟩ := move_run hs r (s:=u) (a:=a) (d:=d)
      (by rw [if_neg (by omega : r≠0)]; exact entry)
      ⟨h.src,h.dst,h.rem⟩ aa ad na nd sep
    have ur : RegsPreserved used s u := SymState.regsPreserved rfl s _
    have tr' : RegsPreserved used u t := fun reg hreg => tr reg (by
      simp only [used, moveUsed, List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢; tauto)
    exact ⟨t,jump.trans ut,tp,ur.trans tr' (fun _ h => h) (fun _ h => h),td,tw,tf⟩
  | succ m ih =>
    rw [if_neg (Nat.succ_ne_zero m)] at hp
    have add : 4*(m+1)+r = 4*m+r+4 := by omega
    rw [add] at h
    obtain ⟨z,sz,zp,zr,z5,pr,w0,w1,w2,w3,fr⟩ :=
      bulk_step hc hp h five aa ad (by omega) (by omega) (by unfold MEMORY_BYTES at na; omega)
    simp only [show 4*m+r < 5 ↔ m=0 by omega] at zp
    obtain ⟨t,zt,tp,tr,td,tw,tf⟩ := ih zp zr z5 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [show d+32+8*(4*m+r) = d+8*(4*(m+1)+r) by omega] at td
    rw [show 12*(m+1)+1+6*r=12+(12*m+1+6*r) by omega]
    refine ⟨t,sz.trans zt,tp,pr.trans tr (fun _ h => h) (fun _ h => h),td,?_,?_⟩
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

theorem copy_run (hc : CodeAt im 0x3290 code) (hs : CodeAt im 0x2fb8 moveCode)
    (n : Nat) {s : MachineState} {a d : Nat}
    (hp : s.pc = 0x3290) (ha : s.getReg .x11 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (aa : a%8=0) (ad : d%8=0)
    (na : a+8*n ≤ MEMORY_BYTES) (nd : d+8*n ≤ MEMORY_BYTES) (sep : Apart a d n) :
    ∃ t, Steps im s (3+(12*((n-1)/4)+1+6*((n-1)%4+1))) (3+(12*((n-1)/4)+1+6*((n-1)%4+1))) t ∧
      t.pc = 0x2fd0 ∧ RegsPreserved used s t ∧
      t.getReg .x9 = W (d+8*n) ∧
      (∀ i < n, t.getMem (W (d+8*i)) = s.getMem (W (a+8*i))) ∧
      MemEqOutside [(d,d+8*n)] s t := by
  have hh : CodeAt im 0x3290 headCode := CodeAt.sub hc 0 3 (by decide)
  have hb : CodeAt im 0x329c bodyCode := CodeAt.sub hc 3 12 (by decide)
  have hf : CodeAt im 0x32cc finishCode := CodeAt.sub hc 15 1 (by decide)
  let u := headBlock.res.toState s
  have su := symRun_sound headBlock hh s hp trivial
  have up : u.pc = if (n-1)/4=0 then 0x32cc else 0x329c := by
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
  obtain ⟨t,ut,tp,tr,td,tw,tm⟩ :=
    loop hb hf hs ((n-1)/4) ((n-1)%4+1) (by omega) (by omega)
      up row rfl aa ad (by rwa [eq]) (by rwa [eq]) (by rwa [eq])
  rw [eq] at td tw tm
  have ur : RegsPreserved used s u := SymState.regsPreserved rfl s _
  exact ⟨t,su.trans ut,tp,ur.trans tr (fun _ h => h) (fun _ h => h),td,tw,tm⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp.Bulk
