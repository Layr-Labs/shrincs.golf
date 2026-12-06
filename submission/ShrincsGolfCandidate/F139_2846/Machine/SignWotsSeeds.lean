import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedMix
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedExtension
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeeds

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase (callClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def StackValid (p : Word) : Prop :=
  0x1320 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 784 ≤ MEMORY_BYTES

abbrev length (l : Fin 4) := htL l
abbrev pairCount (l : Fin 4) := (length l + 1) / 2
abbrev array (p : Word) : Word := p + 128#64

abbrev frame (p : Word) (l : Fin 4) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + 48),
    (p.toNat + 128, p.toNat + 128 + 24 * length l)]

abbrev savedReg : Fin 6 → Reg := ![.x20, .x19, .x18, .x9, .x8, .x1]

def Saved (s caller : MachineState) (p : Word) : Prop :=
  ∀ i : Fin 6, s.getMem (p + BitVec.ofNat 64 (8 * i.val)) = caller.getReg (savedReg i)

private theorem valid (p : Word) (hp : StackValid p) (i : Fin 6) :
    accessValid (p + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have ⟨_, ha, hh⟩ := hp
  have := i.isLt
  apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega

private theorem outside_stack (p : Word) (l : Fin 4) (hp : StackValid p)
    (a : Word) (ha : a.toNat < 0x1000) :
    ∀ r ∈ frame p l, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  intro r hr
  have hl := hp.1
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> left <;> simp only [Prod.fst] <;> omega

structure Args (s : MachineState) (p : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) : Prop where
  pc : s.pc = sign_pc_wots_seeds
  sp : s.getReg .x2 = p + 48#64
  layer : s.getReg .x10 = BitVec.ofNat 64 l.val
  leaf : s.getReg .x11 = BitVec.ofNat 64 lf
  treeWord : s.getReg .x12 = tree
  len : s.getReg .x13 = BitVec.ofNat 64 (length l)
  ptr : s.getReg .x14 = array p
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

abbrev enterClobbers : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20]

shrincs_block enterBlock := symRun {} sign_block_32fc 0x32fc#64 14
shrincs_block pairSetup := symRun {} sign_block_348c 0x348c#64 16

private theorem enter (s : MachineState) (p : Word) (l : Fin 4) (hp : StackValid p)
    (hpc : s.pc = sign_pc_wots_seeds) (hsp : s.getReg .x2 = p + 48#64) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = sign_pc_wots_seed_pairs ∧
      t.getReg .x1 = 0x3334#64 ∧ t.getReg .x2 = p ∧
      t.getReg .x8 = s.getReg .x14 ∧ t.getReg .x9 = s.getReg .x13 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x11 ∧
      t.getReg .x20 = s.getReg .x10 ∧ Saved t s p ∧ RegsPreserved enterClobbers s t ∧
      MemEqOutside (frame p l) s t := by
  let t := enterBlock.res.toState s
  have ho : enterBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_assoc]
    · exact valid p hp 0
    · exact valid p hp 1
    · exact valid p hp 2
    · exact valid p hp 3
    · exact valid p hp 4
    · exact valid p hp 5
  have hsp' : t.getReg .x2 = p := by
    change s.getReg .x2 + 0xffffffffffffffd0#64 = p
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound enterBlock codeAt_sign_block_32fc s hpc ho,
    rfl, rfl, hsp', rfl, rfl, rfl, rfl, rfl, ?_,
    SymState.regsPreserved (st := enterBlock.res.st) rfl s _, ?_⟩
  · intro j
    fin_cases j <;> simp (config := {decide := true}) [t, Result.toState_getMem, enterBlock.res,
      memEval, Addr.eval, E.eval, savedReg, hsp, BitVec.add_assoc, hAdd]
  · have hh := hp.2.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have h := ha (p.toNat, p.toNat + 48) (by simp)
    rw [he] at h
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, BitVec.add_assoc] at h <;>
      simp only [Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega

theorem leafHeader (l : Fin 4) (lf : Nat) (hlf : lf < 4096) :
    (BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 |||
      ((BitVec.ofNat 64 lf <<< 32) >>> 20)) =
      BitVec.ofNat 64 (l.val * 256 + lf * 4096) := by
  have hl := l.isLt
  have hLayer : BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 =
      BitVec.ofNat 64 (l.val * 256) := by fin_cases l <;> decide
  have hLeaf : ((BitVec.ofNat 64 lf <<< 32) >>> 20) = BitVec.ofNat 64 lf <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [hLayer, hLeaf, bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega)]
  rfl

abbrev pairClobbers : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem pair_setup (s : MachineState) (seed : Node) (l : Fin 4) (lf : Nat)
    (p tree : Word) (hlf : lf < 4096) (hpc : s.pc = sign_pc_wots_seed_pairs)
    (hLayer : s.getReg .x10 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x11 = BitVec.ofNat 64 lf)
    (hTree : s.getReg .x12 = tree) (hLen : s.getReg .x13 = BitVec.ofNat 64 (length l))
    (hPtr : s.getReg .x14 = p) (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = 0x34cc#64 ∧
      SignWotsSeedLoop.Args t seed l lf 0 (length l) tree p ∧
      RegsPreserved pairClobbers s t ∧ t.mem = s.mem := by
  let t := pairSetup.res.toState s
  have ho : pairSetup.res.obligs s := by simp [Result.obligs, pairSetup.res, Oblig.all]
  have hpc' : t.pc = 0x34cc#64 := by
    simp [t, pairSetup.res, E.eval, CmpOp.eval, hLen]
    fin_cases l <;> decide
  have hbase : t.getReg .x7 = w0PrfWotsPair l.val lf 0 := by
    change (BinOp.eval (.w .sll) (s.getReg .x10) 8#64 |||
      ((s.getReg .x11 <<< 32) >>> 20)) + 5#64 = _
    rw [hLayer, hLeaf, leafHeader l lf hlf]
    unfold w0PrfWotsPair
    rw [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ofNat_add,
      Nat.mod_eq_of_lt (by have := l.isLt; omega : l.val < 16), Nat.mod_eq_of_lt hlf]
    congr 1
    omega
  exact ⟨t, symRun_sound pairSetup codeAt_sign_block_348c s hpc ho, hpc',
    ⟨⟨rfl, rfl, hbase, rfl, rfl, hTree, h0, h1⟩, ⟨rfl, rfl, rfl⟩, hPtr, hLen⟩,
    SymState.regsPreserved (st := pairSetup.res.st) rfl s _, rfl⟩

shrincs_block mixSetup := symRun {} sign_block_3390 0x3390#64 6

private theorem mix_setup (s : MachineState) (p : Word) (l : Fin 4)
    (hpc : s.pc = 0x3390#64) (hPtr : s.getReg .x8 = p)
    (hLen : s.getReg .x9 = BitVec.ofNat 64 (length l) <<< 32)
    (hZero : s.getReg .x13 = 0#64) (hReq : s.getReg .x14 = 0x1000#64) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = 0x33a8#64 ∧
      SignWotsSeedMix.MixRegs t p 0 (length l) ∧
      RegsPreserved [.x8, .x10, .x11, .x12, .x15] s t ∧ t.mem = s.mem := by
  let t := mixSetup.res.toState s
  have ho : mixSetup.res.obligs s := by simp [Result.obligs, mixSetup.res, Oblig.all]
  have hLen' : (s.getReg .x9 >>> 32) = BitVec.ofNat 64 (length l) := by
    rw [hLen]
    fin_cases l <;> decide
  have hpc' : t.pc = 0x33a8#64 := by
    simp [t, mixSetup.res, E.eval, CmpOp.eval, BinOp.eval, hLen']
    fin_cases l <;> decide
  refine ⟨t, symRun_sound mixSetup codeAt_sign_block_3390 s hpc ho, hpc',
    ⟨?_, hZero, hLen', rfl, rfl, hReq, rfl⟩,
    SymState.regsPreserved (st := mixSetup.res.st) rfl s _, rfl⟩
  exact congrArg (· + 8#64) hPtr

shrincs_block restoreBlock := symRun {} sign_block_33f0 0x33f0#64 8

private theorem finish (s caller : MachineState) (p : Word) (hp : StackValid p)
    (hpc : s.pc = 0x33f0#64) (hsp : s.getReg .x2 = p) (hs : Saved s caller p) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 48#64 ∧
      (∀ i : Fin 6, t.getReg (savedReg i) = caller.getReg (savedReg i)) ∧
      RegsPreserved enterClobbers s t ∧ t.mem = s.mem := by
  let t := restoreBlock.res.toState s
  have ho : restoreBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [restoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero]
    · simpa only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] using valid p hp 0
    · exact valid p hp 1
    · exact valid p hp 2
    · exact valid p hp 3
    · exact valid p hp 4
    · exact valid p hp 5
  have hret : s.getMem (p + 40#64) = caller.getReg .x1 := hs 5
  refine ⟨t, symRun_sound restoreBlock codeAt_sign_block_33f0 s hpc ho, ?_, ?_, ?_,
    SymState.regsPreserved (st := restoreBlock.res.st) rfl s _, rfl⟩
  · change s.getMem (s.getReg .x2 + 40#64) &&& ~~~1#64 = _
    rw [hsp, hret]
  · exact congrArg (· + 48#64) hsp
  · intro i
    fin_cases i
    · change s.getMem (s.getReg .x2) = _
      rw [hsp]
      have h := hs 0
      rwa [show p + BitVec.ofNat 64 (8 * (0 : Fin 6).val) = p from BitVec.add_zero p] at h
    · change s.getMem (s.getReg .x2 + 8#64) = _
      rw [hsp]
      exact hs 1
    · change s.getMem (s.getReg .x2 + 16#64) = _
      rw [hsp]
      exact hs 2
    · change s.getMem (s.getReg .x2 + 24#64) = _
      rw [hsp]
      exact hs 3
    · change s.getMem (s.getReg .x2 + 32#64) = _
      rw [hsp]
      exact hs 4
    · change s.getMem (s.getReg .x2 + 40#64) = _
      rw [hsp]
      exact hret

private def half {n : Nat} (pairs : Fin n → BitVec 256) (ch : Nat) : BitVec 128 :=
  if h : ch / 2 < n then
    (pairs ⟨ch / 2, h⟩).extractLsb' (128 * (ch % 2)) 128
  else 0#128

private theorem pair_index (l : Fin 4) (i : Fin (length l)) : i.val / 2 < pairCount l := by
  have := i.isLt
  unfold pairCount
  omega

private theorem raw_at {s : MachineState} {p : Word} {l : Fin 4}
    {pairs : Fin (pairCount l) → BitVec 256}
    (h : ∀ i : Fin (pairCount l), SignWotsSeedLoop.PairAt s
      (p + BitVec.ofNat 64 (48 * i.val)) (2 * i.val + 1 < length l) (pairs i)) :
    SignWotsSeedMix.SeedsAt s p 0 (length l) (fun ch => seedNodeC (half pairs ch)) := by
  intro i
  have hi := i.isLt
  have hj := pair_index l i
  let j : Fin (pairCount l) := ⟨i.val / 2, hj⟩
  have hPair := h j
  have hEven (he : i.val % 2 = 0) : 24 * i.val = 48 * j.val := by dsimp [j]; omega
  have hOdd (ho : i.val % 2 ≠ 0) : 24 * i.val = 48 * j.val + 24 := by dsimp [j]; omega
  simp only [Nat.zero_add, half, dif_pos hj]
  by_cases he : i.val % 2 = 0
  · rw [hEven he, he]
    exact hPair.1
  · have ho : i.val % 2 = 1 := by omega
    rw [hOdd he, ho, ← bv_ofNat_add, ← BitVec.add_assoc]
    exact hPair.2 (by dsimp [j]; omega)

private theorem half_ext {l : Fin 4} (pairs : Fin (pairCount l) → BitVec 256)
    (ext : BitVec 256) (i : Fin (length l)) :
    seedNodeCExt (half pairs i.val) (seedExt10 ext i.val) =
      seedNodeCFromPairExt (pairs ⟨i.val / 2, pair_index l i⟩) ext i.val := by
  have hj := pair_index l i
  simp only [half, dif_pos hj, seedNodeCFromPairExt]
  by_cases h : i.val % 2 = 0
  · simp [h]
  · have h' : i.val % 2 = 1 := by omega
    simp [h']

private theorem frame_subset {s t : MachineState} {rs : List (Nat × Nat)}
    (p : Word) (l : Fin 4) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1040) ∨ (0x1180 ≤ r.1 ∧ r.2 ≤ 0x11a0) ∨
      (p.toNat + 128 ≤ r.1 ∧ r.2 ≤ p.toNat + 128 + 24 * length l)) :
    MemEqOutside (frame p l) s t := by
  apply hm.mono
  intro a ha r hir
  rcases hr r hir with h | h | h
  · have hh := ha (0x1000, 0x1040) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (0x1180, 0x11a0) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (p.toNat + 128, p.toNat + 128 + 24 * length l) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega

abbrev steps (l : Fin 4) := 68 + 49 * pairCount l + 18 * length l
abbrev cycles (l : Fin 4) := 197 + 184 * pairCount l + 30 * length l

structure Post (s t : MachineState) (p : Word) (l : Fin 4)
    (nodes : Fin (length l) → NodeC) (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  regs : RegsPreserved callClobbers s t
  mem : MemEqOutside (frame p l) s t
  slots : ∀ i : Fin (length l), SlotAt t (array p + BitVec.ofNat 64 (24 * i.val)) (nodes i)
  time : c.cycles ≤ cycles l
  blocks : c.blocks = pairCount l + 1
  calls : c.calls = pairCount l + 1

/-- Fill the seed array with paired PRFs followed by the shared ten-bit extension. -/
theorem run (s : MachineState) (p : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) (hp : StackValid p) (hlf : lf < 4096) (h : Args s p seed l lf tree) :
    SimRun signImage s (WotsSeedIdeal.seeds seed l lf tree) (steps l)
      (fun t nodes c => Post s t p l nodes c) := by
  let arr := array p
  have hlen : length l ≤ 23 := htL_le_23 l
  have hlen' : 0 < length l := by fin_cases l <;> decide
  have hPairCount : pairCount l = (length l + 1) / 2 := rfl
  have hc : pairCount l ≤ 12 := by omega
  have ⟨hlo, hal, hhi⟩ := hp
  have harr : arr.toNat = p.toNat + 128 := address_toNat p 128 (by omega)
  obtain ⟨u, hsu, huPc, huRa, huSp, huArray, huLen, huTree, huLeaf, huLayer,
    huSave, huReg, huMem⟩ := enter s p l hp h.pc h.sp
  obtain ⟨v, huv, hvPc, hvArgs, hvReg, hvMem⟩ :=
    pair_setup u seed l lf arr tree hlf huPc
      ((huReg .x10 (by decide)).trans h.layer) ((huReg .x11 (by decide)).trans h.leaf)
      ((huReg .x12 (by decide)).trans h.treeWord) ((huReg .x13 (by decide)).trans h.len)
      ((huReg .x14 (by decide)).trans h.ptr)
      ((huMem _ (outside_stack p l hp _ (by decide))).trans h.seed0)
      ((huMem _ (outside_stack p l hp _ (by decide))).trans h.seed1)
  have hpair := SignWotsSeedLoop.loop seed l lf (length l) tree arr (pairCount l) 0 v
    (by omega) (by omega) (by simpa only [Nat.mul_zero, BitVec.add_zero, harr] using
      (show 0x1320 ≤ p.toNat + 128 by omega))
    (by simpa only [Nat.mul_zero, BitVec.add_zero, harr] using (show (p.toNat + 128) % 8 = 0 by omega))
    (by simpa only [Nat.mul_zero, BitVec.add_zero, harr] using
      (show p.toNat + 128 + 48 * pairCount l ≤ MEMORY_BYTES by omega))
    (by
      have hc' : pairCount l ≠ 0 := by omega
      rw [if_neg hc']
      exact hvPc) hvArgs
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add] at hpair
  let extended (pairs : Fin (pairCount l) → BitVec 256) :=
    (fun ext => fun i : Fin (length l) =>
      seedNodeCFromPairExt (pairs ⟨i.val / 2, pair_index l i⟩) ext i.val) <$>
        qQuery (reqPrfWotsExt l.val lf tree seed)
  have hRun := hpair.bind_accumulate (ideal₂ := extended) (m₂ := 38 + 18 * length l)
    (P := fun t nodes c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved callClobbers s t ∧
      MemEqOutside (frame p l) s t ∧
      (∀ i : Fin (length l), SlotAt t (arr + BitVec.ofNat 64 (24 * i.val)) (nodes i)) ∧
      c.cycles ≤ cycles l - 30 ∧ c.blocks = pairCount l + 1 ∧ c.calls = pairCount l + 1) (by
    rintro w pairs cost ⟨hwPc, hwPairs, hwReg, hwMem, hwCycles, hwBlocks, hwCalls⟩ _
    have hRet := Steps.of_ret codeAt_sign_block_3590 0 rfl w (by simpa using hwPc)
    let w' := w.setPC (w.getReg .x1 &&& ~~~1#64)
    have hwRa := (hwReg .x1 (by decide)).trans ((hvReg .x1 (by decide)).trans huRa)
    have hwPc' : w'.pc = 0x3334#64 := by
      change w.getReg .x1 &&& ~~~1#64 = _
      rw [hwRa]
      rfl
    have hwMem' := frame_subset p l hwMem (by
      intro r hr
      simp only [SignWotsSeedLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [harr] <;> omega)
    have keep (a : Word) (ha : a.toNat < 0x1000) : w'.getMem a = s.getMem a := by
      have hOut := outside_stack p l hp a ha
      rw [MachineState.getMem, show w'.mem = w.mem from rfl, ← MachineState.getMem,
        hwMem' a hOut, MachineState.getMem, hvMem, ← MachineState.getMem, huMem a hOut]
    have hExt := SignWotsSeedExtension.hash_extension w' seed l lf tree (BitVec.ofNat 64 (length l))
      hlf hwPc'
      ((hwReg .x20 (by decide)).trans ((hvReg .x20 (by decide)).trans (huLayer.trans h.layer)))
      ((hwReg .x19 (by decide)).trans ((hvReg .x19 (by decide)).trans (huLeaf.trans h.leaf)))
      ((hwReg .x18 (by decide)).trans ((hvReg .x18 (by decide)).trans (huTree.trans h.treeWord)))
      ((hwReg .x9 (by decide)).trans ((hvReg .x9 (by decide)).trans (huLen.trans h.len)))
      ((keep _ (by decide)).trans h.seed0) ((keep _ (by decide)).trans h.seed1)
    have hDone := hExt.then_steps_var (M := 14 + 18 * length l)
      (Q := fun t ext d => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved callClobbers s t ∧
        MemEqOutside (frame p l) s t ∧
        (∀ i : Fin (length l), SlotAt t (arr + BitVec.ofNat 64 (24 * i.val))
          (seedNodeCFromPairExt (pairs ⟨i.val / 2, pair_index l i⟩) ext i.val)) ∧
        d.cycles = 166 + 30 * length l ∧ d.blocks = 1 ∧ d.calls = 1) (by
      rintro x ext d ⟨hxPc, hxAns, hxLen, hxZero, hxPtr, hxReg, hxMem, rfl⟩ _
      have hxArray := (hxReg .x8 (by decide)).trans ((hwReg .x8 (by decide)).trans
        ((hvReg .x8 (by decide)).trans (huArray.trans h.ptr)))
      obtain ⟨y, hxy, hyPc, hyArgs, hyReg, hyMem⟩ := mix_setup x arr l hxPc hxArray hxLen hxZero hxPtr
      have hyAns : AnswerAt y ext := by simpa only [AnswerAt, MachineState.getMem, hyMem] using hxAns
      have hyRaw : SignWotsSeedMix.SeedsAt y arr 0 (length l) (fun i => seedNodeC (half pairs i)) := by
        intro i
        have hRaw := raw_at hwPairs i
        apply slotAt_of_mem _ hRaw
        intro k
        have hi := i.isLt
        have hk := k.isLt
        rw [MachineState.getMem, hyMem, ← MachineState.getMem]
        apply hxMem
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [BitVec.add_assoc, bv_ofNat_add, address_toNat _ _ (by omega), harr]
        rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
      obtain ⟨z, hyz, hzPc, hzSeeds, hzReg, hzMem⟩ :=
        SignWotsSeedMix.loop y arr 0 (length l) (half pairs) ext (by omega)
          (by rw [harr]; omega) (by rw [harr]; omega) (by rw [harr]; omega)
          (by simp [Nat.ne_of_gt hlen', hyPc]) hyArgs hyAns hyRaw
      have hzSp : z.getReg .x2 = p :=
        (hzReg .x2 (by decide)).trans ((hyReg .x2 (by decide)).trans ((hxReg .x2 (by decide)).trans
          ((hwReg .x2 (by decide)).trans ((hvReg .x2 (by decide)).trans huSp))))
      have hzSave : Saved z s p := by
        intro i
        have hi := i.isLt
        have hAddr : (p + BitVec.ofNat 64 (8 * i.val)).toNat = p.toNat + 8 * i.val :=
          address_toNat p _ (by omega)
        rw [hzMem _ ?_, MachineState.getMem, hyMem, ← MachineState.getMem, hxMem _ ?_,
          show w'.getMem (p + BitVec.ofNat 64 (8 * i.val)) = w.getMem _ from rfl, hwMem _ ?_,
          MachineState.getMem, hvMem, ← MachineState.getMem]
        · exact huSave i
        · intro r hr
          simp only [SignWotsSeedLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; rw [hAddr]; simp only [Prod.snd]; omega
          · right; rw [hAddr]; simp only [Prod.snd]; omega
          · left; rw [hAddr]; change _ < arr.toNat; omega
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> right <;> rw [hAddr] <;> simp only [Prod.snd] <;> omega
        · intro r hr
          rcases List.mem_singleton.mp hr with rfl
          left
          rw [hAddr]
          change _ < arr.toNat
          omega
      obtain ⟨t, hzt, htPc, htSp, htSave, htReg, htMem⟩ := finish z s p hp hzPc hzSp hzSave
      refine ⟨14 + 18 * length l, 14 + 30 * length l, t, le_rfl,
        (hxy.trans (hyz.trans hzt)).of_eq (by omega) (by omega), htPc, ?_, ?_, ?_, by
          simp [ExecCost.add]; omega, rfl, rfl⟩
      · intro r hr
        by_cases hr' : r ∈ enterClobbers
        · simp only [enterClobbers, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hr (by decide))
          · exact htSp.trans h.sp.symm
          · exact htSave 4
          · exact htSave 3
          · exact htSave 2
          · exact htSave 1
          · exact htSave 0
        · rw [htReg r hr', hzReg r, hyReg r, hxReg r, show w'.getReg r = w.getReg r from rfl,
            hwReg r, hvReg r, huReg r hr'] <;> simp at hr hr' ⊢ <;> tauto
      · have hxMem' := frame_subset p l hxMem (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp)
        have hzMem' := frame_subset p l hzMem (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          simp only [Prod.fst, Prod.snd, harr]
          exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        intro a ha
        rw [MachineState.getMem, htMem, ← MachineState.getMem, hzMem' a ha,
          MachineState.getMem, hyMem, ← MachineState.getMem, hxMem' a ha,
          show w'.getMem a = w.getMem a from rfl, hwMem' a ha,
          MachineState.getMem, hvMem, ← MachineState.getMem, huMem a ha]
      · intro i
        rw [← half_ext pairs ext i]
        simpa only [SlotAt, MachineState.getMem, htMem, Nat.zero_add] using hzSeeds i)
    refine ((SimRun.steps_then hRet hDone).map _).conseq (by omega) ?_
    rintro t nodes c ⟨ext, ⟨d, ⟨htPc, htReg, htMem, htNodes, htCycles, htBlocks, htCalls⟩, _, rfl⟩, rfl⟩ _
    refine ⟨htPc, htReg, htMem, htNodes, ?_, ?_, ?_⟩
    · change cost.cycles + (1 + d.cycles) ≤ cycles l - 30
      unfold cycles
      omega
    · change cost.blocks + (0 + d.blocks) = _
      omega
    · change cost.calls + (0 + d.calls) = _
      omega)
  have hIdeal : WotsSeedIdeal.seeds seed l lf tree =
    (WotsSeedIdeal.pairs seed l lf tree (pairCount l) 0 >>= extended) := by
    simp only [WotsSeedIdeal.seeds, extended, map_eq_bind_pure_comp, Function.comp_def]
  rw [hIdeal]
  refine (SimRun.steps_then (hsu.trans huv) hRun).conseq (by unfold steps; omega) ?_
  rintro t nodes c ⟨d, ⟨htPc, htReg, htMem, htNodes, htCycles, htBlocks, htCalls⟩, _, rfl⟩ _
  refine ⟨htPc, htReg, htMem, htNodes, ?_, by simpa [ExecCost.add] using htBlocks,
    by simpa [ExecCost.add] using htCalls⟩
  change 30 + d.cycles ≤ cycles l
  unfold cycles at *
  omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeeds
