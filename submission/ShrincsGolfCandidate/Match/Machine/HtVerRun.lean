-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, CL-c: exact per-role chain budgets in the merged chain loop, proof only; ours): covCyc/lySteps/lyCycs -120 per layer
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): covCyc/lySteps/lyCycs -40 even, -42 odd
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): the coverage test ends at fold word 41 for both parities; leaf bound +7 per layer.
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): cost constants (merge +6 per round, packed root +7)
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-16. Share verifier preparation and initialize the chain and pair cursors.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.HtVerHead
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerTail


namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 16) (pcv 0) 60
shrincs_block b238 := symRun { noAlias := true } (sl 217 2) (pcv 217) 60
shrincs_block b240 := symRun { noAlias := true } (sl 219 1) (pcv 219) 60
shrincs_block b241 := symRun { noAlias := true } (sl 220 3) (pcv 220) 60

abbrev lfClob : List Reg := .x3 :: callerClob ++ [.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]


def setupLen (_l : Fin 4) := 54
def firstChain (_l : Fin 4) := foldPC 51

structure Prepared (l : Fin 4) (tree lf : Nat) (s : MachineState) : Prop where
  pc : s.pc = firstChain l
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x14 : s.getReg .x14 = 0#64
  x15 : s.getReg .x15 = 0x3600#64
  x22 : s.getReg .x22 = 0x3600#64
  x24 : s.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000#64
  x27 : s.getReg .x27 = 135#64
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairTree : ∀ i < (row91 l).m + 3, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  pad : ∀ i, (row91 l).pad i → s.getMem (BitVec.ofNat 64 (pairA i + 56)) = 0#64 ∧
    s.getMem (BitVec.ofNat 64 (pairA i + 64)) = 0#64

private def prepSlice (i n : Nat) := (foldWords.drop i).take n

shrincs_block prepHead1 := symRun {} (prepSlice 33 8) (foldPC 33) 8
private def hzeroCode : List (BitVec 32) := [
  0x00001537#32, 0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00018067#32]
shrincs_block hzeroBlk := symRun {} (hzeroCode.take 8) 0x1218#64 8
shrincs_block hzeroRet := symRun {} (hzeroCode.drop 8) (0x1218#64 + 32#64) 1
shrincs_block prepHead2 := symRun {} (prepSlice 41 4) (foldPC 41) 4
shrincs_block treeStep := symRun {} (prepSlice 45 3) (foldPC 45) 3
shrincs_block prepTail := symRun {} (prepSlice 48 3) (foldPC 48) 3

abbrev prepRegs : List Reg := [.x3,.x5,.x6,.x10,.x11,.x12,.x14,.x15,.x22,.x24,.x25,.x26,.x27]

private theorem pairW_ne {i j : Nat} (hi : i ≤ 9) (hj : j ≤ 9) (h : i ≠ j) :
    BitVec.ofNat 64 (pairA i + 16) ≠ BitVec.ofNat 64 (pairA j + 16) :=
  ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)

private theorem bv_down (F n m k : Nat) (h : n + m = 2 ^ 64 + k) :
    (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

private theorem tree_step {s : MachineState} {k : Nat} (hk : k ≤ 9) (hp : s.pc = foldPC 45)
    (h22 : s.getReg .x22 = 0x3600#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (pairA (k+1))) :
    Steps verifyImage s 3 3 (treeStep.res.toState s) ∧
      (treeStep.res.toState s).getReg .x15 = BitVec.ofNat 64 (pairA k) ∧
      (treeStep.res.toState s).pc = (if k = 0 then foldPC 48 else foldPC 45) ∧
      RegsPreserved [.x15] s (treeStep.res.toState s) ∧
      (treeStep.res.toState s).getMem (BitVec.ofNat 64 (pairA k + 16)) = s.getReg .x18 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (pairA k + 16) → (treeStep.res.toState s).getMem a = s.getMem a) := by
  have a15 : s.getReg .x15 + 18446744073709551544#64 = BitVec.ofNat 64 (pairA k) := by
    rw [h15, show pairA (k+1) = pairA k + 72 by unfold pairA; omega]
    exact bv_down (pairA k) 72 18446744073709551544 0 (by norm_num)
  have aS : s.getReg .x15 + 18446744073709551560#64 = BitVec.ofNat 64 (pairA k + 16) := by
    rw [h15, show pairA (k+1) = (pairA k + 16) + 56 by unfold pairA; omega]
    exact bv_down (pairA k + 16) 56 18446744073709551560 0 (by norm_num)
  refine ⟨symRun_sound treeStep (CodeAt.sub codeAt_fold 45 3 (by rw [foldWords_length]; decide)) s hp (by
      simp only [Result.obligs, treeStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, aS]
      exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega)), ?_, ?_,
    SymState.regsPreserved rfl s _, ?_, ?_⟩
  · change s.getReg .x15 + 18446744073709551544#64 = _
    exact a15
  · simp only [Result.toState, SymState.toState_pc, treeStep.res, E.eval, BinOp.eval, CmpOp.eval, a15, h22]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_neg (by decide)]
      rfl
    · have ne : BitVec.ofNat 64 (pairA k) ≠ 0x3600#64 :=
        ofNat_ne (b := 0x3600) (by unfold pairA; omega) (by decide) (by unfold pairA; omega)
      rw [if_neg hk0, if_pos (by simp [bne_iff_ne, ne])]
      rfl
  · simp only [Result.toState, SymState.toState_getMem, treeStep.res, memEval, Addr.eval, E.eval, aS, if_true]
  · intro a ha
    simp only [Result.toState, SymState.toState_getMem, treeStep.res, memEval, Addr.eval, E.eval, aS, if_neg ha]

private theorem tree_loop : ∀ k, k ≤ 9 → ∀ {s : MachineState}, s.pc = foldPC 45 → s.getReg .x22 = 0x3600#64 →
    s.getReg .x15 = BitVec.ofNat 64 (pairA (k+1)) →
    ∃ t, Steps verifyImage s (3*(k+1)) (3*(k+1)) t ∧ t.pc = foldPC 48 ∧ t.getReg .x15 = 0x3600#64 ∧
      RegsPreserved [.x15] s t ∧
      (∀ i ≤ k, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = s.getReg .x18) ∧
      (∀ a, (∀ i ≤ k, a ≠ BitVec.ofNat 64 (pairA i + 16)) → t.getMem a = s.getMem a)
  | 0, _, s, hp, h22, h15 => by
    obtain ⟨st, t15, tp, tr, tm, tf⟩ := tree_step (k := 0) (by decide) hp h22 h15
    refine ⟨_, st, by rw [tp, if_pos rfl], t15, tr, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact tm
    · intro a ha
      exact tf a (ha 0 le_rfl)
  | k+1, hk, s, hp, h22, h15 => by
    obtain ⟨st, t15, tp, tr, tm, tf⟩ := tree_step (k := k+1) (by omega) hp h22 h15
    rw [if_neg (by omega)] at tp
    obtain ⟨u, su, up, u15, ur, um, uo⟩ := tree_loop k (by omega) tp ((tr _ (by decide)).trans h22) t15
    have t18 : (treeStep.res.toState s).getReg .x18 = s.getReg .x18 := tr _ (by decide)
    refine ⟨u, Steps.of_eq (st.trans su) (by omega) (by omega), up, u15,
      tr.trans ur (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro i hi
      by_cases e : i = k+1
      · subst e
        rw [uo _ (fun j hj => pairW_ne (by omega) (by omega) (by omega))]
        exact tm
      · exact (um i (by omega)).trans t18
    · intro a ha
      rw [uo a (fun j hj => ha j (by omega)), tf a (ha (k+1) le_rfl)]

private theorem tail_mem {v : MachineState} (h22 : v.getReg .x22 = 0x3600#64) (a : Word)
    (h1 : a ≠ BitVec.ofNat 64 (0x3600 + 488)) (h2 : a ≠ BitVec.ofNat 64 (0x3600 + 496)) :
    (prepTail.res.toState v).getMem a = v.getMem a := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (0x3600 + 488) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (0x3600 + 496) := by rw [h22]; rfl
  simp only [Result.toState, SymState.toState_getMem, prepTail.res, memEval, Addr.eval, E.eval, e1, e2,
    if_neg h1, if_neg h2]

private theorem tail_pad {v : MachineState} (h22 : v.getReg .x22 = 0x3600#64) :
    (prepTail.res.toState v).getMem (BitVec.ofNat 64 (0x3600 + 488)) = 0#64 ∧
    (prepTail.res.toState v).getMem (BitVec.ofNat 64 (0x3600 + 496)) = 0#64 := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (0x3600 + 488) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (0x3600 + 496) := by rw [h22]; rfl
  have ne : BitVec.ofNat 64 (0x3600 + 488) ≠ BitVec.ofNat 64 (0x3600 + 496) := by decide
  constructor <;>
  simp only [Result.toState, SymState.toState_getMem, prepTail.res, memEval, Addr.eval, E.eval, e1, e2, ne,
    Ne.symm ne, if_true, if_false]

private theorem codeAt_hzero_ht : CodeAt verifyImage 0x1218#64 hzeroCode := by
  have link := CodeAt.sub codeAt_routines 80 9 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 80).take 9 = hzeroCode by decide +kernel] at link
  simpa [VF_PC_routines] using link

private theorem hzero_frame (s : MachineState) :
    MemEqOutside chRng s (hzeroBlk.res.toState s) := by
  intro a ha
  have h0 := ha (0x1000,0x1060) (by simp)
  apply memEval_eq_of_ne
  intro kv hkv he
  simp only [hzeroBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl <;> (rw [he] at h0; simp only [Addr.eval] at h0; revert h0; decide)

set_option maxHeartbeats 1600000 in
private theorem prepare_shared (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = foldPC 33) :
    ∃ t, Steps verifyImage s 54 54 t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t := by
  have s1a := symRun_sound prepHead1 (CodeAt.sub codeAt_fold 33 8 (by rw [foldWords_length]; decide)) s hp (by
    simp only [Result.obligs, prepHead1.res, Oblig.all])
  let u1 := prepHead1.res.toState s
  have r1a : RegsPreserved prepRegs s u1 := SymState.regsPreserved rfl s _
  have m1a : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have s1b := symRun_sound hzeroBlk (CodeAt.sub codeAt_hzero_ht 0 8 (by decide)) u1 rfl (by
    simp only [Result.obligs, hzeroBlk.res, Oblig.all])
  let u2 := hzeroBlk.res.toState u1
  have r1b : RegsPreserved prepRegs u1 u2 := SymState.regsPreserved rfl u1 _
  have m1b : MemEqOutside chRng u1 u2 := hzero_frame u1
  have hz32 : u2.getMem 0x1020#64 = 0#64 := by simp [u2, Result.toState_getMem, hzeroBlk.res, memEval, Addr.eval, E.eval]
  have hz40 : u2.getMem 0x1028#64 = 0#64 := by simp [u2, Result.toState_getMem, hzeroBlk.res, memEval, Addr.eval, E.eval]
  have hz48 : u2.getMem 0x1030#64 = 0#64 := by simp [u2, Result.toState_getMem, hzeroBlk.res, memEval, Addr.eval, E.eval]
  have hz56 : u2.getMem 0x1038#64 = 0#64 := by simp [u2, Result.toState_getMem, hzeroBlk.res, memEval, Addr.eval, E.eval]
  have s1c := symRun_sound hzeroRet (CodeAt.sub codeAt_hzero_ht 8 1 (by decide)) u2 rfl trivial
  let u3 := hzeroRet.res.toState u2
  have u3p : u3.pc = foldPC 41 := by
    change u2.getReg .x3 &&& ~~~1#64 = _
    rw [show u2.getReg .x3 = u1.getReg .x3 from rfl, show u1.getReg .x3 = foldPC 41 from rfl]; decide
  have r1c : RegsPreserved prepRegs u2 u3 := SymState.regsPreserved rfl u2 _
  have s1d := symRun_sound prepHead2 (CodeAt.sub codeAt_fold 41 4 (by rw [foldWords_length]; decide)) u3 u3p (by
    simp only [Result.obligs, prepHead2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      show u3.getReg .x10 = 0x1000#64 from rfl]
    decide)
  let u := prepHead2.res.toState u3
  have r1d : RegsPreserved prepRegs u3 u := SymState.regsPreserved rfl u3 _
  have r1 : RegsPreserved prepRegs s u :=
    ((r1a.trans r1b (fun _ h => h) (fun _ h => h)).trans r1c (fun _ h => h) (fun _ h => h)).trans r1d (fun _ h => h) (fun _ h => h)
  have mu_ne : ∀ a : Word, a ≠ 0x1008#64 → u.getMem a = u2.getMem a := fun a ha => by
    simp only [u, Result.toState_getMem, prepHead2.res, memEval, Addr.eval, E.eval,
      show u3.getReg .x10 = 0x1000#64 from rfl,
      show (0x1000#64 + 8#64 : Word) = 0x1008#64 from rfl, if_neg ha]
    rfl
  have m1 : MemEqOutside chRng s u := fun a ha => by
    have h0 := ha (0x1000,0x1060) (by simp)
    rw [mu_ne a (by rintro rfl; revert h0; decide), m1b a ha, m1a a]
  have u18 : u.getReg .x18 = BitVec.ofNat 64 tree := hr.x18
  have u5 : u.getReg .x5 = 0#64 := rfl
  have u11 : u.getReg .x11 = 64#64 := rfl
  have u12 : u.getReg .x12 = ADDR_HOUT := rfl
  have u22 : u.getReg .x22 = 0x3600#64 := rfl
  have u24 : u.getReg .x24 = ((BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) := by
    rw [← hr.x8, ← hr.x19]; rfl
  have u25 : u.getReg .x25 = 1#64 <<< 33 := rfl
  have u26 : u.getReg .x26 = 0x1000#64 := rfl
  have u27 : u.getReg .x27 = 135#64 := rfl
  have utree : u.getMem 0x1008#64 = BitVec.ofNat 64 tree := by
    simp only [u, Result.toState_getMem, prepHead2.res, memEval, Addr.eval, E.eval,
      show u3.getReg .x10 = 0x1000#64 from rfl,
      show (0x1000#64 + 8#64 : Word) = 0x1008#64 from rfl, if_true]
    rw [show u3.getReg .x18 = BitVec.ofNat 64 tree from hr.x18]
  have uz : ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64 := fun i hi => by
    rw [mu_ne _ (ofNat_ne (by omega) (by decide) (by omega))]
    interval_cases i
    exacts [hz32, hz40, hz48, hz56]
  have s1 := ((s1a.trans s1b).trans s1c).trans s1d
  obtain ⟨v, s2, vp, v15, r2, vm, vo⟩ := tree_loop 9 le_rfl (s := u) rfl u22 rfl
  have v22 : v.getReg .x22 = 0x3600#64 := (r2 _ (by decide)).trans u22
  have s3 := symRun_sound prepTail (CodeAt.sub codeAt_fold 48 3 (by rw [foldWords_length]; decide)) v vp (by
    simp only [Result.obligs, prepTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v22]
    decide)
  let w := prepTail.res.toState v
  have r3 : RegsPreserved [.x14] v w := SymState.regsPreserved rfl v _
  have k (r : Reg) (h1 : r ≠ .x14) (h2 : r ≠ .x15) : w.getReg r = u.getReg r :=
    (r3 r (by simpa using h1)).trans (r2 r (by simpa using h2))
  have keepU (a : Word) (h1 : a ≠ BitVec.ofNat 64 (0x3600 + 488)) (h2 : a ≠ BitVec.ofNat 64 (0x3600 + 496))
      (h3 : ∀ i ≤ 9, a ≠ BitVec.ofNat 64 (pairA i + 16)) : w.getMem a = u.getMem a :=
    (tail_mem v22 a h1 h2).trans (vo a h3)
  refine ⟨w, Steps.of_eq ((s1.trans s2).trans s3) (by rfl) (by rfl), ?_, ?_, ?_⟩
  · refine ⟨rfl, (k _ (by decide) (by decide)).trans u5, (k _ (by decide) (by decide)).trans u11,
      (k _ (by decide) (by decide)).trans u12, rfl, (r3 _ (by decide)).trans v15,
      (k _ (by decide) (by decide)).trans u22, (k _ (by decide) (by decide)).trans u24,
      (k _ (by decide) (by decide)).trans u25, (k _ (by decide) (by decide)).trans u26,
      (k _ (by decide) (by decide)).trans u27, ?_, ?_, ?_, ?_⟩
    · rw [keepU _ (by decide) (by decide) (fun i hi => ofNat_ne (by decide) (by unfold pairA; omega) (by unfold pairA; omega))]
      exact utree
    · intro i hi
      rw [keepU _ (ofNat_ne (by omega) (by decide) (by omega)) (ofNat_ne (by omega) (by decide) (by omega))
        (fun j hj => ofNat_ne (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
      exact uz i hi
    · intro i hi
      have shape : (row91 l).m + 3 ≤ 10 := by fin_cases l <;> decide
      rw [tail_mem v22 _ (ofNat_ne (by unfold pairA; omega) (by decide) (by unfold pairA; omega))
        (ofNat_ne (by unfold pairA; omega) (by decide) (by unfold pairA; omega)), vm i (by omega), u18]
    · intro i hi
      have pad : i = 6 := by
        fin_cases l <;> simp only [S54F.Row.pad] at hi
        · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
        · change i < 7 ∧ 13 ≤ 2*i+1 at hi; omega
        · change i < 6 ∧ 12 ≤ 2*i+1 at hi; omega
        · change i < 7 ∧ 13 ≤ 2*i+1 at hi; omega
      subst pad
      exact tail_pad v22
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  · intro a ha
    have out1 := ha (0x3600,0x38d0) (by simp)
    have ne (x : Nat) (hx : 0x3600 ≤ x ∧ x < 0x38d0) : a ≠ BitVec.ofNat 64 x := by
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at out1; omega
    rw [tail_mem v22 a (ne _ (by omega)) (ne _ (by omega)),
      vo a (fun i hi => ne _ (by unfold pairA; omega))]
    exact m1 a ha

theorem prepare_run (l : Fin 4) {s0 s : MachineState} {tree lf : Nat} (hr : LR s0 l tree lf s)
    (hp : s.pc = coveredPC l) :
    ∃ t, Steps verifyImage s (setupLen l) (setupLen l) t ∧ Prepared l tree lf t ∧
      RegsPreserved prepRegs s t ∧ MemEqOutside chRng s t :=
  prepare_shared l hr hp

def covCyc (l : Nat) : Nat := if l % 2 = 0 then 11845 else 10760
def leafCyc (l : Nat) : Nat := covCyc l + 147

def CoveredSpec : Prop :=
  ∀ {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}, Env s0 gd p authTop →
  ∀ (l : Fin 4) {s : MachineState} {tree lf : Nat} {ds : List Nat},
    lf < 1024 → WotsOK l ds → FoldOK l ds → Fr s0 s → LR s0 l tree lf s → WDigs s ds (htL l) →
    Prepared l tree lf s → s.getReg .x20 = ADDR_WOTS_DIGS →
    s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) → s.getReg .x23 = BitVec.ofNat 64 (tabBase l) →
    s.getReg .x31 = BitVec.ofNat 64 (htW l * 4) →
    SimRun verifyImage s (some <$> foldLeafM l tree lf (p.non l) ds (fun c => p.chainLike (1 + htChainOff l + c)))
      (covCyc l.val) (fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (covCyc l.val) (htV l + 1) ∧
        ∃ nd, o = some nd ∧ t.pc = pcv 139 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd)

theorem leaf_spec (V : Env s0 gd p authTop) (X : CoveredSpec) {s : MachineState} {l tree lf : Nat} {ds : List Nat}
    (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 91) :
    SimRun verifyImage s (leafO l tree lf (p.non l) ds fun c => p.chainLike (1 + htChainOff l + c)) (leafCyc l) (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (leafCyc l) (htV l + 1) ∧
      match o with
      | none => t.pc = pcv 219
      | some nd => t.pc = pcv 139 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd) := by
  obtain ⟨u,st,pc,ru,mu,x20,x21,x23,x31⟩ := coverage_run V ⟨l,hl⟩ hF hR hpc hds hD
  simp only at st pc
  unfold leafO
  by_cases ok : FoldOK l ds
  · rw [if_pos ok] at pc ⊢
    have fu : Fr s0 u := fun a ha => (mu a).trans (hF a ha)
    let layer : Fin 4 := ⟨l,hl⟩
    have lu := hR.keep ru (by decide)
    obtain ⟨v,sv,pv,rv,mv⟩ := prepare_run layer lu pc
    have fv := fu.step mv (by simp)
    have dv : WDigs v ds (htL l) := by
      intro i hi
      have bound := (htL_le l hl).1
      refine (mv _ ?_).trans ((mu _).trans (hD i hi))
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      simp only [chRng, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      omega
    have run := X V layer hlf hds ok fv (lu.keep rv (by decide)) dv pv
      ((rv .x20 (by decide)).trans x20) ((rv .x21 (by decide)).trans x21) ((rv .x23 (by decide)).trans x23)
      ((rv .x31 (by decide)).trans x31)
    have hcov : covCyc ↑layer = covCyc l := rfl
    rw [hcov] at run
    have len : setupLen layer ≤ 55 := by unfold setupLen; decide
    have rs : RegsPreserved lfClob s v := ru.trans rv (by decide) (by decide)
    have cl : covLen layer ≤ 93 := covLen_le layer
    have hleaf : covLen layer + setupLen layer + covCyc l ≤ leafCyc l := by unfold leafCyc setupLen; omega
    refine (simPre (st.trans sv) run (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t o c ⟨rt,mt,ct,nd,rfl,post⟩
    exact ⟨rs.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ((mv.trans mt) a ha).trans (mu a),
      costMono (costAdd (costSteps _ _) ct) (by omega) (by simp [layer]), post⟩
  · have hfail : covLen ⟨l,hl⟩ ≤ leafCyc l := by
      have : covLen ⟨l,hl⟩ ≤ 93 := covLen_le ⟨l,hl⟩
      unfold leafCyc covCyc; split <;> omega
    rw [if_neg ok] at pc ⊢
    exact (simPure _ st ⟨ru.mono (by decide), fun a _ => mu a,
      costMono (costSteps _ _) (by omega) (by omega), pc⟩).conseq (by omega) (fun _ _ _ h _ => h)


theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) :
    verifyLayerM q sg pkSum authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg pkSum authTop auth0 l la) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0), (spn s0 + 104, spn s0 + 160)]

abbrev hlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0)]

def lySteps (l : Nat) : Nat := if l % 2 = 0 then 23996 else 22911
def lyCycs (l : Nat) : Nat := if l = 3 then 24395 else if l = 1 then 24279 else 26443
def sumStps : Nat → Nat → Nat
  | 0, l => lySteps l
  | n + 1, l => lySteps l + sumStps n (l + 1)
def sumCycs : Nat → Nat → Nat
  | 0, l => lyCycs l
  | n + 1, l => lyCycs l + sumCycs n (l + 1)

theorem layer_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 16)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (verifyLayerM gd.pos p (keyResidue s0) authTop l msg) (lySteps l) (fun t o c => RegsPreserved (.x3 :: allClob) s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c (lyCycs l) (htV l + 11 + (if l = 3 then 2 else 0)) ∧
      match o with
      | none => t.pc = pcv 219
      | some r => Done gd.pos s0 t l r) := by
  have hid : ∀ r ∈ (.x3 :: allClob), r ∈ (.x3 :: allClob) := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have sub' : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ hlRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (hlRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h_st : 53 + 10861 + (leafCyc l + 1090) = lySteps l := by
    interval_cases l <;> rfl
  have h_cy : 52 + (798 + 37 * htL l + 27 * htV l) + leafCyc l + tailK l = lyCycs l := by
    interval_cases l <;> rfl
  have h1 := SimRun.then_steps_var (M := 10861) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved (.x3 :: allClob) s t ∧ MemEqOutside (hlRng s0) s t ∧ Cost c (52 + (798 + 37 * htL l + 27 * htV l)) 1 ∧
      match headO p l a with
      | none => t.pc = pcv 219
      | some (ds, nd) => t.pc = pcv 91 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub' _ (by simp) u6).trans (sub' _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := leafCyc l + 1090) (fun t a c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3h, t4, t5⟩ := ht
  have t3 : MemEqOutside (lyRng s0) s t := sub _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) t3h
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by omega) (by omega), t5⟩).conseq (by omega) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by omega) (by omega), u1⟩).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨u1, hin, u2⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq 0x1370 (by omega) (by omega)).trans q4.2.2.1,
        (mq 0x1378 (by omega) (by omega)).trans q4.2.2.2.1, q4.2.2.2.2⟩
    have hPu : PtrAt s0 u (laySlot gd.pos l) := ((t3h.trans (sub' _ (by simp) u4)) _ (by
      intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)).trans hP
    refine (tail_spec PK V (big mu) hl (t1.keep u3 (by decide)) u1 hin.inMerkle u2 n0 hPu).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans (v2.mono (by decide)) hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by omega) (by omega), v1⟩


def blks : Nat → Nat → Nat
  | 0, l => htV l + 11 + (if l = 3 then 2 else 0)
  | n + 1, l => htV l + 11 + (if l = 3 then 2 else 0) + blks n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) (X : CoveredSpec) (PK : PackedSpec) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 16 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg → PtrAt s0 s (laySlot gd.pos l) →
    SimRun verifyImage s (layersM gd.pos p (keyResidue s0) authTop n l msg) (sumStps n l) (fun t o c => RegsPreserved (.x3 :: allClob) s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (sumCycs n l) (blks n l) ∧ match o with
      | none => t.pc = pcv 219
      | some pk => t.pc = pcv 217 ∧ PackedAt t pk) := by
  have hid : ∀ r ∈ (.x3 :: allClob), r ∈ (.x3 :: allClob) := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) le_rfl, q1, q2⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X PK (by omega) hF hpc hx2 hx8 hm hP) (m₂ := sumStps n (l + 1)) (fun t o c ht _ => ?_)).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by simp [sumCycs]) (by unfold blks; omega), t4⟩).conseq (by simp [sumStps]) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3, q5⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) q2 q3 q5).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by simp [sumCycs]) le_rfl, u4⟩


theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 16 16 t ∧ t.pc = pcv 16 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧ PtrAt s0 t (laySlot gd.pos 0) ∧
      t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 ∧ RegsPreserved [.x2, .x5, .x6, .x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0 + 160) := by rw [← hsp.2.2.2]; simp
  have hk : ∀ k ≤ 160, s0.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 160 + k) = BitVec.ofNat 64 (spn s0 + k) := fun k hk => by
    rw [e2, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have o0 : s0.getReg .x2 + 18446744073709551456#64 = BitVec.ofNat 64 (spn s0 + 0) := hk 0 (by decide)
  have o104 : s0.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (spn s0 + 104) := hk 104 (by decide)
  have o112 : s0.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spn s0 + 112) := hk 112 (by decide)
  have o120 : s0.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spn s0 + 120) := hk 120 (by decide)
  have o128 : s0.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spn s0 + 128) := hk 128 (by decide)
  have o136 : s0.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spn s0 + 136) := hk 136 (by decide)
  have o144 : s0.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spn s0 + 144) := hk 144 (by decide)
  have o152 : s0.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (spn s0 + 152) := hk 152 (by decide)
  have gU : s0.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := V.dig.uLog
  have hU : gd.pos.uLog < 32 := by
    have h1 := shallow_le 1 _ (by decide) gd.pos.lf1.isLt
    have h3 := shallow_le 3 _ (by decide) gd.pos.lf3.isLt
    unfold HTPos.uLog HTPos.sh; omega
  have ne : ∀ k < 160, BitVec.ofNat 64 (spn s0 + k) ≠ 4376#64 := fun k hk => ofNat_ne (b := 4376) (by omega) (by decide) (by omega)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp [sp_valid V, ne, show accessValid 4376#64 8 = true by decide, Ne.symm (ne _ _)]
    exact ⟨(ne 0 (by decide)).symm, sp_valid V 0 (by decide) (by decide)⟩)
  have wU : BitVec.ofNat 64 gd.pos.uLog <<< 5 + 12448#64 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) := by
    rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega)]; exact (bv_ofNat_add _ 12448).trans (congrArg _ (by simp only [laySlot, mnodeA]; omega))
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 152 then BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) else if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else if k = 0 then s0.getReg .x1 else
      s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    rw [← wU, ← gU]
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
    rfl
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, g 152 (by decide), ?_, SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · exact g 0 (by decide)
  · have h := ha (stk s0 208) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

theorem leave (V : Env s0 gd p authTop) {s : MachineState} (hpc : s.pc = pcv 220) (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0))
    (hra : s.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsp := V.spn_spec
  have s1 := stp b241 (by decide) s hpc (by
    simp only [Result.obligs, b241.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, and_true]
    exact (sp_off (s0 := s0) 0).symm ▸ sp_valid V 0 (by decide) (by decide))
  refine ⟨_, s1, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, b241.res, E.eval, BinOp.eval, hx2, hra]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b241.res, RegFile.get, E.eval, BinOp.eval, hx2]
    refine (sp_off 160).trans ?_
    rw [← hsp.2.2.2]; simp

theorem run_spec (X : CoveredSpec) (PK : PackedSpec) (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (layersM gd.pos p (keyResidue s0) authTop 3 0 msg) 101581 (fun t r c =>
      Ret s0 t (.x3 :: allClob) (rng s0) ∧ Cost c 101581 (blks 3 0) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some pk => t.getReg .x10 = 1#64 ∧ PackedAt t pk) := by
  have hsp := V.spn_spec
  have hss : sumStps 3 0 = 93814 ∧ sumCycs 3 0 = 101560 := by decide
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 ((layers_spec V X PK 3 0 msg u rfl u7 u1 u2 u3 u4 uP).conseq le_rfl fun _ _ _ a _ => a) (Q := fun t o c => RegsPreserved (.x3 :: allClob) u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 101576 (blks 3 0) ∧
      match o with
      | none => t.pc = pcv 219
      | some pk => t.pc = pcv 217 ∧ PackedAt t pk) (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by omega) (by decide), h4⟩)
  refine (SimRun.then_steps_var (M := 5) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have fin : ∀ (v : MachineState) (n : Nat) (x : Word), n ≤ 2 → Steps verifyImage t n n v → v.pc = pcv 220 → v.getReg .x10 = x → RegsPreserved [.x10] t v →
      (∀ a, v.getMem a = t.getMem a) → ∃ w, Steps verifyImage t (n + 3) (n + 3) w ∧ Ret s0 w (.x3 :: allClob) (rng s0) ∧ w.getReg .x10 = x ∧ ∀ a, w.getMem a = t.getMem a := by
    intro v n x _ sv vp v10 vr vm
    have hra : v.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 := by
      rw [vm, t2 _ (by
        intro r hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega), u5]
    obtain ⟨w, sw, w1, w2, w3, w4⟩ := leave V vp (((vr .x2 (by decide)).trans (t1 .x2 (by decide))).trans u2) hra
    refine ⟨w, sv.trans sw, ⟨w1, fun r hr => ?_, ?_⟩, (w3 .x10 (by decide)).trans v10, fun a => (w4 a).trans (vm a)⟩
    · by_cases h2 : r = .x2
      · rw [h2, w2]
      · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
        have e5 : r ≠ .x5 := fun h => hr (h ▸ by decide)
        have e6 : r ≠ .x6 := fun h => hr (h ▸ by decide)
        have e10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [w3 r (by simp [h2, e1]), vr r (by simp [e10]), t1 r hr, u6 r (by simp [h2, e5, e6, e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => ((w4 a).trans (vm a)).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  rcases o with _ | pk
  · obtain ⟨w, sw, w1, w2, _⟩ := fin _ _ 0#64 (by decide) (stp b240 (by decide) t t4 (by simp [Result.obligs, b240.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2⟩
  · obtain ⟨hp4, hraw⟩ := t4
    obtain ⟨w, sw, w1, w2, w3⟩ := fin _ _ 1#64 (by decide) (stp b238 (by decide) t hp4 (by simp [Result.obligs, b238.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2, (w3 _).trans hraw.1, (w3 _).trans hraw.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
