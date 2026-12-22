-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): rest 2013 words, runtime 4662.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): rest 2121 words, runtime 4770, `Parts.leftBody_at`/`indexSub_at`/`pubSub_at`/`twinsUnpack_at`/`ownerW_at`/`ownerC_at`/`ownerS1_at`/`ownerS2_at`.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): rest 2205 words, runtime 4854, `Parts.ownerA1_at`/`ownerA2_at`, `TopLoop` budget `62,887,064`.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): rest 2276 words, runtime 4925.
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): rest 2326 words, runtime 4975.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): 15-word drivers + shared front (0x3834) + shared scat (0x3848) + 51-word moved slot (0x3888..0x3954); rest 2420 words, runtime 5069.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): rest 2457 words, runtime 5106.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): rest 2458 words, runtime 5107.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the lower search's words at 0x26d4 are the stub and the trampolines (`SearchAt.stub/tr/tr2`); `put_at` is the walk's put in K18's form (`C18.put_sg`), `tr_at` the put trampoline.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): rest 2695 words, runtime 5370.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): `Fits.tl` is `Lz.bT` (5 words), `bT_at`; `lift_guard` lifts `Guard.PreBlocks`; rest 3062 words, runtime 5757.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): `Fits.r3`/`tl`, `bP_at`/`bL_at` (passed to `DpBoot.startup`); rest 3073 words, runtime 5748.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 1712 bytes at 0xfff9e0.
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): rest 3057 words, runtime 5732.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): `Fits.r1`/`r2`, `bR1_at`/`bR2_at`; `bgen` is the 5-word end check; rest 3098 words, runtime 5750.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): rest 3093 words, runtime 5768 words.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the lower search's cycle reserve is 104565; rest 3103 words, runtime 5778 words.
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): the stored segment is 2432 bytes at 0xfff680; the image has 5867 words (the F-row generator appended).
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the runtime and the signer are 62 words shorter.
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): `packStub_at` (new); the runtime and the signer are 59 words shorter.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): `LinkAt.lower` is `Lower.At _ 0x3560`; `runtime_link` takes the sort from the selector's `Link.sort`.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): `dispA_at`, `dispB_at` (new); the runtime and the signer are 9 words shorter.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): the runtime and the signer are 9 words shorter.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `seg45_at` (new); the runtime and the signer are 72 words shorter.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg5a_at`, `seg5b_at` (new); the runtime and the signer are 24 words shorter.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg6_at` (new), `lift_hi` from 0x260c; the runtime and the signer are 34 words shorter.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the signer image is 6,451 words (the generators overwrite dead runtime words, nothing is appended); `lift_at` needs the lifted block outside them (`DpBoot.clear`, by `decide`), `lift_hi` for blocks above 0x2550.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 6,760 words (RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) appended) with the 2,400-byte stored segment at 0xfff6a0.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 6,732 words (the loop of PR 996's generator appended) with the 3,024-byte stored segment at 0xfff430.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink

namespace ShrincsGolfCandidate.S2769.Machine.TreeField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769 (coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

open ShrincsGolfCandidate.S2769.Scheme (htCoefM)

def fastSetup : List (BitVec 32) := [0x00001537#32,0x00040637#32,0x000104b7#32,0x04000593#32,0x01253423#32,0x01003303#32,
  0x01803383#32,0x00653823#32,0x00753c23#32,0x02053023#32,0x02053423#32,0x02053823#32,
  0x02053c23#32,0x00000293#32]

shrincs_block fastSetupBlock := symRun {} fastSetup 0x1000#64 14

private theorem fast_setup {image : Image} {entry : Word} (hc : CodeAt image entry fastSetup)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = entry + 56#64 ∧ RegsPreserved prfSetupClob s t ∧
      PrfLoopRegs t l 0 (prfCalls l) ∧ FieldRun.PrfBuf t seed tree ∧
      MemEqOutside [(0x1008, 0x1040)] s t := by
  have h := symRun_reloc fastSetupBlock rfl hc s hpc (by
    simp only [Result.obligs, fastSetupBlock.res, Oblig.all])
  let pc := fastSetupBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := fastSetupBlock.res.st.toState s pc
  have read (off : Word) (v : E) (hv : readMem {} ⟨none, off⟩ fastSetupBlock.res.st.mem = some (v, [])) :
      t.getMem off = v.eval s := by
    rw [SymState.toState_getMem]
    exact readMem_sound hv s (by simp)
  refine ⟨t, h, bv_reloc_eq _ _ _ rfl, SymState.regsPreserved rfl s pc,
    ⟨rfl, rfl, rfl, rfl, hh, rfl, hn⟩, ?_, ?_⟩
  · exact ⟨(read _ (.reg .x18) rfl).trans ht, (read _ (.ld (.c 16#64)) rfl).trans hlo,
      (read _ (.ld (.c 24#64)) rfl).trans hhi, read _ (.c 0#64) rfl, read _ (.c 0#64) rfl,
      read _ (.c 0#64) rfl, read _ (.c 0#64) rfl⟩
  · apply SymState.memEqOutside s pc
    intro kv hk a ha
    have bound := ha _ (List.mem_cons_self ..)
    simp only [fastSetupBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval] at bound <;> exact absurd bound (by decide)

theorem fast_run {image : Image} {entry : Word} (hc : CodeAt image entry (fastSetup ++ prfLoopCode))
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    SimRun image s (htCoefM seed l tree) (14 + 6 * prfCalls l) fun t cs cost =>
      t.pc = entry + 80#64 ∧ t.getReg .x12 = BitVec.ofNat 64 (rawBase+32*prfCalls l) ∧ RegsPreserved (prfSetupClob ++ prfLoopClob) s t ∧
      (∃ as, as.length = prfCalls l ∧ PrfAnswers t 0 as ∧
        cs = coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(0x1000, 0x1040), (rawBase, rawBase + 32 * prfCalls l)] s t ∧
      cost = (ExecCost.mk 14 14 0 0).add (prfCost (prfCalls l)) := by
  have hs : CodeAt image entry fastSetup := by
    have h := CodeAt.sub hc 0 14 (by decide)
    change CodeAt image (entry + 0#64) fastSetup at h
    simpa only [BitVec.add_zero] using h
  have hl : CodeAt image (entry + 56#64) prfLoopCode := CodeAt.sub hc 14 6 (by decide)
  obtain ⟨mid, step, pc, reg, r, buf, mem⟩ := fast_setup hs s hpc hh ht hn hlo hhi
  refine (SimRun.steps_then step (prf_ideal hl l tree seed mid pc r buf)).conseq le_rfl ?_
  rintro t cs cost ⟨c, ⟨as, post, hcs⟩, -, rfl⟩ -
  refine ⟨?_, by simpa using post.cursors.dest, reg.trans post.regs (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h), ⟨as, post.count_eq, post.answers, hcs⟩, ?_, ?_⟩
  · rw [post.pc, BitVec.add_assoc]; rfl
  · intro a ha
    have hb := ha _ (List.mem_cons_self ..)
    have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [post.frame, mem]
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      simp only at hb ⊢
      omega
    · simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      rintro r (rfl | rfl)
      · simp only at hb ⊢
        omega
      · exact hd
  · rw [post.cost_eq]

private theorem driverWordLt {s : MachineState} {i : Nat} {ws : List Nat}
    (h : ConversionWords s i ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  intro w hm
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
  rw [← eq, ← List.getD_eq_getElem _ _ hj, ← h j hj]
  exact (s.getWord32 _).isLt

private theorem driver_run {image : Image} (s : MachineState) (l : Fin 4)
    (stop : s.getReg .x21 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (count : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (hp : s.pc = 0x1484)
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (6 + 14 * coefficients l + 37 * visits)
        (6 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  let u := fixedInit.res.toState s
  have su : Steps image s 6 6 u := symRun_sound fixedInit hm s hp trivial
  have up : u.pc = 0x149c := rfl
  have ur : ConversionRegs u (8 * prfCalls l) 0 (coefficients l) :=
    ⟨rfl,by fin_cases l <;> exact stop,rfl,count,rfl,rfl⟩
  have urg : RegsPreserved [.x20,.x22,.x24,.x25] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (driverWordLt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp,
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha

theorem PrfAnswers.convert_driver {image : Image} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4) (stop : s.getReg .x21 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (count : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (hpc : s.pc = 0x1484) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionSteps l - 4) (conversionCycles l - 4) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := driver_run s l stop count hm digits hpc ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = htCoefs l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionSteps, hwlen]; omega) (by simp only [conversionCycles, hwlen]; omega),
    tp, tr, tc, tf⟩

end ShrincsGolfCandidate.S2769.Machine.TreeField

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Starts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w ptr)
open CosetNTT (size D cosets)
open TreeT (StartsAt)
open Link

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev pc (l : Fin 4) (off : Nat := 0) : Word :=
  if off = 0 then w (0x1444 + 16*l.val) else if l.val = 3 then 0x30c0 else 0x37ec
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) : Word := if j = cosets l then 0x37e0 else 0x3768

/-- x2 survives the transform. Bits 12..13 give size/512, bits 14..18 hold the
number of cosets and bits 19..28 hold the digit count. Restore the stack on exit. -/
def descriptor (l : Fin 4) := w (D l * 524288 + cosets l * 16384 + size l * 8)
def params (l : Fin 4) := (DpBoot.layerParams.drop (4*l.val)).take 4
shrincs_block par0 := symRun {} (params 0) 0x1444#64 4
shrincs_block par1 := symRun {} (params 1) 0x1454#64 4
shrincs_block par2 := symRun {} (params 2) 0x1464#64 4
shrincs_block par3 := symRun {} (params 3) 0x1474#64 4

def launch : List (BitVec 32) := [0x00140413#32,0x01315b93#32,0xc85fd0ef#32]
shrincs_block launchBlock := symRun {} launch 0x3754#64 3

def convert : List (BitVec 32) := [0x00060a93#32,0x0500006f#32]
shrincs_block convertBlock := symRun {} convert 0x1430#64 2

def resetCode : List (BitVec 32) :=
  [0x00018413#32, 0x00000393#32]
shrincs_block resetCodeBlock := symRun {} resetCode 0x3760#64 2

def nttArgs : List (BitVec 32) :=
  [0x00315513#32, 0x60057513#32, 0x01315593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0x881fd0ef#32]
shrincs_block nttArgsBlock := symRun {} nttArgs 0x3768#64 8

def scatArgs : List (BitVec 32) :=
  [0x00c15e13#32, 0x003e7e13#32, 0x000032b7#32, 0x025e0e33#32]
shrincs_block scatArgsBlock := symRun {} scatArgs 0x3788#64 4

def scatHead : List (BitVec 32) :=
  [0x00048337#32, 0x01c302b3#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32]
shrincs_block scatHeadBlock := symRun {} scatHead 0x3798#64 5

def loopBack : List (BitVec 32) :=
  [0x00138393#32, 0x00e15293#32, 0x01f2f293#32, 0xf85396e3#32]
shrincs_block loopBackBlock := symRun {} loopBack 0x37d0#64 4

def restore : List (BitVec 32) :=
  [0x00fa0137#32, 0xfee28293#32, 0x8c028ce3#32]
shrincs_block restoreBlock := symRun {} restore 0x37e0#64 3

def block := FtsSignP.prepLaunch ++ launch ++ resetCode ++ nttArgs ++ scatArgs ++ scatHead ++
  TreeT.Scatter.code ++ loopBack ++ restore
def payload : List (BitVec 32) :=
  [0x01000eb7#32, 0xa70e8e93#32, 0x0001a337#32, 0x03833e03#32, 0x00001337#32, 0x0e033603#32, 0x00965593#32, 0x0e833503#32,
  0x00c51513#32, 0x00450513#32, 0x00114f37#32, 0xd1ff0f13#32, 0x879ff0ef#32, 0xfb1fe06f#32, 0x00c787b3#32, 0x00a686b3#32,
  0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32, 0x00670733#32, 0x00673333#32, 0x007787b3#32, 0x006787b3#32, 0x000f0067#32,
  0x1ffa7293#32, 0x00629293#32, 0x005402b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x000e0513#32, 0x000e8593#32, 0xbddfe06f#32]

structure Placed (im : Image) (_l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  fixed : CodeAt im 0x1484 TreeField.shortInit
  sharedDigit : CodeAt im 0x149c TreeField.conversionDigitCode
  back : CodeAt im 0x1568 [0x00008067#32]
  pad : CodeAt im 0x3744 FtsSignP.prepLaunch
  start : CodeAt im 0x3754 launch
  reset : CodeAt im 0x3760 resetCode
  arg : CodeAt im 0x3768 nttArgs
  scatCall : CodeAt im 0x3788 scatArgs
  scatH : CodeAt im 0x3798 scatHead
  move : CodeAt im 0x37ac TreeT.Scatter.code
  next : CodeAt im 0x37d0 loopBack
  done : CodeAt im 0x37e0 restore

variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}

theorem launch_run (hc : Placed im l) (conf : CodeAt im (pc l) (params l)) (hp : s.pc = pc l) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = 0x3760 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      t.getReg .x23 = w (TreeField.coefficients l) ∧ t.getReg .x2 = descriptor l ∧
      RegsPreserved [.x1,.x2,.x8,.x19,.x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · let u := par0.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par0 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,by simp only [Result.toState_getReg,launchBlock.res,RegFile.get,E.eval,BinOp.eval]; rw [show u.getReg .x2 = descriptor 0 from rfl]; decide,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x23]) rfl u _) (by decide) (by decide)
  · let u := par1.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par1 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,by simp only [Result.toState_getReg,launchBlock.res,RegFile.get,E.eval,BinOp.eval]; rw [show u.getReg .x2 = descriptor 1 from rfl]; decide,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x23]) rfl u _) (by decide) (by decide)
  · let u := par2.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par2 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,by simp only [Result.toState_getReg,launchBlock.res,RegFile.get,E.eval,BinOp.eval]; rw [show u.getReg .x2 = descriptor 2 from rfl]; decide,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x23]) rfl u _) (by decide) (by decide)
  · let u := par3.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par3 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,by simp only [Result.toState_getReg,launchBlock.res,RegFile.get,E.eval,BinOp.eval]; rw [show u.getReg .x2 = descriptor 3 from rfl]; decide,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x23]) rfl u _) (by decide) (by decide)

theorem convert_call (code : CodeAt im 0x1430 convert) (hp : s.pc = 0x1430)
    (raw : s.getReg .x12 = w (TreeField.rawBase + 32 * TreeField.prfCalls l)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x1484 ∧
      t.getReg .x21 = w (TreeField.rawBase + 32 * TreeField.prfCalls l) ∧
      RegsPreserved [.x21] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound convertBlock code s hp trivial,rfl,raw,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem ntt_call (hc : Placed im l) (hp : s.pc = 0x3768)
    (tag : s.getReg .x2 = descriptor l) (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = 0x3788 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound nttArgsBlock hc.arg s hp trivial,rfl,rfl,?_,?_,idx,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.toState_getReg,nttArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  · simp only [Result.toState_getReg,nttArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  · change s.getReg .x8 + w Ntt.twiddleOffset = _
    rw [base,w,w,bv_ofNat_add]

theorem copy_base (hc : Placed im l) (hp : s.pc = 0x3788) (idx : s.getReg .x7 = w j)
    (tag : s.getReg .x2 = descriptor l) :
    ∃ t, Steps im s 9 15 t ∧ t.pc = 0x37ac ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := scatArgsBlock.res.toState s
  have su : Steps im s 4 7 u := symRun_sound scatArgsBlock hc.scatCall s hp trivial
  have up : u.pc = 0x3798 := rfl
  have ur : RegsPreserved [.x5,.x28] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = w (24 * size l) := by
    simp only [u,Result.toState_getReg,scatArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  have sh := symRun_sound scatHeadBlock hc.scatH u up trivial
  let t := scatHeadBlock.res.toState u
  have gr : RegsPreserved [.x5,.x6,.x28,.x29] u t := SymState.regsPreserved rfl u _
  have gm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have x5eq : t.getReg .x5 = w (ptr (size l)) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,u28]
    fin_cases l <;> rfl
  have x28eq : t.getReg .x28 = w (dst l j) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,
      ur .x7 (by decide),idx,u28]
    change BitVec.ofNat 64 j * BitVec.ofNat 64 (24*size l) + BitVec.ofNat 64 0x50000 = BitVec.ofNat 64 (dst l j)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1; unfold dst
    rw [Nat.add_comm,Nat.mul_comm j,Nat.mul_assoc]
  refine ⟨t,su.trans sh,rfl,rfl,x5eq,x28eq,
    ur.trans gr (by decide) (by decide),fun a => (gm a).trans (um a)⟩


theorem next_coset (hc : Placed im l) (hp : s.pc = 0x37d0) (tag : s.getReg .x2 = descriptor l)
    (idx : s.getReg .x7 = w j) (hj : j < cosets l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      t.getReg .x5 = w (cosets l) ∧ RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]
  have atEnd : s.getReg .x7 + 1#64 = w (cosets l) ↔ j+1 = cosets l := by
    rw [add,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]

  let t := loopBackBlock.res.toState s
  have endVal : t.getReg .x5 = w (cosets l) := by
    simp only [t,Result.toState_getReg,loopBackBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  refine ⟨t,symRun_sound loopBackBlock hc.next s hp trivial,?_,add,endVal,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (if s.getReg .x7 + 1#64 != t.getReg .x5 then (0x3768 : Word) else 0x37e0) = _
  simp only [endVal,bne_iff_ne,ne_eq,ite_not,resume,atEnd]

abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]

structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  desc : sp = descriptor l
  endVal : j = cosets l → s.getReg .x5 = w (cosets l)
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s

theorem room (hj : j < cosets l) : dst l j + 24*size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega

private theorem next_starts {u v : MachineState} (hj : j < cosets l)
    (old : StartsAt l X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      NodeAt u (w (ptr (CosetNTT.place x).2)) (startOf l (coefsOf (htCoefs l) X) x.1 x.2))
    (f : MemEqOutside [(dst l j,dst l j+24*size l)] u v)
    (copy : ∀ i < size l, Ntt.cell v (w (dst l j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt l X (j+1) v := by
  have limit := room hj
  unfold dst at limit
  have prev : StartsAt l X j u := by
    intro x hx
    have pos : 0 < size l := by fin_cases l <;> decide
    have low : CosetNTT.ix x < size l*j := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp hx
    have h := old x hx
    unfold NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := l) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(size l*j+i))) = _
    rw [show 0x50000 + 24*(size l*j+i) = dst l j+24*i by unfold dst; omega]
    exact copy i hi
  · intro a ha hb
    change a < dst l j at hb
    apply f
    simp only [List.forall_mem_singleton,dst] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega

variable {sp : Word}

theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = 0x37ac)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = 0x37d0 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show (0x37ac : Word) + 36 = 0x37d0 by rfl] at run
  exact run

theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+27)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) (h.stack.trans h.desc) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show (0x3788 : Word) &&& ~~~1#64 = 0x3788 by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  have tag : b.getReg .x2 = descriptor l :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans (h.stack.trans h.desc))
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bj tag
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,last,tr,tm⟩ := next_coset hc vp
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans tag))
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have bound := room hj
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    simp only [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have fr : MemEqOutside frame s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [frame,dst,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      unfold dst at bound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,h.desc,fun _ => last,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 8 + Ntt.transformCycles l j + 15 + 9*size l + 4 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply fr
    have := addr.above
    simp [frame]; omega
  · intro i
    apply (inp i).keep
    intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,TreeField.coefBase,dst]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega

def elapsed (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed l n + ((if n = 0 then (![347408,774629,347133,348358] : Fin 4 → Nat) l
      else (![387275,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+27))

theorem cosets_run (hc : Placed im l) (addr : Keygen.Table ro)
    (init : State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]

theorem reset_run (hc : Placed im l) (tag : s.getReg .x2 = descriptor l) (hp : s.pc = (0x3760 : Word))
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (htCoefs l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_sound resetCodeBlock hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetCodeBlock.res.st) rfl s (resetCodeBlock.res.pc.eval s)
  refine ⟨_,run,mem,?_,rfl,tag,?_,rfl,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro h; exfalso; revert h; fin_cases l <;> decide
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h

def afterCost (l : Fin 4) := 2+(TreeField.conversionCycles l - 4)+1+2+elapsed l (cosets l)

theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (code : CodeAt im 0x1430 convert)
    (raw : s.getReg .x12 = w (TreeField.rawBase+32*TreeField.prfCalls l))
    (bound : s.getReg .x23 = w (TreeField.coefficients l)) (tag : s.getReg .x2 = descriptor l)
    (hp : s.pc = 0x1430) (ra : s.getReg .x1 = (0x3760 : Word)) (reg : s.getReg .x3 = w ro)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  obtain ⟨a,sa,ap,stop,ar,am⟩ := convert_call code hp raw
  have count := (ar .x23 (by decide)).trans bound
  have ret := (ar .x1 (by decide)).trans ra
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_driver l stop count hc.fixed hc.sharedDigit ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show (0x3760 : Word) &&& ~~~1#64 = (0x3760 : Word) by fin_cases l <;> rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC ((0x3760 : Word))) hc ((br .x2 (by decide)).trans ((ar _ (by decide)).trans tag)) rfl x3 d' coeff
  have stack : (b.setPC ((0x3760 : Word))).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,(((sa.trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

def cycles (l : Fin 4) := 7 + (14 + 135*TreeField.prfCalls l) + (afterCost l + 3)

theorem prices (l : Fin 4) :
    cycles l = (![16192253,55672057,15518918,17317214] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl

def steps (l : Fin 4) := 7 + (14 + 6*TreeField.prfCalls l) + (afterCost l + 3)

def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)

theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (htCoefs l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]

theorem starts_run (bank : CodeAt im 0x13dc DpBoot.bank) (hc : Placed im l) (conf : CodeAt im (pc l) (params l)) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = 0xfa0000 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,raw,tag,ar,am⟩ := launch_run hc conf hp
  have prf : CodeAt im coefPrfEntry (TreeField.fastSetup ++ TreeField.prfLoopCode) :=
    CodeAt.sub bank 1 20 (by decide)
  have code : CodeAt im 0x1430 convert := CodeAt.sub bank 21 2 (by decide)
  have main := TreeField.fast_run prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l + 3) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,dest,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets hc addr code dest ((br _ (by decide)).trans raw) ((br _ (by decide)).trans tag) bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) data ans len
  have finish := symRun_sound restoreBlock hc.done t (st.pos.trans (if_pos rfl)) trivial
  have target : (restoreBlock.res.toState t).pc = pc l 56 := by
    have eq := st.endVal rfl
    simp only [Result.toState_pc,restoreBlock.res,E.eval,BinOp.eval,CmpOp.eval,eq]
    fin_cases l <;> rfl
  rw [totalEq,costEq,csEq]
  refine ⟨n+3,afterCost l+3,_,Nat.add_le_add_right (ordinary_bound bt) 3,bt.trans finish,
    target,rfl,fun p h => (tm p h).trans (f p h),?_,rfl,
    by simp [ExecCost.add,TreeField.prfCost],by simp [ExecCost.add,TreeField.prfCost]⟩
  exact matrix st.starts

theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (h : CodeAt (convertImage body extra) 0x3744 block) :
    Placed (convertImage body extra) l := by
  exact ⟨(Link.linked (conversions body) extra he ha).1,coefConvert_init body extra,coefConvert_digits body extra,
    coefConvert_ret body extra,CodeAt.sub h 0 4 (by decide),CodeAt.sub h 4 3 (by decide),
    CodeAt.sub h 7 2 (by decide),CodeAt.sub h 9 8 (by decide),CodeAt.sub h 17 4 (by decide),
    CodeAt.sub h 21 5 (by decide),CodeAt.sub h 26 9 (by decide),CodeAt.sub h 35 4 (by decide),
    CodeAt.sub h 39 3 (by decide)⟩

theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 74624+extra.length+1728+32+50032 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append,List.length_replicate,Ntt.data_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
    omega
  simp only [dataBase,len,MEMORY_BYTES]
  exact ⟨⟨by omega,by omega,by unfold MEMORY_BYTES; omega⟩,by omega⟩

theorem ntt_data (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read

open Sr.UO.Retry
open Sr.Packed

theorem top_scatter (bank : CodeAt im 0x13dc DpBoot.bank) (hc : Placed im 3) (conf : CodeAt im (pc 3) (params 3))
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+1) := by
  refine (starts_run bank hc conf addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  refine ⟨0,0,_,by decide,Steps.refl t,pos,stack,?_,?_,?_,?_,?_,blocks.le⟩
  · intro p out
    apply fr
    simp [SFit.treeFrame,frame] at out ⊢
    omega
  · intro i hi c hc
    have cell := st i hi c hc
    change NodeAt t (w (Fold91.Trace.TopLoop.src i+24*c)) _
    rw [show Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i by
      change 0x50000+528*i = 0x50000+24*(i*22); omega]
    exact cell
  · intro i hi
    rw [verifyData_length] at hi
    refine (fr _ ?_).trans (tables i (by rwa [verifyData_length]))
    simp only [frame,RO_FOLD_ODD,bv_ofNat_toNat_of_lt (by omega : 0xff3c90+8*i < 2^64)]
    simp; omega
  · intro i hi
    refine (fr _ ?_).trans (book i hi)
    change 8*i < 864 at hi
    rw [show Lower.addr 3 = 0xff3250 from rfl,bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  · change c.cycles + 0 + 62887064 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide

def drivers (exit : Fin 3 → BitVec 32) (moved rest : List (BitVec 32)) :=
  block ++ ((exit 0 :: Sr.C18.firstA) ++ (payload ++ (((moved ++ List.replicate 52 19).take 52) ++ rest)))

def boot : List (BitVec 32) := [0x00010193#32,0x00000913#32,0xb15fd06f#32]
abbrev bootJump := 0x2890106f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exitWord : BitVec 32
  rest : List (BitVec 32)
  extra : List Byte
  moved : List (BitVec 32) := []

namespace Parts
variable (p : Parts)

def exit (_ : Fin 3) := p.exitWord

def batchTail := [0x4380106f#32] ++ drivers p.exit p.moved (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.codeW true 0x920ff06f#32 0x7b90106f#32 p.batchTail)
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra

def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))

def leading := (((p.extra ++ Lower.books) ++ fTables) ++ offerBytes)

def image := DpBoot.program p.runtime p.leading

theorem leading_suffix : p.suffix = p.leading ++ FoldStream.dst ++ DpBoot.tables ++ DpBoot.fixedTail := by
  rw [suffix,leading,DpBoot.original,DpBoot.folds,FoldStream.dst]
  simp only [List.append_assoc]

def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))

theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl

structure MovedFits (xs : List (BitVec 32)) : Prop where
  le : xs.length ≤ 52
  size : 26 ≤ xs.length
  last : (xs.drop 19).take 3 = Twins.initReturn
  load : (xs.drop 24).take 2 = Sr.TopE.Select.visitLoad

structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  limit : 140148+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES
  words : p.rest.length = 1759
  empty : p.extra.length = 0
  sites : MovedFits p.moved
  /-- Yukon R-h2: the record jump is at 0x3ce8. -/
  r1 : (p.rest.drop 225).take 1 = Lz.bR1
  sw : (p.rest.drop 325).take 2 = Sr.C18.testA
  test : (p.rest.drop 300).take 1 = FtsSignP.laneTest
  syn : (p.rest.drop 301).take 24 = FtsSignP.prepSyn
  rEnd : (p.rest.drop 149).take 14 = Lz.bR1End
  rOut : (p.rest.drop 144).take 5 = Sr.TopE.Select.buildDispatch
  r2 : (p.rest.drop 1184).take 14 = Lz.bR2
  /-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): `Lz.bP` is rest words 574.. (0x40ec, the signer's
  `orderTail` pad) and `Lz.bL` rest words 3057.. (0x28b0, the image end); Yukon RN: only `Lz.bT` is left there. -/
  r3 : (p.rest.drop 481).take 10 = Lz.bP
  /-- Yukon R3B (ours): the shared buffer init (with its `ret`) is rest words 1313.. (0x4de8). -/
  r4 : (p.rest.drop 1284).take 20 = ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole
  /-- Yukon P5a (ours): `leftBodyP5` (`0x3f9c`, 22w) and `ownerHoleC` (`0x3a6c`, 29w) in `p.rest`. -/
  r5 : (p.rest.drop 398).take 22 = Sr.TopE.Select.leftBodyP5
  r6 : (p.rest.drop 66).take 29 = Sr.TopE.Select.Fallback.C18.ownerHoleC

theorem length : p.tail.length = 336+p.rest.length := by
  have hm : ((p.moved ++ List.replicate 52 19).take 52).length = 52 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  simp only [tail,Lower.route,Sr.TopE.Select.codeW_length,batchTail,drivers,Sr.C18.firstA,List.length_append,
    List.length_cons,List.length_nil,hm,show block.length = 42 from rfl,
    show payload.length = 36 from rfl, show boot.length = 3 from rfl]
  omega

theorem runtime_size (h : p.Fits) :
    p.runtime.byteSize = 140148+4*p.rest.length+p.extra.length := by
  rw [runtime,Lower.size _ _ _ _ _ _ _ h.space,p.length]
  omega

theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2754⟩ layout69 := by
  apply Lower.valid _ _ _ _ _ _ _ h.space h.small h.align
  rw [p.length]
  have := h.limit
  omega

theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length%16 = 0 := by
  rw [List.length_append,Lower.books_length]
  have := h.small
  have := h.align
  omega

structure LinkAt (im : Image) : Prop where
  lower : Lower.At im 0x3500
  route : CodeAt im 0x3424 p.tail
  picker : CodeAt im 0x3428 (Sr.TopE.Select.codeW true 0x920ff06f#32 0x7b90106f#32 p.batchTail)
  children : CodeAt im 0x3740 [0x4380106f#32]
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 56) [p.exit l]
  first : CodeAt im 0x37f0 Sr.C18.firstA
  extraCode : CodeAt im 0x37f8 payload
  moved : CodeAt im 0x3888 p.moved
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x3958 boot
  rest : CodeAt im 0x3964 p.rest

theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨lower,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space bound
  obtain ⟨_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.runtime 0x3428 (Sr.TopE.Select.codeW true 0x920ff06f#32 0x7b90106f#32 p.batchTail) := sel
  obtain ⟨prefixCode,next⟩ := Fold91.split_code pick
  change CodeAt p.runtime (0x3428+792) p.batchTail at next
  have sortSite : CodeAt p.runtime 0x3500 Sr.CODE_sort :=
    CodeAt.sub prefixCode 54 72 (by change _ ≤ 198; decide)
  have lower' : Lower.At p.runtime 0x3500 :=
    ⟨lower.folds, ⟨⟨lower.search.enter, lower.search.body, sortSite⟩, lower.search.retry,
      lower.search.stub, lower.search.tr, lower.search.tr2⟩, lower.init, lower.call, lower.cache, lower.args, lower.top,
      lower.walk, lower.hop, lower.miss⟩
  obtain ⟨children,start⟩ := Fold91.split_code next
  change CodeAt p.runtime 0x3744 (drivers p.exit p.moved (boot ++ p.rest)) at start
  obtain ⟨core,q⟩ := Fold91.split_code start
  obtain ⟨ends,q⟩ := Fold91.split_code q
  obtain ⟨extraCode,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3888 _ at q
  obtain ⟨hmv,last⟩ := Fold91.split_code q
  have hmlen : ((p.moved ++ List.replicate 52 19).take 52).length = 52 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  rw [Fold91.next,hmlen] at last
  change CodeAt p.runtime 0x3958 _ at last
  have hmv' : CodeAt p.runtime 0x3888 p.moved := by
    have sub := CodeAt.sub hmv 0 p.moved.length (by rw [hmlen,Nat.zero_add]; exact h.sites.le)
    have e : (((p.moved ++ List.replicate 52 19).take 52).drop 0).take p.moved.length = p.moved := by
      rw [List.drop_zero,List.take_take,Nat.min_eq_left h.sites.le,List.take_left' rfl]
    change CodeAt _ 0x3888 ((((p.moved ++ List.replicate 52 19).take 52).drop 0).take p.moved.length) at sub
    rwa [e] at sub
  obtain ⟨startBoot,rest⟩ := Fold91.split_code last
  change CodeAt p.runtime 0x3964 _ at rest
  refine ⟨lower',route,pick,children,fun l => ?_,fun l => ?_,CodeAt.sub ends 1 2 (by change 1+2 ≤ 3; decide),
    extraCode,hmv',entry,startBoot,rest⟩
  · rw [p.image_eq]
    exact placed _ _ (p.data_fit h).1 (p.data_fit h).2 core
  · fin_cases l <;> exact CodeAt.sub ends 0 1 (by simp)

theorem lengths (h : p.Fits) :
    p.runtime.code.length = 4408 ∧ p.runtime.data.length = 129552 ∧
    p.suffix.length = 54928 := by
  have ss : p.suffix.length = 54928 := by
    simp only [suffix,List.length_append,h.empty,Lower.books_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
  have dd : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]
    rfl
  have sz := p.runtime_size h
  have n : p.runtime.data.length = 129552 := by
    rw [dd,List.length_append,List.length_append,Ntt.data_length,List.length_replicate,ss]
  refine ⟨?_,n,ss⟩
  rw [Image.byteSize,n,h.words,h.empty] at sz
  exact (show ∀ k : Nat, 4*k+129552 = 140148+4*1759+0 → k = 4408 by intro k; omega) _ sz

theorem leading_length (h : p.Fits) : p.leading.length = 4896 := by
  simp only [leading,List.length_append,h.empty,Lower.books_length,fTables_length,
    show offerBytes.length = 32 from rfl]

private def panel (offset size : Nat) := (List.range size).map (fun i => offset+i)

private theorem panels :
    List.range 1050 = panel 0 84 ++
      panel 84 116 ++
      panel 200 84 ++
      panel 284 108 ++
      panel 392 64 ++
      panel 456 72 ++
      panel 528 80 ++
      panel 608 4 ++
      panel 612 438 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel0 :
    Setup.book 0 = wordsLE ((panel 0 84).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel1 :
    Setup.book 1 = wordsLE ((panel 84 116).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel2 :
    Setup.book 2 = wordsLE ((panel 200 84).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel3 :
    Setup.book 3 = wordsLE ((panel 284 108).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel4 :
    fTable 4 = wordsLE ((panel 392 64).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel5 :
    fTable 5 = wordsLE ((panel 456 72).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel6 :
    fTable 6 = wordsLE ((panel 528 80).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel7 :
    offerBytes = wordsLE ((panel 608 4).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel8 :
    FoldStream.dst = wordsLE ((panel 612 438).map SigWindow.lookup) := by
  rw [FoldStream.dst_eq]
  apply congrArg wordsLE
  decide +kernel

private theorem window_correct :
    ((Lower.books ++ fTables) ++ offerBytes) ++ FoldStream.dst = SigWindow.dst := by
  rw [SigWindow.dst_eq,panels,Lower.books,fTables,panel0,panel1,panel2,panel3,panel4,panel5,panel6,panel7,panel8]
  simp only [List.map_append,wordsLE,List.flatMap_append,List.append_assoc]

theorem leading_decode (h : p.Fits) : p.leading ++ FoldStream.dst = SigWindow.dst := by
  rw [leading,List.length_eq_zero_iff.mp h.empty,List.nil_append]
  exact window_correct

theorem base_addrs (h : p.Fits) :
    dataBase p.runtime = 0xfe05f0 ∧ dataBase p.image = 0xfffa30 ∧
    p.image.data.length = 1488 := by
  have d : p.image.data.length = 1488 := LzSg.data_length
  refine ⟨?_,?_,d⟩
  · rw [dataBase,(p.lengths h).2.1]; rfl
  · rw [dataBase,d]; rfl

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 12084+4*p.rest.length+p.extra.length := by
  have k : p.image.code.length = 4408 :=
    DpBoot.program_length (p.lengths h).1
  rw [Image.byteSize,k,(p.base_addrs h).2.2,h.words,h.empty]

theorem valid (h : p.Fits) : p.image.Valid ⟨2754⟩ layout69 := by
  refine ⟨by rw [p.byteSize h,h.words,h.empty]; decide,?_,by decide⟩
  intro b mem
  simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rw [(p.base_addrs h).2.1] <;> decide

theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : DpBoot.clear a.toNat block.length = true) : CodeAt p.image a block :=
  DpBoot.code_at h lo

theorem lift_hi {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (hi : 0x260c ≤ a.toNat) : CodeAt p.image a block :=
  p.lift_at h (DpBoot.clear_of_ge _ hi)

theorem unrank_tail_at (h : p.Fits) :
    CodeAt p.image 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]
    exact hb
  have ht := wots_tail (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots + BitVec.ofNat 64 (4 * 53) = 0x1e94#64 := by
    decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
    rw [p.image_eq]
    exact ht
  exact p.lift_at hcode (by decide)

/-- Yukon R-w2+: the 4 words after `hlpEmitVar` (0x1ec0) hold twins words 87..89 and `j 0x2680`. -/
theorem unrank_pad_at (h : p.Fits) :
    CodeAt p.image 0x1ec0 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]
    exact hb
  have ht := wots_pad (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots + BitVec.ofNat 64 (4 * 64) = 0x1ec0#64 := by
    decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1ec0 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
    rw [p.image_eq]
    exact ht
  exact p.lift_at hcode (by decide)

theorem old_front (h : p.Fits) : CodeAt p.runtime mainEntry Sr.UO.offerPre := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have body : CodeAt p.runtime mainEntry p.body :=
    main_code p.body (p.extra ++ Lower.books) hb
  have full := CodeAt.sub body 0 Sr.UO.offerPre.length (by simp [Parts.body,wotsBody])
  rw [List.drop_zero,Parts.body,wotsBody,List.take_left] at full
  exact full

theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime) :
    Sr.UO.Retry.Linked p.image := by
  have o := u.offers.1
  have w := o.unrank
  refine ⟨⟨⟨p.lift_at o.init (by decide),p.lift_at o.offer (by decide),
    p.lift_at o.word (by decide),⟨p.lift_at w.divmod_128_64 (by decide),
      p.lift_at w.unrank_wots (by decide),p.lift_at w.unrank_half (by decide)⟩⟩,
      p.lift_at u.offers.2 (by decide)⟩,p.lift_at u.entry (by decide),
    p.lift_at u.chains (by decide),p.lift_at u.d0 (by decide),p.lift_at u.d8 (by decide),p.lift_at u.mid (by decide),
    p.lift_at u.start (by decide),p.lift_at u.stop (by decide),p.lift_at u.hit (by decide),
    p.lift_at u.again (by decide),p.lift_at u.won (by decide),p.lift_at u.lost (by decide),?_⟩
  have front := p.lift_at (p.old_front h) (by decide)
  have hit : CodeAt p.image Sr.UO.hitPC [0x5480006f#32] := CodeAt.sub front 90 1 (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5480006f#32] := CodeAt.sub front 91 1 (by decide)
  intro s
  exact ⟨fun atHit => Sr.UO.Retry.jump hit 0x548 rfl atHit,
    fun atFail => Sr.UO.Retry.jump fail 0x548 rfl atFail⟩

theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x3500) : Lower.At p.image 0x3500 := by
  have f := u.folds
  have q := u.search
  refine ⟨⟨⟨fun l => p.lift_at (f.fold l) ?_,fun l => p.lift_at (f.ret l) ?_,
    p.lift_at f.bank (by decide),p.lift_at f.mid (by decide),p.lift_at f.hole (by decide)⟩,p.lift_at f.flush (by decide),p.lift_at f.done (by decide)⟩,
    ⟨⟨p.lift_at q.enter (by decide),p.lift_at q.body (by decide),p.lift_at q.sort (by decide)⟩,
      p.lift_retry h q.retry,p.lift_at q.stub (by decide),p.lift_at q.tr (by decide),p.lift_at q.tr2 (by decide)⟩,
    p.lift_at u.init (by decide),p.lift_at u.call (by decide),p.lift_at u.cache (by decide),
    p.lift_at u.args (by decide),p.lift_at u.top (by decide),p.lift_at u.walk (by decide),
    p.lift_at u.hop (by decide),p.lift_at u.miss (by decide)⟩
  all_goals fin_cases l <;> decide

theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l := by
  refine ⟨p.lift_at u.core (by decide),
    p.lift_at u.fixed (by decide),p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide),p.lift_at u.pad (by decide),p.lift_at u.start (by decide),
    p.lift_at u.reset (by decide),p.lift_at u.arg (by decide),p.lift_at u.scatCall (by decide),
    p.lift_at u.scatH (by decide),p.lift_at u.move (by decide),p.lift_at u.next (by decide),
    p.lift_at u.done (by decide)⟩

theorem params_at (h : p.Fits) (l : Fin 4) : CodeAt p.image (pc l) (params l) := by
  have hp : CodeAt p.image 0x1444 DpBoot.layerParams := DpBoot.layerParams_at (p.lengths h).1
  fin_cases l
  · exact CodeAt.sub hp 0 4 (by decide)
  · exact CodeAt.sub hp 4 4 (by decide)
  · exact CodeAt.sub hp 8 4 (by decide)
  · exact CodeAt.sub hp 12 4 (by decide)

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower,p.lift_hi u.route (by decide),p.lift_hi u.picker (by decide),
    p.lift_at u.children (by decide),fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_hi (u.lowerExit l) ?_,p.lift_at u.first (by decide),
    p.lift_hi u.extraCode (by decide),p.lift_hi u.moved (by decide),p.lift_at u.entry (by decide),p.lift_at u.beginAt (by decide),
    p.lift_hi u.rest (by decide)⟩
  fin_cases l <;> decide

/-- Yukon R-t1: the selector's words that the lower search's twins check runs. -/
theorem visitLoad_at (h : p.Fits) : CodeAt p.image 0x38e8 Sr.TopE.Select.visitLoad := by
  have sub := CodeAt.sub (p.link h).moved 24 2 h.sites.size
  rw [h.sites.load] at sub
  exact sub

theorem sel_at (h : p.Fits) : Sr.UO.Retry.Twins.Sel p.image := by
  obtain ⟨link,ret,fail,_⟩ := Sr.TopE.Select.linkW (base := 0x3428) (p.visitLoad_at h) (p.link h).picker
  have sub := CodeAt.sub (p.link h).moved 19 3 (by have := h.sites.size; omega)
  rw [h.sites.last] at sub
  exact ⟨sub,link,ret,fail⟩

theorem sharedInit_at (h : p.Fits) : Lower.SharedInit p.image :=
  ⟨(p.link h).lower.call,(p.link h).lower.rest,(p.sel_at h).initSite⟩

/-- Yukon S-Lb: the cashed words, the first 306 words of the fold hole (`LowerAt.hole`). -/
theorem cash_at (h : p.Fits) : CodeAt p.image 0x2b40 Survive.Link.cashWords :=
  (p.link h).lower.folds.hole

theorem disp_at (h : p.Fits) : CodeAt p.image 0x3414 Sr.Packed.dispCode :=
  (p.link h).lower.hop

/-- Yukon P5a (ours): shared `leftBodyP5` (0x3f9c), `indexSubCode` (0x3fbc), `pubSubCode` (0x36e8),
`twinsUnpack` (0x36a4), and relocated `ownerCode` holes (`ownerW`, `ownerC`, `ownerS1`, `ownerS2`). -/
theorem leftBody_at (h : p.Fits) : CodeAt p.image 0x3f9c Sr.TopE.Select.leftBodyP5 := by
  have r := CodeAt.sub (p.link h).rest 398 22 (by have := h.words; omega)
  rw [h.r5] at r; exact r

theorem switch_at (h : p.Fits) : Sr.C18.Switch p.image := by
  have r := CodeAt.sub (p.link h).rest 325 2 (by have := h.words; omega)
  rw [h.sw] at r
  exact ⟨r,(p.link h).first⟩

theorem lane_at (h : p.Fits) : CodeAt p.image 0x3e14 FtsSignP.laneTest := by
  have r := CodeAt.sub (p.link h).rest 300 1 (by have := h.words; omega)
  rw [h.test] at r
  exact r

theorem syn_at (h : p.Fits) : CodeAt p.image 0x3e18 FtsSignP.prepSyn := by
  have r := CodeAt.sub (p.link h).rest 301 24 (by have := h.words; omega)
  rw [h.syn] at r
  exact r

theorem indexSub_at (h : p.Fits) : CodeAt p.image 0x3fbc Sr.Packed.indexSubCode :=
  CodeAt.sub (p.leftBody_at h) 8 14 (by decide)

theorem twinsUnpack_at (h : p.Fits) : CodeAt p.image 0x36a4 Sr.TopE.Select.twinsUnpack :=
  (p.sel_at h).link.unpack

theorem pubSub_at (h : p.Fits) : CodeAt p.image 0x36e8 Sr.Packed.pubSubCode := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 176 19 (by change _ ≤ 198; decide)

theorem ownerW_at (h : p.Fits) : CodeAt p.image 0x33a4 Sr.C18.ownerHoleW :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 114 28 (by decide)) (by decide)

theorem ownerC_at (h : p.Fits) : CodeAt p.image 0x3a6c Sr.TopE.Select.Fallback.C18.ownerHoleC := by
  have r := CodeAt.sub (p.link h).rest 66 29 (by have := h.words; omega)
  rw [h.r6] at r; exact r

theorem ownerS1_at (h : p.Fits) : CodeAt p.image 0x34b8 Sr.TopE.Select.ownerHoleS1 :=
  CodeAt.sub (p.sel_at h).link.code 36 15 (by decide)

theorem ownerS2_at (h : p.Fits) : CodeAt p.image 0x3734 Sr.TopE.Select.ownerHoleS2 := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 195 3 (by change _ ≤ 198; decide)

/-- Yukon R-p1, C18, P5a: the walk's put at 0x3350 (words 93..141 of the walk at 0x31dc, xp = 7). -/
theorem put_at (h : p.Fits) : Sr.Packed.PutG p.image 0x3350 0x3388 11 :=
  Sr.C18.put_sg (p.link h).lower.walk (p.switch_at h) (CodeAt.sub (p.cash_at h) 183 24 (by decide)) (p.link h).lower.search.stub (p.indexSub_at h) (p.pubSub_at h)

/-- Yukon C18: the grid's way into the put (x1 = 0x3388, `j 0x3350`). -/
theorem tr_at (h : p.Fits) : CodeAt p.image 0x26e0 Sr.C18.sgTr :=
  (p.link h).lower.search.tr

/-- Yukon R-b0, R-h2: the books generator's three pieces, from the signer's rest words. -/
theorem bgen_at (h : p.Fits) : CodeAt p.image 0x266c Lz.bEnd := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 24 5 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 24).take 5 = Lz.bEnd by decide] at r
  exact r

/-- Yukon R3B (ours): the shared buffer init, called by the top loop's set-up and the leaf callers. -/
theorem init_at (h : p.Fits) : CodeAt p.image
    ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.initPC ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole := by
  have r := CodeAt.sub (p.link h).rest 1284 20 (by have := h.words; omega)
  rw [h.r4] at r
  exact r

theorem bR1_at (h : p.Fits) : CodeAt p.image 0x3ce8 Lz.bR1 := by
  have r := CodeAt.sub (p.link h).rest 225 1 (by have := h.words; omega)
  rw [h.r1] at r
  exact r

theorem bEnd_at (h : p.Fits) : CodeAt p.image 0x3bb8 Lz.bR1End := by
  have r := CodeAt.sub (p.link h).rest 149 14 (by have := h.words; omega)
  rw [h.rEnd] at r
  exact r

theorem dispatch_at (h : p.Fits) : CodeAt p.image 0x3ba4 Sr.TopE.Select.buildDispatch := by
  have r := CodeAt.sub (p.link h).rest 144 5 (by have := h.words; omega)
  rw [h.rOut] at r
  exact r

theorem bR2_at (h : p.Fits) : CodeAt p.image 0x4be4 Lz.bR2 := by
  have r := CodeAt.sub (p.link h).rest 1184 14 (by have := h.words; omega)
  rw [h.r2] at r
  exact r

/-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): the generator's pieces `bP` (0x40ec) and `bL` (0x28b0). -/
theorem bP_at (h : p.Fits) : CodeAt p.image 0x40e8 Lz.bP := by
  have r := CodeAt.sub (p.link h).rest 481 10 (by have := h.words; omega)
  rw [h.r3] at r
  exact r

/-- Yukon S-Wb: the 85 words at 0x27dc (grid block, `Lz.bT`, `Lz.rtCode`, nops), bank words 56.. -/
theorem wb_at (h : p.Fits) : CodeAt p.image 0x27dc ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb :=
  CodeAt.sub (p.link h).lower.folds.bank 56 85 (by decide)

theorem ownerA1_at (h : p.Fits) : CodeAt p.image 0x27b8 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1 :=
  CodeAt.sub (p.link h).lower.folds.bank 47 9 (by decide)

theorem ownerA2_at (h : p.Fits) : CodeAt p.image 0x295c ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2 :=
  CodeAt.sub (p.link h).lower.folds.bank 152 46 (by decide)

theorem rt_at (h : p.Fits) : CodeAt p.image 0x28c4 Lz.rtCode := by
  have r := CodeAt.sub (p.wb_at h) 58 20 (by decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 58).take 20 = Lz.rtCode by decide] at r
  exact r

theorem bT_at (h : p.Fits) : CodeAt p.image 0x28b0 Lz.bT := by
  have r := CodeAt.sub (p.wb_at h) 53 5 (by decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 53).take 5 = Lz.bT by decide] at r
  exact r

theorem lift_guard (u : Sr.UO.Guard.PreBlocks p.runtime) : Sr.UO.Guard.PreBlocks p.image :=
  ⟨p.lift_at u.loop (by decide),p.lift_at u.merge (by decide),p.lift_at u.setup (by decide)⟩

theorem layout (h : p.Fits) : Keygen.Table (dataBase p.runtime) ∧
    dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := by
  rw [p.image_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2

theorem data_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Ntt.data (dataBase p.runtime) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d, loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
    Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩

open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)

theorem read_initial (above : 0x100000 ≤ dataBase im)
    (sz : dataBase im+im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk,msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  have bound : base+im.data.length = 2^24 := sz
  change 0x100000 ≤ base at above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)),?_,?_⟩
  · simp only [c,b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base+8*j)).toNat := by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8*i)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by
      simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)

shrincs_block bootBlock := symRun {} boot 0x3958#64 3

theorem boot_pad (h : p.Fits) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image) :
    DpBoot.Blank (initialState sub .sign (sk,msg)) := by
  intro i li ui
  let a := dataSt (dataBase p.image) p.image.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w (dataBase p.image)) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨_,base,len⟩ := p.base_addrs h
  rw [init]
  let q := w i
  have eq : q.toNat = i := bv_ofNat_toNat_of_lt (by omega)
  change c.getMem q = _
  refine (load_ne b 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  exact load_ne initialMachine (dataBase p.image) _ _ q rfl
    (by rw [base,len]; decide) (.inl (by rw [base]; omega))

theorem boot_gap (h : p.Fits) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image) :
    ∀ q : Word, 0xff2970 ≤ q.toNat → (q.toNat < 0xfffa30 ∨ 0x1000000 ≤ q.toNat) →
      (initialState sub .sign (sk,msg)).getMem q = 0#64 := by
  intro q lq hq
  let a := dataSt (dataBase p.image) p.image.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w (dataBase p.image)) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨_,base,len⟩ := p.base_addrs h
  rw [init]
  change c.getMem q = _
  refine (load_ne b 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  exact load_ne initialMachine (dataBase p.image) _ _ q rfl
    (by rw [base,len]; decide)
    (hq.elim (fun lt => .inl (by rw [base]; omega)) (fun ge => .inr (by rw [base,len]; omega)))

theorem boot_tail (h : p.Fits) (hp : s.pc = 0x13dc) :
    ∃ t, Steps p.image s 6 6 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have bank : CodeAt p.image 0x13dc DpBoot.bank := DpBoot.bank_at (p.lengths h).1
  have h1 : CodeAt p.image 0x13dc [0x4480006f#32] := CodeAt.sub bank 0 1 (by decide)
  have first : Steps p.image s 1 1 (s.setPC mainEntry) := Sr.UO.Retry.jump h1 0x448 rfl hp
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (p.lift_at (p.old_front h) (by decide)) 0 1 (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x1a88 rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x3958) rfl trivial
  exact ⟨_,((first.trans next).trans last).trans run,rfl,rfl,rfl,rfl,fun _ => rfl⟩

abbrev preSteps := DpBoot.setupSteps + 8
abbrev preCycles := DpBoot.setupCycles + 8
abbrev generated : Nat × Nat := (0xfdf000,0x1000000)

def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) ∧
  RouteTabAt s

theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2.1 i hi),fun i hi => (fr _ ?_).trans (a.2.2.2 i hi)⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega

variable {sub : Submission} {sk : SecretKey} {msg : Message}

def leafBudget (l : Fin 4) (lf : Nat) (cached : Bool) :=
  (Fold91.Trace.Compact.price l (Fold91.Trace.first l lf) (Fold91.row91 l).size).cycles + 1 + 600 +
    if cached then 0 else
      (htN l - 1) * ((Fold91.total l (Fold91.row91 l).size).cycles + 1 + 1024 +
        if l.val % 2 = 0 then 1112 else 922)

theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then SFit.hit l else SFit.fresh l) := by
  rw [prices,leafBudget,Fold91.Trace.active_charge l hl,Fold91.leaf_charge]
  fin_cases l <;> first | contradiction | cases cached <;> decide

theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l ∧ s.getReg .x2 = 0xfa0000) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have run := starts_run (DpBoot.bank_at (p.lengths h).1) ((p.link h).transform l) (p.params_at h l) (p.layout h).1 (p.data_at h inp.1).1 hp.1
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  refine ⟨pos,stack.trans hp.2.symm,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
  · intro q hq
    apply fr
    simp [SFit.treeFrame,Lower.searchFrame,frame] at hq ⊢
    omega
  · rw [cyc]
    exact lower_room hl

theorem convert_driver_at : CodeAt p.image 0x1604 (NttBoot.driver 0xcf1ff06f#32) := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_driver p.body (p.extra ++ Lower.books)

/-- The packer's moved callees at 0x156c (Yukon X3). -/
theorem convert_tail_at : CodeAt p.image 0x156c ShrincsGolfCandidate.S2769.Machine.hlpPackTail := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_tail p.body (p.extra ++ Lower.books)

/-- The packer's `seg6` at 0x2550 (Yukon X4a; packer-tail move: Sikloon-btc, submission f21e2a3d). -/
theorem seg6_at (h : p.Fits) : CodeAt p.image 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6 :=
  DpBoot.seg6_at (p.lengths h).1

/-- The two pieces of the packer's last stage (Yukon X4b; packer-tail move: Sikloon-btc, submission f21e2a3d). -/
theorem seg5a_at (h : p.Fits) : CodeAt p.image 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a :=
  DpBoot.seg5a_at (p.lengths h).1

theorem seg5b_at (h : p.Fits) : CodeAt p.image 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b :=
  DpBoot.seg5b_at (p.lengths h).1

/-- The packer's stage 4 (Yukon X7; packer pieces: iwantaname21, submission 733dc9e1). -/
theorem seg45_at (h : p.Fits) : CodeAt p.image 0x1afc DpBoot.seg45Image :=
  DpBoot.seg45_at (p.lengths h).1

/-- Stage 3's dispatch pieces (Yukon X9; packer pieces: iwantaname21, submission 733dc9e1). -/
theorem dispA_at (h : p.Fits) : CodeAt p.image 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA :=
  DpBoot.dispA_at (p.lengths h).1

theorem dispB_at (h : p.Fits) : CodeAt p.image 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB :=
  DpBoot.dispB_at (p.lengths h).1

/-- The header's tail stub and the packer at 0x19dc (Yukon R-b; idea: iwantaname21, submission b2b61243). -/
theorem packStub_at (h : p.Fits) : CodeAt p.image 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub :=
  DpBoot.packStub_at (p.lengths h).1

theorem scatter_initial (h : p.Fits) (embeddedAt : CodeAt p.image 0x4df4 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = w (dataBase p.runtime) ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  obtain ⟨old,base,len⟩ := p.base_addrs h
  have bound : dataBase p.image+p.image.data.length = MEMORY_BYTES := by
    rw [base,len]; rfl
  obtain ⟨hp,sp,d,lo,hi,key,message⟩ :=
    read_initial (im:=p.image) (by rw [base]; decide) bound sub sk msg lay code
  rw [base] at sp d
  obtain ⟨u,m,y,su,hm,hy,up,ur,ud,uroute,um⟩ :=
    DpBoot.startup (im:=p.runtime) (pre:=p.leading) (p.lengths h).1 embeddedAt (p.bR1_at h) (CodeAt.sub (p.cash_at h) 190 17 (by decide)) (p.bEnd_at h) (p.bP_at h) (p.bR2_at h) (p.bgen_at h) (p.bT_at h) (p.rt_at h) p.convert_driver_at
      (p.leading_length h) (p.leading_decode h) hp sp (p.boot_pad h sub sk msg lay code) d
      (p.boot_gap h sub sk msg lay code)
  rw [← p.leading_suffix] at ud
  obtain ⟨a,ua,ap,ar,stack,x18,am⟩ := p.boot_tail h up
  have mem : MemEqOutside [generated] (initialState sub .sign (sk,msg)) a :=
    fun q hq => (am q).trans (um q hq)
  have low (q : Word) (hq : q.toNat < 0x100000) :
      a.getMem q = (initialState sub .sign (sk,msg)).getMem q :=
    mem q (by simp [generated]; omega)
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [old]
    change DataAt (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) _ _
    rw [List.append_assoc]
    exact fun i ii => (am _).trans (ud i ii)
  obtain ⟨ntt,ro,book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by rw [old]; exact ar.trans ur
  have input : p.Inputs a sk msg := by
    refine ⟨data,?_,?_,fun i ii => (am _).trans (uroute i ii)⟩
    · intro i ii
      exact (low _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii)
    · intro i ii
      exact (low _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii)
  exact ⟨a,m+6,y+6,su.trans ua,(Nat.add_le_add hm (by decide : 6 ≤ 8)),(Nat.add_le_add hy (by decide : 6 ≤ 8)),
    (by rw [old]; exact stack.trans ur),input,mem,top_scatter (DpBoot.bank_at (p.lengths h).1) (link.transform 3) (p.params_at h 3) (p.layout h).1 ntt ro
    (book 3) ap addr x18 _ ((low _ (by decide)).trans lo) ((low _ (by decide)).trans hi)⟩

private theorem keep_frame {frames : List (Nat × Nat)} {a : MachineState}
    (first : MemEqOutside [generated] s a) (last : MemEqOutside frames a t) :
    MemEqOutside (generated :: frames) s t := by
  intro q hq
  apply (last q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
  apply first
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hq _ (List.mem_cons_self ..)

def cacheSteps := preSteps + (steps 3+1+(12585569+3))

theorem initial_leaves (h : p.Fits) (embeddedAt : CodeAt p.image 0x4df4 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x3130 ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+SFit.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,_,_,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower (p.init_at h) pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,fr⟩,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

open ShrincsGolfCandidate.S2795.Machine.Specs

theorem driver_of_children (h : p.Fits) (hsp : 0xfa0000 ≤ sp.toNat)
    (children : Sr.TopE.Select.Children p.image 0x3428 0x3964 sp) : Lower.Driver p.image sp :=
  Sr.TopE.Select.signer (p.visitLoad_at h) (p.link h).picker (p.leftBody_at h) (p.dispatch_at h) (CodeAt.sub (p.link h).lower.search.body 0 3 (by decide))
    (CodeAt.sub (p.link h).lower.search.body 3 3 (by decide)) hsp children

theorem sparseTree_spec (h : p.Fits) (embeddedAt : CodeAt p.image 0x4df4 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3428 0x3964 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+1+(12585569+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x4110 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,_,inp,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower (p.init_at h) (p.disp_at h) (p.switch_at h) (p.indexSub_at h) (p.pubSub_at h) link.route pre (p.driver_of_children h (by decide) children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hm _) ?_
  rintro t z k ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  exact ⟨picked,fit,cache,p.inputs_keep h inp fr,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

end Parts
end ShrincsGolfCandidate.S2769.Machine.Survive.Starts

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Packed Retry
open Retry.Lower (W)
open ShrincsGolfCandidate.S2795.Machine.Specs

theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F+144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,width,lim,_,last⟩ := d.bounds
  simp [Lower.frame,UB,rootRange,Twins.ranges,Twins.cell,stateAddr]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
