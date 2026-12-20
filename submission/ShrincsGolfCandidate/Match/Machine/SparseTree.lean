-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): rest 3057 words, runtime 5732.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): `bgen_at` from the twins words; rest 3075 words.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): `Fits.r1`/`r2`, `bR1_at`/`bR2_at`; `bgen` is the 5-word end check; rest 3098 words, runtime 5750.
-- Modified 2026-12-19 (Yukon, R-t1: shared twins check): the selector is `codeW` with its exits to the dispatchers; `sel_at`; `driver_of_children` takes the dispatchers and sp ≥ 0xfa0000.
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): `Parts.Fits.bgen` and `bgen_at` (the books generator at 0x6a20, rest word 3093, passed to `DpBoot.startup`); the rest is 3140 words, the runtime 5815; the stored segment is 1872 bytes at 0xfff8b0.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): rest 3093 words, runtime 5768 words.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the lower search's cycle reserve is 104565; rest 3103 words, runtime 5778 words.
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): the runtime and the signer are 46 words shorter.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `Parts.Fits.disp` (the dispatcher's words in `rest`), `disp_at`, `put_at`, `hop_at`; `lift_lower` lifts `hop`; the searches get `disp_at`; `MsUSpec` asks sp ≥ 0xf91000.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): signer 5 words shorter (total 43138).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): signer 10 words shorter (total 43158).
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): signer 12 words shorter (total 43198).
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
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): `convert_tail_at` (new); the runtime and the signer are 31 words shorter.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): X1a part: the convert calls of layers 1..3 reach the 4-word heads at 0x1444 + 16 l; `Placed` takes the shared setup (0x1484), digits (0x149c) and return (0x1568); the old `convert_shared` block moved to TreeLeafFieldPrf; PiHiker's shared conversion entry (ConvShare, 2026-12-16) ported from our link W2b.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): `Parts.Inputs` also holds `RouteTabAt` (from `DpBoot.startup`, kept like the stored data: nothing at or above 0xfa0000 changes); the runtime has 6259 words (`rest` 3584), the stored segment 2720 bytes at 0xfff560; `generated` starts at 0xfdf000.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the signer image is 6,451 words (the generators overwrite dead runtime words, nothing is appended); `lift_at` needs the lifted block outside them (`DpBoot.clear`, by `decide`), `lift_hi` for blocks above 0x2550.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 6,760 words (RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) appended) with the 2,400-byte stored segment at 0xfff6a0.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 6,732 words (the loop of PR 996's generator appended) with the 3,024-byte stored segment at 0xfff430.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Use the compact read-only data layout. Load the twiddle center at offset 24152. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
-- Modified 2026-12-16 (Yukon, packed data): the signer starts from the packed data segment (5,040 bytes at 0xffec50); sizes, data base and the zero gap below it.
-- Modified 2026-12-16 (Yukon, two unpack passes): the packed data segment is 4,384 bytes at 0xffeee0; sizes, data base and the zero gap from the table base.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink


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

abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x3fb0+12*l.val+off)
abbrev commonPC (off : Nat := 0) := w (0x3fe0+off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then commonPC 304 else commonPC 100

def stub (l : Fin 4) (exitWord : BitVec 32) : List (BitVec 32) :=
  ![[0x00000993#32,0x02c00c6f#32,exitWord],
    [0x00100993#32,0x02000c6f#32,exitWord],
    [0x00200993#32,0x01400c6f#32,exitWord],
    [0x00300993#32,0x00800c6f#32,exitWord]] l

shrincs_block stub0 := symRun {} ((stub 0 0).take 2) 0x3fb0#64 2
shrincs_block stub1 := symRun {} ((stub 1 0).take 2) 0x3fbc#64 2
shrincs_block stub2 := symRun {} ((stub 2 0).take 2) 0x3fc8#64 2
shrincs_block stub3 := symRun {} ((stub 3 0).take 2) 0x3fd4#64 2

def launchCode : List (BitVec 32) :=
  [0x00050eb7#32,0xff3eb823#32,0xff8ebc23#32,0x00c99413#32,0x00140413#32,0x00098313#32,
   0x09300993#32,0x02030063#32,0x13b00993#32,0x00100293#32,0x00530a63#32,0x08d00993#32,
   0x00200293#32,0x00530463#32,0x0a600993#32,0xbc4fd0ef#32]

def convertCode : List (BitVec 32) :=
  [0x00050eb7#32,0xff0eb303#32,0x00431293#32,0x00001337#32,0x44430313#32,0x00530333#32,0x000300e7#32]

def resetCode : List (BitVec 32) := [0x00018413#32,0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2

def argsCode : List (BitVec 32) :=
  [0x00050eb7#32,0xff0eb303#32,0x20000513#32,0x00100293#32,0x00531463#32,0x40000513#32,
   0x12300593#32,0x02030063#32,0x27300593#32,0x00100293#32,0x00530a63#32,0x11800593#32,
   0x00200293#32,0x00530463#32,0x14900593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,
   0x00d406b3#32,0xf75fc0ef#32]

def cursorsCode : List (BitVec 32) :=
  [0x00050eb7#32,0xff0ebf03#32,0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x00100f93#32,
   0x01ff1663#32,0x0004e2b7#32,0x00006e37#32,0x03c38e33#32,0x01de0e33#32]

def advanceCode : List (BitVec 32) :=
  [0x00138393#32,0x00050eb7#32,0xff0eb303#32,0x01600293#32,0x00100e13#32,0x01c30a63#32,
   0x01200293#32,0x00300e13#32,0x01c30463#32,0x01500293#32,0xf2539ce3#32]

def epilogueCode : List (BitVec 32) := [0xff8ebc03#32,0x000c0067#32]

def commonCode : List (BitVec 32) :=
  launchCode ++ (convertCode ++ (resetCode ++ (argsCode ++ (cursorsCode ++ (TreeT.Scatter.code ++ (advanceCode ++ epilogueCode))))))

theorem commonCode_length : commonCode.length = 78 := rfl

abbrev topExitWord := 0x13c0006f#32
abbrev finishTop := 0xfa9fe06f#32

def dedup (exit : Fin 3 → BitVec 32) : List (BitVec 32) :=
  stub 0 (exit 0) ++ (stub 1 (exit 1) ++ (stub 2 (exit 2) ++ (stub 3 topExitWord ++ commonCode)))

theorem dedup_length (exit : Fin 3 → BitVec 32) : (dedup exit).length = 90 := rfl

structure Placed (im : Image) (l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCode
  ret : CodeAt im (coefPrfEntry+92) [0x00008067#32]
  conv : CodeAt im (coefConvertEntry l) (TreeField.shortHead l)
  fixed : CodeAt im 0x1484 TreeField.shortInit
  sharedDigit : CodeAt im 0x149c TreeField.conversionDigitCode
  back : CodeAt im 0x1568 [0x00008067#32]
  entry : CodeAt im (pc l) ((stub l 0).take 2)
  start : CodeAt im (commonPC 0) launchCode
  call : CodeAt im (commonPC 64) convertCode
  reset : CodeAt im (commonPC 92) resetCode
  arg : CodeAt im (commonPC 100) argsCode
  copy : CodeAt im (commonPC 180) cursorsCode
  move : CodeAt im (commonPC 224) TreeT.Scatter.code
  next : CodeAt im (commonPC 260) advanceCode
  epi : CodeAt im (commonPC 304) epilogueCode

variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}

def launchExtra (l : Fin 4) : Nat := ![11,14,17,18] l
def argsExtra (l : Fin 4) : Nat := ![12,16,18,19] l
def cursorsSteps (l : Fin 4) : Nat := ![9,11,9,9] l
def cursorsCycles (l : Fin 4) : Nat := ![12,14,12,12] l
def advanceExtra (l : Fin 4) : Nat := ![11,7,11,10] l

-- Helper blocks for launch (prologue, per-layer branch, call)
shrincs_block launchPro := symRun {} (launchCode.take 6) 0x3fe0#64 6
shrincs_block launchL0 := symRun {} ((launchCode.drop 6).take 2) 0x3ff8#64 2
shrincs_block launchL1a := symRun {} ((launchCode.drop 6).take 2) 0x3ff8#64 2
shrincs_block launchL1b := symRun {} ((launchCode.drop 8).take 3) 0x4000#64 3
shrincs_block launchL2b := symRun {} ((launchCode.drop 8).take 3) 0x4000#64 3
shrincs_block launchL2c := symRun {} ((launchCode.drop 11).take 3) 0x400c#64 3
shrincs_block launchL3c := symRun {} ((launchCode.drop 11).take 3) 0x400c#64 3
shrincs_block launchL3d := symRun {} ((launchCode.drop 14).take 1) 0x4018#64 1
shrincs_block launchCall := symRun {} (launchCode.drop 15) 0x401c#64 1

theorem launch_run (hc : Placed im l) (hp : s.pc = pc l) :
    ∃ t, Steps im s (launchExtra l) (launchExtra l) t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = commonPC 64 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      t.getMem 0x4fff0#64 = w l.val ∧ t.getMem 0x4fff8#64 = pc l 8 ∧
      RegsPreserved [.x1,.x5,.x6,.x8,.x19,.x24,.x29] s t ∧
      MemEqOutside [(0x4fff0,0x50000)] s t := by
  have stRun : ∃ u, Steps im s 2 2 u ∧ u.pc = commonPC 0 ∧ u.getReg .x19 = w l.val ∧
      u.getReg .x24 = pc l 8 ∧ RegsPreserved [.x19,.x24] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_sound stub0 hc.entry s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub1 hc.entry s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub2 hc.entry s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub3 hc.entry s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  obtain ⟨u,su,pu,u19,u24,ur,um⟩ := stRun
  have pro := symRun_sound launchPro (CodeAt.sub hc.start 0 6 (by decide)) u pu
    (by simp only [Result.obligs,launchPro.res,Oblig.all])
  let v := launchPro.res.toState u
  have pv : v.pc = 0x3ff8#64 := rfl
  have v6 : v.getReg .x6 = w l.val := by
    change u.getReg .x19 = w l.val; exact u19
  have v8 : v.getReg .x8 = TreeField.prfHeader l 0 := by
    change (u.getReg .x19 <<< 12) + 1#64 = _; rw [u19]; fin_cases l <;> decide
  have vm0 : v.getMem 0x4fff0#64 = w l.val := by
    rw [show v = launchPro.res.toState u from rfl,Result.toState,SymState.toState_getMem]
    simp only [launchPro.res,memEval,Addr.eval,E.eval,BinOp.eval]
    change (if 0x4fff0#64 = 0x4fff8#64 then u.getReg .x24 else if 0x4fff0#64 = 0x4fff0#64 then u.getReg .x19 else u.getMem 0x4fff0#64) = w l.val
    simp [u19]
  have vm8 : v.getMem 0x4fff8#64 = pc l 8 := by
    rw [show v = launchPro.res.toState u from rfl,Result.toState,SymState.toState_getMem]
    simp only [launchPro.res,memEval,Addr.eval,E.eval,BinOp.eval]
    change (if 0x4fff8#64 = 0x4fff8#64 then u.getReg .x24 else if 0x4fff8#64 = 0x4fff0#64 then u.getReg .x19 else u.getMem 0x4fff8#64) = pc l 8
    simp [u24]
  have vfr : MemEqOutside [(0x4fff0,0x50000)] u v := by
    intro q hq
    have hd : q.toNat < 0x4fff0 ∨ 0x50000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    rw [show v = launchPro.res.toState u from rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [launchPro.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> intro eq <;> subst q <;> simp only [Addr.eval,E.eval,BinOp.eval] at hd <;> revert hd <;> decide
  have vr : RegsPreserved [.x6,.x8,.x19,.x29] u v := SymState.regsPreserved rfl u _
  have mid : ∃ z k, k = launchExtra l - 9 ∧ Steps im v k k z ∧ z.pc = 0x401c#64 ∧
      z.getReg .x19 = w (TreeField.prfCalls l) ∧
      RegsPreserved [.x5,.x19] v z ∧ ∀ a, z.getMem a = v.getMem a := by
    fin_cases l
    · have r0 := symRun_sound launchL0 (CodeAt.sub hc.start 6 2 (by decide)) v pv trivial
      refine ⟨_,2,rfl,r0,?_,rfl,SymState.regsPreserved rfl v _,SymState.memEq_of_nil rfl v _⟩
      change (if v.getReg .x6 == 0#64 then 0x401c#64 else 0x4000#64) = 0x401c#64
      rw [v6]; rfl
    · have r0 := symRun_sound launchL1a (CodeAt.sub hc.start 6 2 (by decide)) v pv trivial
      let v1 := launchL1a.res.toState v
      have p0 : v1.pc = 0x4000#64 := by
        change (if v.getReg .x6 == 0#64 then 0x401c#64 else 0x4000#64) = 0x4000#64
        rw [v6]; rfl
      have r1 := symRun_sound launchL1b (CodeAt.sub hc.start 8 3 (by decide)) v1 p0 trivial
      have v1_6 : v1.getReg .x6 = w 1 := v6
      refine ⟨_,5,rfl,r0.trans r1,?_,rfl,
        (SymState.regsPreserved (clob := [.x5,.x19]) rfl v _).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v1 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (SymState.memEq_of_nil rfl v _ a)⟩
      change (if v1.getReg .x6 == 1#64 then 0x401c#64 else 0x400c#64) = 0x401c#64
      rw [v1_6]; rfl
    · have r0 := symRun_sound launchL1a (CodeAt.sub hc.start 6 2 (by decide)) v pv trivial
      let v1 := launchL1a.res.toState v
      have p0 : v1.pc = 0x4000#64 := by
        change (if v.getReg .x6 == 0#64 then 0x401c#64 else 0x4000#64) = 0x4000#64
        rw [v6]; rfl
      have r1 := symRun_sound launchL2b (CodeAt.sub hc.start 8 3 (by decide)) v1 p0 trivial
      let v2 := launchL2b.res.toState v1
      have v1_6 : v1.getReg .x6 = w 2 := v6
      have p1 : v2.pc = 0x400c#64 := by
        change (if v1.getReg .x6 == 1#64 then 0x401c#64 else 0x400c#64) = 0x400c#64
        rw [v1_6]; rfl
      have r2 := symRun_sound launchL2c (CodeAt.sub hc.start 11 3 (by decide)) v2 p1 trivial
      have v2_6 : v2.getReg .x6 = w 2 := v1_6
      refine ⟨_,8,rfl,(r0.trans r1).trans r2,?_,rfl,
        ((SymState.regsPreserved (clob := [.x5,.x19]) rfl v _).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v1 _) (by decide) (by decide)).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v2 _) (by decide) (by decide),
        fun a => ((SymState.memEq_of_nil rfl v2 _ a).trans (SymState.memEq_of_nil rfl v1 _ a)).trans (SymState.memEq_of_nil rfl v _ a)⟩
      change (if v2.getReg .x6 == 2#64 then 0x401c#64 else 0x4018#64) = 0x401c#64
      rw [v2_6]; rfl
    · have r0 := symRun_sound launchL1a (CodeAt.sub hc.start 6 2 (by decide)) v pv trivial
      let v1 := launchL1a.res.toState v
      have p0 : v1.pc = 0x4000#64 := by
        change (if v.getReg .x6 == 0#64 then 0x401c#64 else 0x4000#64) = 0x4000#64
        rw [v6]; rfl
      have r1 := symRun_sound launchL2b (CodeAt.sub hc.start 8 3 (by decide)) v1 p0 trivial
      let v2 := launchL2b.res.toState v1
      have v1_6 : v1.getReg .x6 = w 3 := v6
      have p1 : v2.pc = 0x400c#64 := by
        change (if v1.getReg .x6 == 1#64 then 0x401c#64 else 0x400c#64) = 0x400c#64
        rw [v1_6]; rfl
      have r2 := symRun_sound launchL3c (CodeAt.sub hc.start 11 3 (by decide)) v2 p1 trivial
      let v3 := launchL3c.res.toState v2
      have v2_6 : v2.getReg .x6 = w 3 := v1_6
      have p2 : v3.pc = 0x4018#64 := by
        change (if v2.getReg .x6 == 2#64 then 0x401c#64 else 0x4018#64) = 0x4018#64
        rw [v2_6]; rfl
      have r3 := symRun_sound launchL3d (CodeAt.sub hc.start 14 1 (by decide)) v3 p2 trivial
      refine ⟨_,9,rfl,((r0.trans r1).trans r2).trans r3,rfl,rfl,
        (((SymState.regsPreserved (clob := [.x5,.x19]) rfl v _).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v1 _) (by decide) (by decide)).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v2 _) (by decide) (by decide)).trans (c := [.x5,.x19])
          (SymState.regsPreserved (clob := [.x5,.x19]) rfl v3 _) (by decide) (by decide),
        fun a => (((SymState.memEq_of_nil rfl v3 _ a).trans (SymState.memEq_of_nil rfl v2 _ a)).trans
          (SymState.memEq_of_nil rfl v1 _ a)).trans (SymState.memEq_of_nil rfl v _ a)⟩
  obtain ⟨z,k,hk,vz,pz,z19,zr,zm⟩ := mid
  have cl := symRun_sound launchCall (CodeAt.sub hc.start 15 1 (by decide)) z pz trivial
  let t := launchCall.res.toState z
  have tr : RegsPreserved [.x1] z t := SymState.regsPreserved rfl z _
  have tm : ∀ a, t.getMem a = z.getMem a := SymState.memEq_of_nil rfl z _
  refine ⟨t,(((su.trans pro).trans vz).trans cl).of_eq (by rw [hk]; fin_cases l <;> rfl) (by rw [hk]; fin_cases l <;> rfl),
    rfl,rfl,(tr _ (by decide)).trans ((zr _ (by decide)).trans v8),(tr _ (by decide)).trans z19,
    (tm _).trans ((zm _).trans vm0),(tm _).trans ((zm _).trans vm8),
    (((ur.trans (c := [.x6,.x8,.x19,.x24,.x29]) vr (by decide) (by decide)).trans (c := [.x5,.x6,.x8,.x19,.x24,.x29]) zr (by decide) (by decide)).trans (c := [.x1,.x5,.x6,.x8,.x19,.x24,.x29]) tr (by decide) (by decide)),
    fun a ha => (tm a).trans ((zm a).trans ((vfr a ha).trans (um a)))⟩

shrincs_block convBlock := symRun {} convertCode 0x4020#64 7

theorem convert_call (hc : Placed im l) (hp : s.pc = commonPC 64)
    (slotL : s.getMem 0x4fff0#64 = w l.val) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = coefConvertEntry l ∧ t.getReg .x1 = commonPC 92 ∧
      RegsPreserved [.x1,.x5,.x6,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r := symRun_sound convBlock hc.call s hp
    (by simp only [Result.obligs,convBlock.res,Oblig.all])
  refine ⟨_,r,?_,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  simp only [convBlock.res,E.eval,BinOp.eval,slotL]
  fin_cases l <;> decide

shrincs_block argsPro := symRun {} (argsCode.take 2) 0x4044#64 2
shrincs_block argsEpi := symRun {} (argsCode.drop 15) 0x4080#64 5
shrincs_block argsA0 := symRun {} ((argsCode.drop 2).take 3) 0x404c#64 3
shrincs_block argsA1 := symRun {} ((argsCode.drop 5).take 1) 0x4058#64 1
shrincs_block argsB0 := symRun {} ((argsCode.drop 6).take 2) 0x405c#64 2
shrincs_block argsB1 := symRun {} ((argsCode.drop 8).take 3) 0x4064#64 3
shrincs_block argsB2 := symRun {} ((argsCode.drop 11).take 3) 0x4070#64 3
shrincs_block argsB3 := symRun {} ((argsCode.drop 14).take 1) 0x407c#64 1

theorem ntt_call (hc : Placed im l) (hp : s.pc = commonPC 100)
    (slotL : s.getMem 0x4fff0#64 = w l.val)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s (argsExtra l) (argsExtra l) t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = commonPC 180 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x12,.x13,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pro := symRun_sound argsPro (CodeAt.sub hc.arg 0 2 (by decide)) s hp
    (by simp only [Result.obligs,argsPro.res,Oblig.all])
  let u := argsPro.res.toState s
  have u6 : u.getReg .x6 = w l.val := by
    change s.getMem 0x4fff0#64 = w l.val; exact slotL
  have ur : RegsPreserved [.x6,.x29] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have mid : ∃ v k, k = argsExtra l - 7 ∧ Steps im u k k v ∧ v.pc = 0x4080#64 ∧
      v.getReg .x10 = w (size l) ∧ v.getReg .x11 = w (D l) ∧
      RegsPreserved [.x5,.x10,.x11] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    fin_cases l
    · have ra := symRun_sound argsA0 (CodeAt.sub hc.arg 2 3 (by decide)) u rfl trivial
      let u1 := argsA0.res.toState u
      have pa : u1.pc = 0x405c#64 := by
        change (if u.getReg .x6 != 1#64 then 0x405c#64 else 0x4058#64) = 0x405c#64
        rw [u6]; rfl
      have rb := symRun_sound argsB0 (CodeAt.sub hc.arg 6 2 (by decide)) u1 pa trivial
      have u1_6 : u1.getReg .x6 = w 0 := u6
      refine ⟨_,5,rfl,ra.trans rb,?_,rfl,rfl,
        (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u _).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u1 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (SymState.memEq_of_nil rfl u _ a)⟩
      change (if u1.getReg .x6 == 0#64 then 0x4080#64 else 0x4064#64) = 0x4080#64
      rw [u1_6]; rfl
    · have ra := symRun_sound argsA0 (CodeAt.sub hc.arg 2 3 (by decide)) u rfl trivial
      let u1 := argsA0.res.toState u
      have pa : u1.pc = 0x4058#64 := by
        change (if u.getReg .x6 != 1#64 then 0x405c#64 else 0x4058#64) = 0x4058#64
        rw [u6]; rfl
      have ra1 := symRun_sound argsA1 (CodeAt.sub hc.arg 5 1 (by decide)) u1 pa trivial
      let u2 := argsA1.res.toState u1
      have rb0 := symRun_sound argsB0 (CodeAt.sub hc.arg 6 2 (by decide)) u2 rfl trivial
      let u3 := argsB0.res.toState u2
      have u2_6 : u2.getReg .x6 = w 1 := u6
      have pb0 : u3.pc = 0x4064#64 := by
        change (if u2.getReg .x6 == 0#64 then 0x4080#64 else 0x4064#64) = 0x4064#64
        rw [u2_6]; rfl
      have rb1 := symRun_sound argsB1 (CodeAt.sub hc.arg 8 3 (by decide)) u3 pb0 trivial
      have u3_6 : u3.getReg .x6 = w 1 := u2_6
      refine ⟨_,9,rfl,((ra.trans ra1).trans rb0).trans rb1,?_,rfl,rfl,
        (((SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u _).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u1 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u2 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u3 _) (by decide) (by decide),
        fun a => (((SymState.memEq_of_nil rfl u3 _ a).trans (SymState.memEq_of_nil rfl u2 _ a)).trans
          (SymState.memEq_of_nil rfl u1 _ a)).trans (SymState.memEq_of_nil rfl u _ a)⟩
      change (if u3.getReg .x6 == 1#64 then 0x4080#64 else 0x4070#64) = 0x4080#64
      rw [u3_6]; rfl
    · have ra := symRun_sound argsA0 (CodeAt.sub hc.arg 2 3 (by decide)) u rfl trivial
      let u1 := argsA0.res.toState u
      have pa : u1.pc = 0x405c#64 := by
        change (if u.getReg .x6 != 1#64 then 0x405c#64 else 0x4058#64) = 0x405c#64
        rw [u6]; rfl
      have rb0 := symRun_sound argsB0 (CodeAt.sub hc.arg 6 2 (by decide)) u1 pa trivial
      let u2 := argsB0.res.toState u1
      have u1_6 : u1.getReg .x6 = w 2 := u6
      have pb0 : u2.pc = 0x4064#64 := by
        change (if u1.getReg .x6 == 0#64 then 0x4080#64 else 0x4064#64) = 0x4064#64
        rw [u1_6]; rfl
      have rb1 := symRun_sound argsB1 (CodeAt.sub hc.arg 8 3 (by decide)) u2 pb0 trivial
      let u3 := argsB1.res.toState u2
      have u2_6 : u2.getReg .x6 = w 2 := u1_6
      have pb1 : u3.pc = 0x4070#64 := by
        change (if u2.getReg .x6 == 1#64 then 0x4080#64 else 0x4070#64) = 0x4070#64
        rw [u2_6]; rfl
      have rb2 := symRun_sound argsB2 (CodeAt.sub hc.arg 11 3 (by decide)) u3 pb1 trivial
      have u3_6 : u3.getReg .x6 = w 2 := u2_6
      refine ⟨_,11,rfl,((ra.trans rb0).trans rb1).trans rb2,?_,rfl,rfl,
        (((SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u _).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u1 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u2 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u3 _) (by decide) (by decide),
        fun a => (((SymState.memEq_of_nil rfl u3 _ a).trans (SymState.memEq_of_nil rfl u2 _ a)).trans
          (SymState.memEq_of_nil rfl u1 _ a)).trans (SymState.memEq_of_nil rfl u _ a)⟩
      change (if u3.getReg .x6 == 2#64 then 0x4080#64 else 0x407c#64) = 0x4080#64
      rw [u3_6]; rfl
    · have ra := symRun_sound argsA0 (CodeAt.sub hc.arg 2 3 (by decide)) u rfl trivial
      let u1 := argsA0.res.toState u
      have pa : u1.pc = 0x405c#64 := by
        change (if u.getReg .x6 != 1#64 then 0x405c#64 else 0x4058#64) = 0x405c#64
        rw [u6]; rfl
      have rb0 := symRun_sound argsB0 (CodeAt.sub hc.arg 6 2 (by decide)) u1 pa trivial
      let u2 := argsB0.res.toState u1
      have u1_6 : u1.getReg .x6 = w 3 := u6
      have pb0 : u2.pc = 0x4064#64 := by
        change (if u1.getReg .x6 == 0#64 then 0x4080#64 else 0x4064#64) = 0x4064#64
        rw [u1_6]; rfl
      have rb1 := symRun_sound argsB1 (CodeAt.sub hc.arg 8 3 (by decide)) u2 pb0 trivial
      let u3 := argsB1.res.toState u2
      have u2_6 : u2.getReg .x6 = w 3 := u1_6
      have pb1 : u3.pc = 0x4070#64 := by
        change (if u2.getReg .x6 == 1#64 then 0x4080#64 else 0x4070#64) = 0x4070#64
        rw [u2_6]; rfl
      have rb2 := symRun_sound argsB2 (CodeAt.sub hc.arg 11 3 (by decide)) u3 pb1 trivial
      let u4 := argsB2.res.toState u3
      have u3_6 : u3.getReg .x6 = w 3 := u2_6
      have pb2 : u4.pc = 0x407c#64 := by
        change (if u3.getReg .x6 == 2#64 then 0x4080#64 else 0x407c#64) = 0x407c#64
        rw [u3_6]; rfl
      have rb3 := symRun_sound argsB3 (CodeAt.sub hc.arg 14 1 (by decide)) u4 pb2 trivial
      refine ⟨_,12,rfl,(((ra.trans rb0).trans rb1).trans rb2).trans rb3,rfl,rfl,rfl,
        ((((SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u _).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u1 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u2 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u3 _) (by decide) (by decide)).trans (c := [.x5,.x10,.x11])
          (SymState.regsPreserved (clob := [.x5,.x10,.x11]) rfl u4 _) (by decide) (by decide),
        fun a => ((((SymState.memEq_of_nil rfl u4 _ a).trans (SymState.memEq_of_nil rfl u3 _ a)).trans
          (SymState.memEq_of_nil rfl u2 _ a)).trans (SymState.memEq_of_nil rfl u1 _ a)).trans (SymState.memEq_of_nil rfl u _ a)⟩
  obtain ⟨v,k,hk,uv,pv,v10,v11,vr,vm⟩ := mid
  have epi := symRun_sound argsEpi (CodeAt.sub hc.arg 15 5 (by decide)) v pv trivial
  let t := argsEpi.res.toState v
  have tr : RegsPreserved [.x1,.x12,.x13] v t := SymState.regsPreserved rfl v _
  have tm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have eq13 : t.getReg .x13 = w (ro+Ntt.twiddleOffset) := by
    have v8 : v.getReg .x8 = w ro := (vr _ (by decide)).trans ((ur _ (by decide)).trans base)
    change v.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset)
    rw [v8,w,w,bv_ofNat_add]
  have eq12 : t.getReg .x12 = w j := by
    change v.getReg .x7 = w j
    exact (vr _ (by decide)).trans ((ur _ (by decide)).trans idx)
  refine ⟨t,((pro.trans uv).trans epi).of_eq (by rw [hk]; fin_cases l <;> rfl) (by rw [hk]; fin_cases l <;> rfl),
    rfl,rfl,(tr _ (by decide)).trans v10,(tr _ (by decide)).trans v11,eq12,eq13,
    (ur.trans (c := [.x5,.x6,.x10,.x11,.x29]) vr (by decide) (by decide)).trans tr (by decide) (by decide),
    fun a => (tm a).trans ((vm a).trans (um a))⟩

shrincs_block curPro := symRun {} (cursorsCode.take 7) 0x4094#64 7
shrincs_block curL1 := symRun {} ((cursorsCode.drop 7).take 2) 0x40b0#64 2
shrincs_block curTail := symRun {} (cursorsCode.drop 9) 0x40b8#64 2

theorem copy_base (hc : Placed im l) (hp : s.pc = commonPC 180)
    (slotL : s.getMem 0x4fff0#64 = w l.val) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s (cursorsSteps l) (cursorsCycles l) t ∧ t.pc = commonPC 224 ∧
      t.getReg .x6 = w 0x48000 ∧ t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pro := symRun_sound curPro (CodeAt.sub hc.copy 0 7 (by decide)) s hp
    (by simp only [Result.obligs,curPro.res,Oblig.all])
  let u := curPro.res.toState s
  have u30 : u.getReg .x30 = w l.val := by
    change s.getMem 0x4fff0#64 = w l.val; exact slotL
  have mid : ∃ v k, k = (if l.val = 1 then 2 else 0) ∧ Steps im u k k v ∧ v.pc = 0x40b8#64 ∧
      v.getReg .x5 = w (ptr (size l)) ∧ v.getReg .x28 = w (24 * size l) ∧
      RegsPreserved [.x5,.x28] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    fin_cases l
    · exact ⟨u,0,rfl,Steps.refl _,by change (if u.getReg .x30 != 1#64 then 0x40b8#64 else 0x40b0#64) = 0x40b8#64; rw [u30]; rfl,
        rfl,rfl,RegsPreserved.refl _ u,fun _ => rfl⟩
    · have pu : u.pc = 0x40b0#64 := by
        change (if u.getReg .x30 != 1#64 then 0x40b8#64 else 0x40b0#64) = 0x40b0#64; rw [u30]; rfl
      have rl := symRun_sound curL1 (CodeAt.sub hc.copy 7 2 (by decide)) u pu trivial
      exact ⟨_,2,rfl,rl,rfl,rfl,rfl,SymState.regsPreserved rfl u _,SymState.memEq_of_nil rfl u _⟩
    · exact ⟨u,0,rfl,Steps.refl _,by change (if u.getReg .x30 != 1#64 then 0x40b8#64 else 0x40b0#64) = 0x40b8#64; rw [u30]; rfl,
        rfl,rfl,RegsPreserved.refl _ u,fun _ => rfl⟩
    · exact ⟨u,0,rfl,Steps.refl _,by change (if u.getReg .x30 != 1#64 then 0x40b8#64 else 0x40b0#64) = 0x40b8#64; rw [u30]; rfl,
        rfl,rfl,RegsPreserved.refl _ u,fun _ => rfl⟩
  obtain ⟨v,k,hk,uv,pv,v5,v28,vr,vm⟩ := mid
  have tl := symRun_sound curTail (CodeAt.sub hc.copy 9 2 (by decide)) v pv trivial
  let t := curTail.res.toState v
  have ur : RegsPreserved [.x5,.x6,.x28,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have tr : RegsPreserved [.x28] v t := SymState.regsPreserved rfl v _
  have eq : t.getReg .x28 = w (dst l j) := by
    have vj : v.getReg .x7 = w j := (vr _ (by decide)).trans ((ur _ (by decide)).trans idx)
    have v29 : v.getReg .x29 = w 0x50000 := (vr _ (by decide)).trans (show u.getReg .x29 = w 0x50000 from rfl)
    change v.getReg .x7 * v.getReg .x28 + v.getReg .x29 = w (dst l j)
    rw [vj,v28,v29,w,w,w,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1; unfold dst; ac_rfl
  refine ⟨t,((pro.trans uv).trans tl).of_eq (by rw [hk]; fin_cases l <;> rfl) (by rw [hk]; fin_cases l <;> rfl),
    rfl,(tr _ (by decide)).trans ((vr _ (by decide)).trans (show u.getReg .x6 = w 0x48000 from rfl)),(tr _ (by decide)).trans v5,eq,
    (ur.trans (c := [.x5,.x6,.x28,.x29,.x30,.x31]) vr (by decide) (by decide)).trans tr (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl v _ a).trans ((vm a).trans (SymState.memEq_of_nil rfl s _ a))⟩

shrincs_block advPro := symRun {} (advanceCode.take 6) 0x40e4#64 6
shrincs_block advL3 := symRun {} ((advanceCode.drop 6).take 3) 0x40fc#64 3
shrincs_block advL02 := symRun {} ((advanceCode.drop 9).take 1) 0x4108#64 1
shrincs_block advBr := symRun {} (advanceCode.drop 10) 0x410c#64 1

theorem next_coset (hc : Placed im l) (hp : s.pc = commonPC 260)
    (slotL : s.getMem 0x4fff0#64 = w l.val) (idx : s.getReg .x7 = w j)
    (hj : j < cosets l) :
    ∃ t, Steps im s (advanceExtra l) (advanceExtra l) t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      t.getReg .x29 = 0x50000#64 ∧
      RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _; rw [idx,w,w,bv_ofNat_add]
  have pro := symRun_sound advPro (CodeAt.sub hc.next 0 6 (by decide)) s hp
    (by simp only [Result.obligs,advPro.res,Oblig.all])
  let u := advPro.res.toState s
  have u6 : u.getReg .x6 = w l.val := by
    change s.getMem 0x4fff0#64 = w l.val; exact slotL
  have u7 : u.getReg .x7 = w (j+1) := add
  have u29 : u.getReg .x29 = 0x50000#64 := rfl
  have ur : RegsPreserved [.x5,.x6,.x7,.x28,.x29] s u := SymState.regsPreserved rfl s _
  have mid : ∃ v k, k = advanceExtra l - 7 ∧ Steps im u k k v ∧ v.pc = 0x410c#64 ∧
      v.getReg .x5 = w (cosets l) ∧ RegsPreserved [.x5,.x28] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    fin_cases l
    · have p0 : u.pc = 0x40fc#64 := by
        change (if u.getReg .x6 == 1#64 then 0x410c#64 else 0x40fc#64) = 0x40fc#64
        rw [u6]; rfl
      have r3 := symRun_sound advL3 (CodeAt.sub hc.next 6 3 (by decide)) u p0 trivial
      let u1 := advL3.res.toState u
      have u1_6 : u1.getReg .x6 = w 0 := u6
      have p3 : u1.pc = 0x4108#64 := by
        change (if u1.getReg .x6 == 3#64 then 0x410c#64 else 0x4108#64) = 0x4108#64
        rw [u1_6]; rfl
      have r02 := symRun_sound advL02 (CodeAt.sub hc.next 9 1 (by decide)) u1 p3 trivial
      exact ⟨_,4,rfl,r3.trans r02,rfl,rfl,
        (SymState.regsPreserved (clob := [.x5,.x28]) rfl u _).trans (c := [.x5,.x28])
          (SymState.regsPreserved (clob := [.x5,.x28]) rfl u1 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (SymState.memEq_of_nil rfl u _ a)⟩
    · have p0 : u.pc = 0x410c#64 := by
        change (if u.getReg .x6 == 1#64 then 0x410c#64 else 0x40fc#64) = 0x410c#64
        rw [u6]; rfl
      exact ⟨u,0,rfl,Steps.refl _,p0,rfl,RegsPreserved.refl _ u,fun _ => rfl⟩
    · have p0 : u.pc = 0x40fc#64 := by
        change (if u.getReg .x6 == 1#64 then 0x410c#64 else 0x40fc#64) = 0x40fc#64
        rw [u6]; rfl
      have r3 := symRun_sound advL3 (CodeAt.sub hc.next 6 3 (by decide)) u p0 trivial
      let u1 := advL3.res.toState u
      have u1_6 : u1.getReg .x6 = w 2 := u6
      have p3 : u1.pc = 0x4108#64 := by
        change (if u1.getReg .x6 == 3#64 then 0x410c#64 else 0x4108#64) = 0x4108#64
        rw [u1_6]; rfl
      have r02 := symRun_sound advL02 (CodeAt.sub hc.next 9 1 (by decide)) u1 p3 trivial
      exact ⟨_,4,rfl,r3.trans r02,rfl,rfl,
        (SymState.regsPreserved (clob := [.x5,.x28]) rfl u _).trans (c := [.x5,.x28])
          (SymState.regsPreserved (clob := [.x5,.x28]) rfl u1 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (SymState.memEq_of_nil rfl u _ a)⟩
    · have p0 : u.pc = 0x40fc#64 := by
        change (if u.getReg .x6 == 1#64 then 0x410c#64 else 0x40fc#64) = 0x40fc#64
        rw [u6]; rfl
      have r3 := symRun_sound advL3 (CodeAt.sub hc.next 6 3 (by decide)) u p0 trivial
      let u1 := advL3.res.toState u
      have u1_6 : u1.getReg .x6 = w 3 := u6
      have p3 : u1.pc = 0x410c#64 := by
        change (if u1.getReg .x6 == 3#64 then 0x410c#64 else 0x4108#64) = 0x410c#64
        rw [u1_6]; rfl
      exact ⟨_,3,rfl,r3,p3,rfl,SymState.regsPreserved rfl u _,SymState.memEq_of_nil rfl u _⟩
  obtain ⟨v,k,hk,uv,pv,v5,vr,vm⟩ := mid
  have br := symRun_sound advBr (CodeAt.sub hc.next 10 1 (by decide)) v pv trivial
  have v7 : v.getReg .x7 = w (j+1) := (vr _ (by decide)).trans u7
  have v29 : v.getReg .x29 = 0x50000#64 := (vr _ (by decide)).trans u29
  have atEnd : v.getReg .x7 = v.getReg .x5 ↔ j+1 = cosets l := by
    rw [v7,v5,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨_,((pro.trans uv).trans br).of_eq (by rw [hk]; fin_cases l <;> rfl) (by rw [hk]; fin_cases l <;> rfl),
    ?_,v7,v29,(ur.trans (c := [.x5,.x6,.x7,.x28,.x29]) vr (by decide) (by decide)).trans (SymState.regsPreserved (clob := []) rfl v _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl v _ a).trans ((vm a).trans (SymState.memEq_of_nil rfl s _ a))⟩
  rw [Result.toState,SymState.toState_pc]
  simp only [advBr.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,atEnd,ite_not]

shrincs_block epiBlock := symRun {} epilogueCode 0x4110#64 2

theorem epilogue_run (hc : Placed im l) (hp : s.pc = commonPC 304)
    (r29 : s.getReg .x29 = 0x50000#64) (slotRet : s.getMem 0x4fff8#64 = pc l 8) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc l 8 ∧ RegsPreserved [.x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r := symRun_sound epiBlock hc.epi s hp
    (by simp only [Result.obligs,epiBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r29]; decide)
  refine ⟨_,r,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  simp only [epiBlock.res,E.eval,BinOp.eval,r29]
  change (s.getMem 0x4fff8#64) &&& 18446744073709551614#64 = pc l 8
  rw [slotRet]; fin_cases l <;> decide

abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]

structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  slotL : s.getMem 0x4fff0#64 = w l.val
  slotRet : s.getMem 0x4fff8#64 = pc l 8
  r29 : 0 < j → s.getReg .x29 = 0x50000#64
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

theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = commonPC 224)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = commonPC 260 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show commonPC 224 + 36 = commonPC 260 by rfl] at run
  exact run

theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+argsExtra l+cursorsCycles l+advanceExtra l)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.slotL h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show commonPC 180 &&& ~~~1#64 = commonPC 180 by rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  have dc := (Ntt.Prep.dBound l).1
  have sz := Ntt.Pass.size_bound l
  have bSlotL : b.getMem 0x4fff0#64 = w l.val :=
    (bm 0x4fff0#64 (by simp [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr]; omega)).trans
      ((am _).trans h.slotL)
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bSlotL bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  have vSlotL : v.getMem 0x4fff0#64 = w l.val :=
    (vm 0x4fff0#64 (by simp [dst]; omega)).trans ((um _).trans bSlotL)
  obtain ⟨t,vt,tp,tj,t29,tr,tm⟩ := next_coset hc vp vSlotL
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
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
    tp,(keep _ (by decide)).trans h.stack,tj,(keep _ (by decide)).trans h.base,
    (tm _).trans vSlotL,(mt 0x4fff8#64 (by simp [dst]; omega)).trans ((sub 0x4fff8#64 (by simp)).trans h.slotRet),fun _ => t29,?_,?_,?_⟩
  · dsimp only; omega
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
      else (![387275,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+argsExtra l+cursorsCycles l+advanceExtra l))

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

theorem reset_run (hc : Placed im l) (hp : s.pc = commonPC 92)
    (slotL : s.getMem 0x4fff0#64 = w l.val) (slotRet : s.getMem 0x4fff8#64 = pc l 8)
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (htCoefs l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_reloc resetBlock rfl hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetBlock.res.st) rfl s
    (resetBlock.res.pc.eval s + (commonPC 92 - 0x1000#64))
  refine ⟨_,run,mem,?_,rfl,rfl,reg,(mem _).trans slotL,(mem _).trans slotRet,fun h => absurd h (Nat.lt_irrefl 0),fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · have nz : (0 : Nat) ≠ cosets l := by fin_cases l <;> decide
    rw [resume,if_neg nz]; rfl
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h

def afterCost (l : Fin 4) := 1+7+TreeField.conversionCycles l+1+2+elapsed l (cosets l)

theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (hp : s.pc = coefPrfEntry+92) (ra : s.getReg .x1 = commonPC 64) (reg : s.getReg .x3 = w ro)
    (slotL : s.getMem 0x4fff0#64 = w l.val) (slotRet : s.getMem 0x4fff8#64 = pc l 8)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  have r := Steps.of_ret hc.ret 0 rfl s (by simpa using hp)
  rw [ra,show commonPC 64 &&& ~~~1#64 = commonPC 64 by rfl] at r
  obtain ⟨a,sa,ap,ret,ar,am⟩ := convert_call (s := s.setPC (commonPC 64)) hc rfl slotL
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_shared l hc.conv hc.fixed hc.sharedDigit ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show commonPC 92 &&& ~~~1#64 = commonPC 92 by rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
  have bL : b.getMem 0x4fff0#64 = w l.val :=
    (bm 0x4fff0#64 (by simp [TreeField.rawBase,TreeField.coefBase]; omega)).trans ((am _).trans slotL)
  have bR : b.getMem 0x4fff8#64 = pc l 8 :=
    (bm 0x4fff8#64 (by simp [TreeField.rawBase,TreeField.coefBase]; omega)).trans ((am _).trans slotRet)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC (commonPC 92)) hc rfl bL bR x3 d' coeff
  have stack : (b.setPC (commonPC 92)).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,((((r.trans sa).trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

def cycles (l : Fin 4) := launchExtra l + (17 + 135*TreeField.prfCalls l) + afterCost l + 2

theorem prices (l : Fin 4) :
    cycles l = (![16192437,55672296,15519234,17317489] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl

def steps (l : Fin 4) := launchExtra l + (17 + 6*TreeField.prfCalls l) + afterCost l + 2

def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)

theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (htCoefs l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]

theorem starts_run (hc : Placed im l) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 8 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,slotL,slotRet,ar,am⟩ := launch_run hc hp
  have a_lo : a.getMem 16 = seed.extractLsb' 0 64 :=
    (am 16 (by simp)).trans lo
  have a_hi : a.getMem 24 = seed.extractLsb' 64 64 :=
    (am 24 (by simp)).trans hi
  have main := TreeField.prf_run hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count a_lo a_hi
  refine SimRun.then_steps_var (M := afterCost l + 2) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am p ?_)
    · have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
      simp [frame,TreeField.rawBase] at hp ⊢; omega
    · simp [frame] at hp ⊢; omega
  have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
  have bSlotL : b.getMem 0x4fff0#64 = w l.val :=
    (bm 0x4fff0#64 (by simp [TreeField.rawBase]; omega)).trans slotL
  have bSlotRet : b.getMem 0x4fff8#64 = pc l 8 :=
    (bm 0x4fff8#64 (by simp [TreeField.rawBase]; omega)).trans slotRet
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨u,n,bu,um,st⟩ := convert_cosets hc addr bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) bSlotL bSlotRet data ans len
  have ep29 : u.getReg .x29 = 0x50000#64 := st.r29 (by fin_cases l <;> decide)
  obtain ⟨t,ut,pt,tr,tm⟩ := epilogue_run hc (st.pos.trans (if_pos rfl)) ep29 st.slotRet
  rw [totalEq,costEq,csEq]
  exact ⟨n+2,afterCost l + 2,t,by have := ordinary_bound bu; omega,bu.trans ut,pt,
    (tr _ (by decide)).trans (st.stack.trans ((br _ (by decide)).trans (ar _ (by decide)))),
    fun p h => (tm p).trans ((um p h).trans (f p h)),matrix (fun x hx => by have := st.starts x hx; simp [NodeAt,tm]; exact this),
    by simp [cycles,ExecCost.add,TreeField.prfCost,ORACLE_QUERY_RISCV_CYCLES]; omega,
    by simp [ExecCost.add,TreeField.prfCost],
    by simp [ExecCost.add,TreeField.prfCost]⟩

theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (exit : Fin 3 → BitVec 32)
    (h : CodeAt (convertImage body extra) 0x3fb0 (dedup exit)) :
    ∀ l, Placed (convertImage body extra) l := by
  obtain ⟨s0,q⟩ := Fold91.split_code h
  obtain ⟨s1,q⟩ := Fold91.split_code q
  obtain ⟨s2,q⟩ := Fold91.split_code q
  obtain ⟨s3,c⟩ := Fold91.split_code q
  obtain ⟨start,c⟩ := Fold91.split_code c
  obtain ⟨call,c⟩ := Fold91.split_code c
  obtain ⟨reset,c⟩ := Fold91.split_code c
  obtain ⟨arg,c⟩ := Fold91.split_code c
  obtain ⟨copy,c⟩ := Fold91.split_code c
  obtain ⟨move,c⟩ := Fold91.split_code c
  obtain ⟨next,epi⟩ := Fold91.split_code c
  intro l
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_code body extra l,
    coefConvert_init body extra,coefConvert_digits body extra,coefConvert_ret body extra,
    ?_,start,call,reset,arg,copy,move,next,epi⟩
  fin_cases l
  · exact CodeAt.sub s0 0 2 (by simp [stub])
  · exact CodeAt.sub s1 0 2 (by simp [stub])
  · exact CodeAt.sub s2 0 2 (by simp [stub])
  · exact CodeAt.sub s3 0 2 (by simp [stub])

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

shrincs_block topJump0 := symRun {} [topExitWord] 0x3fdc#64 1
shrincs_block topJump1 := symRun {} [finishTop] 0x4118#64 1

theorem top_scatter (hc : Placed im 3) (j0 : CodeAt im (pc 3 8) [topExitWord])
    (j1 : CodeAt im 0x4118 [finishTop])
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+2) := by
  refine (starts_run hc addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  have r0 := symRun_sound topJump0 j0 t pos trivial
  have r1 := symRun_sound topJump1 j1 (topJump0.res.toState t) rfl trivial
  refine ⟨2,2,_,le_rfl,r0.trans r1,rfl,stack,?_,?_,?_,?_,?_,blocks.le⟩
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
  · change c.cycles + 2 + (Lower.topLoopCycles + 3) ≤ Lower.SFit2.fresh 3
    rw [cyc,prices]
    decide

def storeSharedWords : List (BitVec 32) :=
  [0x00005537#32,0x90050513#32,0x04000593#32,0x04050613#32,0x00000293#32,
   0x00060337#32,0x04033383#32,0x00753823#32,0x04833383#32,0x00753c23#32,
   0x06033383#32,0x02753023#32,0x06833383#32,0x02753423#32,0x00000073#32,
   0x0001a337#32,0x04033303#32,0x00030067#32,
   0x0001a337#32,0x04033303#32,0x00830067#32]

def carryStub0Words : List (BitVec 32) := [0x00000693#32,0x479000ef#32]
abbrev toFtsCtrlWord := 0xcf1fe06f#32

def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xe4dff06f#32]
abbrev bootJump := 0x2ac0206f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  hole1 : List (BitVec 32)
  hole2 : List (BitVec 32)
  exit : Fin 3 → BitVec 32
  rest : List (BitVec 32)
  extra : List Byte

namespace Parts
variable (p : Parts)

def batchTail :=
  Sr.TopE.Select.Fallback.keygenTailK ++
  (dedup p.exit ++
  ([finishTop] ++
  (storeSharedWords ++
  (carryStub0Words ++
  ([toFtsCtrlWord] ++
  (boot ++
  (List.replicate 18 0x00000013#32 ++ p.rest)))))))

def tail := Lower.route p.stop (Sr.TopE.Select.codeW 0x8c0ff06f#32 0x8b0ff06f#32 p.batchTail)
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.hole1 p.hole2 p.tail p.extra

def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))

def leading := (((p.extra ++ Lower.books) ++ fTables) ++ offerBytes)

def image := DpBoot.program p.runtime p.leading

theorem leading_suffix : p.suffix = p.leading ++ FoldStream.dst ++ DpBoot.tables ++ DpBoot.fixedTail := by
  rw [suffix,leading,DpBoot.original,DpBoot.folds,FoldStream.dst]
  simp only [List.append_assoc]

def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x1180106f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds p.hole1 p.hole2 (savedFolds (Lower.bodyCode p.tail)))))))))

theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl

structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  h1 : p.hole1.length = 190
  h2 : p.hole2.length = 261
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  limit : 142308+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES
  words : p.rest.length = 1942
  empty : p.extra.length = 0
  /-- Layout E': the walk's sp dispatcher sits at 0x2c2c (hole2 word 14). -/
  disp : (p.hole2.drop 14).take 3 = Lower.dispCode'
  /-- Layout E': prepareCode's free words sit at 0x576c (rest word 1382) and 0x588c (rest word 1454). -/
  r1 : (p.rest.drop 1382).take 30 = Lz.bR1
  r2 : (p.rest.drop 1454).take 16 = Lz.bR2

theorem length : p.tail.length = 852+p.rest.length := by
  simp only [tail,Lower.route,Sr.TopE.Select.codeW_length,batchTail,
    Sr.TopE.Select.Fallback.keygenTailK,Sr.TopE.Select.Fallback.schedule_lengthK,
    dedup_length,List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    show storeSharedWords.length = 21 from rfl,
    show carryStub0Words.length = 2 from rfl,
    show boot.length = 4 from rfl]
  omega

theorem runtime_size (h : p.Fits) :
    p.runtime.byteSize = 142308+4*p.rest.length+p.extra.length := by
  rw [runtime,Lower.size _ _ _ _ _ _ _ _ _ h.space h.h1 h.h2,p.length]
  omega

theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2754⟩ layout69 := by
  apply Lower.valid _ _ _ _ _ _ _ _ _ h.space h.h1 h.h2 h.small h.align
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
  lower : Lower.At im 0x3560
  hole1 : CodeAt im 0x26fc p.hole1
  hole2 : CodeAt im 0x2bf4 p.hole2
  route : CodeAt im 0x3484 p.tail
  picker : CodeAt im 0x3488 (Sr.TopE.Select.codeW 0x8c0ff06f#32 0x8b0ff06f#32 p.batchTail)
  keygenTail : CodeAt im 0x37a8 Sr.TopE.Select.Fallback.keygenTailK
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 8) [p.exit l]
  topExit0 : CodeAt im (pc 3 8) [topExitWord]
  topExit1 : CodeAt im 0x4118 [finishTop]
  storeShared : CodeAt im 0x411c storeSharedWords
  carryStub0 : CodeAt im 0x4170 carryStub0Words
  toFtsCtrl : CodeAt im 0x4178 [toFtsCtrlWord]
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x417c boot
  rest : CodeAt im 0x41d4 p.rest

theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨lower,c1,c2,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.hole1 p.hole2 p.tail p.extra h.space h.h1 h.h2 bound
  obtain ⟨_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.runtime 0x3488 (Sr.TopE.Select.codeW 0x8c0ff06f#32 0x8b0ff06f#32 p.batchTail) := sel
  obtain ⟨slink,_,_,next⟩ := Sr.TopE.Select.linkW pick
  have lower' : Lower.At p.runtime 0x3560 :=
    ⟨lower.folds, ⟨⟨lower.search.enter, lower.search.body, slink.sort⟩, lower.search.retry,
      lower.search.clear, lower.search.setup⟩, lower.init, lower.call, lower.cache, lower.args, lower.top,
      lower.walk, lower.hop, lower.miss⟩
  obtain ⟨kg,q⟩ := Fold91.split_code next
  rw [Fold91.next,Sr.TopE.Select.Fallback.keygenTailK,Sr.TopE.Select.Fallback.schedule_lengthK] at q
  change CodeAt p.runtime 0x3fb0 (dedup p.exit ++ ([finishTop] ++ (storeSharedWords ++
    (carryStub0Words ++ ([toFtsCtrlWord] ++ (boot ++ (List.replicate 18 0x00000013#32 ++ p.rest))))))) at q
  obtain ⟨dd,q⟩ := Fold91.split_code q
  rw [Fold91.next,dedup_length] at q
  change CodeAt p.runtime 0x4118 ([finishTop] ++ (storeSharedWords ++
    (carryStub0Words ++ ([toFtsCtrlWord] ++ (boot ++ (List.replicate 18 0x00000013#32 ++ p.rest)))))) at q
  obtain ⟨exTop,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x411c _ at q
  obtain ⟨ss,q⟩ := Fold91.split_code q
  rw [Fold91.next,show storeSharedWords.length = 21 from rfl] at q
  change CodeAt p.runtime 0x4170 _ at q
  obtain ⟨cs0,q⟩ := Fold91.split_code q
  rw [Fold91.next,show carryStub0Words.length = 2 from rfl] at q
  change CodeAt p.runtime 0x4178 _ at q
  obtain ⟨tfc,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x417c _ at q
  obtain ⟨startBoot,q⟩ := Fold91.split_code q
  rw [Fold91.next,show boot.length = 4 from rfl] at q
  change CodeAt p.runtime 0x418c _ at q
  obtain ⟨_,rest⟩ := Fold91.split_code q
  rw [Fold91.next,List.length_replicate] at rest
  change CodeAt p.runtime 0x41d4 p.rest at rest
  have dd' : CodeAt (convertImage p.body (p.extra ++ Lower.books)) 0x3fb0 (dedup p.exit) := by
    rw [← p.image_eq]; exact dd
  have tf : ∀ l, Placed p.runtime l := by
    intro l; rw [p.image_eq]
    exact placed _ _ (p.data_fit h).1 (p.data_fit h).2 p.exit dd' l
  obtain ⟨st0,q0⟩ := Fold91.split_code dd
  obtain ⟨st1,q1⟩ := Fold91.split_code q0
  obtain ⟨st2,q2⟩ := Fold91.split_code q1
  obtain ⟨st3,_⟩ := Fold91.split_code q2
  refine ⟨lower',c1,c2,route,pick,kg,tf,fun l => ?_,CodeAt.sub st3 2 1 (by decide),exTop,ss,cs0,tfc,entry,startBoot,rest⟩
  fin_cases l
  · exact CodeAt.sub st0 2 1 (by simp [stub])
  · exact CodeAt.sub st1 2 1 (by simp [stub])
  · exact CodeAt.sub st2 2 1 (by simp [stub])

theorem lengths (h : p.Fits) :
    p.runtime.code.length = 5131 ∧ p.runtime.data.length = 129552 ∧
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
  exact (show ∀ k : Nat, 4*k+129552 = 142308+4*1942+0 → k = 5131 by intro k; omega) _ sz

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
    dataBase p.runtime = 0xfe05f0 ∧ dataBase p.image = 0xfff8b0 ∧
    p.image.data.length = 1872 := by
  have d : p.image.data.length = 1872 := by
    show (LzSg.dataC ++ LzSg.data).length = 1872
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length]
  refine ⟨?_,?_,d⟩
  · rw [dataBase,(p.lengths h).2.1]; rfl
  · rw [dataBase,d]; rfl

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 14628+4*p.rest.length+p.extra.length := by
  have k : p.image.code.length = 5131 :=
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
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x1180106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds p.hole1 p.hole2 (savedFolds (Lower.bodyCode p.tail))))))))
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

theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked' p.runtime) :
    Sr.UO.Retry.Linked' p.image := by
  have o := u.offers.1
  have w := o.unrank
  refine ⟨⟨⟨p.lift_at o.init (by decide),p.lift_at o.offer (by decide),
    p.lift_at o.word (by decide),⟨p.lift_at w.divmod_128_64 (by decide),
      p.lift_at w.unrank_wots (by decide),p.lift_at w.unrank_half (by decide)⟩⟩,
      p.lift_at u.offers.2 (by decide)⟩,p.lift_at u.entry (by decide),
    p.lift_at u.d0 (by decide),p.lift_at u.d8 (by decide),
    p.lift_at u.start (by decide),p.lift_at u.stop (by decide),p.lift_at u.hit (by decide),
    p.lift_at u.again (by decide),p.lift_at u.won (by decide),p.lift_at u.lost (by decide),?_⟩
  have front := p.lift_at (p.old_front h) (by decide)
  have hit : CodeAt p.image Sr.UO.hitPC [0x5480006f#32] := CodeAt.sub front 90 1 (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5480006f#32] := CodeAt.sub front 91 1 (by decide)
  intro s
  exact ⟨fun atHit => Sr.UO.Retry.jump hit 0x548 rfl atHit,
    fun atFail => Sr.UO.Retry.jump fail 0x548 rfl atFail⟩

theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x3560) : Lower.At p.image 0x3560 := by
  have f := u.folds
  have q := u.search
  refine ⟨⟨⟨p.lift_at f.unified (by decide)⟩,p.lift_at f.flush (by decide),p.lift_at f.done (by decide)⟩,
    ⟨⟨p.lift_at q.enter (by decide),p.lift_at q.body (by decide),p.lift_at q.sort (by decide)⟩,
      p.lift_retry h q.retry,p.lift_at q.clear (by decide),p.lift_at q.setup (by decide)⟩,
    p.lift_at u.init (by decide),p.lift_at u.call (by decide),p.lift_at u.cache (by decide),
    p.lift_at u.args (by decide),p.lift_at u.top (by decide),p.lift_at u.walk (by decide),
    p.lift_at u.hop (by decide),p.lift_at u.miss (by decide)⟩

theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l := by
  refine ⟨p.lift_at u.core (by decide),p.lift_at u.prf (by decide),p.lift_at u.ret (by decide),
    p.lift_at u.conv ?_,p.lift_at u.fixed (by decide),p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide),p.lift_at u.entry ?_,p.lift_at u.start (by decide),
    p.lift_at u.call (by decide),p.lift_at u.reset (by decide),p.lift_at u.arg (by decide),
    p.lift_at u.copy (by decide),p.lift_at u.move (by decide),p.lift_at u.next (by decide),
    p.lift_at u.epi (by decide)⟩
  all_goals fin_cases l <;> decide

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower,p.lift_hi u.hole1 (by decide),p.lift_hi u.hole2 (by decide),
    p.lift_hi u.route (by decide),p.lift_hi u.picker (by decide),
    p.lift_hi u.keygenTail (by decide),fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_hi (u.lowerExit l) ?_,p.lift_hi u.topExit0 (by decide),
    p.lift_hi u.topExit1 (by decide),p.lift_hi u.storeShared (by decide),
    p.lift_hi u.carryStub0 (by decide),p.lift_hi u.toFtsCtrl (by decide),
    p.lift_at u.entry (by decide),p.lift_hi u.beginAt (by decide),p.lift_hi u.rest (by decide)⟩
  fin_cases l <;> decide

theorem hole1_at (h : p.Fits) : CodeAt p.image 0x26fc p.hole1 := (p.link h).hole1
theorem hole2_at (h : p.Fits) : CodeAt p.image 0x2bf4 p.hole2 := (p.link h).hole2
theorem storeShared_at (h : p.Fits) : CodeAt p.image 0x411c storeSharedWords := (p.link h).storeShared
theorem carryStub0_at (h : p.Fits) : CodeAt p.image 0x4170 carryStub0Words := (p.link h).carryStub0
theorem toFtsCtrl_at (h : p.Fits) : CodeAt p.image 0x4178 [toFtsCtrlWord] := (p.link h).toFtsCtrl

/-- Yukon R-t1: the selector's words that the lower search's twins check runs. -/
theorem sel_at (h : p.Fits) : Sr.UO.Retry.Twins.Sel p.image := by
  obtain ⟨link,ret,fail,_⟩ := Sr.TopE.Select.linkW (p.link h).picker
  exact ⟨link,ret,fail⟩

/-- Layout E': the walk's sp dispatcher at 0x2c2c (hole2 words 14..16). -/
theorem disp_at (h : p.Fits) : CodeAt p.image 0x2c2c Lower.dispCode' := by
  have r := CodeAt.sub (p.link h).hole2 14 3 (by rw [h.h2]; decide)
  rw [h.disp] at r
  exact r

/-- Yukon R-p1: the walk's put at 0x33ac (words 93..142 of the walk at 0x3238). -/
theorem put_at (h : p.Fits) : CodeAt p.image 0x33ac Sr.Packed.putCode :=
  CodeAt.sub (p.link h).lower.walk 93 50 (by decide)

theorem hop_at (h : p.Fits) : CodeAt p.image 0x3474 Lower.hopCode' :=
  (p.link h).lower.hop

/-- Yukon R-b0, R-h2: the books generator's three pieces. -/
theorem bgen_at (h : p.Fits) : CodeAt p.image 0x266c Lz.bEnd := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 24 5 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 24).take 5 = Lz.bEnd by decide] at r
  exact r

theorem bR1_at (h : p.Fits) : CodeAt p.image 0x576c Lz.bR1 := by
  have r := CodeAt.sub (p.link h).rest 1382 30 (by have := h.words; omega)
  rw [h.r1] at r
  exact r

theorem bR2_at (h : p.Fits) : CodeAt p.image 0x588c Lz.bR2 := by
  have r := CodeAt.sub (p.link h).rest 1454 16 (by have := h.words; omega)
  rw [h.r2] at r
  exact r

theorem lift_guard (u : Sr.UO.Guard.Blocks p.runtime) : Sr.UO.Guard.Blocks p.image :=
  ⟨⟨p.lift_at u.loop (by decide),p.lift_at u.reduce (by decide)⟩,
    p.lift_at u.merge (by decide),p.lift_at u.setup (by decide)⟩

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

shrincs_block bootBlock := symRun {} boot 0x417c#64 4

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
    ∀ q : Word, 0xff2970 ≤ q.toNat → (q.toNat < 0xfff8b0 ∨ 0x1000000 ≤ q.toNat) →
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
    ∃ t, Steps p.image s 8 8 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have h1 : CodeAt p.runtime 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide,by decide,by decide,⟨TreeField.prfCode ++ (0x00008067#32 :: conversions p.body),rfl⟩⟩
  have h2 : CodeAt p.runtime bodyEntry [0x3e40006f#32] :=
    ⟨by decide,by decide,by decide,⟨(conversions p.body).tail,rfl⟩⟩
  have a := Sr.UO.Retry.jump (p.lift_at h1 (by decide)) 100 rfl hp
  have b := Sr.UO.Retry.jump (s:=s.setPC bodyEntry) (p.lift_at h2 (by decide)) 996 rfl rfl
  have first : Steps p.image s 2 2 (s.setPC mainEntry) := a.trans b
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (p.lift_at (p.old_front h) (by decide)) 0 1 (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x22ac rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x417c) rfl trivial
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

private theorem unified_ord_cycles_0 : Fold91.Unified.unifiedLeafCycles 0 false = 175719 := by decide +kernel
private theorem unified_ord_cycles_1 : Fold91.Unified.unifiedLeafCycles 1 false = 145942 := by decide +kernel
private theorem unified_ord_cycles_2 : Fold91.Unified.unifiedLeafCycles 2 false = 175719 := by decide +kernel
private theorem unified_tr_cycles_0 : Fold91.Unified.unifiedLeafCycles 0 true = 190448 := by decide +kernel
private theorem unified_tr_cycles_1 : Fold91.Unified.unifiedLeafCycles 1 true = 158214 := by decide +kernel
private theorem unified_tr_cycles_2 : Fold91.Unified.unifiedLeafCycles 2 true = 190448 := by decide +kernel

def leafBudget (l : Fin 4) (_lf : Nat) (cached : Bool) :=
  Fold91.Unified.unifiedLeafCycles l true + 1 + 600 +
    if cached then 0 else
      (htN l - 1) * (Fold91.Unified.unifiedLeafCycles l false + 1 + 512)

theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then Lower.SFit2.hit l else Lower.SFit2.fresh l) := by
  rw [prices,leafBudget]
  fin_cases l
  · rw [show Fold91.Unified.unifiedLeafCycles ⟨0, _⟩ true = 190448 from unified_tr_cycles_0,
        show Fold91.Unified.unifiedLeafCycles ⟨0, _⟩ false = 175719 from unified_ord_cycles_0]
    cases cached <;> decide
  · rw [show Fold91.Unified.unifiedLeafCycles ⟨1, _⟩ true = 158214 from unified_tr_cycles_1,
        show Fold91.Unified.unifiedLeafCycles ⟨1, _⟩ false = 145942 from unified_ord_cycles_1]
    cases cached <;> decide
  · rw [show Fold91.Unified.unifiedLeafCycles ⟨2, _⟩ true = 190448 from unified_tr_cycles_2,
        show Fold91.Unified.unifiedLeafCycles ⟨2, _⟩ false = 175719 from unified_ord_cycles_2]
    cases cached <;> decide
  · contradiction

theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 8 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then Lower.SFit2.hit l else Lower.SFit2.fresh l) := by
  have run := starts_run ((p.link h).transform l) (p.layout h).1 (p.data_at h inp.1).1 hp
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  refine ⟨pos,stack,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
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
theorem convert_tail_at (h : p.Fits) : CodeAt p.image 0x156c DpBoot.hlpPackTail' := by
  refine DpBoot.packTail_at (p.lengths h).1 ?_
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

/-- The packer's stage 4 (Layout E': patched call targeting `hlpMuladd` at 0x2760). -/
theorem seg45_at (h : p.Fits) : CodeAt p.image 0x1afc DpBoot.hlpSeg45' :=
  DpBoot.seg45_at (p.lengths h).1

/-- Stage 3's dispatch pieces (Yukon X9; packer pieces: iwantaname21, submission 733dc9e1). -/
theorem dispA_at (h : p.Fits) : CodeAt p.image 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA :=
  DpBoot.dispA_at (p.lengths h).1

theorem dispB_at (h : p.Fits) : CodeAt p.image 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB :=
  DpBoot.dispB_at (p.lengths h).1

/-- The header's tail stub and the packer at 0x19dc (Yukon R-b; idea: iwantaname21, submission b2b61243). -/
theorem packStub_at (h : p.Fits) : CodeAt p.image 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub :=
  DpBoot.packStub_at (p.lengths h).1

theorem chains_at (h : p.Fits) :
    CodeAt p.image 0x20f8 (Sr.UO.Retry.chainsWords.take 63 ++ (DpBoot.chainsPatch ++ Sr.UO.Retry.chainsWords.drop 65)) := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  exact DpBoot.chains_at (p.lengths h).1 (by decide)
    (Lower.retry_linked p.scan p.batch bootJump p.fail p.win p.hole1 p.hole2 p.tail p.extra h.space h.h1 h.h2 bound).chains

theorem pathMid_at (h : p.Fits) :
    CodeAt p.image 0x2308 (Sr.UO.Retry.pathMidWords.take 2 ++ (DpBoot.pathMidPatch ++ Sr.UO.Retry.pathMidWords.drop 4)) := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  exact DpBoot.pathMid_at (p.lengths h).1 (by decide)
    (Lower.retry_linked p.scan p.batch bootJump p.fail p.win p.hole1 p.hole2 p.tail p.extra h.space h.h1 h.h2 bound).mid

theorem scatter_initial (h : p.Fits) (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+2) := by
  obtain ⟨old,base,len⟩ := p.base_addrs h
  have bound : dataBase p.image+p.image.data.length = MEMORY_BYTES := by
    rw [base,len]; rfl
  obtain ⟨hp,sp,d,lo,hi,key,message⟩ :=
    read_initial (im:=p.image) (by rw [base]; decide) bound sub sk msg lay code
  rw [base] at sp d
  obtain ⟨u,m,y,su,hm,hy,up,ur,ud,uroute,um⟩ :=
    DpBoot.startup (im:=p.runtime) (pre:=p.leading) (p.lengths h).1 embeddedAt (p.bR1_at h) (p.bR2_at h) (p.bgen_at h) p.convert_driver_at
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
  exact ⟨a,m+8,y+8,su.trans ua,Nat.add_le_add_right hm _,Nat.add_le_add_right hy _,
    stack,input,mem,top_scatter (link.transform 3) link.topExit0 link.topExit1 (p.layout h).1 ntt ro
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

def cacheSteps := preSteps + (steps 3+2+(Lower.topLoopSteps+3))

theorem initial_leaves (h : p.Fits) (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+Lower.SFit2.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,_,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,sp,cap,fr,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

open ShrincsGolfCandidate.S2795.Machine.Specs

theorem children_at (h : p.Fits) : Sr.TopE.Select.Children p.image 0x3488 sp := by
  obtain ⟨slink,_,_,_⟩ := Sr.TopE.Select.linkW (p.link h).picker
  exact Sr.TopE.Select.direct_children
    (Sr.TopE.Select.Fallback.schedule_runsK (p.link h).keygenTail slink.sort
      (by unfold Sr.TopE.Select.Fallback.MatchJumpK; decide))

theorem driver_of_children (h : p.Fits) (hsp : 0xfa0000 ≤ sp.toNat)
    (children : Sr.TopE.Select.Children p.image 0x3488 sp) : Lower.Driver p.image sp :=
  -- Yukon R-t1: the selector's exit dispatchers sit in the lower copy's old words (`Twins.code`)
  Sr.TopE.Select.signer (p.link h).picker (CodeAt.sub (p.link h).lower.search.body 0 3 (by decide))
    (CodeAt.sub (p.link h).lower.search.body 3 3 (by decide)) hsp children

theorem sparseTree_spec (h : p.Fits) (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3488 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+2+(Lower.topLoopSteps+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3484 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+Lower.SFit2.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower (p.disp_at h) link.route stack pre (by rw [stack]; exact p.driver_of_children h (by decide) children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hm _) ?_
  rintro t z k ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  rw [stack] at picked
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

def MsUSpec (im runtime : Image) : Prop :=
  ∀ (s : MachineState) (l : Fin 4) (tree tr lf cr F : Nat) (ends : List (List Node)),
    s.pc = 0x3010 → l.val < 3 → tree < 2^64 → tr < 2^64 →
    lf < htN (l.val+1) → cr < htCarryT (l.val+1) →
    DataAt runtime.data (dataBase runtime) s → StagedEnds (Setup.plan l tree) s ends →
    s.getReg .x3 = W (Lower.addr l) → s.getReg .x12 = W tree →
    s.getReg .x10 = W (TAG_H_WOTS + (l.val+1)*2^8 + lf*2^12) →
    s.getReg .x11 = W tr → s.getReg .x28 = W cr → s.getReg .x29 = W (RO_META+128*(l.val+1)) →
    s.getReg .x2 = W F → F%8 = 0 → MS_TAB_END+48 ≤ F → F+144 ≤ 0xfa0000 → 0xf91000 ≤ F →
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (Lower.price l)
      fun t y c => MemEqOutside (Lower.frame (Setup.plan l tree) F) s t ∧
        t.getReg .x2 = s.getReg .x2 ∧ DataAt runtime.data (dataBase runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104565 ≤ Lower.price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (pair,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) pair ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))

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

theorem msU (p : Starts.Parts) (h : p.Fits) : MsUSpec p.image p.runtime := by
  intro s l tree tr lf cr F ends pos hl _ _ le carry data staged reg word header parent value rowAddr sp al lo hi grid
  obtain ⟨_,ro,book⟩ := p.data_at h data
  have a : Lower.Parent s (Lower.parent l tr lf cr) := ⟨header,parent,value,rowAddr,rfl,ro⟩
  have run := Lower.msU_run (p.link h).lower (p.disp_at h) (p.sel_at h) pos hl le carry reg (book l) a staged sp al lo
    (hi.trans (by decide)) hi grid word
  refine run.conseq le_rfl ?_
  rintro t y c ⟨fr,stack,count,cap,post⟩ _
  have base : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  exact ⟨fr,stack,search_data hi base (p.layout h).2 data fr,count,cap,post⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
