-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `exits.won` jumps to shared `hitSub` at `0x3318`; `twinPC = 0x2340`; `0x2344..0x2374` holds `ownerHoleB1`; `Job.dequeue` `≤ 46`, `Job.price` `97*f`.
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the lower search's old walk entry jumps to the re-entry trampoline (`Shared.reenter`: x1 = 0x3388 and the shared walk); the shared walk is a `WalkW` (`Shared.walk`, xp 2, x1 = 0x3388); a round starts at the walk with x1 set (`try_shared`), a restart re-enters through `restPC` (price 92 per round).
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `Shared.walk` `xp = 7`.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, K18 L1: the walk lemmas take `WalkW` (pop and put as properties; x1 = ra threaded where sp is; a put may take `xp` <= 2 more steps); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `Shared` holds the walk body and its `LoopBack`; `Job.Valid.grid` (sp ≥ 0xf91000).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): `pathMidWords` (paths words 66..75 and a jump to 0x1ac8) end the spare walk words at 0x2308 (`Retry.Linked.mid`).
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the lower search runs the shared walk at 0x3238 (`Retry.Shared`); its old walk words hold the entry jump, the chains block (`chainsWords`), the dispatchers D0/D8 and 43 spare words; `Job.Valid.below`; price 89 per round.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrGo
import ShrincsGolfCandidate.Match.Machine.SrSum

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem fill_advance {β : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} :
    ∀ (f : Nat) (h : HalfP), PathInv (fun y : Bool × HalfP =>
      h.s ≤ y.2.s ∧ (h.q = [] → y.2.q ≠ [] → h.s < y.2.s)) (fillP β nl nr f h)
  | 0, h => ⟨le_rfl, fun e ne => absurd e ne⟩
  | f + 1, h => by
    rw [fillP]
    split_ifs
    · exact ⟨le_rfl, fun e ne => absurd e ne⟩
    all_goals
      refine PathInv.bind (path_triv _) fun y _ => ?_
      obtain ⟨ok, st⟩ := y
      dsimp only
      split
      · refine PathInv.mono (fill_advance f _) fun y hy => ?_
        have h1 := hy.1
        dsimp only at h1
        exact ⟨by omega, fun _ _ => by omega⟩
      · exact ⟨le_rfl, fun e ne => absurd e ne⟩

abbrev fP (i : Nat) : Word := SG_PC_ms_far + BitVec.ofNat 64 (4 * i)
abbrev usP (i : Nat) : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * i)
abbrev usC (i n : Nat) : List (BitVec 32) := (CODE_u_stop.drop i).take n

shrincs_block f0 := symRun {} ((CODE_SG_ms_far.drop 0).take 1) (fP 0) 60
shrincs_block f1 := symRun {} [0x16d0206f#32] (fP 1) 60
shrincs_block f2 := symRun {} ((CODE_SG_ms_far.drop 2).take 1) (fP 2) 60
shrincs_block sC := symRun {} (usC 7 2) (usP 7) 60
shrincs_block sD := symRun {} (usC 9 5) (usP 9) 60
shrincs_block sE := symRun {} (usC 14 1) (usP 14) 60

theorem fail_run (s : MachineState) (hpc : s.pc = ufP) : ∃ t, t.pc = ad SG_PC_ms_search 346 ∧ t.getReg .x10 = 0#64 ∧ Steps signImage s 2 2 t ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, by simp only [Result.toState_pc, sC.res, E.eval] <;> decide, rfl, symRun_sound sC (CodeAt.sub codeAt_SG_u_stop 7 2 (by decide)) s hpc (by simp [Result.obligs, sC.res, Oblig.all]),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

abbrev mvCl : List Reg := [.x5, .x6, .x9, .x10, .x27]

structure Mv (p : Nat) (s t : MachineState) : Prop where
  run : ∃ k ≤ 16, Steps signImage s k k t
  pc : t.pc = ad SG_PC_ms_search p
  regs : RegsPreserved mvCl s t
  mem : MemEqOutside [(UB + 144, UB + 152)] s t

variable {T : Tab} {U : Up}

structure Flg (T : Tab) (s : MachineState) : Prop where
  env : Env T s
  tb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb
  fl : T.w 0 3 = 1#64

theorem Flg.four {s : MachineState} (f : Flg T s) (hT : TabOK T) : Ok (s.getReg .x2 + 104#64) ∧ s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 T.tb ∧ Ok (BitVec.ofNat 64 T.tb + 24#64) ∧
    ¬ s.getMem (BitVec.ofNat 64 T.tb + 24#64) = 0#64 := by
  have hF := hT.F
  have ht := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e : s.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [f.env.sp]; exact ad8 _ _
  have e' : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  rw [e, e']
  exact ⟨ok (by omega) (by omega), f.tb, ok (by omega) (by omega), by rw [show s.getMem (BitVec.ofNat 64 (T.tb + 24)) = T.w 0 3 from f.env.tab 0 (by omega) 3 (by decide), f.fl]; decide⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive.Link Packed
open ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000

def hitCode := CODE_u_hit.take 11 ++ [0x00128c93#32,0x00130c13#32]
def hitSub := hitCode ++ [0x00018067#32]

def ownerHoleB1 : List (BitVec 32) := [
  0x200b8b93#32,0x0004b603#32,0x0084b683#32,0x0104b703#32,0x0204b783#32,0x0284b803#32,
  0x0304b883#32,0x01099313#32,0x006b8533#32,0x00040593#32,0x0f4000ef#32,0x1c90006f#32]

def exits (main scan : BitVec 32) : Exits :=
  ⟨main,0x4440106f,0xff418067,0xdb418067,scan⟩

/-! Yukon R-e (idea: RKursatV, submission 9f8877ef): the lower search runs the top search's walk at
`sharedPC` (0x31dc). The old walk words at `restPC` hold an entry jump to it, the signer's 92-word chains
block (moved from the end of the image), the two dispatchers that tell the searches apart by sp (the top
search runs at sp = 0xfa0000, the lower one below it), and 43 spare words. -/

def chainsWords : List (BitVec 32) := [
  0x00002537#32,0x5e050513#32,0x000285b7#32,0x00001637#32,0x26060613#32,0x00000693#32,
  0x01500713#32,0x03600793#32,0x00100813#32,0x0e0000ef#32,0x0001a2b7#32,0x0482b603#32,
  0x00860613#32,0x00000693#32,0x01600713#32,0x02b00793#32,0x00200813#32,0x0c0000ef#32,
  0x0001a2b7#32,0x0502b603#32,0x00860613#32,0x00000693#32,0x01500713#32,0x03600793#32,
  0x00100813#32,0x0a0000ef#32,0x000012b7#32,0x1002b583#32,0x3b200293#32,0x025585b3#32,
  0x0001a2b7#32,0x0582b603#32,0x00860613#32,0x00000693#32,0x01600713#32,0x001007b7#32,
  0x006f2837#32,0x78080813#32,0x00063283#32,0x02a00313#32,0x0062b3b3#32,0x407003b3#32,
  0x40530333#32,0x00737333#32,0x00658333#32,0x00431393#32,0x007783b3#32,0x00635293#32,
  0x00329293#32,0x005802b3#32,0x0003be03#32,0x0083be83#32,0x0002bf03#32,0x006f5f33#32,
  0x001f7f13#32,0x01c53023#32,0x01d53423#32,0x01e53823#32,0x02b58593#32,0x02050513#32,
  0x00860613#32,0x00168693#32,0xfae6e0e3#32,0x000042b7#32,0xff428067#32,0x0106b2b3#32,
  0x405782b3#32,0xfff28313#32,0x00063383#32,0x0063be33#32,0x41c00e33#32,0x40730333#32,
  0x01c37333#32,0x00431393#32,0x00331e13#32,0x01c383b3#32,0x007583b3#32,0x0003be03#32,
  0x0083be83#32,0x0103bf03#32,0x01c53023#32,0x01d53423#32,0x01e53823#32,0x00429393#32,
  0x00329e13#32,0x01c383b3#32,0x007585b3#32,0x02050513#32,0x00860613#32,0x00168693#32,
  0xf8e6eee3#32,0x00008067#32]

def d0Code : List (BitVec 32) := [0x00fa0cb7#32,0x0d916463#32,0x00000c13#32,0x00000c93#32,0x1b00106f#32]
def d8Code : List (BitVec 32) := [0x00fa01b7#32,0x0a316e63#32,0x1a40106f#32]
/-- Yukon R-g2: the paths block's words 66..75 (the sibling's last loads, the carry call, the remainder stores
and the loop set-up) and a jump to its copy loop at 0x1ac8, in the last 11 spare words at 0x2308. -/
def pathMidWords : List (BitVec 32) := [
  0x0082b583#32, 0x0102b603#32, 0x000052b7#32, 0xcb828293#32, 0x000280e7#32, 0x00a43023#32,
  0x00b43423#32, 0x01040413#32, 0x00195913#32, 0x00100813#32, 0x991ff06f#32]

def spareCode : List (BitVec 32) := List.replicate 32 0x00000013#32 ++ pathMidWords

def holeCode : List (BitVec 32) :=
  [0x5f80006f#32] ++ (chainsWords ++ (d0Code ++ (d8Code ++ spareCode)))

theorem hole_length : holeCode.length = 144 := rfl

def slotCode : List (BitVec 32) := [0xe51fe06f#32,0x00000c93#32,0xe5dfe06f#32]

abbrev sharedPC : Word := 0x31dc#64
abbrev d0PC : Word := 0x2268#64
abbrev d8PC : Word := 0x227c#64

structure Shared (im : Image) : Prop where
  /-- Yukon C18 + P5a: the shared walk in K18's form (its puts return through x1 = 0x3388, 7 more steps). -/
  walk : WalkW im sharedPC 0x3388 7
  /-- Yukon R-p1: word 143 jumps to the sp dispatcher at 0x2b40, which sends every walk back here. -/
  back : LoopBack im sharedPC
  slots : CodeAt im (sharedPC+572) slotCode
  /-- Yukon C18: the old walk entry at `restPC` reaches the walk in four steps with x1 = 0x3388. -/
  reenter : ∀ s : MachineState, s.pc = restPC → ∃ t, Steps im s 4 4 t ∧ t.pc = sharedPC ∧
    t.getReg .x1 = 0x3388 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a
  /-- Yukon P6a: shared hit-index unpack subroutine at 0x3318 inside the walk. -/
  hitSub : CodeAt im 0x3318 hitSub

def body (fail twin : BitVec 32) (rest : List (BitVec 32)) :=
  holeCode ++ ([0x00000513#32,fail,0xba1ff1ef#32,twin] ++ (ownerHoleB1 ++ (0x00000013#32 :: rest)))

abbrev stopPC : Word := 0x2334#64
abbrev outPC : Word := 0x2338#64
abbrev pickPC : Word := 0x2340#64
abbrev twinPC : Word := 0x2340#64
abbrev nextPC : Word := 0x2378#64

structure Linked (im : Image) : Prop where
  offers : PartnersAt im
  entry : CodeAt im restPC [0x5f80006f#32]
  chains : CodeAt im (restPC+4) chainsWords
  d0 : CodeAt im d0PC d0Code
  d8 : CodeAt im d8PC d8Code
  mid : CodeAt im 0x2308 pathMidWords
  start : CodeAt im (restPC+584) [0xba1ff1ef#32]
  stop : CodeAt im stopPC [0x00000513#32]
  ownB1 : CodeAt im 0x2344 ownerHoleB1
  again : CodeAt im (u1P 44) [0xdb418067#32]
  won : CodeAt im (startPC+4) [0x4440106f#32]
  lost : CodeAt im (startPC+8) [0xff418067#32]
  jumps : ∀ s : MachineState,
    (s.pc = hitPC → Steps im s 1 1 (s.setPC (startPC+4))) ∧
    (s.pc = failPC → Steps im s 1 1 (s.setPC (startPC+8)))

section
variable (resume batch : List (BitVec 32)) (main scan fail twin : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := packedImage resume batch (exits main scan) (body fail twin rest) extra

theorem body_length : (body fail twin rest).length = 161 + rest.length := by
  simp only [body,List.length_append,hole_length,show ownerHoleB1.length = 12 from rfl,
    List.length_cons,List.length_nil]
  omega

theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main scan fail twin rest extra).byteSize =
      131400 + 4*rest.length + extra.length := by
  rw [image,packed_size _ _ _ _ _ space,body_length]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 131400 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main scan fail twin rest extra).Valid ⟨2754⟩ layout69 := by
  apply packed_valid _ _ _ _ _ space he ha
  rw [body_length]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 725+rest.length < 2^32) :
    let im := image resume batch main scan fail twin rest extra
    Linked im ∧ CodeAt im startPC [main] ∧ CodeAt im (scanPC+112) [scan] ∧
    CodeAt im outPC [fail] ∧ CodeAt im twinPC [twin] ∧ CodeAt im nextPC rest := by
  have len := body_length fail twin rest
  obtain ⟨ho,slots,again,_,sc,_,_,code,_⟩ :=
    packed_code resume batch (exits main scan) (body fail twin rest) extra space (by omega)
  have bd : 427+(signPost (exits main scan) (body fail twin rest)).length < 2^32 := by
    rw [post_length]; omega
  have jumps := offer_jumps _ _ extra (fallback_length resume batch space) bd
  refine ⟨⟨ho,CodeAt.sub code 0 1 (by omega),CodeAt.sub code 1 92 (by omega),CodeAt.sub code 93 5 (by omega),
    CodeAt.sub code 98 3 (by omega),CodeAt.sub code 133 11 (by omega),CodeAt.sub code 146 1 (by omega),
    CodeAt.sub code 144 1 (by omega),CodeAt.sub code 148 12 (by omega),again,
    CodeAt.sub slots 1 1 (by simp),CodeAt.sub slots 2 1 (by simp),fun s => (jumps s).2⟩,
    CodeAt.sub slots 0 1 (by simp),sc,CodeAt.sub code 145 1 (by omega),
    CodeAt.sub code 147 1 (by omega),?_⟩
  have a := CodeAt.sub code 161 rest.length (by omega)
  rw [show (body fail twin rest).drop 161 = rest from rfl,List.take_length] at a
  exact a
end

variable {im : Image} {s : MachineState}

theorem jump {p : Word} {w : BitVec 32} (code : CodeAt im p [w]) (d : BitVec 21)
    (dec : decodeInstruction w = some (.base (.JAL .x0 d))) (pc : s.pc = p) :
    Steps im s 1 1 (s.setPC (p + signExtend21 d)) := by
  have run := Steps.of_j ((CodeAt.fetch_at code 0 w rfl s (pc.trans (BitVec.add_zero p).symm)).trans dec)
  rwa [pc] at run

theorem enter (hc : Linked im) (pc : s.pc = restPC+584) :
    Steps im s 1 1 ((s.setReg .x3 pickPC).setPC rootPC) := by
  have hf : fetch im s = some (.base (.JAL .x3 0x1ffba0)) :=
    (CodeAt.fetch_at hc.start 0 _ rfl s (by simpa using pc)).trans rfl
  have hs : ordinaryStep s (.base (.JAL .x3 0x1ffba0)) =
      some ((s.setReg .x3 pickPC).setPC rootPC) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem return3 {p dst : Word} {op : BitVec 32} (code : CodeAt im p [op]) (d : BitVec 12)
    (dec : decodeInstruction op = some (.base (.JALR .x0 .x3 d))) (pc : s.pc = p)
    (target : (s.getReg .x3 + signExtend12 d) &&& ~~~1#64 = dst) :
    Steps im s 1 1 (s.setPC dst) := by
  have hf := (CodeAt.fetch_at code 0 op rfl s (by simpa using pc)).trans dec
  have hs : ordinaryStep s (.base (.JALR .x0 .x3 d)) = some (s.setPC dst) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg]
    exact congrArg s.setPC target
  exact Steps.step hf hs (Steps.refl _)

theorem resume_run (hc : Linked im) (pc : s.pc = u1P 44) (link : s.getReg .x3 = pickPC) :
    Steps im s 1 1 (s.setPC restPC) :=
  return3 hc.again 0xdb4 rfl pc (by rw [link]; rfl)

theorem miss_exit (hc : Linked im) (pc : s.pc = failPC) :
    Steps im s 2 2 (s.setPC ((s.getReg .x3 + signExtend12 0xff4) &&& ~~~1#64)) :=
  ((hc.jumps s).2 pc).trans (return3 hc.lost 0xff4 rfl rfl rfl)

theorem win_exit (hc : Linked im) (pc : s.pc = hitPC) :
    Steps im s 2 2 (s.setPC 0x3318) :=
  ((hc.jumps s).1 pc).trans (jump hc.won 0x1444 rfl rfl)

shrincs_block zeroBlock := symRun {} [0x00000513#32] stopPC 1

theorem exhausted (hc : Linked im) (pc : s.pc = restPC+576) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound zeroBlock hc.stop s pc trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

/-! ### Yukon R-e: the entry jump and the two dispatchers (idea: RKursatV, submission 9f8877ef) -/

theorem slot0 (sh : Shared im) (pc : s.pc = sharedPC+572) : Steps im s 1 1 (s.setPC d0PC) := by
  have c : CodeAt im (sharedPC+572) [0xe51fe06f#32] := by simpa [slotCode] using CodeAt.sub sh.slots 0 1 (by decide)
  exact jump c 2092624#21 rfl pc

theorem slot8 (sh : Shared im) (pc : s.pc = sharedPC+580) : Steps im s 1 1 (s.setPC d8PC) := by
  have c : CodeAt im (sharedPC+580) [0xe5dfe06f#32] := CodeAt.sub sh.slots 2 1 (by decide)
  exact jump c 2092636#21 rfl pc

shrincs_block d0Test := symRun {} (d0Code.take 2) 0x2268#64 2
shrincs_block d0Top := symRun {} (d0Code.drop 2) 0x2270#64 3
shrincs_block d8Test := symRun {} (d8Code.take 2) 0x227c#64 2
shrincs_block d8Top := symRun {} (d8Code.drop 2) 0x2284#64 1

theorem d0_test (hc : Linked im) (pc : s.pc = d0PC) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then restPC+576 else d0PC+8) ∧
      RegsPreserved [.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im d0PC (d0Code.take 2) := by simpa using CodeAt.sub hc.d0 0 2 (by decide)
  refine ⟨_,symRun_sound d0Test c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9012#64 else 8816#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem d8_test (hc : Linked im) (pc : s.pc = d8PC) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then restPC+584 else d8PC+8) ∧
      RegsPreserved [.x3] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im d8PC (d8Code.take 2) := by simpa using CodeAt.sub hc.d8 0 2 (by decide)
  refine ⟨_,symRun_sound d8Test c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9020#64 else 8836#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem lower_ult {s : MachineState} {F : Nat} (sp : s.getReg .x2 = BitVec.ofNat 64 F)
    (lt : F < 0xfa0000) : (s.getReg .x2).ult 0xfa0000#64 = true := by
  rw [sp]; simp [BitVec.ult]; omega

theorem miss_lower (hc : Linked im) (sh : Shared im) (pc : s.pc = sharedPC+572)
    (ult : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = restPC+576 ∧ RegsPreserved [.x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,run,pt,g,m⟩ := d0_test hc (s := s.setPC d0PC) rfl
  rw [if_pos (by rw [MachineState.getReg_setPC]; exact ult)] at pt
  exact ⟨t,(slot0 sh pc).trans run,pt,fun r hr => (g r hr).trans MachineState.getReg_setPC,
    fun a => (m a).trans MachineState.getMem_setPC⟩

theorem accept_lower (hc : Linked im) (sh : Shared im) (pc : s.pc = sharedPC+580)
    (ult : (s.getReg .x2).ult 0xfa0000#64 = true) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = restPC+584 ∧ RegsPreserved [.x3] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,run,pt,g,m⟩ := d8_test hc (s := s.setPC d8PC) rfl
  rw [if_pos (by rw [MachineState.getReg_setPC]; exact ult)] at pt
  exact ⟨t,(slot8 sh pc).trans run,pt,fun r hr => (g r hr).trans MachineState.getReg_setPC,
    fun a => (m a).trans MachineState.getMem_setPC⟩

theorem miss_top (hc : Linked im) (sh : Shared im) (pc : s.pc = sharedPC+572)
    (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3428 ∧ t.getReg .x24 = 0 ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,run,pu,g,m⟩ := d0_test hc (s := s.setPC d0PC) rfl
  rw [if_neg (by rw [MachineState.getReg_setPC,sp]; decide)] at pu
  have c : CodeAt im (d0PC+8) (d0Code.drop 2) := CodeAt.sub hc.d0 2 3 (by decide)
  refine ⟨_,((slot0 sh pc).trans run).trans (symRun_sound d0Top c u pu trivial),rfl,rfl,rfl,?_,?_⟩
  · have gt : RegsPreserved [.x24,.x25] u (d0Top.res.toState u) := SymState.regsPreserved rfl u _
    exact fun r hr => (gt r hr).trans ((g r (fun h => hr (by simp_all))).trans MachineState.getReg_setPC)
  · exact fun a => ((SymState.memEq_of_nil rfl u _) a).trans ((m a).trans MachineState.getMem_setPC)

theorem accept_top (hc : Linked im) (sh : Shared im) (pc : s.pc = sharedPC+580)
    (sp : s.getReg .x2 = 0xfa0000#64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x3428 ∧ RegsPreserved [.x3] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,run,pu,g,m⟩ := d8_test hc (s := s.setPC d8PC) rfl
  rw [if_neg (by rw [MachineState.getReg_setPC,sp]; decide)] at pu
  have c : CodeAt im (d8PC+8) (d8Code.drop 2) := CodeAt.sub hc.d8 2 1 (by decide)
  refine ⟨_,((slot8 sh pc).trans run).trans (symRun_sound d8Top c u pu trivial),rfl,?_,?_⟩
  · have gt : RegsPreserved [] u (d8Top.res.toState u) := SymState.regsPreserved rfl u _
    exact fun r hr => (gt r (by simp)).trans ((g r hr).trans MachineState.getReg_setPC)
  · exact fun a => ((SymState.memEq_of_nil rfl u _) a).trans ((m a).trans MachineState.getMem_setPC)

theorem fail_run (hc : Linked im) (pc : s.pc = failPC) (link : s.getReg .x3 = pickPC) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = outPC ∧ t.getReg .x10 = 0 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := miss_exit hc pc
  rw [link] at a
  obtain ⟨t,c,p,z,g,m⟩ := exhausted hc (s := s.setPC stopPC) rfl
  exact ⟨_,a.trans c,p,z,g,m⟩

abbrev hitClob := [Reg.x5,.x6,.x7,.x24,.x25,.x28]
shrincs_block indices := symRun {} (hitCode.take 8) 0x3318#64 8
shrincs_block exchange := symRun {} ((hitCode.drop 8).take 3) 0x3338#64 3
shrincs_block oneBased := symRun {} (hitCode.drop 11) 0x3344#64 2

private theorem index_eq {p b : Word} {B y : Nat} (base : b + 24#64 = BitVec.ofNat 64 B)
    (ptr : p = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536) :
    (p-b) / 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 y := by
  have h : p-b = BitVec.ofNat 64 (24*(y+1)) := by
    rw [ptr,BitVec.ofNat_add,← base,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
    rw [BitVec.add_assoc,BitVec.add_comm (24#64),BitVec.add_comm b,BitVec.add_sub_cancel]
  have div : (p-b) / 24#64 = BitVec.ofNat 64 (y+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [h,BitVec.toNat_udiv,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega : y+1 < 2^64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 24)
  rw [div,ofN_dec]

theorem hitSub_run (hhit : CodeAt im 0x3318 hitSub) (pc : s.pc = 0x3318) {ret : Word}
    (link : (s.getReg .x3 + signExtend12 0) &&& ~~~1#64 = ret) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 14 ∧ Steps im s n (n+3) t ∧ t.pc = ret ∧
      t.getReg .x24 = BitVec.ofNat 64 ((prU st e y).1+1) ∧
      t.getReg .x25 = BitVec.ofNat 64 ((prU st e y).2+1) ∧
      RegsPreserved hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3318 (hitCode.take 8) := by
    have h := CodeAt.sub hhit 0 8 (by decide)
    rwa [show (hitSub.drop 0).take 8 = hitCode.take 8 by decide] at h
  have cSwap : CodeAt im 0x3338 ((hitCode.drop 8).take 3) := by
    have h := CodeAt.sub hhit 8 3 (by decide)
    rwa [show (hitSub.drop 8).take 3 = (hitCode.drop 8).take 3 by decide] at h
  have endCode : CodeAt im 0x3344 (hitCode.drop 11) := by
    have h := CodeAt.sub hhit 11 2 (by decide)
    rwa [show (hitSub.drop 11).take 2 = hitCode.drop 11 by decide] at h
  have retCode : CodeAt im 0x334c [0x00018067#32] := CodeAt.sub hhit 13 1 (by decide)
  have run : Steps im s 8 11 (indices.res.toState s) :=
    symRun_sound indices c s pc (by
      simp only [Result.obligs,indices.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ubase]
      decide)
  let u := indices.res.toState s
  have ys : u.getReg .x5 = BitVec.ofNat 64 y := index_eq base ptr hy
  have es : u.getReg .x6 = BitVec.ofNat 64 e := by
    change s.getMem (s.getReg .x27+128#64) = _
    rw [ubase]; exact fixed
  have side : u.pc = if st%2 = 1 then 0x3344 else 0x3338 := by
    simp only [u,Result.toState_pc,indices.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if s.getMem (s.getReg .x27+136#64) = s.getReg .x27+32#64 then _ else _) = _
    rw [ubase]
    change (if ub s 136 = _ then _ else _) = _
    rw [dest]
    unfold ptU
    split <;> decide
  have g : RegsPreserved hitClob s u := SymState.regsPreserved rfl s _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  change Steps im s 8 11 u at run
  generalize u = v at ys es side g mem run
  by_cases odd : st%2 = 1
  · rw [if_pos odd] at side
    have finish := symRun_sound oneBased endCode v side trivial
    have gf : RegsPreserved hitClob s (oneBased.res.toState v) :=
      g.trans (SymState.regsPreserved (clob := hitClob) rfl v _) (by decide) (by decide)
    have retStep := return3 (dst := ret) retCode 0 rfl (s := oneBased.res.toState v) rfl
      (by rw [gf .x3 (by decide)]; exact link)
    refine ⟨_,11,by decide,(run.trans finish).trans retStep,rfl,?_,?_,gf,fun a => mem a⟩
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_pos odd,BitVec.ofNat_add]
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_pos odd,BitVec.ofNat_add]
  · rw [if_neg odd] at side
    have swap := symRun_sound exchange cSwap v side trivial
    have finish := symRun_sound oneBased endCode _ (show (exchange.res.toState v).pc = 0x3344 from rfl) trivial
    have g' : RegsPreserved hitClob v (exchange.res.toState v) := SymState.regsPreserved rfl v _
    have gf : RegsPreserved hitClob s (oneBased.res.toState (exchange.res.toState v)) :=
      (g.trans (c := hitClob) g' (by decide) (by decide)).trans
        (SymState.regsPreserved (clob := hitClob) rfl _ _) (by decide) (by decide)
    have retStep := return3 (dst := ret) retCode 0 rfl (s := oneBased.res.toState (exchange.res.toState v)) rfl
      (by rw [gf .x3 (by decide)]; exact link)
    refine ⟨_,14,le_rfl,((run.trans swap).trans finish).trans retStep,rfl,?_,?_,gf,fun a => mem a⟩
    · change v.getReg .x5 + 1#64 = _
      rw [ys,prU,if_neg odd,BitVec.ofNat_add]
    · change v.getReg .x6 + 1#64 = _
      rw [es,prU,if_neg odd,BitVec.ofNat_add]

theorem hit_run (hc : Linked im) (hhit : CodeAt im 0x3318 hitSub) (pc : s.pc = hitPC) (link : s.getReg .x3 = pickPC) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B+24*y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 16 ∧ Steps im s n (n+3) t ∧ t.pc = twinPC ∧
      t.getReg .x24 = BitVec.ofNat 64 ((prU st e y).1+1) ∧
      t.getReg .x25 = BitVec.ofNat 64 ((prU st e y).2+1) ∧
      RegsPreserved hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : Steps im s 2 2 (s.setPC 0x3318) := win_exit hc pc
  obtain ⟨t,n,hn,run,pt,x24,x25,g,m⟩ :=
    hitSub_run hhit (s := s.setPC 0x3318) rfl (ret := twinPC) (by rw [MachineState.getReg_setPC,link]; rfl)
      base ptr hy ubase fixed dest
  exact ⟨t,2+n,by omega,(pre.trans run).of_eq rfl (by omega),pt,x24,x25,g,m⟩

abbrev ResultP := Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)
def changed := Reg.x3 :: Reg.x24 :: rootClob

def After (U : Up) (F n j : Nat) (h : HalfP) (s t : MachineState) (r : ResultP) (κ m : Nat) : Prop :=
  RegsPreserved changed s t ∧ MemEqOutside (rootRange F) s t ∧ m ≤ n ∧
  match r with
  | .inr (n',j') =>
    t.pc = restPC ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) ∧
    t.getReg .x23 = 135 ∧ t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0 ∧
    ub t 112 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧
    1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧ κ ≤ 45 + 58*m + 13800*(j-j')
  | .inl none => t.pc = outPC ∧ t.getReg .x10 = 0 ∧ κ ≤ 41 + 58*m + 13800*(j+1)
  | .inl (some (p,a)) =>
    t.pc = twinPC ∧ κ ≤ 57 + 58*m + 13800*(j+1) ∧ p ∈ h.q ∧
    t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
    ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem finish (hc : Linked im) (hhit : CodeAt im 0x3318 hitSub) {U : Up} {F B n j κ m : Nat} {h : HalfP}
    {t : MachineState} {r : ResultP} (post : RootPost U F B n j h ((s.setReg .x3 pickPC).setPC rootPC) t r κ m)
    (bounds : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length)
    (left : h.l.es.length < 65536) (right : h.r.es.length < 65536) :
    ∃ v a b, Steps im t a b v ∧ a ≤ b ∧ b ≤ 19 ∧ After U F n j h s v r (1+κ+b) m := by
  obtain ⟨regs,mem,le,H⟩ := post
  have link : t.getReg .x3 = pickPC := regs .x3 (by decide)
  have old : RegsPreserved changed s t := by
    intro r hr
    refine (regs r ?_).trans ?_
    · exact fun h => hr (by simp [changed,h])
    · cases r <;> first | rfl | exact False.elim (hr (by decide))
  rcases r with (_|⟨p,z⟩)|⟨n',j'⟩
  · obtain ⟨v,run,pc,r10,gr,mr⟩ := fail_run hc H.1 link
    exact ⟨_,_,_,run,le_rfl,by decide,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pc,r10,by have := H.2; omega⟩
  · obtain ⟨pc,bill,hp,base,ubase,dest,⟨e,y,eq,fixed,ptr⟩,ds,dec,ok,digs⟩ := H
    have hy : y < 65536 := by
      have valid := bounds p hp
      rw [eq,prU] at valid
      split at valid <;> simp only at valid <;> omega
    obtain ⟨v,a,ha,run,pv,vl,vr,gr,mr⟩ := hit_run hc hhit pc link base ptr hy ubase fixed dest
    exact ⟨_,_,_,run,by omega,by omega,old.trans gr (by decide) (by decide),
      fun a ha => (mr a).trans (mem a ha),le,pv,by omega,hp,by rw [eq]; exact vl,
      by rw [eq]; exact vr,ds,dec,ok,fun i hi => (mr _).trans (digs i hi)⟩
  · obtain ⟨pc,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,bill⟩ := H
    exact ⟨_,_,_,resume_run hc pc link,le_rfl,by decide,old,mem,le,
      rfl,v8,v9,v23,vq,vn,vj,n1,n2,n3,j2,by omega⟩

structure Popped (d : Plan) (U : Up) (F n j : Nat) (h : HalfP) (s : MachineState) : Prop where
  pc : s.pc = restPC+584
  source : ∃ u p q, Cursor d u 1 h.s h.q ∧ MemEqOutside (takeRange 1) u s ∧
    h.q = p::q ∧ s.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ s.getReg .x25 = BitVec.ofNat 64 (p.2+1)
  bounds : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length
  row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1)
  left : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 2+8))) 0).toNat = d.entry 2
  right : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr 3+8))) 0).toNat = d.entry 3
  sl : RootSlab s (d.entry 2) h.l
  sr : RootSlab s (d.entry 3) h.r
  fix : OfferFix U s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  offers : ub s 112 = BitVec.ofNat 64 n
  budget : ub s 120 = BitVec.ofNat 64 j

set_option maxRecDepth 8000 in
theorem queue_run (hc : Linked im) (hhit : CodeAt im 0x3318 hitSub) {d : Plan} {U : Up} {F n j k : Nat} {h : HalfP} {c : Ctx}
    (a : Popped d U F n j h s) (up : UpOK U) (fa : F%8 = 0) (fl : MS_TAB_END+48 ≤ F)
    (fh : F+144 ≤ Survive.RO_FOLD_ODD)
    (ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w)
    (nz : 1 ≤ n) (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt im s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)
      (63 + 58*h.q.length + 13800*(j+1)) (After U F n j h s) := by
  obtain ⟨u,p,q,cur,mem,pq,xl,xr⟩ := a.source
  have main := packed_offers hc.offers (s := (s.setReg .x3 pickPC).setPC rootPC) rfl cur mem pq a.bounds a.row xl xr
    a.left a.right
    ⟨a.sl.align,a.sl.low,a.sl.high,a.sl.short,a.sl.values⟩
    ⟨a.sr.align,a.sr.low,a.sr.high,a.sr.short,a.sr.values⟩
    up (a.fix.placed (fun _ _ => rfl)) a.sp fa fl fh a.offers a.budget ask nz hn hj
  rw [← bind_pure (offP ..)]
  refine (Amt.steps (Q := After U F n j h s) (k1 := 1)
    (K := 62 + 58*h.q.length + 13800*(j+1)) (enter hc a.pc) le_rfl le_rfl
    (Amt.bind main (by clear * - j h; omega) ?_)).mono (by clear * - j h; omega) (fun _ _ _ _ _ h => h)
  intro t r κ m bound post
  obtain ⟨v,x,y,run,xy,le,hv⟩ := finish (s := s) hc hhit post a.bounds a.sl.short a.sr.short
  refine (Amt.steps (k1 := y) (K := 0) run xy le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [Nat.add_zero,Nat.add_zero,← Nat.add_assoc]
  exact ⟨hv.1,hv.2.1,hv.2.2⟩

set_option maxRecDepth 8000

/-- Only the root uses the WOTS query. The two recursive readers see
the unmodified HT oracle at every height, including shallow leaves. -/
theorem next_below (c : Ctx) (K y tr lf : Nat) (l : Tr) {k : Nat} (x : Nat) (lt : k < K) :
    nextP (upCtx c K y tr lf) l k x = nextP c l k x := by
  induction l generalizing k x with
  | tip n =>
    funext a
    cases a <;> simp only [nextP,tipP,upCtx,if_neg lt.ne]
  | join m n l r hl hr =>
    funext a
    cases a with
    | tip => rfl
    | join es a b st q =>
      rw [nextP,nextP,hl _ (by omega),hr _ (by omega)]
      simp only [askP,upCtx,if_neg lt.ne]

structure Job where
  d : WalkPlan
  U : Up
  ends : List (List Node)
  F : Nat
  m : Nat
  n : Nat
  l : Tr
  r : Tr

namespace Job
variable {J : Job} {s t u : MachineState} {n j : Nat} {h : HalfP} {im : Image}

def k (J : Job) := htHeight J.d.layer
def ctx (J : Job) := upCtx (htCtx J.d.layer J.d.tree J.ends) J.k J.U.y J.U.tree J.U.lf
def judge (J : Job) := accU (skipOK J.U.y) J.U.y J.U.cr
def writes (J : Job) := [(0x1000,0x1060),(0x40000,J.d.rowEnd),(0x700000,J.d.limit)] ++
  rootRange J.F

structure Valid (J : Job) : Prop where
  plan : J.d.Valid
  eq : htShape J.d.layer = .join J.m J.n J.l J.r
  up : UpOK J.U
  align : J.F%8 = 0
  low : MS_TAB_END+48 ≤ J.F
  high : J.F+144 ≤ Survive.RO_FOLD_ODD
  /-- Yukon R-e: the lower search runs below the top search's sp (the dispatchers compare sp). -/
  below : J.F+144 ≤ 0xfa0000
  /-- Yukon R-p1: the lower search runs above the F grid's sp (the walk's dispatcher compares sp). -/
  grid : 0xf91000 ≤ J.F

theorem Valid.loc (v : J.Valid) : Located J.d.layer (.join J.m J.n J.l J.r) 1 J.k 0 := by
  refine ⟨(by decide : ∀ l < 4, htHeight l ≤ 10) _ J.d.layer.isLt,by decide,0,v.eq.symm⟩

theorem Valid.rows (v : J.Valid) (hd : J.d.Descriptors s J.ends) :
    Rows J.d s J.ends (.join J.m J.n J.l J.r) 1 J.k 0 := v.eq ▸ hd.1

abbrev Live (J : Job) (s : MachineState) (h : HalfP) :=
  Filling J.d J.m J.n J.l J.r 1 [] s h

structure State (J : Job) (s : MachineState) (n j : Nat) : Prop where
  desc : J.d.Descriptors s J.ends
  fix : OfferFix J.U s
  sp : s.getReg .x2 = BitVec.ofNat 64 J.F
  offers : ub s 112 = BitVec.ofNat 64 n
  skips : ub s 120 = BitVec.ofNat 64 j
  tree : s.getMem 0x1008 = BitVec.ofNat 64 J.d.tree
  table : s.getReg .x18 = 0x40000
  packet : s.getReg .x22 = 0x1000
  radix : s.getReg .x23 = 135

theorem State.walk (a : J.State s n j) (f : Fixed J.d s t) : J.State t n j := by
  have bounds := J.d.bounds
  have read (z : Nat) (le : z ≤ 120) : ub t z = ub s z := by
    apply f.mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g := a.fix
  refine ⟨f.descriptors a.desc,⟨(read _ (by decide)).trans g.hd,(read _ (by decide)).trans g.tree,
    (read _ (by decide)).trans g.z6,(read _ (by decide)).trans g.z7,
    (read _ (by decide)).trans g.cr,(read _ (by decide)).trans g.m,g.addr,?_⟩,
    (f.regs _ (by decide)).trans a.sp,(read _ (by decide)).trans a.offers,
    (read _ (by decide)).trans a.skips,f.tree.trans a.tree,(f.regs _ (by decide)).trans a.table,
    (f.regs _ (by decide)).trans a.packet,(f.regs _ (by decide)).trans a.radix⟩
  apply ro_frame g.ro f.mem
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Survive.RO_FOLD_ODD
  omega

theorem Valid.read (v : J.Valid) (mem : MemEqOutside (rootRange J.F) s t)
    (b : Nat) (lo : 0x40000 ≤ b) (hi : b < 0xdad2a0)
    (out : b < stateAddr 1+32 ∨ stateAddr 1+40 ≤ b) :
    t.getMem (BitVec.ofNat 64 b) = s.getMem (BitVec.ofNat 64 b) := by
  have := v.low
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [UB,rootRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold MS_TAB_END at *
  omega

theorem Valid.frame (v : J.Valid) (mem : MemEqOutside (rootRange J.F) s t) :
    RowFrame J.d s t := by
  have bounds := J.d.bounds
  refine ⟨fun i hi off ho k => v.read mem _ ?_ ?_ ?_,fun z l h => v.read mem _ (by omega)
    (by omega) (by unfold stateAddr; omega)⟩ <;> unfold stateAddr <;> omega

theorem State.again (a : J.State s n j) (v : J.Valid)
    (reg : RegsPreserved changed s t) (mem : MemEqOutside (rootRange J.F) s t)
    (r : t.getReg .x23 = 135) {n' j' : Nat}
    (b : ub t 112 = BitVec.ofNat 64 n') (c : ub t 120 = BitVec.ofNat 64 j') :
    J.State t n' j' := by
  have lo : 0xdd3000+48 ≤ J.F := v.low
  have read (z : Nat) (le : z < 16 ∨ 48 ≤ z ∧ z < 64 ∨ 96 ≤ z ∧ z < 112) :
      ub t z = ub s z := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g := a.fix
  refine ⟨(v.frame mem).descriptors a.desc,⟨(read _ (by decide)).trans g.hd,
    (read _ (by decide)).trans g.tree,(read _ (by decide)).trans g.z6,(read _ (by decide)).trans g.z7,
    (read _ (by decide)).trans g.cr,(read _ (by decide)).trans g.m,g.addr,?_⟩,
    (reg _ (by decide)).trans a.sp,b,c,(mem _ ?_).trans a.tree,(reg _ (by decide)).trans a.table,
    (reg _ (by decide)).trans a.packet,r⟩
  · apply ro_frame g.ro mem
    have := v.high
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    unfold Survive.RO_FOLD_ODD at *
    omega
  · simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [show (0x1008 : Word).toNat = 4104 from rfl]
    omega

theorem Live.again (a : J.Live s h) (v : J.Valid) (hd : J.d.Descriptors s J.ends)
    (mem : MemEqOutside (rootRange J.F) s t)
    (empty : t.getMem (BitVec.ofNat 64 (stateAddr 1+32)) = 0) :
    J.Live t {h with q := []} := by
  have cur : Cursor J.d t 1 h.s [] :=
    ⟨by rw [v.read mem _ (by decide) (by decide) (by decide),a.tree.2.2.1.1],
      [],by rw [empty]; rfl,True.intro,rfl⟩
  exact ⟨(a.tree.replaceQueue v.plan (v.rows hd) a.even a.refs (fun _ => rfl) (v.read mem) cur).2,
    a.even,⟨by simp,a.refs.2⟩⟩

theorem chain_eq {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L M : List Nat}, Chain f s eb L → Chain f s eb M → hd1 L = hd1 M → L = M
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [hd1] at h
  | _ :: _, [], _, _, h => by simp [hd1] at h
  | x :: L, y :: M, a, b, h => by
    obtain rfl : x = y := by simpa [hd1] using h
    rw [chain_eq a.2 b.2 (a.1.symm.trans b.1)]

theorem chain_suf {f : Nat} {s : MachineState} {eb : Nat} : ∀ (A : List Nat) {B : List Nat}, Chain f s eb (A ++ B) → Chain f s eb B
  | [], _, h => h
  | _ :: A, _, h => chain_suf A h.2

theorem chain_nodup {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L : List Nat}, Chain f s eb L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    refine List.nodup_cons.2 ⟨fun hx => ?_, chain_nodup h.2⟩
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    have h2 : Chain f s eb (x :: B) := chain_suf A (e ▸ h.2)
    have := congrArg List.length (chain_eq h h2 rfl)
    rw [e] at this; simp at this; omega

theorem Live.length (a : J.Live s h) : h.q.length ≤ max J.l.cap J.r.cap := by
  obtain ⟨_,xs,_,ch,eq⟩ := a.tree.2.2.1
  unfold partners at eq
  have sub : xs ⊆ List.range (max J.l.cap J.r.cap) := by
    intro x hx
    have e := a.refs.1
    rw [eq] at e
    have z := e _ (List.mem_map_of_mem hx)
    have l := Z.Even.capZ a.even.2.2.2.1
    have r := Z.Even.capZ a.even.2.2.2.2
    rw [List.mem_range]
    split at z <;> simp only at z <;> omega
  rw [eq,List.length_map]
  simpa using (List.subperm_of_subset (chain_nodup ch) sub).length_le

theorem Valid.slab (v : J.Valid) {i k x : Nat} {b : PSt} {l : Tr}
    (lo : 2 ≤ i) (hi : i < 2*J.d.width) (rows : Rows J.d s J.ends l i k x)
    (a : Packed.TreeAt J.d s l i b) (e : Even l b) : RootSlab s (J.d.entry i) b := by
  obtain ⟨_,le,tip,sl⟩ := a.saved rows e
  obtain ⟨al,low,_,cap,_⟩ := v.plan.1 i lo hi
  have lim := WalkPlan.entry_room v.plan lo hi
  have bounds := J.d.bounds
  have endB := (WalkPlan.bucket_room v.plan (i := 1) le_rfl (by omega)).2
  exact RootSlab.of_saved sl al low (by unfold MS_TAB_END; omega) (by omega)

theorem dequeue (hc : Linked im) (sh : Shared im) (v : J.Valid) (a : J.State s n j) (live : J.Live s h)
    (hp : s.pc = sharedPC+160) (here : Here s 1) (head : (s.getReg .x6).toNat = headAt s 1)
    (ne : h.q ≠ []) :
    ∃ t z, z ≤ 46 ∧ Steps im s z z t ∧ Fixed J.d s t ∧
      J.Live t {h with q := h.q.tail} ∧ Popped J.d J.U J.F n j h t := by
  obtain ⟨l,r,st,qs⟩ := h
  cases qs with
  | nil => exact absurd rfl ne
  | cons p q =>
    have rows := v.rows a.desc
    obtain ⟨t0,z0,hz0,run0,pt0,xl0,xr0,reg0,mem0,cur0,_⟩ :=
      take_runW sh.walk s hp v.plan a.desc rows live.tree live.even
        (live.refs.1 p List.mem_cons_self) v.loc.1 (by decide) here a.packet a.tree head
    rw [if_pos rfl] at pt0
    -- Yukon R-e: the accepted exit dispatches back to the lower search (x3 changes, memory does not)
    have below := v.below
    obtain ⟨t,run8,pt,g8,m8⟩ := accept_lower hc sh pt0 (lower_ult ((reg0 _ (by decide)).trans a.sp) (by omega))
    have out0 : MemEqOutside (joinRange 1) s t0 := by
      intro b hb
      apply mem0
      simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hb ⊢
      omega
    have bounds := J.d.bounds
    have fixed0 := ask_fixed (d := J.d) (i := 1) (by omega) reg0 out0
    have f8 : Fixed J.d t0 t :=
      ⟨by unfold countAt; rw [m8],fun _ _ _ _ _ => m8 _,m8 _,fun _ _ => m8 _,
        fun r hr => g8 r ((by decide : ∀ r ∈ [Reg.x1,.x2,.x18,.x22,.x23], r ∉ [Reg.x3]) r hr)⟩
    have fixed := fixed0.trans f8
    have next0 := (live.tree.take v.plan rows live.even live.refs (fun _ => rfl) out0 cur0).2
    have b0 := a.walk fixed0
    have live1 : J.Live t0 ⟨l,r,st,q⟩ :=
      ⟨next0,live.even,⟨fun y hy => live.refs.1 y (List.mem_cons_of_mem _ hy),live.refs.2⟩⟩
    have live2 : J.Live t ⟨l,r,st,q⟩ := Filling.same live1 v.plan (v.rows b0.desc) m8
    have b := a.walk fixed
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows b.desc
    have mem : MemEqOutside (takeRange 1) s t := fun b hb => (m8 b).trans (mem0 b hb)
    have xl : t.getReg .x24 = BitVec.ofNat 64 (p.1+1) := (g8 _ (by decide)).trans xl0
    have xr : t.getReg .x25 = BitVec.ofNat 64 (p.2+1) := (g8 _ (by decide)).trans xr0
    refine ⟨t,z0+3,by omega,run0.trans run8,fixed,live2,pt,
      ⟨s,p,q,live.tree.2.2.1,mem,rfl,xl,xr⟩,live.refs.1,
      (g8 _ (by decide)).trans ((reg0 _ (by decide)).trans here.row),
      (b.desc.2 2 le_rfl (by omega)).2,(b.desc.2 3 (by decide) (by omega)).2,
      v.slab le_rfl (by omega) rl live2.tree.2.2.2.2.1 live.even.2.2.2.1,
      v.slab (by decide) (by omega) rr live2.tree.2.2.2.2.2 live.even.2.2.2.2,
      b.fix,b.sp,b.offers,b.skips⟩

abbrev space (J : Job) := Z.most J.l + Z.most J.r
abbrev used (h : HalfP) := Z.have' h.l + Z.have' h.r

theorem Live.budget (a : J.Live s h) :
    used h ≤ J.space ∧ h.s ≤ J.l.cap+J.r.cap := by
  have ⟨_,ll,lr,el,er⟩ := a.even
  have := Z.Even.capZ el
  have := Z.Even.capZ er
  exact ⟨Nat.add_le_add (Z.Even.mostZ el) (Z.Even.mostZ er),by omega⟩

theorem fill (sh : Shared im) (v : J.Valid) (a : J.State s n j) (live : J.Live s h)
    (hp : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388) (here : Here s 1) (empty : h.q = []) :
    Amt im s (fillP J.m (nextP J.ctx J.l (J.k-1) 0) (nextP J.ctx J.r (J.k-1) 1)
      (J.l.cap+J.r.cap) h) (192*(J.space-used h)+300) fun t y cost calls =>
      FillPost sharedPC J.d J.m J.n J.l J.r 1 [] s h t y cost calls ∧
      (y.2.q ≠ [] → h.s < y.2.s) := by
  obtain ⟨pos,_,ll,rr⟩ := v.loc.join
  have fl := fill_okW (i := 1) sh.walk sh.back v.plan (next_okW sh.walk sh.back v.plan (by decide) ll)
    (next_okW sh.walk sh.back v.plan (by decide) rr)
    s [] h (J.l.cap+J.r.cap) (by omega) (fun _ => rfl) a.desc (v.rows a.desc)
    hp here a.packet a.radix
    (by rw [a.sp,bv_ofNat_toNat_of_lt (by have := v.below; omega)]; exact v.grid) ra1 a.tree live
  have fk := v.loc.failure
  have := v.loc.1
  rw [Z.fz] at fk
  unfold ctx
  rw [next_below _ _ _ _ _ J.l _ (by omega),next_below _ _ _ _ _ J.r _ (by omega)]
  have g := SimRun.inv fl (fill_advance _ h)
  refine g.conseq (by unfold space used; omega) ?_
  rintro t y c ⟨⟨b,hb,hs,hc,post⟩,adv⟩ _
  exact ⟨b,by unfold space used; omega,hs,hc,post,adv.2 empty⟩

abbrev Answer := Option ((VT × VT) × BitVec 256)

def Hit (J : Job) (t : MachineState) (y : Answer) :=
  t.pc = twinPC ∧ J.d.Descriptors t J.ends ∧
  ∃ (l r : PSt) (p : Nat × Nat) (a : BitVec 256),
    Packed.TreeAt J.d t J.l 2 l ∧ Packed.TreeAt J.d t J.r 3 r ∧
    Even J.l l ∧ Even J.r r ∧ Indexed l ∧ Indexed r ∧
    p.1 < l.es.length ∧ p.2 < r.es.length ∧
    t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
    (∃ ds, decodeHWotsTarget J.U.y J.U.cr a = some ds ∧ skipOK J.U.y ds = true ∧
      WDigs t ds (htL J.U.y)) ∧
    y = (if l.twins || r.twins then none else some ((l.pick p.1,r.pick p.2),a))

def Exit (J : Job) (t : MachineState) (y : Answer) :=
  t.getReg .x2 = BitVec.ofNat 64 J.F ∧
    ((t.pc = outPC ∧ t.getReg .x10 = 0 ∧ y = none) ∨ J.Hit t y)

theorem wrWalk (f : Fixed J.d s t) : MemEqOutside J.writes s t :=
  fun p hp => f.mem p (fun r hr => hp r (List.mem_append_left _ hr))

theorem wrQueue (mem : MemEqOutside (rootRange J.F) s t) : MemEqOutside J.writes s t :=
  fun p hp => mem p (fun r hr => hp r (List.mem_append_right _ hr))

/-- The extra queue allowance is needed only for a terminal scan. Every
restart pays 38 for popping, 2 for dispatch and 45 for the offer wrapper; Yukon R-e: plus 3 for the
exit dispatcher; Yukon C18: plus 4 for the re-entry (the entry jump and the trampoline, x1 = 0x3388). -/
def price (J : Job) (f n j : Nat) (h : HalfP) :=
  192*(J.space-used h) + 97*f + 58*n + 13800*(j+1) + 58*max J.l.cap J.r.cap + 300

def Post (J : Job) (s : MachineState) (n : Nat) (h : HalfP)
    (t : MachineState) (y : Answer) (_cost calls : Nat) :=
  MemEqOutside J.writes s t ∧ J.Exit t y ∧ calls + used h ≤ J.space+n

/-- Yukon C18: a state that differs from a `State` only in x1 (the re-entry trampoline). -/
theorem State.x1 (a : J.State s n j) (mem : ∀ p, t.getMem p = s.getMem p) (g : RegsPreserved [.x1] s t) :
    J.State t n j := by
  have rf : RowFrame J.d s t := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have gf := a.fix
  refine ⟨rf.descriptors a.desc,⟨(mem _).trans gf.hd,(mem _).trans gf.tree,(mem _).trans gf.z6,
    (mem _).trans gf.z7,(mem _).trans gf.cr,(mem _).trans gf.m,gf.addr,?_⟩,
    (g _ (by decide)).trans a.sp,(mem _).trans a.offers,(mem _).trans a.skips,(mem _).trans a.tree,
    (g _ (by decide)).trans a.table,(g _ (by decide)).trans a.packet,(g _ (by decide)).trans a.radix⟩
  exact ro_frame gf.ro (fun p _ => mem p : MemEqOutside [] s t) (by simp)

/-- Yukon C18: the search rounds from the shared walk with x1 = 0x3388 (the first round comes from the
searches' entry word 106; a restart re-enters through `restPC` and `Shared.reenter`). -/
theorem try_shared (hc : Linked im) (sh : Shared im) (v : J.Valid) (f : Nat)
    (a : J.State s n j) (live : J.Live s h) (hp : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388)
    (here : Here s 1) (empty : h.q = []) (nz : 1 ≤ n) (hn : n < 2^32) (hj : j < 2^32)
    (fuel : J.l.cap + J.r.cap < f+h.s) :
    Amt im s (tryP J.ctx J.judge J.m J.l J.r J.k f n j h) (J.price f n j h - 4)
      (J.Post s n h) := by
  induction f generalizing s n j h with
  | zero => have := live.budget; omega
  | succ f ih =>
    rw [tryP]
    unfold price
    refine (Amt.bind (M := J.price (f+1) n j h - 4) (fill sh v a live hp ra1 here empty)
        (by unfold price; omega) ?_).mono (by unfold price; omega) (fun _ _ _ _ _ g => g)
    rintro u ⟨ok,b⟩ fee calls le ⟨⟨fix,_,bLive,num,res⟩,adv⟩
    dsimp only at bLive num res adv ⊢
    have read : J.Live u b := bLive
    have next := a.walk fix
    have remaining := read.budget.1
    have total : calls + used h = used b := by unfold used; omega
    have wr := wrWalk (J := J) fix
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false,restUP] at res ⊢
      obtain ⟨_,pu,_⟩ := res
      have below := v.below
      obtain ⟨w,go,pw,gw,mw⟩ := miss_lower hc sh pu (lower_ult next.sp (by omega))
      obtain ⟨t,run,pt,fail,reg,mem⟩ := exhausted hc pw
      refine (Amt.steps (k1 := 4) (K := 0) (go.trans run) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold price space at *; omega) (fun _ _ _ _ _ g => g)
      exact ⟨fun p h => (mem p).trans ((mw p).trans (wr p h)),⟨(reg _ (by decide)).trans
        ((gw _ (by decide)).trans next.sp),Or.inl ⟨pt,fail,rfl⟩⟩,by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨bill,pu,ne,hu,head⟩ := res
      have step := adv ne
      have size := Live.length read
      obtain ⟨w,z,hz,pop,fx,tail,popped⟩ := dequeue hc sh v next read pu hu head ne
      have sw := next.walk fx
      have ww := wr.trans (wrWalk (J := J) fx)
      have off := queue_run (c := J.ctx) (k := J.k) hc sh.hitSub popped v.up v.align v.low v.high
        (by intro l r; simp [ctx,upCtx]) nz hn hj
      refine (Amt.steps (k1 := z) (K := J.price (f+1) n j h - 4 - fee - z) pop le_rfl le_rfl ?_).mono
        (by unfold price; omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind off (by unfold price; omega) ?_
      rintro t y cost m bound ⟨reg,mem,ml,result⟩
      have wt := ww.trans (wrQueue (J := J) mem)
      have sp := (reg .x2 (by decide)).trans sw.sp
      rcases y with (_|⟨p,ans⟩)|⟨n',j'⟩
      · exact Amt.pure ⟨wt,⟨sp,Or.inl ⟨result.1,result.2.1,rfl⟩⟩,by omega⟩
      · obtain ⟨pc,_,inQ,xl,xr,digs⟩ := result
        have ref := read.refs.1 p inQ
        obtain ⟨_,_,_,_,tl,tr⟩ := tail.tree.reframe v.plan (v.rows sw.desc)
          tail.even tail.refs (fun _ => rfl) (v.read mem)
        exact Amt.pure ⟨wt,⟨sp,Or.inr ⟨pc,(v.frame mem).descriptors sw.desc,b.l,b.r,
          p,ans,tl,tr,tail.even.2.2.2.1,tail.even.2.2.2.2,tail.refs.2.2.1,tail.refs.2.2.2,
          ref.1,ref.2,xl,xr,digs,rfl⟩⟩,by omega⟩
      · obtain ⟨pt,x8,x9,x23,zero,rn,rj,n1,n2,n3,j2,spent⟩ := result
        have restart := sw.again v reg mem x23 rn rj
        have refill : J.Live t {b with q := []} := Live.again (h := {b with q := b.q.tail}) tail v sw.desc mem zero
        -- Yukon C18: the restart re-enters the walk through the trampoline (x1 = 0x3388)
        obtain ⟨t',go,pt',r1,g1,m1⟩ := sh.reenter t pt
        have restart' := restart.x1 m1 g1
        have refill' : J.Live t' {b with q := []} :=
          Filling.same refill v.plan (v.rows restart.desc) m1
        have here' : Here t' 1 := ⟨(g1 _ (by decide)).trans x8,(g1 _ (by decide)).trans x9,
          (g1 _ (by decide)).trans restart.table⟩
        have rec' := ih restart' refill' pt' r1 here' rfl n1 (by omega) (by omega)
          (by dsimp only; omega)
        dsimp only
        refine (Amt.steps (k1 := 4) (K := J.price f n' j' {b with q := []} - 4)
          (Q := fun u y _ c => J.Post t' n' {b with q := []} u y 0 c) go le_rfl le_rfl rec').mono ?_ ?_
        · simp only [price,used] at *
          omega
        · rintro out y cost' m' _ ⟨frame,exit,cap⟩
          exact ⟨fun p hp => (frame p hp).trans ((m1 p).trans (wt p hp)),exit,
            by simp only [used] at *; omega⟩

/-- Yukon C18: a round from the old walk entry (`restPC`): the re-entry, then `try_shared`. -/
theorem try_run (hc : Linked im) (sh : Shared im) (v : J.Valid) (f : Nat)
    (a : J.State s n j) (live : J.Live s h) (hp : s.pc = restPC) (here : Here s 1)
    (empty : h.q = []) (nz : 1 ≤ n) (hn : n < 2^32) (hj : j < 2^32)
    (fuel : J.l.cap + J.r.cap < f+h.s) :
    Amt im s (tryP J.ctx J.judge J.m J.l J.r J.k f n j h) (J.price f n j h)
      (J.Post s n h) := by
  obtain ⟨t,go,pt,r1,g1,m1⟩ := sh.reenter s hp
  have a' := a.x1 m1 g1
  have live' : J.Live t h := Filling.same live v.plan (v.rows a.desc) m1
  have here' : Here t 1 := ⟨(g1 _ (by decide)).trans here.id,(g1 _ (by decide)).trans here.row,
    (g1 _ (by decide)).trans here.base⟩
  have run := try_shared hc sh v f a' live' pt r1 here' empty nz hn hj fuel
  refine (Amt.steps (k1 := 4) (K := J.price f n j h - 4)
    (Q := fun u y _ c => J.Post t n h u y 0 c) go le_rfl le_rfl run).mono
    (by unfold price; omega) ?_
  rintro out y cost m _ ⟨frame,exit,cap⟩
  exact ⟨fun p hp => (frame p hp).trans (m1 p),exit,cap⟩

theorem most_eq : ∀ (t : Tr) (i : Nat), Z.most t = t.lazyAt (fun _ => 1) i
  | .tip _, _ => by simp [Z.most,Tr.lazyAt]
  | .join _ _ l r, i => by simp [Z.most,Tr.lazyAt,most_eq l (i-1),most_eq r (i-1)]

theorem Valid.entries (v : J.Valid) :
    (htShape J.d.layer).lazyHard (fun _ => 1) J.k = J.space := by
  rw [v.eq,Tr.lazyHard,space,most_eq J.l (J.k-1),most_eq J.r (J.k-1)]

def start (J : Job) : HalfP := ⟨PSt.init J.l,PSt.init J.r,0,[]⟩
def work (J : Job) := J.price (J.l.cap+J.r.cap+1) J.n SKIP_K J.start

theorem Valid.caps (v : J.Valid) (lower : J.d.layer.val < 3) :
    J.n = mTop J.d.layer ∧ 1000000 ≤ J.n ∧ J.n < 2^32 ∧
    J.l.cap ≤ 10260 ∧ J.r.cap ≤ 10260 := by
  have eq := v.eq
  generalize J.d.layer.val = z at eq lower ⊢
  interval_cases z <;> (
    simp only [htShape,htHeight] at eq
    rw [shape,if_neg (by decide)] at eq
    obtain ⟨_,n,l,r⟩ := Tr.join.inj eq
    rw [← n,← l,← r]
    exact ⟨rfl,by decide,by decide,by decide,by decide⟩)

theorem Valid.room (v : J.Valid) (lower : J.d.layer.val < 3) :
    J.work + 130*(J.space+J.n) + SFit.sortBelow false (htShape J.d.layer) + 2000000 ≤
      SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨n,lo,hi,l,r⟩ := v.caps lower
  have h4 := J.d.layer.isLt
  have budget := Wk.sum_tab (show J.d.layer.val < 7 by omega)
  rw [Wk.msSum,if_neg (by omega),if_pos h4,Wk.tabTr,if_pos h4,
    Wk.listBudget,if_pos h4,← show J.k = htHeight J.d.layer from rfl,v.entries] at budget
  simp only [work,price,start,used,Z.have_init,Nat.add_zero,Nat.sub_zero,SKIP_K]
  omega

theorem full_run (hc : Linked im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) J.work fun t y _ calls =>
      MemEqOutside J.writes s t ∧ J.Exit t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have cap := v.caps lower
  have live : J.Live s J.start := by
    rw [v.eq] at initial
    exact ⟨initial,Z.even_init (.join J.m J.n J.l J.r),indexed_init (.join J.m J.n J.l J.r)⟩
  have run := try_shared hc sh v (J.l.cap+J.r.cap+1) a live pc ra1 here rfl
    (by omega) cap.2.2.1 (by decide) (by simp [start])
  rw [v.entries,← cap.1,v.eq,fullUP]
  refine run.mono (by unfold work; omega) ?_
  rintro t y cost m _ ⟨mem,exit,le⟩
  exact ⟨mem,exit,by omega⟩

theorem search_run (hc : Linked im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388) (here : Here s 1)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ i < (J.d.clearEnd-J.d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (J.d.bucket 1+8*i)) = 0) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) J.work fun t y c =>
      MemEqOutside J.writes s t ∧ J.Exit t y ∧
      c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
      c.cycles + SFit.sortBelow false (htShape J.d.layer) + 2000000 ≤
        SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  have run := full_run hc sh v lower a pc ra1 here (WalkPlan.init_tree v.plan zero clear a.desc.1)
  refine SimRun.conseq run le_rfl ?_
  rintro t y c ⟨cost,le,_,cyc,mem,exit,blocks⟩ _
  refine ⟨mem,exit,blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  omega

end Job
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry
