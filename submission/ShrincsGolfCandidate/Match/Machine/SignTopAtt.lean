-- Modified 2026-12-22 (Yukon, P6d: BadList single-loop reusing fail tail @ 0x4794, leaving prepH1 (12w @ 0x4644); restore msg copy calls memcpySub @ 0x1410, leaving prepH7 (3w @ 0x4788); +18 steps/cycles on restore; ours).
-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): mid 996/1024, rest +4816/+5360; `Winner.cached_run`/`miss_run` take `s.getReg .x30 = pc` (`Starts` returns directly via `x30`).
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): mid 1085/1113, rest +5172/+5716.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): mid 1177/1205, rest +5540/+6084.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): mid 1285/1313, rest +5972/+6516.
-- Modified 2026-12-21 (Yukon, P5b / S-ROW-STAGE: shared Store.stage lookup/fresh and Carry code inside Row.body; ours)
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): mid 1369/1397, rest +6308/+6852.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): mid 1440/1468, rest +6592/+7136.
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): `Starts.pc (layer l) 56`; mid 1490/1518, rest +6792/+7336.
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): rest offsets 4 bytes earlier (mid 1621/1649, rest +7316/+7860).
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): rest offsets 240 bytes earlier (mid 1622/1650, rest +7320/+7864).
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): the rest offsets are 40 bytes earlier (mid 1699).
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): the rest offsets are 12 bytes earlier (mid 1712).
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): the decoder's rest offsets are 72 bytes earlier (mid 2074).
-- Modified 2026-12-18 (Yukon, R-f2a: `Loop.Fields.run` and `attempt_of_fresh` take the placement `pc = 0x45cc`, passed from the Blocks-level callers (plan: unit K5); no image change): `Fields.run`, `attempt_of_fresh`.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): `Fields.finish` ends with `ranksHead`; the fields take 273/357; attempt reserves 680 and 732; the rest is 40 bytes earlier.
-- Modified 2026-12-18 (Yukon, R1: packer route table): the inputs carry the route table.
-- Modified 2026-12-16 by ty-perbole. Share leaf initialization between the six lower signer paths.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Relink the two out-of-line signer decoder fragments.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Tighten the window after the twins routine and relink the out-of-line blocks. Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Reassemble the fold-table addresses. Relocate the fold table addresses.
import ShrincsGolfCandidate.Match.Machine.SignerDecoder
import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Dig

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Survive.Starts (Parts)
open StrideRun

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Retry

def Protected (s t : MachineState) : Prop :=
  ∀ a : Nat, (0x10000 ≤ a ∧ a < 0x19000) ∨ (0xb80000 ≤ a ∧ a < 0xeda000) →
    cell t a = cell s a

variable {s t : MachineState} {j : Nat} {cache : PrefixCache}

theorem WinList.keep_heap (mem : ∀ a, 0xb80000 ≤ a ∧ a < 0xeda000 → cell t a = cell s a) {l : Nat} (hl : l < 3)
    {xs : List (Nat × Selected)} (len : xs.length ≤ REJ_CAP+1)
    (h : WinList s l xs) : WinList t l xs := by
  induction xs with
  | nil => trivial
  | cons pair xs ih =>
    obtain ⟨key,win⟩ := pair
    obtain ⟨a,b⟩ := h
    rw [List.length_cons] at len
    have le : xs.length ≤ 25 := Nat.le_of_succ_le_succ len
    have room (i : Nat) (hi : i ≤ 22) :
        cell t (recordAt l xs.length + 8*i) = cell s (recordAt l xs.length + 8*i) := by
      apply mem
      unfold recordAt base SFit.retry
      omega
    refine ⟨⟨a.bound,(room 0 (by decide)).trans a.key,?_,a.size,fun c hc =>
      ⟨(a.digit c hc).1,(room (1+c) ?_).trans (a.digit c hc).2⟩⟩,ih (by omega) b⟩
    · refine Survive.Release.pair (a := heap l xs.length) (b := heap l xs.length)
        (s := s) (by omega) ?_ a.pair
      intro k hk
      have max : Survive.Release.words l ≤ (if l = 1 then 8192 else 4096) := by interval_cases l <;> decide
      apply mem
      unfold heap base SFit.retry
      split_ifs at max ⊢ <;> omega
    · have max : htL (l+1) ≤ 22 := by interval_cases l <;> decide
      omega

theorem WinList.keep (mem : Protected s t) {l : Nat} (hl : l < 3)
    {xs : List (Nat × Selected)} (len : xs.length ≤ REJ_CAP+1)
    (h : WinList s l xs) : WinList t l xs := WinList.keep_heap (fun a ha => mem a (.inr ha)) hl len h

theorem PrefixAt.keep (mem : Protected s t) (h : PrefixAt s j cache) : PrefixAt t j cache := by
  have cap : j ≤ 26 := h.count
  have bad (a : Nat) (lo : 0x18100 ≤ a) (hi : a ≤ 0x18200)
      (xs : List Nat) (len : xs.length ≤ j) (b : BadList s a xs) : BadList t a xs := by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      rw [List.length_cons] at len
      exact ⟨b.1,(mem _ (by left; omega)).trans b.2.1,ih (by omega) b.2.2⟩
  refine ⟨h.count,?_,?_,⟨h.b1.1,(mem _ (by decide)).trans h.b1.2.1,
    bad _ (by decide) (by decide) _ h.b1.1 h.b1.2.2⟩,⟨h.b0.1,(mem _ (by decide)).trans h.b0.2.1,
    bad _ (by decide) (by decide) _ h.b0.1 h.b0.2.2⟩,?_⟩
  · intro l hl
    rw [bit,mem _ (by left; omega)]; exact h.b3 l hl
  · intro l hl
    rw [bit,mem _ (by left; omega)]; exact h.b2 l hl
  · intro l hl
    obtain ⟨len,num,wins⟩ := h.win l hl
    exact ⟨len,(mem _ (by left; omega)).trans num,WinList.keep mem hl (len.trans h.count) wins⟩

end Retry

namespace Survive.Loop
open ShrincsGolfCandidate.CodeW.Dig.M (checkHmsg_run)

variable {im : Image} {p : Parts} {pc : Word} {s t u : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x ans : BitVec 256}
    {fuel i j : Nat} {cache : PrefixCache}

def clob : List Reg := .x1 :: .x4 :: leafClob

theorem Live.keep (h : p.Fits) (a : Live p s sk msg top x fuel i j cache)
    (reg : RegsPreserved clob s t)
    (mem : ∀ q : Word, q.toNat < 80 ∨ 0x10000 ≤ q.toNat → t.getMem q = s.getMem q)
    (suf : Suffix t msg) : Live p t sk msg top x fuel i j cache := by
  refine ⟨Release.inputs h a.inp (fun q hq => mem q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo _ => mem q (by omega)),a.bans.keep ?_,fun l hl =>
      (mem _ ?_).trans (a.carries l hl),suf,?_,(reg _ (by decide)).trans a.stack,
    (reg _ (by decide)).trans a.remaining,(reg _ (by decide)).trans a.rejected,
    (reg _ (by decide)).trans a.base,(reg _ (by decide)).trans a.upper,
    (reg _ (by decide)).trans a.lower,(reg _ (by decide)).trans a.short,
    (reg _ (by decide)).trans a.table⟩
  · intro k hk
    change k < 4096 at hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro k hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide)]
    exact a.salt

theorem ReadAt.after_hash (h : p.Fits) (r : ReadAt p pc sk msg top x fuel i j cache s t ans) :
    Live p t sk msg top x (fuel+1) i j cache := by
  apply r.live.keep h (r.regs.mono (by decide)) _ r.suffixAt
  exact fun q hq => r.mem q (by simp [trialWrites]; omega)

theorem Answer.out (a : Answer s ans) : HoutAt s ans := by
  intro k hk
  interval_cases k
  · exact a.w0
  · exact a.w1
  · exact a.w2
  · exact a.w3

namespace Gate

def call : List (BitVec 32) := [0x05c000ef]
def ok : List (BitVec 32) := [0xf80504e3]
def carry : List (BitVec 32) := [0x00361313,0x006d0333,0x00033303,0xf6659ce3]
def upper : List (BitVec 32) :=
  [0x00665313,0x00331313,0x01730333,0x00033303,0x00c35333,0x00137313,0xf4031ee3]
def lower : List (BitVec 32) :=
  [0x00961213,0x00d26233,0x00625313,0x00331313,0x01830333,0x00033303,
   0x00435333,0x00137313,0xf2031ce3]
def skip : List (BitVec 32) := [0x0d00006f]
def code := call ++ (ok ++ (carry ++ (upper ++ (lower ++ (skip ++ CodeW.Dig.M.CODE_check_hmsg)))))

structure At (im : Image) (pc : Word) : Prop where
  callAt : CodeAt im (pc+116) call
  okAt : CodeAt im (pc+120) ok
  carryAt : CodeAt im (pc+124) carry
  upperAt : CodeAt im (pc+140) upper
  lowerAt : CodeAt im (pc+168) lower
  skipAt : CodeAt im (pc+204) skip
  decoder : CodeAt im (pc+208) CodeW.Dig.M.CODE_check_hmsg

theorem placed (hc : CodeAt im (pc+116) code) : At im pc := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+116+4) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨c,b⟩ := Fold91.split_code b
  change CodeAt im (pc+120+4) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨d,b⟩ := Fold91.split_code b
  change CodeAt im (pc+124+16) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨e,b⟩ := Fold91.split_code b
  change CodeAt im (pc+140+28) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨f,b⟩ := Fold91.split_code b
  change CodeAt im (pc+168+36) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨g,b⟩ := Fold91.split_code b
  exact ⟨a,c,d,e,f,g,by change CodeAt im (pc+204+4) _ at b; rw [BitVec.add_assoc] at b; exact b⟩

shrincs_block flag := symRun {} ok 0x1000#64 1
shrincs_block compareCarry := symRun {} carry 0x1000#64 4
shrincs_block highBan := symRun {} upper 0x1000#64 7
shrincs_block lowBan := symRun {} lower 0x1000#64 9

theorem bit_test (w : Word) (i : Nat) : ((w >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64 != 0#64) = w.getLsbD (i % 64) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD, Nat.testBit]
  generalize i % 64 = k
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm]; rfl
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

def Alone (s t : MachineState) := RegsPreserved [.x4,.x6] s t ∧ ∀ q, t.getMem q = s.getMem q

theorem Alone.trans (a : Alone s t) (b : Alone t u) : Alone s u :=
  ⟨a.1.trans b.1 (by decide) (by decide),fun q => (b.2 q).trans (a.2 q)⟩

theorem flag_run (hc : At im pc) (hp : s.pc = pc+120) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x10 = 0#64 then pc else pc+124) ∧ Alone s t := by
  refine ⟨_,symRun_reloc flag rfl hc.okAt s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,flag.res,E.eval,CmpOp.eval,beq_iff_eq]
  split
  · exact (bv_reloc_off pc 120 3976 0 rfl).trans (BitVec.add_zero _)
  · exact bv_reloc_off pc 120 4100 124 rfl

theorem carry_run (hc : At im pc) (hp : s.pc = pc+124) {lf c : Nat} (hl : lf < 412)
    (bound : c < 2 ^ 64) (x11 : s.getReg .x11 = w c) (x12 : s.getReg .x12 = w lf)
    (x26 : s.getReg .x26 = 0x19000) (load : s.getMem (w (0x19000+8*lf)) = w (target top lf)) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if c = target top lf then pc+140 else pc) ∧ Alone s t := by
  have addr : s.getReg .x26 + (s.getReg .x12 <<< 3) = w (0x19000+8*lf) := by
    rw [x26,x12,w,bv_shl_ofNat_eq _ _ (by decide) (by omega)]
    change BitVec.ofNat 64 0x19000 + _ = _
    rw [bv_ofNat_add,Nat.mul_comm]; rfl
  have lt : target top lf < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (show 0 < HMSG_T by decide)) (by decide)
  have eq : w c = w (target top lf) ↔ c = target top lf := by
    rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt bound,bv_ofNat_toNat_of_lt lt]
  refine ⟨_,symRun_reloc compareCarry rfl hc.carryAt s hp ?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,compareCarry.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getReg .x11 != s.getMem (s.getReg .x26 + (s.getReg .x12 <<< 3))
      then 3972#64 else 4112#64) + (pc+124-0x1000) = _
    simp only [addr,load,x11,bne_iff_ne,ne_eq,eq,ite_not]
    split
    · exact bv_reloc_off pc 124 4112 140 rfl
    · exact (bv_reloc_off pc 124 3972 0 rfl).trans (BitVec.add_zero _)

theorem upper_run (hc : At im pc) (hp : s.pc = pc+140) {lf : Nat} (hl : lf < 512)
    (x12 : s.getReg .x12 = w lf) (x23 : s.getReg .x23 = 0x10000#64) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = (if Retry.bit s 0x10000 lf then pc else pc+168) ∧ Alone s t := by
  refine ⟨_,symRun_reloc highBan rfl hc.upperAt s hp ?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,highBan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    rw [x12,x23]; exact bitOK lf 0x10000 (by omega) (by decide) (by decide)
  · change (if (s.getMem ((s.getReg .x12 >>> 6) <<< 3 + s.getReg .x23) >>>
        ((s.getReg .x12).toNat % 64)) &&& 1#64 != 0#64 then 3956#64 else 4124#64) +
      (pc+140-0x1000) = _
    rw [x12,x23,w,bitA lf 0x10000 (by omega),bit_test,Retry.bit,Retry.cell]
    split
    · exact (bv_reloc_off pc 140 3956 0 rfl).trans (BitVec.add_zero _)
    · exact bv_reloc_off pc 140 4124 168 rfl

theorem lower_run (hc : At im pc) (hp : s.pc = pc+168) {a b : Nat} (ha : a < 512) (hb : b < 512)
    (x12 : s.getReg .x12 = w a) (x13 : s.getReg .x13 = w b) (x24 : s.getReg .x24 = 0x10040#64) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if Retry.bit s 0x10040 (512*a+b) then pc else pc+204) ∧
      Alone s t ∧ t.getReg .x4 = w (512*a+b) := by
  have key : s.getReg .x12 <<< 9 ||| s.getReg .x13 = BitVec.ofNat 64 (512*a+b) := by
    rw [x12,x13,w,w,idx2 ha hb,Nat.mul_comm]
  refine ⟨_,symRun_reloc lowBan rfl hc.lowerAt s hp ?_,?_,
    ⟨SymState.regsPreserved rfl s _,fun _ => rfl⟩,key⟩
  · simp only [Result.obligs,lowBan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [key,x24]; exact bitOK (512*a+b) 0x10040 (by omega) (by decide) (by decide)
  · change (if (s.getMem (((s.getReg .x12 <<< 9 ||| s.getReg .x13) >>> 6) <<< 3 + s.getReg .x24)
        >>> ((s.getReg .x12 <<< 9 ||| s.getReg .x13).toNat % 64)) &&& 1#64 != 0#64
        then 3928#64 else 4132#64) + (pc+168-0x1000) = _
    rw [key,x24,bitA (512*a+b) 0x10040 (by omega),bit_test,Retry.bit,Retry.cell]
    split
    · exact (bv_reloc_off pc 168 3928 0 rfl).trans (BitVec.add_zero _)
    · exact bv_reloc_off pc 168 4132 204 rfl

def Decoded (s : MachineState) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => s.getReg .x10 = 0#64
  | some (gd,c) => s.getReg .x10 = 1#64 ∧ s.getReg .x11 = w c ∧
      s.getReg .x12 = w gd.pos.lf3.val ∧ s.getReg .x13 = w gd.pos.lf2.val

theorem call_run (hc : At im pc) (hp : s.pc = pc+116) (ro : Survive.RodataAt s)
    (out : HoutAt s ans) :
    ∃ t k cyc, k ≤ 52 ∧ cyc ≤ 74 ∧ Steps im s k cyc t ∧ t.pc = pc+120 ∧
      RegsPreserved clob s t ∧ (∀ q, t.getMem q = s.getMem q) ∧ Decoded t ans := by
  have fetchAt : fetch im s = some (.base (.JAL .x1 92)) :=
    (CodeAt.fetch_at hc.callAt 0 0x05c000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have jump := Steps.of_jal_ra fetchAt
  rw [hp,BitVec.add_assoc,BitVec.add_assoc] at jump
  let v := (s.setReg .x1 (pc+120)).setPC (pc+208)
  change Steps im s 1 1 v at jump
  have rv : RegsPreserved [.x1] s v := by
    intro r hr
    rw [show v = _ from rfl,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _
      (by simpa [eq_comm] using hr)]
  have vr : v.getReg .x1 = pc+120 := rfl
  obtain ⟨t,k,cyc,hk,hc',step,⟨ret,regs,mem⟩,post⟩ :=
    checkHmsg_run (p := pc+208) hc.decoder v rfl ans ro.digest out
  refine ⟨_,_,_,by omega,by omega,jump.trans step,?_,rv.trans regs (by decide) (by decide),
    fun q => mem q (by simp),?_⟩
  · rw [ret,vr,bv_and_not_one_of_even]
    have al := hc.okAt.2.1
    omega
  · rw [Decoded,decodeHMsg_eq]
    rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g,c⟩ <;> rw [hd] at post <;> exact post

def Verdict (pc : Word) (top : Scheme.Top) (cache : PrefixCache) (ans : BitVec 256)
    (t : MachineState) : Prop :=
  match decodeHMsgTarget (target top) ans with
  | none => t.pc = pc
  | some gd => if cache.banned gd.pos then t.pc = pc else
      t.pc = pc+204 ∧ t.getReg .x4 = w (512*gd.pos.lf3.val+gd.pos.lf2.val) ∧
      t.getReg .x11 = w (target top gd.pos.lf3.val) ∧
      t.getReg .x12 = w gd.pos.lf3.val ∧ t.getReg .x13 = w gd.pos.lf2.val

theorem verdict_run (hc : At im pc) (hp : s.pc = pc+120)
    (a : Live p s sk msg top x fuel i j cache) (hd : Decoded s ans) :
    ∃ t k, k ≤ 21 ∧ Steps im s k k t ∧ Alone s t ∧ Verdict pc top cache ans t := by
  obtain ⟨v,run,pos,keep⟩ := flag_run hc hp
  unfold Verdict decodeHMsgTarget
  unfold Decoded at hd
  rcases dec : decodeHMsg ans with _ | ⟨gd,c⟩ <;> rw [dec] at hd
  · rw [hd,if_pos rfl] at pos
    exact ⟨_,1,by decide,run,keep,pos⟩
  obtain ⟨flag,carr,high,low⟩ := hd
  have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
  have bound : c < 2 ^ 64 := by
    unfold decodeHMsg at dec
    split at dec
    · cases dec; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · contradiction
  rw [flag,if_neg (by decide)] at pos
  obtain ⟨u,vu,pos',ku⟩ := carry_run hc pos h3 bound ((keep.1 _ (by decide)).trans carr)
    ((keep.1 _ (by decide)).trans high) ((keep.1 _ (by decide)).trans a.table)
    ((keep.2 _).trans (a.carries _ h3))
  have su := keep.trans ku
  dsimp only
  by_cases same : c = target top gd.pos.lf3.val
  swap
  · rw [if_neg same] at pos' ⊢
    exact ⟨_,_,by decide,run.trans vu,su,pos'⟩
  rw [if_pos same] at pos' ⊢
  dsimp only
  obtain ⟨y,uy,py,ky⟩ := upper_run hc pos' (lf := gd.pos.lf3.val) (by omega)
    ((su.1 _ (by decide)).trans high) ((su.1 _ (by decide)).trans a.upper)
  have sy := su.trans ky
  rw [← a.bans.banned]
  have bits {u} (k : Alone s u) (base n : Nat) : Retry.bit u base n = Retry.bit s base n := by
    rw [Retry.bit,Retry.cell,k.2]; rfl
  rw [bits su] at py
  by_cases banned : Retry.bit s 0x10000 gd.pos.lf3.val = true
  · rw [if_pos banned] at py
    simp only [banned,Bool.true_or,if_true]
    exact ⟨_,_,by decide,(run.trans vu).trans uy,sy,py⟩
  rw [if_neg banned] at py
  obtain ⟨z,yz,pz,kz,key⟩ := lower_run hc py (a := gd.pos.lf3.val) (by omega) h2
    ((sy.1 _ (by decide)).trans high) ((sy.1 _ (by decide)).trans low)
    ((sy.1 _ (by decide)).trans a.lower)
  have sz := sy.trans kz
  rw [bits sy] at pz
  simp only [Bool.eq_false_iff.mpr banned,Bool.false_or]
  refine ⟨_,_,le_rfl,((run.trans vu).trans uy).trans yz,sz,?_⟩
  split
  next b => rw [if_pos b] at pz; exact pz
  next b =>
    rw [if_neg b] at pz
    exact ⟨pz,key,(sz.1 _ (by decide)).trans (carr.trans (congrArg w same)),
      (sz.1 _ (by decide)).trans high,(sz.1 _ (by decide)).trans low⟩

theorem run (h : p.Fits) (hc : At p.image pc)
    (r : ReadAt p pc sk msg top x fuel i j cache s t ans) :
    ∃ k cyc u, k ≤ 73 ∧ cyc ≤ 95 ∧ Steps p.image t k cyc u ∧
      Live p u sk msg top x (fuel+1) i j cache ∧ HoutAt u ans ∧ Verdict pc top cache ans u := by
  have a := r.after_hash h
  have out := Answer.out r.ansAt
  obtain ⟨v,n,c,hn,hc',step,pos,reg,mem,decoded⟩ :=
    call_run hc r.pos (p.data_at h a.inp.1).2.1 out
  have keep (u) (regs : RegsPreserved clob t u) (eq : ∀ q, u.getMem q = t.getMem q) :=
    a.keep h regs (fun q _ => eq q)
      ⟨fun l hl => (eq _).trans (r.suffixAt.1 l hl),(eq _).trans r.suffixAt.2⟩
  obtain ⟨u,l,hl,tail,last,post⟩ := verdict_run hc pos (keep v reg mem) decoded
  have same (q) := (last.2 q).trans (mem q)
  exact ⟨_,_,_,by omega,by omega,step.trans tail,
    keep u (reg.trans last.1 (fun _ a => a) (by decide)) same,
    fun k hk => (same _).trans (out k hk),post⟩

theorem miss (h : p.Fits) (hc : At p.image pc) : Miss p pc := by
  intro sk msg top x fuel i j cache s t ans read bad
  obtain ⟨k,c,u,hk,b,step,live,_,post⟩ := run h hc read
  refine ⟨k,c,u,by omega,b,step,?_,live⟩
  unfold Verdict at post
  cases hd : decodeHMsgTarget (target top) ans with
  | none => rw [hd] at post; exact post
  | some gd =>
    rw [hd] at bad post
    exact (if_pos (show cache.banned gd.pos = true from bad)).mp post

theorem admitted (h : p.Fits) (hc : At p.image pc)
    (r : ReadAt p pc sk msg top x fuel i j cache s t ans)
    {gd : GoodDigest} (ok : decodeHMsgTarget (target top) ans = some gd)
    (ban : cache.banned gd.pos = false) :
    ∃ k cyc u, k ≤ 74 ∧ cyc ≤ 96 ∧ Steps p.image t k cyc u ∧ u.pc = pc+412 ∧
      Live p u sk msg top x (fuel+1) i j cache ∧ HoutAt u ans ∧
      decodeHMsg ans = some (gd,target top gd.pos.lf3.val) ∧
      u.getReg .x4 = w (512*gd.pos.lf3.val+gd.pos.lf2.val) ∧
      u.getReg .x11 = w (target top gd.pos.lf3.val) ∧ u.getReg .x12 = w gd.pos.lf3.val ∧
      u.getReg .x13 = w gd.pos.lf2.val := by
  obtain ⟨k,c,u,hk,b,step,live,out,post⟩ := run h hc r
  simp only [Verdict,ok,ban,Bool.false_eq_true,if_false] at post
  obtain ⟨pos,regs⟩ := post
  have jump := Sr.UO.Retry.jump hc.skipAt 208 rfl pos
  rw [BitVec.add_assoc] at jump
  refine ⟨_,_,_,by omega,by omega,step.trans jump,rfl,?_,out,?_,regs⟩
  · exact live.keep h (fun _ _ => rfl) (fun _ _ => rfl) live.suffixAt
  · unfold decodeHMsgTarget at ok
    rcases d : decodeHMsg ans with _ | ⟨g,c⟩ <;> rw [d] at ok
    · contradiction
    dsimp only at ok
    split at ok
    next eq => cases ok; rw [eq]
    next => contradiction

end Gate

namespace Fields
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
open ShrincsGolfCandidate.CodeW.Dig.M.Linked (finishCode decodeHmsgFields_run)

def launch : List (BitVec 32) := [0x008000ef,0x1300006f]
def start := launch ++ CodeW.Dig.M.Linked.CODE_decode_hmsg_fields
/-- Yukon R-s2: the signer's rank words 9..20 sit at 0x3180 (`ranksHead` jumps there). -/
def finish := finishCode ++ CodeW.Dig.M.Linked.ranksHead

structure At (im : Image) (pc : Word) : Prop where
  enter : CodeAt im (pc+412) launch
  body : CodeAt im (pc+420) CodeW.Dig.M.Linked.CODE_decode_hmsg_fields
  extra : CodeAt im (pc+420+0xffffffffffffe14c#64) finishCode
  ranks : CodeAt im (pc+420+0xffffffffffffe168#64) CodeW.Dig.M.Linked.ranksHead

theorem placed {mid rest : List (BitVec 32)} (len : mid.length = 990)
    (hc : CodeAt im (pc+412) (start ++ (mid ++ rest))) (hfin : CodeAt im 0x2624#64 finish)
    (place : pc = 0x4334#64) :
    At im pc ∧ CodeAt im (pc+720) mid ∧ CodeAt im (pc+4680) rest := by
  obtain ⟨st,c⟩ := Fold91.split_code hc
  obtain ⟨a,b⟩ := Fold91.split_code st
  change CodeAt im (pc+412+8) _ at b
  change CodeAt im (pc+412+308) _ at c
  rw [BitVec.add_assoc] at b c
  obtain ⟨m,r⟩ := Fold91.split_code c
  unfold Fold91.next at r
  rw [len,BitVec.add_assoc] at r
  obtain ⟨d,e⟩ := Fold91.split_code hfin
  refine ⟨⟨a,b,?_,?_⟩,m,r⟩
  · rw [place]; exact d
  · rw [place]; exact e

theorem run (h : p.Fits) (hc : At p.image pc) (_place : pc = 0x4334#64)
    (hp : s.pc = pc+412) (live : Live p s sk msg top x fuel i j cache)
    {gd : GoodDigest} {c : Nat} (out : HoutAt s ans) (dec : decodeHMsg ans = some (gd,c))
    (x12 : s.getReg .x12 = w gd.pos.lf3.val) (x13 : s.getReg .x13 = w gd.pos.lf2.val) :
    ∃ k cyc u, k ≤ 273 ∧ cyc ≤ 357 ∧ Steps p.image s k cyc u ∧ u.pc = pc+720 ∧
      Live p u sk msg top x fuel i j cache ∧ DigMem u gd := by
  have fetchAt : fetch p.image s = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc.enter 0 0x008000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have jump := Steps.of_jal_ra fetchAt
  rw [hp,BitVec.add_assoc,BitVec.add_assoc] at jump
  let v := (s.setReg .x1 (pc+416)).setPC (pc+420)
  change Steps p.image s 1 1 v at jump
  have rv : RegsPreserved [.x1] s v := by
    intro r hr
    rw [show v = _ from rfl,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _
      (by simpa [eq_comm] using hr)]
  obtain ⟨t,k,cyc,hk,cc,body,⟨ret,regs,mem⟩,data⟩ := decodeHmsgFields_run
    (p := pc+420) hc.body hc.extra hc.ranks (p.link h).lower.ranksTail v rfl ans (goodEquiv60 gd) c out
    (decodeHMsg_some.mp dec) ((rv _ (by decide)).trans x12) ((rv _ (by decide)).trans x13)
  have last : t.pc = pc+412+4 := by
    change t.pc = (pc+416) &&& ~~~1#64 at ret
    rw [← show pc+412+4 = pc+416 from BitVec.add_assoc pc 412 4] at ret
    have al := hc.enter.2.1
    rw [ret,bv_and_not_one_of_even (by rw [BitVec.toNat_add,show (4 : Word).toNat = 4 from rfl]; omega)]
  have endStep := Steps.of_j (show fetch p.image t = some (.base (.JAL .x0 304)) from
    (CodeAt.fetch_at hc.enter 1 0x1300006f#32 rfl t last).trans rfl)
  rw [last,BitVec.add_assoc,BitVec.add_assoc] at endStep
  have same (q : Word) (hq : q.toNat < 0x10e0 ∨ 0x1578 ≤ q.toNat) :
      t.getMem q = s.getMem q := mem q (by simp [CodeW.Dig.M.digestRange]; omega)
  have lt : Live p t sk msg top x fuel i j cache := by
    refine live.keep h (rv.trans regs (by decide) (by decide)) (fun q hq => same q (by omega))
      ⟨fun l hl => (same _ ?_).trans (live.suffixAt.1 l hl),(same _ (by decide)).trans live.suffixAt.2⟩
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨_,_,_,by omega,by omega,(jump.trans body).trans endStep,rfl,?_,?_⟩
  · exact lt.keep h (fun _ _ => rfl) (fun _ _ => rfl) lt.suffixAt
  · have d := digMem_of data
    exact ⟨d.pos,d.leaf,d.own0,d.uLog,d.leaves,d.owners,d.words⟩

end Fields

namespace Short
open Retry

def prepH1 : List (BitVec 32) := [
  0x989fe0ef#32,0x000012b7#32,0x0402b503#32,0x0482b583#32,0x0502b603#32,0x0582b683#32,
  0x08700393#32,0x0296d713#32,0x027757b3#32,0x02777733#32,0x03871713#32,0xe60fd06f#32]
def first : List (BitVec 32) := [0x0e0b3e03,0x009e5e93,0xf58cbf03,0x000c8f93]
def gate2 : List (BitVec 32) := [0x059f9263#32]
def second : List (BitVec 32) := [0x000e0e93,0xf60cbf03,0x100c8f93,0xfd5ff06f#32]
def test : List (BitVec 32) := [0x000f0e63]
def read : List (BitVec 32) := [0xffff0f13,0x003f1313,0x01f30333,0x00033303,0xffd316e3]
def scanCode := test ++ read
def code := first ++ (scanCode ++ ([0x1680006f#32] ++ (gate2 ++ (second ++ prepH1))))

shrincs_block testBlock := symRun {} test 0x1000#64 1
shrincs_block readBlock := symRun {} read 0x1000#64 5
shrincs_block firstBlock := symRun {} first 0x1000#64 4
shrincs_block gate2Block := symRun {} gate2 0x1000#64 1
shrincs_block secondBlock := symRun {} second 0x1000#64 4
shrincs_block staleRejectBlock := symRun {} [0x001a8a93#32, 0xfe6a8313#32, 0xb8031ce3#32] 0x1000#64 3

def Preserved (s t : MachineState) : Prop :=
  RegsPreserved [.x6,.x30] s t ∧ ∀ q, t.getMem q = s.getMem q

theorem test_run (hc : CodeAt im pc test) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then pc+28 else pc+4) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc testBlock rfl hc s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,testBlock.res,E.eval,CmpOp.eval,beq_iff_eq]
  split
  · exact bv_reloc_pc0 pc 28
  · exact bv_reloc_pc0 pc 4

theorem read_run (hc : CodeAt im (pc+4) read) (hp : s.pc = pc+4)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n < 26)
    (len : s.getReg .x30 = w (n+1)) (ptr : s.getReg .x31 = w start) :
    ∃ t, Steps im s 5 5 t ∧
      t.pc = (if cell s (start+8*n) = s.getReg .x29 then pc+24 else pc) ∧
      t.getReg .x30 = w n ∧ Preserved s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len,w,w,← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : ((s.getReg .x30 + 18446744073709551615#64) <<< 3) + s.getReg .x31 =
      w (start+8*n) := by
    rw [dec,ptr,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,w]
    congr 1; omega
  refine ⟨_,symRun_reloc readBlock rfl hc s hp ?_,?_,dec,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,readBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getMem (((s.getReg .x30 + 18446744073709551615#64) <<< 3) + s.getReg .x31)
        != s.getReg .x29 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    rw [addr]
    change (if cell s (start+8*n) != s.getReg .x29 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    simp only [bne_iff_ne,ne_eq,ite_not]
    split
    · exact bv_reloc_off pc 4 4116 24 rfl
    · exact (bv_reloc_off pc 4 4092 0 rfl).trans (BitVec.add_zero _)

theorem scan_run (hc : CodeAt im pc scanCode) (hp : s.pc = pc)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n ≤ 26)
    (len : s.getReg .x30 = w n) (ptr : s.getReg .x31 = w start) :
    ∃ t k, k ≤ 6*n+1 ∧ Steps im s k k t ∧ Preserved s t ∧ t.getReg .x31 = w start ∧
      t.pc = (if (scan s (fun i => start+8*i) (s.getReg .x29) n).isSome then pc+24 else pc+28) := by
  obtain ⟨testAt,readAt⟩ := Fold91.split_code hc
  induction n generalizing s with
  | zero =>
    obtain ⟨v,st,pos,reg,mem⟩ := test_run testAt hp
    rw [len,if_pos rfl] at pos
    exact ⟨_,1,le_rfl,st,⟨reg.mono (by decide),mem⟩,(reg .x31 (by decide)).trans ptr,pos⟩
  | succ n ih =>
    obtain ⟨v,st,pos,reg,mem⟩ := test_run testAt hp
    rw [len,if_neg (by rw [← BitVec.toNat_inj,w,bv_ofNat_toNat_of_lt (by omega),show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u,vu,pu,rem,ku⟩ := read_run readAt pos base hn
      ((reg _ (by decide)).trans len) ((reg _ (by decide)).trans ptr)
    have su : Preserved s u := ⟨reg.trans ku.1 (by decide) (by decide),fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (start+8*n) = cell s (start+8*n) from mem _,reg _ (by decide)] at pu
    rw [scan]
    split
    next eq =>
      rw [if_pos eq] at pu
      exact ⟨_,_,by omega,st.trans vu,su,(su.1 .x31 (by decide)).trans ptr,pu⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z,k,hk,uz,kz,z31,pz⟩ := ih pu (by omega) rem ((su.1 _ (by decide)).trans ptr)
      refine ⟨_,_,by omega,(st.trans vu).trans uz,
        ⟨su.1.trans kz.1 (by decide) (by decide),fun q => (kz.2 q).trans (su.2 q)⟩,z31,?_⟩
      have same (n) : scan u (fun i => start+8*i) (s.getReg .x29) n =
          scan s (fun i => start+8*i) (s.getReg .x29) n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [scan,cell,su.2,ih]; rfl
      rw [su.1 _ (by decide),same] at pz
      exact pz

structure At (im : Image) (pc : Word) : Prop where
  head : CodeAt im (pc+720) first
  scan : CodeAt im (pc+736) scanCode
  hit : CodeAt im (pc+760) [0x1680006f#32]
  gate : CodeAt im (pc+764) gate2
  more : CodeAt im (pc+768) second
  h1 : CodeAt im (pc+784) prepH1

theorem placed (hc : CodeAt im (pc+720) code) : At im pc := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+720+16) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨c,b⟩ := Fold91.split_code b
  change CodeAt im (pc+736+24) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨d,b⟩ := Fold91.split_code b
  change CodeAt im (pc+760+4) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨e,b⟩ := Fold91.split_code b
  change CodeAt im (pc+764+4) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨f,b⟩ := Fold91.split_code b
  change CodeAt im (pc+768+16) _ at b
  rw [BitVec.add_assoc] at b
  exact ⟨a,c,d,e,f,b⟩

theorem scan_from (hc : CodeAt im pc scanCode) (hp : t.pc = pc)
    (same : ∀ q, t.getMem q = s.getMem q) {start addr key : Nat}
    (base : start = 0x18100 ∨ start = 0x18200) (hn : (cell s addr).toNat ≤ 26)
    (x29 : t.getReg .x29 = w key) (len : t.getReg .x30 = cell s addr) (ptr : t.getReg .x31 = w start) :
    ∃ u k, k ≤ 157 ∧ Steps im t k k u ∧ Preserved t u ∧ u.getReg .x31 = w start ∧
      u.pc = (if lowerHit s addr start key then pc+24 else pc+28) := by
  obtain ⟨u,k,hk,step,fr,u31,pos⟩ := scan_run hc hp base hn
    (by rw [len,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]) ptr
  have eq (n) : scan t (fun i => start+8*i) (w key) n =
      scan s (fun i => start+8*i) (w key) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [scan,cell,same,ih]; rfl
  rw [x29,eq] at pos
  exact ⟨u,k,by omega,step,fr,u31,pos⟩

theorem pos_lt (p : HTPos) : p.nat < 2 ^ 64 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat
  omega

theorem one_run (hc : At im pc) (hp : s.pc = pc+720)
    (a : Live p s sk msg top x fuel i j cache) {gd : GoodDigest} (d : DigMem s gd) :
    ∃ t k, k ≤ 161 ∧ Steps im s k k t ∧ RegsPreserved clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.getReg .x28 = w gd.pos.nat ∧ t.getReg .x31 = w 0x18100 ∧
      t.pc = (if lowerHit s 0x18058 0x18100 (htTree 0 gd.pos.nat) then pc+760 else pc+764) := by
  have step := symRun_reloc firstBlock rfl hc.head s hp (by
    simp only [Result.obligs,firstBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.base,a.short]
    decide)
  have size := a.bans.count
  change j ≤ 26 at size
  have len := a.bans.b1.1
  have hn : (cell s 0x18058).toNat ≤ 26 := by
    rw [a.bans.b1.2.1,bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := firstBlock.res.st.toState s (firstBlock.res.pc.eval s + (pc+720-0x1000#64))
  change Steps im s 4 4 v at step
  have pos : v.pc = pc+736 := bv_reloc_off pc 720 4112 736 rfl
  have p28 : v.getReg .x28 = w gd.pos.nat := by
    change s.getMem (s.getReg .x22 + 224#64) = _
    rw [a.base]; exact d.pos
  have key : v.getReg .x29 = w (htTree 0 gd.pos.nat) := by
    change v.getReg .x28 >>> 9 = _
    rw [p28,w,bv_shr_ofNat_eq _ _ (pos_lt gd.pos)]
    rfl
  have cnt : v.getReg .x30 = cell s 0x18058 := by
    change s.getMem (s.getReg .x25 + 18446744073709551448#64) = _
    rw [a.short]; rfl
  have ptr : v.getReg .x31 = w 0x18100 := a.short
  obtain ⟨t,k,hk,st,fr,t31,last⟩ := scan_from hc.scan pos (s := s) (fun _ => rfl)
    (Or.inl rfl) hn key cnt ptr
  have rv : RegsPreserved clob s v := SymState.regsPreserved rfl s _
  rw [BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨_,_,by omega,step.trans st,rv.trans fr.1 (fun _ z => z) (by decide),fr.2,
    (fr.1 _ (by decide)).trans p28,t31,last⟩

theorem zero_run (hc : At im pc) (hp : t.pc = pc+764)
    (a : Live p s sk msg top x fuel i j cache) {key : Nat} (x28 : t.getReg .x28 = w key)
    (x31 : t.getReg .x31 = w 0x18100)
    (reg : RegsPreserved clob s t) (same : ∀ q, t.getMem q = s.getMem q) :
    ∃ u k, k ≤ 162 ∧ Steps im t k k u ∧ RegsPreserved clob s u ∧
      (∀ q, u.getMem q = s.getMem q) ∧ u.getReg .x31 = w 0x18200 ∧
      u.pc = (if lowerHit s 0x18060 0x18200 key then pc+760 else pc+764) := by
  have short := (reg .x25 (by decide)).trans a.short
  have g1 : Steps im t 1 1 _ := symRun_reloc gate2Block rfl hc.gate t hp trivial
  let v0 := gate2Block.res.st.toState t (gate2Block.res.pc.eval t + (pc+764-0x1000#64))
  have g1pc : v0.pc = pc+768 := by
    have hne : t.getReg .x31 = t.getReg .x25 := x31.trans short.symm
    change (if t.getReg .x31 != t.getReg .x25 then 4164#64 else 4100#64) + (pc+764-0x1000#64) = _
    rw [hne]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]; exact bv_reloc_off pc 764 4100 768 rfl
  have step := symRun_reloc secondBlock rfl hc.more v0 g1pc (by
    simp only [Result.obligs,secondBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show v0.getReg .x25 = w 0x18100 from short]
    decide)
  have size : j ≤ 26 := a.bans.count
  have len := a.bans.b0.1
  have hn : (cell s 0x18060).toNat ≤ 26 := by
    rw [a.bans.b0.2.1,bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := secondBlock.res.st.toState v0 (secondBlock.res.pc.eval v0 + (pc+768-0x1000#64))
  change Steps im v0 4 4 v at step
  have pos : v.pc = pc+736 := bv_reloc_off pc 768 4064 736 rfl
  have cnt : v.getReg .x30 = cell s 0x18060 := by
    change v0.getMem (v0.getReg .x25 + 18446744073709551456#64) = _
    rw [show v0.getReg .x25 = w 0x18100 from short, show v0.getMem _ = t.getMem _ from rfl, same]; rfl
  have ptr : v.getReg .x31 = w 0x18200 := by
    change v0.getReg .x25 + 256#64 = _
    rw [show v0.getReg .x25 = w 0x18100 from short]; rfl
  obtain ⟨u,k,hk,st,fr,u31,last⟩ := scan_from hc.scan pos (s := s) same
    (Or.inr rfl) hn (show v.getReg .x29 = w key from x28) cnt ptr
  have rv0 : RegsPreserved [] t v0 := SymState.regsPreserved rfl t _
  have rv1 : RegsPreserved [.x29,.x30,.x31] v0 v := SymState.regsPreserved rfl v0 _
  have rv : RegsPreserved clob t v := rv0.trans rv1 (by decide) (by decide)
  rw [BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨_,_,by omega,(g1.trans step).trans st,
    reg.trans (rv.trans fr.1 (c := clob) (fun _ z => z) (by decide)) (fun _ z => z) (fun _ z => z),
    fun q => (fr.2 q).trans (same q),u31,last⟩

theorem route (hc : At im pc) (hp : s.pc = pc+720)
    (a : Live p s sk msg top x fuel i j cache) {gd : GoodDigest} (d : DigMem s gd) :
    ∃ t k, k ≤ 325 ∧ Steps im s k k t ∧ RegsPreserved clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.pc = (if cache.failed gd.pos then pc+1120 else pc+832) := by
  obtain ⟨v,k,hk,step,rv,mv,key,v31,pos⟩ := one_run hc hp a d
  rw [← a.bans.failed]
  split at pos
  next b =>
    rw [b,Bool.true_or,if_pos rfl]
    have jump := Sr.UO.Retry.jump hc.hit 360 rfl pos
    exact ⟨_,_,by omega,step.trans jump,rv,mv,BitVec.add_assoc pc 760 360⟩
  next b =>
    rw [Bool.eq_false_iff.mpr b,Bool.false_or]
    obtain ⟨u,n,hn,tail,ru,mu,u31,last⟩ := zero_run hc pos a key v31 rv mv
    split at last
    next f =>
      rw [if_pos f]
      have jump := Sr.UO.Retry.jump hc.hit 360 rfl last
      exact ⟨_,_,by omega,(step.trans tail).trans jump,ru,mu,BitVec.add_assoc pc 760 360⟩
    next f =>
      rw [if_neg f]
      have g2 : Steps im u 1 1 _ := symRun_reloc gate2Block rfl hc.gate u last trivial
      let z := gate2Block.res.st.toState u (gate2Block.res.pc.eval u + (pc+764-0x1000#64))
      have zpc : z.pc = pc+832 := by
        have hne : u.getReg .x31 = w 0x18200 := u31
        have h25 : u.getReg .x25 = w 0x18100 := (ru .x25 (by decide)).trans a.short
        change (if u.getReg .x31 != u.getReg .x25 then 4164#64 else 4100#64) + (pc+764-0x1000#64) = _
        rw [hne, h25]; exact bv_reloc_off pc 764 4164 832 rfl
      exact ⟨z,_,by omega,(step.trans tail).trans g2,
        ru.trans (SymState.regsPreserved rfl u _ : RegsPreserved [] u z) (fun _ z => z) (by decide),mu,zpc⟩

theorem stale_run (hrej : CodeAt p.image (pc+1120) [0x001a8a93#32, 0xfe6a8313#32, 0xb8031ce3#32])
    (hfail : CodeAt p.image (pc+1132) Release.fail)
    (hp : s.pc = pc+1120) (cap : j ≤ REJ_CAP)
    (a : Live p s sk msg top x fuel i j cache) :
    ∃ t k, k ≤ 5 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j+1) cache := by
  have inc : s.getReg .x21 + 1#64 = w (j+1) := by rw [a.rejected]; exact bv_ofNat_add _ 1
  have eq : s.getReg .x21 + 1#64 + 18446744073709551590#64 = 0#64 ↔ j+1 > REJ_CAP := by
    change j ≤ 25 at cap
    rw [inc,← BitVec.toNat_inj,BitVec.toNat_add,w,bv_ofNat_toNat_of_lt (by omega)]
    change (j+1+18446744073709551590) % 2^64 = 0 ↔ j+1 > 25; omega
  let v := staleRejectBlock.res.st.toState s (staleRejectBlock.res.pc.eval s + (pc+1120-0x1000#64))
  have run : Steps p.image s 3 3 v := symRun_reloc staleRejectBlock rfl hrej s hp trivial
  have cnt : v.getReg .x21 = w (j+1) := inc
  have reg : RegsPreserved [.x6,.x21] s v := SymState.regsPreserved rfl s _
  have mem : ∀ q, v.getMem q = s.getMem q := fun _ => rfl
  have pos : v.pc = if j+1 > REJ_CAP then pc+1132 else pc := by
    simp only [v,SymState.toState_pc,staleRejectBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    rw [BitVec.add_assoc] at eq
    change s.getReg .x21 + 18446744073709551591#64 = 0#64 ↔ _ at eq
    simp only [eq]
    split
    · exact bv_reloc_off pc 1120 4108 1132 rfl
    · exact (bv_reloc_off pc 1120 2976 0 rfl).trans (BitVec.add_zero _)
  split at pos
  next b =>
    obtain ⟨u,vu,exit,service,status⟩ := Release.failure hfail pos
    refine ⟨_,_,le_rfl,run.trans vu,?_⟩
    rw [if_pos b]
    exact ⟨exit,service,status,fun _ e => nomatch e⟩
  next b =>
    refine ⟨_,_,by decide,run,?_⟩
    rw [if_neg b]
    have old := same_bans mem a.bans
    have bans : PrefixAt v (j+1) cache := by
      refine ⟨by omega,old.b3,old.b2,⟨old.b1.1.trans (by omega),old.b1.2⟩,
        ⟨old.b0.1.trans (by omega),old.b0.2⟩,fun l hl => ?_⟩
      exact ⟨(old.win l hl).1.trans (by omega),(old.win l hl).2⟩
    refine ⟨pos,⟨⟨fun i hi => (mem _).trans (a.inp.1 i hi),fun i hi => (mem _).trans (a.inp.2.1 i hi),
      fun i hi => (mem _).trans (a.inp.2.2.1 i hi),fun i hi => (mem _).trans (a.inp.2.2.2 i hi)⟩,
      Release.pair (s := s) (a := 0x20000) (b := 0x20000) (by decide) (fun _ _ => mem _) a.heap,
      a.saves.keep fun q _ _ => mem q,bans,fun lf hl => (mem _).trans (a.carries lf hl),
      ⟨fun i hi => (mem _).trans (a.suffixAt.1 i hi),(mem _).trans a.suffixAt.2⟩,?_,
      (reg _ (by decide)).trans a.stack,(reg _ (by decide)).trans a.remaining,cnt,
      (reg _ (by decide)).trans a.base,(reg _ (by decide)).trans a.upper,
      (reg _ (by decide)).trans a.lower,(reg _ (by decide)).trans a.short,
      (reg _ (by decide)).trans a.table⟩⟩
    unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide)]
    exact a.salt

end Short

def tail (mid rest : List (BitVec 32)) :=
  Gate.code ++ (Fields.start ++ ((Short.code ++ mid) ++ rest))

structure At (im : Image) (pc : Word) : Prop where
  gate : Gate.At im pc
  fields : Fields.At im pc
  checks : Short.At im pc

theorem linked {mid rest : List (BitVec 32)} (len : mid.length = 962)
    (hc : CodeAt im (pc+116) (tail mid rest)) (hfin : CodeAt im 0x2624#64 Fields.finish)
    (place : pc = 0x4334#64) :
    At im pc ∧ CodeAt im (pc+832) mid ∧ CodeAt im (pc+4680) rest := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+116+296) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨f,c,r⟩ := Fields.placed
    (by rw [List.length_append,show Short.code.length = 28 from rfl,len]) b hfin place
  obtain ⟨d,m⟩ := Fold91.split_code c
  change CodeAt im (pc+720+112) _ at m
  rw [BitVec.add_assoc] at m
  exact ⟨⟨Gate.placed a,f,Short.placed d⟩,m,r⟩

def Fresh (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache} {s : MachineState} {gd : GoodDigest},
    CacheRange top.cache → i+(fuel+1) = M_FTS → j ≤ REJ_CAP → s.pc = pc+832 →
    Live p s sk msg top x (fuel+1) i j cache → DigMem s gd →
    cache.banned gd.pos = false → cache.failed gd.pos = false →
    SimRun p.image s (signAttemptS searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (SG_TRY-780) fun u y c =>
        c.cycles ≤ SG_TRY-780 ∧ match y with
          | .inr sig => Done p.image u (some sig)
          | .inl cache' =>
            if j+1 > REJ_CAP then Done p.image u none
            else u.pc = pc ∧ Live p u sk msg top x (fuel+1) i (j+1) cache'

theorem attempt_of_fresh (h : p.Fits) (hc : At p.image pc)
    (hrej : CodeAt p.image (pc+1120) [0x001a8a93#32, 0xfe6a8313#32, 0xb8031ce3#32])
    (hfail : CodeAt p.image (pc+1132) Release.fail)
    (place : pc = 0x4334#64) (fresh : Fresh p pc) :
    Attempt p pc := by
  intro sk msg top x fuel i j cache s t ans gd range r dec ban
  obtain ⟨k,c,u,hk,b,gate,pos,live,out,dig,_,_,high,low⟩ := Gate.admitted h hc.gate r dec ban
  obtain ⟨l,d,v,hl,e,fields,pv,lv,dg⟩ := Fields.run h hc.fields place pos live out dig high low
  obtain ⟨z,n,hn,short,reg,mem,last⟩ := Short.route hc.checks pv lv dg
  have lz := lv.keep h reg (fun q _ => mem q) ⟨fun i hi =>
    (mem _).trans (lv.suffixAt.1 i hi),(mem _).trans lv.suffixAt.2⟩
  have pre := (gate.trans fields).trans short
  have room : 780 ≤ SG_TRY := by decide
  cases failed : cache.failed gd.pos with
  | true =>
    rw [failed,if_pos rfl] at last
    obtain ⟨w,m,hm,st,result⟩ := Short.stale_run hrej hfail last r.cap lz
    have eq : signAttemptS searchP (againU fullUP) (skSeedOf sk) top (saltAt (saltSeed x) i) gd cache =
        pure (.inl cache) := by simp only [signAttemptS,failed,if_true]
    rw [eq]
    refine (SimRun.of_steps_val _ (pre.trans st)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by dsimp only; omega,result⟩
  | false =>
    rw [failed,if_neg (by decide)] at last
    have keep : DigMem z gd := ⟨(mem _).trans dg.pos,fun l hl => (mem _).trans (dg.leaf l hl),
      (mem _).trans dg.own0,(mem _).trans dg.uLog,fun l hl => (mem _).trans (dg.leaves l hl),
      fun l hl => (mem _).trans (dg.owners l hl),fun l => (mem _).trans (dg.words l)⟩
    refine (SimRun.steps_then pre (fresh range r.total r.cap last lz keep ban failed)).conseq (by omega) ?_
    rintro _ _ _ ⟨a,⟨cost,post⟩,_,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,post⟩

end Survive.Loop
end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Winner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Starts (Parts Matrix)
open Retry

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def headBody : List (BitVec 32) :=
  [0x00cc5293#32,0x00329313#32,0x00001237#32,0x0e023903#32,0x00620233#32,0x0e823983#32,
   0x00530233#32,0x00503f33#32,0x01e20233#32,0x00920213#32,0x00495933#32,0x00018237#32,
   0x00620233#32,0x04020213#32,0x00023f03#32,0x000213b7#32,0x00ba0fb7#32,0x00829313#32,
   0x006f8fb3#32]
def headSub : List (BitVec 32) := headBody ++ [0x00008067#32]
theorem headSub_length : headSub.length = 20 := rfl

def probeTest : List (BitVec 32) := [0x020f0263#32]
def read : List (BitVec 32) := [0xffff0f13,0x027f0a33,0x01fa0a33,0x000a3303,0xff2316e3]
def probe := probeTest ++ read

def entryPC (l : Fin 3) : Word := ![0x4900,0x486c,0x47fc] l
def luiLayer (l : Fin 3) : BitVec 32 := ![0x00000c37,0x00001c37,0x00002c37] l
def stageCall (l : Fin 3) : BitVec 32 := ![0x0c4001ef,0x158001ef,0x1c8001ef] l
def stageOff (l : Fin 3) : BitVec 21 := ![0xc4,0x158,0x1c8] l
def stageEntry (l : Fin 3) : List (BitVec 32) := [luiLayer l] ++ [stageCall l]
theorem stageEntry_length (l : Fin 3) : (stageEntry l).length = 2 := rfl

def stageFront : List (BitVec 32) :=
  [0xfb1ff0ef#32] ++ (probe ++ ([0x390000ef#32,0x000400e7#32] ++ [0x02c18067#32]))
theorem stageFront_length : stageFront.length = 10 := rfl

shrincs_block headB := symRun {} headBody 0x1000#64 19
shrincs_block probeTestB := symRun {} probeTest 0x1000#64 1
shrincs_block rd := symRun {} read 0x1000#64 5
shrincs_block luiL0 := symRun {} [luiLayer 0] 0x1000#64 1
shrincs_block luiL1 := symRun {} [luiLayer 1] 0x1000#64 1
shrincs_block luiL2 := symRun {} [luiLayer 2] 0x1000#64 1

variable {im : Image} {pc : Word} {s t : MachineState} {gd : GoodDigest}
    {cache : PrefixCache} {j : Nat} {l : Fin 3} {n tree : Nat}

theorem lui_layer_run (hc : CodeAt im pc [luiLayer l]) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x24 = w l.val <<< 12 ∧
      RegsPreserved [.x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_reloc luiL0 rfl hc s hp trivial,bv_reloc_pc0 pc 4,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc luiL1 rfl hc s hp trivial,bv_reloc_pc0 pc 4,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc luiL2 rfl hc s hp trivial,bv_reloc_pc0 pc 4,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem head_sub_run (hc : CodeAt im 0x4978 headSub) (hp : s.pc = 0x4978)
    (dg : DigMem s gd) (hx24 : s.getReg .x24 = w l.val <<< 12) :
    ∃ t, Steps im s 20 20 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x24 = s.getReg .x24 ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x4 = w (0x18040+8*l.val) ∧ t.getReg .x5 = w l.val ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
      t.getReg .x30 = cell s (0x18040+8*l.val) ∧ t.getReg .x31 = w (recordAt l 0) ∧
      t.getReg .x7 = w 0x21000 := by
  obtain ⟨hbody,hret⟩ := Fold91.split_code hc
  change CodeAt im (0x4978#64+76) [0x00008067#32] at hret
  have pos : s.getMem 0x10e0 = w gd.pos.nat := dg.pos
  have leaf := dg.leaf l (by omega)
  have run : ∃ u, Steps im s 19 19 u ∧ u.pc = 0x4978#64+76 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x3 = s.getReg .x3 ∧
      u.getReg .x24 = s.getReg .x24 ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x4 = w (0x18040+8*l.val) ∧ u.getReg .x5 = w l.val ∧
      u.getReg .x18 = w (htTree l gd.pos.nat) ∧ u.getReg .x19 = w (gd.pos.leafAt l) ∧
      u.getReg .x30 = cell s (0x18040+8*l.val) ∧ u.getReg .x31 = w (recordAt l 0) ∧
      u.getReg .x7 = w 0x21000 := by
    fin_cases l
    · refine ⟨_,symRun_reloc headB rfl hbody s hp (by
          simp only [Result.obligs,headB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hx24]; decide),
        rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,?_,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; exact leaf,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,rfl⟩
      simp only [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]
      change s.getMem 0x10e0 >>> (9#64).toNat = _
      rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
    · refine ⟨_,symRun_reloc headB rfl hbody s hp (by
          simp only [Result.obligs,headB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hx24]; decide),
        rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,?_,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; exact leaf,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,rfl⟩
      simp only [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]
      change s.getMem 0x10e0 >>> (19#64).toNat = _
      rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
    · refine ⟨_,symRun_reloc headB rfl hbody s hp (by
          simp only [Result.obligs,headB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hx24]; decide),
        rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; try rfl
        ,?_,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; exact leaf,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,
        by simp [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]; rfl,rfl⟩
      simp only [SymState.toState_getReg,headB.res,RegFile.get,E.eval,BinOp.eval,hx24]
      change s.getMem 0x10e0 >>> (28#64).toNat = _
      rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  obtain ⟨u,su,pu,u1,u2,u3,u24,mu,u4,u5,u18,u19,u30,u31,u7⟩ := run
  have retSt := Steps.of_ret hret 0 rfl u pu
  rw [u1] at retSt
  exact ⟨_,su.trans retSt,rfl,u2,u3,u24,mu,u4,u5,u18,u19,u30,u31,u7⟩

theorem probe_test_run (hc : CodeAt im pc probeTest) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then pc+36 else pc+4) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc probeTestB rfl hc s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,probeTestB.res,E.eval,CmpOp.eval,beq_iff_eq]
  split
  · exact bv_reloc_pc0 pc 36
  · exact bv_reloc_pc0 pc 4

def changed := [Reg.x6,.x20,.x30]
def Keep (s t : MachineState) := RegsPreserved changed s t ∧ ∀ q, t.getMem q = s.getMem q

theorem read_run (hc : CodeAt im (pc+4) read) (hp : s.pc = pc+4)
    (hn : n < 26) (len : s.getReg .x30 = w (n+1)) (ptr : s.getReg .x31 = w (recordAt l 0))
    (stride : s.getReg .x7 = w 0x21000) :
    ∃ t, Steps im s 5 8 t ∧
      t.pc = (if cell s (recordAt l n) = s.getReg .x18 then pc+24 else pc) ∧
      t.getReg .x30 = w n ∧ t.getReg .x20 = w (recordAt l n) ∧ Keep s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len,w,w,← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : (s.getReg .x30 + 18446744073709551615#64) * s.getReg .x7 + s.getReg .x31 =
      w (recordAt l n) := by
    rw [dec,stride,ptr,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold recordAt base SFit.retry
    omega
  refine ⟨_,symRun_reloc rd rfl hc s hp ?_,?_,dec,addr,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,rd.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]
    unfold recordAt base SFit.retry
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getMem ((s.getReg .x30 + 18446744073709551615#64) * s.getReg .x7 + s.getReg .x31)
        != s.getReg .x18 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    rw [addr]
    change (if cell s (recordAt l n) != s.getReg .x18 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    simp only [bne_iff_ne,ne_eq,ite_not]
    split
    · exact bv_reloc_off pc 4 4116 24 rfl
    · exact (bv_reloc_off pc 4 4092 0 rfl).trans (BitVec.add_zero _)

def ExitAt (pc : Word) (l : Fin 3) (t : MachineState) : Option Nat → Prop
  | none => t.pc = pc+36
  | some i => t.pc = pc+24 ∧ t.getReg .x20 = w (recordAt l i)

theorem scan_run (hc : CodeAt im pc probe) (hp : t.pc = pc)
    (same : ∀ a, t.getMem a = s.getMem a) (hn : n ≤ 26)
    (key : t.getReg .x18 = w tree) (len : t.getReg .x30 = w n)
    (ptr : t.getReg .x31 = w (recordAt l 0)) (stride : t.getReg .x7 = w 0x21000) :
    ∃ u k c, k ≤ 6*n+1 ∧ c ≤ 9*n+1 ∧ Steps im t k c u ∧ Keep t u ∧
      ExitAt pc l u (scan s (recordAt l) (w tree) n) := by
  obtain ⟨testAt,readAt⟩ := Fold91.split_code hc
  induction n generalizing t with
  | zero =>
    obtain ⟨v,st,pos,reg,mem⟩ := probe_test_run testAt hp
    rw [len,if_pos rfl] at pos
    exact ⟨_,1,1,le_rfl,le_rfl,st,⟨reg.mono (by decide),mem⟩,pos⟩
  | succ n ih =>
    obtain ⟨v,st,pos,reg,mem⟩ := probe_test_run testAt hp
    rw [len,if_neg (by rw [← BitVec.toNat_inj,w,bv_ofNat_toNat_of_lt (by omega),
      show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u,vu,pu,rem,addr,ku⟩ := read_run readAt pos hn ((reg _ (by decide)).trans len)
      ((reg _ (by decide)).trans ptr) ((reg _ (by decide)).trans stride)
    have tu : Keep t u := ⟨reg.trans ku.1 (by decide) (by decide),fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (recordAt l n) = cell s (recordAt l n) from (mem _).trans (same _),
      reg _ (by decide),key] at pu
    rw [scan]
    split
    next eq =>
      rw [if_pos eq] at pu
      exact ⟨_,_,_,by omega,by omega,st.trans vu,tu,pu,addr⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z,k,c,hk,cc,uz,kz,pz⟩ := ih pu (fun q => (tu.2 q).trans (same q)) (by omega)
        ((tu.1 _ (by decide)).trans key) rem ((tu.1 _ (by decide)).trans ptr)
        ((tu.1 _ (by decide)).trans stride)
      exact ⟨_,_,_,by omega,by omega,(st.trans vu).trans uz,
        ⟨tu.1.trans kz.1 (by decide) (by decide),fun q => (kz.2 q).trans (tu.2 q)⟩,pz⟩

def Result (s t : MachineState) (l : Fin 3) (tree : Nat) : Option Selected → Prop
  | none => t.pc = 0x49f0
  | some win => t.pc = 0x49e4 ∧ ∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt s l i tree win

theorem index_lt (s : MachineState) (addr : Nat → Nat) (key : Word) (n i : Nat)
    (h : scan s addr key n = some i) : i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ih h)

theorem lookup_run (headAt : CodeAt im 0x4978 headSub) (frontAt : CodeAt im 0x49c8 stageFront)
    (place : pc = entryPC l) (hc : CodeAt im pc (stageEntry l)) (hp : s.pc = pc)
    (dg : DigMem s gd) (a : PrefixAt s j cache) :
    ∃ t k c, k ≤ 180 ∧ c ≤ 258 ∧ Steps im s k c t ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = pc+8 ∧ t.getReg .x24 = w l.val <<< 12 ∧
      (∀ q, t.getMem q = s.getMem q) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
      Result s t l (htTree l gd.pos.nat) (cache.wins.lookup (l.val,htTree l gd.pos.nat)) := by
  obtain ⟨luiAt,callAt⟩ := Fold91.split_code hc
  change CodeAt im (pc+4) [stageCall l] at callAt
  obtain ⟨u0,su0,pu0,u0_24,r0,m0⟩ := lui_layer_run luiAt hp
  have decSt : decodeInstruction (stageCall l) = some (.base (.JAL .x3 (stageOff l))) := by
    fin_cases l <;> rfl
  have tgtSt : pc+4 + signExtend21 (stageOff l) = 0x49c8 := by rw [place]; fin_cases l <;> rfl
  have fetchSt : fetch im u0 = some (.base (.JAL .x3 (stageOff l))) :=
    (CodeAt.fetch_at callAt 0 (stageCall l) rfl u0 (pu0.trans (BitVec.add_zero _).symm)).trans decSt
  let u1 := (u0.setReg .x3 (pc+4+4)).setPC 0x49c8
  have jSt : Steps im u0 1 1 u1 := by
    refine Steps.step fetchSt ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pu0,u1]
    exact congrArg _ tgtSt
  obtain ⟨callH,rF⟩ := Fold91.split_code frontAt
  change CodeAt im (0x49c8#64+4) _ at rF
  obtain ⟨probeAt,_⟩ := Fold91.split_code rF
  have jH := Steps.of_jal_ra ((CodeAt.fetch_at callH 0 0xfb1ff0ef#32 rfl u1 rfl).trans
    (show decodeInstruction 0xfb1ff0ef#32 = some (.base (.JAL .x1 0x1fffb0)) from rfl))
  rw [show u1.pc = 0x49c8#64 from rfl,show (0x49c8#64 : Word) + signExtend21 0x1fffb0 = 0x4978 from rfl] at jH
  let u2 := (u1.setReg .x1 (0x49c8#64+4)).setPC 0x4978
  change Steps im u1 1 1 u2 at jH
  obtain ⟨v,sv,pv,sp,v3,v24,mv,_,_,key,lf,len,ptr,stride⟩ :=
    head_sub_run headAt rfl (s := u2) (dg := ⟨(m0 _).trans dg.pos,fun k hk => (m0 _).trans (dg.leaf k hk),
      (m0 _).trans dg.own0,(m0 _).trans dg.uLog,fun k hk => (m0 _).trans (dg.leaves k hk),
      fun k hk => (m0 _).trans (dg.owners k hk),fun k => (m0 _).trans (dg.words k)⟩) u0_24
  have pv' : v.pc = 0x49c8#64+4 := pv.trans (by change (0x49c8#64+4) &&& ~~~1#64 = _; rfl)
  have cap : j ≤ 26 := a.count
  have wl := a.win l l.isLt
  have hn : (cell s (0x18040+8*l)).toNat ≤ 26 := by
    rw [wl.2.1,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have len' : v.getReg .x30 = w (cell s (0x18040+8*l)).toNat := by
    rw [len,show cell u2 (0x18040+8*l) = cell s (0x18040+8*l) from m0 _,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨t,k,c,hk,cc,vt,keep,out⟩ := scan_run probeAt pv' (fun q => (mv q).trans (m0 q)) hn key len' ptr stride
  have v3' : v.getReg .x3 = pc+8 := v3.trans (BitVec.add_assoc pc 4 4)
  refine ⟨_,_,_,by omega,by omega,(((su0.trans jSt).trans jH).trans sv).trans vt,
    (keep.1 _ (by decide)).trans (sp.trans (r0 .x2 (by decide))),
    (keep.1 _ (by decide)).trans v3',(keep.1 _ (by decide)).trans (v24.trans u0_24),
    fun q => (keep.2 q).trans ((mv q).trans (m0 q)),
    (keep.1 _ (by decide)).trans key,(keep.1 _ (by decide)).trans lf,?_⟩
  have ht := lt_of_le_of_lt (Nat.div_le_self gd.pos.nat (2^(htBitOffset l+htHeight l))) (Short.pos_lt gd.pos)
  have f := a.lookup (tree := htTree l gd.pos.nat) l.isLt ht
  cases hidx : scan s (recordAt l) (w (htTree l gd.pos.nat)) (cell s (0x18040+8*l)).toNat with
  | none =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val,htTree l gd.pos.nat) <;> rw [e] at f
    · exact out
    · contradiction
  | some i =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val,htTree l gd.pos.nat) <;> rw [e] at f
    · contradiction
    · exact ⟨out.1,i,lt_of_lt_of_le (index_lt _ _ _ _ _ hidx) hn,out.2,f⟩

open Fold91
open TreeT (leafSrc leafDst)
abbrev layer (l : Fin 3) : Fin 4 := ⟨l.val,by omega⟩

def helperDispatch : List (BitVec 32) :=
  [0x00cc5393#32,0x0033f393#32,0x00003437#32,0x00ff4bb7#32,0x00100313#32,0x02638263#32,
   0x94840413#32,0x2a0b8b93#32,0x1f800313#32,0x00028fb7#32,0x02038263#32,0x00034fb7#32,
   0x2b8f8f93#32,0x0180006f#32,0x95440413#32,0xc90b8b93#32,0x0002ffb7#32,0xa38f8f93#32,
   0x21000313#32,0x00c39393#32]

def initSuffix : List (BitVec 32) :=
  [0x02698ab3,0x00050337,0x006a8ab3,0x04800313,0x026984b3,0x000d4337,0x006484b3,
   0x01099c13,0x0183ec33]

/-- Yukon R3B (ours): the shared buffer init (`Fold91.Trace.SharedInit`, its tree-word stores a loop). -/
def init : List (BitVec 32) := Fold91.Trace.SharedInit.code

def helpers : List (BitVec 32) :=
  helperDispatch ++ initSuffix ++ init ++ [0x00008067#32]

theorem helpers_length : helpers.length = 49 := rfl

def active : List (BitVec 32) := [0x390000ef#32] ++ [0x000400e7#32]
shrincs_block hdPre := symRun {} (helperDispatch.take 6) 0x1000#64 6
shrincs_block hd02a := symRun {} ((helperDispatch.drop 6).take 5) 0x1000#64 5
shrincs_block hd2 := symRun {} ((helperDispatch.drop 11).take 3) 0x1000#64 3
shrincs_block hd1 := symRun {} ((helperDispatch.drop 14).take 5) 0x1000#64 5
shrincs_block initEnd := symRun {} ([0x00c39393#32] ++ initSuffix) 0x1000#64 10

variable {lf : Nat} {co : List Nat}

structure Params (l : Fin 3) (lf : Nat) (s : MachineState) : Prop where
  entry : s.getReg .x8 = Link.savedEntry (layer l)
  out : s.getReg .x9 = w (leafDst lf)
  src : s.getReg .x21 = w (leafSrc (layer l) lf)
  tab : s.getReg .x23 = w (tabBase (layer l))
  hdr : s.getReg .x24 = (w l <<< 12) ||| (w lf <<< 16)
  cursor : s.getReg .x31 = w (SFit.activeBase l)

theorem params_loop (hc : CodeAt im 0x4d74 helpers) (hp : s.pc = 0x4d74)
    (leaf : s.getReg .x19 = w lf) (hx24 : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val) :
    ∃ t k, k ≤ 24 ∧ Steps im s k (k+6) t ∧ t.pc = 0x4de8 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ (∀ a, t.getMem a = s.getMem a) ∧ Params l lf t := by
  have dst : s.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst lf) := by
    change s.getReg .x19 * w 72 + w 0xd4000 = _
    rw [leaf,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1; unfold leafDst; omega
  have src : s.getReg .x19 * w (24*htL l) + w 0x50000 = w (leafSrc (layer l) lf) := by
    rw [leaf,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
  have cPre : CodeAt im 0x4d74 (helperDispatch.take 6) := CodeAt.sub hc 0 6 (by decide)
  have c02a : CodeAt im 0x4d8c ((helperDispatch.drop 6).take 5) := CodeAt.sub hc 6 5 (by decide)
  have c2 : CodeAt im 0x4da0 ((helperDispatch.drop 11).take 3) := CodeAt.sub hc 11 3 (by decide)
  have c1 : CodeAt im 0x4dac ((helperDispatch.drop 14).take 5) := CodeAt.sub hc 14 5 (by decide)
  have cEnd : CodeAt im 0x4dc0 ([0x00c39393#32] ++ initSuffix) := CodeAt.sub hc 19 10 (by decide)
  have sPre := symRun_reloc hdPre rfl cPre s hp trivial
  let v0 := hdPre.res.st.toState s (hdPre.res.pc.eval s + (0x4d74#64 - 0x1000#64))
  fin_cases l
  · have pv0 : v0.pc = 0x4d8c := by
      simp [v0,SymState.toState_pc,hdPre.res,E.eval,BinOp.eval,CmpOp.eval,hx24]
    have v0_x7 : v0.getReg .x7 = 0#64 := by
      simp [v0,SymState.toState_getReg,hdPre.res,RegFile.get,E.eval,BinOp.eval,hx24]
    have s02 := symRun_reloc hd02a rfl c02a v0 pv0 trivial
    let v1 := hd02a.res.st.toState v0 (hd02a.res.pc.eval v0 + (0x4d8c#64 - 0x1000#64))
    have pv1 : v1.pc = 0x4dc0 := by
      simp [v1,SymState.toState_pc,hd02a.res,E.eval,CmpOp.eval,v0_x7]
    have post := symRun_reloc initEnd rfl cEnd v1 pv1 trivial
    exact ⟨_,21,by decide,(sPre.trans s02).trans post,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      dst,src,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval,hx24,leaf],
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl⟩
  · have pv0 : v0.pc = 0x4dac := by
      simp [v0,SymState.toState_pc,hdPre.res,E.eval,BinOp.eval,CmpOp.eval,hx24]
    have s1 := symRun_reloc hd1 rfl c1 v0 pv0 trivial
    let v1 := hd1.res.st.toState v0 (hd1.res.pc.eval v0 + (0x4dac#64 - 0x1000#64))
    have post := symRun_reloc initEnd rfl cEnd v1 rfl trivial
    exact ⟨_,21,by decide,(sPre.trans s1).trans post,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd1.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      dst,src,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd1.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd1.res,hdPre.res,RegFile.get,E.eval,BinOp.eval,hx24,leaf],
      by simp [v1,v0,SymState.toState_getReg,initEnd.res,hd1.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl⟩
  · have pv0 : v0.pc = 0x4d8c := by
      simp [v0,SymState.toState_pc,hdPre.res,E.eval,BinOp.eval,CmpOp.eval,hx24]; rfl
    have v0_x7 : v0.getReg .x7 = 2#64 := by
      simp [v0,SymState.toState_getReg,hdPre.res,RegFile.get,E.eval,BinOp.eval,hx24]
    have s02 := symRun_reloc hd02a rfl c02a v0 pv0 trivial
    let v1 := hd02a.res.st.toState v0 (hd02a.res.pc.eval v0 + (0x4d8c#64 - 0x1000#64))
    have pv1 : v1.pc = 0x4da0 := by
      simp [v1,SymState.toState_pc,hd02a.res,E.eval,CmpOp.eval,v0_x7]
    have s2 := symRun_reloc hd2 rfl c2 v1 pv1 trivial
    let v2 := hd2.res.st.toState v1 (hd2.res.pc.eval v1 + (0x4da0#64 - 0x1000#64))
    have post := symRun_reloc initEnd rfl cEnd v2 rfl trivial
    exact ⟨_,24,by decide,((sPre.trans s02).trans s2).trans post,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
      by simp [v2,v1,v0,SymState.toState_getReg,initEnd.res,hd2.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      dst,src,
      by simp [v2,v1,v0,SymState.toState_getReg,initEnd.res,hd2.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl,
      by simp [v2,v1,v0,SymState.toState_getReg,initEnd.res,hd2.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval,hx24,leaf],
      by simp [v2,v1,v0,SymState.toState_getReg,initEnd.res,hd2.res,hd02a.res,hdPre.res,RegFile.get,E.eval,BinOp.eval]; rfl⟩

def Input (l : Fin 3) (lf : Nat) (co : List Nat) (s : MachineState) :=
  ∀ c < htL l, NodeAt s (w (leafSrc (layer l) lf + 24*c)) (startOf l co lf c)

theorem init_loop (hc : CodeAt im pc init) (hp : s.pc = pc)
    (tr : s.getReg .x18 = w tree) (a : Params l lf s)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t, Steps im s 46 46 t ∧ t.pc = pc+76 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  obtain ⟨t,step,pt,o⟩ := Trace.SharedInit.run hc hp
  have m := o.frame
  have k (r : Reg) (h : r ∉ [.x5,.x6,.x11,.x12,.x22,.x25,.x26,.x27]) : t.getReg r = s.getReg r := o.regs r h
  refine ⟨t,step,pt,k _ (by decide),k _ (by decide),k _ (by decide),k _ (by decide),k _ (by decide),
    k _ (by decide),m,(k _ (by decide)).trans a.entry,
    ⟨?_,?_,fun i hi => o.zeros i hi,fun i hi => by omega,o.x5,(k _ (by decide)).trans a.out,o.x11,o.x12,
      (k _ (by decide)).trans a.src,o.x22,(k _ (by decide)).trans a.tab,(k _ (by decide)).trans a.hdr,
      o.x25,o.x26,o.x27⟩,?_⟩
  · intro i hi
    have size : (row91 (layer l)).size = htL l := by fin_cases l <;> rfl
    rw [size] at hi
    have len : htL l ≤ 22 := by fin_cases l <;> decide
    have space := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
    have lo : 0x3c000 ≤ leafSrc (layer l) lf := space.srcLo
    have up : leafSrc (layer l) lf + 528 ≤ 0xd4000 := space.srcHi
    refine node_keep (by omega) (start i hi) ?_
    intro z zlo zhi
    apply m
    simp [chRng]; omega
  · refine o.buffers tr ro (by fin_cases l <;> decide) ?_ (fun _ => rfl)
    intro i pad
    fin_cases l <;> first | change i < 6 ∧ 12 ≤ 2*i+1 at pad; omega
                          | change i < 7 ∧ 13 ≤ 2*i+1 at pad; omega
  · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor,Trace.first,low,Bool.false_eq_true,if_false,Trace.wide,
      Nat.mul_zero,Nat.add_zero]
    exact (k _ (by decide)).trans a.cursor

theorem shared_run {callW : BitVec 32} {off : BitVec 21} (shared : CodeAt im 0x4d74 helpers)
    (hc : CodeAt im pc [callW]) (dec : decodeInstruction callW = some (.base (.JAL .x1 off)))
    (target : pc + signExtend21 off = 0x4d74) (al : (pc+4) &&& ~~~1#64 = pc+4)
    (hp : s.pc = pc) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hx24 : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 72 ∧ Steps im s k (k+6) t ∧ t.pc = pc+4 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      MemEqOutside chRng s t ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have jump := Steps.of_jal_ra ((CodeAt.fetch_at hc 0 callW rfl s
    (hp.trans (BitVec.add_zero _).symm)).trans dec)
  rw [hp,target] at jump
  let a := (s.setReg .x1 (pc+4)).setPC 0x4d74
  change Steps im s 1 1 a at jump
  obtain ⟨v,k,hk,sv,pv,ra,sp,v3,tv,iv,kv,m,args⟩ := params_loop shared (s := a) (l := l) rfl
    (show a.getReg .x19 = w lf from leaf) (show (a.getReg .x24 >>> 12) &&& 3#64 = w l.val from hx24)
  have data : Input l lf co v := by
    intro i hi
    simp only [NodeAt,m]
    exact start i hi
  have ini : CodeAt im 0x4de8 init := CodeAt.sub shared 29 19 (by decide)
  have ret : CodeAt im 0x4e34 [0x00008067#32] := CodeAt.sub shared 48 1 (by decide)
  obtain ⟨u,vu,pu,ru,su,u3,tu,iu,ku,fr,entry,g,cur⟩ :=
    init_loop ini pv (tv.trans (show a.getReg .x18 = w tree from tr)) args hl data
      (table_keep_high ro (fun q _ => m q))
  have back : u.getReg .x1 &&& ~~~1#64 = pc+4 := by
    rw [ru,ra]; exact al
  have ut := Steps.of_ret ret 0 rfl u pu
  rw [back] at ut
  refine ⟨_,1+k+46+1,by omega,(((jump.trans sv).trans vu).trans ut).of_eq rfl (by omega),rfl,
    su.trans sp,u3.trans v3,tu.trans tv,iu.trans iv,ku.trans kv,fun q hq => (fr q hq).trans (m q),
    entry,Trace.Compact.leave_gen _ g,?_⟩
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
  exact cur

theorem enter (shared : CodeAt im 0x4d74 helpers) (hc : CodeAt im 0x49e4 active) (hp : s.pc = 0x49e4)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hx24 : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 73 ∧ Steps im s k (k+6) t ∧ t.pc = Link.savedEntry (layer l) ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      t.getReg .x1 &&& ~~~1#64 = 0x49ec ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  obtain ⟨pa,call⟩ := split_code hc
  change CodeAt im (0x49e4#64+4) [0x000400e7#32] at call
  obtain ⟨u,k,hk,run,pu,su,u3,_,_,ku,fr,entry,g,cur⟩ :=
    shared_run shared pa (show decodeInstruction 0x390000ef#32 = some (.base (.JAL .x1 0x390)) from rfl)
      rfl rfl hp tr leaf hx24 hl start ro
  have fetch := (CodeAt.fetch_at call 0 0x000400e7 rfl u (by simpa using pu)).trans
    (show decodeInstruction 0x000400e7 = some (.base (.JALR .x1 .x8 0)) from rfl)
  let t := (u.setReg .x1 (u.pc+4)).setPC (Link.savedEntry (layer l))
  have step : ordinaryStep u (.base (.JALR .x1 .x8 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,entry,t]
    fin_cases l <;> rfl
  have ut : Steps im u 1 1 t := Steps.step fetch step (Steps.refl _)
  refine ⟨t,k+1,by omega,(run.trans ut).of_eq rfl (by omega),rfl,entry,?_,su,u3,ku,fr,
    ⟨g.inputs,?_,g.zeros,g.outs,g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,
      g.x23,g.x24,g.x25,g.x26,g.x27⟩,?_⟩
  · change (u.pc+4) &&& ~~~1#64 = _
    rw [pu]; rfl
  · refine Buffers.init (table_keep_high g.bufs.ro fun _ _ => rfl) g.bufs.treeWord g.zeros
      (fun i hi => (g.bufs.pairs i hi).treeWord) ?_
    intro i hi pad
    have low := (g.bufs.pairs i hi).snd (.inl pad)
    rw [S54F.Row.pair,if_pos pad] at low
    exact ⟨low.1,low.2⟩
  · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
    exact cur

def savedCost (l : Fin 3) (lf : Nat) :=
  Trace.Compact.price (layer l) (Trace.first (layer l) lf) (row91 (layer l)).size

theorem active_run (shared : CodeAt im 0x4d74 helpers) (sites : Link.SavedAt im)
    (hc : CodeAt im 0x49e4 active) (hp : s.pc = 0x49e4)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hx24 : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    SimRun im s (htLeafM l tree lf co true) (73+((savedCost l lf).steps+1)) fun t y c =>
      t.pc = 0x49ec ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t ∧
      Trace.Recorded (layer l) lf y.2 t ∧ y.1.length = 3 ∧
      (∀ i < 3, NodeAt t (w (leafDst lf+24*i)) (y.1.getD i 0)) ∧
      c.cycles ≤ 80+(savedCost l lf).cycles ∧ c.calls = (savedCost l lf).calls ∧
      c.blocks = (savedCost l lf).blocks := by
  obtain ⟨v,k,hk,sv,pv,mode,ra,sp,v3,idx,fr,g,cur⟩ := enter shared hc hp tr leaf hx24 hl start ro
  have run := Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) (TreeT.leafSpace (l := layer l) ⟨lf,hl⟩) hl
    (Trace.Compact.sites sites.bank) rfl (sites.fold _) (sites.ret _) pv mode g cur
  refine (SimRun.steps_then sv run).conseq (Nat.add_le_add_right hk _) ?_
  rintro t y c ⟨_,⟨pt,len,out,_,move,recAt,rfl⟩,_,rfl⟩ _
  refine ⟨pt.trans ra,(move.regs _ (by decide)).trans sp,(move.regs _ (by decide)).trans v3,
    (move.regs _ (by decide)).trans idx,
    fun q hq => (move.mem q hq).trans (fr q ?_),recAt,len,out,?_,?_,?_⟩
  · exact fun r hr => hq r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  all_goals simp only [ExecCost.add,savedCost]; omega

theorem leaf_lt (p : HTPos) (l : Fin 3) : p.leafAt l < htN l := by
  fin_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt

variable {p : Parts} {sk : SecretKey} {msg : Message} {win : Selected}

theorem protect (h : MemEqOutside Starts.frame s t) : Protected s t := by
  intro i hi
  apply h
  simp only [Starts.frame,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,bv_ofNat_toNat_of_lt (by omega : i < 2^64)]
  omega

theorem digest_keep (d : DigMem s gd)
    (fr : ∀ q : Word, 0x10e0 ≤ q.toNat → q.toNat < 0x1578 → t.getMem q = s.getMem q) :
    DigMem t gd := by
  refine ⟨(fr _ (by decide) (by decide)).trans d.pos,fun l hl => (fr _ ?_ ?_).trans (d.leaf l hl),
    (fr _ (by decide) (by decide)).trans d.own0,(fr _ (by decide) (by decide)).trans d.uLog,
    fun l hl => (fr _ ?_ ?_).trans (d.leaves l hl),fun l hl => (fr _ ?_ ?_).trans (d.owners l hl),
    fun l => (fr _ ?_ ?_).trans (d.words l)⟩
  all_goals
    rw [BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega)]
    norm_num [ShrincsGolfCandidate.S2795.Machine.Img.ADDR_POS,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_LEAVES,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_OWNERS,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_BGS_RK]
    omega

def Hit (pc : Word) (s t : MachineState) (l : Fin 3) (tree lf : Nat) (win : Selected)
    (cache : PrefixCache) (y : Option (Selected × Active × PrefixCache)) (c : ExecCost) : Prop :=
  t.pc = pc+52 ∧ SFit.treePost l true s t c.cycles ∧
  (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i tree win) ∧
  (∃ a, y = some (win,a,cache) ∧ Trace.Recorded (layer l) lf a t) ∧
  c.calls = TreeField.prfCalls (layer l) + (savedCost l lf).calls ∧ c.calls = c.blocks

theorem cost_bound (l : Fin 3) (lf : Nat) :
    Starts.steps (layer l) + (180+2+(73+((savedCost l lf).steps+1))) ≤ SFit.hit l ∧
    (savedCost l lf).calls = (savedCost l lf).blocks := by
  rw [savedCost,Trace.active_charge _ l.isLt]
  fin_cases l <;> decide +kernel

theorem frame_keep (hl : lf < htN l) (m : MemEqOutside Starts.frame s t)
    {u : MachineState} (fr : MemEqOutside (Trace.frame (layer l) (leafDst lf)) t u) :
    MemEqOutside (SFit.treeFrame l true) s u := by
  have sp := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
  have lo : 0xd4000 ≤ leafDst lf := sp.dstLo
  have up : leafDst lf+72 ≤ 0x100000 := sp.dstHi
  have ne : l.val ≠ 3 := by omega
  have low : Trace.isTop (layer l) = false := decide_eq_false ne
  intro q hq
  refine (fr q ?_).trans (m q ?_)
  all_goals
    simp [Trace.frame,Trace.slab,low,genRange,chRng,SFit.treeFrame,ne,Starts.frame,layer] at hq ⊢
    omega

theorem win_keep (hl : lf < htN l) {i : Nat} (hi : i < 26)
    (fr : MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t)
    (a : WinAt s l i tree win) : WinAt t l i tree win := by
  have space := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
  have up : leafDst lf + 72 ≤ 0x100000 := space.dstHi
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  have lim : SFit.activeBase (l.val+1) ≤ 0x3acf0 := (SFit.active_room l l.isLt).2.2
  have keep (d : Nat) (hd : 0xb80000 ≤ d ∧ d < 0xeda000) : cell t d = cell s d := by
    apply fr
    rw [show (w d).toNat = d from bv_ofNat_toNat_of_lt (by omega)]
    simp [Trace.frame,Trace.slab,low,genRange,chRng,layer]; omega
  have room (k : Nat) (hk : k ≤ 22) :
      cell t (recordAt l i+8*k) = cell s (recordAt l i+8*k) := by
    apply keep
    unfold recordAt base SFit.retry; omega
  refine ⟨a.bound,(room 0 (by decide)).trans a.key,?_,a.size,fun c hc =>
    ⟨(a.digit c hc).1,(room (1+c) ?_).trans (a.digit c hc).2⟩⟩
  · refine Release.pair (a := heap l i) (b := heap l i) (s := s) (by omega) ?_ a.pair
    intro k hk
    have max : Release.words l ≤ (if l.val = 1 then 8192 else 4096) := by fin_cases l <;> decide
    apply keep
    unfold heap base SFit.retry
    split_ifs at max ⊢ <;> omega
  · have max : htL (l.val+1) ≤ 22 := by fin_cases l <;> decide
    omega

theorem cached_run (headAt : CodeAt p.image 0x4978 headSub)
    (frontAt : CodeAt p.image 0x49c8 stageFront) (shared : CodeAt p.image 0x4d74 helpers)
    (place : pc = entryPC l) (fit : p.Fits) (hc : CodeAt p.image pc (stageEntry l))
    (hp : s.pc = Starts.pc (layer l)) (h30 : s.getReg .x30 = pc) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : PrefixAt s j cache)
    (hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) = some win) (up : Node) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache) (SFit.hit l)
      fun t y c => Hit pc s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have link := p.link fit
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_,tree_lt⟩ tr h30
    (by rw [place]; fin_cases l <;> decide) (by rw [place]; fin_cases l <;> decide)
  let lf := gd.pos.leafAt l
  have hl := leaf_lt gd.pos l
  have cost := cost_bound l lf
  simp only [signTreeS,hit]
  refine SimRun.conseq (SimRun.bind_flat (m₂ := 180+2+(73+((savedCost l lf).steps+1)))
    (Q := fun t y c => Hit pc s t l (htTree l gd.pos.nat) lf win cache y c) lower ?_)
    cost.1 (fun _ _ _ a _ => a)
  rintro t co c ⟨pos,stack,fr,inputs,mat,cy,bl,ca,room⟩ _
  have dig := digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
  obtain ⟨v,k,z,hk,hz,tv,sp,v3,v24,m,key,leaf,res⟩ := lookup_run headAt frontAt place hc
    pos dig (a.keep (protect fr))
  rw [hit,Result] at res
  obtain ⟨pv,i,hi,idx,winAt⟩ := res
  have actAt : CodeAt p.image 0x49e4 active := CodeAt.sub frontAt 7 2 (by decide)
  have retAt : CodeAt p.image 0x49ec [0x02c18067#32] := CodeAt.sub frontAt 9 1 (by decide)
  have start : Input l lf co v := by
    intro r hr
    simp only [NodeAt,m]
    exact mat lf hl r hr
  have ro := table_keep_high (loaded (p.data_at fit inputs.1).2.1 (layer l)) (t := v)
    (fun q _ => m q)
  have hx24 : (v.getReg .x24 >>> 12) &&& 3#64 = w l.val := by
    rw [v24]; fin_cases l <;> rfl
  have run := active_run shared link.lower.folds actAt pv key leaf hx24 hl start ro
  refine (SimRun.then_steps_var (M := 1)
    (Q := fun b y c2 => Hit pc s b l (htTree l gd.pos.nat) lf win cache y (c.add c2))
    (simMapBind (SimRun.steps_then tv run) _) ?_).conseq ?_ (fun _ _ _ a _ => a)
  · rintro b y _ ⟨val,⟨k',⟨last,sb,b3,ib,mem,recAt,_,_,charge,calls,blocks⟩,_,rfl⟩,rfl⟩ _
    have b3' : b.getReg .x3 = pc+8 := b3.trans v3
    have fetchRet : fetch p.image b = some (.base (.JALR .x0 .x3 44#12)) :=
      (CodeAt.fetch_at retAt 0 0x02c18067#32 rfl b (by simpa using last)).trans rfl
    have dstPC : (b.getReg .x3 + signExtend12 44#12) &&& ~~~1#64 = pc+52 := by
      rw [b3',place]; fin_cases l <;> rfl
    have stepRet : Steps p.image b 1 1 (b.setPC (pc+52)) := by
      refine Steps.step fetchRet ?_ (Steps.refl _)
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg]
      exact congrArg b.setPC dstPC
    have old : MemEqOutside Starts.frame s v := fun q hq => (m q).trans (fr q hq)
    have found : WinAt v l i (htTree l gd.pos.nat) win := by
      refine ⟨winAt.bound,(m _).trans winAt.key,?_,winAt.size,fun r hr =>
        ⟨(winAt.digit r hr).1,(m _).trans (winAt.digit r hr).2⟩⟩
      exact Release.pair (a := heap l i) (b := heap l i) (s := t) (by omega)
        (fun _ _ => m _) winAt.pair
    refine ⟨1,1,_,le_rfl,stepRet,rfl,⟨sb.trans (sp.trans stack),?_,
      frame_keep hl old mem⟩,⟨i,hi,ib.trans idx,win_keep hl hi mem found⟩,
      ⟨_,rfl,⟨recAt.len,recAt.size,recAt.point⟩⟩,?_,?_⟩
    · have bound := room lf true
      change c.cycles + ((savedCost l lf).cycles + 1 + 600 + 0) ≤ SFit.hit l at bound
      dsimp only [lf] at bound
      simp only [ExecCost.add,if_true]
      omega
    · simp only [ExecCost.add,ca,calls,Nat.zero_add,Nat.add_zero,lf]
    · dsimp only [lf] at cost
      simp only [ExecCost.add,ca,bl,calls,blocks,Nat.zero_add,Nat.add_zero,cost.2]
  · dsimp only [lf]; omega

theorem miss_run (headAt : CodeAt p.image 0x4978 headSub)
    (frontAt : CodeAt p.image 0x49c8 stageFront)
    (place : pc = entryPC l) (fit : p.Fits) (hc : CodeAt p.image pc (stageEntry l))
    (hp : s.pc = Starts.pc (layer l)) (h30 : s.getReg .x30 = pc) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (coefsM (skSeedOf sk) l (htTree l gd.pos.nat))
      (Starts.steps (layer l)+181) fun t cs c =>
        t.pc = 0x49f0 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = pc+8 ∧
        t.getReg .x24 = w l.val <<< 12 ∧
        t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
        MemEqOutside Starts.frame s t ∧ Matrix (layer l) cs t ∧
        c.cycles ≤ Starts.cycles (layer l)+259 ∧ c.calls = TreeField.prfCalls (layer l) ∧
        c.blocks = c.calls := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_,tree_lt⟩ tr h30
    (by rw [place]; fin_cases l <;> decide) (by rw [place]; fin_cases l <;> decide)
  refine lower.then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,_,mat,cy,bl,ca,_⟩ _
  have dig := digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
  obtain ⟨v,k,z,hk,hz,tv,sp,v3,v24,m,key,leaf,res⟩ := lookup_run headAt frontAt place hc
    pos dig (a.keep (protect fr))
  rw [empty,Result] at res
  refine ⟨_,_,_,?_,tv,res,sp.trans stack,v3,v24,key,leaf,
    fun q hq => (m q).trans (fr q hq),?_,?_,?_,?_⟩
  · omega
  · intro i hi r hr
    simp only [NodeAt,m]
    exact mat i hi r hr
  all_goals simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Winner

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S54 (seedOf lineG)
open Ntt.Pass (w)
open Starts (Parts)
open StrideRun
open Retry
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {im : Image} {p : Parts} {pc : Word} {s t u : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {cache : PrefixCache} {gd : GoodDigest}

def save : List (BitVec 32) := [0x0e0b3e03, 0x0001a1b7, 0x0081b023, 0x0091b423, 0x0121b823, 0x0131bc23, 0x0341b023, 0x0351b423, 0x03c1b823]
def skip : List (BitVec 32) := [0x1140006f]
def key0 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x00018eb7, 0x060e8f13, 0x200e8e93]
def go0 : List (BitVec 32) := [0x04c0006f]
def key1 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x009e5e13, 0x00018eb7, 0x058e8f13, 0x100e8e93]
def go1 : List (BitVec 32) := [0x0300006f]
def key2 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x013e5e13, 0x00010eb7, 0x040e8e93]
def go2 : List (BitVec 32) := [0x0340006f]
def key3 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x01ce5e13, 0x00010eb7]
def go3 : List (BitVec 32) := [0x0200006f]
def push : List (BitVec 32) := [0x000f3f83, 0x003f9313, 0x01d30333, 0x01c33023, 0x001f8f93, 0x01ff3023]
def joinPush : List (BitVec 32) := [0x0240006f]
def set : List (BitVec 32) := [0x006e5313, 0x00331313, 0x01d30333, 0x00033383, 0x00100f13, 0x01cf1f33, 0x01e3e3b3, 0x00733023]
def prepH7 : List (BitVec 32) := [0x00775713#32, 0x00afb023#32, 0xc9cff06f#32]
def restorePre : List (BitVec 32) := [0x0001a1b7, 0x0001b403, 0x0081b483, 0x0101b903, 0x0181b983, 0x0201ba03, 0x0281ba83, 0x00001b37, 0x00010bb7, 0x040b8c13, 0x00018cb7, 0x100c8c93, 0x00019d37, 0x00fa0137, 0x03000513#32, 0x018b0593#32, 0x05000613#32]
def restoreJal : List (BitVec 32) := [0xc95fc0ef#32]
def restoreMid : List (BitVec 32) := [0x020b3c23#32, 0x0100006f#32]
def restore : List (BitVec 32) := restorePre ++ restoreJal ++ restoreMid ++ prepH7
def reject : List (BitVec 32) := [0x001a8a93, 0xfe6a8313, 0xb8031ce3]
def endFail := Release.fail

def code := save ++ skip ++ key0 ++ go0 ++ key1 ++ go1 ++ key2 ++ go2 ++ key3 ++ go3 ++
  push ++ joinPush ++ set ++ restore ++ reject ++ endFail

structure At (im : Image) (pc : Word) : Prop where
  saveAt : CodeAt im (pc+832) save
  skipAt : CodeAt im (pc+868) skip
  key0At : CodeAt im (pc+872) key0
  go0At : CodeAt im (pc+892) go0
  key1At : CodeAt im (pc+896) key1
  go1At : CodeAt im (pc+920) go1
  key2At : CodeAt im (pc+924) key2
  go2At : CodeAt im (pc+944) go2
  key3At : CodeAt im (pc+948) key3
  go3At : CodeAt im (pc+964) go3
  pushAt : CodeAt im (pc+968) push
  joinPushAt : CodeAt im (pc+992) joinPush
  setAt : CodeAt im (pc+996) set
  restoreAt : CodeAt im (pc+1028) restore
  rejectAt : CodeAt im (pc+1120) reject
  endFailAt : CodeAt im (pc+1132) endFail

theorem placed (a : CodeAt im (pc+832) code) : At im pc := by
  constructor
  · have h := CodeAt.sub a 0 9 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 9 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 10 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 15 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 16 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 22 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 23 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 28 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 29 4 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 33 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 34 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 40 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 41 8 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 49 23 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 72 3 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 75 3 (by decide)
    rw [BitVec.add_assoc] at h; exact h
shrincs_block saveBlock := symRun {} save 0x1000#64 9
shrincs_block key0Block := symRun {} key0 0x1000#64 5
shrincs_block key1Block := symRun {} key1 0x1000#64 6
shrincs_block key2Block := symRun {} key2 0x1000#64 5
shrincs_block key3Block := symRun {} key3 0x1000#64 4
shrincs_block pushBlock := symRun {} push 0x1000#64 6
shrincs_block setBlock := symRun {} set 0x1000#64 8
shrincs_block restorePreBlock := symRun { noAlias := true } restorePre 0x1000#64 17
shrincs_block restoreMidBlock := symRun { noAlias := true } restoreMid 0x1000#64 2
shrincs_block rejectBlock := symRun {} reject 0x1000#64 3

structure Spill (s : MachineState) (x : BitVec 256) (fuel i j : Nat) (pos : HTPos) : Prop where
  salt : value (cell s 0x1a000) (cell s 0x1a008) = (lineG (seedOf x) i).val
  step : value (cell s 0x1a010) (cell s 0x1a018) = (seedOf x).2.val.val
  remaining : cell s 0x1a020 = w fuel
  rejected : cell s 0x1a028 = w j
  key : cell s 0x1a030 = w pos.nat

variable {pos : HTPos}

theorem save_run (hc : At im pc) (hp : s.pc = pc+832)
    (a : Live p s sk msg top x fuel i j cache) (d : DigMem s gd) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = pc+1144 ∧ Spill t x fuel i j gd.pos ∧
      MemEqOutside [(0x1a000,0x1a038)] s t ∧ t.getReg .x2 = s.getReg .x2 := by
  let v := saveBlock.res.st.toState s (saveBlock.res.pc.eval s + (pc+832-0x1000#64))
  have run : Steps im s 9 9 v := symRun_reloc saveBlock rfl hc.saveAt s hp (by
    simp only [Result.obligs,saveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.base]
    decide)
  have last : v.pc = pc+868 := bv_reloc_off pc 832 4132 868 rfl
  have jump := Sr.UO.Retry.jump hc.skipAt 276 rfl last
  have key : s.getMem (s.getReg .x22 + 224#64) = w gd.pos.nat := by rw [a.base]; exact d.pos
  refine ⟨_,run.trans jump,BitVec.add_assoc pc 868 276,⟨a.salt.1,a.salt.2,a.remaining,a.rejected,key⟩,?_,rfl⟩
  change MemEqOutside _ s v
  exact SymState.memEqOutside _ _ fun kv hkv q hq => by
    have out := hq _ (List.mem_singleton.2 rfl)
    simp only [saveBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out

theorem bit_run (hc : At im pc) (hp : s.pc = pc+996) {k a : Nat} (hk : k < 2^18)
    (ha : a = 0x10000 ∨ a = 0x10040) (key : s.getReg .x28 = w k) (addr : s.getReg .x29 = w a) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+1028 ∧
      cell t (a+8*(k/64)) = cell s (a+8*(k/64)) ||| (1#64 <<< (k%64)) ∧
      ∀ q : Word, q ≠ w (a+8*(k/64)) → t.getMem q = s.getMem q := by
  have eq : ((s.getReg .x28 >>> 6) <<< 3) + s.getReg .x29 = w (a+8*(k/64)) := by
    rw [key,addr]; exact Gate.bitA k a (by omega)
  have count : (s.getReg .x28).toNat % 64 = k%64 := by rw [key,w,bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨_,symRun_reloc setBlock rfl hc.setAt s hp ?_,bv_reloc_off pc 996 4128 1028 rfl,?_,?_⟩
  · simp only [Result.obligs,setBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [cell,SymState.toState_getMem,setBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,count]; simp only [w, ↓reduceIte]
  · intro q nq
    simp only [SymState.toState_getMem,setBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq]
    rw [if_neg nq]

theorem push_run (hc : At im pc) (hp : s.pc = pc+968) {n a b : Nat} (hn : n < 26)
    (ha : a = 0x18100 ∨ a = 0x18200) (hb : b = 0x18058 ∨ b = 0x18060)
    (addr : s.getReg .x29 = w a) (len : s.getReg .x30 = w b) (cnt : cell s b = w n) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+1028 ∧ cell t b = w (n+1) ∧
      cell t (a+8*n) = s.getReg .x28 ∧
      ∀ q : Word, q ≠ w (a+8*n) → q ≠ w b → t.getMem q = s.getMem q := by
  have get : s.getMem (s.getReg .x30) = w n := by rw [len]; exact cnt
  have eq : (s.getMem (s.getReg .x30) <<< 3) + s.getReg .x29 = w (a+8*n) := by
    rw [get,addr,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,w]
    congr 1; omega
  have ne : w b ≠ w (a+8*n) := by
    rw [Ne,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  let v := pushBlock.res.st.toState s (pushBlock.res.pc.eval s + (pc+968-0x1000#64))
  have run : Steps im s 6 6 v := symRun_reloc pushBlock rfl hc.pushAt s hp (by
    simp only [Result.obligs,pushBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    constructor <;> exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
  have last : v.pc = pc+992 := bv_reloc_off pc 968 4120 992 rfl
  have jump := Sr.UO.Retry.jump hc.joinPushAt 36 rfl last
  refine ⟨_,run.trans jump,BitVec.add_assoc pc 992 36,?_,?_,?_⟩
  · change cell v b = _
    simp only [v,cell,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    rw [get,len,if_pos (show BitVec.ofNat 64 b = w b from rfl)]
    exact bv_ofNat_add n 1
  · change cell v (a+8*n) = _
    simp only [v,cell,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    rw [if_neg (Ne.symm ne),if_pos (show BitVec.ofNat 64 (a+8*n) = w (a+8*n) from rfl)]
  · intro q na nb
    change v.getMem q = _
    simp only [v,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    rw [if_neg nb,if_neg na]

theorem distinct {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (ne : a ≠ b) : w a ≠ w b := by
  rw [Ne,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt ha,bv_ofNat_toNat_of_lt hb]
  exact ne

theorem bit_set {a k : Nat} (ha : a ≤ 0x10040) (hk : k < 2^18)
    (write : cell t (a+8*(k/64)) = cell s (a+8*(k/64)) ||| (1#64 <<< (k%64)))
    (fr : ∀ q : Word, q ≠ w (a+8*(k/64)) → t.getMem q = s.getMem q) (l : Nat) (hl : l < 2^18) :
    bit t a l = (l == k || bit s a l) := by
  unfold bit
  by_cases same : l/64 = k/64
  · rw [same,write,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.or_comm]
    by_cases h : l = k
    · subst l; simp [Nat.mod_lt k (by decide : 0 < 64)]
    have e : l%64 < k%64 ∨ l%64-k%64 ≠ 0 := by omega
    rcases e with e|e <;> simp [e,h]
  · have ne := distinct (a := a+8*(l/64)) (b := a+8*(k/64)) (by omega) (by omega) (by omega)
    rw [show cell t (a+8*(l/64)) = cell s (a+8*(l/64)) from fr _ ne,
      beq_eq_false_iff_ne.mpr (by omega : l ≠ k),Bool.false_or]

theorem win_keep (hc : PrefixAt s j cache)
    (keep : ∀ a, 0x18040 ≤ a ∧ a < 0x18058 ∨ 0xb80000 ≤ a ∧ a < 0xeda000 → cell t a = cell s a) :
    ∀ l < 3, (wins l cache.wins).length ≤ j ∧
      cell t (0x18040 + 8*l) = BitVec.ofNat 64 (wins l cache.wins).length ∧
      WinList t l (wins l cache.wins) := by
  intro l hl
  obtain ⟨len,num,data⟩ := hc.win _ hl
  exact ⟨len,(keep _ (by left; omega)).trans num,
    WinList.keep_heap (fun a h => keep a (.inr h)) hl (len.trans hc.count) data⟩

theorem bad_keep {a : Nat} {xs : List Nat} (h : BadList s a xs)
    (keep : ∀ k < xs.length, cell t (a+8*k) = cell s (a+8*k)) : BadList t a xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at keep
    exact ⟨h.1,(keep _ (by omega)).trans h.2.1,ih h.2.2 (fun k hk => keep k (by omega))⟩

structure Pending (s : MachineState) (j : Nat) (cache : PrefixCache) : Prop where
  prefixAt : PrefixAt s (j+1) cache
  one : cache.bad1.length ≤ j
  zero : cache.bad0.length ≤ j

theorem Pending.start (h : PrefixAt s j cache) (cap : j ≤ REJ_CAP) : Pending s j cache :=
  ⟨⟨by omega,h.b3,h.b2,⟨by have := h.b1.1; omega,h.b1.2⟩,
    ⟨by have := h.b0.1; omega,h.b0.2⟩,fun l hl =>
      ⟨(h.win l hl).1.trans (by omega),(h.win l hl).2⟩⟩,h.b1.1,h.b0.1⟩

def Change (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 0x10000 ∨ 0x19000 ≤ q.toNat → t.getMem q = s.getMem q

theorem apply_bit (hc : At im pc) (hp : s.pc = pc+996) (h : PrefixAt s (j+1) cache)
    {l : Nat} (layer : l = 2 ∨ l = 3)
    (key : s.getReg .x28 = w (if l = 2 then 512*pos.lf3.val+pos.lf2.val else pos.lf3.val))
    (addr : s.getReg .x29 = w (if l = 2 then 0x10040 else 0x10000)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+1028 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos l) := by
  have b : pos.lf2.val < 512 := pos.lf2.isLt
  have a : pos.lf3.val < 412 := pos.lf3.isLt
  let k := if l = 2 then 512*pos.lf3.val+pos.lf2.val else pos.lf3.val
  let base := if l = 2 then 0x10040 else 0x10000
  have hk : k < 2^18 := by unfold k; split <;> omega
  have hb : base = 0x10000 ∨ base = 0x10040 := by unfold base; split <;> simp
  obtain ⟨t,run,last,write,fr⟩ := bit_run hc hp hk hb key addr
  have range : 0x10000 ≤ base+8*(k/64) ∧ base+8*(k/64) < 0x18040 := by
    unfold base k; split <;> omega
  have keep (d : Nat) (hd : 0x18040 ≤ d ∧ d < 0xeda000) : cell t d = cell s d :=
    fr _ (distinct (by omega) (by omega) (by omega))
  have cap : j+1 ≤ 26 := h.count
  have h1 := h.b1.1
  have h0 := h.b0.1
  have one := bad_keep (t := t) h.b1.2.2 (fun _ _ => keep _ (by omega))
  have zero := bad_keep (t := t) h.b0.2.2 (fun _ _ => keep _ (by omega))
  have win := win_keep (t := t) h (fun _ _ => keep _ (by omega))
  have bits := bit_set (by omega) hk write fr
  refine ⟨_,run,last,fun q hq => fr q ?_,?_⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  rcases layer with rfl|rfl <;>
    refine ⟨h.count,?_,?_,⟨h1,(keep _ (by decide)).trans h.b1.2.1,one⟩,
      ⟨h0,(keep _ (by decide)).trans h.b0.2.1,zero⟩,win⟩
  · intro z hz
    refine Eq.trans (congrArg (fun v : Word => v.getLsbD (z%64)) (fr _ (distinct (a := 0x10000+8*(z/64)) (by omega) (by omega) ?_))) (h.b3 z hz)
    change 0x10000+8*(z/64) ≠ 0x10040+8*((512*pos.lf3.val+pos.lf2.val)/64)
    omega
  · intro z hz
    refine (bits z hz).trans ?_
    change (_ || bit s 0x10040 z) =
      ((pos.lf3.val,pos.lf2.val)::cache.bad2).contains (z/512,z%512)
    rw [h.b2 z hz,List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,Prod.mk.injEq]
    change z = 512*pos.lf3.val+pos.lf2.val ↔ _
    omega
  · intro z hz
    refine (bits z (by omega)).trans ?_
    change (_ || bit s 0x10000 z) = (pos.lf3.val::cache.bad3).contains z
    rw [h.b3 z hz,List.contains_cons]
    rfl
  · intro z hz
    refine Eq.trans (congrArg (fun v : Word => v.getLsbD (z%64)) (fr _ (distinct (a := 0x10040+8*(z/64)) (by omega) (by omega) ?_))) (h.b2 z hz)
    change 0x10040+8*(z/64) ≠ 0x10000+8*(pos.lf3.val/64)
    omega

theorem push0 (hc : At im pc) (hp : s.pc = pc+968) (h : Pending s j cache)
    (key : s.getReg .x28 = w (pos.nat))
    (addr : s.getReg .x29 = w (0x18200))
    (len : s.getReg .x30 = w (0x18060)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+1028 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos 0) := by
  have cap : j+1 ≤ 26 := h.prefixAt.count
  have h0 := h.zero
  have h1 := h.one
  have bound := Short.pos_lt pos
  obtain ⟨t,run,last,num,write,fr⟩ := push_run (n := cache.bad0.length)
    (a := 0x18200) (b := 0x18060) hc hp (by omega) (by decide) (by decide) addr len h.prefixAt.b0.2.1
  have keep (d : Nat) (lo : d < 2^64) (ne : d ≠ 0x18200+8*cache.bad0.length)
      (nz : d ≠ 0x18060) : cell t d = cell s d :=
    fr _ (distinct (b := 0x18200+8*cache.bad0.length) lo (by omega) ne) (distinct lo (by decide) nz)
  have one : BadList t 0x18100 cache.bad1 :=
    bad_keep h.prefixAt.b1.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have zero : BadList t 0x18200 cache.bad0 :=
    bad_keep h.prefixAt.b0.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have win := win_keep (t := t) h.prefixAt (fun d hd => keep d (by omega) (by omega) (by omega))
  refine ⟨_,run,last,fun q hq => fr q ?_ ?_,h.prefixAt.count,?_,?_,
    ⟨Nat.le_succ_of_le h1,(keep 0x18058 (by decide) (by omega) (by decide)).trans h.prefixAt.b1.2.1,one⟩,
    ⟨Nat.succ_le_succ h0,num,bound,write.trans key,zero⟩,win⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · rintro rfl; change 0x18060 < 0x10000 ∨ 0x19000 ≤ 0x18060 at hq; omega
  · intro z hz; rw [bit,keep (0x10000+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b3 _ hz
  · intro z hz; rw [bit,keep (0x10040+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b2 _ hz

theorem push1 (hc : At im pc) (hp : s.pc = pc+968) (h : Pending s j cache)
    (key : s.getReg .x28 = w (htTree 0 pos.nat))
    (addr : s.getReg .x29 = w (0x18100))
    (len : s.getReg .x30 = w (0x18058)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+1028 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos 1) := by
  have cap : j+1 ≤ 26 := h.prefixAt.count
  have h0 := h.zero
  have h1 := h.one
  have bound := Short.pos_lt pos
  obtain ⟨t,run,last,num,write,fr⟩ := push_run (n := cache.bad1.length)
    (a := 0x18100) (b := 0x18058) hc hp (by omega) (by decide) (by decide) addr len h.prefixAt.b1.2.1
  have keep (d : Nat) (lo : d < 2^64) (ne : d ≠ 0x18100+8*cache.bad1.length)
      (nz : d ≠ 0x18058) : cell t d = cell s d :=
    fr _ (distinct (b := 0x18100+8*cache.bad1.length) lo (by omega) ne) (distinct lo (by decide) nz)
  have one : BadList t 0x18100 cache.bad1 :=
    bad_keep h.prefixAt.b1.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have zero : BadList t 0x18200 cache.bad0 :=
    bad_keep h.prefixAt.b0.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have win := win_keep (t := t) h.prefixAt (fun d hd => keep d (by omega) (by omega) (by omega))
  have ht : htTree 0 pos.nat < 2^64 := lt_of_le_of_lt (Nat.div_le_self pos.nat 512) bound
  refine ⟨_,run,last,fun q hq => fr q ?_ ?_,h.prefixAt.count,?_,?_,
    ⟨Nat.succ_le_succ h1,num,ht,write.trans key,one⟩,
    ⟨Nat.le_succ_of_le h0,(keep 0x18060 (by decide) (by omega) (by decide)).trans h.prefixAt.b0.2.1,zero⟩,win⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · rintro rfl; change 0x18058 < 0x10000 ∨ 0x19000 ≤ 0x18058 at hq; omega
  · intro z hz; rw [bit,keep (0x10000+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b3 _ hz
  · intro z hz; rw [bit,keep (0x10040+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b2 _ hz

def exitPC (pc : Word) (l : Nat) : Word :=
  pc + match l with | 0 => 872 | 1 => 896 | 2 => 924 | _ => 948

theorem mark_run (hc : At im pc) {l : Nat} (hl : l < 4) (hp : s.pc = exitPC pc l)
    (h : Pending s j cache) (key : cell s 0x1a030 = w pos.nat) :
    ∃ t k, k ≤ 14 ∧ Steps im s k k t ∧ t.pc = pc+1028 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos l) := by
  have bound := Short.pos_lt pos
  have b0 : pos.lf0.val < 512 := pos.lf0.isLt
  have b1 : pos.lf1.val < 992 := pos.lf1.isLt
  have b2 : pos.lf2.val < 512 := pos.lf2.isLt
  have q2 : pos.nat / 2^19 = 512*pos.lf3.val + pos.lf2.val := by unfold HTPos.nat; omega
  have q3 : pos.nat / 2^28 = pos.lf3.val := by unfold HTPos.nat; omega
  interval_cases l
  · let v := key0Block.res.st.toState s (key0Block.res.pc.eval s + (pc+872-0x1000#64))
    have step : Steps im s 5 5 v := symRun_reloc key0Block rfl hc.key0At s hp (by
      simp only [Result.obligs,key0Block.res,Oblig.all])
    have next : v.pc = pc+892 := bv_reloc_off pc 872 4116 892 rfl
    have jump := Sr.UO.Retry.jump hc.go0At 76 rfl next
    have eq : cell s 0x1a030 >>> 0 = w (pos.nat) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound]
      simp
    obtain ⟨t,run,last,fr,out⟩ := push0 hc (s := v.setPC (pc+892+signExtend21 76))
      (BitVec.add_assoc pc 892 76) (pos := pos)
      ⟨same_bans (s := s) (fun _ => rfl) h.prefixAt,h.one,h.zero⟩ eq rfl rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key1Block.res.st.toState s (key1Block.res.pc.eval s + (pc+896-0x1000#64))
    have step : Steps im s 6 6 v := symRun_reloc key1Block rfl hc.key1At s hp (by
      simp only [Result.obligs,key1Block.res,Oblig.all])
    have next : v.pc = pc+920 := bv_reloc_off pc 896 4120 920 rfl
    have jump := Sr.UO.Retry.jump hc.go1At 48 rfl next
    have eq : cell s 0x1a030 >>> 9 = w (htTree 0 pos.nat) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound]
      rfl
    obtain ⟨t,run,last,fr,out⟩ := push1 hc (s := v.setPC (pc+920+signExtend21 48))
      (BitVec.add_assoc pc 920 48) (pos := pos)
      ⟨same_bans (s := s) (fun _ => rfl) h.prefixAt,h.one,h.zero⟩ eq rfl rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key2Block.res.st.toState s (key2Block.res.pc.eval s + (pc+924-0x1000#64))
    have step : Steps im s 5 5 v := symRun_reloc key2Block rfl hc.key2At s hp (by
      simp only [Result.obligs,key2Block.res,Oblig.all])
    have next : v.pc = pc+944 := bv_reloc_off pc 924 4116 944 rfl
    have jump := Sr.UO.Retry.jump hc.go2At 52 rfl next
    have eq : cell s 0x1a030 >>> 19 = w (512*pos.lf3.val+pos.lf2.val) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound,q2]
    obtain ⟨t,run,last,fr,out⟩ := apply_bit hc (s := v.setPC (pc+944+signExtend21 52))
      (BitVec.add_assoc pc 944 52) (pos := pos) (l := 2)
      (same_bans (s := s) (fun _ => rfl) h.prefixAt) (by decide) eq rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key3Block.res.st.toState s (key3Block.res.pc.eval s + (pc+948-0x1000#64))
    have step : Steps im s 4 4 v := symRun_reloc key3Block rfl hc.key3At s hp (by
      simp only [Result.obligs,key3Block.res,Oblig.all])
    have next : v.pc = pc+964 := bv_reloc_off pc 948 4112 964 rfl
    have jump := Sr.UO.Retry.jump hc.go3At 32 rfl next
    have eq : cell s 0x1a030 >>> 28 = w (pos.lf3.val) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound,q3]
    obtain ⟨t,run,last,fr,out⟩ := apply_bit hc (s := v.setPC (pc+964+signExtend21 32))
      (BitVec.add_assoc pc 964 32) (pos := pos) (l := 3)
      (same_bans (s := s) (fun _ => rfl) h.prefixAt) (by decide) eq rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩

structure Saved (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (pos : HTPos) : Prop where
  spill : Spill s x fuel i j pos
  inp : p.Inputs s sk msg
  heap : PairAt s 0x20000 (htShape 3) top.pair
  saves : Fold91.Trace.TopLoop.CacheAt s top.cache
  carries : ∀ lf < 412, s.getMem (w (0x19000+8*lf)) = w (target top lf)

def Preserve (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 80 ∨ (0x19000 ≤ q.toNat ∧ q.toNat < 0x19ce0) ∨
    (0x1a000 ≤ q.toNat ∧ q.toNat < 0x1a038) ∨ (0x20000 ≤ q.toNat ∧ q.toNat < 0x28000) ∨
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x6fe5d0) ∨ 0xfa0000 ≤ q.toNat → t.getMem q = s.getMem q

theorem Saved.keep (fit : p.Fits) (a : Saved p s sk msg top x fuel i j pos)
    (mem : Preserve s t) : Saved p t sk msg top x fuel i j pos := by
  refine ⟨⟨?_,?_,(mem _ (by decide)).trans a.spill.remaining,
    (mem _ (by decide)).trans a.spill.rejected,(mem _ (by decide)).trans a.spill.key⟩,
    Release.inputs fit a.inp (fun q hq => mem q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo hi => mem q (by change q.toNat < 0x6fe5d0 at hi; omega)),fun l hl => (mem _ ?_).trans (a.carries l hl)⟩
  · unfold cell
    rw [mem _ (by decide),mem _ (by decide)]; exact a.spill.salt
  · unfold cell
    rw [mem _ (by decide),mem _ (by decide)]; exact a.spill.step
  · intro k hk
    change k < 4096 at hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem begin_run (fit : p.Fits) (hc : At p.image pc) (hp : s.pc = pc+832)
    (a : Live p s sk msg top x fuel i j cache) (d : DigMem s gd) :
    ∃ t, Steps p.image s 10 10 t ∧ t.pc = pc+1144 ∧ Saved p t sk msg top x fuel i j gd.pos ∧
      PrefixAt t j cache ∧ DigMem t gd ∧ t.getReg .x2 = 0xfa0000 := by
  obtain ⟨t,run,last,sp,fr,stack⟩ := save_run hc hp a d
  have keep (q : Word) (hq : q.toNat < 0x1a000 ∨ 0x1a038 ≤ q.toNat) := fr q (by simpa)
  refine ⟨_,run,last,⟨sp,Release.inputs fit a.inp (fun q hq => keep q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo _ => keep q (by omega)),fun l hl => (keep _ ?_).trans (a.carries l hl)⟩,
    a.bans.keep ?_,Winner.digest_keep d (fun q _ hi => keep q (by omega)),stack.trans a.stack⟩
  · intro k hk
    change k < 4096 at hk
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro k hk
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem reject_run (hc : At im pc) (hp : s.pc = pc+1120) (cap : j ≤ REJ_CAP)
    (x21 : s.getReg .x21 = w j) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if j+1 > REJ_CAP then pc+1132 else pc) ∧
      t.getReg .x21 = w (j+1) ∧ RegsPreserved [.x6,.x21] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x21 + 1#64 = w (j+1) := by rw [x21]; exact bv_ofNat_add _ 1
  have eq : s.getReg .x21 + 1#64 + 18446744073709551590#64 = 0#64 ↔ j+1 > REJ_CAP := by
    change j ≤ 25 at cap
    rw [inc,← BitVec.toNat_inj,BitVec.toNat_add,w,bv_ofNat_toNat_of_lt (by omega)]
    change (j+1+18446744073709551590) % 2^64 = 0 ↔ j+1 > 25
    omega
  refine ⟨_,symRun_reloc rejectBlock rfl hc.rejectAt s hp trivial,?_,inc,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,rejectBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  rw [BitVec.add_assoc] at eq
  change s.getReg .x21 + 18446744073709551591#64 = 0#64 ↔ _ at eq
  simp only [eq]
  split
  · exact bv_reloc_off pc 1120 4108 1132 rfl
  · exact (bv_reloc_off pc 1120 2976 0 rfl).trans (BitVec.add_zero _)

theorem restore_run (fit : p.Fits) (hc : At p.image pc) (place : pc = 0x4334#64) (hp : s.pc = pc+1028)
    (cap : j ≤ REJ_CAP) (a : Saved p s sk msg top x fuel i j pos)
    (h : PrefixAt s (j+1) cache) :
    ∃ t k, k ≤ 46 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j+1) cache := by
  have hPre : CodeAt p.image (pc+1028) restorePre :=
    (Fold91.split_code (a := restorePre) (b := restoreJal ++ restoreMid ++ prepH7) hc.restoreAt).1
  have hJal : CodeAt p.image (pc+1096) restoreJal := by
    have r := CodeAt.sub hc.restoreAt 17 1 (by decide); rw [BitVec.add_assoc] at r; exact r
  have hMid : CodeAt p.image (pc+1100) restoreMid := by
    have r := CodeAt.sub hc.restoreAt 18 2 (by decide); rw [BitVec.add_assoc] at r; exact r
  obtain ⟨hmc, hmr⟩ := Fold91.split_code (a := DpBoot.routeCopyCode) (b := [0x00008067#32]) p.memcpySub_at
  change CodeAt p.image 0x1424 [0x00008067#32] at hmr
  let v1 := restorePreBlock.res.st.toState s (restorePreBlock.res.pc.eval s + (pc+1028-0x1000#64))
  have s1 : Steps p.image s 17 17 v1 := symRun_reloc restorePreBlock rfl hPre s hp (by
    simp only [Result.obligs,restorePreBlock.res,Oblig.all])
  have v1pc : v1.pc = pc+1096 := bv_reloc_off pc 1028 4164 1096 rfl
  have hfJal : fetch p.image v1 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-0x336c)))) :=
    (CodeAt.fetch_at hJal 0 0xc95fc0ef#32 rfl v1 (v1pc.trans (BitVec.add_zero _).symm)).trans rfl
  let v1' := (v1.setReg .x1 (pc+1100)).setPC 0x1410#64
  have sJal : Steps p.image v1 1 1 v1' := by
    have hstep := Steps.of_jal_ra hfJal
    have hv1pc : v1.pc = 0x4334#64 + 1096 := by rw [v1pc, place]
    have hv1 : v1.pc + 4#64 = pc + 1100 := by rw [place, hv1pc]; decide
    have hv2 : v1.pc + signExtend21 (BitVec.ofInt 21 (-0x336c)) = 0x1410#64 := by rw [hv1pc]; decide
    rw [hv1, hv2] at hstep
    exact hstep
  have hr1 : RegsPreserved [.x1] v1 v1' := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (fun e => hr (by simp [e]))))
  obtain ⟨v2, sCp, v2pc, v2r, v2m, v2c⟩ := DpBoot.routeCopy_run (a := 48) (b := 0x1018) (n := 4)
    hmc rfl (by decide)
    ((hr1 .x10 (by decide)).trans rfl) ((hr1 .x11 (by decide)).trans rfl) ((hr1 .x12 (by decide)).trans rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have sRet := Steps.of_ret hmr 0 rfl v2 (v2pc.trans (by decide))
  rw [v2r .x1 (by decide), show v1'.getReg .x1 = pc+1100 from
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))] at sRet
  have hret_al : (pc+1100) &&& ~~~1#64 = pc+1100 := by rw [place]; decide
  rw [hret_al] at sRet
  let v2' := v2.setPC (pc+1100)
  let v := restoreMidBlock.res.st.toState v2' (restoreMidBlock.res.pc.eval v2' + (pc+1100-0x1000#64))
  have s3 : Steps p.image v2' 2 2 v := symRun_reloc restoreMidBlock rfl hMid v2' rfl (by
    simp only [Result.obligs,restoreMidBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show v2'.getReg .x22 = 0x1000#64 from (v2r .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans rfl)]
    decide)
  have run : Steps p.image s 41 41 v := Steps.of_eq (((s1.trans sJal).trans sCp).trans (sRet.trans s3)) (by omega) (by omega)
  have last : v.pc = pc+1120 := bv_reloc_off pc 1100 4116 1120 rfl
  have v2'_22 : v2'.getReg .x22 = 0x1000#64 := (v2r .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans rfl)
  have fr : MemEqOutside [(0x1018,0x1040)] s v := by
    intro q hq
    have hout := hq _ (List.mem_singleton.2 rfl)
    have hvm : v.getMem q = v2.getMem q := by
      simp only [v,SymState.toState_getMem,restoreMidBlock.res,memEval,Addr.eval,E.eval,
        v2'_22,show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl,
        if_neg (show q ≠ 0x1038#64 from fun e => by rw [e] at hout; simp at hout)]
      exact MachineState.getMem_setPC
    rw [hvm, v2m q (by intro r hr; rw [List.mem_singleton.1 hr]; omega)]
    exact (MachineState.getMem_setPC (s := v1.setReg .x1 (pc+1100))).trans rfl
  have suf : Suffix v msg := by
    refine ⟨?_, ?_⟩
    · intro l hl
      have hne : w (0x1018 + 8 * l) ≠ 0x1038#64 := by interval_cases l <;> decide
      have hm : v.getMem (w (0x1018 + 8 * l)) = v2.getMem (w (0x1018 + 8 * l)) := by
        simp only [v,SymState.toState_getMem,restoreMidBlock.res,memEval,Addr.eval,E.eval,
          show v2'.getReg .x22 = 0x1000#64 from (v2r .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans rfl),
          show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, hne, if_false]
        exact MachineState.getMem_setPC
      rw [hm]; exact (v2c l hl).trans (a.inp.2.2.1 l hl)
    · simp only [v,SymState.toState_getMem,restoreMidBlock.res,memEval,Addr.eval,E.eval,
        v2'_22, show (0x1000#64 : Word) + 56#64 = 0x1038#64 from rfl, if_true]; rfl
  have v_keep (r : Reg) (hr : r ∉ ([.x1,.x5,.x10,.x11,.x12] : List Reg)) : v.getReg r = v1.getReg r :=
    (show v.getReg r = v2'.getReg r by cases r <;> first | rfl).trans
      ((v2r r (by intro h; simp [DpBoot.routeCopyCl] at h; rcases h with rfl|rfl|rfl <;> simp at hr)).trans
        (hr1 r (by intro h; simp at h; subst h; simp at hr)))
  have v_x21 : v.getReg .x21 = w j := (v_keep .x21 (by decide)).trans a.spill.rejected
  have v_x20 : v.getReg .x20 = w fuel := (v_keep .x20 (by decide)).trans a.spill.remaining
  have v_x26 : v.getReg .x26 = 0x19000#64 := (v_keep .x26 (by decide)).trans rfl
  have v_x25 : v.getReg .x25 = 0x18100#64 := (v_keep .x25 (by decide)).trans rfl
  have v_x24 : v.getReg .x24 = 0x10040#64 := (v_keep .x24 (by decide)).trans rfl
  have v_x23 : v.getReg .x23 = 0x10000#64 := (v_keep .x23 (by decide)).trans rfl
  have v_x22 : v.getReg .x22 = 0x1000#64 := (v_keep .x22 (by decide)).trans rfl
  have v_x2 : v.getReg .x2 = 0xfa0000#64 := (v_keep .x2 (by decide)).trans rfl
  obtain ⟨t,re,pos',cnt,reg,mem⟩ := reject_run hc last cap v_x21
  split at pos'
  next b =>
    obtain ⟨u,vu,exit,service,status⟩ := Release.failure hc.endFailAt pos'
    refine ⟨_,_,le_rfl,(run.trans re).trans vu,?_⟩
    rw [if_pos b]
    exact ⟨exit,service,status,fun _ e => nomatch e⟩
  next b =>
    refine ⟨_,_,by decide,run.trans re,?_⟩
    rw [if_neg b]
    have keep (q : Word) (hq : q.toNat < 0x1018 ∨ 0x1040 ≤ q.toNat) :=
      (mem q).trans (fr q (by simpa))
    have stable := a.keep fit (t := t) fun q hq => keep q (by omega)
    have bans := h.keep (t := t) (fun d hd => keep _ (by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    refine ⟨pos',⟨stable.inp,stable.heap,stable.saves,bans,stable.carries,
      ⟨fun l hl => (mem _).trans (suf.1 l hl),(mem _).trans suf.2⟩,?_,
      (reg _ (by decide)).trans v_x2,(reg _ (by decide)).trans v_x20,cnt,
      (reg _ (by decide)).trans v_x22,(reg _ (by decide)).trans v_x23,(reg _ (by decide)).trans v_x24,
      (reg _ (by decide)).trans v_x25,(reg _ (by decide)).trans v_x26⟩⟩
    unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide),
      v_keep .x8 (by decide),v_keep .x9 (by decide),v_keep .x18 (by decide),v_keep .x19 (by decide)]
    exact ⟨a.spill.salt,a.spill.step⟩

theorem failure_run (fit : p.Fits) (hc : At p.image pc) (place : pc = 0x4334#64) {l : Nat}
    (hl : l < 4) (hp : s.pc = exitPC pc l) (cap : j ≤ REJ_CAP)
    (a : Saved p s sk msg top x fuel i j pos) (h : Pending s j cache) :
    ∃ t k, k ≤ 60 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j+1) (cache.mark pos l) := by
  obtain ⟨u,k0,hk0,r,pu,fr,bans⟩ := mark_run hc hl hp h a.spill.key
  obtain ⟨t,k,hk,re,out⟩ := restore_run fit hc place pu cap (a.keep fit (fun q hq => fr q (by omega))) bans
  exact ⟨_,_,by omega,r.trans re,out⟩

def Trees (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache} {s : MachineState} {gd : GoodDigest},
    CacheRange top.cache → i+(fuel+1) = M_FTS → j ≤ REJ_CAP → s.pc = pc+1144 →
    Saved p s sk msg top x (fuel+1) i j gd.pos → PrefixAt s j cache →
    DigMem s gd → s.getReg .x2 = 0xfa0000 →
    cache.banned gd.pos = false → cache.failed gd.pos = false →
    SimRun p.image s (signAttemptS searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (SG_TRY-850) fun u y c =>
        c.cycles ≤ SG_TRY-850 ∧ match y with
          | .inr sig => Done p.image u (some sig)
          | .inl cache' =>
            ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ u.pc = exitPC pc l ∧
              Saved p u sk msg top x (fuel+1) i j gd.pos ∧ Pending u j prev

theorem fresh_of_trees (fit : p.Fits) (hc : At p.image pc) (place : pc = 0x4334#64) (trees : Trees p pc) :
    Fresh p pc := by
  intro sk msg top x fuel i j cache s gd range total cap hp a d ban fail
  obtain ⟨v,run,last,sv,old,dg,stack⟩ := begin_run fit hc hp a d
  have room : 850 ≤ SG_TRY := by decide
  have work := trees range total cap last sv old dg stack ban fail
  refine SimRun.conseq (SimRun.then_steps_var (M := 60) (SimRun.steps_then run work) ?_) (by omega)
    (fun _ _ _ h _ => h)
  rintro t y _ ⟨c,⟨bound,out⟩,_,rfl⟩ _
  cases y with
  | inr sig =>
    exact ⟨0,0,t,by decide,Steps.refl _,by simp only [ExecCost.add]; omega,out⟩
  | inl next =>
    obtain ⟨l,hl,prev,rfl,exit,saved,ready⟩ := out
    obtain ⟨u,k,hk,st,res⟩ := failure_run fit hc place hl exit cap saved ready
    exact ⟨k,k,u,hk,st,by simp only [ExecCost.add]; omega,res⟩

theorem linked {body : List (BitVec 32)} (h : CodeAt im (pc+832) (code ++ body)) :
    At im pc ∧ CodeAt im (pc+1144) body := by
  obtain ⟨a,b⟩ := Fold91.split_code h
  change CodeAt im (pc+832+312) body at b
  rw [BitVec.add_assoc] at b
  exact ⟨placed a,b⟩

theorem fresh_at {base : Word} {trees rest : List (BitVec 32)} (fit : p.Fits) (place : base = 0x4114#64)
    (work : CodeAt p.image (base+1688) trees → CodeAt p.image (base+5224) rest →
      Trees p (base+544))
    (mid : CodeAt p.image (base+1376) (code ++ trees))
    (tail : CodeAt p.image (base+5224) rest) : Fresh p (base+544) := by
  have addr : base+544+832 = base+1376 := BitVec.add_assoc _ 544 832
  rw [← addr] at mid
  obtain ⟨hc,start⟩ := linked mid
  rw [BitVec.add_assoc] at start
  intro sk msg top x fuel i j cache s gd range total cap hp a d ban fail
  exact fresh_of_trees fit hc (by rw [place]; rfl) (work start tail) range total cap hp a d ban fail

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Resume
