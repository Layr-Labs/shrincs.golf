-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours)
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `Walk.moveCode` replaces `askCode..routeBackCode` with `routeHashCall` (`0x2d30`) + `ownerHoleB2` (`0x2d38`); `Route.code` replaces `selectCode..popCode` with `childCall` (`0x2e1c`) + `popCode` + `popJump` + `prepBodyD` (`0x2e2c`) + `twinsBonext` (`0x2e64`) + `twinsBg3` (`0x2e70`); `Route.At` uses `HashG` and `childPairSub`.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `ownerNl4Code[4]` -> `0x3400`, `PutG`/`PutT` +5 (`7`/`10`, grid put `≤ 75`, reserve `88`).
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): `Walk.moveCode` packs `eighthEntry` (0x2c3c), `sharedCode` (0x2c40), `joinEntry` (0x2ca0), `pairSub` (0x2cac), `Route`'s `ownerCode` (7w, 0x2cf4) / `storeCode` (0x2d10) / `HashBlocks` (0x2d30) / `backCode` (0x2d64), and `ownerNl4` (0x2d68); `Route.code` places `pairCall` (0x2e9c), `ownerJump` (0x2ea0), and `CODE_run_chain` (0x2ea4..0x2f58).
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): `Walk.stayCode` moves to 0x3894 (return block and stored return address at 0x38bc).
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the grid hash end (0x2f54) and the return block (0x61a0) jump to `C18.sgTr` at 0x26e0 (x1 = 0x3388, then the walk's put at 0x3350, a `PutG` with 2 extra steps); `Produced.pc`/`ResultAt.pc` are 0x26e0; a grid put costs at most 70 (reserve 83).
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): `Walk.freeCode` starts with `hlpPathBody`; `Walk.pathBody_at`.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `Walk.code` at 0x5f40: the return block ends with `j 0x3350` (guard fees +1), then the dispatcher `dispCode` and the 47 free words `freeCode`; the grid's put runs the walk's copy (`At.put` at 0x3350, `At.hop`) and leaves through `disp_grid`; the route's back jump goes to 0x3350; a put costs at most 65 (reserve 78).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Reassemble both halves of the relocated address. Adjust the address materialized with LUI and ADDI.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.C18Walk
import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.Match.Machine.MulAddCode

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
open Packed.Setup (pair radix changed regs decrement split32)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {u d z a n i : Nat} {s t : MachineState}

def ent (u d z : Nat) := fEntry u d + z*fEntryStep u d
def buf (u d z : Nat) := fBucket u d + z*fBucketStep u d
def plan (u : Nat) : Plan :=
  ⟨fun i => ent u i.log2 (i-2^i.log2), fun i => buf u i.log2 (i-2^i.log2),
   fun i => fLimit u i.log2, fun i => fMod u i.log2⟩

theorem level (hz : z < 2^d) : (2^d+z).log2 = d := by
  have nz : 2^d+z ≠ 0 := by omega
  have h := (Nat.log2_lt (k := d) nz).not.mpr (by omega)
  have k := (Nat.log2_lt (k := d+1) nz).mpr (by rw [pow_succ]; omega)
  omega

theorem at_level (u : Nat) (hz : z < 2^d) :
    (plan u).entry (2^d+z) = ent u d z ∧ (plan u).bucket (2^d+z) = buf u d z ∧
    (plan u).capacity (2^d+z) = fLimit u d ∧ (plan u).modulus (2^d+z) = fMod u d := by
  simp [plan,level hz]

theorem width (hu : 4 ≤ u) (hv : u ≤ 6) :
    2^(u+4) ≤ 1024 ∧ 2^(u+3) = fTips u ∧
    (fAddr u)%8 = 0 ∧ 0x60000 ≤ fAddr u ∧ fAddr u + 64*(u+4) ≤ MEMORY_BYTES := by
  interval_cases u <;> decide

theorem sizes (hu : 4 ≤ u) (hv : u ≤ 6) (hd : d < u+4) :
    0 < fLimit u d ∧ fLimit u d < 2^32 ∧ (d ≠ 0 → fLimit u d ≤ 10260) ∧
    (u < d → fLimit u d ≤ 32) ∧ fMod u d ≤ 540 ∧ (d < u+3 → 0 < fMod u d) := by
  interval_cases u <;> interval_cases d <;> decide

theorem base_room (u d : Nat) :
    fEntry u d % 8 = 0 ∧ 0x700000 ≤ fEntry u d ∧
    fBucket u d % 8 = 0 ∧ 0x9e0000 ≤ fBucket u d := by
  induction d with
  | zero => rw [fEntry,fBucket,rowBase,rowBase]; decide
  | succ d ih =>
    rw [show fEntry u (d+1) = fEntry u d + 2^d*fEntryStep u d from rfl,
        show fBucket u (d+1) = fBucket u d + 2^d*fBucketStep u d from rfl]
    simp only [fEntryStep,fBucketStep]
    split_ifs <;> simp only [← Nat.mul_assoc] <;> constructor
      <;> simp [Nat.add_mod,Nat.mul_mod,ih.1,ih.2.2.1] <;> omega

theorem room (hu : 4 ≤ u) (hv : u ≤ 6) (hd : d < u+4) (hz : z < 2^d) :
    ent u d z % 8 = 0 ∧ 0x700000 ≤ ent u d z ∧ ent u d z ≤ 0x9e0000 ∧
    buf u d z % 8 = 0 ∧ 0x9e0000 ≤ buf u d z ∧ buf u d z ≤ 0xa40000 ∧
    (d ≠ 0 → ent u d z + 24*fLimit u d ≤ 0x9e0000) ∧
    buf u d z + 8*fMod u d ≤ 0xa40000 := by
  obtain ⟨_,_,_,_,_,_,_,he,hb,_⟩ := guard_room hu (by omega)
  have step (f : Nat → Nat) (b : Nat) : Monotone (rowBase f b) :=
    monotone_nat_of_le_succ fun i => by rw [rowBase]; omega
  have e := (step (fEntryStep u) 0x700000 (show d+1 ≤ u+4 from hd)).trans he
  have b := (step (fBucketStep u) 0x9e0000 (show d+1 ≤ u+4 from hd)).trans hb
  change fEntry u d + 2^d*fEntryStep u d ≤ _ at e
  change fBucket u d + 2^d*fBucketStep u d ≤ _ at b
  have ee := Nat.mul_le_mul_right (fEntryStep u d) (show z+1 ≤ 2^d from hz)
  have bb := Nat.mul_le_mul_right (fBucketStep u d) (show z+1 ≤ 2^d from hz)
  rw [Nat.succ_mul] at ee bb
  obtain ⟨ha,hl,hc,hk⟩ := base_room u d
  have ae : z*fEntryStep u d % 8 = 0 := by
    unfold fEntryStep
    split_ifs <;> simp [Nat.mul_mod]
  have ab : z*fBucketStep u d % 8 = 0 := by
    unfold fBucketStep
    split_ifs <;> simp [Nat.mul_mod]
  have en : d ≠ 0 → 24*fLimit u d ≤ fEntryStep u d := by
    intro ne; unfold fEntryStep; split_ifs <;> omega
  have bn : 8*fMod u d ≤ fBucketStep u d := by unfold fBucketStep; split_ifs <;> omega
  unfold ent buf
  omega

def startCode : List (BitVec 32) := [
  0x000012b7#32,0x1182b203#32,0xffc20313#32,0x00135393#32,0x00639393#32,
  0x00931313#32,0x00ff31b7#32,0x5b018193#32,0x006181b3#32,0x007181b3#32,
  0x00420213#32,0x00100293#32,0x000404b7#32,0x04048493#32]
def loadCode : List (BitVec 32) := [
  0x0001b683#32,0x0081b983#32,0x02099993#32,0x013686b3#32,0x0101b703#32,
  0x0181b983#32,0x02099993#32,0x01370733#32,0x0201b903#32,0x0281b983#32,
  0x02099993#32,0x01390933#32,0x0301b883#32,0x0381ba03#32,0x00000793#32,
  0xfff20813#32,0x00000993#32]
def boundsCode : List (BitVec 32) := [
  0x009e0337#32,0x00a403b7#32]

/-- Yukon P6c: grid level loop calls shared `Setup.descFillSub` at `0x382c`. -/
def levelsCode : List (BitVec 32) := loadCode ++ [0x7d5000ef#32, 0xfa021ce3#32]
def code := startCode ++ (levelsCode ++ (boundsCode ++ clearCode))
theorem length : code.length = 38 := rfl

shrincs_block startB := symRun {} startCode 0x1000#64 14
shrincs_block loadB := symRun {} loadCode 0x1000#64 17
shrincs_block gridBneB := symRun {} [0xfa021ce3#32] 0x1000#64 1
shrincs_block boundsB := symRun {} boundsCode 0x1000#64 2

theorem start_run (hc : CodeAt im pc startCode) (hp : s.pc = pc)
    (hu : 4 ≤ u) (hv : u ≤ 6) (lg : s.getMem 0x1118#64 = W u) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = pc+56 ∧ t.getReg .x3 = W (fAddr u) ∧
      t.getReg .x4 = W (u+4) ∧ t.getReg .x5 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc startB (by decide) hc s hp (by simp [Result.obligs,startB.res,Oblig.all]),
    bv_reloc_pc0 pc 56,?_,?_,rfl,rfl,rfl,fun _ => rfl⟩
  all_goals
    simp only [SymState.toState_getReg,startB.res,RegFile.get,E.eval,BinOp.eval]
    rw [lg]
    interval_cases u <;> rfl

theorem encoded (x : Nat) : bytes (n := 8) (W x) = bytesLE x 8 := by
  unfold bytes bytesLE
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  interval_cases j <;> simp [Nat.shiftRight_eq_div_pow] <;> omega

def records (u d n : Nat) := (List.range' d n).flatMap fun k => wordsLE (fRow u k)

theorem table_eq (u : Nat) : fTable u = records u 0 (u+4) := by
  simp only [fTable,records,wordsLE,List.range_eq_range',encoded]

structure Row (s : MachineState) (u d z : Nat) : Prop where
  caps : s.getMem (W (stateAddr (2^d+z))) = pair (fLimit u d) (fMod u d)
  addrs : s.getMem (W (stateAddr (2^d+z)+8)) = pair (ent u d z) (buf u d z)
  index : s.getMem (W (stateAddr (2^d+z)+16)) = W z
  count : s.getMem (W (stateAddr (2^d+z)+24)) = 0
  pend : s.getMem (W (stateAddr (2^d+z)+32)) = 0
  height : s.getMem (W (stateAddr (2^d+z)+40)) = W (u+3-d)
  rem : s.getMem (W (stateAddr (2^d+z)+48)) = W (radix (fMod u d))

structure CursorAt (s : MachineState) (u d z : Nat) : Prop where
  dst : s.getReg .x9 = W (stateAddr (2^d+z))
  inc : s.getReg .x5 = 1
  caps : s.getReg .x13 = pair (fLimit u d) (fMod u d)
  addrs : s.getReg .x14 = pair (ent u d z) (buf u d z)
  index : s.getReg .x15 = W z
  height : s.getReg .x16 = W (u+3-d)
  rem : s.getReg .x17 = W (radix (fMod u d))
  stride : s.getReg .x18 = pair (fEntryStep u d) (fBucketStep u d)
  step : s.getReg .x19 = 0
  count : s.getReg .x20 = W (2^d-z)

theorem pack (x y : Nat) : W x + (W y <<< (32 : Nat)) = pair x y := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft,pair,Setup.W,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem load (hc : CodeAt im pc loadCode) (hp : s.pc = pc)
    (al : a%8 = 0) (hi : a+64 ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (dst : s.getReg .x9 = W (stateAddr (2^d))) (inc : s.getReg .x5 = 1)
    (count : s.getReg .x4 = W (n+1)) (hd : d+n = u+3) (hn : n+1 < 2^64)
    (h : DataAt (records u d (n+1)) a s) :
    ∃ t, Steps im s 17 17 t ∧ t.pc = pc+68 ∧ RegsPreserved changed s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ CursorAt t u d 0 ∧ DataAt (records u (d+1) n) (a+64) s := by
  change DataAt (wordsLE (fRow u d) ++ records u (d+1) n) a s at h
  simp only [fRow,wordsLE,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append] at h
  obtain ⟨x,h⟩ := Setup.pop h
  obtain ⟨y,h⟩ := Setup.pop h
  obtain ⟨e,h⟩ := Setup.pop h
  obtain ⟨b,h⟩ := Setup.pop h
  obtain ⟨de,h⟩ := Setup.pop h
  obtain ⟨db,h⟩ := Setup.pop h
  obtain ⟨r,h⟩ := Setup.pop h
  obtain ⟨k,h⟩ := Setup.pop h
  have run := symRun_reloc loadB (by decide) hc s hp (by
    unfold MEMORY_BYTES at hi
    simp only [Result.obligs,loadB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 68,SymState.regsPreserved rfl s _,fun _ => rfl,
    ⟨dst,inc,?_,?_,rfl,?_,?_,?_,rfl,?_⟩,h⟩
  all_goals
    simp only [SymState.toState_getReg,loadB.res,RegFile.get,E.eval,BinOp.eval,reg,
      BitVec.reduceToNat,Nat.reduceMod,ent,buf,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
      W,bv_ofNat_add a 8,bv_ofNat_add a 16,bv_ofNat_add a 24,bv_ofNat_add a 32,
      bv_ofNat_add a 40,bv_ofNat_add a 48,bv_ofNat_add a 56]
  · rw [x,y]; exact pack _ _
  · rw [e,b]; exact pack _ _
  · rw [count,W,bv_add_neg_one hn,show u+3-d = n by omega]
  · exact r
  · rw [de,db]; exact pack _ _
  · exact k

theorem Row.keep (h : Row s u d z)
    (keep : ∀ p : Word, stateAddr (2^d+z) ≤ p.toNat → p.toNat < stateAddr (2^d+z+1) →
      t.getMem p = s.getMem p) (hi : 2^d+z < 1024) : Row t u d z := by
  constructor
  all_goals
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] <;> unfold stateAddr <;> omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]; unfold stateAddr; omega)]
  exacts [h.caps,h.addrs,h.index,h.count,h.pend,h.height,h.rem]

theorem turn (hsub : CodeAt im 0x382c Setup.descFillSub) (hp : s.pc = 0x382c)
    (hz : z < 2^d) (hi : 2^(d+1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = (if z+1 = 2^d then 0x3860 else 0x382c) ∧
      RegsPreserved changed s t ∧ CursorAt t u d (z+1) ∧ Row t u d z ∧
      Setup.Frame s t (2^d+z) (2^d+z+1) := by
  rw [pow_succ] at hi
  have hlp : CodeAt im 0x382c (Setup.descFillSub.take 13) := by
    simpa only [List.drop_zero] using (show CodeAt im 0x382c _ from CodeAt.sub hsub 0 13 (by decide))
  have run := symRun_reloc Setup.loop (by decide) hlp s hp (by
    simp only [Result.obligs,Setup.loop.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := Setup.loop.res.st.toState s (Setup.loop.res.pc.eval s + (0x382c#64-0x1000#64))
  let p := W (stateAddr (2^d+z))
  have mem (q : Word) : t.getMem q =
      if q = p+48#64 then s.getReg .x17 else if q = p+40#64 then s.getReg .x16 else
      if q = p+32#64 then 0 else if q = p+24#64 then 0 else
      if q = p+16#64 then s.getReg .x15 else if q = p+8#64 then s.getReg .x14 else
      if q = p then s.getReg .x13 else s.getMem q := by
    simp only [t,SymState.toState_getMem,Setup.loop.res,memEval,Addr.eval,E.eval,r.dst,BitVec.add_zero]
    rfl
  have cnt : s.getReg .x20 = W (2^d-(z+1)+1) := by rw [r.count]; congr 1; omega
  refine ⟨t,run,?_,SymState.regsPreserved rfl s _,⟨?_,r.inc,r.caps,?_,?_,?_,r.rem,r.stride,r.step,?_⟩,?_,?_⟩
  · simp only [t,SymState.toState_pc,Setup.loop.res,E.eval,BinOp.eval,CmpOp.eval,cnt,
      decrement (n := 2^d-(z+1)) (by omega),decide_eq_true_eq]
    split_ifs <;> first | omega | rfl
  · change s.getReg .x9 + 64#64 = _
    rw [r.dst,W,bv_ofNat_add (stateAddr (2^d+z)) 64,← Nat.add_assoc]; rfl
  · change s.getReg .x14 + s.getReg .x18 = _
    rw [r.addrs,r.stride]
    simp only [pair,Setup.W,← BitVec.ofNat_add,ent,buf,Nat.succ_mul,Nat.mul_add]
    congr 1; omega
  · change s.getReg .x15 + s.getReg .x5 = _
    rw [r.index,r.inc]; exact bv_ofNat_add _ 1
  · change s.getReg .x16 + s.getReg .x19 = _
    rw [r.step,add_zero,r.height]
  · change s.getReg .x20 + 0xffffffffffffffff#64 = _
    rw [cnt,W,bv_add_neg_one (by omega)]
  · constructor <;> simp +decide only [W,← bv_ofNat_add,mem,p,r.caps,r.addrs,r.index,r.height,r.rem,
      BitVec.add_right_inj,BitVec.self_eq_add_right,BitVec.add_right_eq_self,ite_false,ite_true]
  · intro q h
    have hh := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 48) : q ≠ p+W x := by
      intro eq
      rw [eq,show p+W x = W (stateAddr (2^d+z)+x) from bv_ofNat_add _ _,
        bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at hh
      simp only [stateAddr] at hh; omega
    rw [mem,if_neg (miss 48 (by decide)),if_neg (miss 40 (by decide)),if_neg (miss 32 (by decide)),
      if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (by simpa [W] using miss 0 (by decide))]

theorem inner {s : MachineState} {z : Nat} (hsub : CodeAt im 0x382c Setup.descFillSub) (hp : s.pc = 0x382c)
    (hz : z < 2^d) (hi : 2^(d+1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, Steps im s (13*(2^d-z)) (13*(2^d-z)) t ∧ t.pc = 0x3860 ∧
      RegsPreserved changed s t ∧ t.getReg .x9 = W (stateAddr (2^(d+1))) ∧
      (∀ j, z ≤ j → j < 2^d → Row t u d j) ∧ Setup.Frame s t (2^d+z) (2^(d+1)) := by
  obtain ⟨v,run,pv,gv,rr,row,fv⟩ := turn hsub hp hz hi r
  have dbl := pow_succ 2 d
  by_cases e : z+1 = 2^d
  · rw [if_pos e] at pv
    have eq : 2^(d+1) = 2^d+z+1 := by omega
    rw [show 2^d-z = 1 by omega,eq]
    exact ⟨v,run,pv,gv,rr.dst,fun j x y => by rw [show j = z by omega]; exact row,fv⟩
  rw [if_neg e] at pv
  obtain ⟨t,rt,pt,gt,dt,rows,ft⟩ := inner hsub pv (by omega : z+1 < 2^d) hi rr
  rw [show 13*(2^d-z) = 13+13*(2^d-(z+1)) by omega]
  refine ⟨t,run.trans rt,pt,fun x h => (gt x h).trans (gv x h),dt,?_,
    Setup.Frame.chain fv ft (by omega) (by omega)⟩
  intro j x y
  by_cases eq : j = z
  · subst j
    exact row.keep (fun q _ h => ft q (by simp; exact Or.inl h)) (by omega)
  exact rows j (by omega) y
termination_by 2^d-z
decreasing_by omega

theorem grid_branch_back (hc : CodeAt im 0x2814 levelsCode) (hp : s.pc = 0x285c)
    (r : s.getReg .x4 = W n) (hn : n < 2^64) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if n = 0 then 0x2860 else 0x2814) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have c1 : CodeAt im 0x285c [0xfa021ce3#32] := CodeAt.sub hc 18 1 (by decide)
  refine ⟨_,symRun_reloc gridBneB (by decide) c1 s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  have z : W n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, W, bv_ofNat_toNat_of_lt hn]; rfl
  simp only [SymState.toState_pc, gridBneB.res, E.eval, CmpOp.eval, r, bne_iff_ne, ne_eq, z]
  by_cases h0 : n = 0
  · rw [if_neg (not_not.mpr h0), if_pos h0]; rfl
  · rw [if_pos h0, if_neg h0]; rfl

theorem records_length : (records u d n).length = 64*n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    change (wordsLE (fRow u d) ++ records u (d+1) n).length = _
    rw [List.length_append,wordsLE_length,ih,show (fRow u d).length = 8 by rfl]
    omega

theorem levels (hc : CodeAt im 0x2814 levelsCode) (hsub : CodeAt im 0x382c Setup.descFillSub)
    (hu : 4 ≤ u) (hv : u ≤ 6)
    (hd : d+n = u+4) (hp : s.pc = (if n = 0 then 0x2860 else 0x2814))
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+64*n ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (count : s.getReg .x4 = W n)
    (dst : s.getReg .x9 = W (stateAddr (2^d))) (inc : s.getReg .x5 = 1)
    (h : DataAt (records u d n) a s) :
    let cost := 22*n + 13*(2^(u+4)-2^d)
    ∃ t, Steps im s cost cost t ∧ t.pc = 0x2860 ∧ RegsPreserved regs s t ∧
      (∀ j, d ≤ j → j < u+4 → ∀ k < 2^j, Row t u j k) ∧ Setup.Frame s t (2^d) (2^(u+4)) := by
  induction n generalizing s a d with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst d
    simp only [ite_true,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hp ⊢
    exact ⟨s,Steps.refl _,hp,fun _ _ => rfl,fun _ l h => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hp
    have top : MEMORY_BYTES = 2^24 := rfl
    have bound := (width hu hv).1
    have next : 2^(d+1) ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide) (by omega)
    have dbl := pow_succ 2 d
    have ld : CodeAt im 0x2814 loadCode := CodeAt.sub hc 0 17 (by decide)
    obtain ⟨v,rv,pv,gv,mv,init,data⟩ := load ld hp al (by omega) reg dst inc count
      (by omega) (by omega) h
    have cjal : CodeAt im 0x2858 [0x7d5000ef#32] := CodeAt.sub hc 17 1 (by decide)
    have hfjal : fetch im v = some (.base (.JAL .x1 0xfd4#21)) :=
      (CodeAt.fetch_at cjal 0 0x7d5000ef#32 rfl v (pv.trans (BitVec.add_zero _).symm)).trans rfl
    have rjal := Steps.of_jal_ra hfjal
    rw [pv] at rjal
    let v1 := (v.setReg .x1 0x285c#64).setPC 0x382c#64
    change Steps im v 1 1 v1 at rjal
    have gv1 : RegsPreserved [.x1] v v1 := fun r hr => by
      have hne : r ≠ .x1 := fun e => hr (by simp [e])
      exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hne.symm)
    have init1 : CursorAt v1 u d 0 :=
      ⟨(gv1 _ (by decide)).trans init.dst,(gv1 _ (by decide)).trans init.inc,
       (gv1 _ (by decide)).trans init.caps,(gv1 _ (by decide)).trans init.addrs,
       (gv1 _ (by decide)).trans init.index,(gv1 _ (by decide)).trans init.height,
       (gv1 _ (by decide)).trans init.rem,(gv1 _ (by decide)).trans init.stride,
       (gv1 _ (by decide)).trans init.step,(gv1 _ (by decide)).trans init.count⟩
    obtain ⟨w,rw',pw,gw,dw,rows,fw⟩ := inner hsub rfl
      (by exact Nat.two_pow_pos _) (next.trans bound) init1
    rw [Nat.sub_zero] at rw'
    have same (r : Reg) (hr : r ∉ Reg.x1 :: changed) :=
      (gw _ (fun h => hr (List.mem_cons_of_mem _ h))).trans
        ((gv1 _ (by simp [show r ≠ .x1 from fun e => hr (e ▸ List.mem_cons_self ..)])).trans
          (gv _ (fun h => hr (List.mem_cons_of_mem _ h))))
    obtain ⟨y0,ry0,py0,ay,ny,gy0,my0⟩ := Setup.descStep_ret hsub pw
      ((same .x3 (by decide)).trans reg) ((same .x4 (by decide)).trans count) (by omega)
    have hv1x1 : v1.getReg .x1 = 0x285c#64 :=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
    have py0' : y0.pc = 0x285c := by
      rw [py0, gw .x1 (by decide), hv1x1]; rfl
    obtain ⟨y,ry1,py,gy1,my1⟩ := grid_branch_back hc py0' ny (by omega)
    have keep : Setup.Frame s y (2^d) (2^(d+1)) := by
      intro p hp
      rw [my1,my0,fw p hp,MachineState.getMem_setPC,MachineState.getMem_setReg,mv]
    have rest : DataAt (records u (d+1) n) (a+64) y := by
      intro j hj
      rw [records_length] at hj
      rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [stateAddr]; omega)]
      exact data j (by rw [records_length]; exact hj)
    obtain ⟨t,rt,pt,gt,out,ft⟩ := ih (by omega : d+1+n = u+4) py (by omega) (by omega)
      (by omega) ((gy1 _ (by decide)).trans ay) ((gy1 _ (by decide)).trans ny)
      ((gy1 _ (by decide)).trans ((gy0 _ (by decide)).trans dw))
      ((gy1 _ (by decide)).trans ((gy0 _ (by decide)).trans ((same _ (by decide)).trans inc))) rest
    dsimp only
    rw [show 22*(n+1)+13*(2^(u+4)-2^d) =
      17+1+13*2^d+3+1+(22*n+13*(2^(u+4)-2^(d+1))) by omega]
    refine ⟨t,((((rv.trans rjal).trans rw').trans ry0).trans ry1).trans rt,pt,?_,?_,
      Setup.Frame.chain keep ft (by omega) next⟩
    · intro r hr
      have nr := hr
      simp only [regs,List.mem_cons,not_or] at nr
      exact (gt r hr).trans ((gy1 _ (by simp)).trans ((gy0 _ (by simp [nr.2.1,nr.2.2.1])).trans
        (same _ (by simp [nr.1,nr.2.2.2]))))
    · intro j jl jh k hk
      by_cases eq : j = d
      · subst j
        refine (rows k (by omega) hk).keep ?_ (by omega)
        intro q _ hi
        rw [ft q (by simp [stateAddr]; unfold stateAddr at hi; omega),my1,my0]
      exact out j (by omega) jh k hk

def charge (u : Nat) := 14+(22*(u+4)+13*(2^(u+4)-1))+2+3*49152
theorem charge_le (hu : 4 ≤ u) (hv : u ≤ 6) : charge u ≤ 160991 := by
  interval_cases u <;> decide

def writes : List (Nat × Nat) := [(0x40040,0x50000),(0x9e0000,0xa40000)]

structure Built (s t : MachineState) (u : Nat) : Prop where
  rows : ∀ d < u+4, ∀ z < 2^d, Row t u d z
  clear : ∀ j < 49152, t.getMem (W (0x9e0000+8*j)) = 0
  sp : t.getReg .x2 = s.getReg .x2
  frame : MemEqOutside writes s t

theorem run (hc : CodeAt im 0x27dc code) (hsub : CodeAt im 0x382c Setup.descFillSub)
    (hp : s.pc = 0x27dc) (hu : 4 ≤ u) (hv : u ≤ 6)
    (lg : s.getMem 0x1118 = W u) (tab : DataAt (fTable u) (fAddr u) s) :
    ∃ t, Steps im s (charge u) (charge u) t ∧ t.pc = 0x2874 ∧ Built s t u := by
  obtain ⟨bound,_,al,lo,hi⟩ := width hu hv
  have start : CodeAt im 0x27dc startCode := CodeAt.sub hc 0 14 (by decide)
  obtain ⟨v,rv,pv,reg,count,inc,dst,sp,mv⟩ := start_run start hp hu hv lg
  rw [table_eq] at tab
  have data : DataAt (records u 0 (u+4)) (fAddr u) v := fun j hj => (mv _).trans (tab j hj)
  obtain ⟨w,rw',pw,gw,rows,fw⟩ := levels
    (show CodeAt im 0x2814 levelsCode from CodeAt.sub hc 14 19 (by decide)) hsub hu hv
    (Nat.zero_add _) (by rw [if_neg (by omega)]; exact pv) al lo hi reg count dst inc data
  have bs : CodeAt im 0x2860 boundsCode := CodeAt.sub hc 33 2 (by decide)
  have by' := symRun_reloc boundsB (by decide) bs w pw trivial
  have py : (boundsB.res.st.toState w (boundsB.res.pc.eval w+(0x2860#64-0x1000#64))).pc = 0x2868 :=
    bv_reloc_off 0x27dc#64 132 _ 140 (by simp [boundsB.res,E.eval])
  obtain ⟨t,rt,pt,_,gt,zero,ft⟩ := clear_run
    (show CodeAt im 0x2868 clearCode from CodeAt.sub hc 35 3 (by decide))
    49152 (by decide) 0x9e0000 0xa40000 (by decide) (by decide) rfl _ py rfl rfl
  refine ⟨t,((rv.trans rw').trans by').trans rt,pt,?_,zero,
    (gt _ (by decide)).trans ((gw _ (by decide)).trans sp),?_⟩
  · intro j hj k hk
    have le : 2^(j+1) ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide) hj
    rw [pow_succ] at le
    refine (rows j (by omega) hj k hk).keep ?_ (by omega)
    intro q _ high
    exact ft q (by simp; unfold stateAddr at high; omega)
  · intro q hq
    simp [writes] at hq
    exact (ft q (by simp; omega)).trans ((fw q (by simp [stateAddr]; omega)).trans (mv _))

structure Descriptors (u : Nat) (s : MachineState) : Prop where
  node : ∀ i, 1 ≤ i → i < 2^(u+4) →
    (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = (plan u).capacity i ∧
    (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = (plan u).entry i ∧
    s.getMem (W (stateAddr i+16)) = W (i-2^i.log2) ∧
    s.getMem (W (stateAddr i+40)) = W (u+3-i.log2)
  join : ∀ i, 1 ≤ i → i < 2^(u+3) →
    Packed.RowAt s (stateAddr i) ((plan u).modulus i) ((plan u).bucket i)

theorem index (lo : 1 ≤ i) (hi : i < 2^n) :
    i.log2 < n ∧ i-2^i.log2 < 2^i.log2 ∧ 2^i.log2+(i-2^i.log2) = i := by
  have a := Nat.log2_self_le (show i ≠ 0 by omega)
  have b := Nat.lt_log2_self (n := i)
  rw [pow_succ] at b
  exact ⟨(Nat.log2_lt (by omega)).mpr hi,by omega,by omega⟩

theorem Built.descriptors (h : Built s t u) (hu : 4 ≤ u) (hv : u ≤ 6) : Descriptors u t := by
  have lim := (width hu hv).1
  constructor
  · intro j jl jh
    obtain ⟨hd,hz,eq⟩ := index jl jh
    have row := h.rows _ hd _ hz
    obtain ⟨_,_,em,_,_,bm,_⟩ := room hu hv hd hz
    obtain ⟨_,lc,_,_,mc,_⟩ := sizes hu hv hd
    have c := row.caps
    have a := row.addrs
    have x := row.index
    have k := row.height
    rw [eq] at c a x k
    rw [c,a]
    exact ⟨(split32 lc (by omega)).1,
      (split32 (by omega : ent u j.log2 (j-2^j.log2) < 2^32) (by omega)).1,x,k⟩
  · intro j jl jh
    obtain ⟨hd,hz,eq⟩ := index jl jh
    have hd' : j.log2 < u+4 := by omega
    have row := h.rows _ hd' _ hz
    obtain ⟨_,_,em,_,_,bm,_⟩ := room hu hv hd' hz
    obtain ⟨_,lc,_,_,mc,mp⟩ := sizes hu hv hd'
    have c := row.caps
    have a := row.addrs
    have r := row.rem
    rw [eq] at c a r
    have bound : j < 1024 := by rw [show u+4 = u+3+1 by omega,pow_succ] at lim; omega
    refine ⟨by unfold stateAddr; omega,by unfold stateAddr; omega,?_,?_,?_⟩
    · rw [c]; exact (split32 lc (by omega)).2
    · rw [a]; exact (split32 (by omega) (by omega)).2
    · rw [r,radix,if_neg (mp hd).ne',W,bv_ofNat_toNat_of_lt
        ((Nat.mod_lt _ (mp hd)).trans_le (by omega))]
      rfl

theorem depth {tr : Tr} (h : Describes u d tr) : d ≤ u+3 := by
  induction tr generalizing d with
  | tip => exact h.1.le
  | join _ _ _ _ ih _ => exact Nat.le_of_succ_le (ih h.2.2.1)

theorem Built.init (h : Built s t u) (hu : 4 ≤ u) (hv : u ≤ 6)
    {tr : Tr} (desc : Describes u d tr) (hz : z < 2^d) :
    Packed.TreeAt (plan u) t tr (2^d+z) (PSt.init tr) := by
  have empty (eb : Nat) (tip : Bool) : Saved t eb tip [] := by
    simp [Saved,Entries,EntsAt]
  induction tr generalizing d z with
  | tip n =>
    have row := h.rows d (by have := depth desc; omega) z hz
    exact ⟨by rw [countAt,row.count]; rfl,empty _ _⟩
  | join m n l r hl hr =>
    obtain ⟨hm,_,dl,dr⟩ := desc
    have hd := depth dl
    have row := h.rows d (by omega) z hz
    obtain ⟨_,_,_,ba,bl,_,_,bh⟩ := room hu hv (by omega) hz
    have b := (at_level u hz).2.1
    have q (side eb : Nat) (hs : side < 2) :
        Queues t ((plan u).bucket (2^d+z)) m side eb [] 0 := by
      rw [b,hm]
      exact clear_queues bl bh (by decide) ba (by decide) h.clear side eb hs []
    refine ⟨by rw [countAt,row.count]; rfl,empty _ _,?_,?_,?_,?_⟩
    · exact ⟨by rw [row.count]; rfl,[],by rw [row.pend]; rfl,True.intro,rfl⟩
    · unfold Children
      rw [Z.init_es,Z.init_es]
      exact ⟨q 0 _ (by decide),q 1 _ (by decide)⟩
    · rw [show 2*(2^d+z) = 2^(d+1)+2*z by rw [pow_succ]; omega]
      exact hl dl (by rw [pow_succ]; omega)
    · rw [show 2*(2^d+z)+1 = 2^(d+1)+(2*z+1) by rw [pow_succ]; omega]
      exact hr dr (by rw [pow_succ]; omega)

theorem Built.tree (h : Built s t u) (hu : 4 ≤ u) (hv : u ≤ 6) :
    Packed.TreeAt (plan u) t (ftsShape u) 1 (PSt.init (ftsShape u)) :=
  h.init hu hv (describes_fts hu) (by decide : 0 < 2^0)

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def narrow (e : PEnt) : PEnt := {e with v := (e.v.setWidth 128).setWidth 129}

theorem narrow_parts (e : PEnt) :
    nodeLo0 (narrow e).v = nodeLo0 e.v ∧ nodeLo1 (narrow e).v = nodeLo1 e.v ∧
    nodeHiBit (narrow e).v = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [narrow,nodeLo0,hi,show i < 128 by omega]
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [narrow,nodeLo1,hi,show 64+i < 128 by omega]
    omega
  · simp [narrow,nodeHiBit]

theorem partners_one (xs ys : List PEnt) (st : Nat) :
    putPairs 1 st (xs.map narrow) ys = putPairs 1 st xs ys := by
  by_cases h : st%2 = 0 <;>
    simp only [putPairs,newP,h,ite_false,ite_true,List.getElem?_map,List.length_map] <;>
    cases hx : xs[st/2]? <;> simp [agree,Nat.mod_one]

theorem queues_one {s : MachineState} {b side eb n : Nat} {xs ys : List PEnt} :
    Queues s b 1 side eb xs n ↔ Queues s b 1 side eb ys n := by
  simp [Queues,inResidue, Nat.mod_one]

variable {im : Image} {pc : Word} {u d z i j st eb : Nat} {s t : MachineState}
  {es ds : List PEnt} {e : PEnt} {tip : Bool}

structure Extra (s : MachineState) (i j : Nat) (e : PEnt) : Prop where
  bit : s.getMem (W (Guard.slot i j+24)) = W (nodeHiBit e.v)
  mid : NodeAt s (W (Guard.slot i j)) e.mid

theorem Extra.keep (x : Extra s i j e) (hi : i < 1024) (hj : j < 32)
    (h : ∀ q : Word, 0xa40000 ≤ q.toNat → q.toNat < 0xb40000 → t.getMem q = s.getMem q) :
    Extra t i j e := by
  obtain ⟨_,lo,up,_⟩ := slot_room hi hj
  have eq (n : Nat) (hn : n ≤ 24) : t.getMem (W (Guard.slot i j+n)) = s.getMem (W (Guard.slot i j+n)) :=
    h _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨(eq 24 (by decide)).trans x.bit,(eq 0 (by decide)).trans x.mid.1,?_,?_⟩
  · rw [← x.mid.2.1,W,bv_ofNat_add _ 8]; exact eq 8 (by decide)
  · rw [← x.mid.2.2,W,bv_ofNat_add _ 16]; exact eq 16 (by decide)

structure Bank (s : MachineState) (eb i : Nat) (tip : Bool) (es : List PEnt) : Prop where
  data : Saved s eb tip (es.map narrow)
  aux : ∀ j < es.length, Extra s i j (es.getD j default)

theorem Bank.entry (h : Bank s eb i tip es) (hj : j < es.length) :
    Entry s eb i j (es.getD j default) := by
  have low := (h.data.1 j (by simpa using hj)).1
  have val : Val s (eb+24*j) (narrow (es.getD j default)).v := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hj,record] using low
  obtain ⟨bit,mid⟩ := h.aux j hj
  exact ⟨val.1.trans (narrow_parts _).1,val.2.1.trans (narrow_parts _).2.1,bit,mid⟩

theorem entryMem {t : MachineState} (h : Entry s eb i j e) (hm : ∀ q, t.getMem q = s.getMem q) :
    Entry t eb i j e :=
  ⟨(hm _).trans h.low,(hm _).trans h.high,(hm _).trans h.bit,
    ⟨(hm _).trans h.mid.1,(hm _).trans h.mid.2.1,(hm _).trans h.mid.2.2⟩⟩

theorem Bank.push (h : Bank s eb i tip es) (x : Extra s i es.length e)
    (hi : i < 1024) (hj : es.length < 32)
    (data : Saved t eb tip (es.map narrow ++ [narrow e]))
    (keep : ∀ q : Word, 0xa40000 ≤ q.toNat → q.toNat < 0xb40000 → t.getMem q = s.getMem q) :
    Bank t eb i tip (es++[e]) := by
  refine ⟨by simpa using data,?_⟩
  intro k hk
  by_cases a : k < es.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left a,← List.getD_eq_getElem?_getD]
    exact (h.aux k a).keep hi (by omega) keep
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  rw [show k = es.length by omega]
  simpa [List.getD_eq_getElem?_getD] using x.keep hi hj keep

theorem child (hz : z < 2^d) {side : Nat} (hs : side < 2) :
    (plan u).entry (2*(2^d+z)+side) = ent u (d+1) (2*z+side) ∧
    (plan u).capacity (2*(2^d+z)+side) = fLimit u (d+1) := by
  rw [show 2*(2^d+z)+side = 2^(d+1)+(2*z+side) by rw [pow_succ]; omega]
  have at' := at_level u (by rw [pow_succ]; omega : 2*z+side < 2^(d+1))
  exact ⟨at'.1,at'.2.2.1⟩

theorem siblings (u d z : Nat) :
    ent u (d+1) (2*z) + 24*fLimit u (d+1) ≤ ent u (d+1) (2*z+1) := by
  have step : 24*fLimit u (d+1) ≤ fEntryStep u (d+1) := by
    rw [fEntryStep,if_neg (by omega)]
    split <;> omega
  unfold ent
  rw [Nat.succ_mul (2*z)]
  omega

theorem guard_put (hc : Sr.C18.PutT im pc 10) (hp : s.pc = pc)
    (hu : 4 ≤ u) (hv : u ≤ 6) (hd : u ≤ d) (high : d < u+3) (hz : z < 2^d)
    (desc : Descriptors u s)
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (le : es.length < fLimit u (d+1)) (ld : ds.length ≤ fLimit u (d+1))
    (base : s.getReg .x18 = 0x40000)
    (low : s.getReg .x13 = nodeLo0 e.v) (upper : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = W (record tip es.length e).li)
    (right : s.getReg .x25 = W (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let a := 2^d+z
    let j := 2*a+st%2
    let j' := 2*a+(1-st%2)
    let b := (plan u).bucket a
    let eb := (plan u).entry j
    let other := (plan u).entry j'
    s.getReg .x8 = W j → s.getReg .x9 = W (stateAddr j) →
    countAt s (stateAddr j) = es.length → Bank s eb j tip es → Extra s j es.length e →
    Queues s b 1 (st%2) eb es es.length → Queues s b 1 (1-st%2) other ds ds.length →
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (35+10+k) (47+10+k) t ∧ t.pc = 0x3414 ∧
      RegsPreserved [.x1,.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      Here t a ∧ countAt t (stateAddr j) = es.length+1 ∧
      extractWord32 (t.getMem (W (stateAddr j+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr j+24))) 1 ∧
      MemEqOutside [(stateAddr j+24,stateAddr j+32),(stateAddr a+24,stateAddr a+40),
        (eb,eb+24*(es.length+1)),(b,b+8)] s t ∧
      Bank t eb j tip (es++[e]) ∧ Queues t b 1 (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b 1 (1-st%2) other ds ds.length ∧ countAt t (stateAddr a) = countAt s (stateAddr a) ∧
      Cursor (plan u) t a (st+1) (putPairs 1 st (es++[e]) ds) := by
  intro a j j' b eb other id reg cnt save x own opp
  have bound := (width hu hv).1
  rw [show u+4 = u+3+1 by omega,pow_succ] at bound
  have la : 1 ≤ a := by unfold a; omega
  have ha : a < 2^(u+3) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show d+1 ≤ u+3 from high)
    rw [pow_succ] at this
    unfold a; omega
  have lj : 2 ≤ j := by unfold j; omega
  have hj : j < 2^(u+4) := by rw [show u+4 = u+3+1 by omega,pow_succ]; unfold j; omega
  have max : j < 1024 := by unfold j; omega
  have small := (sizes hu hv (by omega : d+1 < u+4)).2.2.2.1 (by omega)
  obtain ⟨_,be,_,me⟩ := at_level u hz
  have mod : fMod u d = 1 := by unfold fMod; split_ifs <;> omega
  have row := desc.join a la ha
  change Packed.RowAt s (stateAddr a) ((plan u).modulus (2^d+z)) b at row
  rw [me,mod] at row
  have ptr := (desc.node j (by omega) hj).2.1
  have e1 : eb = ent u (d+1) (2*z+st%2) := (child hz (by omega)).1
  have e2 : other = ent u (d+1) (2*z+(1-st%2)) := (child hz (by omega)).1
  obtain ⟨ea,el,_,_,_,_,ec,_⟩ := room hu hv (by omega : d+1 < u+4)
    (by rw [pow_succ]; omega : 2*z+st%2 < 2^(d+1))
  obtain ⟨_,ol,_,_,_,_,oc,_⟩ := room hu hv (by omega : d+1 < u+4)
    (by rw [pow_succ]; omega : 2*z+(1-st%2) < 2^(d+1))
  obtain ⟨_,_,_,ba,bl,_,_,bh⟩ := room hu hv (by omega : d < u+4) hz
  rw [mod] at bh
  change b = _ at be
  rw [← be] at ba bl bh
  rw [← e1] at ea el ec
  rw [← e2] at ol oc
  have ec := ec (by omega)
  have oc := oc (by omega)
  have sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb := by
    have p := siblings u d z
    rw [e1,e2]
    rcases (show st%2 = 0 ∨ st%2 = 1 by omega) with h|h <;> simp only [h,Nat.sub_self,
      Nat.sub_zero,Nat.add_zero] <;> omega
  have inp : PutInput s a st 1 b eb other tip (es.map narrow) ds (narrow e) := by
    refine ⟨⟨la,by omega⟩,by decide,⟨ba,by unfold MEMORY_BYTES; omega⟩,
      ⟨ea,el,by rw [List.length_map]; omega⟩,⟨ol,by omega⟩,by rwa [List.length_map],
      by rwa [List.length_map],dl,by rw [List.length_map]; omega,row,id,reg,base,
      by rwa [List.length_map],ptr,save.data,?_,opp,Or.inr rfl,(narrow_parts e).2.2,
      low.trans (narrow_parts e).1.symm,upper.trans (narrow_parts e).2.1.symm,?_,?_,?_⟩
    · rw [List.length_map]
      exact queues_one.mp own
    · rw [List.length_map]; exact left
    · rw [List.length_map]; exact right
    · rw [List.length_map]; exact tags
  obtain ⟨t,k,hk,step,pt,g,u8,u9,ct,sel,mem,data,oq,dq,ca,wait⟩ :=
    hc s a st 1 b eb other tip (es.map narrow) ds (narrow e) hp inp
  simp only [List.length_map,Nat.mul_one] at ct mem oq wait
  refine ⟨t,k,hk,step,pt,g,⟨u8,u9,(g _ (by decide)).trans base⟩,ct,sel,mem,
    save.push x max (by omega) data ?_,queues_one.mp oq,dq,ca,?_⟩
  · intro q l _
    apply mem
    simp [stateAddr]; omega
  · rw [len] at wait
    have pairs : putPairs 1 st (es.map narrow ++ [narrow e]) ds = putPairs 1 st (es++[e]) ds := by
      have eq : es.map narrow ++ [narrow e] = (es++[e]).map narrow := by simp
      rw [eq,partners_one]
    rw [pairs] at wait
    exact pending_cursor wait

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

def enterCode : List (BitVec 32) := [
  0x00f90137#32,0x000042b7#32,0x8bc28293#32,0x06513c23#32,0x00001b37#32,
  0x08700b93#32,0x00040937#32,0x00100413#32,0x04090493#32,0xcc4ff06f#32]
def returnCode : List (BitVec 32) := [
  0x00050693#32,0x00058713#32,0x000d0c93#32]
/-- Yukon R-p1: the 47 words at [0x2b4c, 0x2c08) that no longer run: words 4..49 of the old grid copy of
the 50-word put and its exit `j 0x2d7c`. The grid's put runs the walk's copy at 0x3350 (`At.put`). -/
-- Yukon R-p2: the paths block's moved words lead the free walk words (the rest stay as they were).
def freeCode : List (BitVec 32) := ShrincsGolfCandidate.S2769.Machine.hlpPathBody

def tipCode : List (BitVec 32) := [
  0x0104b383#32,0x000c02b7#32,0x00639e13#32,0x01c282b3#32,0x0002b603#32,
  0x0082b683#32,0x0102b703#32,0x0202b783#32,0x0282b803#32,0x0302b883#32,
  0x00130c13#32,0x00000d13#32,0x00030e13#32]
def pairCode : List (BitVec 32) := [
  0x00a402b7#32,0x00b41313#32,0x006282b3#32,0x005c1313#32,0x00530333#32,
  0x005c9393#32,0x005383b3#32,0x0006b603#32,0x0086b683#32,0x00073783#32,
  0x00873803#32,0xff833703#32,0x3f83b883#32,0x000c8d13#32,0x00000e13#32,
  0x0104b383#32,0x0184e303#32]
def eighthEntry : List (BitVec 32) := [0x00300a13#32]
def sharedCode : List (BitVec 32) := [
  0x00030c93#32, 0x0143d0b3#32, 0x01409533#32, 0x40a383b3#32, 0x01039393#32,
  0x03009093#32, 0x0e0b3583#32, 0x001585b3#32, 0x01ca1993#32, 0x007989b3#32,
  0x50098513#32, 0x021e1e13#32, 0x01c50533#32, 0x100000b7#32, 0x401989b3#32,
  0x30098993#32, 0x003a1093#32, 0x016080b3#32, 0x2380ba83#32, 0x001a0a13#32,
  0x001a1a13#32, 0x000020b7#32, 0x4b008093#32, 0xfb008067#32]
def joinEntry : List (BitVec 32) := [0x40530a33#32, 0x008000ef#32, 0xf99ff06f#32]
def pairSub : List (BitVec 32) := pairCode ++ [0x00008067#32]
def routeOwnerCode : List (BitVec 32) := [
  0x03039393#32, 0x0e0b3583#32, 0x007585b3#32, 0x00189893#32,
  0x01170733#32, 0x02871713#32, 0x50070513#32]
def routeStoreCode : List (BitVec 32) := [
  0x00ab3023#32, 0x00bb3423#32, 0x00cb3823#32, 0x00db3c23#32,
  0x02fb3023#32, 0x030b3423#32, 0x020b3823#32, 0x020b3c23#32]
def routeHashCall : List (BitVec 32) := [0x5b0003ef#32, 0x9adff06f#32]
def ownerHoleB2 : List (BitVec 32) := [
  0x08700693#32, 0x3e9000ef#32, 0x00a93023#32, 0x00b93423#32, 0x00c93823#32,
  0x04048493#32, 0x02090913#32, 0x00198993#32, 0xdf499863#32, 0x00c0006f#32]
def ownerNl4Code : List (BitVec 32) := [
  0x000042b7#32, 0x5302b303#32, 0xfff30313#32, 0x5262b823#32, 0x6880006f#32]

def stayCode := enterCode ++ returnCode ++ [0xe19fe06f#32]
def moveCode := dispCode ++ freeCode ++ tipCode ++ eighthEntry ++ sharedCode ++ joinEntry ++
  pairSub ++ routeOwnerCode ++ routeStoreCode ++ routeHashCall ++ ownerHoleB2 ++
  [0x00000013#32, 0x00000013#32] ++ ownerNl4Code
theorem stay_length : stayCode.length = 14 := rfl
theorem move_length : moveCode.length = 143 := rfl

structure At (im : Image) : Prop where
  enter : CodeAt im 0x3894 enterCode
  /-- Yukon R-p1: the return block ends (Yukon C18) with `j 0x26e0` at 0x38c8 (`C18.sgTr`, then the walk's put). -/
  ret : CodeAt im 0x38bc (returnCode ++ [0xe19fe06f#32])
  disp : CodeAt im 0x2b40 dispCode
  free : CodeAt im 0x2b4c freeCode
  tip : CodeAt im 0x2c08 tipCode
  eighth : CodeAt im 0x2c3c eighthEntry
  shared : CodeAt im 0x2c40 sharedCode
  join : CodeAt im 0x2ca0 joinEntry
  pair : CodeAt im 0x2cac pairSub
  /-- Yukon R-p1: the put is the walk's copy at 0x3350; its last word jumps to the dispatcher.
  Yukon C18: in K18's form (`C18.put_sg`): x1 = 0x3388, 2 more steps. -/
  put : Packed.PutG im 0x3350 0x3388 7
  hop : CodeAt im 0x3414 hopCode
  /-- Yukon C18: x1 = 0x3388, then `j 0x3350`. -/
  tr : CodeAt im 0x26e0 Sr.C18.sgTr

variable {im : Image} {s t : MachineState} {u pos i j z d n a b l r : Nat}
  {ds : List Nat} {tops : List (Node × Node)} {x y : Node}

theorem linked (stay : CodeAt im 0x3894 stayCode) (move : CodeAt im 0x2b40 moveCode)
    (put : Packed.PutG im 0x3350 0x3388 7) (hop : CodeAt im 0x3414 hopCode)
    (tr : CodeAt im 0x26e0 Sr.C18.sgTr) : At im :=
  ⟨CodeAt.sub stay 0 10 (by decide),CodeAt.sub stay 10 4 (by decide),CodeAt.sub move 0 3 (by decide),
   CodeAt.sub move 3 47 (by decide),
   CodeAt.sub move 50 13 (by decide),CodeAt.sub move 63 1 (by decide),
   CodeAt.sub move 64 24 (by decide),CodeAt.sub move 88 3 (by decide),
   CodeAt.sub move 91 18 (by decide),put,hop,tr⟩

/-- Yukon C18 + P5a: the grid's put from 0x26e0: `sgTr`, then the walk's put (`C18.put_tr`). -/
theorem At.putT (hc : At im) : Sr.C18.PutT im 0x26e0 10 := Sr.C18.put_tr hc.tr hc.put

/-- Yukon R-p2: the paths block's moved words at 0x2b4c. -/
theorem pathBody_at (hc : At im) : CodeAt im 0x2b4c ShrincsGolfCandidate.S2769.Machine.hlpPathBody := by
  have h := CodeAt.sub hc.free 0 47 (by decide)
  have e : (freeCode.drop 0).take 47 = ShrincsGolfCandidate.S2769.Machine.hlpPathBody := by decide
  rw [e] at h
  simpa using h

shrincs_block enterB := symRun {} enterCode 0x3894#64 10
shrincs_block retB := symRun {} (returnCode ++ [0xe19fe06f#32]) 0x38bc#64 4
shrincs_block tipB := symRun {} tipCode 0x2c08#64 13
shrincs_block eighthB := symRun {} eighthEntry 0x2c3c#64 1
shrincs_block sharedB := symRun {} sharedCode 0x2c40#64 24
shrincs_block joinB0 := symRun {} (joinEntry.take 2) 0x2ca0#64 2
shrincs_block joinB1 := symRun {} (joinEntry.drop 2) 0x2ca8#64 1
shrincs_block pairSubB := symRun {} pairSub 0x2cac#64 18

structure Fixed (s : MachineState) : Prop where
  sp : s.getReg .x2 = 0xf90000
  buf : s.getReg .x22 = 0x1000
  radix : s.getReg .x23 = 135
  ret : s.getMem 0xf90078 = 0x38bc

theorem enter_run (hc : At im) (pc : s.pc = 0x3894) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = 0x2d7c ∧ Fixed t ∧ Here t 1 ∧
      MemEqOutside [(0xf90078,0xf90080)] s t := by
  refine ⟨_,symRun_sound enterB hc.enter s pc (by simp [Result.obligs,enterB.res,Oblig.all]),
    rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_⟩
  intro q hq
  change (if q = 0xf90078#64 then 0x38bc else s.getMem q) = _
  rw [if_neg]
  intro h
  subst q
  exact absurd (hq (0xf90078,0xf90080) (by simp)) (by decide)

structure ArgsAt (s : MachineState) (j z n : Nat) (x y : Node) : Prop where
  number : s.getReg .x6 = W j
  index : s.getReg .x7 = W z
  nonce : s.getReg .x28 = W n
  x12 : s.getReg .x12 = nodeLo0 x
  x13 : s.getReg .x13 = nodeLo1 x
  x14 : s.getReg .x14 = W (nodeHiBit x)
  x15 : s.getReg .x15 = nodeLo0 y
  x16 : s.getReg .x16 = nodeLo1 y
  x17 : s.getReg .x17 = W (nodeHiBit y)

def clob : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x19,.x20,.x21,.x24,.x25,.x26,.x28]

private theorem access {a k : Nat} (ha : a%8 = 0) (hk : k%8 = 0)
    (hi : a+k+8 ≤ MEMORY_BYTES) : accessValid (W a + W k) 8 = true := by
  unfold MEMORY_BYTES at hi
  rw [bv_ofNat_add]
  simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
    bv_ofNat_toNat_of_lt (by omega : a+k < 2^64)]
  omega

private theorem top_access (hz : z < 512) {k : Nat} (hk : k%8 = 0) (hi : k ≤ 0xc0030) :
    accessValid ((W z <<< (6 : Nat)) + W k) 8 = true := by
  rw [TopE.shlN]
  exact access (by omega) hk (by unfold MEMORY_BYTES; omega)

theorem tip_run (hc : At im) (pc : s.pc = 0x2c08) (here : Here s i) (hi : i < 1024)
    (cnt : s.getReg .x6 = W j) (idx : s.getMem (W (stateAddr i+16)) = W z)
    (hz : z < 512) (lt : z < tops.length) (top : TopsAt s 0xc0000 tops) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = 0x2c3c ∧
      ArgsAt t j z j (tops.getD z 0).1 (tops.getD z 0).2 ∧
      t.getReg .x24 = W (j+1) ∧ t.getReg .x26 = 0 ∧ RegsPreserved clob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  have zi : s.getMem (s.getReg .x9 + 16#64) = W z := by
    rw [here.row,bv_ofNat_add]; exact idx
  have step := symRun_sound tipB hc.tip s pc (by
    simp only [Result.obligs,tipB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,zi]
    rw [here.row]
    exact ⟨top_access hz (k := 786480) (by decide) (by decide),
      top_access hz (k := 786472) (by decide) (by decide),
      top_access hz (k := 786464) (by decide) (by decide),
      top_access hz (k := 786448) (by decide) (by decide),
      top_access hz (k := 786440) (by decide) (by decide),
      top_access hz (k := 786432) (by decide) (by decide),
      access (a := stateAddr i) (k := 16) (by unfold stateAddr; omega) (by decide)
        (by unfold stateAddr MEMORY_BYTES; omega)⟩)
  obtain ⟨p,q⟩ := top z lt
  refine ⟨_,step,rfl,⟨cnt,zi,cnt,?_,?_,?_,?_,?_,?_⟩,?_,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals
    simp only [Result.toState_getReg,tipB.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,zi,cnt]

  · rw [← p.1, TopE.shlN, BitVec.add_comm, bv_ofNat_add]; rfl
  · rw [← p.2.1, TopE.shlN, bv_ofNat_add, BitVec.add_comm, bv_ofNat_add]; congr 2; omega
  · unfold W; rw [← p.2.2, TopE.shlN, bv_ofNat_add, BitVec.add_comm, bv_ofNat_add]; congr 2; omega
  · rw [← q.1, TopE.shlN, BitVec.add_comm, bv_ofNat_add]; congr 2; omega
  · rw [← q.2.1, TopE.shlN, bv_ofNat_add, BitVec.add_comm, bv_ofNat_add]; congr 2; omega
  · unfold W; rw [← q.2.2, TopE.shlN, bv_ofNat_add, BitVec.add_comm, bv_ofNat_add]; congr 2; omega
  · exact bv_ofNat_add _ _

theorem side_addr (i l : Nat) :
    (W (l+1) <<< (5 : Nat)) + (W i <<< (11 : Nat)) +
        10747896#64 = W (Guard.slot (2*i) l+24) ∧
    (W (l+1) <<< (5 : Nat)) + (W i <<< (11 : Nat)) +
        10748920#64 = W (Guard.slot (2*i+1) l+24) := by
  constructor <;> rw [TopE.shlN,TopE.shlN,bv_ofNat_add,bv_ofNat_add] <;>
    apply congrArg (BitVec.ofNat 64) <;> unfold Guard.slot <;> omega

private theorem slot_access (hi : i < 1024) (hj : j < 32) :
    accessValid (W (Guard.slot i j + 24)) 8 = true := by
  obtain ⟨al,_,up,_⟩ := slot_room hi hj
  unfold W; rw [← bv_ofNat_add]
  exact access al (by decide) (by unfold MEMORY_BYTES; omega)

theorem pairSub_run (hc : CodeAt im 0x2cac pairSub) (pc : s.pc = 0x2cac) {ra : Word}
    (hra : s.getReg .x1 &&& ~~~1#64 = ra) (here : Here s i) (hi : i < 512)
    (cnt : countAt s (stateAddr i) = j) (idx : s.getMem (W (stateAddr i+16)) = W z)
    (hl : s.getReg .x24 = W (l+1)) (hr : s.getReg .x25 = W (r+1))
    (pa : s.getReg .x13 = W (a+24*l)) (pb : s.getReg .x14 = W (b+24*r))
    (al : a%8 = 0) (bl : b%8 = 0) (au : a+24*l+16 ≤ MEMORY_BYTES)
    (bu : b+24*r+16 ≤ MEMORY_BYTES) (ll : l < 32) (rr : r < 32)
    {e f : PEnt} (le : Entry s a (2*i) l e) (re : Entry s b (2*i+1) r f) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = ra ∧ ArgsAt t j z 0 e.v f.v ∧
      t.getReg .x24 = W (l+1) ∧ t.getReg .x25 = W (r+1) ∧ t.getReg .x26 = W (r+1) ∧
      t.getReg .x20 = s.getReg .x20 ∧ RegsPreserved clob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  unfold MEMORY_BYTES at au bu
  have step := symRun_sound pairSubB hc s pc (by
    simp only [Result.obligs,pairSubB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,here.row,here.id,pa,pb,hl,hr]
    rw [(side_addr i l).1,(side_addr i r).2]
    refine ⟨?_,?_,access (a := stateAddr i) (k := 16) (by unfold stateAddr; omega) (by decide)
      (by unfold stateAddr MEMORY_BYTES; omega),slot_access (by omega) rr,slot_access (by omega) ll,
      access (a := b+24*r) (k := 8) (by omega) (by decide) bu,
      access (a := b+24*r) (k := 0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega),
      access (a := a+24*l) (k := 8) (by omega) (by decide) au,
      access (a := a+24*l) (k := 0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega)⟩
    · unfold stateAddr; omega
    · simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        stateAddr,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
  refine ⟨_,step,hra,⟨?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩,hl,hr,hr,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals simp only [Result.toState_getReg,pairSubB.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,here.row,here.id,pa,pb,hl,hr]
  · change (extractWord32 (s.getMem (W (stateAddr i)+24#64)) 0).zeroExtend 64 = _
    rw [bv_ofNat_add,← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [W]
  · rw [bv_ofNat_add]; exact idx
  · exact le.low
  · rw [bv_ofNat_add]; exact le.high
  · rw [(side_addr i l).1]; exact le.bit
  · exact re.low
  · rw [bv_ofNat_add]; exact re.high
  · rw [(side_addr i r).2]; exact re.bit

open CodeW
structure Input (s : MachineState) (pos d : Nat) (ds : List Nat) extends Fixed s where
  word : s.getMem 0x10e0 = W pos
  digit : s.getMem (0x1240 + W (8*d)) = W (ds.getD d 0)
  small : ds.getD d 0 ≤ cap 0 d
  bound : pos < 2^40

def callRegs := [Reg.x1,.x5,.x7,.x10,.x11,.x19,.x20,.x21,.x25,.x28]

private theorem mod_sub_shift {z k : Nat} (hz : z < 512) (hk : k ≤ 3) :
    W z - ((W z >>> k) <<< k) = W z &&& W (2^k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (W z >>> k).toNat = z / 2^k := by
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have h2 : ((W z >>> k) <<< k).toNat = (z / 2^k) * 2^k := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    have : z / 2^k * 2^k ≤ z := Nat.div_mul_le_self z (2^k)
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (W z &&& W (2^k - 1)).toNat = z % 2^k := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod z k
  rw [BitVec.toNat_sub, h2, h3, bv_ofNat_toNat_of_lt (by omega)]
  have hdiv := Nat.div_add_mod z (2^k)
  have hle : z / 2^k * 2^k ≤ z := Nat.div_mul_le_self z (2^k)
  have hcomm : 2^k * (z / 2^k) = z / 2^k * 2^k := Nat.mul_comm _ _
  interval_cases k <;> omega

theorem headers (hd : d < 3) (hz : z < 512) (hn : n < 128) (hp : pos < 2^40) :
    let w := 2^(d+1)
    let ix := (W z &&& W (w-1)) <<< (16 : Nat)
    ix + W (768 + d*2^28) = packHdr0 0 KIND_BGS_GUARD 0 (z%w) d 0 0 ∧
    ix + W (1280 + (d+1)*2^28) + (W n <<< (33 : Nat)) =
      packHdr0 0 KIND_BGS_NODE 0 (z%w) (d+1) n 0 ∧
    W pos + ((W z >>> (d+1)) <<< (48 : Nat)) = W (bgsWord1 pos 0 (z/w)) := by
  intro w ix
  have hw : w ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ 3)
  have ex : W z &&& W (w-1) = W (z%w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by have := Nat.mod_le z w; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod z (d+1)
  have ow : W z >>> (d+1) = W (z/w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by have := Nat.div_le_self z w; omega),Nat.shiftRight_eq_div_pow]
  have hx : z%w < 4096 := by have := Nat.mod_le z w; omega
  unfold ix
  rw [ex,ow,TopE.shlN,TopE.shlN,TopE.shlN,TopE.pack_eq (by decide) (by decide) hx
    (by omega) (by decide),TopE.pack_eq (by decide) (by decide) hx (by omega) hn]
  simp only [W,← BitVec.ofNat_add,KIND_BGS_GUARD,KIND_BGS_NODE,bgsWord1,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt (by have := Nat.div_le_self z w; omega : z/w < 2^16)]
  refine ⟨?_,?_,?_⟩ <;> apply congrArg (BitVec.ofNat 64) <;> omega

theorem call_run (hc : At im) (pc : s.pc = 0x2c40) (h20 : s.getReg .x20 = W (d+1))
    (here : Here s i) (hi : i < 1024)
    (hj : j < 32) (inp : Input s pos d ds) (args : ArgsAt s j z n x y)
    (hd : d < 3) (hz : z < 512) (hn : n < 128) :
    let g := params pos z d (2^(d+1)) ds hi hj
      (inp.small.trans_lt (by interval_cases d <;> decide))
    ∃ t, Steps im s 24 24 t ∧ Merge g i j n t x y ∧
      RegsPreserved callRegs s t ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨gh,mh,word⟩ := headers hd hz hn inp.bound
  have wp : s.getMem (4096 + 224#64) = W pos := inp.word
  have hmod := mod_sub_shift hz (show d+1 ≤ 3 by omega)
  interval_cases d
  · intro g
    refine ⟨_,symRun_sound sharedB hc.shared s pc (by
      simp [Result.obligs,sharedB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
        inp.buf,h20]; decide),⟨⟨here.id,args.number,?_,?_,?_⟩,rfl,rfl,?_,?_,args.x12,args.x13,args.x14,
      args.x15,args.x16,args.x17⟩,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    all_goals simp only [Result.toState_getReg,sharedB.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,inp.buf,args.index,args.nonce,h20,wp]
    · dsimp only [g,params,hdr]
      rw [show (0 + 1) % 18446744073709551616 % 64 = 0 + 1 from rfl, hmod, ← gh,
        BitVec.add_comm (W (0 + 1) <<< 28), BitVec.add_assoc]
      exact congrArg (_ + ·) (by decide)
    · dsimp only [g,params]; decide
    · exact inp.digit
    · dsimp only [g,params]
      rw [show (0 + 1) % 18446744073709551616 % 64 = 0 + 1 from rfl, hmod, ← mh,
        BitVec.add_comm (W (0 + 1) <<< 28), BitVec.add_assoc ((W z &&& _) <<< 16)]
      exact congrArg (· + _) (congrArg (_ + ·) (by decide))
    · exact word
  · intro g
    refine ⟨_,symRun_sound sharedB hc.shared s pc (by
      simp [Result.obligs,sharedB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
        inp.buf,h20]; decide),⟨⟨here.id,args.number,?_,?_,?_⟩,rfl,rfl,?_,?_,args.x12,args.x13,args.x14,
      args.x15,args.x16,args.x17⟩,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    all_goals simp only [Result.toState_getReg,sharedB.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,inp.buf,args.index,args.nonce,h20,wp]
    · dsimp only [g,params,hdr]
      rw [show (1 + 1) % 18446744073709551616 % 64 = 1 + 1 from rfl, hmod, ← gh,
        BitVec.add_comm (W (1 + 1) <<< 28), BitVec.add_assoc]
      exact congrArg (_ + ·) (by decide)
    · dsimp only [g,params]; decide
    · exact inp.digit
    · dsimp only [g,params]
      rw [show (1 + 1) % 18446744073709551616 % 64 = 1 + 1 from rfl, hmod, ← mh,
        BitVec.add_comm (W (1 + 1) <<< 28), BitVec.add_assoc ((W z &&& _) <<< 16)]
      exact congrArg (· + _) (congrArg (_ + ·) (by decide))
    · exact word
  · intro g
    refine ⟨_,symRun_sound sharedB hc.shared s pc (by
      simp [Result.obligs,sharedB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
        inp.buf,h20]; decide),⟨⟨here.id,args.number,?_,?_,?_⟩,rfl,rfl,?_,?_,args.x12,args.x13,args.x14,
      args.x15,args.x16,args.x17⟩,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    all_goals simp only [Result.toState_getReg,sharedB.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,inp.buf,args.index,args.nonce,h20,wp]
    · dsimp only [g,params,hdr]
      rw [show (2 + 1) % 18446744073709551616 % 64 = 2 + 1 from rfl, hmod, ← gh,
        BitVec.add_comm (W (2 + 1) <<< 28), BitVec.add_assoc]
      exact congrArg (_ + ·) (by decide)
    · dsimp only [g,params]; decide
    · exact inp.digit
    · dsimp only [g,params]
      rw [show (2 + 1) % 18446744073709551616 % 64 = 2 + 1 from rfl, hmod, ← mh,
        BitVec.add_comm (W (2 + 1) <<< 28), BitVec.add_assoc ((W z &&& _) <<< 16)]
      exact congrArg (· + _) (congrArg (_ + ·) (by decide))
    · exact word

theorem Input.keep (inp : Input s pos d ds) (gr : RegsPreserved clob s t)
    (mem : ∀ q, t.getMem q = s.getMem q) : Input t pos d ds :=
  ⟨⟨(gr _ (by decide)).trans inp.sp,(gr _ (by decide)).trans inp.buf,
    (gr _ (by decide)).trans inp.radix,(mem _).trans inp.ret⟩,
    (mem _).trans inp.word,(mem _).trans inp.digit,inp.small,inp.bound⟩

structure Produced (s t : MachineState) (i j : Nat) (tip : Bool) (e : PEnt) : Prop where
  pc : t.pc = 0x26e0
  low : t.getReg .x13 = nodeLo0 e.v
  high : t.getReg .x14 = nodeLo1 e.v
  left : t.getReg .x24 = W (record tip j e).li
  right : t.getReg .x25 = W (record tip j e).ri
  tags : (record tip j e).li < 65536 ∧ (record tip j e).ri < 65536
  extra : Extra t i j e
  regs : RegsPreserved clob s t
  mem : MemEqOutside (gArea (Guard.slot i j)) s t

theorem Produced.before {v : MachineState} {tip : Bool} {e : PEnt}
    (h : Produced t v i j tip e) (gr : RegsPreserved clob s t)
    (mem : ∀ q, t.getMem q = s.getMem q) : Produced s v i j tip e :=
  {h with regs := gr.trans h.regs (fun _ x => x) (fun _ x => x)
          mem := fun q hq => (h.mem q hq).trans (mem _)}

variable {tip : Bool}

theorem generate (hc : At im) (blocks : Blocks im) (pc : s.pc = 0x2c40)
    (h20 : s.getReg .x20 = W (d+1))
    (here : Here s i) (hi : i < 1024) (hj : j < 32)
    (inp : Input s pos d ds) (args : ArgsAt s j z n x y)
    (hd : d < 3) (hz : z < 512) (hn : n < 128)
    (left : s.getReg .x24 = W (if tip then j+1 else l+1))
    (right : s.getReg .x26 = W (if tip then 0 else r+1))
    (ll : l < 32) (rr : r < 32) :
    let g := params pos z d (2^(d+1)) ds hi hj
      (inp.small.trans_lt (by interval_cases d <;> decide))
    Amt im s (guardM g n x y >>= fun v => pure (PEnt.mk v.1 l r v.2))
      (24 + (58 + 37*cap 0 d + 4)) fun t e _ m =>
        m = 1+cap 0 d ∧ Produced s t i j tip e := by
  intro g
  obtain ⟨v,run,merge,gv,mv⟩ := call_run hc pc h20 here hi hj inp args hd hz hn
  have act := mergeRun blocks (F := 0xf90000) (ra := 0x38bc) (by unfold Stack; decide)
    merge ((gv _ (by decide)).trans inp.sp) ((mv _).trans inp.ret) rfl hd inp.small
  refine Amt.steps (k1 := 24) (K := 58 + 37*cap 0 d + 4) run le_rfl le_rfl
    (Amt.bind act (Nat.le_add_right _ _) ?_)
  rintro w val k m hk ⟨hm,ret,fr⟩
  have step := symRun_sound retB hc.ret w ret.pc trivial
  have gw : RegsPreserved clob s w := gv.trans fr.regs (by decide) (by decide)
  have last : RegsPreserved clob w (retB.res.toState w) := SymState.regsPreserved rfl w _
  change k ≤ 58 + 37*cap 0 d at hk
  refine (Amt.steps (k1 := 4) (K := 0) step le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨hm,rfl,ret.low,ret.high,(fr.regs _ (by decide)).trans ((gv _ (by decide)).trans left),
    (fr.regs _ (by decide)).trans ((gv _ (by decide)).trans right),?_,⟨ret.bit,ret.mid⟩,
    gw.trans last (fun _ h => h) (fun _ h => h),fun q hq => (fr.mem q hq).trans (mv _)⟩
  cases tip <;> simp [record] <;> omega

theorem eighth_run (hc : At im) (blocks : Blocks im) (pc : s.pc = 0x2c08)
    (here : Here s i) (hi : i < 1024) (hj : j < 32) (inp : Input s pos 2 ds)
    (cnt : s.getReg .x6 = W j) (idx : s.getMem (W (stateAddr i+16)) = W z)
    (hz : z < 512) (lt : z < tops.length) (top : TopsAt s 0xc0000 tops) :
    Amt im s (tipP (ftsCtx pos tops ds) 0 z j) 396 fun t e _ m =>
      m = ftsWeight 0 ∧ Produced s t i j true e := by
  obtain ⟨v,run,pv,args,lv,rv,gv,mv⟩ := tip_run hc pc here hi cnt idx hz lt top
  have stepE := symRun_sound eighthB hc.eighth v pv trivial
  let v1 := eighthB.res.toState v
  have gv1 : RegsPreserved [.x20] v v1 := SymState.regsPreserved rfl v _
  have gr : RegsPreserved clob s v1 := gv.trans gv1 (fun _ x => x) (by decide)
  have mv1 (q : Word) : v1.getMem q = s.getMem q := mv q
  have av1 : ArgsAt v1 j z j (tops.getD z 0).1 (tops.getD z 0).2 :=
    ⟨args.number,args.index,args.nonce,args.x12,args.x13,args.x14,args.x15,args.x16,args.x17⟩
  have h := generate (tip := true) (l := 0) (r := 0) hc blocks rfl rfl (here.keep gr (by decide))
    hi hj (inp.keep gr mv1) av1 (by decide) hz (by omega) lv rv (by decide) (by decide)
  dsimp only [guardM] at h
  rw [bind_assoc] at h
  refine Amt.steps (k1 := 14) (K := 382) (run.trans stepE) le_rfl le_rfl (h.mono le_rfl ?_)
  rintro t e _ _ _ ⟨m,he⟩
  exact ⟨m,he.before gr mv1⟩

theorem join_run (hc : At im) (blocks : Blocks im) (pc : s.pc = 0x2ca0)
    (here : Here s i) (hi : i < 512) (hj : j < 32)
    (inp : Input s pos d ds) (hd : d < 2) (hz : z < 512)
    (hx5 : s.getReg .x5 = W (2-d)) (hx6 : s.getReg .x6 = 3#64)
    (cnt : countAt s (stateAddr i) = j) (idx : s.getMem (W (stateAddr i+16)) = W z)
    (hl : s.getReg .x24 = W (l+1)) (hr : s.getReg .x25 = W (r+1))
    (pa : s.getReg .x13 = W (a+24*l)) (pb : s.getReg .x14 = W (b+24*r))
    (al : a%8 = 0) (bl : b%8 = 0) (au : a+24*l+16 ≤ MEMORY_BYTES)
    (bu : b+24*r+16 ≤ MEMORY_BYTES) (ll : l < 32) (rr : r < 32)
    {L R : PSt} {tl tr : Bool} (left : Bank s a (2*i) tl L.es)
    (right : Bank s b (2*i+1) tr R.es) (ls : l < L.es.length) (rs : r < R.es.length) :
    Amt im s (askP (ftsCtx pos tops ds) (2-d) z L R (l,r)) (107 + 37*cap 0 d)
      fun t e _ m => m = ftsWeight (2-d) ∧ Produced s t i j false e := by
  have st0 := symRun_sound joinB0 (CodeAt.sub hc.join 0 2 (by decide)) s pc trivial
  let u0 := joinB0.res.toState s
  have gu0 : RegsPreserved [.x1,.x20] s u0 := SymState.regsPreserved rfl s _
  have x20_0 : u0.getReg .x20 = W (d+1) := by
    simp only [u0,Result.toState_getReg,joinB0.res,RegFile.get,E.eval,BinOp.eval,hx5,hx6]
    interval_cases d <;> decide
  have ra0 : u0.getReg .x1 &&& ~~~1#64 = 0x2ca8#64 := by
    simp only [u0,Result.toState_getReg,joinB0.res,RegFile.get,E.eval]; decide
  obtain ⟨v,run,pv,args,lv,_,rv,x20_v,gv,mv⟩ :=
    pairSub_run hc.pair rfl ra0 (here.keep gu0 (by decide)) hi cnt idx hl hr pa pb al bl au bu ll rr
      (entryMem (left.entry ls) fun _ => rfl) (entryMem (right.entry rs) fun _ => rfl)
  have st1 := symRun_sound joinB1 (CodeAt.sub hc.join 2 1 (by decide)) v pv trivial
  let w := joinB1.res.toState v
  have gw : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have gr : RegsPreserved clob s w :=
    (gu0.trans gv (by decide) (fun _ x => x)).trans gw (fun _ x => x) (by simp)
  have mem (q : Word) : w.getMem q = s.getMem q := mv q
  have aw : ArgsAt w j z 0 (L.at' l) (R.at' r) :=
    ⟨args.number,args.index,args.nonce,args.x12,args.x13,args.x14,args.x15,args.x16,args.x17⟩
  have act := generate (tip := false) hc blocks rfl ((gw _ (by simp)).trans (x20_v.trans x20_0))
    (here.keep gr (by decide)) (by omega)
    hj (inp.keep gr mem) aw (by omega) hz (by decide) lv rv ll rr
  dsimp only [guardM] at act
  rw [bind_assoc] at act
  rw [show 107 + 37*cap 0 d = 21 + (24+(58+37*cap 0 d+4)) by omega]
  refine Amt.steps (k1 := 21) (K := 24+(58+37*cap 0 d+4)) ((st0.trans run).trans st1) le_rfl le_rfl ?_
  interval_cases d <;> refine act.mono le_rfl ?_ <;>
    rintro t e _ _ _ ⟨m,he⟩ <;> exact ⟨m,he.before gr mem⟩

theorem cost (d : Nat) (hd : d < 3) :
    (if d = 2 then 396 else 107 + 37*cap 0 d) + 61 + 1 + 24 + 14 ≤
      192 + 64 * ftsWeight (2-d) := by
  interval_cases d <;> decide

variable {e : PEnt} {es other : List PEnt} {st : Nat}

theorem Produced.clear (h : Produced s t i j tip e) (hi : i < 1024) (hj : j < 32)
    (a : Nat) (lo : 0x40000 ≤ a) (up : a < 0xa40000) : t.getMem (W a) = s.getMem (W a) := by
  have b := (slot_room hi hj).2.1
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [gArea,gBuf]; omega

theorem rows_keep (hu : 4 ≤ u) (hv : u ≤ 6) (ds : Descriptors u s)
    (eq : ∀ k < 1024, ∀ n, n < 24 ∨ 40 ≤ n ∧ n ≤ 48 →
      t.getMem (W (stateAddr k+n)) = s.getMem (W (stateAddr k+n))) : Descriptors u t := by
  have b := (width hu hv).1
  constructor
  · intro k kl kh
    have same := eq k (by omega)
    have zero := same 0 (by decide)
    rw [Nat.add_zero] at zero
    rw [zero,same 8 (by decide),same 16 (by decide),same 40 (by decide)]
    exact ds.node k kl kh
  · intro k kl kh
    have le : 2^(u+3) ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide) (by omega)
    have same := eq k (by omega)
    obtain ⟨al,up,m,bk,rd⟩ := ds.join k kl kh
    refine ⟨al,up,?_,?_,?_⟩
    · have zero := same 0 (by decide)
      rw [Nat.add_zero] at zero
      rw [zero]; exact m
    · rw [same 8 (by decide)]; exact bk
    · rw [same 48 (by decide)]; exact rd

theorem Produced.rows (h : Produced s t i j tip e) (hi : i < 1024) (hj : j < 32)
    (hu : 4 ≤ u) (hv : u ≤ 6) (ds : Descriptors u s) : Descriptors u t := by
  apply rows_keep hu hv ds
  intro k hk n hn
  exact h.clear hi hj (stateAddr k+n) (by unfold stateAddr; omega) (by unfold stateAddr; omega)

theorem Produced.bank (h : Produced s t i es.length tip e) (hi : i < 1024)
    (hj : es.length < 32) (lo : 0x700000 ≤ a) (up : a+24*es.length ≤ 0x9e0000)
    (save : Bank s a i tip es) : Bank t a i tip es := by
  constructor
  · have eq : Eqr s t a (a+24*es.length) :=
      fun q l r => h.clear hi hj q (by omega) (by omega)
    exact (payload_of_mem eq).entries (by simp) save.data
  · intro k hk
    have dis := slot_sep (i := i) (k := i) (hk.trans hj) hj (by simp; omega)
    have lo' := (slot_room hi (hk.trans hj)).2.1
    have up' := (slot_room hi (hk.trans hj)).2.2.1
    have mem (n : Nat) (hn : n ≤ 24) :
        t.getMem (W (Guard.slot i k+n)) = s.getMem (W (Guard.slot i k+n)) := by
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [gArea,gBuf]; omega
    obtain ⟨bit,mid⟩ := save.aux k hk
    refine ⟨(mem 24 (by decide)).trans bit,(mem 0 (by decide)).trans mid.1,?_,?_⟩
    · rw [← mid.2.1,W,bv_ofNat_add _ 8]; exact mem 8 (by decide)
    · rw [← mid.2.2,W,bv_ofNat_add _ 16]; exact mem 16 (by decide)

theorem publish (hc : At im) (hu : 4 ≤ u) (hv : u ≤ 6)
    (hd : u ≤ d) (high : d < u+3) (hz : z < 2^d) (desc : Descriptors u s)
    (len : es.length = st/2) (dl : other.length = (st+1)/2)
    (le : es.length < fLimit u (d+1)) (ld : other.length ≤ fLimit u (d+1))
    (sp : s.getReg .x2 = 0xf90000) :
    let p := 2^d+z
    let j := 2*p+st%2
    let eb := (plan u).entry j
    let ob := (plan u).entry (2*p+(1-st%2))
    let b := (plan u).bucket p
    Here s j → countAt s (stateAddr j) = es.length →
    Bank s eb j tip es → Queues s b 1 (st%2) eb es es.length →
    Queues s b 1 (1-st%2) ob other other.length → Produced s t j es.length tip e →
    ∃ v k, (k = 7 ∨ k = 13) ∧ Steps im t (35+k+13) (47+k+13) v ∧
      v.pc = 0x2d7c ∧ Here v p ∧ RegsPreserved (.x8 :: .x9 :: .x29 :: clob) s v ∧
      countAt v (stateAddr j) = es.length+1 ∧
      extractWord32 (v.getMem (W (stateAddr j+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr j+24))) 1 ∧
      Bank v eb j tip (es++[e]) ∧ Queues v b 1 (st%2) eb (es++[e]) (es.length+1) ∧
      Queues v b 1 (1-st%2) ob other other.length ∧ countAt v (stateAddr p) = countAt s (stateAddr p) ∧
      Cursor (plan u) v p (st+1) (putPairs 1 st (es++[e]) other) ∧
      MemEqOutside ((gArea (Guard.slot j es.length)) ++
        [(stateAddr j+24,stateAddr j+32),(stateAddr p+24,stateAddr p+40),
         (eb,eb+24*(es.length+1)),(b,b+8)]) s v := by
  intro p j eb ob b here count bank q o out
  have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+2 ≤ u+4)).trans (width hu hv).1
  rw [pow_succ,pow_succ] at pow
  have hj : j < 1024 := by unfold j p; omega
  have lim := (sizes hu hv (by omega : d+1 < u+4)).2.2.2.1 (by omega)
  have he : es.length < 32 := by omega
  have slab (side : Nat) (hs : side < 2) :
      let a := (plan u).entry (2*p+side)
      0x700000 ≤ a ∧ a+24*fLimit u (d+1) ≤ 0x9e0000 := by
    dsimp only [p]
    rw [(child hz hs).1]
    have r := room hu hv (by omega : d+1 < u+4) (by rw [pow_succ]; omega : 2*z+side < 2^(d+1))
    exact ⟨r.2.1,r.2.2.2.2.2.2.1 (by omega)⟩
  have el : 0x700000 ≤ eb ∧ eb+24*fLimit u (d+1) ≤ 0x9e0000 := slab _ (by omega)
  have ol : 0x700000 ≤ ob ∧ ob+24*fLimit u (d+1) ≤ 0x9e0000 := slab _ (by omega)
  obtain ⟨_,_,_,ba,bl,_,_,bh⟩ := room hu hv (by omega : d < u+4) hz
  have bb : b = buf u d z := (at_level u hz).2.1
  rw [← bb] at ba bl bh
  rw [show fMod u d = 1 by unfold fMod; split_ifs <;> omega] at bh
  have keep := out.clear hj he
  have eq (a : Nat) (ha : a < 1024) := keep (stateAddr a+24)
    (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  have next := here.keep out.regs (by decide)
  -- Yukon C18: `sgTr` at 0x26e0 (x1 = 0x3388), then the walk's put at 0x3350 (`At.putT`); the dispatcher sends
  -- the grid (sp 0xf90000) to 0x2d7c
  obtain ⟨w,k,hk,step,pw,gw,hw,cw,sel,mem,bw,qw,ow,ca,cur⟩ := guard_put hc.putT out.pc
    hu hv hd high hz (out.rows hj he hu hv desc) len dl le ld next.base out.low out.high
    out.left out.right out.tags next.id next.row (by rw [countAt,eq _ hj]; exact count)
    (out.bank (a := eb) hj he el.1 (by omega) bank) out.extra
    (q.stage ba (by unfold MEMORY_BYTES; omega) (by omega) (by omega)
      (fun a h => keep a (by omega) (by omega)))
    (o.stage ba (by unfold MEMORY_BYTES; omega) (by omega) (by omega)
      (fun a h => keep a (by omega) (by omega)))
  have spw : (w.getReg .x2).toNat < 0xf91000 := by
    rw [gw _ (by decide),out.regs _ (by decide),sp]; decide
  obtain ⟨v,back,pc,gv,mv⟩ := disp_grid hc.hop hc.disp pw spw
  have st3 := step.trans back
  rw [show 35+10+k+3 = 35+k+13 by omega,show 47+10+k+3 = 47+k+13 by omega] at st3
  refine ⟨v,k,hk,st3,pc,
    ⟨(gv _ (by decide)).trans hw.id,(gv _ (by decide)).trans hw.row,(gv _ (by decide)).trans hw.base⟩,
    ?_,?_,?_,⟨bw.data.same mv,?_⟩,qw.same mv,ow.same mv,?_,cur.same mv,?_⟩
  · intro a ha
    exact ((out.regs.trans gw (c := .x8 :: .x9 :: .x29 :: clob) (by decide) (by decide)).trans gv
      (by decide) (by decide) :
      RegsPreserved (.x8 :: .x9 :: .x29 :: clob) s v) a ha
  · unfold countAt; rw [mv]; exact cw
  · rw [mv,sel,eq _ hj]
  · intro a ha
    obtain ⟨bit,mid⟩ := bw.aux a ha
    exact ⟨(mv _).trans bit,(mv _).trans mid.1,(mv _).trans mid.2.1,(mv _).trans mid.2.2⟩
  · unfold countAt; rw [mv,← eq p (by unfold p; omega)]; exact ca
  · intro a ha
    rw [mv,mem,out.mem]
    · exact fun r hr => ha r (List.mem_append_left _ hr)
    · exact fun r hr => ha r (List.mem_append_right _ hr)

structure Env (s : MachineState) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat) : Prop where
  lo : 4 ≤ u
  hi : u ≤ 6
  desc : Descriptors u s
  args : ∀ d < 3, Input s pos d ds
  top : TopsAt s 0xc0000 tops
  length : tops.length = fTips u

theorem Env.at_node (h : Env s u pos tops ds) (hd : d < u+4) (hz : z < 2^d) :
    let i := 2^d+z
    i < 2^(u+4) ∧ i < 1024 ∧
    s.getMem (W (stateAddr i+16)) = W z ∧ s.getMem (W (stateAddr i+40)) = W (u+3-d) := by
  intro i
  have b := (width h.lo h.hi).1
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_succ] at e
  have hi : i < 2^(u+4) := by unfold i; omega
  have node := (h.desc.node i (by unfold i; omega) hi).2.2
  have lg : i.log2 = d := level hz
  rw [lg,show i-2^d = z by unfold i; omega] at node
  exact ⟨hi,by omega,node⟩

theorem Env.eighth (h : Env s u pos tops ds) (hc : At im) (blocks : Blocks im)
    (pc : s.pc = 0x2c08) (hz : z < 2^(u+3)) (here : Here s (2^(u+3)+z))
    (cnt : s.getReg .x6 = W j) (hj : j < fLimit u (u+3)) (tree lf : Nat) :
    Amt im s (tipP (upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf) 0 z j) 396
      fun t e _ m => m = ftsWeight 0 ∧ Produced s t (2^(u+3)+z) j true e := by
  obtain ⟨_,hi,idx,_⟩ := h.at_node (by omega) hz
  obtain ⟨b,tips,_⟩ := width h.lo h.hi
  rw [show u+4 = u+3+1 by omega,pow_succ] at b
  have small := (sizes h.lo h.hi (by omega : u+3 < u+4)).2.2.2.1 (by omega)
  have eq : tipP (upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf) 0 z j =
      tipP (ftsCtx pos tops ds) 0 z j := by
    simp only [tipP,upCtx,if_neg (by omega : ¬ 0 = u+3)]
  rw [eq]
  exact eighth_run hc blocks pc here hi (by omega) (h.args 2 (by decide)) cnt idx (by omega)
    (by rw [h.length,← tips]; exact hz) h.top

theorem Env.join (h : Env s u pos tops ds) (hc : At im) (blocks : Blocks im)
    (pc : s.pc = 0x2ca0) (hd : d < 2) (hz : z < 2^(u+d+1))
    (hx5 : s.getReg .x5 = W (2-d)) (hx6 : s.getReg .x6 = 3#64)
    (hl : s.getReg .x24 = W (l+1)) (hr : s.getReg .x25 = W (r+1))
    {L R : PSt} {tl tr : Bool} (ls : l < L.es.length) (rs : r < R.es.length)
    (ll : L.es.length ≤ fLimit u (u+d+1+1)) (rr : R.es.length ≤ fLimit u (u+d+1+1))
    (hj : j < fLimit u (u+d+1)) (tree lf : Nat) :
    let i := 2^(u+d+1)+z
    let a := (plan u).entry (2*i)
    let b := (plan u).entry (2*i+1)
    Here s i → countAt s (stateAddr i) = j →
    s.getReg .x13 = W (a+24*l) → s.getReg .x14 = W (b+24*r) →
    Bank s a (2*i) tl L.es → Bank s b (2*i+1) tr R.es →
    Amt im s (askP (upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf) (2-d) z L R (l,r))
      (107+37*CodeW.cap 0 d) fun t e _ m => m = ftsWeight (2-d) ∧ Produced s t i j false e := by
  intro i a b here cnt pa pb left right
  obtain ⟨_,_,idx,_⟩ := h.at_node (by omega) hz
  have hi : i < 512 := by
    have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u+d+1+1+1 ≤ u+4)).trans
      (width h.lo h.hi).1
    rw [pow_succ,pow_succ] at lim
    unfold i; omega
  have small := (sizes h.lo h.hi (by omega : u+d+1 < u+4)).2.2.2.1 (by omega)
  have next := (sizes h.lo h.hi (by omega : u+d+1+1 < u+4)).2.2.2.1 (by omega)
  have slab (side : Nat) (hs : side < 2) :
      let p := (plan u).entry (2*i+side)
      p%8 = 0 ∧ p+24*fLimit u (u+d+1+1) ≤ MEMORY_BYTES := by
    dsimp only [i]
    rw [(child hz hs).1]
    have r := room h.lo h.hi (by omega : u+d+1+1 < u+4)
      (by rw [pow_succ]; omega : 2*z+side < 2^(u+d+1+1))
    have := r.2.2.2.2.2.2.1 (by omega)
    exact ⟨r.1,by unfold MEMORY_BYTES; omega⟩
  have A : a%8 = 0 ∧ a+24*fLimit u (u+d+1+1) ≤ MEMORY_BYTES := slab 0 (by decide)
  have B : b%8 = 0 ∧ b+24*fLimit u (u+d+1+1) ≤ MEMORY_BYTES := slab 1 (by decide)
  have eq : askP (upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf) (2-d) z L R (l,r) =
      askP (ftsCtx pos tops ds) (2-d) z L R (l,r) := by
    simp only [askP,upCtx,if_neg (by omega : ¬ 2-d = u+3)]
  rw [eq]
  exact join_run hc blocks pc here hi (by omega) (h.args d (by omega)) hd
    (by unfold i at hi; omega) hx5 hx6 cnt idx hl hr pa pb A.1 B.1
    (by omega) (by omega) (by omega) (by omega) left right ls rs

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Walk

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def heightCode := [0x0284b383#32,0xfc039ae3#32]
def jumpTip := [0xe5dff06f#32]
def merkleCode := [0x0006b603#32,0x0086b683#32,0x00073783#32,0x00873803#32,
  0x0104b383#32,0x01039393#32,0x60038393#32,0xffc28293#32,0x01c29293#32,
  0x00538533#32,0x0e0b3583#32,0xf35ff06f#32]
def rootCode := [0x00100313#32,0x12640c63#32]
def testCode := [0x0284b283#32,0x00300313#32,0xe062e6e3#32]
def upperCode := [0xf0629ce3#32]
def pairCall := [0xe11ff0ef#32]
def ownerJump := [0xe55ff06f#32]
def ownerCode := Walk.routeOwnerCode
def storeCode := Walk.routeStoreCode
def prepBodyD : List (BitVec 32) := [
  0x03975313#32, 0x00779793#32, 0x0067e7b3#32, 0x08700393#32, 0x0277f7b3#32, 0x00771713#32,
  0x00775713#32, 0x03979313#32, 0x00676733#32, 0x0077d793#32, 0x00d83023#32, 0x00e83423#32,
  0x00f83823#32, 0x00008067#32]
def twinsBonext : List (BitVec 32) := [0x01858593#32, 0x02060613#32, 0x4340006f#32]
def twinsBg3 : List (BitVec 32) := [0x018a3303#32, 0xfff30313#32, 0xa9dff06f#32]

def code := lookCode ++ downCode ++ gateCode ++ heightCode ++ jumpTip ++ merkleCode ++
  ShrincsGolfCandidate.S2769.Machine.hlpMuladd ++ [0x4f9012ef#32] ++ popCode ++ [0x05c0006f#32] ++
  prepBodyD ++ twinsBonext ++ twinsBg3 ++ [0x00000013#32, 0x00000013#32] ++
  rootCode ++ testCode ++ upperCode ++ pairCall ++ ownerJump ++
  ShrincsGolfCandidate.S2769.Machine.CODE_run_chain ++ List.replicate 25 19

theorem length : code.length = 144 := rfl

structure At (im : Image) : Prop where
  look : CodeAt im 0x2d7c lookCode
  down : CodeAt im 0x2d84 downCode
  gate : CodeAt im 0x2d98 gateCode
  childCall : CodeAt im 0x2e1c [0x4f9012ef#32]
  childSub : CodeAt im 0x4b14 childPairSub
  pop : CodeAt im 0x2e20 popCode
  popJump : CodeAt im 0x2e28 [0x05c0006f#32]
  height : CodeAt im 0x2da4 heightCode
  tip : CodeAt im 0x2dac jumpTip
  merkle : CodeAt im 0x2db0 merkleCode
  root : CodeAt im 0x2e84 rootCode
  test : CodeAt im 0x2e8c testCode
  upper : CodeAt im 0x2e98 upperCode
  pairCall : CodeAt im 0x2e9c pairCall
  ownerJump : CodeAt im 0x2ea0 ownerJump
  pair : CodeAt im 0x2cac Walk.pairSub
  owner : CodeAt im 0x2cf4 ownerCode
  store : CodeAt im 0x2d10 storeCode
  hash : HashG im 0x2d30 0x26e0
  hole : CodeAt im 0x2de0 ShrincsGolfCandidate.S2769.Machine.hlpMuladd

variable {im : Image} {s t : MachineState} {u pos i j z d n a b l r k st : Nat}
  {ds : List Nat} {tops : List (Node × Node)} {x y : Node}
  {p : Nat × Nat} {q : List (Nat × Nat)}

shrincs_block heightB := symRun {} heightCode 0x2da4#64 2
shrincs_block tipB := symRun {} jumpTip 0x2dac#64 1
shrincs_block rootB := symRun {} rootCode 0x2e84#64 2
shrincs_block testB := symRun {} testCode 0x2e8c#64 3
shrincs_block upperB := symRun {} upperCode 0x2e98#64 1
shrincs_block pairCallB := symRun {} pairCall 0x2e9c#64 1
shrincs_block ownerJumpB := symRun {} ownerJump 0x2ea0#64 1
shrincs_block merkleB := symRun {} merkleCode 0x2db0#64 12
shrincs_block ownerB := symRun {} ownerCode 0x2cf4#64 7
shrincs_block storeB := symRun {} storeCode 0x2d10#64 8

theorem height_run (hc : At im) (pc : s.pc = 0x2da4) (hi : i < 1024) (here : Here s i)
    (ht : s.getMem (W (stateAddr i+40)) = W k) (hk : k < 10) :
    ∃ t, Steps im s (if k = 0 then 3 else 2) (if k = 0 then 3 else 2) t ∧
      t.pc = (if k = 0 then 0x2c08 else 0x2d7c) ∧ RegsPreserved [.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_sound heightB hc.height s pc (by
    simp only [Result.obligs,heightB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,here.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := heightB.res.toState s
  have pv : v.pc = if k = 0 then 0x2dac else 0x2d7c := by
    change (if s.getMem (s.getReg .x9+40#64) != 0#64 then 0x2d7c#64 else 0x2dac#64) = _
    rw [here.row,bv_ofNat_add,ht]
    have eq : W k = 0#64 ↔ k = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h : k = 0
    · subst k; rfl
    · simp [mt eq.mp h,h]
  by_cases h : k = 0
  · rw [if_pos h] at pv
    simp only [if_pos h]
    exact ⟨_,step.trans (symRun_sound tipB hc.tip v pv trivial),rfl,
      by intro r hr; cases r <;> first | rfl | simp at hr,fun _ => rfl⟩
  · simp only [if_neg h] at pv ⊢
    exact ⟨_,step,pv,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem descend (hc : At im) (pc : s.pc = 0x2d7c) (hu : 4 ≤ u) (hv : u ≤ 6)
    (desc : Descriptors u s) (il : 1 ≤ i) (ih : i < 2^(u+3)) (here : Here s i)
    (cur : Cursor (plan u) s i st []) :
    let j := 2*i+st%2
    let n := countAt s (stateAddr j)
    let k := u+3-j.log2
    ∃ t c, c ≤ 13 ∧ Steps im s c c t ∧ Here t j ∧
      RegsPreserved [.x6,.x7,.x8,.x9] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (if n < (plan u).capacity j then
        t.pc = (if k = 0 then 0x2c08 else 0x2d7c) ∧ t.getReg .x6 = W n
      else t.pc = 0x2fbc) := by
  intro j n k
  have bound := (width hu hv).1
  have jh : j < 2^(u+4) := by rw [pow_succ]; unfold j; omega
  have jl : 1 ≤ j := by unfold j; omega
  obtain ⟨cap,_,_,ht⟩ := desc.node j jl jh
  obtain ⟨v,r1,pv,_,gv,mv⟩ := look_at hc.look s pc (by unfold j at jh; omega) here cur
  rw [if_pos rfl] at pv
  obtain ⟨w,r2,pw,hw,gw,mw⟩ := down_at hc.down v pv (st := st) (by unfold j at jh; omega)
    (here.keep gv (by decide)) (by rw [mv,cur.1]; omega)
  have mem (a : Word) : w.getMem a = s.getMem a := (mw a).trans (mv a)
  obtain ⟨y,r3,py,cy,gy,my⟩ := gate_at hc.gate w pw (n := n) (cap := (plan u).capacity j)
    (by change j < 2048; omega) hw (by unfold countAt; rw [mem]; rfl) (by rw [mem]; exact cap)
  have g : RegsPreserved [.x6,.x7,.x8,.x9] s y :=
    (gv.trans gw (by decide) (by decide) : RegsPreserved [.x6,.x8,.x9] s w).trans gy
      (by decide) (by decide)
  have h := hw.keep gy (by decide)
  split
  next ok =>
    rw [if_pos ok] at py
    obtain ⟨t,run,pt,gt,mt⟩ := height_run hc py (k := k) (by change j < 1024; omega) h
      (by rw [my,mem]; exact ht) (by unfold k; omega)
    exact ⟨_,_,by split <;> decide,((r1.trans r2).trans r3).trans run,h.keep gt (by decide),
      g.trans gt (by decide) (by decide),fun a => (mt a).trans ((my a).trans (mem a)),pt,
      (gt _ (by decide)).trans cy⟩
  next full =>
    rw [if_neg full] at py
    exact ⟨_,_,by decide,(r1.trans r2).trans r3,h,g,fun a => (my a).trans (mem a),py⟩

theorem slab (hu : 4 ≤ u) (hv : u ≤ 6) (jl : 2 ≤ j) (jh : j < 2^(u+4)) :
    let a := (plan u).entry j
    a%8 = 0 ∧ 0x700000 ≤ a ∧ a+24*(plan u).capacity j ≤ 0x9e0000 ∧
      (plan u).capacity j ≤ 10260 := by
  obtain ⟨hd,hz,eq⟩ := index (by omega : 1 ≤ j) jh
  have nz : j.log2 ≠ 0 := by intro e; rw [e] at hz eq; simp at hz eq; omega
  have h := room hu hv hd hz
  exact ⟨h.1,h.2.1,h.2.2.2.2.2.2.1 nz,(sizes hu hv hd).2.2.1 nz⟩

theorem pop (hc : At im) (pc : s.pc = 0x2e20) (hu : 4 ≤ u) (hv : u ≤ 6)
    (il : 1 ≤ i) (ih : i < 2^(u+3)) (here : Here s i) (cur : Cursor (plan u) s i st (p::q))
    {tip : Bool} {es : List PEnt} :
    let j := 2*i+st%2
    let idx := if st%2 = 1 then p.2 else p.1
    Saved s ((plan u).entry j) tip es → es.length ≤ (plan u).capacity j → idx < es.length →
    s.getReg .x29 = W ((plan u).entry j+24*idx) →
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2e84 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor (plan u) t i st q := by
  intro j idx saved le lt ptr
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  obtain ⟨ha,lo,up,_⟩ := slab hu hv (by unfold j; omega : 2 ≤ j) (by rw [pow_succ]; unfold j; omega)
  obtain ⟨u',r1,p1,g1,m1,c1⟩ :=
    pop_run hc.pop s pc (stateAddr i) ((plan u).entry j) ((st+1)%2) ((st-1)/2)
      (by unfold stateAddr; omega) (by unfold stateAddr; omega) ha lo (es.mapIdx (record tip))
      (by rw [List.length_mapIdx]; unfold MEMORY_BYTES; omega) p q saved cur here.row idx
      (by unfold idx; split <;> split <;> first | rfl | omega) (by rw [List.length_mapIdx]; exact lt) ptr
  have r2 := jal0_step hc.popJump (off := 0x5c) rfl (by decide : (0x2e28#64 : Word) + signExtend21 0x5c = 0x2e84#64) u' p1
  exact ⟨u'.setPC 0x2e84,r1.trans r2,rfl,g1,m1,(show Cursor (plan u) u' i st q from c1).same (fun _ => rfl)⟩

def changed := [Reg.x5,.x6,.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31]

structure Taken (s t : MachineState) (u i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) : Prop where
  here : Here t i
  left : t.getReg .x24 = W (p.1+1)
  right : t.getReg .x25 = W (p.2+1)
  addrL : t.getReg .x13 = W ((plan u).entry (2*i)+24*p.1)
  addrR : t.getReg .x14 = W ((plan u).entry (2*i+1)+24*p.2)
  regs : RegsPreserved changed s t
  mem : MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t
  tail : Cursor (plan u) t i st q

theorem take (hc : At im) (pc : s.pc = 0x2d7c) (hu : 4 ≤ u) (hv : u ≤ 6)
    (desc : Descriptors u s) (il : 1 ≤ i) (ih : i < 2^(u+3)) (here : Here s i)
    (cur : Cursor (plan u) s i st (p::q))
    {tl tr : Bool} {L R : List PEnt}
    (cl : countAt s (stateAddr (2*i)) = L.length) (cr : countAt s (stateAddr (2*i+1)) = R.length)
    (ll : L.length = (st+1)/2) (lr : R.length = st/2)
    (sl : Saved s ((plan u).entry (2*i)) tl L) (sr : Saved s ((plan u).entry (2*i+1)) tr R)
    (bl : L.length ≤ (plan u).capacity (2*i)) (br : R.length ≤ (plan u).capacity (2*i+1))
    (lt : p.1 < L.length ∧ p.2 < R.length) :
    ∃ t n, n ≤ 29 ∧ Steps im s n n t ∧ t.pc = 0x2e84 ∧ Taken s t u i st p q := by
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  obtain ⟨v,rv,pv,num,gv,mv⟩ := look_at hc.look s pc (by omega) here cur
  rw [if_neg (by simp)] at pv
  rw [show headAt s i = headAt v i by unfold headAt; rw [mv]] at num
  have hv' := here.keep gv (by decide)
  have hpair := childPairSub_call (site := 0x2e1c) (sub := 0x4b14) (w := 0x4f9012ef#32) (off := 0x1cf8)
    hc.childCall rfl (by decide) (by decide) hc.childSub
  obtain ⟨z,a,ha,rz,pz,x24,x25,left,right,ptr,gz,mz⟩ :=
    hpair v pv (d := plan u) (p := p) (by omega) hv' (cur.same mv) num
      (by unfold countAt; rw [mv]; exact cl.trans ll)
      (by unfold countAt; rw [mv]; exact cr.trans lr)
      (by rw [mv]; exact (desc.node _ (by omega) (by rw [pow_succ]; omega)).2.1)
      (by rw [mv]; exact (desc.node _ (by omega) (by rw [pow_succ]; omega)).2.1)
      (by omega)
  have mem (a : Word) : z.getMem a = s.getMem a := (mz a).trans (mv a)
  have hz := hv'.keep gz (by decide)
  have finish : ∃ t, Steps im z 3 3 t ∧ t.pc = 0x2e84 ∧ RegsPreserved [.x29] z t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] z t ∧ Cursor (plan u) t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · apply pop hc pz hu hv il ih hz (cur.same mem) (tip := tl) (es := L)
      all_goals simp only [e,Nat.add_zero,Nat.zero_ne_one,ite_false] at ptr ⊢
      exacts [sl.same mem,bl,lt.1,ptr]
    · apply pop hc pz hu hv il ih hz (cur.same mem) (tip := tr) (es := R)
      all_goals simp only [e,ite_true] at ptr ⊢
      exacts [sr.same mem,br,lt.2,ptr]
  obtain ⟨t,rt,pt,gt,mt,tail⟩ := finish
  have h : RegsPreserved changed s z := gv.trans gz (by decide) (by decide)
  exact ⟨t,_,by show 2+a+3 ≤ 29; omega,(rv.trans rz).trans rt,pt,
    hz.keep gt (by decide),(gt _ (by decide)).trans x24,(gt _ (by decide)).trans x25,
    (gt _ (by decide)).trans left,(gt _ (by decide)).trans right,
    h.trans gt (by decide) (by decide),fun a ha => (mt a ha).trans (mem a),tail⟩

def target (i k : Nat) : Word :=
  if i = 1 then 0x2fc0 else if k < 3 then 0x2ca0 else if k = 3 then 0x2e9c else 0x2db0

theorem branch (hc : At im) (pc : s.pc = 0x2e84) (hi : i < 512) (here : Here s i)
    (ht : s.getMem (W (stateAddr i+40)) = W k) (hk : k < 10) :
    ∃ t c, c ≤ 6 ∧ Steps im s c c t ∧ t.pc = target i k ∧
      (i ≠ 1 → t.getReg .x5 = W k ∧ t.getReg .x6 = 3#64) ∧ RegsPreserved [.x5,.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_sound rootB hc.root s pc trivial
  let v := rootB.res.toState s
  have pv : v.pc = if i = 1 then 0x2fc0 else 0x2e8c := by
    change (if s.getReg .x8 == 1#64 then 0x2fc0#64 else 0x2e8c#64) = _
    have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
      rw [here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    simp [eq]
  have gv : RegsPreserved [.x5,.x6] s v := SymState.regsPreserved rfl s _
  by_cases root : i = 1
  · rw [if_pos root] at pv
    exact ⟨_,2,by decide,r1,by rw [target,if_pos root]; exact pv,fun h => absurd root h,gv,fun _ => rfl⟩
  rw [if_neg root] at pv
  have row : v.getReg .x9 = W (stateAddr i) := here.row
  have r2 := symRun_sound testB hc.test v pv (by
    simp only [Result.obligs,testB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let w := testB.res.toState v
  have val : w.getReg .x5 = W k := by
    change v.getMem (v.getReg .x9+40#64) = _
    rw [row,bv_ofNat_add]; exact ht
  have val6 : w.getReg .x6 = 3#64 := rfl
  have pw : w.pc = if k < 3 then 0x2ca0 else 0x2e98 := by
    change (if (w.getReg .x5).ult 3#64 then 0x2ca0#64 else 0x2e98#64) = _
    simp [val,BitVec.ult,W,Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega)]
  have gw : RegsPreserved [.x5,.x6] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved [.x5,.x6] s w := gv.trans gw (by decide) (by decide)
  by_cases guard : k < 3
  · rw [if_pos guard] at pw
    exact ⟨_,5,by decide,r1.trans r2,by rw [target,if_neg root,if_pos guard]; exact pw,
      fun _ => ⟨val,val6⟩,g,fun _ => rfl⟩
  rw [if_neg guard] at pw
  have r3 := symRun_sound upperB hc.upper w pw trivial
  refine ⟨_,6,le_rfl,(r1.trans r2).trans r3,?_,fun _ => ⟨val,val6⟩,?_,fun _ => rfl⟩
  · rw [target,if_neg root,if_neg guard]
    change (if w.getReg .x5 != 3#64 then 0x2db0#64 else 0x2e9c#64) = _
    rw [val]
    interval_cases k <;> rfl
  · intro r hr
    cases r <;> exact g _ hr

theorem Taken.route (h : Taken s t u i st p q) (hc : At im) (pc : t.pc = 0x2e84)
    (hi : i < 512) (ht : s.getMem (W (stateAddr i+40)) = W k) (hk : k < 10) :
    ∃ v c, c ≤ 6 ∧ Steps im t c c v ∧ v.pc = target i k ∧
      (i ≠ 1 → v.getReg .x5 = W k ∧ v.getReg .x6 = 3#64) ∧ Taken s v u i st p q := by
  have height : t.getMem (W (stateAddr i+40)) = W k := by
    rw [h.mem,ht]
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp
  obtain ⟨v,c,le,run,pv,kind,g,m⟩ := branch hc pc hi h.here height hk
  exact ⟨v,c,le,run,pv,kind,h.here.keep g (by decide),(g _ (by decide)).trans h.left,
    (g _ (by decide)).trans h.right,(g _ (by decide)).trans h.addrL,
    (g _ (by decide)).trans h.addrR,h.regs.trans g (by decide) (by decide),
    fun a ha => (m a).trans (h.mem a ha),h.tail.same m⟩

open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

structure Payload (s : MachineState) (kind z h word : Nat) (x y : Node) : Prop where
  header : s.getReg .x10 = packHdr0 0 kind 0 z h 0 (hiMaskOf [x,y])
  address : s.getReg .x11 = W word
  x0 : s.getReg .x12 = nodeLo0 x
  x1 : s.getReg .x13 = nodeLo1 x
  y0 : s.getReg .x15 = nodeLo0 y
  y1 : s.getReg .x16 = nodeLo1 y

theorem store (hc : At im) (pc : s.pc = 0x2d10) (base : s.getReg .x22 = 0x1000)
    {kind h word : Nat} (args : Payload s kind z h word x y) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = 0x2d30 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(0x1000,0x1040)] s t ∧
      Packet t (wireCircuit 1 le_rfl kind 0 word z h 0 [x,y]) := by
  have step := symRun_sound storeB hc.store s pc (by
    simp [Result.obligs,storeB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
  refine ⟨_,step,rfl,?_,?_,_,rfl,?_⟩
  · intro r; cases r <;> rfl
  · intro a ha
    have ne (v : Word) (hv : 4096 ≤ v.toNat ∧ v.toNat < 4160) : a ≠ v := by
      intro eq; subst a
      exact absurd hv (by have := ha (0x1000,0x1040) (by simp); omega)
    simp [Result.toState,SymState.toState_getMem,storeB.res,memEval,Addr.eval,E.eval,
      base]
    repeat' rw [if_neg (ne _ (by decide))]
  · intro j hj
    interval_cases j <;> simp [Result.toState,SymState.toState_getMem,storeB.res,memEval,
      Addr.eval,E.eval,base,nodesPayloadWord,args.header,args.address,
      args.x0,args.x1,args.y0,args.y1]

theorem owner_header (x y : Node) :
    ((W (nodeHiBit x) + (W (nodeHiBit y) <<< (1 : Nat))) <<< (40 : Nat)) + 1280#64 =
      packHdr0 0 KIND_BGS_NODE 0 0 0 0 (hiMaskOf [x,y]) := by
  rw [hiMaskOf_pair,TopE.shlN,← BitVec.ofNat_add,TopE.shlN]
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  simp only [packHdr0,KIND_BGS_NODE,Nat.mod_eq_of_lt (by omega : nodeHiBit x+2*nodeHiBit y < 2^24)]
  change W _ + W 1280 = _
  rw [← BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem word (hz : z < 512) (hp : pos < 2^40) :
    W pos + (W z <<< (48 : Nat)) = W (bgsWord1 pos 0 z) := by
  rw [TopE.shlN,← BitVec.ofNat_add]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt (by omega : z < 2^16)]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem owner (hc : At im) (pc : s.pc = 0x2cf4) (base : s.getReg .x22 = 0x1000)
    (addr : s.getMem 0x10e0 = W pos) (hp : pos < 2^40) (hz : z < 512)
    (args : Walk.ArgsAt s j z 0 x y) (right : s.getReg .x25 = W (r+1)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x2d10 ∧ Payload t KIND_BGS_NODE 0 0 (bgsWord1 pos 0 z) x y ∧
      t.getReg .x24 = s.getReg .x24 ∧ t.getReg .x25 = W (r+1) ∧ RegsPreserved Walk.clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound ownerB hc.owner s pc (by
    simp [Result.obligs,ownerB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide),
    rfl,⟨?_,?_,args.x12,args.x13,args.x15,args.x16⟩,rfl,right,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · change ((s.getReg .x14 + (s.getReg .x17 <<< (1 : Nat))) <<< (40 : Nat)) + 1280#64 = _
    rw [args.x14,args.x17,owner_header]
  · change s.getMem (s.getReg .x22+224#64) + (s.getReg .x7 <<< (48 : Nat)) = _
    rw [base,show (4096:Word)+224#64 = 0x10e0 by rfl,addr,args.index,word hz hp]

theorem merkle_header (hz : z < 512) (hk : k < 10) (lo : 4 ≤ k) :
    (W z <<< (16 : Nat)) + 1536#64 + ((W k + 18446744073709551612#64) <<< (28 : Nat)) =
      packHdr0 0 KIND_BGS_MERKLE 0 z (k-4) 0 0 := by
  have sub : W k + 18446744073709551612#64 = W (k-4) := by interval_cases k <;> rfl
  rw [sub,TopE.shlN,TopE.shlN,TopE.pack_eq (by decide) (by decide) (by omega) (by omega) (by decide)]
  change W _ + W 1536 + W _ = _
  simp only [← BitVec.ofNat_add,KIND_BGS_MERKLE]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem merkle (hc : At im) (pc : s.pc = 0x2db0) (here : Here s i) (hi : i < 512)
    (base : s.getReg .x22 = 0x1000) (addr : s.getMem 0x10e0 = W pos) (hp : pos < 2^40)
    (idx : s.getMem (W (stateAddr i+16)) = W z) (hz : z < 512)
    (ht : s.getReg .x5 = W k) (hk : k < 10) (lo : 4 ≤ k)
    (pa : s.getReg .x13 = W a) (pb : s.getReg .x14 = W b)
    (al : a%8 = 0) (bl : b%8 = 0) (au : a+16 ≤ MEMORY_BYTES) (bu : b+16 ≤ MEMORY_BYTES)
    (vl : Val s a x) (vr : Val s b y) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = 0x2d10 ∧
      Payload t KIND_BGS_MERKLE z (k-4) (bgsWord1 pos 0 0) x y ∧
      t.getReg .x24 = s.getReg .x24 ∧ t.getReg .x25 = s.getReg .x25 ∧ RegsPreserved Walk.clob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  unfold MEMORY_BYTES at au bu
  have run := symRun_sound merkleB hc.merkle s pc (by
    simp only [Result.obligs,merkleB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,here.row,
      pa,pb,base]
    exact ⟨by decide,Walk.access (a := stateAddr i) (k := 16) (by unfold stateAddr; omega)
      (by decide) (by unfold stateAddr MEMORY_BYTES; omega),
      Walk.access (a := b) (k := 8) bl (by decide) bu,
      Walk.access (a := b) (k := 0) bl (by decide) (by unfold MEMORY_BYTES; omega),
      Walk.access (a := a) (k := 8) al (by decide) au,
      Walk.access (a := a) (k := 0) al (by decide) (by unfold MEMORY_BYTES; omega)⟩)
  refine ⟨_,run,rfl,⟨?_,?_,?_,?_,?_,?_⟩,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals simp only [Result.toState_getReg,merkleB.res,RegFile.get,E.eval,BinOp.eval,
    BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,here.row,pa,pb,base,ht]
  · rw [bv_ofNat_add,idx,hiMaskOf_pair,vl.2.2,vr.2.2]
    exact merkle_header hz hk lo
  · rw [show (4096:Word) + 224#64 = 0x10e0 by rfl,addr]
    simp [bgsWord1,Nat.mod_eq_of_lt (show pos < 1099511627776 from hp)]
  · exact vl.1
  · rw [bv_ofNat_add]; exact vl.2.1
  · exact vr.1
  · rw [bv_ofNat_add]; exact vr.2.1

structure ResultAt (s t : MachineState) (p : Nat × Nat) (e : PEnt) : Prop where
  pc : t.pc = 0x26e0
  ready : ∀ j, Packed.Ready t false j e
  left : e.li = p.1
  right : e.ri = p.2
  regs : RegsPreserved Walk.clob s t
  mem : MemEqOutside [gBuf] s t

theorem hash (hc : At im) (pc : s.pc = 0x2d30) (fixed : Walk.Fixed s)
    (left : s.getReg .x24 = W (p.1+1)) (right : s.getReg .x25 = W (p.2+1))
    (bounds : p.1 < 65535 ∧ p.2 < 65535) {query : Query} (pkt : Packet s query) :
    Amt im s (hQuery query >>= fun ans => pure (PEnt.mk (merkleNodeOf ans) p.1 p.2 0)) 18
      fun t e _ m => m = 1 ∧ ResultAt s t p e := by
  have act := hc.hash s pc fixed.buf fixed.radix pkt
  refine Amt.bind act (by decide) ?_
  rintro t ans k m hk ⟨rfl,pt,lo,hi,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,?_,rfl,rfl,gt.mono (by decide),?_⟩
  · intro j
    exact ⟨valid,merkle_hiBit_zero valid,lo,hi,(gt _ (by decide)).trans left,
      (gt _ (by decide)).trans right,by simp [record]; omega⟩
  · intro a ha
    apply mt
    simp [gBuf] at ha
    simp; omega

theorem upper_run (hc : At im) (fixed : Walk.Fixed s)
    (bounds : p.1 < 65535 ∧ p.2 < 65535)
    {kind h word : Nat} {v : MachineState} {query : Query}
    (eq : query = wireCircuit 1 le_rfl kind 0 word z h 0 [x,y])
    (step : Steps im s n n v) (pc : v.pc = 0x2d10)
    (args : Payload v kind z h word x y) (left : v.getReg .x24 = W (p.1+1)) (right : v.getReg .x25 = W (p.2+1))
    (g : RegsPreserved Walk.clob s v) (mem : ∀ a, v.getMem a = s.getMem a) :
    Amt im s (hQuery query >>= fun ans => pure (PEnt.mk (merkleNodeOf ans) p.1 p.2 0))
      (n+8+18) fun t e _ m => m = 1 ∧ ResultAt s t p e := by
  obtain ⟨w,save,pw,gw,mw,pkt⟩ := store hc pc ((g _ (by decide)).trans fixed.buf) args
  have reg : RegsPreserved Walk.clob s w := fun r hr => (gw r).trans (g r hr)
  have f : Walk.Fixed w :=
    ⟨(reg _ (by decide)).trans fixed.sp,(reg _ (by decide)).trans fixed.buf,
     (reg _ (by decide)).trans fixed.radix,(mw _ (by decide)).trans ((mem _).trans fixed.ret)⟩
  rw [eq]
  refine Amt.steps (k1 := n+8) (K := 18) (step.trans save) le_rfl le_rfl ?_
  refine (hash hc pw f ((gw _).trans left) ((gw _).trans right) bounds pkt).mono
    le_rfl ?_
  rintro t e _ m _ ⟨hm,out⟩
  refine ⟨hm,out.pc,out.ready,out.left,out.right,reg.trans out.regs (by decide) (by decide),?_⟩
  intro a ha
  rw [out.mem a ha,mw,mem]
  simp [gBuf] at ha
  simp; omega

def ListAt (s : MachineState) (u i : Nat) (tip : Bool) (es : List PEnt) : Prop :=
  if u < i.log2 then Bank s ((plan u).entry i) i tip es
  else Saved s ((plan u).entry i) tip es

theorem ListAt.data {es : List PEnt} {tip : Bool} (h : ListAt s u i tip es) :
    Saved s ((plan u).entry i) tip (if u < i.log2 then es.map narrow else es) := by
  unfold ListAt at h
  split
  next a => rw [if_pos a] at h; exact h.data
  next a => rw [if_neg a] at h; exact h

theorem children {L R : PSt} {tl tr : Bool}
    (hc : At im) (env : Walk.Env s u pos tops ds)
    (hd : 1 ≤ d) (hu : d ≤ u) (hz : z < 2^d)
    (ll : L.es.length ≤ (plan u).capacity (2*i)) (lr : R.es.length ≤ (plan u).capacity (2*i+1))
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length)
    (ls : ListAt s u (2*i) tl L.es) (rs : ListAt s u (2*i+1) tr R.es)
    (ix : i = 2^d+z) (here : Here s i) (pc : s.pc = target i (u+3-d))
    (ht : s.getReg .x5 = W (u+3-d))
    (left : s.getReg .x24 = W (p.1+1)) (right : s.getReg .x25 = W (p.2+1))
    (pa : s.getReg .x13 = W ((plan u).entry (2*i)+24*p.1))
    (pb : s.getReg .x14 = W ((plan u).entry (2*i+1)+24*p.2)) (tree lf : Nat) :
    Amt im s (askP (upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf) (u+3-d) z L R p)
      53 fun t e _ m => m = ftsWeight (u+3-d) ∧ ResultAt s t p e := by
  have il : 2 ≤ i := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  have ih : i < 2^(u+3) := by
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ u+3)
    rw [pow_succ] at w
    omega
  have lim := (width env.lo env.hi).1
  rw [pow_succ] at lim
  obtain ⟨al,_,au,cl⟩ := slab env.lo env.hi (by omega : 2 ≤ 2*i) (by rw [pow_succ]; omega)
  obtain ⟨bl,_,bu,cr⟩ := slab env.lo env.hi (by omega : 2 ≤ 2*i+1) (by rw [pow_succ]; omega)
  have bounds : p.1 < 65535 ∧ p.2 < 65535 := by omega
  have lgL : (2*i).log2 = d+1 := by
    rw [ix,show 2*(2^d+z) = 2^(d+1)+2*z by rw [pow_succ]; omega]
    exact level (by rw [pow_succ]; omega)
  have lgR : (2*i+1).log2 = d+1 := by
    rw [ix,show 2*(2^d+z)+1 = 2^(d+1)+(2*z+1) by rw [pow_succ]; omega]
    exact level (by rw [pow_succ]; omega)
  have idx := (env.at_node (by omega) hz).2.2.1
  rw [← ix] at idx
  have inp := env.args 0 (by decide)
  have mh := env.hi
  rw [ListAt,lgL] at ls
  rw [ListAt,lgR] at rs
  rw [target,if_neg (by omega),if_neg (by omega)] at pc
  by_cases ownerDepth : d = u
  · have capL := (sizes env.lo env.hi (by omega : d+1 < u+4)).2.2.2.1 (by omega)
    change L.es.length ≤ fLimit u (2*i).log2 at ll
    change R.es.length ≤ fLimit u (2*i+1).log2 at lr
    rw [lgL] at ll
    rw [lgR] at lr
    rw [if_pos (by omega)] at ls rs pc
    have stC := symRun_sound pairCallB hc.pairCall s pc trivial
    let u0 := pairCallB.res.toState s
    have gu0 : RegsPreserved [.x1] s u0 := SymState.regsPreserved rfl s _
    have ra0 : u0.getReg .x1 &&& ~~~1#64 = 0x2ea0#64 := by
      simp only [u0,Result.toState_getReg,pairCallB.res,RegFile.get,E.eval]; decide
    obtain ⟨v,read,pv,args,lft,rgt25,_,_,g,m⟩ := Walk.pairSub_run hc.pair rfl ra0
      (here.keep gu0 (by decide)) (by omega) rfl idx left right pa pb al bl
      (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega) (by omega)
      (entryMem (ls.entry lt.1) fun _ => rfl) (entryMem (rs.entry lt.2) fun _ => rfl)
    have stJ := symRun_sound ownerJumpB hc.ownerJump v pv trivial
    let v1 := ownerJumpB.res.toState v
    have gv1 : RegsPreserved [] v v1 := SymState.regsPreserved rfl v _
    have g01 : RegsPreserved Walk.clob s v1 :=
      (gu0.trans g (by decide) (fun _ x => x)).trans gv1 (fun _ x => x) (by simp)
    have args1 : Walk.ArgsAt v1 (countAt s (stateAddr i)) z 0 (L.at' p.1) (R.at' p.2) :=
      ⟨args.number,args.index,args.nonce,args.x12,args.x13,args.x14,args.x15,args.x16,args.x17⟩
    obtain ⟨w,hdr,pw,pack,lpres,rr,gw,mw⟩ := owner hc rfl ((g01 _ (by decide)).trans inp.buf)
      ((m _).trans inp.word) inp.bound (by omega) args1 rgt25
    rw [show u+3-d = 3 by omega]
    simp only [askP,upCtx,if_neg (by omega : ¬ 3 = u+3),ftsCtx,pure_bind]
    exact upper_run hc inp.toFixed bounds rfl (((stC.trans read).trans stJ).trans hdr) pw pack
      (lpres.trans lft) rr (g01.trans gw (by decide) (by decide)) (fun a => (mw a).trans (m a))
  · rw [if_neg (by omega)] at ls rs pc
    obtain ⟨v,step,pv,args,lpres,rr,g,m⟩ := merkle hc pc here (by omega) inp.buf inp.word inp.bound
      idx (by omega) ht (by omega) (by omega) pa pb (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
      (by unfold MEMORY_BYTES; omega) (ls.val lt.1) (rs.val lt.2)
    have h := upper_run hc inp.toFixed bounds
      (query := wireBgsMerkle pos (u+3-d-4) z (L.at' p.1) (R.at' p.2)) rfl
      step pv args (lpres.trans left) (rr.trans right) g m
    generalize he : u+3-d = k at h ⊢
    obtain ⟨n,rfl⟩ : ∃ n, k = n+4 := ⟨k-4,by omega⟩
    simp only [askP,upCtx,if_neg (by omega : ¬ n+4 = u+3),ftsCtx,pure_bind,ftsWeight]
    rw [Nat.add_sub_cancel] at h
    exact h.mono (by decide) (fun _ _ _ _ _ h => h)

theorem publish (hc : Walk.At im) (hu : 4 ≤ u) (hv : u ≤ 6)
    (hd : d < u) (hz : z < 2^d) (desc : Descriptors u s)
    {es other : List PEnt} {e : PEnt}
    (len : es.length = st/2) (dl : other.length = (st+1)/2)
    (le : es.length < fLimit u (d+1)) (ld : other.length ≤ fLimit u (d+1))
    (pc : s.pc = 0x26e0) (ready : Packed.Ready s false es.length e) (sp : s.getReg .x2 = 0xf90000) :
    let a := 2^d+z
    let j := 2*a+st%2
    let eb := (plan u).entry j
    let ob := (plan u).entry (2*a+(1-st%2))
    let b := (plan u).bucket a
    let m := fMod u d
    Here s j → countAt s (stateAddr j) = es.length →
    Saved s eb false es → Queues s b m (st%2) eb es es.length →
    Queues s b m (1-st%2) ob other other.length →
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (35+k+13) (47+k+13) t ∧
      t.pc = 0x2d7c ∧ Here t a ∧
      RegsPreserved [.x1,.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      countAt t (stateAddr j) = es.length+1 ∧
      extractWord32 (t.getMem (W (stateAddr j+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr j+24))) 1 ∧
      Saved t eb false (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) ob other other.length ∧ countAt t (stateAddr a) = countAt s (stateAddr a) ∧
      Cursor (plan u) t a (st+1) (putPairs m st (es++[e]) other) ∧
      MemEqOutside [(stateAddr j+24,stateAddr j+32),(stateAddr a+24,stateAddr a+40),
        (eb,eb+24*(es.length+1)),(b,b+8*m)] s t := by
  intro a j eb ob b m here cnt saved own opp
  have bound := (width hu hv).1
  have la : 1 ≤ a := by unfold a; omega
  have ha : a < 2^(u+3) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : d+1 ≤ u+3)
    rw [pow_succ] at this
    unfold a; omega
  have hj : j < 2^(u+4) := by rw [pow_succ]; unfold j; omega
  have ptr := (desc.node j (by unfold j; omega) hj).2.1
  have row := desc.join a la ha
  have eq : (plan u).modulus a = m := (at_level u hz).2.2.2
  rw [eq] at row
  have boundM : m ≤ 540 ∧ 0 < m := by
    have h := (sizes hu hv (by omega : d < u+4)).2.2.2.2
    exact ⟨h.1,h.2 (by omega)⟩
  have small := (sizes hu hv (by omega : d+1 < u+4)).2.2.1 (by omega)
  obtain ⟨_,_,_,ba,bl,_,_,bh⟩ := room hu hv (by omega : d < u+4) hz
  have bb : b = buf u d z := (at_level u hz).2.1
  rw [← bb] at ba bl bh
  change b+8*m ≤ _ at bh
  have area (side : Nat) (hs : side < 2) :
      let p := (plan u).entry (2*a+side)
      p%8 = 0 ∧ 0x700000 ≤ p ∧ p+24*fLimit u (d+1) ≤ 0x9e0000 := by
    dsimp only [a]
    rw [(child hz hs).1]
    have h := room hu hv (by omega : d+1 < u+4) (by rw [pow_succ]; omega : 2*z+side < 2^(d+1))
    exact ⟨h.1,h.2.1,h.2.2.2.2.2.2.1 (by omega)⟩
  have e1 : eb%8 = 0 ∧ 0x700000 ≤ eb ∧ eb+24*fLimit u (d+1) ≤ 0x9e0000 :=
    area _ (by omega)
  have e2 : ob%8 = 0 ∧ 0x700000 ≤ ob ∧ ob+24*fLimit u (d+1) ≤ 0x9e0000 :=
    area _ (by omega)
  have sep : eb+24*(es.length+1) ≤ ob ∨ ob+24*other.length ≤ eb := by
    have h := siblings u d z
    rw [show eb = ent u (d+1) (2*z+st%2) from (child hz (by omega)).1,
      show ob = ent u (d+1) (2*z+(1-st%2)) from (child hz (by omega)).1]
    rcases Nat.mod_two_eq_zero_or_one st with e|e <;>
      simp only [e,Nat.sub_self,Nat.sub_zero,Nat.add_zero] <;> omega
  have inp : PutInput s a st m b eb ob false es other e :=
    ⟨⟨la,by unfold j at hj; omega⟩,⟨boundM.2,by omega⟩,⟨ba,by unfold MEMORY_BYTES; omega⟩,
      ⟨e1.1,e1.2.1,by omega⟩,⟨e2.2.1,by omega⟩,sep,len,dl,by omega,row,here.id,here.row,
      here.base,cnt,ptr,saved,own,opp,Or.inl ready.valid,ready.top,ready.low,ready.high,
      ready.left,ready.right,ready.tags⟩
  obtain ⟨v,k,hk,step,pv,g,v8,v9,ct,sel,mem,data,oq,dq,ca,wait⟩ :=
    hc.putT s a st m b eb ob false es other e pc inp
  -- Yukon R-p1: the walk's copy ends with `j 0x2b40`; the dispatcher sends the grid (sp 0xf90000) to 0x2d7c
  have spv : (v.getReg .x2).toNat < 0xf91000 := by rw [g _ (by decide),sp]; decide
  obtain ⟨t,back,pt,gt,mt⟩ := disp_grid hc.hop hc.disp pv spv
  rw [len] at wait
  have st3 := step.trans back
  rw [show 35+10+k+3 = 35+k+13 by omega,show 47+10+k+3 = 47+k+13 by omega] at st3
  exact ⟨t,k,hk,st3,pt,⟨(gt _ (by decide)).trans v8,(gt _ (by decide)).trans v9,
    (gt _ (by decide)).trans ((g _ (by decide)).trans here.base)⟩,
    fun r hr => (gt r (fun h => hr (by simp only [List.mem_singleton] at h; simp [h]))).trans (g r hr),
    by unfold countAt; rw [mt]; exact ct,by rw [mt,sel],data.same mt,oq.same mt,dq.same mt,
    by unfold countAt; rw [mt]; exact ca,(pending_cursor (d := plan u) wait).same mt,
    fun a ha => (mt a).trans (mem a ha)⟩

theorem cost (k : Nat) (hk : k < 10) :
    13 + 29 + 6 + (if k = 0 then 396 else if k ≤ 2 then 107+37*CodeW.cap 0 (2-k) else 53)
      + 75 ≤ 192 + 64 * ftsWeight k := by
  interval_cases k <;> decide

def StateAt (u : Nat) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip _, i, .tip es => countAt s (stateAddr i) = es.length ∧ ListAt s u i true es
  | .join m _ tl tr, i, .join es l r st q =>
    countAt s (stateAddr i) = es.length ∧ ListAt s u i false es ∧
    Cursor (plan u) s i st q ∧ Children (plan u) s i m l r ∧
    StateAt u s tl (2*i) l ∧ StateAt u s tr (2*i+1) r
  | _, _, _ => False

theorem StateAt.initial {tr : Tr} (h : Packed.TreeAt (plan u) s tr i (PSt.init tr)) :
    StateAt u s tr i (PSt.init tr) := by
  have empty (j : Nat) (tip : Bool) : ListAt s u j tip [] := by
    unfold ListAt
    split
    · exact ⟨by simp [Saved,Entries,EntsAt],by simp⟩
    · simp [Saved,Entries,EntsAt]
  induction tr generalizing i with
  | tip => exact ⟨h.1,empty _ _⟩
  | join _ _ _ _ hl hr =>
    obtain ⟨count,_,cur,queues,l,r⟩ := h
    exact ⟨count,empty _ _,cur,queues,hl l,hr r⟩

theorem StateAt.recorded {tr : Tr} {a : PSt} (h : StateAt u s tr i a)
    (shape : Describes u d tr) (ev : Even tr a) (lg : i.log2 = d) :
    countAt s (stateAddr i) = a.es.length ∧ a.es.length ≤ (plan u).capacity i ∧
    ListAt s u i (isLeaf tr) a.es := by
  change _ ∧ a.es.length ≤ fLimit u i.log2 ∧ _
  rw [lg]
  cases tr <;> cases a
  · rw [← shape.2.1]; exact ⟨h.1,ev,h.2⟩
  · exact h.elim
  · exact h.elim
  · rw [← shape.2.1]; exact ⟨h.1,ev.1,h.2.1⟩

theorem dispatch {m cap : Nat} {tl tr : Tr} {L R : PSt} {es : List PEnt}
    (hc : At im) (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x2d7c)
    (shape : Describes u d (.join m cap tl tr)) (hz : z < 2^d)
    (ix : i = 2^d+z) (here : Here s i)
    (h : StateAt u s (.join m cap tl tr) i (.join es L R st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es L R st (p::q)))
    (indexed : Indexed (.join es L R st (p::q))) :
    ∃ t c, c ≤ 35 ∧ Steps im s c c t ∧ t.pc = target i (u+3-d) ∧
      (i ≠ 1 → t.getReg .x5 = W (u+3-d) ∧ t.getReg .x6 = 3#64) ∧ Taken s t u i st p q := by
  have depthL := depth shape.2.2.1
  have lim := (width env.lo env.hi).1
  rw [pow_succ] at lim
  have il : 1 ≤ i := by omega
  have ih : i < 2^(u+3) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) depthL
    rw [pow_succ] at this
    omega
  have lgL : (2*i).log2 = d+1 := by
    rw [ix,show 2*(2^d+z) = 2^(d+1)+2*z by rw [pow_succ]; omega]
    exact level (by rw [pow_succ]; omega)
  have lgR : (2*i+1).log2 = d+1 := by
    rw [ix,show 2*(2^d+z)+1 = 2^(d+1)+(2*z+1) by rw [pow_succ]; omega]
    exact level (by rw [pow_succ]; omega)
  obtain ⟨_,_,cur,_,hl,hr⟩ := h
  obtain ⟨_,ll,lr,el,er⟩ := ev
  obtain ⟨cl,bl,sl⟩ := hl.recorded shape.2.2.1 el lgL
  obtain ⟨cr,br,sr⟩ := hr.recorded shape.2.2.2 er lgR
  have lt := indexed.1 p List.mem_cons_self
  have len (j : Nat) (xs : List PEnt) :
      (if u < j.log2 then xs.map narrow else xs).length = xs.length := by split <;> simp
  obtain ⟨v,n,hn,r1,pv,got⟩ := take hc pc env.lo env.hi env.desc il ih here cur
    (by rw [len,cl]) (by rw [len,cr]) (by rw [len,ll]) (by rw [len,lr]) sl.data sr.data
    (by rw [len]; exact bl) (by rw [len]; exact br) (by rw [len,len]; exact lt)
  have ht := (env.at_node (by omega) hz).2.2.2
  rw [← ix] at ht
  obtain ⟨t,c,hc,r2,pt,kind,done⟩ := got.route hc pv (by omega) ht (by have := env.hi; omega)
  exact ⟨t,n+c,by omega,r1.trans r2,pt,kind,done⟩

def Writable (a : Nat) : Prop :=
  (0x1000 ≤ a ∧ a < 0x1060) ∨ (0x700000 ≤ a ∧ a < 0xb40000) ∨
    ∃ k < 1024, stateAddr k + 24 ≤ a ∧ a < stateAddr k + 40

structure Frame (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  buf : t.getReg .x22 = s.getReg .x22
  radix : t.getReg .x23 = s.getReg .x23
  mem : ∀ a : Word, ¬ Writable a.toNat → t.getMem a = s.getMem a

theorem Frame.trans {v : MachineState} (h : Frame s t) (h' : Frame t v) : Frame s v :=
  ⟨h'.sp.trans h.sp,h'.buf.trans h.buf,h'.radix.trans h.radix,
    fun a ha => (h'.mem a ha).trans (h.mem a ha)⟩

theorem Frame.rows (h : Frame s t) (hu : 4 ≤ u) (hv : u ≤ 6) (ds : Descriptors u s) :
    Descriptors u t := by
  apply Walk.rows_keep hu hv ds
  intro k hk n hn
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
  rintro (ha|ha|⟨j,hj,h1,h2⟩) <;> unfold stateAddr at * <;> omega

theorem env_keep (env : Walk.Env s u pos tops ds) (desc : Descriptors u t)
    (sp : t.getReg .x2 = s.getReg .x2) (buf : t.getReg .x22 = s.getReg .x22)
    (radix : t.getReg .x23 = 135)
    (keep : ∀ a : Nat, a < 2^64 → a = 0xf90078 ∨ 0x1060 ≤ a ∧ a < 0x1260 ∨
      0xc0000 ≤ a ∧ a < 0xc8000 → t.getMem (W a) = s.getMem (W a)) :
    Walk.Env t u pos tops ds := by
  refine ⟨env.lo,env.hi,desc,?_,?_,env.length⟩
  · intro j hj
    have a := env.args j hj
    refine ⟨⟨sp.trans a.sp,buf.trans a.buf,radix,
      (keep 0xf90078 (by decide) (by decide)).trans a.ret⟩,
      (keep 0x10e0 (by decide) (by decide)).trans a.word,?_,a.small,a.bound⟩
    rw [← a.digit]
    change t.getMem (W 0x1240 + W (8*j)) = s.getMem (W 0x1240 + W (8*j))
    unfold W; rw [bv_ofNat_add]; exact keep _ (by omega) (by omega)
  · intro k hk
    have lim := width env.lo env.hi
    rw [pow_succ] at lim
    have len : tops.length = 2^(u+3) := env.length.trans lim.2.1.symm
    have node (a : Nat) (ha : 0xc0000 ≤ a) (hb : a+16 < 0xc8000) (v : Node)
        (old : NodeAt s (W a) v) : NodeAt t (W a) v := by
      refine ⟨(keep a (by omega) (by omega)).trans old.1,?_,?_⟩
      · rw [← old.2.1,W,bv_ofNat_add _ 8]; exact keep _ (by omega) (by omega)
      · rw [← old.2.2,W,bv_ofNat_add _ 16]; exact keep _ (by omega) (by omega)
    exact ⟨node _ (by omega) (by omega) _ (env.top k hk).1,
      node _ (by omega) (by omega) _ (env.top k hk).2⟩

theorem Frame.env (h : Frame s t) (env : Walk.Env s u pos tops ds) :
    Walk.Env t u pos tops ds := by
  refine env_keep env (h.rows env.lo env.hi env.desc) h.sp h.buf
    (h.radix.trans (env.args 0 (by decide)).radix) ?_
  intro a ha safe
  apply h.mem
  rw [bv_ofNat_toNat_of_lt ha]
  rintro (hx|hx|⟨k,hk,h1,h2⟩)
  · omega
  · omega
  · unfold stateAddr at h1 h2; omega

theorem Taken.frame (h : Taken s t u i st p q) (hi : i < 1024) : Frame s t := by
  refine ⟨h.regs _ (by decide),h.regs _ (by decide),h.regs _ (by decide),?_⟩
  intro a ha
  apply h.mem
  simp
  by_contra! h
  exact ha (.inr (.inr ⟨i,hi,by omega⟩))

theorem ResultAt.frame {e : PEnt} (h : ResultAt s t p e) : Frame s t := by
  refine ⟨h.regs _ (by decide),h.regs _ (by decide),h.regs _ (by decide),?_⟩
  intro a ha
  apply h.mem
  simp [gBuf]
  by_contra! h
  exact ha (.inl h)

theorem put_frame {rs : List Reg} {e b m n : Nat} {extra : List (Nat × Nat)}
    (g : RegsPreserved rs s t) (fixed : Reg.x2 ∉ rs ∧ Reg.x22 ∉ rs ∧ Reg.x23 ∉ rs)
    (hi : i < 1024) (hj : j < 1024)
    (eb : 0x700000 ≤ e ∧ e+24*n ≤ 0x9e0000) (bb : 0x9e0000 ≤ b ∧ b+8*m ≤ 0xa40000)
    (ok : ∀ r ∈ extra, ∀ a, r.1 ≤ a → a < r.2 → Writable a)
    (mem : MemEqOutside (extra ++ [(stateAddr j+24,stateAddr j+32),
      (stateAddr i+24,stateAddr i+40),(e,e+24*n),(b,b+8*m)]) s t) : Frame s t := by
  refine ⟨g _ fixed.1,g _ fixed.2.1,g _ fixed.2.2,?_⟩
  intro a ha
  apply mem
  intro r hr
  by_contra! inside
  apply ha
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|rfl|rfl|rfl|rfl
  · exact ok r h _ inside.1 inside.2
  · exact .inr (.inr ⟨j,hj,inside.1,lt_of_lt_of_le inside.2 (by change stateAddr j+32 ≤ _; omega)⟩)
  · exact .inr (.inr ⟨i,hi,inside⟩)
  · exact .inr (.inl (by simp only at inside; omega))
  · exact .inr (.inl (by simp only at inside; omega))

theorem guard_area (hi : i < 1024) (hj : j < 32) :
    ∀ r ∈ gArea (Guard.slot i j), ∀ a, r.1 ≤ a → a < r.2 → Writable a := by
  obtain ⟨_,lo,up,_⟩ := slot_room hi hj
  simp only [gArea,gBuf,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl|rfl) a hl hu
  · exact .inl ⟨hl,hu⟩
  · exact .inr (.inl (by simp only at hl hu; omega))
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}

def address (f : Nat → Nat) (base i : Nat) :=
  rowBase f base i.log2 + (i-2^i.log2)*f i.log2

theorem ordered (f : Nat → Nat) (base : Nat) (il : 1 ≤ i) (lt : i < j) :
    address f base i + f i.log2 ≤ address f base j := by
  have bound := Nat.lt_log2_self (n := i)
  rw [pow_succ] at bound
  have lo := Nat.log2_self_le (by omega : i ≠ 0)
  have hi := Nat.log2_self_le (by omega : j ≠ 0)
  have lg : i.log2 ≤ j.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  unfold address
  rw [Nat.add_assoc,← Nat.succ_mul]
  rcases lg.eq_or_lt with h|h
  · rw [h] at lo ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i-2^j.log2+1 ≤ j-2^j.log2)) _
  have mono : Monotone (rowBase f base) :=
    monotone_nat_of_le_succ fun x => by rw [rowBase]; omega
  have c := mono (show i.log2+1 ≤ j.log2 from h)
  rw [rowBase] at c
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i-2^i.log2+1 ≤ 2^i.log2)) _)
    (le_trans c (Nat.le_add_right _ _))

theorem entry_order (il : 2 ≤ i) (lt : i < j) :
    (plan u).entry i + 24*(plan u).capacity i ≤ (plan u).entry j := by
  have h := ordered (fEntryStep u) 0x700000 (by omega : 1 ≤ i) lt
  have nz : i.log2 ≠ 0 := by
    have := Nat.lt_log2_self (n := i)
    intro eq; rw [eq] at this; omega
  have le : 24*fLimit u i.log2 ≤ fEntryStep u i.log2 := by
    rw [fEntryStep,if_neg nz]; split <;> omega
  exact le_trans (Nat.add_le_add_left le _) h

theorem bucket_order (il : 1 ≤ i) (lt : i < j) :
    (plan u).bucket i + 8*(plan u).modulus i ≤ (plan u).bucket j := by
  have le : 8*fMod u i.log2 ≤ fBucketStep u i.log2 := by
    unfold fBucketStep; split <;> omega
  exact le_trans (Nat.add_le_add_left le _) (ordered (fBucketStep u) 0x9e0000 il lt)

theorem bucket (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3)) :
    let b := (plan u).bucket i
    b%8 = 0 ∧ 0x9e0000 ≤ b ∧ b+8*(plan u).modulus i ≤ 0xa40000 := by
  obtain ⟨hd,hz,_⟩ := index il ih
  have h := (room hu hv (by omega : i.log2 < u+4) hz).2.2.2
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

structure Kept (u : Nat) (s t : MachineState) (i : Nat) : Prop where
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)
  data : Eqr s t ((plan u).entry i) ((plan u).entry i+24*(plan u).capacity i)
  aux : Eqr s t (Guard.slot i 0) (Guard.slot i 0+1024)

structure Same (u : Nat) (s t : MachineState) (i : Nat) : Prop where
  sel : extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
    extractWord32 (s.getMem (W (stateAddr i+24))) 1
  head : t.getMem (W (stateAddr i+32)) = s.getMem (W (stateAddr i+32))
  buf : Eqr s t ((plan u).bucket i) ((plan u).bucket i+8*(plan u).modulus i)
  kids : ∀ j, 2*i ≤ j → j ≤ 2*i+1 → Kept u s t j

def Far (u : Nat) (s t : MachineState) (i : Nat) :=
  ∀ j, 1 ≤ j → j < 2^(u+3) → ¬ Sub i j → Same u s t j

def Under (u : Nat) (s t : MachineState) (i : Nat) :=
  ∀ j, Sub i j → j < 2^(u+3) → Same u s t j

theorem Same.trans (h : Same u s t i) (g : Same u t v i) : Same u s v i :=
  ⟨g.sel.trans h.sel,g.head.trans h.head,fun a l r => (g.buf a l r).trans (h.buf a l r),
    fun j l r => ⟨(g.kids j l r).cnt.trans (h.kids j l r).cnt,
      fun a b c => ((g.kids j l r).data a b c).trans ((h.kids j l r).data a b c),
      fun a b c => ((g.kids j l r).aux a b c).trans ((h.kids j l r).aux a b c)⟩⟩

theorem Same.of_eq (h : ∀ a, t.getMem a = s.getMem a) : Same u s t i :=
  ⟨by rw [h],h _,fun _ _ _ => h _,fun _ _ _ =>
    ⟨by unfold countAt; rw [h],fun _ _ _ => h _,fun _ _ _ => h _⟩⟩

theorem Far.trans (h : Far u s t i) (g : Far u t v i) : Far u s v i :=
  fun j l r b => (h j l r b).trans (g j l r b)

theorem Far.up (h : Far u s t (2*i+a)) (ha : a < 2) : Far u s t i :=
  fun j l r b => h j l r (fun sub => b (sub.upZ ha))

theorem Kept.list (h : Kept u s t i) (src : ListAt s u i tip es)
    (le : es.length ≤ (plan u).capacity i) (small : u < i.log2 → (plan u).capacity i ≤ 32) :
    ListAt t u i tip es := by
  unfold ListAt at *
  split at src <;> rename_i cond
  · rw [if_pos cond]
    refine ⟨(payload_of_mem h.data).entries (by simpa using le) src.data,?_⟩
    intro j hj
    have := small cond
    have eq (a : Nat) (ha : a ≤ 24) : t.getMem (W (Guard.slot i j+a)) =
        s.getMem (W (Guard.slot i j+a)) := h.aux _ (by unfold Guard.slot; omega) (by unfold Guard.slot; omega)
    have x := src.aux j hj
    refine ⟨(eq 24 (by decide)).trans x.bit,(eq 0 (by decide)).trans x.mid.1,?_,?_⟩
    · rw [← x.mid.2.1,W,bv_ofNat_add _ 8]; exact eq 8 (by decide)
    · rw [← x.mid.2.2,W,bv_ofNat_add _ 16]; exact eq 16 (by decide)
  · rw [if_neg cond]
    exact (payload_of_mem h.data).entries (by simpa using le) src

theorem Same.cursor {L R : PSt} (g : Same u s t i)
    (lc : L.es.length ≤ (plan u).capacity (2*i)) (rc : R.es.length ≤ (plan u).capacity (2*i+1))
    (valid : ∀ p ∈ q, p.1 < L.es.length ∧ p.2 < R.es.length)
    (cur : Cursor (plan u) s i st q) : Cursor (plan u) t i st q := by
  have un : Unchanged (plan u).top s t i :=
    ⟨g.sel,g.head,g.buf,fun j l r => ⟨(g.kids j l r).cnt,(g.kids j l r).data⟩⟩
  exact un.cursor lc rc valid cur

theorem queues_move {L R : PSt} (kids : ∀ j, 2*i ≤ j → j ≤ 2*i+1 → Kept u s t j)
    (buf : Eqr s t ((plan u).bucket i) ((plan u).bucket i+8*(plan u).modulus i)) (hu : 4 ≤ u) (hv : u ≤ 6)
    (il : 1 ≤ i) (ih : i < 2^(u+3)) (hm : m = (plan u).modulus i)
    (lc : L.es.length ≤ (plan u).capacity (2*i)) (rc : R.es.length ≤ (plan u).capacity (2*i+1))
    (ch : Children (plan u) s i m L R) : Children (plan u) t i m L R := by
  subst m
  obtain ⟨ba,bl,bh⟩ := bucket hu hv il ih
  have l := slab hu hv (by omega : 2 ≤ 2*i) (by rw [pow_succ]; omega)
  have r := slab hu hv (by omega : 2 ≤ 2*i+1) (by rw [pow_succ]; omega)
  have : MEMORY_BYTES = 2^24 := rfl
  refine ⟨ch.1.stage ba (by omega) (by decide) (by omega) ?_,
          ch.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (kids _ le_rfl (by omega)).data a a1 (by omega)
    · exact buf a a1 a2
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (kids _ (by omega) le_rfl).data a a1 (by omega)
    · exact buf a a1 a2

theorem loc (il : 1 ≤ i) (lg : i.log2 = d) (hd : d ≤ u+3) : i < 2^(u+4) :=
  (Nat.log2_lt (by omega)).mp (by omega)

theorem StateAt.move {tr : Tr} {x : PSt} (h : StateAt u s tr i x)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 tr)
    (ev : Even tr x) (ix : Indexed x) (keep : Kept u s t i) (sub : Under u s t i) :
    StateAt u t tr i x := by
  induction tr generalizing i x with
  | tip n =>
    cases x with
    | join => exact h.elim
    | tip es =>
      have sz := sizes hu hv (by have := depth shape; omega : i.log2 < u+4)
      exact ⟨keep.cnt.trans h.1,keep.list h.2 (h.recorded shape ev rfl).2.1 sz.2.2.2.1⟩
  | join m n l r hl hr =>
    cases x with
    | tip => exact h.elim
    | join es L R st q =>
      have sz := sizes hu hv (by have := depth shape; omega : i.log2 < u+4)
      have cnt := (h.recorded shape ev rfl).2.1
      have sl : Describes u (2*i).log2 l := by
        rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
      have sr : Describes u (2*i+1).log2 r := by
        rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
      have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
      obtain ⟨ct,sv,cur,ch,al,ar⟩ := h
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := ix
      have lc := (al.recorded sl el rfl).2.1
      have rc := (ar.recorded sr er rfl).2.1
      have g := sub i (Sub.reflZ i) ih
      exact ⟨keep.cnt.trans ct,keep.list sv cnt sz.2.2.2.1,g.cursor lc rc ok cur,
        queues_move g.kids g.buf hu hv il ih shape.1 lc rc ch,
        hl al (by omega) sl el xl (g.kids _ le_rfl (by omega))
          (fun j b => sub j (b.upZ (e := 0) (by decide))),
        hr ar (by omega) sr er xr (g.kids _ (by omega) le_rfl)
          (fun j b => sub j (b.upZ (e := 1) (by decide)))⟩

theorem StateAt.push {tr : Tr} {x : PSt} (h : StateAt u s tr i x)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 tr)
    (ev : Even tr x) (ix : Indexed x) (sub : Under u s t i)
    (cnt : countAt t (stateAddr i) = x.es.length+1)
    (save : ListAt t u i (isLeaf tr) (x.es++[e])) : StateAt u t tr i (Z.push e x) := by
  cases tr with
  | tip n =>
    cases x with
    | join => exact h.elim
    | tip es => exact ⟨by simpa [PSt.es] using cnt,save⟩
  | join m n l r =>
    cases x with
    | tip => exact h.elim
    | join es L R st q =>
      have sl : Describes u (2*i).log2 l := by
        rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
      have sr : Describes u (2*i+1).log2 r := by
        rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
      have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
      obtain ⟨_,_,cur,ch,al,ar⟩ := h
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := ix
      have lc := (al.recorded sl el rfl).2.1
      have rc := (ar.recorded sr er rfl).2.1
      have g := sub i (Sub.reflZ i) ih
      exact ⟨by simpa [PSt.es] using cnt,save,g.cursor lc rc ok cur,
        queues_move g.kids g.buf hu hv il ih shape.1 lc rc ch,
        al.move hu hv (by omega) sl el xl (g.kids _ le_rfl (by omega))
          (fun j b => sub j (b.upZ (e := 0) (by decide))),
        ar.move hu hv (by omega) sr er xr (g.kids _ (by omega) le_rfl)
          (fun j b => sub j (b.upZ (e := 1) (by decide)))⟩

theorem Kept.of_eq (h : ∀ a, t.getMem a = s.getMem a) : Kept u s t i :=
  ⟨by unfold countAt; rw [h],fun _ _ _ => h _,fun _ _ _ => h _⟩

theorem Far.keep (h : Far u s t i) (il : 2 ≤ i) (ih : i < 2^(u+4)) : Kept u s t i := by
  rw [pow_succ] at ih
  exact (h (i/2) (by omega) (by omega) (fun b => by have := b.geZ; omega)).kids i
    (by omega) (by omega)

theorem Taken.keep (h : Taken s t u i st p q) (hi : i < 1024)
    (hu : 4 ≤ u) (hv : u ≤ 6) :
    (∀ j, 2 ≤ j → j < 2^(u+4) → Kept u s t j) ∧
    (∀ j, 1 ≤ j → j < 2^(u+3) → Eqr s t ((plan u).bucket j)
      ((plan u).bucket j+8*(plan u).modulus j)) ∧
    (∀ j, 1 ≤ j → j < 2^(u+3) → i ≠ j → Same u s t j) := by
  have eq (a : Nat) (ha : a < 2^64) (safe : a < stateAddr i+32 ∨ stateAddr i+40 ≤ a) :
      t.getMem (W a) = s.getMem (W a) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt ha]
    simpa using safe
  have lim := (width hu hv).1
  have kids (j : Nat) (jl : 2 ≤ j) (jh : j < 2^(u+4)) : Kept u s t j := by
    obtain ⟨_,lb,ub,_⟩ := slab hu hv jl jh
    refine ⟨?_,fun a l r => eq a (by omega) (by unfold stateAddr; omega),
      fun a l r => eq a (by unfold Guard.slot at *; omega) (by unfold Guard.slot stateAddr at *; omega)⟩
    unfold countAt
    rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  have buckets (j : Nat) (jl : 1 ≤ j) (jh : j < 2^(u+3)) :
      Eqr s t ((plan u).bucket j) ((plan u).bucket j+8*(plan u).modulus j) := by
    obtain ⟨_,lb,ub⟩ := bucket hu hv jl jh
    exact fun a l r => eq a (by omega) (by unfold stateAddr; omega)
  refine ⟨kids,buckets,?_⟩
  intro j jl jh ne
  rw [pow_succ] at lim
  refine ⟨?_,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),buckets j jl jh,
    fun k l r => kids k (by omega) (by rw [pow_succ]; omega)⟩
  rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]

theorem Taken.tree {L R : PSt} (h : Taken s t u i st p q)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 (.join m n l r))
    (src : StateAt u s (.join m n l r) i (.join es L R st (p::q)))
    (ev : Even (.join m n l r) (.join es L R st (p::q)))
    (ix : Indexed (.join es L R st (p::q))) (root : i = 1 → es = []) :
    Far u s t i ∧ StateAt u t (.join m n l r) i (.join es L R st q) := by
  have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  obtain ⟨kids,buf,far⟩ := h.keep (by omega) hu hv
  have keep : Kept u s t i ∨ i = 1 := by
    by_cases g : i = 1
    · exact .inr g
    exact .inl (kids i (by omega) (by rw [pow_succ]; omega))
  have sl : Describes u (2*i).log2 l := by
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
  have sr : Describes u (2*i+1).log2 r := by
    rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
  have le := (src.recorded shape ev rfl).2.1
  obtain ⟨ct,sv,_,ch,al,ar⟩ := src
  obtain ⟨_,_,_,el,er⟩ := ev
  obtain ⟨_,_,xl,xr⟩ := ix
  have lc := (al.recorded sl el rfl).2.1
  have rc := (ar.recorded sr er rfl).2.1
  have kg (j : Nat) (a : 2*i ≤ j) (b : j ≤ 2*i+1) := kids j (by omega) (by rw [pow_succ]; omega)
  have down (j : Nat) (gt : i < j) : Under u s t j := by
    intro k sub kh
    have := sub.geZ
    exact far k (by omega) kh (by omega)
  refine ⟨fun j lo hi ns => far j lo hi (by rintro rfl; exact ns (Sub.reflZ _)),?_,?_,h.tail,queues_move kg (buf i il ih) hu hv il ih shape.1 lc rc ch,
    al.move hu hv (by omega) sl el xl (kg _ le_rfl (by omega)) (down _ (by omega)),
    ar.move hu hv (by omega) sr er xr (kg _ (by omega) le_rfl) (down _ (by omega))⟩
  · unfold countAt at *
    rw [← ct]
    have eq : t.getMem (W (stateAddr i+24)) = s.getMem (W (stateAddr i+24)) := by
      apply h.mem; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]; simp
    rw [eq]
  · rcases keep with g|g
    · exact g.list sv le (sizes hu hv (by have := depth shape; omega : i.log2 < u+4)).2.2.2.1
    · subst i; simp [root rfl,ListAt,show Nat.log2 1 = 0 by decide,Saved,Entries,EntsAt]

def writesAt (u i j : Nat) :=
  [gBuf,(Guard.slot j 0,Guard.slot j 0+1024),
    (stateAddr j+24,stateAddr j+32),(stateAddr i+24,stateAddr i+40),
    ((plan u).entry j,(plan u).entry j+24*(plan u).capacity j),
    ((plan u).bucket i,(plan u).bucket i+8*(plan u).modulus i)]

structure Published (u : Nat) (s t : MachineState) (i j : Nat) : Prop where
  frame : Frame s t
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)
  sel : extractWord32 (t.getMem (W (stateAddr j+24))) 1 =
    extractWord32 (s.getMem (W (stateAddr j+24))) 1
  mem : MemEqOutside (writesAt u i j) s t

theorem Published.away (h : Published u s t i j)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3))
    (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) :
    (∀ a, 2 ≤ a → a < 2^(u+4) → a ≠ j → Kept u s t a) ∧
    (∀ a, 1 ≤ a → a < 2^(u+3) → a ≠ i → Same u s t a) := by
  have lim := (width hu hv).1
  have jb : j < 2^(u+4) := by rw [pow_succ]; omega
  obtain ⟨_,lb,ub,_⟩ := slab hu hv (by omega : 2 ≤ j) jb
  obtain ⟨_,lo,up⟩ := bucket hu hv il ih
  have sl : 0xa40000 ≤ Guard.slot j 0 := by unfold Guard.slot; omega
  have sh : Guard.slot j 0+1024 ≤ 0xb40000 := by unfold Guard.slot; omega
  have row (x : Nat) (xl : 0x40000 ≤ x) (xh : x < 0x50000)
      (sj : x < stateAddr j+24 ∨ stateAddr j+32 ≤ x)
      (si : x < stateAddr i+24 ∨ stateAddr i+40 ≤ x) :
      t.getMem (W x) = s.getMem (W x) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [writesAt,gBuf]; omega
  have kids (a : Nat) (al : 2 ≤ a) (ah : a < 2^(u+4)) (ne : a ≠ j) : Kept u s t a := by
    obtain ⟨_,la,ua,_⟩ := slab hu hv al ah
    have sep : (plan u).entry a+24*(plan u).capacity a ≤ (plan u).entry j ∨
        (plan u).entry j+24*(plan u).capacity j ≤ (plan u).entry a := by
      rcases lt_or_gt_of_ne ne with g|g
      · exact .inl (entry_order al g)
      · exact .inr (entry_order (by omega) g)
    refine ⟨?_,?_,?_⟩
    · by_cases eq : a = i
      · subst a; exact h.cnt
      unfold countAt
      rw [row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
    · intro x l r
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [writesAt,gBuf,stateAddr]; omega
    · intro x l r
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by unfold Guard.slot at *; omega)]
      simp [writesAt,gBuf,stateAddr]; unfold Guard.slot at *; omega
  refine ⟨kids,?_⟩
  intro a al ah ne
  obtain ⟨_,la,ua⟩ := bucket hu hv al ah
  have sep : (plan u).bucket a+8*(plan u).modulus a ≤ (plan u).bucket i ∨
      (plan u).bucket i+8*(plan u).modulus i ≤ (plan u).bucket a := by
    rcases lt_or_gt_of_ne ne with g|g
    · exact .inl (bucket_order al g)
    · exact .inr (bucket_order il g)
  rw [pow_succ] at lim
  refine ⟨?_,?_,?_,fun b l r => kids b (by omega) (by rw [pow_succ]; omega) (by omega)⟩
  · by_cases eq : a = j
    · subst a; exact h.sel
    rw [row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  · exact row _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  · intro x l r
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [writesAt,gBuf,stateAddr]; omega

theorem Published.preserve (h : Published u s t i j)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : i < 2^(u+3))
    (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) :
    Far u s t i ∧ (∀ a, i < a → Under u s t a) ∧
    (∀ a, 2*i ≤ a → a ≤ 2*i+1 → a ≠ j → Kept u s t a) := by
  obtain ⟨kids,other⟩ := h.away hu hv il ih jl jh
  exact ⟨fun a l r ns => other a l r (by rintro rfl; exact ns (Sub.reflZ _)),
    fun a gt b sub hi => other b (by have := sub.geZ; omega) hi (by have := sub.geZ; omega),
    fun a l r => kids a (by omega) (by rw [pow_succ]; omega)⟩

variable {im : Image} {other : List PEnt}

def Staged (u : Nat) (s t : MachineState) (j : Nat) (tip : Bool) (x : Nat) (e : PEnt) :=
  if u < j.log2 then Walk.Produced s t j x tip e
  else s = t ∧ tip = false ∧ t.pc = 0x26e0 ∧ Packed.Ready t false x e

def Put (im : Image) (s t : MachineState) (u i st : Nat) (tip : Bool) (es other : List PEnt)
    (e : PEnt) : Prop :=
  let j := 2*i+st%2
  let ob := (plan u).entry (2*i+(1-st%2))
  let eb := (plan u).entry j
  let b := (plan u).bucket i
  let m := (plan u).modulus i
  Here s j → countAt s (stateAddr j) = es.length →
  ListAt s u j tip es → Queues s b m (st%2) eb es es.length →
  Queues s b m (1-st%2) ob other other.length → Staged u s t j tip es.length e →
  s.getReg .x2 = 0xf90000 →
  ∃ v c, c ≤ 75 ∧ Steps im t (c-12) c v ∧ v.pc = 0x2d7c ∧ Here v i ∧
    Published u s v i j ∧ countAt v (stateAddr j) = es.length+1 ∧
    ListAt v u j tip (es++[e]) ∧ Queues v b m (st%2) eb (es++[e]) (es.length+1) ∧
    Queues v b m (1-st%2) ob other other.length ∧
    Cursor (plan u) v i (st+1) (putPairs m st (es++[e]) other)

theorem commit (hc : Walk.At im) (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u s)
    (il : 1 ≤ i) (ih : i < 2^(u+3))
    (len : es.length = st/2) (dl : other.length = (st+1)/2)
    (le : es.length < (plan u).capacity (2*i+st%2))
    (ld : other.length ≤ (plan u).capacity (2*i+(1-st%2))) :
    Put im s t u i st tip es other e := by
  unfold Put
  intro j ob eb b m here cnt saved own opp stage sp
  have lg : j.log2 = i.log2+1 := Z.log2_kid il (by omega)
  have lh : (2*i+(1-st%2)).log2 = i.log2+1 := Z.log2_kid il (by omega)
  have hi : j < 2^(u+4) := by rw [pow_succ]; unfold j; omega
  have lim := (width hu hv).1
  obtain ⟨_,lb,ub,_⟩ := slab hu hv (by unfold j; omega : 2 ≤ j) hi
  obtain ⟨_,bl,bh⟩ := bucket hu hv il ih
  obtain ⟨hd,hz,eq⟩ := index il ih
  change es.length < fLimit u j.log2 at le
  change other.length ≤ fLimit u (2*i+(1-st%2)).log2 at ld
  rw [lg] at le
  rw [lh] at ld
  have el : es.length+1 ≤ (plan u).capacity j := by change _ ≤ fLimit u j.log2; rw [lg]; exact le
  have ebnd : 0x700000 ≤ eb ∧ eb+24*(es.length+1) ≤ 0x9e0000 := by unfold eb; omega
  have bbnd : 0x9e0000 ≤ b ∧ b+8*m ≤ 0xa40000 := ⟨bl,bh⟩
  have ij : i < 1024 := by rw [pow_succ] at lim; omega
  change Queues s b (fMod u i.log2) _ _ _ _ at own opp
  unfold ListAt at saved
  unfold Staged at stage
  by_cases low : u < j.log2
  · have gm : fMod u i.log2 = 1 := by unfold fMod; split_ifs <;> omega
    rw [gm] at own opp
    rw [if_pos low] at saved stage
    have small := (sizes hu hv (by omega : i.log2+1 < u+4)).2.2.2.1 (by omega)
    have run := Walk.publish (tip := tip) (e := e) (t := t) hc hu hv (by omega : u ≤ i.log2)
      hd hz desc len dl le ld sp
    rw [eq] at run
    obtain ⟨v,k,fee,step,pc,node,g,c,sel,bank,oq,rq,ct,cur,mem⟩ :=
      run here cnt saved own opp stage
    have b1 : m = 1 := gm
    rw [b1] at bbnd ⊢
    change (plan u).modulus i = 1 at b1
    refine ⟨v,47+k+13,by omega,by rw [show 47+k+13-12 = 35+k+13 by omega]; exact step,
      pc,node,⟨put_frame g (by decide) ij (by omega) ebnd bbnd
        (guard_area (i := j) (j := es.length) (by omega) (by omega)) mem,ct,sel,?_⟩,c,?_,oq,rq,cur⟩
    · intro a ha
      apply mem
      simp only [writesAt,gArea,List.cons_append,List.nil_append,List.forall_mem_cons,
        List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
      rw [b1] at ha
      refine ⟨ha.1,?_,ha.2.2.1,ha.2.2.2.1,?_,ha.2.2.2.2.2⟩
      · have := ha.2.1; unfold Guard.slot at *; omega
      · have := ha.2.2.2.2.1; unfold j at this el; omega
    · rw [ListAt,if_pos low]; exact bank
  · rw [if_neg low] at saved stage
    obtain ⟨rfl,rfl,pc,ready⟩ := stage
    have run := publish hc hu hv (by omega : i.log2 < u) hz desc len dl le ld pc ready sp
    rw [eq] at run
    obtain ⟨v,k,fee,step,pv,node,g,c,sel,sv,oq,rq,ct,cur,mem⟩ := run here cnt saved own opp
    refine ⟨v,47+k+13,by omega,by rw [show 47+k+13-12 = 35+k+13 by omega]; exact step,
      pv,node,⟨put_frame (extra := []) g (by decide) ij (by omega) ebnd bbnd
        (by simp) mem,ct,sel,?_⟩,c,?_,oq,rq,cur⟩
    · intro a ha
      apply mem
      simp only [writesAt,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
      exact ⟨ha.2.2.1,ha.2.2.2.1,by have := ha.2.2.2.2.1; unfold j at this el; omega,ha.2.2.2.2.2⟩
    · rw [ListAt,if_neg low]; exact sv

structure Travel (u : Nat) (s t : MachineState) (i : Nat) : Prop where
  frame : Frame s t
  far : Far u s t i
  root : countAt t (stateAddr 1) = countAt s (stateAddr 1)

theorem Travel.same {regs : List Reg} (g : RegsPreserved regs s t)
    (ok : Reg.x2 ∉ regs ∧ Reg.x22 ∉ regs ∧ Reg.x23 ∉ regs)
    (mem : ∀ a, t.getMem a = s.getMem a) : Travel u s t i :=
  ⟨⟨g _ ok.1,g _ ok.2.1,g _ ok.2.2,fun a _ => mem a⟩,fun _ _ _ _ => Same.of_eq mem,
    by unfold countAt; rw [mem]⟩

theorem Travel.refl : Travel u s s i :=
  ⟨⟨rfl,rfl,rfl,fun _ _ => rfl⟩,fun _ _ _ _ => Same.of_eq (fun _ => rfl),rfl⟩

theorem Travel.trans (h : Travel u s t i) (g : Travel u t v i) : Travel u s v i :=
  ⟨h.frame.trans g.frame,h.far.trans g.far,g.root.trans h.root⟩

theorem Travel.up (h : Travel u s t (2*i+a)) (ha : a < 2) : Travel u s t i :=
  ⟨h.frame,h.far.up ha,h.root⟩

theorem Travel.saved (h : Travel u s t i) (hu : 4 ≤ u) (hv : u ≤ 6)
    (il : 1 ≤ i) (ih : i < 2^(u+3)) (root : i = 1 → es = [])
    (cnt : countAt s (stateAddr i) = es.length) (sv : ListAt s u i false es)
    (le : es.length ≤ (plan u).capacity i) :
    countAt t (stateAddr i) = es.length ∧ ListAt t u i false es := by
  by_cases eq : i = 1
  · subst i
    exact ⟨h.root.trans cnt,by simp [root rfl,ListAt,show Nat.log2 1 = 0 by decide,Saved,Entries,EntsAt]⟩
  have g := h.far.keep (by omega) (by rw [pow_succ]; omega)
  have hd := (index il ih).1
  exact ⟨g.cnt.trans cnt,g.list sv le (sizes hu hv (by omega : i.log2 < u+4)).2.2.2.1⟩

theorem Published.travel (h : Published u s t i j) (far : Far u s t i)
    (il : 1 ≤ i) (jl : 2*i ≤ j) (jh : j < 1024) : Travel u s t i := by
  refine ⟨h.frame,far,?_⟩
  by_cases eq : i = 1
  · subst i; exact h.cnt
  have a : 0x700000 ≤ (plan u).entry j := le_trans (base_room u j.log2).2.1 (Nat.le_add_right _ _)
  have b : 0x9e0000 ≤ (plan u).bucket i := le_trans (base_room u i.log2).2.2.2 (Nat.le_add_right _ _)
  have m : t.getMem (W (stateAddr 1+24)) = s.getMem (W (stateAddr 1+24)) := by
    apply h.mem
    simp [writesAt,stateAddr,Guard.slot,gBuf,W]; omega
  unfold countAt; rw [m]

structure Live (u m n : Nat) (l r : Tr) (i : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) : Prop where
  tree : StateAt u s (.join m n l r) i (.join es a.l a.r a.s a.q)
  even : Even (.join m n l r) (.join es a.l a.r a.s a.q)
  refs : Indexed (.join es a.l a.r a.s a.q)

variable {A B : PSt} {h : HalfP}

theorem Live.change {X Y : PSt} (f : Live u m n l r i es s h)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (shape : Describes u i.log2 (.join m n l r))
    (root : i = 1 → es = []) (empty : h.q = []) (trip : Travel u s t i) (g : Same u s t i)
    (tx : StateAt u t l (2*i) X) (ty : StateAt u t r (2*i+1) Y)
    (ex : Even l X) (ey : Even r Y) (ix : Indexed X) (iy : Indexed Y)
    (lx : X.es = h.l.es) (ly : Y.es = h.r.es) : Live u m n l r i es t ⟨X,Y,h.s,[]⟩ := by
  have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
  have le := (f.tree.recorded shape f.even rfl).2.1
  obtain ⟨⟨cnt,sv,cur,ch,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨valid,old,_,_⟩⟩ := f
  obtain ⟨cnt',sv'⟩ := trip.saved hu hv il ih root cnt sv le
  have lc := (al.recorded shape.2.2.1 el (Z.log2_kid (e := 0) il (by decide))).2.1
  have rc := (ar.recorded shape.2.2.2 er (Z.log2_kid il (by decide))).2.1
  refine ⟨⟨cnt',sv',empty ▸ g.cursor lc rc valid cur,?_,tx,ty⟩,
    ⟨en,by simp only [lx,ll],by simp only [ly,lr],ex,ey⟩,⟨by simp,?_,ix,iy⟩⟩
  · simpa only [Children,lx,ly] using queues_move g.kids g.buf hu hv il ih shape.1 lc rc ch
  · simpa only [lx,ly] using old

theorem Live.left (f : Live u m n l r i es s ⟨A,B,st,[]⟩) (hc : Walk.At im)
    (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u s)
    (il : 1 ≤ i) (shape : Describes u i.log2 (.join m n l r)) (root : i = 1 → es = [])
    (side : st%2 = 0) (here : Here s (2*i)) (sp : s.getReg .x2 = 0xf90000)
    (stage : Staged u s t (2*i) (isLeaf l) A.es.length e)
    (ev : Even l (Z.push e A)) (idx : Indexed (Z.push e A)) :
    ∃ v c, c ≤ 75 ∧ Steps im t (c-12) c v ∧ v.pc = 0x2d7c ∧ Here v i ∧
      Travel u s v i ∧ Live u m n l r i es v (Packed.advance m (Z.push e A) B st) := by
  have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
  have sl : Describes u (2*i).log2 l := by
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
  have sr : Describes u (2*i+1).log2 r := by
    rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
  have le := (f.tree.recorded shape f.even rfl).2.1
  have mod : m = (plan u).modulus i := shape.1
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  obtain ⟨cl,bl,dl⟩ := al.recorded sl el rfl
  obtain ⟨cr,br,dr⟩ := ar.recorded sr er rfl
  have room : A.es.length < (plan u).capacity (2*i) := by
    have cap : l.cap = (plan u).capacity (2*i) := by cases l <;> exact sl.2.1
    have h := Z.Even.capZ ev
    rw [Z.push_es,List.length_append,cap] at h
    simpa using h
  have run := commit (st := st) (t := t) (tip := isLeaf l) (es := A.es) (other := B.es)
    (e := e) hc hu hv desc il ih (by omega) (by omega)
    (by simpa [side] using room) (by simpa [side] using br)
  simp only [Put,side,Nat.add_zero,show 1-0 = 1 from rfl,putPairs,if_true] at run
  obtain ⟨v,c,fee,step,pc,node,pub,count,save,own,opp,wait⟩ := run here cl dl ql qr stage sp
  obtain ⟨far,down,other⟩ := pub.preserve hu hv il ih (by omega) (by omega)
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  have trip := pub.travel far il (by omega) (by omega)
  have fresh := al.push hu hv (by omega) sl el xl (down _ (by omega)) count save
  have sib := ar.move hu hv (by omega) sr er xr
    (other _ (by omega) (by omega) (by omega)) (down _ (by omega))
  obtain ⟨cnt',sv'⟩ := trip.saved hu hv il ih root cnt sv le
  refine ⟨v,c,fee,step,pc,node,trip,
    ⟨cnt',sv',?_,⟨?_,opp⟩,fresh,sib⟩,⟨en,?_,?_,ev,er⟩,Indexed.newPairs ?_ idx xr⟩
  · simpa only [Packed.advance,Z.push_es] using wait
  · simpa only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · simp only [Packed.advance,Z.push_es]; omega
  · intro j hj
    have := old j hj
    simp only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

theorem Live.right (f : Live u m n l r i es s ⟨A,B,st,[]⟩) (hc : Walk.At im)
    (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u s)
    (il : 1 ≤ i) (shape : Describes u i.log2 (.join m n l r)) (root : i = 1 → es = [])
    (side : st%2 = 1) (here : Here s (2*i+1)) (sp : s.getReg .x2 = 0xf90000)
    (stage : Staged u s t (2*i+1) (isLeaf r) B.es.length e)
    (ev : Even r (Z.push e B)) (idx : Indexed (Z.push e B)) :
    ∃ v c, c ≤ 75 ∧ Steps im t (c-12) c v ∧ v.pc = 0x2d7c ∧ Here v i ∧
      Travel u s v i ∧ Live u m n l r i es v (Packed.advance m A (Z.push e B) st) := by
  have ih : i < 2^(u+3) := (Nat.log2_lt (by omega)).mp (depth shape.2.2.1)
  have sl : Describes u (2*i).log2 l := by
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il (by decide)]; exact shape.2.2.1
  have sr : Describes u (2*i+1).log2 r := by
    rw [Z.log2_kid il (by decide)]; exact shape.2.2.2
  have le := (f.tree.recorded shape f.even rfl).2.1
  have mod : m = (plan u).modulus i := shape.1
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  obtain ⟨cl,bl,dl⟩ := al.recorded sl el rfl
  obtain ⟨cr,br,dr⟩ := ar.recorded sr er rfl
  have room : B.es.length < (plan u).capacity (2*i+1) := by
    have cap : r.cap = (plan u).capacity (2*i+1) := by cases r <;> exact sr.2.1
    have h := Z.Even.capZ ev
    rw [Z.push_es,List.length_append,cap] at h
    simpa using h
  have run := commit (st := st) (t := t) (tip := isLeaf r) (es := B.es) (other := A.es)
    (e := e) hc hu hv desc il ih (by omega) (by omega)
    (by simpa [side] using room) (by simpa [side] using bl)
  simp only [Put,side,Nat.add_zero,show 1-1 = 0 from rfl,putPairs,one_ne_zero,if_false] at run
  obtain ⟨v,c,fee,step,pc,node,pub,count,save,own,opp,wait⟩ := run here cr dr qr ql stage sp
  obtain ⟨far,down,other⟩ := pub.preserve hu hv il ih (by omega) (by omega)
  have lim := (width hu hv).1
  rw [pow_succ] at lim
  have trip := pub.travel far il (by omega) (by omega)
  have fresh := ar.push hu hv (by omega) sr er xr (down _ (by omega)) count save
  have sib := al.move hu hv (by omega) sl el xl
    (other _ (by omega) (by omega) (by omega)) (down _ (by omega))
  obtain ⟨cnt',sv'⟩ := trip.saved hu hv il ih root cnt sv le
  refine ⟨v,c,fee,step,pc,node,trip,
    ⟨cnt',sv',?_,⟨opp,?_⟩,sib,fresh⟩,⟨en,?_,?_,el,ev⟩,Indexed.newPairs ?_ xl idx⟩
  · simpa only [Packed.advance,Z.push_es] using wait
  · simpa only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [Packed.advance,Z.push_es]; omega
  · simp only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · intro j hj
    have := old j hj
    simp only [Packed.advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}
variable {im : Image} {pos tree lf fee fuel : Nat} {tops : List (Node × Node)} {ds : List Nat}
  {A B : PSt} {h : HalfP} {tr : Tr}

theorem high_from {first : Nat} (fl : 1 ≤ first) (fh : first ≤ 2) (hu : 4 ≤ u) (hv : u ≤ 6)
    (mem : ∀ a : Nat, 0x40000+64*first ≤ a → a < 0xb40000 → t.getMem (W a) = s.getMem (W a)) :
    (∀ i, 2 ≤ i → i < 2^(u+4) → Kept u s t i) ∧
    (∀ i, first ≤ i → i < 2^(u+3) → Same u s t i) := by
  have lim := (width hu hv).1
  have data (i : Nat) (il : 2 ≤ i) (ih : i < 2^(u+4)) : Kept u s t i := by
    obtain ⟨_,lb,ub,_⟩ := slab hu hv il ih
    refine ⟨?_,fun a l r => mem a (by omega) (by omega),fun a l r =>
      mem a (by unfold Guard.slot at l; omega) (by unfold Guard.slot at r; omega)⟩
    unfold countAt
    rw [mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
  refine ⟨data,?_⟩
  intro i il ih
  rw [pow_succ] at lim
  obtain ⟨_,lo,hi⟩ := bucket hu hv (by omega : 1 ≤ i) ih
  refine ⟨?_,mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),
    fun a l r => mem a (by omega) (by omega),
    fun j l r => data j (by omega) (by rw [pow_succ]; omega)⟩
  rw [mem _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]

theorem high_same (hu : 4 ≤ u) (hv : u ≤ 6)
    (mem : ∀ a : Nat, 0x40000 ≤ a → a < 0xb40000 → t.getMem (W a) = s.getMem (W a)) :
    (∀ i, 2 ≤ i → i < 2^(u+4) → Kept u s t i) ∧
    (∀ i, 1 ≤ i → i < 2^(u+3) → Same u s t i) := by
  exact high_from (first := 1) le_rfl (by decide) hu hv (fun a l r => mem a (by omega) r)

theorem Taken.travel (h : Taken s t u i st p q) (hi : i < 1024) (far : Far u s t i) :
    Travel u s t i := by
  refine ⟨h.frame hi,far,?_⟩
  have eq : t.getMem (W (stateAddr 1+24)) = s.getMem (W (stateAddr 1+24)) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by decide)]
    simp [stateAddr]; omega
  unfold countAt; rw [eq]

def feeAt (k : Nat) :=
  if k = 0 then 396 else if k ≤ 2 then 107+37*CodeW.cap 0 (2-k) else 53

def Arrived (u i : Nat) (tr : Tr) (x : PSt) (s t : MachineState) (e : PEnt) :=
  ∃ w, Travel u s w i ∧ StateAt u w tr i x ∧ Here w i ∧ Staged u w t i (isLeaf tr) x.es.length e

theorem upper (env : Walk.Env s u pos tops ds) (il : 2 ≤ i)
    (shape : Describes u i.log2 (.join m n l r)) (low : i.log2 ≤ u)
    (at' : StateAt u s (.join m n l r) i A) (ev : Even (.join m n l r) A) (ix : Indexed A)
    (here : Here s i) (h : ResultAt s t p e) : Arrived u i (.join m n l r) A s t e := by
  have eq (a : Nat) (l : 0x40000 ≤ a) (r : a < 0xb40000) : t.getMem (W a) = s.getMem (W a) := by
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [gBuf]; omega
  obtain ⟨kids,same⟩ := high_same env.lo env.hi eq
  have trip : Travel u s t i := ⟨h.frame,fun j l r _ => same j l r,
    by unfold countAt; rw [eq _ (by decide) (by decide)]⟩
  refine ⟨t,trip,at'.move env.lo env.hi (by omega) shape ev ix
    (kids i il (loc (by omega) rfl (depth shape)))
    (fun j sub => same j (by have := sub.geZ; omega)),here.keep h.regs (by decide),?_⟩
  rw [Staged,if_neg (by omega)]
  exact ⟨rfl,rfl,h.pc,h.ready _⟩

abbrev context (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (tree lf : Nat) :=
  upCtx (ftsCtx pos tops ds) (u+3) 0 tree lf

theorem join_entry (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (env : Walk.Env s u pos tops ds) (il : 2 ≤ i) (shape : Describes u i.log2 (.join m n l r))
    (ix : i = 2^i.log2+z) (hz : z < 2^i.log2)
    (pc : s.pc = 0x2d7c) (here : Here s i)
    (data : StateAt u s (.join m n l r) i (.join es A B st (p::q)))
    (ev : Even (.join m n l r) (.join es A B st (p::q)))
    (refs : Indexed (.join es A B st (p::q))) (room : es.length < n) :
    let k := u+3-i.log2
    Amt im s (askP (context u pos tops ds tree lf) k z A B p) (35+feeAt k) fun t e _ b =>
      b = ftsWeight k ∧ e.li = p.1 ∧ e.ri = p.2 ∧
      Arrived u i (.join m n l r) (.join es A B st q) s t e := by
  intro k
  have depthL := depth shape.2.2.1
  have il' : 1 ≤ i := by omega
  have dl : 1 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr il
  obtain ⟨v,c,fee,step,pv,ht,taken⟩ := dispatch hc env pc shape hz ix here data ev refs
  obtain ⟨far,after⟩ := taken.tree env.lo env.hi il' shape data ev refs (by omega)
  have trip := taken.travel (by have := (env.at_node (by omega : i.log2 < u+4) hz).2.1; omega) far
  have env' := trip.frame.env env
  have hL := after.2.2.2.2.1.recorded shape.2.2.1 ev.2.2.2.1 (Z.log2_kid (e := 0) il' (by decide))
  have hR := after.2.2.2.2.2.recorded shape.2.2.2 ev.2.2.2.2 (Z.log2_kid il' (by decide))
  have valid := refs.1 p List.mem_cons_self
  refine Amt.steps (k1 := 35) step fee fee ?_
  by_cases high : i.log2 ≤ u
  · have run := children hc env' dl high hz hL.2.1 hR.2.1 valid hL.2.2 hR.2.2 ix taken.here pv
      (ht (by omega)).1 taken.left taken.right taken.addrL taken.addrR tree lf
    refine run.mono (by unfold feeAt k; split_ifs <;> omega) ?_
    rintro t e _ b _ ⟨hb,res⟩
    have idx : Indexed (.join es A B st q) := ⟨fun g hg => refs.1 g (List.mem_cons_of_mem _ hg),refs.2⟩
    obtain ⟨w,move,at',here',stage⟩ := upper env' il shape high after ⟨ev.1,ev.2⟩ idx taken.here res
    exact ⟨hb,res.left,res.right,w,trip.trans move,at',here',stage⟩
  · have gl : u < (2*i).log2 := by
      have := Z.log2_kid (e := 0) il' (by decide); simp at this; omega
    have gr : u < (2*i+1).log2 := by rw [Z.log2_kid il' (by decide)]; omega
    obtain ⟨_,bl,ls⟩ := hL
    obtain ⟨_,br,rs⟩ := hR
    rw [ListAt,if_pos gl] at ls
    rw [ListAt,if_pos gr] at rs
    rw [target,if_neg (by omega),if_pos (by omega)] at pv
    let a := i.log2-(u+1)
    have ha : a < 2 := by unfold a; omega
    have deq : u+a+1 = i.log2 := by unfold a; omega
    have keq : 2-a = k := by unfold a k; omega
    change A.es.length ≤ fLimit u (2*i).log2 at bl
    change B.es.length ≤ fLimit u (2*i+1).log2 at br
    rw [show (2*i).log2 = i.log2+1 from Z.log2_kid (e := 0) il' (by decide)] at bl
    rw [Z.log2_kid il' (by decide)] at br
    have ht56 := ht (by omega)
    have gen := env'.join (L := A) (R := B) (tl := isLeaf l) (tr := isLeaf r) (j := es.length) hw blocks pv ha
      (by rw [deq]; exact hz : z < 2^(u+a+1)) (by rw [keq]; exact ht56.1) ht56.2 taken.left taken.right valid.1 valid.2
      (by rw [deq]; exact bl) (by rw [deq]; exact br) (by rw [deq,← shape.2.1]; exact room) tree lf
    rw [deq,← ix,keq] at gen
    have run := gen taken.here after.1 taken.addrL taken.addrR ls rs
    have good := Guard.path_ask (k := k) (p := p) (i := z) (l := A) (r := B)
      (Guard.up (finishes pos tops ds) (u+3) 0 tree lf)
    refine (Wk.Amt.inv run good).mono ?_ ?_
    · have ka : 2-k = a := by omega
      rw [feeAt,if_neg (by omega),if_pos (by omega),ka]
    · rintro t e _ b _ ⟨⟨hb,res⟩,_,left,right⟩
      refine ⟨hb,left,right,v,trip,after,taken.here,?_⟩
      rw [Staged,if_pos (by omega)]; exact res

def paid (w : Nat → Nat) : Nat → PSt → Nat
  | k, .tip es => es.length*w k
  | k, .join es x y _ _ => es.length*w k + paid w (k-1) x + paid w (k-1) y

def price (k : Nat) := 192 + 64 * ftsWeight k

theorem paid_le {w : Nat → Nat} (h : Even tr A) : paid w k A ≤ tr.lazyAt w k := by
  induction tr generalizing k A with
  | tip =>
    cases A with
    | tip => exact Nat.mul_le_mul_right _ h
    | join => exact h.elim
  | join _ _ l r hl hr =>
    cases A with
    | tip => exact h.elim
    | join => exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
        (hl h.2.2.2.1)) (hr h.2.2.2.2)

theorem paid_init (w : Nat → Nat) (k : Nat) (tr : Tr) : paid w k (PSt.init tr) = 0 := by
  induction tr generalizing k <;> simp [PSt.init,paid, *]

theorem price_eq (tr : Tr) (k : Nat) : tr.lazyAt price k =
    192*Z.most tr + 64*tr.lazyAt ftsWeight k := by
  induction tr generalizing k with
  | tip => simp [Tr.lazyAt,price,Z.most]; ring
  | join m n l r hl hr =>
    simp only [Tr.lazyAt,hl,hr,Z.most]
    unfold price; ring

def remaining (k : Nat) (tr : Tr) (A : PSt) := tr.lazyAt price k - paid price k A

theorem remaining_join (lt : es.length < n) (el : Even l A) (er : Even r B) :
    price k + (remaining (k-1) l A + remaining (k-1) r B) ≤
      remaining k (.join m n l r) (.join es A B st q) := by
  have le := Nat.mul_le_mul_right (price k) (show es.length+1 ≤ n from lt)
  rw [Nat.succ_mul] at le
  have := paid_le (w := price) (k := k-1) el
  have := paid_le (w := price) (k := k-1) er
  unfold remaining
  rw [Tr.lazyAt,paid]
  omega

structure Site (u i k z : Nat) (tr : Tr) : Prop where
  shape : Describes u i.log2 tr
  lo : 1 ≤ i
  ht : k = u+3-i.log2
  ix : i = 2^i.log2+z
  bound : z < 2^i.log2

theorem Site.kids (site : Site u i k z (.join m n l r)) :
    Site u (2*i) (k-1) (2*z) l ∧ Site u (2*i+1) (k-1) (2*z+1) r := by
  obtain ⟨shape,il,hk,ii,hz⟩ := site
  have ll : (2*i).log2 = i.log2+1 := Z.log2_kid (e := 0) il (by decide)
  have lr := Z.log2_kid (e := 1) il (by decide)
  constructor
  · constructor <;> first | rw [ll]; exact shape.2.2.1 | rw [ll,pow_succ]; omega | rw [ll]; omega | omega
  · constructor <;> first | rw [lr]; exact shape.2.2.2 | rw [lr,pow_succ]; omega | rw [lr]; omega | omega

theorem Site.cap (site : Site u i k z tr) : (plan u).capacity i = tr.cap := by
  cases tr <;> exact site.shape.2.1.symm

theorem Site.limit (site : Site u i k z (.join m n l r)) : i < 2^(u+3) :=
  (Nat.log2_lt (by have := site.lo; omega)).mp (depth site.shape.2.2.1)

theorem Site.small (site : Site u i k z tr) (hv : u ≤ 6) : k < 10 := by
  have := site.ht; omega

def NextResult (u i k : Nat) (tr : Tr) (A : PSt) (s t : MachineState) (y : Bool × PSt)
    (fee blocks : Nat) :=
  Even tr y.2 ∧ Indexed y.2 ∧ blocks + paid ftsWeight k A = paid ftsWeight k y.2 ∧
  if y.1 then fee+88+paid price k A ≤ paid price k y.2 ∧
    ∃ B e, y.2 = Z.push e B ∧ B.es = A.es ∧ Even tr B ∧ Indexed B ∧ Arrived u i tr B s t e
  else fee+paid price k A ≤ paid price k y.2+Z.fz tr ∧
    t.pc = 0x2fbc ∧ y.2.es = A.es ∧ Travel u s t i ∧ StateAt u t tr i y.2

def Next (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf i k z : Nat) (tr : Tr) : Prop :=
  ∀ {s : MachineState} {A : PSt}, Walk.Env s u pos tops ds →
    s.pc = (if k = 0 then 0x2c08 else 0x2d7c) → Here s i → s.getReg .x6 = W A.es.length →
    StateAt u s tr i A → Even tr A → Indexed A → A.es.length < tr.cap →
    Amt im s (nextP (context u pos tops ds tree lf) tr k z A) (remaining k tr A + Z.fz tr)
      (NextResult u i k tr A s)

def amount (w : Nat → Nat) (k : Nat) (a : HalfP) := paid w (k-1) a.l + paid w (k-1) a.r

def FillResult (u m n : Nat) (l r : Tr) (i k : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) (t : MachineState) (y : Bool × HalfP) (fee blocks : Nat) :=
  Travel u s t i ∧ Live u m n l r i es t y.2 ∧
  blocks + amount ftsWeight k a = amount ftsWeight k y.2 ∧
  if y.1 then fee+amount price k a ≤ amount price k y.2 ∧
    t.pc = 0x2d7c ∧ y.2.q ≠ [] ∧ Here t i
  else fee+amount price k a ≤ amount price k y.2+13+max (Z.fz l) (Z.fz r) ∧
    t.pc = 0x2fbc ∧ y.2.q = []

def allowance (k : Nat) (l r : Tr) (a : HalfP) :=
  remaining (k-1) l a.l + remaining (k-1) r a.r + 13 + max (Z.fz l) (Z.fz r)

def FillRunF (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf m n : Nat) (l r : Tr) (i k z : Nat) (es : List PEnt)
    (fuel : Nat) (s : MachineState) (a : HalfP) :=
  Amt im s (fillP m (nextP (context u pos tops ds tree lf) l (k-1) (2*z))
    (nextP (context u pos tops ds tree lf) r (k-1) (2*z+1)) fuel a)
    (allowance k l r a) (FillResult u m n l r i k es s a)

def Fill (im : Image) (u pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (tree lf m n : Nat) (l r : Tr) (i k z : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {a : HalfP} {fuel : Nat},
    l.cap+r.cap ≤ fuel+a.s → (i = 1 → es = []) → Walk.Env s u pos tops ds →
    s.pc = 0x2d7c → Here s i → Live u m n l r i es s a →
    FillRunF im u pos tops ds tree lf m n l r i k z es fuel s a

theorem next_tip (hw : Walk.At im) (blocks : Blocks im) (site : Site u i k z (.tip n)) :
    Next im u pos tops ds tree lf i k z (.tip n) := by
  intro s A env pc here x6 at' ev idx lt
  cases A with
  | join => exact at'.elim
  | tip es =>
    change es.length < n at lt
    obtain ⟨⟨d,rfl,_⟩,il,hk,ii,hz⟩ := site
    have eq : k = 0 := by omega
    clear hk
    subst k
    rw [d] at hz ii lt
    have act := env.eighth hw blocks pc hz (by rw [← ii]; exact here) x6 lt tree lf
    rw [← ii] at act
    rw [nextP,if_pos (show es.length < fLimit u i.log2 by rw [d]; exact lt)]
    refine Amt.bind act ?_ ?_
    · have h := Nat.mul_le_mul_right (price 0) (show es.length+1 ≤ fLimit u (u+3) from lt)
      rw [Nat.succ_mul] at h
      simp only [remaining,Tr.lazyAt,paid,d,Z.fz]
      change _ + 768 ≤ _ at h; omega
    · rintro t e fee b bill ⟨hb,res⟩
      refine Amt.pure ⟨?_,True.intro,?_,?_⟩
      · simp only [Even,List.length_append,List.length_cons,List.length_nil,d]; omega
      · simp only [paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]; omega
      · simp only [if_true]
        refine ⟨?_,.tip es,e,rfl,rfl,ev,idx,s,Travel.refl,at',here,?_⟩
        · simp only [paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
          have : price 0 = 768 := by decide
          omega
        · rw [Staged,if_pos (by omega)]; exact res

theorem next_join (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (site : Site u i k z (.join m n l r)) (il : 2 ≤ i)
    (fill : Fill im u pos tops ds tree lf m n l r i k z) :
    Next im u pos tops ds tree lf i k z (.join m n l r) := by
  intro s A env pc here _ at' ev idx lt
  cases A with
  | tip => exact at'.elim
  | join es L R st q =>
    change es.length < n at lt
    have posk : 0 < k := by have := site.ht; have := depth site.shape.2.2.1; omega
    rw [if_neg (by omega)] at pc
    have run := fill (a := ⟨L,R,st,q⟩) (fuel := l.cap+r.cap) (es := es)
      (by omega) (by omega) env pc here ⟨at',ev,idx⟩
    have space := remaining_join (m := m) (st := st) (q := q) (k := k)
      lt ev.2.2.2.1 ev.2.2.2.2
    have bridge : 35+feeAt k+88 ≤ price k := by
      have := cost k (site.small env.hi)
      unfold feeAt price; omega
    rw [nextP,if_pos lt]
    unfold FillRunF at run
    refine Amt.bind run (by simp only [allowance,Z.fz]; omega) ?_
    rintro t ⟨ok,⟨a,b,j,qs⟩⟩ fee calls le ⟨trip,⟨data,even,refs⟩,spent,exit⟩
    dsimp only at data even refs spent exit
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false] at exit
      refine Amt.pure ⟨even,refs,?_,?_⟩
      · simp only [amount,paid] at spent ⊢; omega
      · simp only [Bool.false_eq_true,if_false]
        refine ⟨?_,exit.2.1,rfl,trip,data⟩
        have := exit.1; simp only [amount,paid,Z.fz] at this ⊢; omega
    | true =>
      simp only [if_true] at exit
      obtain ⟨bill,pt,ne,there⟩ := exit
      cases qs with
      | nil => exact absurd rfl ne
      | cons p tail =>
        have act := join_entry (tree := tree) (lf := lf) hc hw blocks (trip.frame.env env)
          il site.shape site.ix site.bound pt there data even refs lt
        rw [← site.ht] at act
        refine Amt.bind act ?_ ?_
        · simp only [allowance,Z.fz] at le ⊢; omega
        · rintro w e c blocks hc' ⟨hb,left,right,v,move,atV,node,stage⟩
          refine Amt.pure ⟨⟨by simp; omega,even.2⟩,refs.pop e left right,?_,?_⟩
          · simp only [amount,paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
              at spent ⊢
            omega
          · simp only [if_true]
            refine ⟨?_,.join es a b j tail,e,rfl,rfl,⟨even.1,even.2⟩,
              ⟨fun g hg => refs.1 g (List.mem_cons_of_mem _ hg),refs.2⟩,
              v,trip.trans move,atV,node,stage⟩
            simp only [amount,paid,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
              at bill ⊢
            omega

theorem Live.same (f : Live u m n l r i es s h)
    (hu : 4 ≤ u) (hv : u ≤ 6) (site : Site u i k z (.join m n l r))
    (mem : ∀ a, t.getMem a = s.getMem a) : Live u m n l r i es t h :=
  ⟨f.tree.move hu hv site.lo site.shape f.even f.refs (Kept.of_eq mem)
    (fun _ _ _ => Same.of_eq mem),f.even,f.refs⟩

theorem fill_stop (hc : At im) (site : Site u i k z (.join m n l r)) (env : Walk.Env s u pos tops ds)
    (pc : s.pc = 0x2d7c) (here : Here s i) (f : Live u m n l r i es s h)
    (enough : l.cap+r.cap ≤ fuel+h.s)
    (stop : h.q ≠ [] ∨ fuel = 0 ∨
      (plan u).capacity (2*i+h.s%2) ≤ countAt s (stateAddr (2*i+h.s%2))) :
    FillRunF im u pos tops ds tree lf m n l r i k z es fuel s h := by
  unfold FillRunF
  by_cases wait : h.q ≠ []
  · have ans : ∀ nl nr, fillP m nl nr fuel h = pure (true,h) := by
      intro nl nr
      have empty := List.isEmpty_eq_false_iff.mpr wait
      cases fuel <;> simp [fillP,empty]
    rw [ans]
    exact Amt.pure ⟨Travel.refl,f,by simp,by simp [pc,wait,here]⟩
  have empty := not_not.mp wait
  obtain ⟨_,ll,lr,el,er⟩ := f.even
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  have left := (al.recorded site.kids.1.shape el rfl).1
  have right := (ar.recorded site.kids.2.shape er rfl).1
  have full : (plan u).capacity (2*i+h.s%2) ≤ countAt s (stateAddr (2*i+h.s%2)) := by
    rcases stop with w|e|g
    · contradiction
    · have := Z.Even.capZ el
      have := Z.Even.capZ er
      rcases Nat.mod_two_eq_zero_or_one h.s with eq|eq
      · rw [eq,Nat.add_zero,site.kids.1.cap,left]; omega
      · rw [eq,site.kids.2.cap,right]; omega
    · exact g
  rw [empty] at cur
  obtain ⟨t,c,fee,step,_,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_neg (Nat.not_lt.mpr full)] at exit
  have ans : ∀ ctx, fillP m (nextP ctx l (k-1) (2*z)) (nextP ctx r (k-1) (2*z+1))
      fuel h = pure (false,h) := by
    intro ctx
    cases fuel with
    | zero => simp [fillP,empty]
    | succ fuel =>
      by_cases side : h.s%2 = 0
      · rw [side,Nat.add_zero,site.kids.1.cap,left] at full
        simp [fillP,empty,side,Z.next_full el full]
        rw [← empty]
      · rw [show h.s%2 = 1 by omega,site.kids.2.cap,right] at full
        simp [fillP,empty,side,Z.next_full er full]
        rw [← empty]
  rw [ans]
  refine (Amt.steps (Q := FillResult u m n l r i k es s h) (k1 := 13) (K := 0)
    step fee fee (Amt.pure ?_)).mono (by unfold allowance; omega) (fun _ _ _ _ _ g => g)
  refine ⟨Travel.same reg (by decide) mem,f.same env.lo env.hi site mem,by simp,?_⟩
  simp only [Bool.false_eq_true,if_false]
  exact ⟨by omega,exit,empty⟩

theorem resume {c calls : Nat} {b : HalfP}
    (bill : fee+88+amount price k h ≤ amount price k b)
    (num : calls+amount ftsWeight k h = amount ftsWeight k b)
    (trip : Travel u s v i) (limit : c ≤ 75) (step : Steps im t (c-12) c v)
    (live : Live u m n l r i es v b)
    (run : FillRunF im u pos tops ds tree lf m n l r i k z es fuel v b) :
    Amt im t (fillP m (nextP (context u pos tops ds tree lf) l (k-1) (2*z))
      (nextP (context u pos tops ds tree lf) r (k-1) (2*z+1)) fuel b)
      (remaining (k-1) l h.l + remaining (k-1) r h.r + max (Z.fz l) (Z.fz r) - fee)
      (fun w y d q => FillResult u m n l r i k es s h w y (13+(fee+d)) (calls+q)) := by
  have ml := paid_le (k := k-1) (w := price) live.even.2.2.2.1
  have mr := paid_le (k := k-1) (w := price) live.even.2.2.2.2
  unfold FillRunF at run
  refine (Amt.steps (k1 := 75) (K := allowance k l r b) step (by omega) limit
    (run.mono le_rfl ?_)).mono ?_ (fun _ _ _ _ _ g => g)
  · rintro w y d q _ ⟨move,st,ct,budget⟩
    refine ⟨trip.trans move,st,by omega,?_⟩
    split at budget <;> rename_i eq
    · rw [if_pos eq]; exact ⟨by have := budget.1; omega,budget.2⟩
    · rw [if_neg eq]; exact ⟨by have := budget.1; omega,budget.2⟩
  · unfold allowance remaining; unfold amount at bill; omega

theorem fill_left (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x2d7c) (here : Here s i)
    (f : Live u m n l r i es s h) (root : i = 1 → es = []) (empty : h.q = [])
    (side : h.s%2 = 0)
    (lt : countAt s (stateAddr (2*i+h.s%2)) < (plan u).capacity (2*i+h.s%2))
    (next : Next im u pos tops ds tree lf (2*i) (k-1) (2*z) l)
    (again : ∀ {w : MachineState} {b : HalfP}, b.s = h.s+1 → w.pc = 0x2d7c → Here w i →
      Frame s w → Live u m n l r i es w b → FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b) :
    FillRunF im u pos tops ds tree lf m n l r i k z es (fuel+1) s h := by
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  obtain ⟨_,_,_,el,er⟩ := f.even
  obtain ⟨_,_,xl,xr⟩ := f.refs
  rw [empty] at cur
  obtain ⟨v,c,fee,step,node,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_pos lt] at exit
  have ct := (al.recorded site.kids.1.shape el rfl).1
  simp only [side,Nat.add_zero,ct,site.kids.1.cap,← site.kids.1.ht] at node exit lt
  have start : Travel u s v (2*i) := Travel.same reg (by decide) mem
  have fv := f.same env.lo env.hi site mem
  have run := next (start.frame.env env) exit.1 node exit.2 fv.tree.2.2.2.2.1 el xl lt
  have il := site.lo
  have ih := site.limit
  unfold FillRunF
  rw [fillP,if_neg (by simp [empty]),if_pos side,
    show allowance k l r h = 13 + (remaining (k-1) l h.l + remaining (k-1) r h.r +
      max (Z.fz l) (Z.fz r)) by unfold allowance; omega]
  refine Amt.steps step fee fee (Amt.bind run (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨eb,ib,num,res⟩
  dsimp only at eb ib num res
  have change (w : MachineState) (b : PSt) (trip : Travel u v w (2*i))
      (len : b.es = h.l.es) (at' : StateAt u w l (2*i) b) (ev : Even l b) (idx : Indexed b) :
      Travel u s w i ∧ Live u m n l r i es w ⟨b,h.r,h.s,[]⟩ := by
    have out := start.trans trip
    have up := out.up (a := 0) (by decide)
    have g := out.far i il ih (fun sub => by have := sub.geZ; omega)
    have sub : Under u s w (2*i+1) := fun j b hi =>
      out.far j (by have := b.geZ; omega) hi (fun a => Sub.neZ il a b)
    have sibling := ar.move env.lo env.hi (by omega) site.kids.2.shape er xr
      (g.kids _ (by omega) (by omega)) sub
    exact ⟨up,f.change env.lo env.hi il site.shape root empty up g
      at' sibling ev er idx xr len rfl⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at res ⊢
    obtain ⟨bill,pt,len,trip,at'⟩ := res
    obtain ⟨up,move⟩ := change t b trip len at' eb ib
    refine Amt.pure ⟨up,?_,by simp only [amount]; omega,?_⟩
    · simpa only [empty] using move
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by simp only [amount]; omega,pt,empty⟩
  | true =>
    simp only [if_true] at res ⊢
    obtain ⟨bill,B,e,rfl,len,ev,idx,w,trip,at',there,stage⟩ := res
    obtain ⟨up,move⟩ := change w B trip len at' ev idx
    obtain ⟨out,c,limit,put,pout,node',write,done⟩ :=
      move.left hw env.lo env.hi (up.frame.env env).desc il site.shape root side there
        ((up.frame.env env).args 0 (by decide)).sp stage eb ib
    have all := up.trans write
    exact resume (h := h) (by simp only [amount]; omega)
      (by simp only [amount]; omega) all limit put done
      (again rfl pout node' all.frame done)

theorem fill_right (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x2d7c) (here : Here s i)
    (f : Live u m n l r i es s h) (root : i = 1 → es = []) (empty : h.q = [])
    (side : h.s%2 = 1)
    (lt : countAt s (stateAddr (2*i+h.s%2)) < (plan u).capacity (2*i+h.s%2))
    (next : Next im u pos tops ds tree lf (2*i+1) (k-1) (2*z+1) r)
    (again : ∀ {w : MachineState} {b : HalfP}, b.s = h.s+1 → w.pc = 0x2d7c → Here w i →
      Frame s w → Live u m n l r i es w b → FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b) :
    FillRunF im u pos tops ds tree lf m n l r i k z es (fuel+1) s h := by
  obtain ⟨_,_,cur,_,al,ar⟩ := f.tree
  obtain ⟨_,_,_,el,er⟩ := f.even
  obtain ⟨_,_,xl,xr⟩ := f.refs
  rw [empty] at cur
  obtain ⟨v,c,fee,step,node,reg,mem,exit⟩ :=
    descend hc pc env.lo env.hi env.desc site.lo site.limit here cur
  rw [if_pos lt] at exit
  have ct := (ar.recorded site.kids.2.shape er rfl).1
  simp only [side,ct,site.kids.2.cap,← site.kids.2.ht] at node exit lt
  have start : Travel u s v (2*i+1) := Travel.same reg (by decide) mem
  have fv := f.same env.lo env.hi site mem
  have run := next (start.frame.env env) exit.1 node exit.2 fv.tree.2.2.2.2.2 er xr lt
  have il := site.lo
  have ih := site.limit
  unfold FillRunF
  rw [fillP,if_neg (by simp [empty]),if_neg (by omega : ¬ h.s%2 = 0),
    show allowance k l r h = 13 + (remaining (k-1) l h.l + remaining (k-1) r h.r +
      max (Z.fz l) (Z.fz r)) by unfold allowance; omega]
  refine Amt.steps step fee fee (Amt.bind run (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨eb,ib,num,res⟩
  dsimp only at eb ib num res
  have change (w : MachineState) (b : PSt) (trip : Travel u v w (2*i+1))
      (len : b.es = h.r.es) (at' : StateAt u w r (2*i+1) b) (ev : Even r b) (idx : Indexed b) :
      Travel u s w i ∧ Live u m n l r i es w ⟨h.l,b,h.s,[]⟩ := by
    have out := start.trans trip
    have up := out.up (a := 1) (by decide)
    have g := out.far i il ih (fun sub => by have := sub.geZ; omega)
    have sub : Under u s w (2*i) := fun j b hi =>
      out.far j (by have := b.geZ; omega) hi (fun a => Sub.neZ il b a)
    have sibling := al.move env.lo env.hi (by omega) site.kids.1.shape el xl
      (g.kids _ (by omega) (by omega)) sub
    exact ⟨up,f.change env.lo env.hi il site.shape root empty up g
      sibling at' el ev xl idx rfl len⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at res ⊢
    obtain ⟨bill,pt,len,trip,at'⟩ := res
    obtain ⟨up,move⟩ := change t b trip len at' eb ib
    refine Amt.pure ⟨up,?_,by simp only [amount]; omega,?_⟩
    · simpa only [empty] using move
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by simp only [amount]; omega,pt,empty⟩
  | true =>
    simp only [if_true] at res ⊢
    obtain ⟨bill,B,e,rfl,len,ev,idx,w,trip,at',there,stage⟩ := res
    obtain ⟨up,move⟩ := change w B trip len at' ev idx
    obtain ⟨out,c,limit,put,pout,node',write,done⟩ :=
      move.right hw env.lo env.hi (up.frame.env env).desc il site.shape root side there
        ((up.frame.env env).args 0 (by decide)).sp stage eb ib
    have all := up.trans write
    exact resume (h := h) (by simp only [amount]; omega)
      (by simp only [amount]; omega) all limit put done
      (again rfl pout node' all.frame done)

theorem fill_ok (hc : At im) (hw : Walk.At im) (site : Site u i k z (.join m n l r))
    (left : Next im u pos tops ds tree lf (2*i) (k-1) (2*z) l)
    (right : Next im u pos tops ds tree lf (2*i+1) (k-1) (2*z+1) r) :
    Fill im u pos tops ds tree lf m n l r i k z := by
  intro s es a fuel enough root env pc here f
  induction fuel generalizing s a with
  | zero => exact fill_stop hc site env pc here f enough (Or.inr (Or.inl rfl))
  | succ fuel ih =>
    by_cases wait : a.q ≠ []
    · exact fill_stop hc site env pc here f enough (Or.inl wait)
    have empty := not_not.mp wait
    by_cases room : countAt s (stateAddr (2*i+a.s%2)) < (plan u).capacity (2*i+a.s%2)
    · have again {w : MachineState} {b : HalfP} (step : b.s = a.s+1) (pw : w.pc = 0x2d7c)
          (node : Here w i) (fx : Frame s w) (live : Live u m n l r i es w b) :
          FillRunF im u pos tops ds tree lf m n l r i k z es fuel w b :=
        ih (by omega) (fx.env env) pw node live
      rcases Nat.mod_two_eq_zero_or_one a.s with side|side
      · exact fill_left hc hw site env pc here f root empty side room left again
      · exact fill_right hc hw site env pc here f root empty side room right again
    · exact fill_stop hc site env pc here f enough (Or.inr (Or.inr (Nat.le_of_not_gt room)))

theorem next_ok (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (site : Site u i k z tr) (il : 2 ≤ i) : Next im u pos tops ds tree lf i k z tr := by
  induction tr generalizing i k z with
  | tip => exact next_tip hw blocks site
  | join m n l r left right =>
    have := site.lo
    intro s A env
    exact next_join hc hw blocks site il (fill_ok hc hw site
      (left site.kids.1 (by omega)) (right site.kids.2 (by omega))) env

theorem root_fill (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (shape : Describes u 0 (.join m n l r)) :
    Fill im u pos tops ds tree lf m n l r 1 (u+3) 0 := by
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  intro s es a fuel enough root env
  exact fill_ok hc hw site (next_ok hc hw blocks site.kids.1 (by decide))
    (next_ok hc hw blocks site.kids.2 (by decide)) enough root env

theorem Site.failure (site : Site u i k z tr) : Z.fz tr ≤ 27*k+6 := by
  induction tr generalizing i k z with
  | tip => simp [Z.fz]
  | join m n l r hl hr =>
    have := hl site.kids.1
    have := hr site.kids.2
    have := site.ht
    have := depth site.shape.2.2.1
    rw [Z.fz]; omega

theorem root_slab (hu : 4 ≤ u) (hv : u ≤ 6) (lo : 2 ≤ i) (hi : i ≤ 3)
    (shape : Describes u i.log2 tr) (data : StateAt u s tr i A) (ev : Even tr A) :
    RootSlab s ((plan u).entry i) A := by
  obtain ⟨_,le,save⟩ := data.recorded shape ev rfl
  have lg : i.log2 < 2 := (Nat.log2_lt (by omega)).mpr (by omega)
  rw [ListAt,if_neg (by omega)] at save
  obtain ⟨al,lb,ub,cap⟩ := slab hu hv lo ((Nat.log2_lt (by omega)).mp (by omega))
  exact RootSlab.of_saved save al lb (by unfold MS_TAB_END; omega) (by omega)

structure Waiting (u m n : Nat) (l r : Tr) (t : MachineState) (h : HalfP) : Prop where
  pc : t.pc = 0x2fc0
  live : Live u m n l r 1 [] t {h with q := h.q.tail}
  before : ∃ s p q, Cursor (plan u) s 1 h.s h.q ∧ MemEqOutside (takeRange 1) s t ∧
    h.q = p::q ∧ t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1)
  valid : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length
  short : h.q.length ≤ max l.cap r.cap
  here : Here t 1
  left : RootSlab t ((plan u).entry 2) h.l
  right : RootSlab t ((plan u).entry 3) h.r

theorem Live.short (live : Live u m n l r i es s h) :
    h.q.length ≤ max l.cap r.cap := by
  obtain ⟨_,xs,_,ch,eq⟩ := live.tree.2.2.1
  unfold partners at eq
  have sub : xs ⊆ List.range (max l.cap r.cap) := by
    intro x hx
    have e := live.refs.1
    rw [eq] at e
    have z := e _ (List.mem_map_of_mem hx)
    have := Z.Even.capZ live.even.2.2.2.1
    have := Z.Even.capZ live.even.2.2.2.2
    rw [List.mem_range]
    split at z <;> simp only at z <;> omega
  rw [eq,List.length_map]
  simpa using (List.subperm_of_subset (Retry.Job.chain_nodup ch) sub).length_le

theorem dequeue (hc : At im) (env : Walk.Env s u pos tops ds)
    (shape : Describes u 0 (.join m n l r)) (pc : s.pc = 0x2d7c) (here : Here s 1)
    (live : Live u m n l r 1 [] s h) (ne : h.q ≠ []) :
    ∃ t c, c ≤ 35 ∧ Steps im s c c t ∧ Travel u s t 1 ∧ Waiting u m n l r t h := by
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  obtain ⟨L,R,st,qs⟩ := h
  cases qs with
  | nil => exact absurd rfl ne
  | cons p q =>
    obtain ⟨t,c,fee,step,pt,_,pop⟩ := dispatch (z := 0) hc env pc shape (by decide)
      rfl here live.tree live.even live.refs
    obtain ⟨far,next⟩ := pop.tree env.lo env.hi le_rfl shape live.tree live.even live.refs (fun _ => rfl)
    have mem : MemEqOutside (takeRange 1) s t := fun a ha =>
      pop.mem a (fun x hx => ha x (List.mem_append_left _ hx))
    refine ⟨t,c,fee,step,pop.travel (by decide) far,pt,
      ⟨next,live.even,⟨fun g hg => live.refs.1 g (List.mem_cons_of_mem _ hg),live.refs.2⟩⟩,
      ⟨s,p,q,live.tree.2.2.1,mem,rfl,pop.left,pop.right⟩,live.refs.1,live.short,pop.here,?_,?_⟩
    · exact root_slab env.lo env.hi (by decide) (by decide) site.kids.1.shape
        next.2.2.2.2.1 live.even.2.2.2.1
    · exact root_slab env.lo env.hi (by decide) (by decide) site.kids.2.shape
        next.2.2.2.2.2 live.even.2.2.2.2

def fillCost (u : Nat) (l r : Tr) (h : HalfP) :=
  remaining (u+2) l h.l + remaining (u+2) r h.r + 272

def RootResult (u m n : Nat) (l r : Tr) (s : MachineState) (h : HalfP)
    (t : MachineState) (y : Bool × HalfP) (fee blocks : Nat) :=
  Travel u s t 1 ∧ blocks + amount ftsWeight (u+3) h = amount ftsWeight (u+3) y.2 ∧
  if y.1 then fee+amount price (u+3) h ≤ amount price (u+3) y.2+35 ∧
    h.s < y.2.s ∧ Waiting u m n l r t y.2
  else t.pc = 0x2fbc ∧ y.2.q = [] ∧ Live u m n l r 1 [] t y.2

theorem root_run (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (shape : Describes u 0 (.join m n l r)) (env : Walk.Env s u pos tops ds)
    (pc : s.pc = 0x2d7c) (here : Here s 1) (live : Live u m n l r 1 [] s h) (empty : h.q = []) :
    let ctx := context u pos tops ds tree lf
    Amt im s (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (fillCost u l r h) (RootResult u m n l r s h) := by
  intro ctx
  have site : Site u 1 (u+3) 0 (.join m n l r) := ⟨shape,le_rfl,rfl,rfl,by decide⟩
  have small := site.failure
  rw [Z.fz] at small
  have := env.hi
  have budget : allowance (u+3) l r h + 35 ≤ fillCost u l r h := by
    simp only [allowance,fillCost,show u+3-1 = u+2 by omega]
    omega
  have run := root_fill (tree := tree) (lf := lf) hc hw blocks shape
    (fuel := l.cap+r.cap) (by omega) (fun _ => rfl) env pc here live
  unfold FillRunF at run
  have read := Wk.Amt.inv run (fill_advance _ h)
  rw [← bind_pure (fillP ..)]
  refine Amt.bind read (by omega) ?_
  rintro t y fee calls le ⟨⟨travel,data,spent,exit⟩,_,progress⟩
  split at exit <;> rename_i eq
  · obtain ⟨bill,pt,ne,node⟩ := exit
    obtain ⟨w,c,charge,step,move,wait⟩ := dequeue hc (travel.frame.env env) shape pt node data ne
    refine (Amt.steps (k1 := 35) (K := 0) step charge charge
      (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ g => g)
    refine ⟨travel.trans move,by omega,?_⟩
    rw [if_pos eq]
    exact ⟨by omega,progress empty ne,wait⟩
  · refine Amt.pure ⟨travel,by omega,?_⟩
    rw [if_neg eq]
    exact ⟨exit.2.1,exit.2.2,data⟩

theorem RootResult.blocks {y : Bool × HalfP} {b : Nat}
    (post : RootResult u m n l r s h t y fee b) :
    b + amount ftsWeight (u+3) h ≤ (Tr.join m n l r).lazyHard ftsWeight (u+3) := by
  rw [post.2.1,Tr.lazyHard]
  have ev : Even l y.2.l ∧ Even r y.2.r := by
    have result := post.2.2
    split at result
    · exact result.2.2.live.even.2.2.2
    · exact result.2.2.even.2.2.2
  exact Nat.add_le_add (paid_le ev.1) (paid_le ev.2)

def initial (l r : Tr) : HalfP := ⟨PSt.init l,PSt.init r,0,[]⟩

theorem initial_cost (u m n : Nat) (l r : Tr) :
    fillCost u l r (initial l r) + 130*(Tr.join m n l r).lazyHard ftsWeight (u+3) =
      192*(Tr.join m n l r).lazyHard (fun _ => 1) (u+3) +
      194*(Tr.join m n l r).lazyHard ftsWeight (u+3) + 272 := by
  simp only [fillCost,initial,remaining,Tr.lazyHard,paid_init,Nat.sub_zero,price_eq,
    show u+3-1 = u+2 by omega,← Retry.Job.most_eq]
  omega

theorem room_first (hu : 4 ≤ u) (hv : u ≤ 6) (eq : ftsShape u = .join m n l r) :
    fillCost u l r (initial l r) + 130*(ftsShape u).lazyHard ftsWeight (u+3) +
      SFit.sortBelow false (ftsShape u) + 1999728 = Wk.listBudget u := by
  have total := Wk.sum_tab (show u < 7 by omega)
  rw [Wk.tabTr,if_neg (by omega),Wk.msSum,if_neg (by omega),if_neg (by omega)] at total
  rw [eq] at total ⊢
  rw [initial_cost]
  omega

theorem first_run (hc : At im) (hw : Walk.At im) (blocks : Blocks im)
    (env : Walk.Env s u pos tops ds) (pc : s.pc = 0x2d7c) (here : Here s 1)
    (init : Packed.TreeAt (plan u) s (ftsShape u) 1 (PSt.init (ftsShape u)))
    (eq : ftsShape u = .join m n l r) :
    let ctx := context u pos tops ds tree lf
    Amt im s (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) (initial l r))
      (fillCost u l r (initial l r)) (RootResult u m n l r s (initial l r)) := by
  have shape := describes_fts env.lo
  rw [eq] at shape init
  exact root_run hc hw blocks shape env pc here
    ⟨StateAt.initial init,Z.even_init _,indexed_init (.join m n l r)⟩ rfl
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

variable {s t v : MachineState} {u i j a b k d z st m n : Nat} {l r : Tr}
  {es : List PEnt} {e : PEnt} {tip : Bool} {p : Nat × Nat} {q : List (Nat × Nat)}
variable {im : Image} {pos tree lf fee fuel : Nat} {tops : List (Node × Node)} {ds : List Nat}
  {A B : PSt} {h : HalfP} {tr : Tr}
theorem Waiting.offers {U : Up} {count : Nat} (hc : PartnersAt im) (ret : Word)
    (env : Walk.Env s u pos tops ds) (a : Waiting u m n l r s h)
    (uy : U.y = 0) (up : UpOK U) (fix : OfferFix U s)
    (offers : ub s 112 = W count) (budget : ub s 120 = W j)
    (nz : 1 ≤ count) (hn : count < 2 ^ 32) (hj : j < 2 ^ 32) :
    let v := (s.setReg .x3 ret).setPC rootPC
    let ctx := context u pos tops ds U.tree U.lf
    Amt im v (offP ctx (accU (skipOK 0) 0 U.cr) (u+3) h.l h.r h.q count j)
      (43 + 58*h.q.length + 13800*(j+1))
      (RootPost U 0xf90000 ((plan u).entry (2+h.s%2)) count j h v) := by
  intro v ctx
  obtain ⟨w,p,q,cur,mem,pq,xl,xr⟩ := a.before
  have large : 4 ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u+4)
  have ask : ∀ a b, ctx.ask (u+3) 0 0 a b = wireHWots U.y U.tree U.lf 0 a b := by
    simp [ctx,upCtx,uy]
  have main := packed_offers hc (s := v) (F := 0xf90000) (h := h) rfl cur mem pq a.valid
    a.here.row xl xr (env.desc.node 2 (by decide) (by omega)).2.1
    (env.desc.node 3 (by decide) (by omega)).2.1
    ⟨a.left.align,a.left.low,a.left.high,a.left.short,a.left.values⟩
    ⟨a.right.align,a.right.low,a.right.high,a.right.short,a.right.values⟩
    up (fix.placed (fun _ _ => rfl)) (env.args 0 (by decide)).sp
    (by decide) (by decide) (by decide) offers budget ask nz hn hj
  rw [uy] at main
  exact main

theorem offer_mem (mem : MemEqOutside (rootRange 0xf90000) s t)
    (a : Nat) (ok : a = 0xf90078 ∨ 0x1060 ≤ a ∧ a < 0x1260 ∨
      0x40000 ≤ a ∧ a < 0xb40000 ∧ (a < stateAddr 1+32 ∨ stateAddr 1+40 ≤ a)) :
    t.getMem (W a) = s.getMem (W a) := by
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [rootRange,UB]
  unfold stateAddr at *
  omega

theorem Waiting.restart (a : Waiting u m n l r s h) (hu : 4 ≤ u) (hv : u ≤ 6)
    (shape : Describes u 0 (.join m n l r)) (mem : MemEqOutside (rootRange 0xf90000) s t)
    (empty : t.getMem (W (stateAddr 1+32)) = 0) :
    Live u m n l r 1 [] t {h with q := []} := by
  have keep := offer_mem mem
  obtain ⟨kids,same⟩ := high_from (first := 2) (s := s) (t := t) (by decide) le_rfl hu hv
    (fun z zl zh => keep z (by unfold stateAddr; omega))
  have lim : 4 ≤ 2^(u+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u+4)
  have size : 1 < 2^(u+3) := Nat.one_lt_pow (by omega) (by decide)
  have sl : Describes u (2*1).log2 l := shape.2.2.1
  have sr : Describes u (2*1+1).log2 r := shape.2.2.2
  obtain ⟨⟨cnt,_,cur,ch,al,ar⟩,ev,ix⟩ := a.live
  have lc := (al.recorded sl ev.2.2.2.1 rfl).2.1
  have rc := (ar.recorded sr ev.2.2.2.2 rfl).2.1
  have row := keep (stateAddr 1+24) (by decide)
  refine ⟨⟨?_,?_,⟨by rw [row]; exact cur.1,[],by rw [empty]; rfl,True.intro,rfl⟩,?_,?_,?_⟩,
    ev,⟨by simp,ix.2⟩⟩
  · unfold countAt
    rw [row]
    exact cnt
  · simp [ListAt,show Nat.log2 1 = 0 from rfl,Saved,Entries,EntsAt]
  · obtain ⟨_,lo,hi⟩ := bucket hu hv le_rfl size
    exact queues_move (fun j jl jh => kids j jl (by omega))
      (fun z zl zh => keep z (by unfold stateAddr; omega)) hu hv le_rfl size shape.1 lc rc ch
  · exact al.move hu hv (by decide) sl ev.2.2.2.1 ix.2.2.1 (kids _ le_rfl (by omega))
      (fun j sub => same j sub.geZ)
  · exact ar.move hu hv (by decide) sr ev.2.2.2.2 ix.2.2.2 (kids _ (by decide) (by omega))
      (fun j sub => same j (by have := sub.geZ; omega))

theorem restart_env (env : Walk.Env s u pos tops ds)
    (regs : RegsPreserved Retry.changed s t) (radix : t.getReg .x23 = 135)
    (mem : MemEqOutside (rootRange 0xf90000) s t) : Walk.Env t u pos tops ds := by
  refine env_keep env (Walk.rows_keep env.lo env.hi env.desc ?_)
    (regs _ (by decide)) (regs _ (by decide)) radix ?_
  · intro k hk n hn
    apply offer_mem mem
    unfold stateAddr
    omega
  · intro a _ ha
    apply offer_mem mem
    unfold stateAddr
    omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Route
