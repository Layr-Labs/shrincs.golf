-- Modified 2026-12-18 by Kasimir. Only the paired controller and its generic frame helpers remain.
-- Modified 2026-12-18 by Kasimir. Added the paired middle-rank
-- implementation with explicit machine states and instruction bounds.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # F rounds and per-owner weighted rank lookup in the signer -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Frames -/

theorem getMem_frame {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {n : Nat} (hn : n < 2 ^ 64)
    (hd : ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
  h _ (by rw [bv_ofNat_toNat_of_lt hn]; exact hd)

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {nd : Node} (h : MemEqOutside rs s t) {n : Nat} (hn : n + 16 < 2 ^ 64)
    (hd : ∀ r ∈ rs, n + 16 < r.1 ∨ r.2 ≤ n) (hs : NodeAt s (BitVec.ofNat 64 n) nd) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k, BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := fun k => bv_ofNat_add n k
  have q : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 (n + k)) = s.getMem (BitVec.ofNat 64 (n + k)) := fun k hk =>
    getMem_frame h (by omega) fun r hr => by have := hd r hr; omega
  refine ⟨(q 0 (by omega)).trans hs.1, ?_, ?_⟩
  · have := hs.2.1; rw [e 8] at this ⊢; exact (q 8 (by omega)).trans this
  · have := hs.2.2; rw [e 16] at this ⊢; exact (q 16 (by omega)).trans this

theorem frame_of_eq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside [] s t := fun a _ => h a

theorem frame_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t)
    (hs : ∀ n : Nat, (∀ r ∈ r₂, n < r.1 ∨ r.2 ≤ n) → ∀ r ∈ r₁, n < r.1 ∨ r.2 ≤ n) : MemEqOutside r₂ s t := fun a ha => h a (hs _ ha)

theorem cost_add {a b : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h₁ : Cost a K₁ B₁) (h₂ : Cost b K₂ B₂) : Cost (a.add b) (K₁ + K₂) (B₁ + B₂) := by
  simp only [Cost, ExecCost.add, Nat.mul_add] at *; omega
theorem cost_steps {k y K : Nat} (h : y ≤ K) : Cost ⟨k, y, 0, 0⟩ K 0 := by simp only [Cost]; omega
theorem cost_mono {c : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h : Cost c K₁ B₁) (hK : K₁ ≤ K₂) (hB : B₁ ≤ B₂) : Cost c K₂ B₂ := by
  simp only [Cost] at *; omega

/-! ### Constants of the rounds -/

/-- 1 in the round that also writes the guard slot. -/
def gSlot (r : Nat) : Nat := if r = 14 then 1 else 0
/-- Edge slots of the first `n` rounds. -/
def eEnd : Nat → Nat
  | 0 => 0
  | r + 1 => ftsEdgeOff r + roundL r
theorem eEnd_eq : ∀ r < 15, eEnd r = ftsEdgeOff r := by decide
theorem eEnd_le : ∀ r < 16, eEnd r ≤ 46 := by decide
theorem eEnd_succ (r : Nat) (h : r < 15) : eEnd (r + 1) = eEnd r + roundL r := by rw [eEnd_eq r h]; rfl

theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide

/-- At most this many owners in round `r`. -/
def nCap (r : Nat) : Nat := if r = 0 then 64 else 512
theorem nOwners_cap (p : HTPos) (r : Nat) : nOwners p.U r ≤ nCap r ∧ 0 < nOwners p.U r := by
  unfold nOwners nCap HTPos.U
  rcases uLog_mem p with h | h | h <;> rw [h] <;> split_ifs <;> decide

theorem owner_lt (gd : GoodDigest) {r : Nat} (_hr : r < 15) : gd.owner r < nOwners gd.pos.U r := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  obtain ⟨h0, h1, h2⟩ := CodeW.Mean.owner_lt hU gd.ch
  unfold GoodDigest.owner nOwners
  rcases r with _ | _ | r
  · simpa using h0
  · rw [if_neg (by omega), if_pos rfl]; exact lt_min h1 (h2 1)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h2 _


end ShrincsGolfCandidate.S2769.Machine.FtsSignP

-- 2026-12-18, Kasimir. Point the signer at the two paired books and
-- dispatch all 15 rounds to the shared nine-bit lookup. Based on
-- FtsSignBase in PR 1008, 95b69c39d6fd.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open PairedVerify (Item atOwner_spec)
open FtsSignP (nOwners_cap nCap uLog_mem)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

open Survive (roundCap RO_F_ROUNDS RO_F_R1_SYN RO_F_R1_SYN_CAP)

set_option maxHeartbeats 1000000
abbrev W := BitVec.ofNat 64
def ownerShift (r : Nat) := if r = 0 then 9 else 6
def roundDst (r dst : Nat) := if r = 0 then 0xc0000 else dst
def splitAtOwner (U r : Nat) := if r = 1 ∧ U = 16 then 96 else 0

/-- s8 holds the rank. s9 and s10 point to the default caps and book.
Only the first 96 owners in the narrow second round override both pointers.
The preparation pass and the owner subroutine preserve the saved registers. -/
def controller : List (BitVec 32) := [
  0x00fa0137#32, 0x000a0437#32, 0x000a84b7#32, 0x00e00b13#32, 0x003b1313#32, 0x000012b7#32,
  0x006282b3#32, 0x4002b983#32, 0x4802b903#32, 0x5002bc03#32, 0x00000a13#32, 0x20000a93#32,
  0x00600b93#32, 0x00000d93#32, 0x01000cb7#32, 0xd38c8c93#32, 0x006c8cb3#32, 0x00100293#32,
  0x0762e263#32, 0x000012b7#32, 0x1182b283#32, 0x020b1063#32, 0x00100a93#32, 0x005a9ab3#32,
  0x00900b93#32, 0x000c04b7#32, 0x00fffd37#32, 0xfb0d0d13#32, 0x0580006f#32, 0x00400313#32,
  0x02629063#32, 0x10000a93#32, 0x06000d93#32, 0x00ffed37#32, 0x7b0d0d13#32, 0x00ffecb7#32,
  0x7a0c8c93#32, 0x0340006f#32, 0x00ffdd37#32, 0x790d0d13#32, 0x00ffdcb7#32, 0x780c8c93#32,
  0x0200006f#32, 0x00e00293#32, 0x01629863#32, 0x00ffdd37#32, 0x380d0d13#32, 0x00c0006f#32,
  0x00fead37#32, 0xcc0d0d13#32, 0x090000ef#32, 0x000c8793#32, 0x000d0293#32, 0x01ba7a63#32,
  0x00ffe2b7#32, 0xfa028293#32, 0x00ffe7b7#32, 0xf9078793#32, 0x002c1313#32, 0x006282b3#32,
  0x0002c303#32, 0x0012c383#32, 0x0022ce03#32, 0x0032ce83#32, 0x000012b7#32, 0x2462b023#32,
  0x2472b423#32, 0x25c2b823#32, 0x25d2bc23#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32,
  0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x017a1733#32, 0x00e48733#32, 0x6c4000ef#32,
  0x001a0a13#32, 0xf95a68e3#32, 0x00040293#32, 0x00048413#32, 0x00028493#32, 0xfffb0b13#32,
  0xec0b50e3#32, 0x3650006f#32]

theorem controller_length : controller.length = 86 := rfl
abbrev At (im : Image) := CodeAt im 0x54bc controller
abbrev pc (i : Nat) : Word := 0x54bc + W (4*i)
abbrev cut (i n : Nat) := (controller.drop i).take n

variable {im : Image} {s t : MachineState} {gd : Item} {r i src dst : Nat}

theorem At.sub (h : At im) (i n : Nat) (hn : i+n ≤ 86) :
    CodeAt im (pc i) (cut i n) := CodeAt.sub h i n hn

macro "mid_fts_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cut $i $k) (pc $i) $k)

mid_fts_block initial 0 4
mid_fts_block readRound 4 15
mid_fts_block readU 19 3
mid_fts_block first 22 7
mid_fts_block narrow 29 2
mid_fts_block raw 31 7
mid_fts_block wide 38 5
mid_fts_block later 43 2
mid_fts_block last 45 3
mid_fts_block mid 48 2
mid_fts_block prepare 50 1
mid_fts_block testOwner 51 3
mid_fts_block synthetic 54 4
mid_fts_block loadRank 58 2
mid_fts_block saveRank 64 5
mid_fts_block returnOwner 78 2
mid_fts_block swapRound 80 5
mid_fts_block search 85 1

structure Args (s : MachineState) (gd : Item) (r src dst : Nat) : Prop where
  sp : s.getReg .x2 = 0xfa0000
  h8 : s.getReg .x8 = W src
  h9 : s.getReg .x9 = W dst
  h18 : s.getReg .x18 = W (gd.owner r)
  h19 : s.getReg .x19 = W (gd.ch.leaf r)
  h21 : s.getReg .x21 = W (nOwners gd.pos.U r)
  h22 : s.getReg .x22 = W r
  h23 : s.getReg .x23 = W (ownerShift r)
  h24 : s.getReg .x24 = W (index gd r)
  h25 : s.getReg .x25 = W (roundCap gd.pos.U 96 r)
  h26 : s.getReg .x26 = W (ptr gd.pos.U 96 r)
  h27 : s.getReg .x27 = W (splitAtOwner gd.pos.U r)

theorem Args.keep (a : Args s gd r src dst) (h : RegsPreserved (.x20 :: callerClob) s t) :
    Args t gd r src dst := by
  constructor
  all_goals intros; rw [h _ (by decide)]
  exacts [a.sp,a.h8,a.h9,a.h18,a.h19,a.h21,a.h22,a.h23,a.h24,a.h25,a.h26,a.h27]

theorem start_run (hc : At im) (hp : s.pc = 0x54bc) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc 4 ∧ t.getReg .x2 = 0xfa0000 ∧
      t.getReg .x8 = 0xa0000 ∧ t.getReg .x9 = 0xa8000 ∧ t.getReg .x22 = 14 ∧ t.mem = s.mem :=
  ⟨_,symRun_sound initial (hc.sub 0 4 (by decide)) s hp trivial,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read_run (hc : At im) (hp : s.pc = pc 4) (hr : r < 15)
    (h22 : s.getReg .x22 = W r) (dg : DigMem s gd) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = (if 1 < r then pc 43 else pc 19) ∧
      t.getReg .x18 = W (gd.owner r) ∧ t.getReg .x19 = W (gd.ch.leaf r) ∧
      t.getReg .x24 = W (index gd r) ∧ t.getReg .x20 = 0 ∧
      t.getReg .x21 = 512 ∧ t.getReg .x23 = 6 ∧ t.getReg .x25 = W (RO_F_ROUNDS+8*r) ∧
      t.getReg .x27 = 0 ∧ RegsPreserved [.x5,.x6,.x18,.x19,.x20,.x21,.x23,.x24,.x25,.x27] s t ∧
      t.mem = s.mem := by
  have shift : s.getReg .x22 <<< 3 = W (8*r) := by
    rw [h22,bv_shl_ofNat_eq r 3 (by decide) (by omega), Nat.mul_comm]; rfl
  have valid (k : Nat) (hk : k ≤ 5376) (ha : k%8 = 0) :
      accessValid (W (8*r) + W k) 8 = true := by
    rw [bv_ofNat_add]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  refine ⟨_,symRun_sound readRound (hc.sub 4 15 (by decide)) s hp ?_,?_,?_,?_,?_,rfl,rfl,rfl,?_,rfl,
    SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [Result.obligs,readRound.res,Result.toState_getReg,Result.toState_pc,
    Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,CmpOp.eval,RegFile.get,
    BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,shift]
  · exact ⟨valid 5376 (by decide) (by decide),valid 5248 (by decide) (by decide),valid 5120 (by decide) (by decide)⟩
  · simp only [h22,bv_ult_eq,bv_ofNat_toNat_of_lt (by omega : r < 2^64),decide_eq_true_eq]
    rfl
  · rw [BitVec.add_comm]; exact dg.owners r hr
  · rw [BitVec.add_comm]; exact dg.leaves r hr
  · rw [BitVec.add_comm]; exact dg.words ⟨r,hr⟩
  · rw [BitVec.add_comm]; exact bv_ofNat_add RO_F_ROUNDS (8*r)

theorem roundPre (hc : At im) (hp : s.pc = pc 4) (hr : r < 15) (dg : DigMem s gd)
    (sp : s.getReg .x2 = 0xfa0000) (a : s.getReg .x8 = W src) (b : s.getReg .x9 = W dst)
    (h22 : s.getReg .x22 = W r) :
    ∃ t k, k ≤ 28 ∧ Steps im s k k t ∧ t.pc = 0x5614 ∧ t.getReg .x1 = pc 51 ∧
      t.getReg .x20 = 0 ∧ Args t gd r src (roundDst r dst) ∧ t.mem = s.mem := by
  obtain ⟨v,run,pos,own,leaf,rank,zero,num,shift,cap,limit,regs,mem⟩ := read_run hc hp hr h22 dg
  have v2 := (regs _ (by decide)).trans sp
  have v8 := (regs _ (by decide)).trans a
  have v9 := (regs _ (by decide)).trans b
  have vr := (regs _ (by decide)).trans h22
  have finish : ∀ u k, k ≤ 27 → Steps im s k k u → u.pc = pc 50 →
      u.getReg .x20 = 0 → Args u gd r src (roundDst r dst) → u.mem = s.mem →
      ∃ t k, k ≤ 28 ∧ Steps im s k k t ∧ t.pc = 0x5614 ∧ t.getReg .x1 = pc 51 ∧
        t.getReg .x20 = 0 ∧ Args t gd r src (roundDst r dst) ∧ t.mem = s.mem :=
    fun u k hk st pp z env m => ⟨_,k+1,by omega,st.trans (symRun_sound prepare
      (hc.sub 50 1 (by decide)) u pp trivial),rfl,rfl,z,env.keep (SymState.regsPreserved rfl u _),m⟩
  by_cases late : 1 < r
  · rw [if_pos late] at pos
    have test := symRun_sound later (hc.sub 43 2 (by decide)) v pos trivial
    let u := later.res.toState v
    have pu : u.pc = if r = 14 then pc 45 else pc 48 := by
      change (if (14#64 != v.getReg .x22) then pc 48 else pc 45) = _
      rw [vr]; interval_cases r <;> rfl
    have hn : nOwners gd.pos.U r = 512 := by simp [nOwners,show r ≠ 0 by omega,show r ≠ 1 by omega]
    have cp : roundCap gd.pos.U 96 r = RO_F_ROUNDS + 8*r := if_neg (by omega)
    have cut0 : splitAtOwner gd.pos.U r = 0 := if_neg (by omega)
    have sh : ownerShift r = 6 := if_neg (by omega)
    have dd : roundDst r dst = dst := if_neg (by omega)
    by_cases h : r = 14
    · rw [if_pos h] at pu
      refine finish _ _ (by decide) ((run.trans test).trans
        (symRun_sound last (hc.sub 45 3 (by decide)) u pu trivial)) rfl zero
        ⟨v2,v8,by rw [dd]; exact v9,own,leaf,by rw [hn]; exact num,vr,by rw [sh]; exact shift,
          rank,by rw [cp]; exact cap,?_,by rw [cut0]; exact limit⟩ mem
      rw [h]; rfl
    · rw [if_neg h] at pu
      refine finish _ _ (by decide) ((run.trans test).trans
        (symRun_sound mid (hc.sub 48 2 (by decide)) u pu trivial)) rfl zero
        ⟨v2,v8,by rw [dd]; exact v9,own,leaf,by rw [hn]; exact num,vr,by rw [sh]; exact shift,
          rank,by rw [cp]; exact cap,?_,by rw [cut0]; exact limit⟩ mem
      simp only [ptr,if_neg (show r ≠ 0 by omega),if_neg (show r ≠ 1 by omega),if_neg h]; rfl
  rw [if_neg late] at pos
  have test := symRun_sound readU (hc.sub 19 3 (by decide)) v pos (by simp [Result.obligs, readU.res, Oblig.all])
  let u := readU.res.toState v
  have log : u.getReg .x5 = W gd.pos.uLog := (congrFun mem _).trans dg.uLog
  have pu : u.pc = if r = 0 then pc 22 else pc 29 := by
    change (if (v.getReg .x22 != 0#64) then pc 29 else pc 22) = _
    rw [vr]; rcases (show r = 0 ∨ r = 1 by omega) with e|e <;> rw [e] <;> rfl
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [if_pos rfl] at pu
    refine finish _ _ (by decide) ((run.trans test).trans
      (symRun_sound first (hc.sub 22 7 (by decide)) u pu trivial)) rfl zero
      ⟨v2,v8,rfl,own,leaf,?_,vr,rfl,rank,cap,rfl,limit⟩ mem
    change 1#64 <<< ((u.getReg .x5).toNat % 64) = W gd.pos.U
    rw [log,HTPos.U]; rcases uLog_mem gd.pos with h|h|h <;> rw [h] <;> rfl
  rw [if_neg (by decide)] at pu
  have test' := symRun_sound narrow (hc.sub 29 2 (by decide)) u pu trivial
  let y := narrow.res.toState u
  have py : y.pc = if gd.pos.uLog = 4 then pc 31 else pc 38 := by
    change (if (u.getReg .x5 != 4#64) then pc 38 else pc 31) = _
    rw [log]; rcases uLog_mem gd.pos with h|h|h <;> rw [h] <;> rfl
  by_cases h : gd.pos.uLog = 4
  · rw [if_pos h] at py
    refine finish _ _ (by decide) (((run.trans test).trans test').trans
      (symRun_sound raw (hc.sub 31 7 (by decide)) y py trivial)) rfl zero
      ⟨v2,v8,v9,own,leaf,?_,vr,shift,rank,?_,?_,?_⟩ mem
    all_goals rw [HTPos.U,h]; rfl
  · rw [if_neg h] at py
    refine finish _ _ (by decide) (((run.trans test).trans test').trans
      (symRun_sound wide (hc.sub 38 5 (by decide)) y py trivial)) rfl zero
      ⟨v2,v8,v9,own,leaf,?_,vr,shift,rank,?_,?_,?_⟩ mem
    all_goals rw [HTPos.U]; rcases uLog_mem gd.pos with e|e|e <;> first | contradiction | (rw [e]; first | exact num | exact limit | rfl)

/-- For U16 there are exactly 256 owners in round one, so the first
three lanes occupy one interval. Both wider cases use the wide book. -/
theorem rank_choice {U : Nat} (hi : i < nOwners U r) :
    (if i < splitAtOwner U r then RO_F_R1_SYN else ptr U 96 r) = ptr U i r ∧
    (if i < splitAtOwner U r then RO_F_R1_SYN_CAP else roundCap U 96 r) = roundCap U i r := by
  by_cases h : r = 1 ∧ U = 16
  · rcases h with ⟨rfl,rfl⟩
    change i < 256 at hi
    have e : CodeW.lane1 i < 3 ↔ i < 96 := by unfold CodeW.lane1; omega
    by_cases h : i < 96
    · rw [if_pos (show i < splitAtOwner 16 1 from h),if_pos (show i < splitAtOwner 16 1 from h)]
      simp only [roundCap, Survive.rankCap,Survive.rankBase,ptr,if_neg (by decide : ¬ (1:Nat) = 0),if_true,if_pos (e.mpr h)]
      exact ⟨trivial,rfl⟩
    · rw [if_neg (show ¬i < splitAtOwner 16 1 from h),if_neg (show ¬i < splitAtOwner 16 1 from h)]
      simp only [roundCap, Survive.rankCap,Survive.rankBase,ptr,if_neg (by decide : ¬ (1:Nat) = 0),if_true,if_neg (mt e.mp h)]
      exact ⟨rfl,rfl⟩
  · simp only [splitAtOwner,if_neg h,Nat.not_lt_zero,if_false,roundCap,Survive.rankCap,Survive.rankBase,ptr]
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega

theorem dispatch (hc : At im) (hp : s.pc = pc 51) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) :
    ∃ t k, k ≤ 7 ∧ Steps im s k k t ∧ t.pc = pc 58 ∧
      t.getReg .x5 = W (ptr gd.pos.U i r) ∧ t.getReg .x15 = W (roundCap gd.pos.U i r) ∧
      RegsPreserved callerClob s t ∧ t.mem = s.mem := by
  let u := testOwner.res.toState s
  have st := symRun_sound testOwner (hc.sub 51 3 (by decide)) s hp trivial
  have reg : RegsPreserved callerClob s u := SymState.regsPreserved rfl s _
  have bound : i < 512 := lt_of_lt_of_le hi ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split <;> decide))
  have small : splitAtOwner gd.pos.U r < 2^64 := by unfold splitAtOwner; split <;> decide
  have pu : u.pc = if i < splitAtOwner gd.pos.U r then pc 54 else pc 58 := by
    change (if !(s.getReg .x20).ult (s.getReg .x27) then pc 58 else pc 54) = _
    rw [ow,a.h27,Dig.bv_ult_nat (by omega) small]
    by_cases h : i < splitAtOwner gd.pos.U r <;> simp [h]
  obtain ⟨b,c⟩ := rank_choice hi
  split_ifs at pu b c
  · exact ⟨_,7,le_rfl,st.trans (symRun_sound synthetic (hc.sub 54 4 (by decide)) u pu trivial),
      rfl,congrArg W b,congrArg W c,reg.trans (SymState.regsPreserved (clob := callerClob) rfl u _) (by decide) (by decide),rfl⟩
  · exact ⟨_,3,by decide,st,pu,a.h26.trans (congrArg W b),a.h25.trans (congrArg W c),reg,rfl⟩

theorem load_run (hc : At im) (hp : s.pc = pc 58) (hr : r < 15)
    (ro : BookMem s) (base : s.getReg .x5 = W (ptr gd.pos.U i r))
    (rank : s.getReg .x24 = W (index gd r)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc 64 ∧ RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧
      t.mem = s.mem ∧ t.getReg .x6 = W ((ownerDigits gd r i).getD 0 0) ∧
      t.getReg .x7 = W ((ownerDigits gd r i).getD 1 0) ∧
      t.getReg .x28 = W ((ownerDigits gd r i).getD 2 0) ∧
      t.getReg .x29 = W ((ownerDigits gd r i).getD 3 0) := by
  let k := (index gd r)
  have bound : k < width r := index_lt gd r
  have lim : k < 512 := lt_of_lt_of_le bound (width_le _)
  have addr : s.getReg .x5 + (s.getReg .x24 <<< 2) = W (ptr gd.pos.U i r + 4*k) := by
    rw [base,rank,bv_shl_ofNat_eq k 2 (by decide) (by omega),bv_ofNat_add,Nat.mul_comm k]; rfl
  have val (j : Nat) (hj : j < 4) :
      (s.getByte (W (ptr gd.pos.U i r + 4*k) + W j)).zeroExtend 64 =
        W ((ownerDigits gd r i).getD j 0) := by
    rw [bv_ofNat_add,Nat.add_assoc,← index_owner]
    exact ro.load gd.pos.U i r k j hr bound hj
  have ok (j : Nat) (hj : j < 4) :
      accessValid (W (ptr gd.pos.U i r + 4*k) + W j) 1 = true := by
    have room := (ptr_bounds gd.pos.U i r).2
    unfold MEMORY_BYTES at room
    rw [bv_ofNat_add]
    exact accessValid_of_nat _ _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)

  let u := loadRank.res.toState s
  have st := symRun_sound loadRank (hc.sub 58 2 (by decide)) s hp trivial
  have u5 : u.getReg .x5 = W (ptr gd.pos.U i r + 4*k) := addr
  let digit (j : Nat) := W ((ownerDigits gd r i).getD j 0)
  have read (j : Nat) (hj : j < 4) (v : MachineState) (rd : Reg)
      (hf : fetch im v = some (.base (.LBU rd .x5 (BitVec.ofNat 12 j))))
      (ptr : v.getReg .x5 = u.getReg .x5) (m : v.mem = s.mem) :
      Steps im v 1 1 ((v.setReg rd (digit j)).setPC (v.pc+4)) := by
    have e : signExtend12 (BitVec.ofNat 12 j) = W j := by interval_cases j <;> rfl
    have h := Steps.of_lbu hf (by rw [ptr,u5,e]; exact ok j hj)
    have b : ∀ a, v.getByte a = s.getByte a := by
      intro q; simp only [MachineState.getByte,MachineState.getMem,m]
    rw [ptr,u5,e,b,val j hj] at h
    exact h
  let x := (u.setReg .x6 (digit 0)).setPC (u.pc+4)
  let y := (x.setReg .x7 (digit 1)).setPC (x.pc+4)
  let z := (y.setReg .x28 (digit 2)).setPC (y.pc+4)
  have r0 := read 0 (by decide) u .x6 ((CodeAt.fetch_at hc 60 _ rfl u rfl).trans rfl) rfl rfl
  have r1 := read 1 (by decide) x .x7 ((CodeAt.fetch_at hc 61 _ rfl x rfl).trans rfl) rfl rfl
  have r2 := read 2 (by decide) y .x28 ((CodeAt.fetch_at hc 62 _ rfl y rfl).trans rfl) rfl rfl
  have r3 := read 3 (by decide) z .x29 ((CodeAt.fetch_at hc 63 _ rfl z rfl).trans rfl) rfl rfl
  refine ⟨_,(((st.trans r0).trans r1).trans r2).trans r3,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro reg hr'
  cases reg <;> first | rfl | exact absurd (by decide) hr'

theorem save_run (hc : At im) (hp : s.pc = pc 64) (hr : r < 15)
    (a : s.getReg .x6 = W ((ownerDigits gd r i).getD 0 0))
    (b : s.getReg .x7 = W ((ownerDigits gd r i).getD 1 0))
    (c : s.getReg .x28 = W ((ownerDigits gd r i).getD 2 0))
    (d : s.getReg .x29 = W ((ownerDigits gd r i).getD 3 0)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc 69 ∧ RegsPreserved [.x5] s t ∧
      MemEqOutside [(0x1240,0x1260)] s t ∧ OwnerDigs t gd r i := by
  refine ⟨_,symRun_sound saveRank (hc.sub 64 5 (by decide)) s hp
    (by simp [Result.obligs, saveRank.res, Oblig.all]),rfl,SymState.regsPreserved rfl s _,?_,?_⟩
  · intro j hj
    have h : j.toNat < 0x1240 ∨ 0x1260 ≤ j.toNat := hj _ List.mem_cons_self
    change (if j = 4696 then s.getReg .x29 else if j = 4688 then s.getReg .x28 else
      if j = 4680 then s.getReg .x7 else if j = 4672 then s.getReg .x6 else s.getMem j) = _
    have ne (k : Word) (hk : 4672 ≤ k.toNat ∧ k.toNat < 4704) : j ≠ k := by rintro rfl; omega
    rw [if_neg (ne 4696 (by decide)), if_neg (ne 4688 (by decide)),
      if_neg (ne 4680 (by decide)), if_neg (ne 4672 (by decide))]
  · intro j hj
    have len : (CodeW.capsAt gd.pos.U i r).length ≤ 4 := by
      unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
    have : j < 4 := lt_of_lt_of_le hj ((atOwner_spec gd.pos.U i gd.c hr).1.le.trans len)
    interval_cases j
    exacts [a,b,c,d]

theorem lookup (hc : At im) (hp : s.pc = pc 51) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) (hr : r < 15)
    (ro : BookMem s) :
    ∃ t k, k ≤ 18 ∧ Steps im s k k t ∧ t.pc = pc 69 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x1240,0x1260)] s t ∧
      OwnerDigs t gd r i ∧ t.getReg .x15 = W (roundCap gd.pos.U i r) := by
  obtain ⟨u,n,hn,st,pu,base,cap,ru,mu⟩ := dispatch hc hp a ow hi
  obtain ⟨v,ld,pv,rv,mv,d0,d1,d2,d3⟩ := load_run hc pu hr
    ⟨fun j hj => (congrFun mu _).trans (ro.edge j hj),
      fun j hj => (congrFun mu _).trans (ro.mid j hj)⟩ base ((ru _ (by decide)).trans a.h24)
  obtain ⟨t,wr,pt,rt,mt,out⟩ := save_run hc pv hr d0 d1 d2 d3
  exact ⟨t,n+6+5,by omega,(st.trans ld).trans wr,pt,
    (ru.trans rv (c := callerClob) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun j hj => (mt j hj).trans (congrFun (mv.trans mu) _),out,
    (rt _ (by decide)).trans ((rv _ (by decide)).trans cap)⟩

end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
