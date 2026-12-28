import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.DigCw
namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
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
def gSlot (r : Nat) : Nat := if r = 14 then 1 else 0
def eEnd : Nat → Nat
  | 0 => 0
  | r + 1 => ftsEdgeOff r + roundL r
theorem eEnd_eq : ∀ r < 15, eEnd r = ftsEdgeOff r := by decide
theorem eEnd_le : ∀ r < 16, eEnd r ≤ 46 := by decide
theorem eEnd_succ (r : Nat) (h : r < 15) : eEnd (r + 1) = eEnd r + roundL r := by rw [eEnd_eq r h]; rfl
theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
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
def controller : List (BitVec 32) := [
  0x00fa0137#32, 0x000a0437#32, 0x000a84b7#32, 0x00e00b13#32, 0x003b1313#32, 0x000013b7#32,
  0x006382b3#32, 0x4002b983#32, 0x4802b903#32, 0x5002bc03#32, 0x00000a13#32, 0x20000a93#32,
  0x00600b93#32, 0x00000d93#32, 0x01000cb7#32, 0xd38c8c93#32, 0x006c8cb3#32, 0x00100293#32,
  0x0562ea63#32, 0x1183b283#32, 0x020b1063#32, 0x00100a93#32, 0x005a9ab3#32, 0x00900b93#32,
  0x000c04b7#32, 0x00fffd37#32, 0xfb0d0d13#32, 0x0500006f#32, 0x00400313#32, 0x00629c63#32,
  0x10000a93#32, 0x06000d93#32, 0x00ffed37#32, 0x7b0d0d13#32, 0x00c0006f#32, 0x00ffdd37#32,
  0x790d0d13#32, 0xff0d0c93#32, 0x12c0006f#32, 0xff2b0293#32, 0x00029863#32, 0x00ffdd37#32,
  0x380d0d13#32, 0xfb5fe06f#32, 0x00fead37#32, 0xcc0d0d13#32, 0x10c0006f#32, 0x000c8793#32,
  0x000d0293#32, 0x01ba7863#32, 0x00ffe2b7#32, 0xfa028293#32, 0xff028793#32, 0x002c1313#32,
  0x006282b3#32, 0x00428393#32, 0x00001337#32, 0x0002ce03#32, 0x25c33023#32, 0x00128293#32,
  0x00830313#32, 0xfe7298e3#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x017a1733#32, 0x00e48733#32, 0x825ff0ef#32, 0x001a0a13#32,
  0xf95a6ee3#32, 0x00040293#32, 0x00048413#32, 0x00028493#32, 0xfffb0b13#32, 0xec0b5ee3#32,
  0xd38fe06f#32]
theorem controller_length : controller.length = 79 := rfl
abbrev At (im : Image) := CodeAt im 0x5188 controller
abbrev pc (i : Nat) : Word := 0x5188 + W (4*i)
abbrev cut (i n : Nat) := (controller.drop i).take n
variable {im : Image} {s t : MachineState} {gd : Item} {r i src dst : Nat}
theorem At.sub (h : At im) (i n : Nat) (hn : i+n ≤ 79) :
    CodeAt im (pc i) (cut i n) := CodeAt.sub h i n hn
macro "mid_fts_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cut $i $k) (pc $i) $k)
mid_fts_block initial 0 4
mid_fts_block readRound 4 15
mid_fts_block readU 19 2
mid_fts_block first 21 7
mid_fts_block narrow 28 2
mid_fts_block raw 30 5
mid_fts_block wideHead 35 2
mid_fts_block wideTail 37 2
mid_fts_block later 39 2
mid_fts_block last 41 3
mid_fts_block mid 44 3
mid_fts_block testOwner 47 3
mid_fts_block synthetic 50 3
mid_fts_block loadRank 53 4
mid_fts_block storeStep 58 4
mid_fts_block returnOwner 71 2
mid_fts_block swapRound 73 5
mid_fts_block search 78 1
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
theorem start_run (hc : At im) (hp : s.pc = 0x5188) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc 4 ∧ t.getReg .x2 = 0xfa0000 ∧
      t.getReg .x8 = 0xa0000 ∧ t.getReg .x9 = 0xa8000 ∧ t.getReg .x22 = 14 ∧ t.mem = s.mem :=
  ⟨_,symRun_sound initial (hc.sub 0 4 (by decide)) s hp trivial,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem read_run (hc : At im) (hp : s.pc = pc 4) (hr : r < 15)
    (h22 : s.getReg .x22 = W r) (dg : DigMem s gd) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = (if 1 < r then pc 39 else pc 19) ∧
      t.getReg .x7 = 0x1000#64 ∧
      t.getReg .x18 = W (gd.owner r) ∧ t.getReg .x19 = W (gd.ch.leaf r) ∧
      t.getReg .x24 = W (index gd r) ∧ t.getReg .x20 = 0 ∧
      t.getReg .x21 = 512 ∧ t.getReg .x23 = 6 ∧ t.getReg .x25 = W (RO_F_ROUNDS+8*r) ∧
      t.getReg .x27 = 0 ∧ RegsPreserved [.x5,.x6,.x7,.x18,.x19,.x20,.x21,.x23,.x24,.x25,.x27] s t ∧
      t.mem = s.mem := by
  have shift : s.getReg .x22 <<< 3 = W (8*r) := by
    rw [h22,bv_shl_ofNat_eq r 3 (by decide) (by omega), Nat.mul_comm]; rfl
  have valid (k : Nat) (hk : k ≤ 5376) (ha : k%8 = 0) :
      accessValid (W (8*r) + W k) 8 = true := by
    rw [bv_ofNat_add]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  refine ⟨_,symRun_sound readRound (hc.sub 4 15 (by decide)) s hp ?_,?_,rfl,?_,?_,?_,rfl,rfl,rfl,?_,rfl,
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
    ∃ t k, k ≤ 28 ∧ Steps im s k k t ∧
      t.pc = (if r = 0 then pc 47 else if r = 14 then 0x41e8 else 0x534c) ∧
      (r = 14 → t.getReg .x5 = 0#64) ∧
      t.getReg .x20 = 0 ∧ Args t gd r src (roundDst r dst) ∧ t.mem = s.mem := by
  obtain ⟨v,run,pos,v7,own,leaf,rank,zero,num,shift,cap,limit,regs,mem⟩ := read_run hc hp hr h22 dg
  have v2 := (regs _ (by decide)).trans sp
  have v8 := (regs _ (by decide)).trans a
  have v9 := (regs _ (by decide)).trans b
  have vr := (regs _ (by decide)).trans h22
  by_cases late : 1 < r
  · rw [if_pos late] at pos
    have test := symRun_sound later (hc.sub 39 2 (by decide)) v pos trivial
    let u := later.res.toState v
    have pu : u.pc = if r = 14 then pc 41 else pc 44 := by
      simp only [u, Result.toState_pc, later.res, E.eval, CmpOp.eval, BinOp.eval, vr]
      interval_cases r <;> rfl
    have hn : nOwners gd.pos.U r = 512 := by simp [nOwners,show r ≠ 0 by omega,show r ≠ 1 by omega]
    have cp : roundCap gd.pos.U 96 r = RO_F_ROUNDS + 8*r := if_neg (by omega)
    have cut0 : splitAtOwner gd.pos.U r = 0 := if_neg (by omega)
    have sh : ownerShift r = 6 := if_neg (by omega)
    have dd : roundDst r dst = dst := if_neg (by omega)
    by_cases h : r = 14
    · rw [if_pos h] at pu
      have hu5 : u.getReg .x5 = 0#64 := by
        simp only [u, Result.toState_getReg, later.res, RegFile.get, E.eval, BinOp.eval, vr, h]; rfl
      refine ⟨_,20,by decide,(run.trans test).trans (symRun_sound last (hc.sub 41 3 (by decide)) u pu trivial),
        by rw [if_neg (by omega), if_pos h]; rfl,
        fun _ => (SymState.regsPreserved (clob := [.x26]) rfl u _ .x5 (by decide)).trans hu5,
        zero,⟨v2,v8,by rw [dd]; exact v9,own,leaf,by rw [hn]; exact num,vr,by rw [sh]; exact shift,
          rank,by rw [cp]; exact cap,?_,by rw [cut0]; exact limit⟩,mem⟩
      rw [h]; rfl
    · rw [if_neg h] at pu
      refine ⟨_,20,by decide,(run.trans test).trans (symRun_sound mid (hc.sub 44 3 (by decide)) u pu trivial),
        by rw [if_neg (by omega), if_neg h]; rfl,fun e => absurd e h,
        zero,⟨v2,v8,by rw [dd]; exact v9,own,leaf,by rw [hn]; exact num,vr,by rw [sh]; exact shift,
          rank,by rw [cp]; exact cap,?_,by rw [cut0]; exact limit⟩,mem⟩
      simp only [ptr,if_neg (show r ≠ 0 by omega),if_neg (show r ≠ 1 by omega),if_neg h]; rfl
  rw [if_neg late] at pos
  have test := symRun_sound readU (hc.sub 19 2 (by decide)) v pos
    (by simp [Result.obligs, readU.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v7]; decide)
  let u := readU.res.toState v
  have log : u.getReg .x5 = W gd.pos.uLog := by
    simp only [u, Result.toState_getReg, readU.res, RegFile.get, E.eval, Addr.eval, v7]
    exact (congrFun mem _).trans dg.uLog
  have pu : u.pc = if r = 0 then pc 21 else pc 28 := by
    change (if (v.getReg .x22 != 0#64) then pc 28 else pc 21) = _
    rw [vr]; rcases (show r = 0 ∨ r = 1 by omega) with e|e <;> rw [e] <;> rfl
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [if_pos rfl] at pu
    refine ⟨_,24,by decide,(run.trans test).trans (symRun_sound first (hc.sub 21 7 (by decide)) u pu trivial),
      rfl,fun e => by omega,zero,⟨v2,v8,rfl,own,leaf,?_,vr,rfl,rank,cap,rfl,limit⟩,mem⟩
    change 1#64 <<< ((u.getReg .x5).toNat % 64) = W gd.pos.U
    rw [log,HTPos.U]; rcases uLog_mem gd.pos with h|h|h <;> rw [h] <;> rfl
  rw [if_neg (by decide)] at pu
  have test' := symRun_sound narrow (hc.sub 28 2 (by decide)) u pu trivial
  let y := narrow.res.toState u
  have py : y.pc = if gd.pos.uLog = 4 then pc 30 else pc 35 := by
    change (if (u.getReg .x5 != 4#64) then pc 35 else pc 30) = _
    rw [log]; rcases uLog_mem gd.pos with h|h|h <;> rw [h] <;> rfl
  by_cases h : gd.pos.uLog = 4
  · rw [if_pos h] at py
    have sRaw := symRun_sound raw (hc.sub 30 5 (by decide)) y py trivial
    let z := raw.res.toState y
    have sWT := symRun_sound wideTail (hc.sub 37 2 (by decide)) z rfl trivial
    let w := wideTail.res.toState z
    have hrz : RegsPreserved [.x25] z w := SymState.regsPreserved rfl z _
    have hz26 : z.getReg .x26 = W 0xffe7b0 := rfl
    have hw25 : w.getReg .x25 = W 0xffe7a0 := by
      simp only [w, Result.toState_getReg, wideTail.res, RegFile.get, E.eval, BinOp.eval, hz26]; rfl
    refine ⟨w,26,by decide,((((run.trans test).trans test').trans sRaw).trans sWT),
      rfl,fun e => by omega,((hrz .x20 (by decide)).trans zero),
      ⟨(hrz .x2 (by decide)).trans v2,(hrz .x8 (by decide)).trans v8,(hrz .x9 (by decide)).trans v9,
        (hrz .x18 (by decide)).trans own,(hrz .x19 (by decide)).trans leaf,
        (hrz .x21 (by decide)).trans (by rw [HTPos.U,h]; rfl),
        (hrz .x22 (by decide)).trans vr,(hrz .x23 (by decide)).trans shift,(hrz .x24 (by decide)).trans rank,
        hw25.trans (by rw [HTPos.U,h]; rfl),
        (hrz .x26 (by decide)).trans (hz26.trans (by rw [HTPos.U,h]; rfl)),
        (hrz .x27 (by decide)).trans (by rw [HTPos.U,h]; rfl)⟩,mem⟩
  · rw [if_neg h] at py
    have sWH := symRun_sound wideHead (hc.sub 35 2 (by decide)) y py trivial
    let z := wideHead.res.toState y
    have sWT := symRun_sound wideTail (hc.sub 37 2 (by decide)) z rfl trivial
    let w := wideTail.res.toState z
    have hrz : RegsPreserved [.x25] z w := SymState.regsPreserved rfl z _
    have hz26 : z.getReg .x26 = W 0xffd790 := rfl
    have hw25 : w.getReg .x25 = W 0xffd780 := by
      simp only [w, Result.toState_getReg, wideTail.res, RegFile.get, E.eval, BinOp.eval, hz26]; rfl
    refine ⟨w,23,by decide,((((run.trans test).trans test').trans sWH).trans sWT),
      rfl,fun e => by omega,((hrz .x20 (by decide)).trans zero),
      ⟨(hrz .x2 (by decide)).trans v2,(hrz .x8 (by decide)).trans v8,(hrz .x9 (by decide)).trans v9,
        (hrz .x18 (by decide)).trans own,(hrz .x19 (by decide)).trans leaf,
        (hrz .x21 (by decide)).trans (by rw [HTPos.U]; rcases uLog_mem gd.pos with e|e|e <;> first | contradiction | (rw [e]; exact num)),
        (hrz .x22 (by decide)).trans vr,(hrz .x23 (by decide)).trans shift,(hrz .x24 (by decide)).trans rank,
        hw25.trans (by rw [HTPos.U]; rcases uLog_mem gd.pos with e|e|e <;> first | contradiction | (rw [e]; rfl)),
        (hrz .x26 (by decide)).trans (hz26.trans (by rw [HTPos.U]; rcases uLog_mem gd.pos with e|e|e <;> first | contradiction | (rw [e]; rfl))),
        (hrz .x27 (by decide)).trans (by rw [HTPos.U]; rcases uLog_mem gd.pos with e|e|e <;> first | contradiction | (rw [e]; exact limit))⟩,mem⟩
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
theorem dispatch (hc : At im) (hp : s.pc = pc 47) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) :
    ∃ t k, k ≤ 6 ∧ Steps im s k k t ∧ t.pc = pc 53 ∧
      t.getReg .x5 = W (ptr gd.pos.U i r) ∧ t.getReg .x15 = W (roundCap gd.pos.U i r) ∧
      RegsPreserved callerClob s t ∧ t.mem = s.mem := by
  let u := testOwner.res.toState s
  have st := symRun_sound testOwner (hc.sub 47 3 (by decide)) s hp trivial
  have reg : RegsPreserved callerClob s u := SymState.regsPreserved rfl s _
  have bound : i < 512 := lt_of_lt_of_le hi ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split <;> decide))
  have small : splitAtOwner gd.pos.U r < 2^64 := by unfold splitAtOwner; split <;> decide
  have pu : u.pc = if i < splitAtOwner gd.pos.U r then pc 50 else pc 53 := by
    change (if !(s.getReg .x20).ult (s.getReg .x27) then pc 53 else pc 50) = _
    rw [ow,a.h27,Dig.bv_ult_nat (by omega) small]
    by_cases h : i < splitAtOwner gd.pos.U r <;> simp [h]
  obtain ⟨b,c⟩ := rank_choice hi
  split_ifs at pu b c
  · exact ⟨_,6,le_rfl,st.trans (symRun_sound synthetic (hc.sub 50 3 (by decide)) u pu trivial),
      rfl,congrArg W b,congrArg W c,reg.trans (SymState.regsPreserved (clob := callerClob) rfl u _) (by decide) (by decide),rfl⟩
  · exact ⟨_,3,by decide,st,pu,a.h26.trans (congrArg W b),a.h25.trans (congrArg W c),reg,rfl⟩
theorem load_save_run (hc : At im) (hp : s.pc = pc 53) (hr : r < 15)
    (ro : BookMem s) (base : s.getReg .x5 = W (ptr gd.pos.U i r))
    (rank : s.getReg .x24 = W (index gd r)) :
    ∃ t, Steps im s 24 24 t ∧ t.pc = pc 62 ∧ RegsPreserved [.x5,.x6,.x7,.x28] s t ∧
      MemEqOutside [(0x1240,0x1260)] s t ∧ OwnerDigs t gd r i := by
  let k := (index gd r)
  have bound : k < width r := index_lt gd r
  have lim : k < 512 := lt_of_lt_of_le bound (width_le _)
  have pb := ptr_bounds gd.pos.U i r
  have hmem : ptr gd.pos.U i r + 2048 ≤ 0x1000000 := pb.2
  let p := ptr gd.pos.U i r + 4 * k
  have hp_lo : 0x1260 ≤ p := by omega
  have hp_hi : p + 4 ≤ 0x1000000 := by omega
  have addr : s.getReg .x5 + (s.getReg .x24 <<< 2) = W p := by
    rw [base,rank,bv_shl_ofNat_eq k 2 (by decide) (by omega),bv_ofNat_add,Nat.mul_comm k]; rfl
  let digit (j : Nat) := W ((ownerDigits gd r i).getD j 0)
  have val (j : Nat) (hj : j < 4) : (s.getByte (W (p + j))).zeroExtend 64 = digit j := by
    dsimp only [digit]
    rw [show p + j = ptr gd.pos.U i r + (4 * k + j) by omega, ← index_owner]
    exact ro.load gd.pos.U i r k j hr bound hj
  have ok (j : Nat) (hj : j < 4) : accessValid (W (p + j)) 1 = true :=
    accessValid_of_nat _ _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
  let u0 := loadRank.res.toState s
  have st0 := symRun_sound loadRank (hc.sub 53 4 (by decide)) s hp trivial
  have r0 : RegsPreserved [.x5,.x6,.x7,.x28] s u0 := SymState.regsPreserved rfl s _
  have u0_5 : u0.getReg .x5 = W (p + 0) := by
    simp only [u0, Result.toState_getReg, loadRank.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, addr, Nat.add_zero]
  have u0_7 : u0.getReg .x7 = W (p + 4) := by
    simp only [u0, Result.toState_getReg, loadRank.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, addr, bv_ofNat_add]
  have u0_6 : u0.getReg .x6 = W (0x1000 + 8 * 0) := rfl
  have u0_m : MemEqOutside [(0x1240,0x1260)] s u0 := fun _ _ => rfl
  have step (j : Nat) (hj : j < 4) (v : MachineState)
      (vpc : v.pc = pc 57) (v5 : v.getReg .x5 = W (p + j)) (v7 : v.getReg .x7 = W (p + 4))
      (v6 : v.getReg .x6 = W (0x1000 + 8 * j)) (vm : MemEqOutside [(0x1240,0x1260)] s v) :
      ∃ w, Steps im v 5 5 w ∧ w.pc = (if j < 3 then pc 57 else pc 62) ∧
        w.getReg .x5 = W (p + (j + 1)) ∧ w.getReg .x7 = W (p + 4) ∧
        w.getReg .x6 = W (0x1000 + 8 * (j + 1)) ∧ RegsPreserved [.x5,.x6,.x7,.x28] v w ∧
        MemEqOutside [(0x1240,0x1260)] s w ∧
        w.getMem (W (0x1240 + 8 * j)) = digit j ∧
        ∀ q < j, w.getMem (W (0x1240 + 8 * q)) = v.getMem (W (0x1240 + 8 * q)) := by
    have hf : fetch im v = some (.base (.LBU .x28 .x5 0#12)) :=
      (CodeAt.fetch_at hc 57 _ rfl v vpc).trans rfl
    have hlbu := Steps.of_lbu hf (by rw [v5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact ok j hj)
    have hbyte : v.getByte (W (p + j)) = s.getByte (W (p + j)) := by
      simp only [MachineState.getByte]
      congr 1
      apply vm
      intro r' hr'
      simp only [List.mem_singleton] at hr'
      subst hr'
      right
      have hal : alignToDword (W (p + j)) = W ((p + j) / 8 * 8) := by
        unfold alignToDword
        apply BitVec.eq_of_getLsbD_eq; intro m hm64
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hm64, decide_true, Bool.true_and]
        have hmul : ((p + j) / 8 * 8).testBit m = (decide (3 ≤ m) && (p + j).testBit m) := by
          rw [show (p + j) / 8 * 8 = ((p + j) >>> 3) <<< 3 by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]]
          simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
          by_cases hk : 3 ≤ m
          · rw [decide_eq_true hk, Bool.true_and, Nat.add_sub_cancel' hk]; rfl
          · rw [decide_eq_false hk]; rfl
        have hm : (~~~7#64).getLsbD m = decide (3 ≤ m) := by
          clear * - hm64; interval_cases m <;> decide
        rw [hmul, hm, Bool.and_comm]
      rw [hal, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [v5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hbyte, val j hj] at hlbu
    let v' := (v.setReg .x28 (digit j)).setPC (v.pc + 4)
    have vp' : v'.pc = pc 58 := by change v.pc + 4 = _; rw [vpc]; rfl
    have v'5 : v'.getReg .x5 = W (p + j) := v5
    have v'6 : v'.getReg .x6 = W (0x1000 + 8 * j) := v6
    have v'7 : v'.getReg .x7 = W (p + 4) := v7
    have v'28 : v'.getReg .x28 = digit j := rfl
    have haddr : v'.getReg .x6 + 576#64 = W (0x1240 + 8 * j) := by
      rw [v'6, bv_ofNat_add]; apply congrArg W; omega
    have hst := symRun_sound storeStep (hc.sub 58 4 (by decide)) v' vp' (by
      simp only [Result.obligs, storeStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, haddr]
      exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
    let w := storeStep.res.toState v'
    have hne : (W (p + (j + 1)) != W (p + 4)) = decide (j < 3) := by
      by_cases hlt : j < 3
      · rw [decide_eq_true hlt, bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · rw [decide_eq_false hlt, show j + 1 = 4 by omega]; simp
    refine ⟨w, hlbu.trans hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w, Result.toState_pc, storeStep.res, E.eval, CmpOp.eval, BinOp.eval, v'5, v'7, bv_ofNat_add]
      rw [show p + j + 1 = p + (j + 1) by omega, hne]
      by_cases hlt : j < 3 <;> simp [hlt] <;> rfl
    · simp only [w, Result.toState_getReg, storeStep.res, RegFile.get, E.eval, BinOp.eval, v'5, bv_ofNat_add]
      apply congrArg W; omega
    · simp only [w, Result.toState_getReg, storeStep.res, RegFile.get, E.eval, v'7]
    · simp only [w, Result.toState_getReg, storeStep.res, RegFile.get, E.eval, BinOp.eval, v'6, bv_ofNat_add]
      apply congrArg W; omega
    · have hr1 : RegsPreserved [.x5,.x6,.x7,.x28] v' w := SymState.regsPreserved rfl v' _
      intro reg hreg
      have hr2 : v'.getReg reg = v.getReg reg := by
        cases reg <;> first | rfl | exact absurd (by decide) hreg
      exact (hr1 reg hreg).trans hr2
    · intro a ha
      have hout : a.toNat < 0x1240 ∨ 0x1260 ≤ a.toNat := ha _ List.mem_cons_self
      simp only [w, Result.toState_getMem, storeStep.res, memEval, Addr.eval, E.eval, haddr]
      rw [if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega)]
      exact vm a ha
    · simp only [w, Result.toState_getMem, storeStep.res, memEval, Addr.eval, E.eval, haddr, v'28, ite_true]
    · intro q hq
      simp only [w, Result.toState_getMem, storeStep.res, memEval, Addr.eval, E.eval, haddr]
      rw [if_neg (by intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
      rfl
  obtain ⟨u1, s1, p1, u1_5, u1_7, u1_6, r1, m1, d0_1, _⟩ := step 0 (by decide) u0 rfl u0_5 u0_7 u0_6 u0_m
  obtain ⟨u2, s2, p2, u2_5, u2_7, u2_6, r2, m2, d1_2, k2⟩ := step 1 (by decide) u1 p1 u1_5 u1_7 u1_6 m1
  obtain ⟨u3, s3, p3, u3_5, u3_7, u3_6, r3, m3, d2_3, k3⟩ := step 2 (by decide) u2 p2 u2_5 u2_7 u2_6 m2
  obtain ⟨u4, s4, p4, _, _, _, r4, m4, d3_4, k4⟩ := step 3 (by decide) u3 p3 u3_5 u3_7 u3_6 m3
  refine ⟨u4, (((st0.trans s1).trans s2).trans s3).trans s4, p4,
    fun reg hreg => (r4 reg hreg).trans ((r3 reg hreg).trans ((r2 reg hreg).trans ((r1 reg hreg).trans (r0 reg hreg)))),
    m4, ?_⟩
  intro j hj
  have len : (CodeW.capsAt gd.pos.U i r).length ≤ 4 := by
    unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
  have : j < 4 := lt_of_lt_of_le hj ((atOwner_spec gd.pos.U i gd.c hr).1.le.trans len)
  interval_cases j
  · exact (k4 0 (by decide)).trans ((k3 0 (by decide)).trans ((k2 0 (by decide)).trans d0_1))
  · exact (k4 1 (by decide)).trans ((k3 1 (by decide)).trans d1_2)
  · exact (k4 2 (by decide)).trans d2_3
  · exact d3_4
theorem lookup (hc : At im) (hp : s.pc = pc 47) (a : Args s gd r src dst)
    (ow : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) (hr : r < 15)
    (ro : BookMem s) :
    ∃ t k, k ≤ 30 ∧ Steps im s k k t ∧ t.pc = pc 62 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x1240,0x1260)] s t ∧
      OwnerDigs t gd r i ∧ t.getReg .x15 = W (roundCap gd.pos.U i r) := by
  obtain ⟨u,n,hn,st,pu,base,cap,ru,mu⟩ := dispatch hc hp a ow hi
  obtain ⟨t,ls,pt,rt,mt,out⟩ := load_save_run hc pu hr
    ⟨fun j hj => (congrFun mu _).trans (ro.edge j hj),
      fun j hj => (congrFun mu _).trans (ro.mid j hj)⟩ base ((ru _ (by decide)).trans a.h24)
  exact ⟨t,n+24,by omega,st.trans ls,pt,
    ru.trans rt (c := callerClob) (by decide) (by decide),
    fun j hj => (mt j hj).trans (congrFun mu _),out,
    (rt _ (by decide)).trans cap⟩
end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
