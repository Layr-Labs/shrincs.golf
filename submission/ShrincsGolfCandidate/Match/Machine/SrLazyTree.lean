-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
set_option debug.skipKernelTC true

section E1SrLazyHash

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 2).take 9) 0x1000#64 9
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block ht0 := symRun {} (CODE_ms_htip.take 1) 0x1000#64 1
shrincs_block ht1 := symRun {} ((CODE_ms_htip.drop 1).take 7) 0x1000#64 7
shrincs_block ht2 := symRun {} ((CODE_ms_htip.drop 8).take 4) 0x1000#64 4
shrincs_block pad := symRun { noAlias := true } (CODE_KG_tip_pad.take 34) 0x1000#64 34

variable {image : Image} {b : Word} {T : Tab}

theorem adad (b : Word) (i j : Nat) : b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) = ad b (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem callAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : CallAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

theorem ofN {x k : Nat} : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := (BitVec.ofNat_add _ _).symm

def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]


open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT)
open Scheme.Fold (wireFoldLeaf)

def padPC (b : Word) := if b = SG_PC_ms_search then SG_PC_tip_pad else KG_PC_tip_pad

theorem jumpPad (hb : SrShared image b) (s : MachineState) (p : s.pc = ad b 408) :
    Steps image s 1 1 (s.setPC (padPC b)) := by
  have h := hb.htip
  rw [← show 396 + 12 = 408 from rfl, ← adAdd] at p
  rcases hb.site with hsite | hsite <;> rw [hsite] at h p ⊢ <;>
    exact Row.hopAt (j := 12) h rfl rfl s p rfl

theorem jumpOut (hb : SrShared image b) (s : MachineState) (p : s.pc = ad (padPC b) 35) :
    Steps image s 1 1 (s.setPC (ad b 643)) := by
  have h := hb.pad
  rcases hb.site with hsite | hsite <;> rw [hsite] at h p ⊢ <;>
    exact Row.hopAt (j := 35) h rfl rfl s p rfl

def leafHdr (l x : Nat) := BitVec.ofNat 64 (256 + l * 4096 + x * 65536)

theorem indexHdr {l x : Nat} (hl : l < 4) (hx : x < 2048) :
    leafHdr l x >>> 16 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  unfold leafHdr
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega), tn (by unfold MEMORY_BYTES; omega)]
  omega

theorem adjust (hb : SrShared image b) (cc : CodeAt image (ad b 396) (CODE_ms_htip.take 12))
    {l x lf i : Nat} (hx : x < 2048) (idx : lf = x + (x - (i - T.tip0))) (s v : MachineState)
    (pre : Steps image s 8 8 v) (pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8))
    (r1 : RegsPreserved hCl s v) (m1 : ∀ a, v.getMem a = s.getMem a)
    (v6 : v.getReg .x6 = leafHdr l x) (v7 : v.getReg .x7 = BitVec.ofNat 64 x)
    (v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0)) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  by_cases le : x ≤ i - T.tip0
  · rw [if_pos le, adAdd] at pc
    rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at idx
    exact ⟨_, ⟨9,9,le_rfl,by decide,pre.trans (jumpPad hb v pc)⟩,rfl,
      fun r hr => r1 r hr, m1, idx.symm ▸ v6, idx.symm ▸ v7⟩
  rw [if_neg le] at pc
  have cc2 : CodeAt image (ad (ad b 396) 8) ((CODE_ms_htip.drop 8).take 4) := CodeAt.sub cc 8 4 (by decide)
  have a2 := symRun_reloc ht2 rfl cc2 v pc trivial
  generalize ez : ht2.res.pc.eval v + _ = w at a2
  let t := ht2.res.st.toState v w
  have p2 : t.pc = ad b 408 := ez.symm.trans ((bv_reloc_off (ad b 396) _ 4112#64 48#64 rfl).trans (adad b 396 12))
  have r2 : RegsPreserved hCl v t := SymState.regsPreserved (st := ht2.res.st) rfl v w
  have m2 := SymState.memEq_of_nil (st := ht2.res.st) rfl v w
  refine ⟨_, ⟨13,13,le_rfl,le_rfl,(pre.trans a2).trans (jumpPad hb t p2)⟩,rfl,
    fun r hr => (r2 r hr).trans (r1 r hr),fun a => (m2 a).trans (m1 a),?_,?_⟩
  · change t.getReg .x6 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v6, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega)]
    change leafHdr l x + (BitVec.ofNat 64 (x - (i - T.tip0)) <<< 16) = _
    rw [bv_shl_ofNat_eq _ 16 (by decide) (by omega)]
    unfold leafHdr; rw [ofN]; congr 1; omega
  · change t.getReg .x7 = _
    simp only [t, SymState.toState_getReg, ht2.res, RegFile.get, E.eval, BinOp.eval, v7, v11,
      bv_ofNat_sub (show i - T.tip0 ≤ x by omega) (by omega), ofN, idx]

theorem dispatch (hb : SrShared image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396)
    (hE : Env T s) {i l x lf : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hat : AtN T s i)
    (few : T.few = false) (hl : l < 4) (hx : x < 2048)
    (hw : T.w i.log2 6 + (BitVec.ofNat 64 i <<< 16) + 18446744073709551360#64 = leafHdr l x)
    (idx : lf = x + (x - (i - T.tip0))) :
    ∃ t, Run image s t 13 ∧ t.pc = padPC b ∧ RegsPreserved hCl s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = leafHdr l lf ∧ t.getReg .x7 = BitVec.ofNat 64 lf := by
  have cc : CodeAt image (ad b 396) (CODE_ms_htip.take 12) := by
    have H := hb.htip
    split at H <;> have h := CodeAt.sub H 0 12 (by decide) <;> rw [Nat.mul_zero, BitVec.add_zero] at h <;> exact h
  have c0 : CodeAt image (ad b 396) (CODE_ms_htip.take 1) := by
    have h := CodeAt.sub cc 0 1 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h; exact h
  have a0 := symRun_reloc ht0 rfl c0 s hpc trivial
  have z0 : ht0.res.pc.eval s + (ad b 396 - 4096#64) = ad (ad b 396) 1 := by
    simp only [ht0.res, E.eval, CmpOp.eval, hE.s7, few]
    exact bv_reloc_eq _ 4100#64 _ rfl
  rw [z0] at a0
  let u := ht0.res.st.toState s (ad (ad b 396) 1)
  have hc : CodeAt image (ad (ad b 396) 1) ((CODE_ms_htip.drop 1).take 7) := CodeAt.sub cc 1 7 (by decide)
  have g := hT.tip0
  have nd : T.Nd i := ⟨by omega, hi2⟩
  have e9 : u.getReg .x9 + 48#64 = BitVec.ofNat 64 (T.row i + 8 * 6) := by
    change s.getReg .x9 + _ = _; rw [hat.2]; exact ofN
  have a1 := symRun_reloc ht1 rfl hc u rfl (by
    simp only [Result.obligs, ht1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e9]
    exact rowOk hT nd (k := 6) (by decide))
  have e6 : u.getMem (u.getReg .x9 + 48#64) + (u.getReg .x8 <<< ((16#64).toNat % 64)) + 18446744073709551360#64 = leafHdr l x := by
    rw [e9]; change s.getMem _ + (s.getReg .x8 <<< 16) + _ = _
    rw [hat.1, rowW hT hE nd (by decide)]; exact hw
  have e11 : u.getReg .x8 - u.getReg .x20 = BitVec.ofNat 64 (i - T.tip0) := by
    change s.getReg .x8 - s.getReg .x20 = _
    rw [hat.1, hE.s4, bv_ofNat_sub hi (by omega)]
  generalize eqz : ht1.res.pc.eval u + _ = z at a1
  let v := ht1.res.st.toState u z
  have r1 : RegsPreserved hCl s v := fun r hr => (SymState.regsPreserved (st := ht1.res.st) (clob := hCl) rfl u z r hr).trans (SymState.regsPreserved (st := ht0.res.st) (clob := hCl) rfl s _ r hr)
  have m1 : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil (st := ht1.res.st) rfl u z a).trans (SymState.memEq_of_nil (st := ht0.res.st) rfl s _ a)
  have v6 : v.getReg .x6 = leafHdr l x := e6
  have v7 : v.getReg .x7 = BitVec.ofNat 64 x := by
    change v.getReg .x6 >>> 16 = _; rw [v6, indexHdr hl hx]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (i - T.tip0) := e11
  have pc : v.pc = ad (ad b 396) (if x ≤ i - T.tip0 then 12 else 8) := by
    change z = _; rw [← eqz]
    dsimp only [ht1.res, E.eval, CmpOp.eval, BinOp.eval]
    refine pcT ?_ rfl rfl
    change (! (v.getReg .x11).ult (v.getReg .x7)) = true ↔ _
    rw [v11, v7, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  have pre : Steps image s 8 8 v := a0.trans a1
  exact adjust (T := T) (i := i) hb cc hx idx s v pre pc r1 m1 v6 v7 v11

theorem mask3 (a b c : Node) :
    BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 2) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) := by
  have e : BitVec.ofNat 64 (nodeHiBit a) = BitVec.ofNat 64 (hiMaskOf [a]) := by
    simp [hiMaskOf]
  have f := hiMaskOf_or_append [a] b (by simp)
  change BitVec.ofNat 64 (hiMaskOf [a]) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< (1 : Nat)) = BitVec.ofNat 64 (hiMaskOf [a,b]) at f
  rw [e,f]
  exact hiMaskOf_or_append [a,b] c (by simp)

theorem header3 {l lf n : Nat} (hl : l < 4) (hf : lf < 1024) (hn : n < 128) (a b c : Node) :
    leafHdr l lf ||| (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40) ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf [a,b,c]) := by
  have e : leafHdr l lf = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 0 := by
    simp [leafHdr,packHdr0,KIND_WOTS_LEAF,Nat.mod_eq_of_lt (show l < 16 by omega),Nat.mod_eq_of_lt (show lf < 4096 by omega)]
  have m := hiMaskOf_lt_pow [a,b,c]
  rw [e, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40), ← BitVec.or_assoc, packHdr0_or_step _ _ _ _ _ hn,
    packHdr0_or_hiMask _ _ _ _ _ _ (by change _ < 8 at m; omega)]

theorem padOffset {lf : Nat} (hf : lf < 1024) :
    (BitVec.ofNat 64 lf + (BitVec.ofNat 64 lf <<< 1)) <<< 5 = BitVec.ofNat 64 (96 * lf) := by
  rw [bv_shl_ofNat_eq _ 1 (by decide) (by omega), ofN, bv_shl_ofNat_eq _ 5 (by decide) (by omega)]
  congr 1; omega

set_option maxHeartbeats 1500000 in
theorem padObl (s : MachineState) {lf : Nat} (hf : lf < 1024) (g : s.getReg .x7 = BitVec.ofNat 64 lf) :
    pad.res.obligs s := by
  have e : (s.getReg .x7 + (s.getReg .x7 <<< ((1#64).toNat % 64))) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (96 * lf) := by rw [g]; exact padOffset hf
  simp only [Result.obligs, pad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e, ofN]
  repeat' apply And.intro
  all_goals first
    | exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    | (intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)

def padState (s : MachineState) (p : Word) := pad.res.st.toState s p

theorem padFrame (s : MachineState) (p : Word) :
    MemEqOutside [(0x1000,0x1060)] s (padState s p) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1060) (by simp)
  simp only [pad.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)

theorem padHeader {l lf n : Nat} (s : MachineState) (p : Word) (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    (padState s p).getMem ADDR_HBUF = packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf [a,b,c]) := by
  have e : (s.getReg .x7 + (s.getReg .x7 <<< ((1#64).toNat % 64))) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (96 * lf) := by rw [v7]; exact padOffset hf
  simp at e
  have move (d : Nat) : s.getReg .x7 <<< 5 + s.getReg .x7 <<< 6 + BitVec.ofNat 64 d =
      BitVec.ofNat 64 (96 * lf + d) := by rw [e, ofN]
  have a2 := ha.2.2
  have b2 := hb.2.2
  have c2 := hc.2.2
  rw [ofN] at a2 b2 c2
  simp [padState, SymState.toState_getMem, pad.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, v6, v25, move]
  rw [show 96 * lf + 458768 = 458752 + 96 * lf + 16 by omega,
      show 96 * lf + 458800 = 458752 + 96 * lf + 32 + 16 by omega,
      show 96 * lf + 458832 = 458752 + 96 * lf + 64 + 16 by omega, a2, b2, c2, mask3]
  exact header3 hl hf hn a b c

def delta (s : MachineState) := (s.getReg .x7 + (s.getReg .x7 <<< 1)) <<< 5

theorem words8 (s : MachineState) (x0 x1 x2 x3 x4 x5 x6 x7 : E) :
    let ws : SymMem := [(⟨none,4096#64⟩,x0),
      (⟨none,4152#64⟩,x7),
      (⟨none,4144#64⟩,x6),
      (⟨none,4136#64⟩,x5),
      (⟨none,4128#64⟩,x4),
      (⟨none,4120#64⟩,x3),
      (⟨none,4112#64⟩,x2),
      (⟨none,4104#64⟩,x1)]
    memEval s ws 4104#64 = x1.eval s ∧
    memEval s ws 4112#64 = x2.eval s ∧
    memEval s ws 4120#64 = x3.eval s ∧
    memEval s ws 4128#64 = x4.eval s ∧
    memEval s ws 4136#64 = x5.eval s ∧
    memEval s ws 4144#64 = x6.eval s ∧
    memEval s ws 4152#64 = x7.eval s := by
  simp [memEval,Addr.eval]

theorem onWords (s : MachineState) (get : Word → Word) (x0 x1 x2 x3 x4 x5 x6 x7 : E)
    (eq : get = memEval s [(⟨none,4096#64⟩,x0),
      (⟨none,4152#64⟩,x7),
      (⟨none,4144#64⟩,x6),
      (⟨none,4136#64⟩,x5),
      (⟨none,4128#64⟩,x4),
      (⟨none,4120#64⟩,x3),
      (⟨none,4112#64⟩,x2),
      (⟨none,4104#64⟩,x1)]) :
    get 4104#64 = x1.eval s ∧
    get 4112#64 = x2.eval s ∧
    get 4120#64 = x3.eval s ∧
    get 4128#64 = x4.eval s ∧
    get 4136#64 = x5.eval s ∧
    get 4144#64 = x6.eval s ∧
    get 4152#64 = x7.eval s := by
  rw [eq]; exact words8 s x0 x1 x2 x3 x4 x5 x6 x7

def atPad (s : MachineState) (p : Word) : Word → Word := (padState s p).getMem

theorem padRaw (s : MachineState) (p : Word) :
    atPad s p 4104#64 = s.getReg .x18 ∧
    atPad s p 4112#64 = s.getMem (delta s + 458752#64) ∧
    atPad s p 4120#64 = s.getMem (delta s + 458760#64) ∧
    atPad s p 4128#64 = s.getMem (delta s + 458784#64) ∧
    atPad s p 4136#64 = s.getMem (delta s + 458792#64) ∧
    atPad s p 4144#64 = s.getMem (delta s + 458816#64) ∧
    atPad s p 4152#64 = s.getMem (delta s + 458824#64) := by
  let x (i : Nat) := (pad.res.st.mem[i]?.map Prod.snd).getD (.c 0)
  have h := onWords s (atPad s p) (x 0) (x 7) (x 6) (x 5) (x 4) (x 3) (x 2) (x 1) rfl
  simp only [x, pad.res, List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.getD_some,E.eval,BinOp.eval] at h
  exact h

theorem padPayload {lf : Nat} (s : MachineState) (p : Word) (hf : lf < 1024)
    (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    (padState s p).getMem 4112#64 = nodeLo0 a ∧
    (padState s p).getMem 4120#64 = nodeLo1 a ∧
    (padState s p).getMem 4128#64 = nodeLo0 b ∧
    (padState s p).getMem 4136#64 = nodeLo1 b ∧
    (padState s p).getMem 4144#64 = nodeLo0 c ∧
    (padState s p).getMem 4152#64 = nodeLo1 c := by
  obtain ⟨_,r2,r3,r4,r5,r6,r7⟩ := padRaw s p
  have e : delta s = BitVec.ofNat 64 (96*lf) := by unfold delta; rw [v7]; exact padOffset hf
  obtain ⟨a0,a1,_⟩ := ha
  obtain ⟨b0,b1,_⟩ := hb
  obtain ⟨c0,c1,_⟩ := hc
  rw [ofN] at a1 b1 c1
  change atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _ ∧ atPad s p _ = _
  rw [r2,r3,r4,r5,r6,r7,e]
  simp only [ofN]
  repeat' apply And.intro
  all_goals first | rw [← a0] | rw [← a1] | rw [← b0] | rw [← b1] | rw [← c0] | rw [← c1]
  all_goals congr 2 <;> omega

theorem padInput {l tree lf n : Nat} (s : MachineState) (p : Word) (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v18 : s.getReg .x18 = BitVec.ofNat 64 tree) (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (a b c : Node) (ha : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf)) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32)) b)
    (hc : NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 64)) c) :
    hashInput (padState s p) = wireFoldLeaf l tree lf n [a,b,c] := by
  have header := padHeader s p hl hf hn v6 v7 v25 a b c ha hb hc
  obtain ⟨w2,w3,w4,w5,w6,w7⟩ := padPayload s p hf v7 a b c ha hb hc
  have w1 : (padState s p).getMem 4104#64 = BitVec.ofNat 64 tree := by
    exact (padRaw s p).1.trans v18
  have g10 : (padState s p).getReg .x10 = ADDR_HBUF := by simp [padState, pad.res, RegFile.get, E.eval, ADDR_HBUF]
  have g11 : (padState s p).getReg .x11 = 64#64 := by simp [padState, pad.res, RegFile.get, E.eval]
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl _ g10 g11 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact header
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7

theorem padCode (hb : SrShared image b) :
    CodeAt image (padPC b) (CODE_KG_tip_pad.take 35) := by
  have H := hb.pad
  unfold padPC
  rcases hb.site with site | site <;> rw [site] at H ⊢ <;> have h := CodeAt.sub H 0 35 (by decide) <;> rw [Nat.mul_zero, BitVec.add_zero] at h <;> exact h

theorem hashOut (hb : SrShared image b) (s : MachineState) (p : s.pc = ad (padPC b) 34)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = ADDR_HBUF)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (q : Query) (one : q.blocks = 1) (hq : hashInput s = q) :
    Amt image s (hQuery q) 19 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000,0x1060)] s t := by
  have hf : fetch image s = some (.base .ECALL) :=
    (CodeAt.fetch_at (padCode hb) 34 0x00000073#32 rfl s p).trans decode_ecall
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.then_steps_var (M := 14) (SimRun.of_hash hf h5 hv hq) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ a _ ⟨rfl,rfl⟩ _
  have pj : (writeHash s a).pc = ad (padPC b) 35 := by rw [writeHash_pc,p]; exact adAdd _ 34 1
  have j := jumpOut hb _ pj
  have hw := writeHash_getMem_words s a
  rw [h12] at hw
  obtain ⟨t,z,pc,x,y,w,k,m⟩ := houtNodeM_spec hb.hout ((writeHash s a).setPC (ad b 643)) rfl a
    (by rw [MachineState.getMem_setPC]; exact hw.1) (by rw [MachineState.getMem_setPC]; exact hw.2.1)
    (by rw [MachineState.getMem_setPC]; exact hw.2.2.1)
  rw [one]
  refine ⟨_,_,_,le_rfl,j.trans z,19,le_rfl,by decide,by decide,rfl,?_,x,y,?_,?_,?_⟩
  · rw [pc,MachineState.getReg_setPC,writeHash_getReg]
  · exact w.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · intro r hr
    rw [k r (fun h => hr ((by decide : ∀ r ∈ houtNodeC1Clob, r ∈ hCl) r h)), MachineState.getReg_setPC,writeHash_getReg]
  · intro x hx
    have h := hx (0x1000,0x1060) (by simp)
    rw [m,MachineState.getMem_setPC,writeHash_getMem_ne s a x]
    all_goals (rw [h12]; intro eq; have := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at this; omega)

theorem padSteps (hb : SrShared image b) (s : MachineState) (p : s.pc = padPC b)
    {lf : Nat} (hf : lf < 1024) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf) :
    Steps image s 34 34 (padState s (ad (padPC b) 34)) := by
  have c := CodeAt.sub (padCode hb) 0 34 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at c
  have z := symRun_reloc pad rfl c s p (padObl s hf v7)
  rw [show pad.res.pc.eval s + (padPC b - 4096#64) = ad (padPC b) 34 from bv_reloc_eq _ 4232#64 _ rfl] at z
  exact z

theorem padRun (hb : SrShared image b) {l tree lf n : Nat} (s : MachineState) (p : s.pc = padPC b)
    (hl : l < 4) (hf : lf < 1024) (hn : n < 128)
    (v6 : s.getReg .x6 = leafHdr l lf) (v7 : s.getReg .x7 = BitVec.ofNat 64 lf)
    (v18 : s.getReg .x18 = BitVec.ofNat 64 tree) (v25 : s.getReg .x25 = BitVec.ofNat 64 n)
    (ts : List Node) (size : ts.length = 3)
    (stg : ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32*j)) (ts.getD j 0)) :
    Amt image s (hQuery (wireFoldLeaf l tree lf n ts)) 53 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000,0x1060)] s t := by
  let z := ad (padPC b) 34
  have q : hashInput (padState s z) = wireFoldLeaf l tree lf n ts := by
    have a := stg 0 (by decide)
    have d := stg 1 (by decide)
    have c := stg 2 (by decide)
    rcases ts with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨r,rs⟩⟩⟩⟩ <;> simp at size
    exact padInput s z hl hf hn v6 v7 v18 v25 x y w a d c
  have g : RegsPreserved hCl s (padState s z) := SymState.regsPreserved (st := pad.res.st) rfl s z
  have H := hashOut hb (padState s z) rfl rfl rfl rfl rfl _ rfl q
  refine Amt.steps (k1 := 34) (K := 19) (padSteps hb s p hf v7) le_rfl le_rfl (H.mono le_rfl ?_)
  rintro t a _ m _ ⟨hm,pc,v,w,h,r,k⟩
  exact ⟨hm, pc.trans (by rw [g _ (by decide)]),v,w,h,g.trans r (fun _ h => h) (fun _ h => h),
    fun a ha => (k a ha).trans (padFrame s z a ha)⟩

theorem sharedTip (hb : SrShared image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 396) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 2 + T.extra) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : TipAsk T i n q) :
    Amt image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨few,l,tree,x,lf,hl,hn,hx,hx2,hw,idx,hf,size,query⟩ := hq
  obtain ⟨u,⟨m,k,hm,hk,pre⟩,pc,regs,mem,v6,v7⟩ :=
    dispatch hb hT s hpc hE hi hi2 hat few hl hx hw idx
  have P := padRun (lf := lf) hb u pc hl (by have := hT.tip0; omega) hn v6 v7
    ((regs _ (by decide)).trans (hE.s2.trans hx2)) ((regs _ (by decide)).trans h25)
    _ size (fun j hj => by
      have := hE.inp few lf hf j hj
      unfold NodeAt at this ⊢
      simpa only [mem] using this)
  rw [query]
  refine Amt.steps (k1 := 13) (K := 53) pre (by omega) hk (P.mono le_rfl ?_)
  rintro t a _ m _ ⟨hm,p,x,y,z,g,f⟩
  exact ⟨hm,p.trans (by rw [regs _ (by decide)]),x,y,z,regs.trans g (fun _ h => h) (fun _ h => h),
    fun a ha => (f a (fun r hr => ha r (by
      simp only [List.mem_singleton] at hr; subst r; simp))).trans (mem a)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyHash

section E1SrLazy

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace Z

def rem : Tr → PSt → Nat
  | .tip r, .tip es => r - es.length
  | .join _ n tl tr, .join es l r _ _ => (n - es.length) + rem tl l + rem tr r
  | _, _ => 0
def fz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 27 + max (fz l) (fz r)
abbrev cP : Nat := 130 + 8
abbrev cT : Nat := 210
abbrev cJ : Nat → Nat | 0 => 260 | _ + 1 => 263
def pot : Tr → PSt → Nat
  | .tip r, .tip es => cT * (r - es.length)
  | .join _ n tl tr, .join es l r _ _ => cJ 0 * (n - es.length) + pot tl l + pot tr r
  | _, _ => 0

def ERegs (s : MachineState) (e : PEnt) : Prop :=
  s.getReg .x10 = nodeLo0 e.v ∧ s.getReg .x11 = nodeLo1 e.v ∧ nodeHiBit e.v = 0 ∧ s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16

def Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop := ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

def Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved S2795.Machine.Specs.allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] s t

def PutSAt (image : Image) (b : Word) (T : Tab) (μ : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (p st n : Nat) (e : PEnt) (es ds : List PEnt), s.pc = ad b 63 → Env T s → 1 ≤ p → p < T.tip0 →
    AtS T s (2 * p + st % 2) es.length → ERegs s e → es.length < T.room (2 * p + st % 2) → es.length = st / 2 → ds.length = (st + 1) / 2 →
    NodeL T s (2 * p + st % 2) es.length es → NodeL T s (2 * p + (st + 1) % 2) ds.length ds →
    s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st →
    ∃ t m k, m ≤ 130 ∧ k ≤ 130 ∧ Steps image s m k t ∧ t.pc = ad b 48 ∧ Env T t ∧ AtS T t p n ∧
      NodeL T t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧ t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) (if st % 2 = 0 then newP (μ (2 * p)) (es ++ [e]) ds st else newP (μ (2 * p)) ds (es ++ [e]) st) ∧
      Same T (fun a => (Own T (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ Keep T s t

abbrev PutS (image : Image) (b : Word) (T : Tab) := PutSAt image b T T.bt

def PairS (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) : Prop :=
  ∀ (s : MachineState) (i st n k x : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) (l r : PSt), s.pc = ad b 56 → Env T s → T.Nd i → i < T.tip0 → AtS T s i n →
    IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    p.1 < l.es.length → p.2 < r.es.length →
    Amt image s (askP c k x l r p) (101 + δ) fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t

end Z

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazy

section E1SrLazyBlk

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l1 := symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9
shrincs_block l2 := symRun {} ((CODE_ms_search.drop 47).take 1) 0x1000#64 9
shrincs_block l3 := symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9
shrincs_block l4 := symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9
shrincs_block l5 := symRun {} ((CODE_ms_search.drop 61).take 1) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun few i hi j hj => by
      have := h.inp few i hi j hj
      unfold ShrincsGolfCandidate.S2795.Machine.MemPreds.NodeAt at this ⊢
      simpa only [hm] using this⟩

structure LazyCode (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b (CODE_ms_search.take 101)

theorem lazyCode {δ : Nat} (h : WalkAt image b T δ) : LazyCode image b :=
  ⟨h.toSrShared,h.search⟩


theorem ask_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_reloc l1 rfl (CodeAt.sub hb.search 42 4 (by decide)) s hpc (by
    simp only [Result.obligs, l1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]


theorem tip_blk (hb : LazyCode image b) (hT : TabOK T) (hpc : s.pc = ad b 61) (hE : Env T s) {i n : Nat} (hA : AtS T s i n) (hn : n ≤ T.R) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b (if T.R ≤ n then 116 else 62) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R
  have a := symRun_reloc l5 rfl (CodeAt.sub hb.search 61 1 (by decide)) s hpc trivial
  have r := SymState.regsPreserved (st := l5.res.st) (clob := []) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l5.res.st) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l5.res, E.eval, CmpOp.eval]
  refine pcT ?_ rfl rfl
  rw [hE.s5, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega



end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyBlk

section E1SrLazyTree

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

def have' : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + have' l + have' r
def push (e : PEnt) : PSt → PSt
  | .tip es => .tip (es ++ [e])
  | .join es l r s q => .join (es ++ [e]) l r s q
def EOk (e : PEnt) : PSt → Prop
  | .tip _ => e.li = 0 ∧ e.ri = 0
  | .join _ l r _ _ => e.li < l.es.length ∧ e.ri < r.es.length

theorem push_es (e : PEnt) (st : PSt) : (push e st).es = st.es ++ [e] := by cases st <;> rfl
theorem push_have (e : PEnt) (st : PSt) : have' (push e st) = have' st + 1 := by cases st <;> simp [push, have']; omega

theorem Even.capZ {t : Tr} {st : PSt} (h : Even t st) : st.es.length ≤ t.cap := by cases t <;> cases st <;> first | exact h.elim | exact h | exact h.1
theorem Even.mostZ : ∀ {t : Tr} {st : PSt}, Even t st → have' st ≤ most t
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
      have h1 := Even.mostZ h.2.2.2.1
      have h2 := Even.mostZ h.2.2.2.2
      have := h.1
      simp only [have', most]; omega
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

theorem next_full {t : Tr} {k x : Nat} {st : PSt} (h : Even t st) (hf : t.cap ≤ st.es.length) : nextP c t k x st = pure (false, st) := by
  cases t <;> cases st
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]
  · exact h.elim
  · exact h.elim
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]

def SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ Own T j a

theorem Same.trans {A : Nat → Prop} {s t u : MachineState} (h : Same T A s t) (h' : Same T A t u) : Same T A s u := fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem Same.mono {A B : Nat → Prop} {s t : MachineState} (h : Same T A s t) (hA : ∀ a, A a → B a) : Same T B s t := fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem Same.of_eq {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : Same T A s t := fun _ _ _ _ => h _
theorem Same.own (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (h : Same T A s t) {j : Nat} (hj : j < 2 * T.tip0) {a : Nat} (ho : Own T j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h a (own_scrZ hT hj ho).2 (own_scrZ hT hj ho).1 hA

theorem Keep.trans {s t u : MachineState} (h : Keep T s t) (h' : Keep T t u) : Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem Keep.of_eq {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) : Keep T s t := ⟨h, fun a _ => h' a⟩

theorem SubO.not (hT : TabOK T) {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (ho : Own T j a) (h : ¬ Sub i j) : ¬ SubO T i a := fun ⟨k, h1, h2, h3⟩ =>
  h (hT.sep k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

structure Inv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  keep : Keep T s u
  same : Same T (SubO T i) s u

def NextPost (δ : Nat) (b : Word) (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  Inv T i s u ∧ Even t y.2 ∧ m + have' st = have' y.2 ∧
  if y.1 = true then κ + cP ≤ cJ δ * m ∧ ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧ u.pc = ad b 63 ∧ AtS T u i st.es.length ∧ ERegs u e ∧
    EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else κ ≤ cJ δ * m + fz t ∧ u.pc = ad b 116 ∧ y.2.es.length = st.es.length ∧ LazyAt T u t i st.es.length y.2

def NextOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad b 42 → Env T s → AtN T s i → LazyAt T s t i st.es.length st → Even t st →
    Amt image s (nextP c t k x st) (cJ δ * (most t - have' st) + fz t) (NextPost δ b T t i st s)

def FillPost (δ : Nat) (b : Word) (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Inv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧ m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  if y.1 = true then κ ≤ cJ δ * m + 2 ∧ u.pc = ad b 56 ∧ y.2.q ≠ [] ∧ AtJ T u i es.length
  else κ ≤ cJ δ * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad b 116 ∧ y.2.q = []

def FillOK (δ : Nat) (image : Image) (b : Word) (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad b 48 → Env T s → AtJ T s i es.length → HalfOK T β n tl tr i rd es h s →
    Amt image s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (cJ δ * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr)) (FillPost δ b T β n tl tr i rd es h s)

abbrev FitsM (T : Tab) (μ : Nat → Nat) := Fits { T with bt := μ }

variable {μ : Nat → Nat}

private def layoutTree (T : Tab) : Tr → Nat → Tr
  | .tip r, _ => .tip r
  | .join _ n l r, i =>
    .join (T.bt (2*i)) n (layoutTree T l (2*i)) (layoutTree T r (2*i+1))

private theorem layoutCap (t : Tr) (i : Nat) : (layoutTree T t i).cap = t.cap := by
  cases t <;> rfl

private theorem layoutFits : ∀ {t : Tr} {i k x : Nat}, FitsM T μ c t i k x →
    Fits T c (layoutTree T t i) i k x
  | .tip _, _, _, _, f => f
  | .join .., _, _, _, f => by
    obtain ⟨a,b,c,_,e,l,r⟩ := f
    exact ⟨a,b,c,rfl,by rw [layoutCap,layoutCap]; exact e,layoutFits l,layoutFits r⟩

private theorem layoutAt {s : MachineState} : ∀ {t : Tr} {i n : Nat} {st : PSt},
    LazyAt T s (layoutTree T t i) i n st ↔ LazyAt T s t i n st
  | .tip _, _, _, st => by cases st <;> rfl
  | .join .., _, _, .tip _ => Iff.rfl
  | .join _ _ l r, _, _, .join .. => by
    simp only [layoutTree, LazyAt, layoutAt (t := l), layoutAt (t := r)]

theorem frameM (hT : TabOK T) {s u : MachineState} {t : Tr} {i rd k x : Nat} {st : PSt}
    (hF : FitsM T μ c t i k x) (hi : 1 ≤ i)
    (keep : ∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a →
      u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : LazyAt T s t i rd st) : LazyAt T u t i rd st :=
  layoutAt.mp (LazyAt.frameZ hT (layoutFits hF) hi keep (layoutAt.mpr h))



theorem cap_room (hT : TabOK T) {t : Tr} {i k x : Nat} (hF : FitsM T μ c t i k x) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (by exact Nat.not_lt_of_ge hF.1)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have : n = T.cap i := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega




theorem env_same (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 (fun h => by have := hA _ h; omega)).trans (h.tab d hd k hk)
  · apply h.inp.frame hT
    intro a lo up
    exact hm a (by omega) (by unfold Scr; have := hT.F; omega) (fun h => by have := hA _ h; omega)

theorem next_tip (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) {r i k x : Nat} (hF : FitsM T μ c (.tip r) i k x) : NextOK δ image b T c (.tip r) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  change Fits T c (.tip r) i k x at hF
  obtain ⟨f1, f2, rfl, f4, f5⟩ := hF
  have g0 := hT.tip0
  have hN := hZ.1
  have hl : es.length ≤ T.R := hV
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk (lazyCode hb) hT hpc hE f2 hA hN.cnt
  rw [if_pos f1] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := tip_blk (lazyCode hb) hT p1 E1 A1 hl
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.tip T.R) i es.length (.tip es) := frameM hT (μ := μ) (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    unfold Signer.Plain at plain
    simp only [tipP, bind_assoc, pure_bind, f4, plain]
    have hs0 : CodeAt image (ad b 0) (CODE_ms_search.take 101) := by simpa [ad] using hb.search
    obtain ⟨t3, a3, p3, r3, K3, M3⟩ := call_step (callAt (i := 0) hs0 62 396 0x538000ef#32 _ rfl rfl (by decide) (by decide)) t2 (by rw [p2])
    have k3 : ∀ r, r ≠ .x1 → t3.getReg r = t2.getReg r := fun r hr => K3 r (by simpa using hr)
    have E3 : Env T t3 := Env.keepZ E2 (K3.mono (by decide)) M3
    have H := sharedTip hb.toSrShared hT t3 p3 E3 f1 f2 (log2_lt hT ⟨by omega, f2⟩) ⟨(k3 _ (by decide)).trans A2.1.1, (k3 _ (by decide)).trans A2.1.2⟩ ((k3 _ (by decide)).trans A2.2.2) (f5 _ hlt)
    refine (Amt.steps (k1 := 6) (K := 66) ((a1.trans a2).trans a3) (by omega) (by omega) (Amt.bind H le_rfl ?_)).mono (by rcases hb.fee with rfl | rfl <;> (simp only [most, have', cJ]; omega)) (fun _ _ _ _ _ h => h)
    rintro u a κ m hκ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    have kr : ∀ r, r ∉ hCl → r ≠ .x1 → u.getReg r = t2.getReg r := fun r hr h1 => (h5 r hr).trans (k3 r h1)
    have hF' := hT.F
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have S : Same T (fun _ => False) t2 u := fun a ha hs _ => by
      rw [h6 _ (fun r hr => by
        rw [tn (by omega)]; unfold Scr at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega), M3]
    have Eu : Env T u := env_same hT S (fun _ h => h.elim) E2 (fun r hr => kr r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ hCl) r hr)
      ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ≠ .x1) r hr))
    have Ku : Keep T t2 u := ⟨K3.trans h5 (by decide) (by decide), fun a ha => by
      rw [h6 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have q1 := ha (0x1000, 0x1060) (by simp)
        have q2 := ha (T.F + 112, T.F + 144) (by simp)
        rcases hr with rfl | rfl <;> dsimp only at q1 q2 ⊢ <;> omega), M3]⟩
    refine Amt.pure ⟨⟨Eu, I2.keep.trans Ku, I2.same.trans (S.mono fun _ h => h.elim)⟩, by simpa [Even] using hlt, by simp [have']; omega, ?_⟩
    simp only [if_true]
    refine ⟨by rcases hb.fee with rfl | rfl <;> (dsimp only [cP, cJ]; omega), .tip es, ⟨merkleNodeOf a, 0, 0, 0⟩, rfl, rfl, hlt, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
    · rw [h1, r3]; exact adad b 62 1
    · exact ⟨⟨(kr _ (by decide) (by decide)).trans A2.1.1, (kr _ (by decide) (by decide)).trans A2.1.2⟩, (kr _ (by decide) (by decide)).trans A2.2.1, (kr _ (by decide) (by decide)).trans A2.2.2⟩
    · exact ⟨h2, h3, merkle_hiBit_zero (inMerkle_merkleNodeOf a), h4, Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩
    · exact frameM hT (μ := μ) (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun j _ h2 a ho => S.own hT h2 ho id) Z2
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 5) (K := 0) (a1.trans a2) (by omega) (by omega) (Amt.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, hV, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩



end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTree
