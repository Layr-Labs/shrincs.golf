import ShrincsGolfCandidate.Match.Machine.SgHelpers
import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.FtsSignRound

section E1SgSyn

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (Raw Readable abc xyz work resRegs resMem memAll)
variable {e : Frame}

def scratch (e : Frame) : List (Nat × Nat) := [(e.sp.toNat + 8, e.sp.toNat + 72)]
theorem stackNe {b : Word} (h : ∀ r ∈ scratch e, b.toNat < r.1 ∨ r.2 ≤ b.toNat)
    (k : Nat) (hl : 8 ≤ k) (hh : k < 72) : b ≠ e.sp + BitVec.ofNat 64 k := by
  intro eq
  have hb := h _ (List.mem_singleton_self _)
  rw [eq, e.slot (by omega)] at hb
  simp only at hb
  omega


theorem keepOut {s t : MachineState} {b : BitVec 256} {ptr : Word} (hm : MemEqOutside (scratch e) s t)
    (low : ptr.toNat < 0x100000) (h : Raw s ptr b) : Raw t ptr b := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [scratch, List.mem_singleton] at hr; subst hr
      left; try simp only [BitVec.toNat_add, BitVec.reduceToNat]
      omega)]
  exact h.w0
  exact h.w1
  exact h.w2
  exact h.w3

shrincs_block save1 := symRun {} (scut 31 4) 0x2f68#64 40
shrincs_block save2 := symRun {} (scut 35 7) 0x2f78#64 40

theorem synRun {pa pb : Word} (lowA : pa.toNat < 0x100000) (lowB : pb.toNat < 0x100000)
    (okA : Readable pa) (okB : Readable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x2f68#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = pa) (h11 : s.getReg .x11 = pb)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s pa a) (mb : Raw s pb b) :
    ∃ t, Steps emuSignImage s (87 + (28 + (if j = 1 then 15 else 13) + 26)) (123 + (28 + (if j = 1 then 21 else 19) + 29)) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblk 31 4 save1 rfl (by decide) s pc (by
    simp only [Result.obligs, save1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    exact ⟨e.slotOk (k := 24) (by decide) (by decide), e.slotOk (k := 16) (by decide) (by decide),
      e.slotOk (k := 8) (by decide) (by decide)⟩)
  set u := save1.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : MemEqOutside (scratch e) s u := by
    intro z hz
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [save1.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, sp]
    exact stackNe hz 24 (by decide) (by decide)
    exact stackNe hz 16 (by decide) (by decide)
    exact stackNe hz 8 (by decide) (by decide)
  have ua := keepOut um lowA ma
  have us : u.getMem (e.sp + 8#64) = s.getReg .x1 ∧ u.getMem (e.sp + 16#64) = pb ∧
      u.getMem (e.sp + 24#64) = BitVec.ofNat 64 j := by
    simp [hu, Result.toState_getMem, save1.res, memEval, Addr.eval, E.eval, sp, h11, h12, BitVec.add_right_inj]
  have up : u.pc = 0x2eec#64 := rfl
  have u1 : u.getReg .x1 = 0x2f78#64 := rfl
  have u10 : u.getReg .x10 = pa := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy, -⟩ := redRun up u10 okA ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblk 35 7 save2 rfl (by decide) v (vp.trans rfl) (by
    simp only [Result.obligs, save2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2]
    exact ⟨e.slotOk (k := 16) (by decide) (by decide), e.slotOk (k := 64) (by decide) (by decide),
      e.slotOk (k := 56) (by decide) (by decide), e.slotOk (k := 48) (by decide) (by decide),
      e.slotOk (k := 40) (by decide) (by decide), e.slotOk (k := 32) (by decide) (by decide)⟩)
  set w := save2.res.toState v with hw
  have wr : RegsPreserved work v w := resRegs rfl v
  have wm : MemEqOutside (scratch e) v w := by
    intro z hz
    rw [hw, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [save2.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v2]
    exact stackNe hz 64 (by decide) (by decide)
    exact stackNe hz 56 (by decide) (by decide)
    exact stackNe hz 48 (by decide) (by decide)
    exact stackNe hz 40 (by decide) (by decide)
    exact stackNe hz 32 (by decide) (by decide)
  have wp : w.pc = 0x2eec#64 := rfl
  have w1 : w.getReg .x1 = 0x2f94#64 := rfl
  have w10 : w.getReg .x10 = pb := by
    simp only [hw, Result.toState_getReg, save2.res, RegFile.get, E.eval, BinOp.eval, v2, v16]
  have ws : w.getMem (e.sp + 8#64) = s.getReg .x1 ∧ Saved e w a j := by
    rw [show s.getReg .x1 = v.getMem (e.sp + 8#64) from ((vm _).trans us.1).symm]
    have v24 := (vm _).trans us.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hw, Result.toState_getMem, save2.res, memEval, Addr.eval, E.eval, v2, BitVec.add_right_inj, v24,
        ← vx, ← vy, abc, xyz]
  clear_value w
  have sw := (um.trans (memAll vm)).trans wm
  obtain ⟨x, st3, xp, xr, xm, xx, xy, x7⟩ := redRun wp w10 okB (keepOut sw lowB mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i,l,m,h,q,r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, st4, tp, tr, tm, tn⟩ := accumRun hj (xp.trans rfl) x2 xs xx xy x7
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  exact ⟨t, (((st.trans st1).trans st2).trans st3).trans st4, by rw [tp, xm, ws.1],
    join (join (join (join ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgSyn

section E1SgRaw

/-! One raw lane. The answer buffer remains live until reduction and, for shared groups,
the full 256 bits are saved for the synthesis calls. -/
namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

abbrev base (t : Nat) := 0xb0000 + 256*t
abbrev temp (j : Nat) := 0xd0000 + 32*j
abbrev W (a : Nat) := BitVec.ofNat 64 a

def ask (pos r t : Nat) (p : Node × Node) (j : Nat) :=
  hQuery (wireBgsMerge pos r (smOwner t j) (t%8) p.1 p.2)

structure InputAt (s : MachineState) (pos r src t : Nat) (p : Node × Node) : Prop where
  hp : pos < 2^40
  hr : r < 14
  ht : t < 512
  hs : src = 0xa0000 ∨ src = 0xa8000
  h8 : s.getReg .x8 = W src
  h20 : s.getReg .x20 = W t
  h22 : s.getReg .x22 = W r
  h25 : s.getReg .x25 = W (base t)
  h27 : s.getReg .x27 = W 0xd0000
  posW : s.getMem 0x10e0#64 = W pos
  l : Nd s (src + 64*t) p.1
  h : Nd s (src + 64*t + 32) p.2

shrincs_block queryGo := symRun {} (gcut 2 3) 0x2480#64 40
searchHelper sharedPair 331 7
shrincs_block queryHi := symRun {} (gcut 5 3) 0x248c#64 40
shrincs_block queryMid := symRun {} (ccut28 68 6) 0x20e8#64 40
shrincs_block queryB := symRun {} (tcut 0 6) 0x2ec8#64 40

theorem queryArgs {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x2480#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u, Steps emuSignImage s 25 25 u ∧ u.pc = NAT_PC_hash_merge_m ∧ u.getReg .x1 = 0x2ee0#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t%8) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwner t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht
  have hs := i.hs
  have hr := i.hr
  have sg := gblk 2 3 queryGo rfl (by decide) s pc trivial
  let g := queryGo.res.toState s
  have sl := searchStep sharedPair (by decide) (s := g) rfl (by
    ev [g,sharedPair.res, queryGo.res, i.h8, i.h20,W,shl_nat,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  let l := sharedPair.res.toState g
  have pl : l.pc = 0x248c#64 := by ev [l,g,sharedPair.res,queryGo.res]; decide
  have shi := gblk 5 3 queryHi rfl (by decide) l pl trivial
  let z := queryHi.res.toState l
  have smid := cblk28 68 6 queryMid rfl (by decide) z rfl trivial
  let y := queryMid.res.toState z
  have st := tblk 0 6 queryB rfl (by decide) y rfl (by
    simp only [Result.obligs,queryB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval])
  have fg : Fr callerClob [] s g := frR rfl rfl _
  have fl : Fr callerClob [] g l := frR rfl rfl _
  have fhi : Fr callerClob [] l z := frR rfl rfl _
  have fmid : Fr callerClob [] z y := frR rfl rfl _
  refine ⟨_, (((sg.trans sl).trans shi).trans smid).trans st, rfl, rfl, ?_, ?_, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩,
    (((fg.trans fl).trans fhi).trans fmid).trans (frR rfl rfl _)⟩
  · have m : W t &&& 7#64 = W (t%8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4*256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [y,z,l,g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, i.h20, i.h22, m, d]
    exact hdr0 (k := 4) (j := t%8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; congr 1; omega
    ev [y,z,l,g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, x24, i.h20, ow]
    change s.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [i.posW]
    exact FtsVerP.word1 _ _ i.hp (by unfold smOwner; omega)
  all_goals ev [y,z,l,g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, i.h8, i.h20, W, shl_nat, bv_ofNat_add]
  exact i.l.w0 (by omega)
  exact i.l.w1 (by omega)
  exact i.l.w2 (by omega)
  exact i.h.w0 (by omega)
  exact i.h.w1 (by omega)
  exact i.h.w2 (by omega)

theorem queryRun {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x2480#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    Run s (ask pos r t p j) 45 1 fun u a => u.pc = 0x2ee0#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u,st,up,u1,h10,h11,l,h,f⟩ := queryArgs i pc hj x24
  refine Run.steps st le_rfl (K := 20) ?_
  refine (hashMergePacket codeAt_NAT_hash_merge_m u up KIND_BGS_LEAF r _ _ 0 0 p.1 p.2 h10 h11
    l.1 l.2.1 l.2.2 h.1 h.2.1 h.2.2).conseq le_rfl ?_
  rintro v a c ⟨vp,w0,w1,w2,w3,vr,vm,_,_,_,x12,_,rfl⟩ _
  exact ⟨⟨by rw [vp,u1]; rfl, ⟨w0,w1,w2,w3⟩, x12, (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
    ⟨vr.mono (by decide),vm⟩⟩, by decide, le_rfl⟩

shrincs_block copyExit := symRun {} ((NAT_CODE_maskCopy.drop 11).take 1) 0x2fe4#64 40
shrincs_block copyB := symRun { noAlias := true } (NAT_CODE_maskCopy.take 11) 0x2fb8#64 40

theorem rawFrame {a : BitVec 256} {rs : List (Nat × Nat)} {z : Nat}
    (h : Raw s (W z) a) (hm : MemEqOutside rs s u) (hz : z + 32 ≤ 2^64)
    (hf : ∀ q ∈ rs, z + 32 ≤ q.1 ∨ q.2 ≤ z) : Raw u (W z) a := by
  obtain ⟨a0,a1,a2,a3⟩ := h
  constructor <;> simp only [W, bv_ofNat_add] at * <;>
    rw [mem_nat hm (by omega) (fun q hq => by have := hf q hq; omega)] <;> assumption

theorem copyRun {a : BitVec 256} (pc : s.pc = 0x2fb8#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, Steps emuSignImage s 46 64 u ∧ u.pc = 0x2044#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j,temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27,x24,shl_nat,bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x100000 := by unfold temp; omega
  have lo : 0xd0000 ≤ temp j := by unfold temp; omega
  have al : temp j % 8 = 0 := by unfold temp; omega
  have st := symRun_sound copyB (codeAt_NAT_maskCopy.piece 0 11 (by decide)) s pc (by
    ev [copyB.res,x12,ad,W,bv_ofNat_add,ADDR_HOUT]
    repeat' apply And.intro
    all_goals first | decide | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega))
  set u := copyB.res.toState s with hu
  have ur : RegsPreserved callerClob s u := resRegs rfl s
  have um : MemEqOutside [(temp j,temp j + 32)] s u := by
    intro z hz
    have hz := hz _ (List.mem_singleton_self _)
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [copyB.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> ev [ad,W,bv_ofNat_add] <;> intro eq <;>
      rw [eq,bv_ofNat_toNat_of_lt (by omega)] at hz <;> simp only at hz <;> omega
  have saved : Raw u (W (temp j)) a := by
    constructor <;> simp [hu,Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,
      x12,ad,h.w0,h.w1,h.w2,h.w3,BitVec.add_right_inj]
  have up : u.pc = 0x2efc#64 := rfl
  have u1 : u.getReg .x1 = 0x2fe4#64 := rfl
  have u10 : u.getReg .x10 = wordAt a 0 := by ev [hu,copyB.res,x12,BitVec.add_zero,h.w0]
  have u11 : u.getReg .x11 = wordAt a 64 := by ev [hu,copyB.res,x12,h.w1]
  have u6 : u.getReg .x6 = wordAt a 128 := by ev [hu,copyB.res,x12,h.w2]
  have u5 : u.getReg .x5 = wordAt a 192 := by ev [hu,copyB.res,x12,h.w3]
  clear_value u
  obtain ⟨v,sv,pv,rv,mv,hx⟩ := redLoaded up u10 u11 u6 u5
  have stx := symRun_sound copyExit (codeAt_NAT_maskCopy.piece 11 1 (by decide)) v (by rw [pv,u1]; rfl) trivial
  exact ⟨_,(st.trans sv).trans stx,rfl,toNode (hx.trans (sm_red a).1),
    ⟨(mv _).trans saved.w0,(mv _).trans saved.w1,(mv _).trans saved.w2,(mv _).trans saved.w3⟩,
    (ur.trans rv (c := callerClob) (by decide) (by decide)).trans (resRegs (r := copyExit.res) (clob := callerClob) rfl v) (by decide) (by decide), fun a h => (um.trans (memAll mv)) a h⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgRaw

section E1SgLane

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block chooseB := symRun {} (tcut 6 1) 0x2ee0#64 40
shrincs_block chainB := symRun {} (tcut 7 2) 0x2ee4#64 40
shrincs_block chainJump := symRun {} (ccut28 26 1) 0x2040#64 40
shrincs_block storeB := symRun {} (ccut28 27 8) 0x2044#64 40

def laneNode (b : Bool) (a : BitVec 256) := if b then mergeNodeOf a else chainNodeOf a

theorem reduceRun {b : Bool} {a : BitVec 256} (pc : s.pc = 0x2ee0#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u k c, k ≤ c ∧ c ≤ 65 ∧ Steps emuSignImage s k c u ∧ u.pc = 0x2044#64 ∧
      NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j,temp j + 32)] s u := by
  have st := tblk 6 1 chooseB rfl (by decide) s pc trivial
  have f : Fr callerClob [(temp j,temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x2fb8#64 else 0x2ee4#64 := by
    ev [chooseB.res,x26]; cases b <;> rfl
  cases b
  · have st' := tblk 7 2 chainB rfl (by decide) _ p trivial
    let y := chainB.res.toState (chooseB.res.toState s)
    have sj := cblk28 26 1 chainJump rfl (by decide) y rfl trivial
    let u := chainJump.res.toState y
    have hu : HoutAt u a := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [h.w0,h.w1,h.w2,h.w3]
    obtain ⟨v,sv,pv,nv,fv⟩ := c1Call (s := u) rfl (R := 0x2044#64) (by ev [u,chainJump.res]; decide) rfl x12 hu
    have fu : Fr callerClob [(temp j,temp j + 32)] s u := (f.trans (show Fr _ _ _ y from frR rfl rfl _)).trans (frR rfl rfl _)
    exact ⟨_,16,19,by decide,by decide,((st.trans st').trans sj).trans sv,pv,nv,(fun hx => absurd hx (by decide)),
      fu.trans (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))⟩
  · obtain ⟨v,sv,pv,nv,av,fv⟩ := copyRun (s := chooseB.res.toState s) p hj x24 x27 x12
      (show Raw _ _ a from ⟨h.w0,h.w1,h.w2,h.w3⟩)
    exact ⟨_,47,65,by decide,le_rfl,st.trans sv,pv,nv,fun _ => av,f.trans fv⟩

abbrev rc := Reg.x24 :: callerClob
abbrev slot (t j : Nat) := base t + 32*j
def laneR (t j : Nat) := [hbR,(temp j,temp j+32),(slot t j,slot t j+24)]

theorem storeRun {nd : Node} (ht : t < 512) (hj : j < 8)
    (pc : s.pc = 0x2044#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps emuSignImage s 8 8 u ∧ u.pc = (if j+1 < 8 then 0x2480#64 else 0x2064#64) ∧
      u.getReg .x24 = W (j+1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  have hm := store3 (s := s) (t := storeB.res.toState s) (a := slot t j) (nd := nd)
    (fun _ => rfl) (by unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega) h.1 h.2.1 h.2.2
  have st := cblk28 27 8 storeB rfl (by decide) s pc (by
    ev [storeB.res,x24,x25,W,shl_nat,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega))
  refine ⟨_,st,?_,?_,hm.1,resRegs rfl s,hm.2⟩
  · ev [storeB.res,x24]; clear * - hj; revert j; decide +kernel
  · ev [storeB.res,x24,W,bv_ofNat_add]

theorem laneRun {b : Bool} {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x2480#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (ask pos r t p j) 118 1 fun v a =>
      v.pc = (if j+1 < 8 then 0x2480#64 else 0x2064#64) ∧ v.getReg .x24 = W (j+1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  rw [← bind_pure (ask pos r t p j)]
  refine Run.bind (queryRun i pc hj x24) (K' := 73) (B' := 0) ?_
  rintro u a ⟨pu,au,u12,fu⟩
  obtain ⟨v,k,c,hk,hc,sv,pv,nv,av,fv⟩ := reduceRun pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au
  obtain ⟨w,sw,pw,w24,nw,fw⟩ := storeRun i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (Run.steps (sv.trans sw) (by omega) (Run.ret (P := fun w a =>
    w.pc = (if j+1 < 8 then 0x2480#64 else 0x2064#64) ∧ w.getReg .x24 = W (j+1) ∧
    Nd w (slot t j) (laneNode b a) ∧ (b → Raw w (W (temp j)) a) ∧ Fr rc (laneR t j) s w)
    (a := a) ⟨pw,w24,nw,fun hb => ?_,?_⟩)).mono (by omega) le_rfl fun _ _ h => h
  · have := i.ht
    exact rawFrame (av hb) fw.2 (by unfold temp; omega) (by simp [temp,slot,base]; omega)
  · exact ((fu.weaken (by decide) (by simp [FtsOwn.Sub,laneR])).trans
      (fv.weaken (by decide) (by simp [FtsOwn.Sub,laneR]))).trans
      (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub,laneR]))

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgLane

section E1SgBatch

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

def batchR (t j : Nat) := [hbR,(temp j,temp 8),(slot t j,slot t 8)]
def rawPC (j : Nat) : Word := if j < 8 then 0x2480#64 else 0x2064#64

theorem inputNext {p : Node × Node} (i : InputAt s pos r src t p) (hj : j < 8)
    (f : Fr rc (laneR t j) s u) : InputAt u pos r src t p := by
  have ht := i.ht
  have hs := i.hs
  refine ⟨i.hp,i.hr,ht,hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
    (f.1 _ (by decide)).trans i.h22,(f.1 _ (by decide)).trans i.h25,(f.1 _ (by decide)).trans i.h27,
    (f.2 _ ?_).trans i.posW,i.l.frame f.2 (by omega) ?_,i.h.frame f.2 (by omega) ?_⟩ <;>
    simp [laneR,hbR,temp,slot,base] <;> omega

theorem batchSub (t j : Nat) (hj : j < 8) :
    FtsOwn.Sub (laneR t j) (batchR t j) ∧ FtsOwn.Sub (batchR t (j+1)) (batchR t j) := by
  constructor <;> intro a ha <;>
    simp only [laneR,batchR,List.mem_cons,List.not_mem_nil,or_false] at ha <;>
    rcases ha with rfl | rfl | rfl
  all_goals first
    | exact ⟨hbR,by simp [batchR], le_rfl, le_rfl⟩
    | exact ⟨(temp j,temp 8),by simp [batchR],by simp only [temp,slot]; omega,by simp only [temp,slot]; omega⟩
    | exact ⟨(slot t j,slot t 8),by simp [batchR],by simp only [temp,slot]; omega,by simp only [temp,slot]; omega⟩

/-- Starting at lane j, write the suffix through lane 7, in query order. -/
theorem batch {b : Bool} {p : Node × Node} (n : Nat) (i : InputAt s pos r src t p)
    (hn : j + n = 8) (pc : s.pc = rawPC j) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (seqM (ask pos r t p) n j) (n * 118) n fun u as =>
      u.pc = 0x2064#64 ∧ Fr rc (batchR t j) s u ∧ as.length = n ∧
      ∀ k < n, Nd u (slot t (j+k)) (laneNode b (as.getD k 0)) ∧
        (b → Raw u (W (temp (j+k))) (as.getD k 0)) := by
  induction n generalizing s j with
  | zero =>
    rw [seqM, Nat.zero_mul]
    exact Run.ret ⟨by simpa [rawPC,show j = 8 by omega] using pc,Fr.refl _ _ _,rfl,fun _ h => by omega⟩
  | succ n ih =>
    have hj : j < 8 := by omega
    have ht := i.ht
    rw [rawPC,if_pos hj] at pc
    rw [seqM, Nat.succ_mul, Nat.add_comm (n*118), Nat.add_comm n 1]
    refine Run.bind (laneRun i pc hj x24 x26) (K' := n*118) (B' := n) ?_
    rintro u a ⟨pu,u24,nu,au,fu⟩
    have h := ih (inputNext i hj fu) (by omega) pu u24 ((fu.1 _ (by decide)).trans x26)
    refine Run.bind h (K' := 0) (B' := 0) ?_
    rintro v as ⟨pv,fv,hl,arr⟩
    obtain ⟨hs,hs'⟩ := batchSub t j hj
    refine Run.ret ⟨pv,(fu.weaken (fun _ h => h) hs).trans (fv.weaken (fun _ h => h) hs'),by simp [hl,Nat.add_comm],?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [List.getD_cons_zero,Nat.add_zero]
      exact ⟨nu.frame fv.2 (by unfold slot base; omega) (by simp [batchR,hbR,slot,base,temp]; omega),
        fun hb => rawFrame (au hb) fv.2 (by unfold temp; omega) (by simp [batchR,hbR,slot,base,temp]; omega)⟩
    | succ k =>
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using arr k (by omega)

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgBatch

section E1SgFill

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block prep0 := symRun {} (ycut 0 4) 0x2348#64 40
shrincs_block put0 := symRun {} (ycut 4 3) 0x2358#64 40
shrincs_block prep1 := symRun {} (ycut 7 4) 0x2364#64 40
shrincs_block put1a := symRun {} (ycut 11 3) 0x2374#64 40
shrincs_block put1b := symRun {} (rcut 0 1) 0x1d54#64 40
shrincs_block put1 := symRun {} (ycut 11 2 ++ rcut 0 1) 0x2374#64 40
shrincs_block prep2 := symRun {} (rcut 1 4) 0x1d58#64 40
shrincs_block put2 := symRun {} (rcut 5 3) 0x1d68#64 40

abbrev fillPC (j : Nat) := W (if j = 0 then 0x2348 else if j = 1 then 0x2364 else 0x1d58 + 28*(j-2))
abbrev retPC (j : Nat) := W (if j = 0 then 0x2358 else if j = 1 then 0x2374 else 0x1d68 + 28*(j-2))

theorem prepRun (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0xd0000) :
    ∃ u, Steps emuSignImage s 4 4 u ∧ u.pc = 0x2f68#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, yblk 0 4 prep0 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep0.res,x27] <;> rfl
  · refine ⟨_, yblk 7 4 prep1 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep1.res,x27] <;> rfl
  · refine ⟨_, rblk 1 4 prep2 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep2.res,x27] <;> rfl

theorem putRun {nd : Node} (ht : t < 512) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps emuSignImage s (if j = 1 then 4 else 3) (if j = 1 then 4 else 3) u ∧ u.pc = fillPC (j+1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have hm := store3 (s := s) (t := put0.res.toState s) (a := slot t 0) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, yblk 4 3 put0 rfl (by decide) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put0.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · have hm := store3 (s := s) (t := put1.res.toState s) (a := slot t 1) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    have sa := yblk 11 3 put1a rfl (by decide) s pc (by
      ev [put1a.res,x25,W,bv_ofNat_add]
      refine ⟨?_,?_⟩ <;> exact av8 (by omega) (by omega))
    have sb := rblk 0 1 put1b rfl (by decide) (put1a.res.toState s) rfl (by
      ev [put1b.res,put1a.res,x25,W,bv_ofNat_add]
      exact av8 (by omega) (by omega))
    exact ⟨_,sa.trans sb,rfl,hm.1,(fun r _ => by cases r <;> rfl),hm.2⟩
  · have hm := store3 (s := s) (t := put2.res.toState s) (a := slot t 2) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, rblk 5 3 put2 rfl (by decide) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put2.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)

def fillR (e : Frame) (t : Nat) := (base t,slot t 3) :: scratch e

structure Fill (e : Frame) (t : Nat) (h : Nat → BitVec 256) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc = fillPC j
  sp : s.getReg .x2 = e.sp
  x25 : s.getReg .x25 = W (base t)
  x27 : s.getReg .x27 = W 0xd0000
  raw : ∀ k, 3 ≤ k → k < 8 → Raw s (W (temp k)) (h k)
  nodes : ∀ k < 8, k < j ∨ 3 ≤ k → Nd s (slot t k) (smValue h k)

theorem readable (j : Nat) (hj : j < 8) : Readable (W (temp j)) := by
  simp only [Readable,W,bv_ofNat_add,temp]
  refine ⟨?_,?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)

theorem fillStep {h : Nat → BitVec 256} (ht : t < 512) (hj : j < 3) (f : Fill e t h j s) :
    ∃ u, Steps emuSignImage s (4 + (87 + (28 + (if j = 1 then 15 else 13) + 26)) + (if j = 1 then 4 else 3)) (4 + (123 + (28 + (if j = 1 then 21 else 19) + 29)) + (if j = 1 then 4 else 3)) u ∧ Fill e t h (j+1) u ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u,su,pu,u1,u10,u11,u12,fu⟩ := prepRun hj f.pc f.x27
  obtain ⟨al,ah,bl,bh,_⟩ := smFst_snd j
  have low : ∀ k < 8, (W (temp k)).toNat < 0x100000 := by
    intro k hk; unfold W temp; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨v,sv,pv,rv,mv,nv⟩ := synRun (low _ ah) (low _ bh) (readable _ ah) (readable _ bh)
    hj pu ((fu.1 _ (by decide)).trans f.sp) u10 u11 u12
    (rawFrame (f.raw _ al ah) fu.2 (by unfold temp; omega) (by simp))
    (rawFrame (f.raw _ bl bh) fu.2 (by unfold temp; omega) (by simp))
  rw [u1] at pv
  have ra : retPC j &&& ~~~1#64 = retPC j := by clear * - hj; revert j; decide +kernel
  obtain ⟨w,sw,pw,nw,fw⟩ := putRun ht hj (pv.trans ra)
    ((rv _ (by decide)).trans ((fu.1 _ (by decide)).trans f.x25)) nv
  have fv : Fr callerClob (scratch e) s v :=
    (fu.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans ⟨rv.mono (by decide),mv⟩
  have F : Fr callerClob (fillR e t) s w :=
    (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub,fillR,scratch])).trans
      (fw.weaken (fun _ h => h) (by
        intro a ha; rw [List.mem_singleton] at ha; subst a
        exact ⟨(base t,slot t 3),by simp [fillR],by simp [slot],by simp only [slot]; omega⟩))
  have := e.lo
  refine ⟨w,(su.trans sv).trans sw,⟨pw,(F.1 _ (by decide)).trans f.sp,(F.1 _ (by decide)).trans f.x25,
    (F.1 _ (by decide)).trans f.x27,?_,?_⟩,F⟩
  · intro k kl kh
    exact rawFrame (f.raw k kl kh) F.2 (by unfold temp; omega)
      (by simp [fillR,scratch,temp,base,slot]; omega)
  · intro k kh hk
    by_cases hkj : k = j
    · subst k; rw [smValue,if_pos hj]; exact nw
    · exact ((f.nodes k kh (by omega)).frame fv.2 (by unfold slot base; omega)
        (by simp [scratch,slot,base]; omega)).frame fw.2 (by unfold slot base; omega)
        (by simp [slot]; omega)

theorem fillRun {h : Nat → BitVec 256} (ht : t < 512) (f : Fill e t h 0 s) :
    ∃ u, Steps emuSignImage s 486 621 u ∧ u.pc = 0x1d74#64 ∧
      (∀ j < 8, Nd u (slot t j) (smValue h j)) ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u,su,hu,fu⟩ := fillStep ht (by decide) f
  obtain ⟨v,sv,hv,fv⟩ := fillStep ht (by decide) hu
  obtain ⟨w,sw,hw,fw⟩ := fillStep ht (by decide) hv
  exact ⟨w,(su.trans sv).trans sw,hw.pc,fun j hj => hw.nodes j hj (by omega),(fu.trans fv).trans fw⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgFill

section E1SgGroup

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block maskB := symRun {} (ccut28 3 1) 0x1fe4#64 40
shrincs_block flagB := symRun {} (gcut 0 2) 0x2478#64 40
shrincs_block toFill := symRun {} (ccut28 36 1) 0x2068#64 40
shrincs_block skipB := symRun {} (ccut28 35 1) 0x2064#64 40

abbrev gc := Reg.x26 :: rc
def groupR (e : Frame) (t : Nat) := hbR :: (temp 0,temp 8) :: (base t,base (t+1)) :: scratch e

theorem startGroup {p : Node × Node} (hlo : 2 ≤ r) (i : InputAt s pos r src t p) (pc : s.pc = 0x1fe4#64) :
    ∃ u k, k ≤ 19 ∧ Steps emuSignImage s k k u ∧ u.pc = 0x2480#64 ∧
      u.getReg .x24 = W (if smMasked r t then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r t) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have st := cblk28 3 1 maskB rfl (by decide) s pc trivial
  have hr := i.hr
  have h6 : (maskB.res.toState s).getReg .x6 = BitVec.ofNat 64 (r-2) := by
    change s.getReg .x22 + 18446744073709551614#64 = _
    rw [i.h22]
    clear * - hr hlo
    revert r; decide +kernel
  obtain ⟨v,n,hn,sv,pv,rv,mv,v5⟩ := maskMid (u := maskB.res.toState s) (r := r)
    (by omega) i.ht rfl i.h20 h6
  rw [← show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, hlo, hr]] at v5
  have sw := gblk 0 2 flagB rfl (by decide) v pv trivial
  let w := flagB.res.toState v
  have w24 : w.getReg .x24 = W (if smMasked r t then 3 else 0) := by
    ev [w,flagB.res,v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := v5
  have fw : Fr gc [] s w :=
    ((frR (r := maskB.res) rfl rfl _).trans ⟨rv.mono (by decide),memAll mv⟩).trans (frR rfl rfl _)
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp,i.hr,i.ht,i.hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22,(f.1 _ (by decide)).trans i.h25,(f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1,(f.2 _ (by simp)).trans i.l.2.1,(f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1,(f.2 _ (by simp)).trans i.h.2.1,(f.2 _ (by simp)).trans i.h.2.2⟩⟩
  exact ⟨w,1+n+2,by omega,(st.trans sv).trans sw,rfl,w24,w26,keep _ fw,fw⟩

theorem batchGroup {j : Nat} (hj : j ≤ 8) : FtsOwn.Sub (batchR t j) (groupR e t) := by
  intro a ha
  simp only [batchR,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨hbR,by simp [groupR],le_rfl,le_rfl⟩
  · exact ⟨(temp 0,temp 8),by simp [groupR],by simp [temp],le_rfl⟩
  · exact ⟨(base t,base (t+1)),by simp [groupR],by simp [slot],by simp only [base,slot]; omega⟩

theorem fillGroup : FtsOwn.Sub (fillR e t) (groupR e t) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨(base t,base (t+1)),by simp [groupR],le_rfl,by simp only [base,slot]; omega⟩
  · exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)),le_rfl,le_rfl⟩

def GroupOut (e : Frame) (t : Nat) (s u : MachineState) (g : List Node) :=
  u.pc = 0x1d74#64 ∧ Fr gc (groupR e t) s u ∧ ∀ j < 8, Nd u (slot t j) (g.getD j 0)

theorem ordinaryEq (pos r t : Nat) (p : Node × Node) (h : ¬ smMasked r t) :
    ftsGroupM pos r t p = (seqM (ask pos r t p) 8 0 >>= fun a => pure (a.map chainNodeOf)) := by
  rw [ftsGroupM, if_neg h]
  let g := fun j => do
    let x ← ask pos r t p j
    pure (chainNodeOf x)
  have erase : ∀ j, Sparse.Erases (ask pos r t p j) chainNodeOf (g j) := by
    intro j δ k; simp only [g,bind_assoc,pure_bind]
  have eq := Sparse.Erases.seq erase 8 0 (δ := List Node) pure
  rw [bind_pure] at eq
  exact eq

attribute [local irreducible] seqM FtsOwn.Run

theorem groupRun {p : Node × Node} (hlo : 2 ≤ r) (i : InputAt s pos r src t p) (pc : s.pc = 0x1fe4#64)
    (sp : s.getReg .x2 = e.sp) :
    Run s (ftsGroupM pos r t p) 1234 8 (GroupOut e t s) := by
  obtain ⟨u,k,hk,su,pu,u24,u26,iu,fu⟩ := startGroup hlo i pc
  have ht := i.ht
  refine (Run.steps su le_rfl (K := 1215) (B := 8) (P := GroupOut e t s) ?_).mono (by omega) le_rfl fun _ _ h => h
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  by_cases h : smMasked r t
  · rw [ftsGroupM,if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    have hbatch := batch (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine Run.mono (P := GroupOut e t s) (K := 5*118 + 623) (B := 5+0) ?_ (by decide) (by decide) (fun _ _ h => h)
    refine Run.bind hbatch (K' := 623) (B' := 0) ?_
    rintro v as ⟨pv,fv,_,arr⟩
    have sw := cblk28 35 1 skipB rfl (by decide) v pv trivial
    let dest := skipB.res.toState v
    have go : dest.pc = 0x2068#64 := by
      ev [dest,skipB.res,fv.1 .x26 (by decide),u26]; rfl
    have stf := cblk28 36 1 toFill rfl (by decide) dest go trivial
    let w := toFill.res.toState dest
    have fd : Fr gc (groupR e t) s dest :=
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _)
    have fw : Fr gc (groupR e t) s w := fd.trans (frR rfl rfl _)
    let H := fun j => as.getD (j-3) 0
    have hw : Fill e t H 0 w := by
      refine ⟨?_,(fw.1 _ (by decide)).trans sp,(fw.1 _ (by decide)).trans i.h25,
        (fw.1 _ (by decide)).trans i.h27,?_,?_⟩
      · rfl
      · intro j lo hi
        have a := (arr (j-3) (by omega)).2 rfl
        rw [show 3 + (j-3) = j by omega] at a
        exact ⟨a.w0,a.w1,a.w2,a.w3⟩
      · intro j hi lo
        rw [smValue,if_neg (by omega)]
        have a := (arr (j-3) (by omega)).1
        rw [show 3 + (j-3) = j by omega] at a
        exact ⟨a.1,a.2.1,a.2.2⟩
    obtain ⟨z,sz,pz,az,fz⟩ := fillRun ht hw
    refine Run.steps ((sw.trans stf).trans sz) (by decide) (K := 0) (Run.ret ⟨pz,
      fw.trans (fz.weaken (by decide) fillGroup),?_⟩)
    intro j hj
    rw [S2795.Red.getD_map_range _ _ hj]
    exact az j hj
  · rw [ordinaryEq _ _ _ _ h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    refine Run.mono (P := GroupOut e t s) (K := 8*118 + 1) (B := 8+0) ?_ (by decide) (by decide) (fun _ _ h => h)
    refine Run.bind (batch (b := false) (j := 0) 8 iu rfl pu u24 u26) (K' := 1) (B' := 0) ?_
    rintro v as ⟨pv,fv,hl,arr⟩
    have sw := cblk28 35 1 skipB rfl (by decide) v pv trivial
    refine Run.steps sw (by decide) (K := 0) (Run.ret ⟨?_,
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _),?_⟩)
    · ev [skipB.res,fv.1 .x26 (by decide),u26]; rfl
    · intro j hj
      have a := (arr j hj).1
      rw [Nat.zero_add,← List.getElem_eq_getD (h := by omega)] at a
      rw [← List.getElem_eq_getD (h := by simpa [hl] using hj),List.getElem_map]
      exact ⟨a.1,a.2.1,a.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgGroup

section E1SgRow

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block nextC := symRun {} ((NAT_CODE_groupEnd.drop 0).take 2) 0x2d5c#64 40
shrincs_block nextB := symRun {} (rcut 8 2) 0x1d74#64 40

abbrev loopC := Reg.x20 :: Reg.x25 :: gc
def loopR (e : Frame) := hbR :: (0xd0000,0xd0100) :: (0xb0000,0xd0000) :: scratch e
def loopPC (i : Nat) : Word := if i < 512 then 0x1fe4#64 else 0x2d64#64

theorem nextRun (ht : t < 512) (pc : s.pc = 0x1d74#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W 512) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, Steps emuSignImage s 4 4 u ∧ u.pc = loopPC (t+1) ∧ u.getReg .x20 = W (t+1) ∧
      u.getReg .x25 = W (base (t+1)) ∧ Fr loopC [] s u := by
  have st := rblk 8 2 nextB rfl (by decide) s pc trivial
  have su := symRun_sound nextC (CodeAt.sub codeAt_NAT_groupEnd 0 2 (by decide)) _ (show (nextB.res.toState s).pc = _ from rfl) trivial
  refine ⟨_,st.trans su,?_,?_,?_,(frR (r := nextB.res) rfl rfl _).trans (frR rfl rfl _)⟩
  · ev [nextC.res,nextB.res,x20,x21,W,bv_ofNat_add,ult_nat (show t+1 < 2^64 by omega) (show 512 < 2^64 by decide),decide_eq_true_eq,loopPC]
  · ev [nextC.res,nextB.res,x20,W,bv_ofNat_add]
  · ev [nextC.res,nextB.res,x25,W,bv_ofNat_add]; congr 1

structure Loop (e : Frame) (s : MachineState) (t : Nat) (mg : List (List Node)) (u : MachineState) : Prop where
  pc : u.pc = loopPC t
  h20 : u.getReg .x20 = W t
  h25 : u.getReg .x25 = W (base t)
  fr : Fr loopC (loopR e) s u
  row : ∀ i < t, ∀ j < 8, Nd u (slot i j) ((mg.getD i []).getD j 0)

theorem subLoop (e : Frame) (ht : t < 512) : FtsOwn.Sub (groupR e t) (loopR e) := by
  intro a ha
  simp only [groupR,List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact ⟨hbR,by simp [loopR],le_rfl,le_rfl⟩
  · exact ⟨(0xd0000,0xd0100),by simp [loopR],le_rfl,le_rfl⟩
  · exact ⟨(0xb0000,0xd0000),by simp [loopR],by simp [base],by simp only [base]; omega⟩
  · exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)),le_rfl,le_rfl⟩

theorem loopRun {tops : List (Node × Node)} (hlo : 2 ≤ r) (hp : pos < 2^40) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x1fe4#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W 512) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0xd0000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    Run s (seqM (fun t => ftsGroupM pos r t (tops.getD t 0)) 512 0) (512*1238) (512*8)
      fun u mg => mg.length = 512 ∧ Loop e s 512 mg u := by
  have lo := e.lo
  refine Run.seq (K := 1238) (B := 8) (Loop e s) ?_ ⟨pc,x20,x25,Fr.refl _ _ _,fun _ h => by omega⟩
  intro t mg u ht hmg inv
  have f := inv.fr
  have pair := htp t (by omega)
  have i : InputAt u pos r src t (tops.getD t 0) := by
    refine ⟨hp,hr,ht,hs,(f.1 _ (by decide)).trans x8,inv.h20,(f.1 _ (by decide)).trans x22,inv.h25,
      (f.1 _ (by decide)).trans x27,(f.2 _ ?_).trans posW,
      (nd_iff.mp pair.1).frame f.2 (by omega) ?_,(nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
      simp [loopR,hbR,scratch] <;> omega
  refine Run.andThen (c := 4) (groupRun hlo i (by rw [inv.pc,loopPC,if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_
  rintro v g ⟨pv,fv,gv⟩
  obtain ⟨w,sw,pw,w20,w25,fw⟩ := nextRun ht pv ((fv.1 _ (by decide)).trans inv.h20)
    ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
  refine ⟨w,4,le_rfl,sw,pw,w20,w25,(f.trans (fv.weaken (by decide) (subLoop e ht))).trans
    (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub])),?_⟩
  intro i hi j hj
  rw [getD_push,hmg]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [if_pos h]
    exact ((inv.row i h j hj).frame fv.2 (by unfold slot base; omega)
      (by simp [groupR,slot,base,hbR,temp,scratch]; omega)).frame fw.2 (by unfold slot base; omega) (by simp)
  · rw [if_neg (lt_irrefl _),if_pos rfl]
    exact (gv j hj).frame fw.2 (by unfold slot base; omega) (by simp)

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgRow

section E1SgPass

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block testB := symRun {} (ccut28 74 4) 0x2100#64 40
shrincs_block downB := symRun {} (ccut28 78 2) 0x2110#64 40
shrincs_block saveB := symRun {} ((NAT_CODE_ms_search.drop 3).take 7) 0x1384#64 40
shrincs_block exitB := symRun {} ((NAT_CODE_groupEnd.drop 2).take 7) 0x2d64#64 40

def passR (s : MachineState) := [hbR,(0xb0000,0xd0100),stk s 144]
abbrev passC := Reg.x20 :: callerClob
abbrev enterC := [Reg.x2,Reg.x25,Reg.x27]

structure SavedRegs (e : Frame) (s u : MachineState) : Prop where
  x24 : u.getMem e.sp = s.getReg .x24
  x25 : u.getMem (e.sp+72#64) = s.getReg .x25
  x26 : u.getMem (e.sp+80#64) = s.getReg .x26
  x27 : u.getMem (e.sp+88#64) = s.getReg .x27

theorem enterRun (pc : s.pc = 0x2110#64) (sp : StackOK s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), Steps emuSignImage s 9 9 u ∧ u.pc = 0x1fe4#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧ u.getReg .x25 = W (base 0) ∧ u.getReg .x27 = W 0xd0000 ∧
      SavedRegs e s u ∧ Fr enterC [stk s 144] s u := by
  obtain ⟨al,lo,_⟩ := sp
  let e : Frame := ⟨W ((s.getReg .x2).toNat-96),by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,by rw [bv_ofNat_toNat_of_lt (by omega)]; omega⟩
  have he : e.sp.toNat + 96 = (s.getReg .x2).toNat := by
    dsimp only [e,W]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have st := cblk28 78 2 downB rfl (by decide) s pc trivial
  let u := downB.res.toState s
  have x2 : u.getReg .x2 = e.sp := bv_add_neg_imm (sp := s.getReg .x2) (k := 96) (by omega)
  have sv := symRun_sound saveB (CodeAt.sub codeAt_NAT_ms_search 3 7 (by decide)) u rfl (by
    ev [saveB.res,x2]
    exact ⟨e.slotOk (k := 88) (by decide) (by decide),e.slotOk (k := 80) (by decide) (by decide),
      e.slotOk (k := 72) (by decide) (by decide),e.slotOk (k := 0) (by decide) (by decide)⟩)
  refine ⟨e,_,st.trans sv,rfl,x2,he,rfl,rfl,?_,(resRegs (clob := enterC) (r := downB.res) rfl s).trans
    (resRegs (clob := enterC) rfl u) (fun _ h => h) (fun _ h => h),?_⟩
  · have eq : ∀ a : Word, e.sp = e.sp + a ↔ a = 0 := by simp
    constructor <;> simp [Result.toState_getMem,saveB.res,memEval,Addr.eval,E.eval,x2,
      BitVec.add_right_inj,eq] <;> rfl
  · have ne : ∀ a : Word, (∀ q ∈ [stk s 144], a.toNat < q.1 ∨ q.2 ≤ a.toNat) →
        ∀ k < 96, a ≠ e.sp + W k := by
      intro a ha k hk eq
      have ha := ha _ (List.mem_singleton_self _)
      rw [eq,e.slot hk] at ha
      simp only [stk] at ha
      omega
    intro a ha
    rw [Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [saveB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval,E.eval,x2] <;> exact ne a ha _ (by decide)

theorem exitRun {mg : List (List Node)} (h : Loop e u 512 mg v) (sp : u.getReg .x2 = e.sp)
    (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 144] s u) :
    ∃ w, Steps emuSignImage v 7 7 w ∧ w.pc = 0x2de4#64 ∧ w.getReg .x20 = 0#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo
  have sv := symRun_sound exitB (CodeAt.sub codeAt_NAT_groupEnd 2 7 (by decide)) v h.pc (by
    ev [exitB.res,v2]
    exact ⟨e.slotOk (k := 88) (by decide) (by decide),e.slotOk (k := 80) (by decide) (by decide),
      e.slotOk (k := 72) (by decide) (by decide),e.slotOk (k := 0) (by decide) (by decide)⟩)
  have keep : ∀ k < 96, k = 0 ∨ 72 ≤ k → v.getMem (e.sp + W k) = u.getMem (e.sp + W k) := by
    intro k hk hk'
    apply h.fr.2
    rw [e.slot hk]
    simp [loopR,hbR,scratch]; omega
  have k0 : v.getMem e.sp = s.getReg .x24 := by
    have hh := keep 0 (by decide) (by decide)
    simp [W] at hh
    exact hh.trans save.x24
  have k1 := (keep 72 (by decide) (by decide)).trans save.x25
  have k2 := (keep 80 (by decide) (by decide)).trans save.x26
  have k3 := (keep 88 (by decide) (by decide)).trans save.x27
  have k4 : e.sp + 96#64 = s.getReg .x2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (96#64).toNat = 96 from rfl,he,Nat.mod_eq_of_lt (s.getReg .x2).isLt]
  let w := exitB.res.toState v
  have rw' : RegsPreserved [.x2,.x20,.x24,.x25,.x26,.x27] v w := resRegs rfl v
  refine ⟨_,sv,rfl,rfl,⟨?_,?_⟩,?_⟩
  · intro x hx
    by_cases h' : x ∈ [Reg.x2,.x24,.x25,.x26,.x27]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl <;> ev [exitB.res,v2,BitVec.add_zero]
      exacts [k4,k0,k1,k2,k3]
    have z : ∀ x ∉ passC, x ∉ [Reg.x2,.x24,.x25,.x26,.x27] →
        x ∉ [Reg.x2,.x20,.x24,.x25,.x26,.x27] ∧ x ∉ loopC ∧ x ∉ enterC := by
      intro y; simp only [passC,loopC,enterC,gc,rc,List.mem_cons,List.not_mem_nil]; tauto
    obtain ⟨a,b,c⟩ := z x hx h'
    exact (rw' x a).trans ((h.fr.1 x b).trans (f.1 x c))
  · intro a ha
    simp [passR,stk,hbR] at ha
    exact (h.fr.2 a (by simp [loopR,hbR,scratch]; omega)).trans
      (f.2 a (by simp [stk]; omega))
  · intro _ _ i hi j hj
    have nd := h.row i hi j hj
    exact nd_iff.mpr ⟨nd.1,nd.2.1,nd.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgPass

section E1SgMerge

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.SgVm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

def passK (r : Nat) := if 2 ≤ r ∧ r < 14 then 633916 else 5
def passB (r : Nat) := if 2 ≤ r ∧ r < 14 then 4096 else 0
def PassOut (s : MachineState) (r : Nat) (u : MachineState) (mg : List (List Node)) :=
  u.pc = 0x2de4#64 ∧ u.getReg .x20 = 0#64 ∧ Fr passC (passR s) s u ∧ RowAt u r mg

attribute [local irreducible] seqM FtsOwn.Run

/-- All 512 children, with the original callee-saved registers restored. -/
theorem mergePass {tops : List (Node × Node)} {gd : GoodDigest} (hr : r < 15)
    (hs : src = 0xa0000 ∨ src = 0xa8000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops)
    (pc : s.pc = 0x2100#64) (sp : StackOK s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (x8 : s.getReg .x8 = W src) (x21 : s.getReg .x21 = W (nOwners gd.pos.U r))
    (x22 : s.getReg .x22 = W r) (posW : s.getMem 0x10e0#64 = W gd.pos.nat) :
    Run s (ftsMergeRowM gd.pos.nat r tops) (passK r) (passB r) (PassOut s r) := by
  have st := cblk28 74 4 testB rfl (by decide) s pc trivial
  let v := testB.res.toState s
  have fv : Fr passC (passR s) s v := frR rfl rfl _
  have pv : v.pc = if 2 ≤ r ∧ r < 14 then 0x2110#64 else 0x2de4#64 := by
    ev [v,testB.res,x22]
    clear * - hr; revert r; decide +kernel
  unfold ftsMergeRowM passK passB
  split_ifs at pv ⊢ with hm
  · have hp : gd.pos.nat < 2 ^ 40 := by
      have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat; omega
    obtain ⟨hl,tp⟩ := htp.resolve_left (by omega)
    rw [nOwners,if_neg (by omega),if_neg (by omega)] at hl x21
    obtain ⟨e,u,su,pu,u2,he,u25,u27,sv,fu⟩ := enterRun pv sp hi
    have mem : MemEqOutside [stk s 144] s u := fu.2
    have lo := sp.2.1
    have tu := FtsSignP.tops_frame mem (by omega) hl.le
      (fun a l h => by simp [stk]; omega) tp
    have lp := loopRun hm.1 hp hm.2 hs hl tu pu u2 ((fu.1 _ (by decide)).trans x8)
      (show u.getReg .x20 = 0#64 from fu.1 _ (by decide)) ((fu.1 _ (by decide)).trans x21)
      ((fu.1 _ (by decide)).trans x22) u25 u27 ((mem _ (by simp [stk]; omega)).trans posW)
    refine Run.mono (K := 13 + (512*1238 + 7)) (B := 512*8) (P := PassOut s r)
      (Run.steps (st.trans su) (by decide) (K := 512*1238+7) (Run.andThen (c := 7) lp ?_))
      (by decide) (by decide) (fun _ _ h => h)
    rintro z mg ⟨_,hz⟩
    obtain ⟨w,sw,pw,w20,fw,row⟩ := exitRun (r := r) hz u2 he sv fu
    exact ⟨w,7,le_rfl,sw,pw,w20,fv.trans fw,row⟩
  · refine Run.mono (K := 4) (B := 0) (P := PassOut s r) ?_ (by decide) (by decide) (fun _ _ h => h)
    exact Run.steps st (by decide) (K := 0)
      (Run.ret ⟨pv,rfl,fv,fun l h => (hm ⟨l,h⟩).elim⟩)

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgMerge
