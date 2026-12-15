import ShrincsGolfCandidate.Match.Machine.NatInst
import ShrincsGolfCandidate.Match.Machine.SgHelpers
import ShrincsGolfCandidate.Match.Machine.FtsOwnBase
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.S2795.RedCircuitEval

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
    (low : ptr.toNat < 0x620000) (h : Raw s ptr b) : Raw t ptr b := by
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

shrincs_block save1 := symRun {} (scut 31 4) 0x2b3c#64 40
shrincs_block save2 := symRun {} (scut 35 7) 0x2b4c#64 40

theorem synRun {pa pb : Word} (lowA : pa.toNat < 0x620000) (lowB : pb.toNat < 0x620000)
    (okA : Readable pa) (okB : Readable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x2b3c#64) (sp : s.getReg .x2 = e.sp)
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
  have up : u.pc = 0x2ac0#64 := rfl
  have u1 : u.getReg .x1 = 0x2b4c#64 := rfl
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
  have wp : w.pc = 0x2ac0#64 := rfl
  have w1 : w.getReg .x1 = 0x2b68#64 := rfl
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
abbrev temp (j : Nat) := 0x610000 + 32*j
abbrev W (a : Nat) := BitVec.ofNat 64 a

def ask (pos r t : Nat) (p : Node × Node) (j : Nat) :=
  hQuery (wireBgsMerge pos r (smOwnerAt r t j) (t%2^roundL r) p.1 p.2)

structure InputAt (s : MachineState) (pos r src t : Nat) (p : Node × Node) : Prop where
  hp : pos < 2^40
  hr : r < 14
  lo : 1 ≤ r
  ht : t < 1024
  small : r ≠ 1 → t < 512
  hs : src = 0xa0000 ∨ src = 0xa8000
  h8 : s.getReg .x8 = W src
  h20 : s.getReg .x20 = W t
  h22 : s.getReg .x22 = W r
  h25 : s.getReg .x25 = W (base t)
  h27 : s.getReg .x27 = W 0x610000
  posW : s.getMem 0x10e0#64 = W pos
  l : Nd s (src + 64*(t%512)) p.1
  h : Nd s (src + 64*(t%512) + 32) p.2

/-! The inner head `0x21e0` jumps to the `SG_row` stub `stubR20`: rounds 2..13 come back to `0x21e4`
(PR 898 port); round 1 builds the shared-merge octet query (owner `smOwnerAt 1`, leaf `t % 16`) in the stub. -/
shrincs_block qJ := symRun {} (gcut 2 1) 0x21e0#64 40
shrincs_block qTest := symRun {} ((NAT_CODE_stubR20.drop 0).take 2) 0x3358#64 40
shrincs_block qBack := symRun {} ((NAT_CODE_stubR20.drop 2).take 2) 0x3360#64 40
shrincs_block queryGo := symRun {} (gcut 3 2) 0x21e4#64 40
shrincs_block sharedPair := symRun { noAlias := true } NAT_CODE_F18a4 0x2538#64 40
shrincs_block queryHi := symRun {} (gcut 5 3) 0x21ec#64 40
shrincs_block queryMid := symRun {} (ccut28 68 6) 0x20e8#64 40
shrincs_block queryB := symRun {} (tcut 0 6) 0x2a9c#64 40
shrincs_block oneA := symRun {} ((NAT_CODE_stubR20.drop 4).take 4) 0x3368#64 40
shrincs_block oneB := symRun {} ((NAT_CODE_stubR20.drop 8).take 12) 0x3378#64 40
shrincs_block oneB2 := symRun {} NAT_CODE_stubR20b 0x2574#64 40
shrincs_block oneCall := symRun {} (tcut 5 1) 0x2ab0#64 40

/-- Cycles of one lane: the query (`laneK r - 73`) plus reduce and store (73). -/
def laneK (r : Nat) := if r = 1 then 126 else 122

/-- Rounds 2..13: from `0x21e4` (after `slli x5,x20,6` in the stub) to the `hash_merge_m` call. -/
theorem queryTail {p : Node × Node} (i : InputAt s pos r src t p) (one : r ≠ 1)
    (pc : s.pc = 0x21e4#64) (x5 : s.getReg .x5 = W t <<< 6) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u, Steps emuSignImage s 24 24 u ∧ u.pc = NAT_PC_hash_merge_m ∧ u.getReg .x1 = 0x2ab4#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t%8) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwner t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.small one
  have hs := i.hs
  have hr := i.hr
  have l := i.l
  have h := i.h
  rw [Nat.mod_eq_of_lt ht] at l h
  have sg := gblk 3 2 queryGo rfl (by decide) s pc trivial
  let g := queryGo.res.toState s
  have sl := symRun_sound sharedPair codeAt_NAT_F18a4 g rfl (by
    ev [g,sharedPair.res,queryGo.res,x5,i.h8,W,shl_nat,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  let l' := sharedPair.res.toState g
  have pl : l'.pc = 0x21ec#64 := by ev [l',g,sharedPair.res,queryGo.res]; decide
  have shi := gblk 5 3 queryHi rfl (by decide) l' pl trivial
  let z := queryHi.res.toState l'
  have smid := cblk28 68 6 queryMid rfl (by decide) z rfl trivial
  let y := queryMid.res.toState z
  have st := tblk 0 6 queryB rfl (by decide) y rfl (by
    simp only [Result.obligs,queryB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval])
  have fg : Fr callerClob [] s g := frR rfl rfl _
  have fl : Fr callerClob [] g l' := frR rfl rfl _
  have fhi : Fr callerClob [] l' z := frR rfl rfl _
  have fmid : Fr callerClob [] z y := frR rfl rfl _
  refine ⟨_, (((sg.trans sl).trans shi).trans smid).trans st, rfl, rfl, ?_, ?_, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩,
    (((fg.trans fl).trans fhi).trans fmid).trans (frR rfl rfl _)⟩
  · have m : W t &&& 7#64 = W (t%8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4*256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [y,z,l',g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, i.h20, i.h22, m, d]
    exact hdr0 (k := 4) (j := t%8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; congr 1; omega
    ev [y,z,l',g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, x24, i.h20, ow]
    change s.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [i.posW]
    exact FtsVerP.word1 _ _ i.hp (by unfold smOwner; omega)
  all_goals ev [y,z,l',g,queryMid.res,queryHi.res,queryB.res,sharedPair.res,queryGo.res,Result.toState_getMem,memEval, x5, i.h8, W, shl_nat, bv_ofNat_add]
  exact l.w0 (by omega)
  exact l.w1 (by omega)
  exact l.w2 (by omega)
  exact h.w0 (by omega)
  exact h.w1 (by omega)
  exact h.w2 (by omega)

/-- Round 1: from `0x3368` in `stubR20` (its last six words at `0x2574`) to the `hash_merge_m` call (`jal x0,0x2ab0` then `jal x1,hash_merge_m`). -/
theorem queryOne {p : Node × Node} (i : InputAt s pos 1 src t p)
    (pc : s.pc = 0x3368#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u, Steps emuSignImage s 30 30 u ∧ u.pc = NAT_PC_hash_merge_m ∧ u.getReg .x1 = 0x2ab4#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF 1 (t%16) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwnerAt 1 t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht
  have hs := i.hs
  have m : W t &&& 511#64 = W (t%512) := by
    have hh := bv_and_mask_eq (W t) 9 (by decide)
    rw [bv_ofNat_toNat_of_lt (by omega)] at hh
    exact hh
  have sb := gblkAt codeAt_NAT_stubR20 4 4 oneA rfl (by decide) s pc trivial
  let b := oneA.res.toState s
  have sc := symRun_sound sharedPair codeAt_NAT_F18a4 b rfl (by
    ev [b,sharedPair.res,oneA.res,i.h8,i.h20,m,W,shl_nat,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  let c := sharedPair.res.toState b
  have pc' : c.pc = 0x3378#64 := by ev [c,b,sharedPair.res,oneA.res]; decide
  have sd1 := gblkAt codeAt_NAT_stubR20 8 12 oneB rfl (by decide) c pc' trivial
  let d1 := oneB.res.toState c
  have sd2 := symRun_sound oneB2 codeAt_NAT_stubR20b d1 (by ev [d1,oneB.res] <;> decide) (by
    ev [oneB2.res] <;> decide)
  let d := oneB2.res.toState d1
  have se := tblk 5 1 oneCall rfl (by decide) d rfl trivial
  have fb : Fr callerClob [] s b := frR rfl rfl _
  have fc : Fr callerClob [] b c := frR rfl rfl _
  have fd1 : Fr callerClob [] c d1 := frR rfl rfl _
  have fd2 : Fr callerClob [] d1 d := frR rfl rfl _
  refine ⟨_,(((sb.trans sc).trans sd1).trans sd2).trans se,rfl,rfl,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,
    (((fb.trans fc).trans fd1).trans fd2).trans (frR rfl rfl _)⟩
  · have lf : W t &&& 15#64 = W (t%16) := by
      have hh := bv_and_mask_eq (W t) 4 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh
    ev [oneCall.res,d,d1,c,b,oneB2.res,oneB.res,sharedPair.res,oneA.res,i.h20,i.h22,lf]
    exact hdr0 (k := 4) (r := 1) (j := t%16) (by decide) (by omega) (by omega)
  · have ow : ((W (t%512) >>> 4) + (W j <<< 5)) + ((W t >>> 9) <<< 8) = W (smOwnerAt 1 t j) := by
      rw [shr_nat 4 (by omega),shr_nat 9 (by omega),shl_nat,shl_nat,bv_ofNat_add,bv_ofNat_add]
      simp only [smOwnerAt,if_true,W]; apply congrArg (BitVec.ofNat 64); omega
    ev [oneCall.res,d,d1,c,b,oneB2.res,oneB.res,sharedPair.res,oneA.res,Result.toState_getMem,memEval,i.h20,x24,m,ow]
    change s.getMem 0x10e0#64 ||| W (smOwnerAt 1 t j) <<< 48 = _
    rw [i.posW]
    exact FtsVerP.word1 _ _ i.hp (by simp only [smOwnerAt,if_true]; omega)
  all_goals ev [oneCall.res,d,d1,c,b,oneB2.res,oneB.res,sharedPair.res,oneA.res,Result.toState_getMem,memEval,i.h8,i.h20,m,W,shl_nat,bv_ofNat_add]
  exact i.l.w0 (by omega)
  exact i.l.w1 (by omega)
  exact i.l.w2 (by omega)
  exact i.h.w0 (by omega)
  exact i.h.w1 (by omega)
  exact i.h.w2 (by omega)

theorem queryArgs {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x21e0#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u k, k + 93 ≤ laneK r ∧ Steps emuSignImage s k k u ∧ u.pc = NAT_PC_hash_merge_m ∧ u.getReg .x1 = 0x2ab4#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t%2^roundL r) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwnerAt r t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have hr := i.hr
  have sj := gblk 2 1 qJ rfl (by decide) s pc trivial
  let a := qJ.res.toState s
  have sa := gblkAt codeAt_NAT_stubR20 0 2 qTest rfl (by decide) a rfl trivial
  let u := qTest.res.toState a
  have fu : Fr callerClob [] s u := (frR (r := qJ.res) rfl rfl _).trans (frR rfl rfl _)
  have pu : u.pc = if r = 1 then 0x3368#64 else 0x3360#64 := by
    ev [u,a,qTest.res,qJ.res,i.h22]
    clear * - hr; revert r; decide +kernel
  have keep : InputAt u pos r src t p :=
    ⟨i.hp,i.hr,i.lo,i.ht,i.small,i.hs,(fu.1 _ (by decide)).trans i.h8,(fu.1 _ (by decide)).trans i.h20,
      (fu.1 _ (by decide)).trans i.h22,(fu.1 _ (by decide)).trans i.h25,(fu.1 _ (by decide)).trans i.h27,
      (fu.2 _ (by simp)).trans i.posW,
      ⟨(fu.2 _ (by simp)).trans i.l.1,(fu.2 _ (by simp)).trans i.l.2.1,(fu.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(fu.2 _ (by simp)).trans i.h.1,(fu.2 _ (by simp)).trans i.h.2.1,(fu.2 _ (by simp)).trans i.h.2.2⟩⟩
  have u24 : u.getReg .x24 = W j := (fu.1 _ (by decide)).trans x24
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pu
    obtain ⟨v,sv,pv,v1,v10,v11,nl,nh,fv⟩ := queryOne keep pu hj u24
    exact ⟨v,1+2+30,by decide,(sj.trans sa).trans sv,pv,v1,by rw [v10]; rfl,v11,nl,nh,fu.trans fv⟩
  rw [if_neg one] at pu
  have sb := gblkAt codeAt_NAT_stubR20 2 2 qBack rfl (by decide) u pu trivial
  let b := qBack.res.toState u
  have fb : Fr callerClob [] u b := frR rfl rfl _
  have keepb : InputAt b pos r src t p :=
    ⟨keep.hp,keep.hr,keep.lo,keep.ht,keep.small,keep.hs,(fb.1 _ (by decide)).trans keep.h8,(fb.1 _ (by decide)).trans keep.h20,
      (fb.1 _ (by decide)).trans keep.h22,(fb.1 _ (by decide)).trans keep.h25,(fb.1 _ (by decide)).trans keep.h27,
      (fb.2 _ (by simp)).trans keep.posW,
      ⟨(fb.2 _ (by simp)).trans keep.l.1,(fb.2 _ (by simp)).trans keep.l.2.1,(fb.2 _ (by simp)).trans keep.l.2.2⟩,
      ⟨(fb.2 _ (by simp)).trans keep.h.1,(fb.2 _ (by simp)).trans keep.h.2.1,(fb.2 _ (by simp)).trans keep.h.2.2⟩⟩
  have b5 : b.getReg .x5 = W t <<< 6 := by ev [b,qBack.res,keep.h20]
  obtain ⟨v,sv,pv,v1,v10,v11,nl,nh,fv⟩ := queryTail keepb one rfl b5 hj ((fb.1 _ (by decide)).trans u24)
  rw [show roundL r = 3 by simp [roundL,hr,show ¬ r < 2 by have := i.lo; omega],smOwnerAt,if_neg one]
  exact ⟨v,1+2+2+24,by simp [laneK,one],((sj.trans sa).trans sb).trans sv,pv,v1,v10,v11,nl,nh,(fu.trans fb).trans fv⟩

theorem queryRun {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x21e0#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    Run s (ask pos r t p j) (laneK r - 73) 1 fun u a => u.pc = 0x2ab4#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u,k,hk,st,up,u1,h10,h11,l,h,f⟩ := queryArgs i pc hj x24
  refine (Run.steps st le_rfl (K := 20) (B := 1) (P := fun u a => u.pc = 0x2ab4#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u) ?_).mono (by omega) le_rfl fun _ _ h => h
  refine (hashMergePacket codeAt_NAT_hash_merge_m u up KIND_BGS_LEAF r _ _ 0 0 p.1 p.2 h10 h11
    l.1 l.2.1 l.2.2 h.1 h.2.1 h.2.2).conseq le_rfl ?_
  rintro v a c ⟨vp,w0,w1,w2,w3,vr,vm,_,_,_,x12,_,rfl⟩ _
  exact ⟨⟨by rw [vp,u1]; rfl, ⟨w0,w1,w2,w3⟩, x12, (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
    ⟨vr.mono (by decide),vm⟩⟩, by decide, le_rfl⟩

shrincs_block copyExit := symRun {} ((NAT_CODE_maskCopy.drop 11).take 1) 0x2bb8#64 40
shrincs_block copyB := symRun { noAlias := true } (NAT_CODE_maskCopy.take 11) 0x2b8c#64 40

theorem rawFrame {a : BitVec 256} {rs : List (Nat × Nat)} {z : Nat}
    (h : Raw s (W z) a) (hm : MemEqOutside rs s u) (hz : z + 32 ≤ 2^64)
    (hf : ∀ q ∈ rs, z + 32 ≤ q.1 ∨ q.2 ≤ z) : Raw u (W z) a := by
  obtain ⟨a0,a1,a2,a3⟩ := h
  constructor <;> simp only [W, bv_ofNat_add] at * <;>
    rw [mem_nat hm (by omega) (fun q hq => by have := hf q hq; omega)] <;> assumption

theorem copyRun {a : BitVec 256} (pc : s.pc = 0x2b8c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, Steps emuSignImage s 46 64 u ∧ u.pc = 0x2044#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j,temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27,x24,shl_nat,bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x620000 := by unfold temp; omega
  have lo : 0x610000 ≤ temp j := by unfold temp; omega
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
  have up : u.pc = 0x2ad0#64 := rfl
  have u1 : u.getReg .x1 = 0x2bb8#64 := rfl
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

shrincs_block chooseB := symRun {} (tcut 6 1) 0x2ab4#64 40
shrincs_block chainB := symRun {} (tcut 7 2) 0x2ab8#64 40
shrincs_block chainJump := symRun {} (ccut28 26 1) 0x2040#64 40
shrincs_block storeB := symRun {} (ccut28 27 8) 0x2044#64 40

def laneNode (b : Bool) (a : BitVec 256) := if b then mergeNodeOf a else chainNodeOf a

theorem reduceRun {b : Bool} {a : BitVec 256} (pc : s.pc = 0x2ab4#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u k c, k ≤ c ∧ c ≤ 65 ∧ Steps emuSignImage s k c u ∧ u.pc = 0x2044#64 ∧
      NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j,temp j + 32)] s u := by
  have st := tblk 6 1 chooseB rfl (by decide) s pc trivial
  have f : Fr callerClob [(temp j,temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x2b8c#64 else 0x2ab8#64 := by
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

theorem storeRun {nd : Node} (ht : t < 1024) (hj : j < 8)
    (pc : s.pc = 0x2044#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps emuSignImage s 8 8 u ∧ u.pc = (if j+1 < 8 then 0x21e0#64 else 0x2064#64) ∧
      u.getReg .x24 = W (j+1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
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
    (pc : s.pc = 0x21e0#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (ask pos r t p j) (laneK r) 1 fun v a =>
      v.pc = (if j+1 < 8 then 0x21e0#64 else 0x2064#64) ∧ v.getReg .x24 = W (j+1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  rw [← bind_pure (ask pos r t p j)]
  have fee : laneK r - 73 + 73 = laneK r := by unfold laneK; split <;> decide
  rw [← fee]
  refine Run.bind (queryRun i pc hj x24) (K' := 73) (B' := 0) ?_
  rintro u a ⟨pu,au,u12,fu⟩
  obtain ⟨v,k,c,hk,hc,sv,pv,nv,av,fv⟩ := reduceRun pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au
  obtain ⟨w,sw,pw,w24,nw,fw⟩ := storeRun i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (Run.steps (sv.trans sw) (by omega) (Run.ret (P := fun w a =>
    w.pc = (if j+1 < 8 then 0x21e0#64 else 0x2064#64) ∧ w.getReg .x24 = W (j+1) ∧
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
def rawPC (j : Nat) : Word := if j < 8 then 0x21e0#64 else 0x2064#64

theorem inputNext {p : Node × Node} (i : InputAt s pos r src t p) (hj : j < 8)
    (f : Fr rc (laneR t j) s u) : InputAt u pos r src t p := by
  have ht := i.ht
  have hs := i.hs
  refine ⟨i.hp,i.hr,i.lo,ht,i.small,hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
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
    Run s (seqM (ask pos r t p) n j) (n * laneK r) n fun u as =>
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
    rw [seqM, Nat.succ_mul, Nat.add_comm (n*laneK r), Nat.add_comm n 1]
    refine Run.bind (laneRun i pc hj x24 x26) (K' := n*laneK r) (B' := n) ?_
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

shrincs_block prep0 := symRun {} (ycut 0 4) 0x21a0#64 40
shrincs_block put0 := symRun {} (ycut 4 3) 0x21b0#64 40
shrincs_block prep1 := symRun {} (ycut 7 4) 0x21bc#64 40
shrincs_block put1a := symRun {} (ycut 11 3) 0x21cc#64 40
shrincs_block put1b := symRun {} (rcut 0 1) 0x1d54#64 40
shrincs_block put1 := symRun {} (ycut 11 2 ++ rcut 0 1) 0x21cc#64 40
shrincs_block prep2 := symRun {} (rcut 1 4) 0x1d58#64 40
shrincs_block put2 := symRun {} (rcut 5 3) 0x1d68#64 40

abbrev fillPC (j : Nat) := W (if j = 0 then 0x21a0 else if j = 1 then 0x21bc else 0x1d58 + 28*(j-2))
abbrev retPC (j : Nat) := W (if j = 0 then 0x21b0 else if j = 1 then 0x21cc else 0x1d68 + 28*(j-2))

theorem prepRun (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0x610000) :
    ∃ u, Steps emuSignImage s 4 4 u ∧ u.pc = 0x2b3c#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, yblk 0 4 prep0 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep0.res,x27] <;> rfl
  · refine ⟨_, yblk 7 4 prep1 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep1.res,x27] <;> rfl
  · refine ⟨_, rblk 1 4 prep2 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep2.res,x27] <;> rfl

theorem putRun {nd : Node} (ht : t < 1024) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps emuSignImage s (if j = 1 then 4 else 3) (if j = 1 then 4 else 3) u ∧ u.pc = fillPC (j+1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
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
  x27 : s.getReg .x27 = W 0x610000
  raw : ∀ k, 3 ≤ k → k < 8 → Raw s (W (temp k)) (h k)
  nodes : ∀ k < 8, k < j ∨ 3 ≤ k → Nd s (slot t k) (smValue h k)

theorem readable (j : Nat) (hj : j < 8) : Readable (W (temp j)) := by
  simp only [Readable,W,bv_ofNat_add,temp]
  refine ⟨?_,?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)

theorem fillStep {h : Nat → BitVec 256} (ht : t < 1024) (hj : j < 3) (f : Fill e t h j s) :
    ∃ u, Steps emuSignImage s (4 + (87 + (28 + (if j = 1 then 15 else 13) + 26)) + (if j = 1 then 4 else 3)) (4 + (123 + (28 + (if j = 1 then 21 else 19) + 29)) + (if j = 1 then 4 else 3)) u ∧ Fill e t h (j+1) u ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u,su,pu,u1,u10,u11,u12,fu⟩ := prepRun hj f.pc f.x27
  obtain ⟨al,ah,bl,bh,_⟩ := smFst_snd j
  have low : ∀ k < 8, (W (temp k)).toNat < 0x620000 := by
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

theorem fillRun {h : Nat → BitVec 256} (ht : t < 1024) (f : Fill e t h 0 s) :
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

/-! The group head `0x1fe4` jumps to the `SG_row` stub `stubR14`: round 1 is always shared (lanes 3..7 raw,
`x26 = 1`); rounds 2..13 come back to `0x1fe8` with `x6 = r - 2` (PR 898 port). -/
shrincs_block mJ := symRun {} (ccut28 3 1) 0x1fe4#64 40
shrincs_block mTest := symRun {} ((NAT_CODE_stubR14.drop 0).take 2) 0x333c#64 40
shrincs_block mOne := symRun {} ((NAT_CODE_stubR14.drop 2).take 3) 0x3344#64 40
shrincs_block maskB := symRun {} ((NAT_CODE_stubR14.drop 5).take 2) 0x3350#64 40
shrincs_block flagB := symRun {} (gcut 0 2) 0x21d8#64 40
shrincs_block toFill := symRun {} (ccut28 36 1) 0x2068#64 40
shrincs_block skipB := symRun {} (ccut28 35 1) 0x2064#64 40

abbrev gc := Reg.x26 :: rc
def groupR (e : Frame) (t : Nat) := hbR :: (temp 0,temp 8) :: (base t,base (t+1)) :: scratch e

def startK (r : Nat) := if r = 1 then 6 else 23
def groupB (r : Nat) := if r = 1 then 5 else 8
/-- Cycles of one group (head, lanes, fill), at most. -/
def groupK : Nat := 1276

theorem startGroup {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x1fe4#64) :
    ∃ u k, k ≤ startK r ∧ Steps emuSignImage s k k u ∧ u.pc = 0x21e0#64 ∧
      u.getReg .x24 = W (if smMasked r (t%512) then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r (t%512)) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have hr := i.hr
  have lo := i.lo
  have sj := cblk28 3 1 mJ rfl (by decide) s pc trivial
  let a := mJ.res.toState s
  have sa := gblkAt codeAt_NAT_stubR14 0 2 mTest rfl (by decide) a rfl trivial
  let u := mTest.res.toState a
  have fu : Fr gc [] s u := (frR (r := mJ.res) rfl rfl _).trans (frR rfl rfl _)
  have pu : u.pc = if r = 1 then 0x3344#64 else 0x3350#64 := by
    ev [u,a,mTest.res,mJ.res,i.h22]
    clear * - hr; revert r; decide +kernel
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp,i.hr,i.lo,i.ht,i.small,i.hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22,(f.1 _ (by decide)).trans i.h25,(f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1,(f.2 _ (by simp)).trans i.l.2.1,(f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1,(f.2 _ (by simp)).trans i.h.2.1,(f.2 _ (by simp)).trans i.h.2.2⟩⟩
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pu
    have sb := gblkAt codeAt_NAT_stubR14 2 3 mOne rfl (by decide) u pu trivial
    let w := mOne.res.toState u
    have fw : Fr gc [] s w := fu.trans (frR rfl rfl _)
    have mk : smMasked 1 (t%512) = true := by simp [smMasked]
    rw [mk]
    exact ⟨w,1+2+3,by decide,(sj.trans sa).trans sb,rfl,by ev [w,mOne.res]; first | rfl | decide,
      by ev [w,mOne.res]; first | rfl | decide,keep _ fw,fw⟩
  rw [if_neg one] at pu
  have ht := i.small one
  have hlo : 2 ≤ r := by omega
  have sb := gblkAt codeAt_NAT_stubR14 5 2 maskB rfl (by decide) u pu trivial
  have h6 : (maskB.res.toState u).getReg .x6 = BitVec.ofNat 64 (r-2) := by
    change u.getReg .x22 + 18446744073709551614#64 = _
    rw [(fu.1 _ (by decide)).trans i.h22]
    clear * - hr hlo
    revert r; decide +kernel
  obtain ⟨v,n,hn,sv,pv,rv,mv,v5⟩ := maskMid (u := maskB.res.toState u) (r := r)
    (by omega) ht rfl i.h20 h6
  rw [Nat.mod_eq_of_lt ht]
  rw [← show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, one, hlo, hr]] at v5
  have sw := gblk 0 2 flagB rfl (by decide) v pv trivial
  let w := flagB.res.toState v
  have w24 : w.getReg .x24 = W (if smMasked r t then 3 else 0) := by
    ev [w,flagB.res,v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := v5
  have fw : Fr gc [] s w :=
    ((fu.trans (frR (r := maskB.res) rfl rfl _)).trans ⟨rv.mono (by decide),memAll mv⟩).trans (frR rfl rfl _)
  exact ⟨w,1+2+2+n+2,by simp [startK,one]; omega,(((sj.trans sa).trans sb).trans sv).trans sw,rfl,w24,w26,keep _ fw,fw⟩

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

theorem ordinaryEq (pos r t : Nat) (p : Node × Node) (h : ¬ smMasked r (t%512)) :
    ftsGroupM pos r t p = (seqM (ask pos r t p) 8 0 >>= fun a => pure (a.map chainNodeOf)) := by
  rw [ftsGroupM, if_neg h]
  let g := fun j => do
    let x ← ask pos r t p j
    pure (chainNodeOf x)
  have erase : ∀ j, Sparse.Erases (ask pos r t p j) chainNodeOf (g j) := by
    intro j δ k; simp only [g,ask,bind_assoc,pure_bind]
  have eq := Sparse.Erases.seq erase 8 0 (δ := List Node) pure
  rw [bind_pure] at eq
  exact eq

attribute [local irreducible] seqM FtsOwn.Run

theorem groupRun {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x1fe4#64)
    (sp : s.getReg .x2 = e.sp) :
    Run s (ftsGroupM pos r t p) groupK (groupB r) (GroupOut e t s) := by
  obtain ⟨u,k,hk,su,pu,u24,u26,iu,fu⟩ := startGroup i pc
  have ht := i.ht
  have hr := i.hr
  have hk' : k ≤ 23 := by unfold startK at hk; split at hk <;> omega
  refine (Run.steps su le_rfl (K := groupK - 23) (B := groupB r) (P := GroupOut e t s) ?_).mono (by unfold groupK; omega) le_rfl fun _ _ h => h
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  have lk : laneK r ≤ 126 := by unfold laneK; split <;> omega
  by_cases h : smMasked r (t%512)
  · rw [ftsGroupM,if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    have hbatch := batch (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine Run.mono (P := GroupOut e t s) (K := 5*laneK r + 623) (B := 5+0) ?_ (by unfold groupK; omega)
      (by unfold groupB; split <;> omega) (fun _ _ h => h)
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
  · have one : r ≠ 1 := fun e => h (by subst e; simp [smMasked])
    rw [ordinaryEq _ _ _ _ h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    refine Run.mono (P := GroupOut e t s) (K := 8*laneK r + 1) (B := 8+0) ?_ (by unfold groupK; omega)
      (by simp [groupB, one]) (fun _ _ h => h)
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

shrincs_block nextC := symRun {} ((NAT_CODE_groupEnd.drop 0).take 2) 0x2a5c#64 40
shrincs_block nextB := symRun {} (rcut 8 2) 0x1d74#64 40

abbrev loopC := Reg.x20 :: Reg.x25 :: gc
def loopR (e : Frame) := hbR :: (0x610000,0x610100) :: (0xb0000,0xf0000) :: scratch e
def loopPC (n i : Nat) : Word := if i < n then 0x1fe4#64 else 0x2a64#64

theorem nextRun {n : Nat} (hn : n ≤ 1024) (ht : t < n) (pc : s.pc = 0x1d74#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W n) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, Steps emuSignImage s 4 4 u ∧ u.pc = loopPC n (t+1) ∧ u.getReg .x20 = W (t+1) ∧
      u.getReg .x25 = W (base (t+1)) ∧ Fr loopC [] s u := by
  have st := rblk 8 2 nextB rfl (by decide) s pc trivial
  have su := symRun_sound nextC (CodeAt.sub codeAt_NAT_groupEnd 0 2 (by decide)) _ (show (nextB.res.toState s).pc = _ from rfl) trivial
  refine ⟨_,st.trans su,?_,?_,?_,(frR (r := nextB.res) rfl rfl _).trans (frR rfl rfl _)⟩
  · ev [nextC.res,nextB.res,x20,x21,W,bv_ofNat_add,ult_nat (show t+1 < 2^64 by omega) (show n < 2^64 by omega),decide_eq_true_eq,loopPC]
  · ev [nextC.res,nextB.res,x20,W,bv_ofNat_add]
  · ev [nextC.res,nextB.res,x25,W,bv_ofNat_add]; congr 1

structure Loop (n : Nat) (e : Frame) (s : MachineState) (t : Nat) (mg : List (List Node)) (u : MachineState) : Prop where
  pc : u.pc = loopPC n t
  h20 : u.getReg .x20 = W t
  h25 : u.getReg .x25 = W (base t)
  fr : Fr loopC (loopR e) s u
  row : ∀ i < t, ∀ j < 8, Nd u (slot i j) ((mg.getD i []).getD j 0)

theorem subLoop (e : Frame) (ht : t < 1024) : FtsOwn.Sub (groupR e t) (loopR e) := by
  intro a ha
  simp only [groupR,List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact ⟨hbR,by simp [loopR],le_rfl,le_rfl⟩
  · exact ⟨(0x610000,0x610100),by simp [loopR],le_rfl,le_rfl⟩
  · exact ⟨(0xb0000,0xf0000),by simp [loopR],by simp [base],by simp only [base]; omega⟩
  · exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)),le_rfl,le_rfl⟩

/-- Cycles per group in the row loop: the group and the loop step. -/
abbrev loopK : Nat := groupK + 4

theorem loopRun {n : Nat} (hn : n ≤ 1024) (hn0 : 0 < n) (small : r ≠ 1 → n ≤ 512) (loR : 1 ≤ r)
    {tops : List (Node × Node)} (hp : pos < 2^40) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x1fe4#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W n) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0x610000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    Run s (seqM (fun t => ftsGroupM pos r t (tops.getD (t%512) 0)) n 0) (n*loopK) (n*groupB r)
      fun u mg => mg.length = n ∧ Loop n e s n mg u := by
  have lo := e.lo
  refine Run.seq (K := loopK) (B := groupB r) (Loop n e s) ?_ ⟨by rw [loopPC,if_pos hn0]; exact pc,x20,x25,Fr.refl _ _ _,fun _ h => by omega⟩
  intro t mg u ht hmg inv
  have f := inv.fr
  have pair := htp (t%512) (by omega)
  have i : InputAt u pos r src t (tops.getD (t%512) 0) := by
    refine ⟨hp,hr,loR,by omega,fun ne => by have := small ne; omega,hs,(f.1 _ (by decide)).trans x8,inv.h20,(f.1 _ (by decide)).trans x22,inv.h25,
      (f.1 _ (by decide)).trans x27,(f.2 _ ?_).trans posW,
      (nd_iff.mp pair.1).frame f.2 (by omega) ?_,(nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
      simp [loopR,hbR,scratch] <;> omega
  refine Run.andThen (c := 4) (groupRun i (by rw [inv.pc,loopPC,if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_
  rintro v g ⟨pv,fv,gv⟩
  obtain ⟨w,sw,pw,w20,w25,fw⟩ := nextRun hn ht pv ((fv.1 _ (by decide)).trans inv.h20)
    ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
  refine ⟨w,4,le_rfl,sw,pw,w20,w25,(f.trans (fv.weaken (by decide) (subLoop e (by omega)))).trans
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
shrincs_block exitB := symRun {} ((NAT_CODE_groupEnd.drop 2).take 6) 0x2a64#64 40

def passR (s : MachineState) := [hbR,(0xb0000,0xf0000),(0x610000,0x620000),stk s 144]
abbrev passC := Reg.x20 :: callerClob
abbrev enterC := [Reg.x2,Reg.x25,Reg.x27]

structure SavedRegs (e : Frame) (s u : MachineState) : Prop where
  x24 : u.getMem e.sp = s.getReg .x24
  x25 : u.getMem (e.sp+72#64) = s.getReg .x25
  x26 : u.getMem (e.sp+80#64) = s.getReg .x26
  x27 : u.getMem (e.sp+88#64) = s.getReg .x27

theorem enterRun (pc : s.pc = 0x2110#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), Steps emuSignImage s 9 9 u ∧ u.pc = 0x1fe4#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧ u.getReg .x25 = W (base 0) ∧ u.getReg .x27 = W 0x610000 ∧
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

theorem exitRun {n : Nat} {mg : List (List Node)} (hm : mg.length = n) (h : Loop n e u n mg v) (sp : u.getReg .x2 = e.sp)
    (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 144] s u) :
    ∃ w, Steps emuSignImage v 6 6 w ∧ w.pc = 0x2a88#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo
  have sv := symRun_sound exitB (CodeAt.sub codeAt_NAT_groupEnd 2 6 (by decide)) v (by rw [h.pc, loopPC, if_neg (lt_irrefl _)]) (by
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
  refine ⟨_,sv,rfl,⟨?_,?_⟩,?_⟩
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
    have nd := h.row i (hm ▸ hi) j hj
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


/-- Rows of `TopsAt` survive a frame that keeps the `0x8000` bytes at `a`. -/
theorem topsFrame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {tops : List (Node × Node)}
    (h : MemEqOutside rs s t) (ha : a < 2 ^ 32) (hl : tops.length ≤ 512)
    (hd : ∀ n, a ≤ n → n + 16 < a + 0x8000 → ∀ r ∈ rs, n + 24 ≤ r.1 ∨ r.2 ≤ n)
    (g : TopsAt s a tops) : TopsAt t a tops := fun i hi =>
  ⟨nd_iff.mpr ((nd_iff.mp (g i hi).1).frame h (by omega) (hd _ (by omega) (by omega))),
   nd_iff.mpr ((nd_iff.mp (g i hi).2).frame h (by omega) (hd _ (by omega) (by omega)))⟩

section SeedSetup

open SeedD
variable {s u : MachineState} {seed : BitVec 128} {pos i : Nat}

abbrev seedR := [hbR,(0x610000,0x620000)]
abbrev dPtr (i : Nat) := 0x610000 + 32*i
abbrev dHdr (i : Nat) := packHdr0 TAG_PRF 1 14 i 0 0 0
abbrev dPC (i : Nat) : Word := if i < D_CALLS then 0x3200#64 else 0x3214#64

structure DState (s : MachineState) (seed : BitVec 128) (pos i : Nat) : Prop where
  pc : s.pc = dPC i
  x5 : s.getReg .x5 = 0#64
  x10 : s.getReg .x10 = 0x1000#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = W (dPtr i)
  x13 : s.getReg .x13 = 0x6107e0#64
  x14 : s.getReg .x14 = dHdr i
  x15 : s.getReg .x15 = 0x10000#64
  word : s.getMem 0x1008#64 = W pos
  low : s.getMem 0x1010#64 = seed.extractLsb' 0 64
  high : s.getMem 0x1018#64 = seed.extractLsb' 64 64
  pad : s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧
        s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

abbrev dcut (a n : Nat) := (CODE_SG_seed_d.drop a).take n
shrincs_block dPre := symRun { noAlias := true } (dcut 0 18) 0x31b8#64 40
shrincs_block dStore := symRun {} (dcut 18 1) 0x3200#64 40
shrincs_block dBack := symRun {} (dcut 20 3) 0x3208#64 40

theorem dStart (pc : s.pc = NAT_PC_SG_seed_d) (x10 : s.getReg .x10 = W pos) (sk : SkSeedInMem s seed) :
    ∃ t, Steps emuSignImage s 18 18 t ∧ DState t seed pos 0 ∧ Fr allChanges seedR s t := by
  have st := symRun_sound dPre (CodeAt.sub codeAt_NAT_SG_seed_d 0 18 (by decide)) s pc (by
    simp [Result.obligs,dPre.res,Oblig.all,Oblig.holds,Addr.eval,E.eval])
  refine ⟨_,st,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩,FtsVerP.resRegs rfl s,?_⟩
  · exact x10
  · exact sk.1
  · exact sk.2
  · exact ⟨rfl,rfl,rfl,rfl⟩
  intro a ha
  have h := ha hbR (by simp [seedR])
  simp only [hbR] at h
  rw [Result.toState_getMem]
  refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
  simp only [dPre.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro he <;> rw [he] at h <;> simp only [Addr.eval] at h <;> revert h <;> decide

theorem cells_push {xs : List (BitVec 256)} {a : Nat} {b : BitVec 256}
    (h : Cells s a (halves xs)) (ha : a + 32*xs.length = dPtr i)
    (w : Cells s (dPtr i) (halves [b])) :
    Cells s a (halves (xs ++ [b])) := by
  induction xs generalizing a with
  | nil => simp at ha; subst a; exact w
  | cons x xs ih =>
    simp only [halves,List.flatMap_cons,List.cons_append,List.nil_append,Cells] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2 (by simp only [List.length_cons] at ha; omega)⟩

theorem cells_one {a : BitVec 256} (h0 : s.getMem (W (dPtr i)) = a.extractLsb' 0 64)
    (h1 : s.getMem (W (dPtr i) + 8#64) = a.extractLsb' 64 64)
    (h2 : s.getMem (W (dPtr i) + 16#64) = a.extractLsb' 128 64)
    (h3 : s.getMem (W (dPtr i) + 24#64) = a.extractLsb' 192 64) :
    Cells s (dPtr i) (halves [a]) := by
  have add : ptr (dPtr i + 16) + 8#64 = W (dPtr i) + 24#64 := by
    unfold ptr; rw [← bv_ofNat_add,BitVec.add_assoc]; rfl
  change readPair s (ptr (dPtr i)) = _ ∧ readPair s (ptr (dPtr i + 16)) = _ ∧ True
  unfold readPair
  rw [add,show ptr (dPtr i + 16) = W (dPtr i) + 16#64 from (bv_ofNat_add _ 16).symm]
  simp only [show ptr (dPtr i) = W (dPtr i) from rfl, h0,h1,h2,h3,SeedD.limbs,Prod.mk.injEq,and_true]
  repeat' apply And.intro
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.extractLsb',BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; omega

structure DLoop (s : MachineState) (seed : BitVec 128) (pos i : Nat) (xs : List (BitVec 256)) (u : MachineState) : Prop where
  state : DState u seed pos i
  cells : Cells u 0x610000 (halves xs)
  frame : Fr allChanges seedR s u

theorem dTurn {xs : List (BitVec 256)} (hp : pos < 2^40) (hi : i < D_CALLS)
    (len : xs.length = i) (inv : DLoop s seed pos i xs u) :
    Run u (hQuery (wireBgsPrf pos 14 0 i seed)) 5 1
      fun t a => DLoop s seed pos (i+1) (xs ++ [a]) t := by
  have g := inv.state
  have pc := g.pc
  rw [dPC,if_pos hi] at pc
  have st := symRun_sound dStore (CodeAt.sub codeAt_NAT_SG_seed_d 18 1 (by decide)) u pc (by
    simp [Result.obligs,dStore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,g.x10]; decide)
  let v := dStore.res.toState u
  have vp : v.pc = 0x3204#64 := rfl
  have vf : fetch emuSignImage v = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_NAT_SG_seed_d 19 0x00000073#32 rfl v vp).trans decode_ecall
  have vm : ∀ a, a ≠ 0x1000#64 → v.getMem a = u.getMem a := by
    intro a ha
    simp [v,Result.toState_getMem,dStore.res,memEval,Addr.eval,E.eval,g.x10,ha,Ne.symm ha]
  have v0 : v.getMem 0x1000#64 = dHdr i := by
    simp [v,Result.toState_getMem,dStore.res,memEval,Addr.eval,E.eval,g.x10,g.x14]
  have v12 : v.getReg .x12 = W (dPtr i) := g.x12
  have bound : dPtr i + 32 ≤ 0x6107e0 := by unfold D_CALLS at hi; unfold dPtr; omega
  have va := hashArgumentsValid_of v 0x1000#64 _ 1 g.x10 g.x11 v12 le_rfl (by decide) (by decide)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold dPtr; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  have q : hashInput v = wireBgsPrf pos 14 0 i seed := by
    unfold wireBgsPrf wirePrf
    rw [show bgsWord1 pos 0 0 = pos by simp [bgsWord1]; exact hp]
    apply hashInput_eq_mkQuery v 0x1000#64 1 le_rfl _ g.x10 g.x11 (by decide) (by decide)
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact (vm _ (by decide)).trans g.word
    · exact (vm _ (by decide)).trans g.low
    · exact (vm _ (by decide)).trans g.high
    · exact (vm _ (by decide)).trans g.pad.1
    · exact (vm _ (by decide)).trans g.pad.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.2
  have run : Run v (hQuery (wireBgsPrf pos 14 0 i seed)) 1 1 (fun t a => t = writeHash v a) := by
    refine (SimRun.of_hash vf g.x5 va q).conseq le_rfl ?_
    rintro z a c ⟨eq,rfl⟩ _
    exact ⟨eq,by change ORACLE_QUERY_RISCV_CYCLES * 1 ≤ ORACLE_QUERY_RISCV_CYCLES * 1 + 1; omega,le_rfl⟩
  refine Run.steps st le_rfl (K := 4) (Run.andThen (c := 3) run ?_)
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = 0x3208#64 := by rw [show z = _ from rfl,writeHash_pc,vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r => (writeHash_getReg v a r).trans (FtsVerP.resRegs (r := dStore.res) (clob := []) rfl u r (by simp))
  have back := symRun_sound dBack (CodeAt.sub codeAt_NAT_SG_seed_d 20 3 (by decide)) z zp trivial
  let t := dBack.res.toState z
  have tm : ∀ x, t.getMem x = z.getMem x := FtsVerP.resMem rfl _
  have mem : ∀ x : Word, x ≠ 0x1000#64 → (x.toNat < dPtr i ∨ dPtr i + 32 ≤ x.toNat) →
      t.getMem x = u.getMem x := by
    intro x hx hn
    rw [tm,← vm x hx]
    apply writeHash_getMem_ne
    all_goals rw [v12]; intro eq; rw [eq] at hn
    all_goals simp only [W,bv_ofNat_add,bv_ofNat_toNat_of_lt (show dPtr i < 2^64 by omega)] at hn
    all_goals try rw [bv_ofNat_toNat_of_lt (by omega)] at hn
    all_goals omega
  have buf : ∀ x : Word, 0x1008 ≤ x.toNat → x.toNat < 0x1040 → t.getMem x = u.getMem x :=
    fun x hx hx' => mem x (by intro eq; subst x; revert hx; decide) (by unfold dPtr; omega)
  refine ⟨t,3,le_rfl,back,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · ev [t,dBack.res,rz,g.x12,g.x13,W,bv_ofNat_add,dPC,dPtr,D_CALLS]
    clear * - hi; revert i; decide +kernel
  · exact (rz _).trans g.x5
  · exact (rz _).trans g.x10
  · exact (rz _).trans g.x11
  · ev [t,dBack.res,rz,g.x12,W,bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); unfold dPtr; omega
  · exact (rz _).trans g.x13
  · ev [t,dBack.res,rz,g.x14,g.x15]
    clear * - hi; revert i; decide +kernel
  · exact (rz _).trans g.x15
  · exact (buf _ (by decide) (by decide)).trans g.word
  · exact (buf _ (by decide) (by decide)).trans g.low
  · exact (buf _ (by decide) (by decide)).trans g.high
  · exact ⟨(buf _ (by decide) (by decide)).trans g.pad.1,(buf _ (by decide) (by decide)).trans g.pad.2.1,
      (buf _ (by decide) (by decide)).trans g.pad.2.2.1,(buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩
  · refine cells_push (i := i) (inv.cells.frame ?_ ?_) (by rw [len]) ?_
    · rw [halves_length,len]; unfold D_CALLS at hi; omega
    · intro x l h
      rw [halves_length,len] at h
      exact mem x (by intro eq; subst x; revert l; decide) (by unfold dPtr; omega)
    · have h := writeHash_getMem_words v a
      rw [v12] at h
      exact cells_one ((tm _).trans h.1) ((tm _).trans h.2.1) ((tm _).trans h.2.2.1) ((tm _).trans h.2.2.2)
  · intro r hr
    exact (FtsVerP.resRegs (r := dBack.res) (clob := allChanges) rfl z r hr).trans
      ((rz _).trans (inv.frame.1 r hr))
  · intro x hx
    have h := hx hbR (by simp [seedR])
    have h' := hx (0x610000,0x620000) (by simp [seedR])
    simp only [hbR] at h
    exact (mem x (by intro eq; subst x; revert h; decide) (by unfold dPtr at *; omega)).trans (inv.frame.2 x hx)

theorem dNodes {ns : List Node} {a : Nat} (h : Nodes s a ns) (hi : i < ns.length) :
    W2At s (W (a + 16*i)) (ns.getD i 0).toNat ∧ (ns.getD i 0).toNat < 2^128 := by
  induction ns generalizing i a with
  | nil => simp at hi
  | cons n ns ih =>
    rw [Nodes] at h
    cases i with
    | zero =>
      rw [List.getD_cons_zero,← h.1,Nat.mul_zero,Nat.add_zero,seedNode,BitVec.toNat_setWidth,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (val_lt _),Nat.mod_eq_of_lt (by have := val_lt (readPair s (ptr a)); omega)]
      refine ⟨⟨?_,?_⟩,val_lt _⟩
      all_goals apply BitVec.eq_of_toNat_eq
      all_goals simp only [BitVec.toNat_ofNat,SeedD.val,readPair,ptr,W]; omega
    | succ i =>
      rw [List.getD_cons_succ,show a+16*(i+1) = a+16+16*i by omega]
      exact ih h.2 (by simp at hi; omega)

theorem rowLen (n : Nat) (ds : List Nat) : (seedRow n ds).length = n := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [seedRow,List.length_cons,ih]

theorem seedRun (hp : pos < 2^40) (pc : s.pc = NAT_PC_SG_seed_d) (x10 : s.getReg .x10 = W pos)
    (sk : SkSeedInMem s seed) (ra : s.getReg .x1 = 0x3338#64) :
    Run s (ftsSeedsM seed pos) 6500000 D_CALLS fun t seeds =>
      t.pc = 0x3338#64 ∧ SeedsAt t seeds ∧ Fr allChanges seedR s t := by
  obtain ⟨u,st,g,f⟩ := dStart pc x10 sk
  have lp := Run.seq (n := D_CALLS) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (K := 5) (B := 1) (DLoop s seed pos) (fun _ _ _ h l inv => dTurn hp h l inv) ⟨g,trivial,f⟩
  let post := fun (t : MachineState) (seeds : List Node) =>
      t.pc = 0x3338#64 ∧ SeedsAt t seeds ∧ Fr allChanges seedR s t
  unfold ftsSeedsM
  refine Run.mono (P := post) (K := 18 + (D_CALLS*5 + 6420000)) (B := D_CALLS*1+0)
    (Run.steps st le_rfl (K := D_CALLS*5 + 6420000) (Run.bind lp (K' := 6420000) (B' := 0) ?_))
    (by decide) (by decide) (fun _ _ h => h)
  rintro v xs ⟨hl,inv⟩
  obtain ⟨t,k,run',hk,tp,tr,tn,tm⟩ := SeedD.finish (image := emuSignImage) (pb := NAT_PC_SG_seed_d) inv.state.pc inv.state.x13 hl inv.cells
  have run := run'.toSteps
  refine (Run.steps run le_rfl (Run.ret (P := post) (a := seedRow 2048 (seedDiffs xs))
    ⟨?_,?_,inv.frame.trans ⟨tr,?_⟩⟩)).mono (by omega) le_rfl fun _ _ h => h
  · rw [tp,inv.frame.1 .x1 (by decide),ra]; rfl
  · intro j hj
    exact dNodes tn (by rw [rowLen]; exact hj)
  · intro x hx
    have := hx (0x610000,0x620000) (by simp [seedR])
    exact tm x (by omega) (by omega)

end SeedSetup

/-! ### The row pass with the `SG_row` entry stub (`stubR0`)

`0x2100: addi x20,x0,0; j stubR0`. Round 0: guest `x9 := 0xc0000`, guest `x23 := 8` (VM bank slots 26 and 6),
then `pass_ret`. Round 14: `SG_seed_d` (leaf seeds at `0x611000`), then `pass_ret`. Round 1: `x21 := 2 x21`
(`smGroups U 1` octets), then the loop. Rounds 2..13: the loop, as before. -/
shrincs_block dA := symRun {} (ccut28 74 2) 0x2100#64 40
shrincs_block dZ := symRun {} ((NAT_CODE_stubR0.drop 0).take 1) 0x32f4#64 40
shrincs_block dF := symRun {} ((NAT_CODE_stubR0.drop 1).take 2) 0x32f8#64 40
shrincs_block dO := symRun {} ((NAT_CODE_stubR0.drop 3).take 2) 0x3300#64 40
shrincs_block dOne := symRun {} ((NAT_CODE_stubR0.drop 5).take 2) 0x3308#64 40
shrincs_block dP := symRun {} ((NAT_CODE_stubR0.drop 7).take 2) 0x3310#64 40
shrincs_block dQ := symRun {} (ccut28 76 2) 0x2108#64 40
shrincs_block dZero := symRun {} ((NAT_CODE_stubR0.drop 9).take 5) 0x3318#64 40
shrincs_block dSeed := symRun {} ((NAT_CODE_stubR0.drop 14).take 3) 0x332c#64 40
shrincs_block dRet := symRun {} ((NAT_CODE_stubR0.drop 17).take 1) 0x3338#64 40

/-- The two guest registers that round 0 sets in the VM bank (`SG_VM_REGS + 8 * sgSlot`): x23 (slot 6), x9 (slot 26). -/
def bankR : List (Nat × Nat) := [(0xfd9030,0xfd9038),(0xfd90d0,0xfd90d8)]

def rowK (r : Nat) : Nat :=
  if r = 14 then SG_D else if r = 1 then 1311000 else if 2 ≤ r ∧ r < 14 then 656000 else 32
def rowB (r : Nat) : Nat :=
  if r = 14 then D_CALLS else if r = 1 then 5120 else if 2 ≤ r ∧ r < 14 then 4096 else 0
def prepareM (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
  let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
  pure (seeds,mg)

/-- What the pass leaves: back at `pass_ret`, our callee-saved registers except `x20`/`x21`, the row (`RowAt`), the
leaf seeds of round 14 and the round-0 guest registers. -/
def RowOut (s : MachineState) (U r : Nat) (u : MachineState) (p : List Node × List (List Node)) : Prop :=
  u.pc = 0x2a88#64 ∧ Fr (.x21 :: passC) (passR s ++ bankR) s u ∧
  (r = 0 → u.getMem 0xfd90d0#64 = 0xc0000#64 ∧ u.getMem 0xfd9030#64 = 8#64) ∧
  (r = 14 → SeedsAt u p.1) ∧ p.2.length = smGroups U r ∧ RowAt u r p.2

theorem counts {r : Nat} (p : HTPos) (lo : 1 ≤ r) (hr : r < 14) :
    smGroups p.U r ≤ 1024 ∧ 0 < smGroups p.U r ∧ (r ≠ 1 → smGroups p.U r ≤ 512) ∧
    9 + (smGroups p.U r * loopK + 6) + 30 ≤ rowK r ∧ smGroups p.U r * groupB r ≤ rowB r := by
  have hp : 0 < p.U := Nat.two_pow_pos _
  by_cases he : r = 1
  · subst r
    have hn : nOwners p.U 1 ≤ 512 := by simp [nOwners]
    have hn0 : 0 < nOwners p.U 1 := by simp [nOwners]; omega
    simp only [smGroups,groupB,rowK,rowB,loopK,groupK,if_true,if_false,show ¬ 1 = 14 by decide]
    omega
  · have mid : 2 ≤ r ∧ r < 14 := by omega
    simp [smGroups,groupB,rowK,rowB,loopK,groupK,he,mid,show r ≠ 14 by omega]

theorem rowPass {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {tops : List (Node × Node)}
    (hr : r < 15) (hs : src = 0xa0000 ∨ src = 0xa8000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops)
    (pc : s.pc = 0x2100#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (x8 : s.getReg .x8 = W src) (x9 : s.getReg .x9 = 0xfd9000#64)
    (x21 : s.getReg .x21 = W (nOwners gd.pos.U r))
    (x22 : s.getReg .x22 = W r) (posW : s.getMem 0x10e0#64 = W gd.pos.nat) (sk : SkSeedInMem s seed) :
    Run s (prepareM seed gd r tops) (rowK r) (rowB r) (RowOut s gd.pos.U r) := by
  have hp : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
    have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have sA := cblk28 74 2 dA rfl (by decide) s pc trivial
  let a := dA.res.toState s
  have sZ := gblkAt codeAt_NAT_stubR0 0 1 dZ rfl (by decide) a rfl trivial
  let b := dZ.res.toState a
  have fb : Fr passC [] s b := (frR (r := dA.res) rfl rfl _).trans (frR rfl rfl _)
  have pb : b.pc = if r = 0 then 0x3318#64 else 0x32f8#64 := by
    ev [b,a,dZ.res,dA.res,x22]; clear * - hr; revert r; decide +kernel
  have sub0 : ∀ rs : List (Nat × Nat), FtsOwn.Sub [] rs := fun _ q h => by simp at h
  by_cases zero : r = 0
  · subst r
    rw [if_pos rfl] at pb
    have sw := gblkAt codeAt_NAT_stubR0 9 5 dZero rfl (by decide) b pb (by
      ev [dZero.res,b,a,dZ.res,dA.res,x9]; decide)
    let w := dZero.res.toState b
    have wm : ∀ x : Word, (x.toNat < 0xfd9030 ∨ 0xfd9038 ≤ x.toNat) → (x.toNat < 0xfd90d0 ∨ 0xfd90d8 ≤ x.toNat) →
        w.getMem x = b.getMem x := by
      intro x h1 h2
      simp only [w,Result.toState_getMem,dZero.res,memEval,Addr.eval,E.eval,BinOp.eval,b,a,dZ.res,dA.res,
        Result.toState_getReg,RegFile.get,x9]
      rw [if_neg (by intro e; subst e; revert h1; decide), if_neg (by intro e; subst e; revert h2; decide)]
    simp only [prepareM,if_neg (show ¬ 0 = 14 by decide),pure_bind,ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl,seqM]
    refine (Run.steps (sA.trans sZ |>.trans sw) le_rfl (K := 0) (Run.ret ?_)).mono (by decide) le_rfl (fun _ _ h => h)
    refine ⟨rfl,⟨?_,?_⟩,fun _ => ⟨?_,?_⟩,fun h => by omega,rfl,fun l => by omega⟩
    · intro x hx
      exact (FtsVerP.resRegs (r := dZero.res) (clob := .x21 :: passC) rfl b x hx).trans (fb.1 x (fun h => hx (List.mem_cons_of_mem _ h)))
    · intro x hx
      have h1 := hx (0xfd9030,0xfd9038) (by simp [bankR])
      have h2 := hx (0xfd90d0,0xfd90d8) (by simp [bankR])
      exact (wm x h1 h2).trans (fb.2 x (by simp))
    · simp [w,Result.toState_getMem,dZero.res,memEval,Addr.eval,E.eval,BinOp.eval,b,a,dZ.res,dA.res,
        Result.toState_getReg,RegFile.get,x9]
    · simp [w,Result.toState_getMem,dZero.res,memEval,Addr.eval,E.eval,BinOp.eval,b,a,dZ.res,dA.res,
        Result.toState_getReg,RegFile.get,x9]
  rw [if_neg zero] at pb
  have sF := gblkAt codeAt_NAT_stubR0 1 2 dF rfl (by decide) b pb trivial
  let c := dF.res.toState b
  have fc : Fr passC [] s c := fb.trans (frR rfl rfl _)
  have pc' : c.pc = if r = 14 then 0x332c#64 else 0x3300#64 := by
    ev [c,b,a,dF.res,dZ.res,dA.res,x22]; clear * - hr; revert r; decide +kernel
  by_cases last : r = 14
  · subst r
    rw [if_pos rfl] at pc'
    have sS := gblkAt codeAt_NAT_stubR0 14 3 dSeed rfl (by decide) c pc' (by ev [dSeed.res] <;> decide)
    let w := dSeed.res.toState c
    have fw : Fr passC [] s w := fc.trans (frR rfl rfl _)
    have w10 : w.getReg .x10 = W gd.pos.nat := by
      ev [w,dSeed.res,Result.toState_getMem]; exact (fc.2 _ (by simp)).trans posW
    have wsk : SkSeedInMem w seed := ⟨(fw.2 _ (by simp)).trans sk.1,(fw.2 _ (by simp)).trans sk.2⟩
    have run := seedRun hp (s := w) rfl w10 wsk rfl
    simp only [prepareM,if_pos rfl,ftsMergeRowM,show smGroups gd.pos.U 14 = 0 from rfl,seqM,pure_bind]
    refine Run.mono (K := 2+1+2+3+(6500000+1)) (B := D_CALLS+0)
      (Run.steps (((sA.trans sZ).trans sF).trans sS) le_rfl (K := 6500000+1) (Run.bind run (K' := 1) (B' := 0) ?_))
      (by unfold rowK SG_D; simp) (by simp [rowB]) (fun _ _ h => h)
    rintro z seeds ⟨pz,sz,fz⟩
    have st := gblkAt codeAt_NAT_stubR0 17 1 dRet rfl (by decide) z pz trivial
    refine Run.steps st le_rfl (K := 0) (Run.ret ⟨rfl,?_,fun h => by omega,fun _ => sz,rfl,fun _ h => by omega⟩)
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · have nx : x ∉ SeedD.allChanges := fun h => hx (by
        simp only [SeedD.allChanges,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      exact (FtsVerP.resRegs (r := dRet.res) (clob := .x21 :: passC) rfl z x hx).trans
        ((fz.1 x nx).trans (fw.1 x (fun h => hx (List.mem_cons_of_mem _ h))))
    · refine (FtsVerP.resMem (r := dRet.res) rfl z x).trans ?_
      exact (fz.2 x fun q hq => by
        simp only [seedR,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl
        · exact hx _ (by simp [passR])
        · exact hx _ (by simp [passR])).trans (fw.2 x (by simp))
  rw [if_neg last] at pc'
  have sO := gblkAt codeAt_NAT_stubR0 3 2 dO rfl (by decide) c pc' trivial
  let d := dO.res.toState c
  have fd : Fr passC [] s d := fc.trans (frR rfl rfl _)
  have pd : d.pc = if r = 1 then 0x3308#64 else 0x3310#64 := by
    ev [d,c,b,a,dO.res,dF.res,dZ.res,dA.res,x22]; clear * - hr; revert r; decide +kernel
  have low : 1 ≤ r := by omega
  have mid : r < 14 := by omega
  obtain ⟨hl,tp⟩ := htp.resolve_left last
  rw [nOwners,if_neg (by omega),if_neg (by omega)] at hl
  obtain ⟨hn,hn0,small,fee,blocks⟩ := counts gd.pos low mid
  have d20 : d.getReg .x20 = 0#64 := by ev [d,c,b,a,dO.res,dF.res,dZ.res,dA.res]
  -- reach the loop entry 0x2110 with x21 = smGroups
  have reach : ∃ w m, m ≤ 4 ∧ Steps emuSignImage d m m w ∧ w.pc = 0x2110#64 ∧
      w.getReg .x21 = W (smGroups gd.pos.U r) ∧ Fr [.x5,.x21] [] d w := by
    by_cases one : r = 1
    · subst r
      rw [if_pos rfl] at pd
      have s1 := gblkAt codeAt_NAT_stubR0 5 2 dOne rfl (by decide) d pd trivial
      refine ⟨_,2,by decide,s1,rfl,?_,frR rfl rfl _⟩
      have e21 : d.getReg .x21 = W (nOwners gd.pos.U 1) := (fd.1 _ (by decide)).trans x21
      have hn' : nOwners gd.pos.U 1 ≤ 512 := by simp [nOwners]
      have hs : smGroups gd.pos.U 1 = nOwners gd.pos.U 1 * 2 := by unfold smGroups; simp; omega
      ev [dOne.res,e21,shl_nat]; rw [hs]
    · rw [if_neg one] at pd
      have s1 := gblkAt codeAt_NAT_stubR0 7 2 dP rfl (by decide) d pd trivial
      have s2 := cblk28 76 2 dQ rfl (by decide) (dP.res.toState d) rfl trivial
      have e22 : d.getReg .x22 = W r := (fd.1 _ (by decide)).trans x22
      refine ⟨_,4,by decide,s1.trans s2,?_,?_,(frR (r := dP.res) rfl rfl _).trans (frR rfl rfl _)⟩
      · ev [dQ.res,dP.res,e22]; clear * - hr one low mid; revert r; decide +kernel
      · ev [dQ.res,dP.res]
        refine ((fd.1 _ (by decide)).trans x21).trans ?_
        simp [smGroups,nOwners,one,show 2 ≤ r ∧ r < 14 by omega,show r ≠ 0 by omega]
  obtain ⟨w,m,hm,sw,pw,w21,fw⟩ := reach
  have f : Fr (.x21 :: passC) [] s w :=
    (fd.weaken (fun x h => List.mem_cons_of_mem _ h) (FtsOwn.Sub.refl _)).trans
      (fw.weaken (by simp [passC,callerClob]) (sub0 _))
  have w2 := f.1 .x2 (by decide)
  have w20 : w.getReg .x20 = 0#64 := (fw.1 _ (by decide)).trans d20
  have ws : StackMS w 144 := by unfold StackMS; rw [w2]; exact sp
  obtain ⟨e,u,su,pu,u2,he,u25,u27,svd,fu⟩ := enterRun pw ws (by rw [w2]; exact hi)
  have eq : passR w = passR s := by unfold passR stk; rw [w2]
  have lo := ws.2.1
  have mem : MemEqOutside [stk w 144] s u := fun x hx => (fu.2 x hx).trans (f.2 x (by simp))
  have tu := topsFrame mem (by omega) hl.le (fun a l h => by simp [stk]; omega) tp
  have lp := loopRun (e := e) hn hn0 small low hp mid hs hl tu pu u2
    ((fu.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x8))
    ((fu.1 _ (by decide)).trans w20)
    ((fu.1 _ (by decide)).trans w21) ((fu.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x22))
    u25 u27 ((mem _ (by simp [stk]; omega)).trans posW)
  simp only [prepareM,if_neg last,pure_bind,ftsMergeRowM]
  refine Run.mono (K := 2+1+2+2+m+9+(smGroups gd.pos.U r * loopK + 6)) (B := smGroups gd.pos.U r * groupB r + 0)
    (Run.steps (((((sA.trans sZ).trans sF).trans sO).trans sw).trans su) le_rfl (K := smGroups gd.pos.U r * loopK + 6)
      (Run.bind lp (K' := 6) (B' := 0) ?_)) (by omega) (by omega) (fun _ _ h => h)
  rintro z mg ⟨len,inv⟩
  obtain ⟨y,sy,py,fy,ry⟩ := exitRun (r := r) len inv u2 he svd fu
  refine Run.steps sy le_rfl (K := 0) (Run.ret ⟨py,⟨fun x hx => ?_,fun x hx => ?_⟩,fun h => by omega,
    fun h => by omega,len,ry⟩)
  · exact (fy.1 x (by intro h; exact hx (List.mem_cons_of_mem _ h))).trans (f.1 x hx)
  · exact (fy.2 x (by rw [eq]; intro q hq; exact hx q (List.mem_append_left _ hq))).trans (f.2 x (by simp))

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgMerge
