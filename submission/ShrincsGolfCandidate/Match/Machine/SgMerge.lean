-- Modified 2026-12-15 (second follow-up entry): the row loop of the seed routine is proved as interpreted guest code; step bounds raised accordingly.
import ShrincsGolfCandidate.Match.Machine.TreeLeafField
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

shrincs_block save1 := symRun {} (scut 58 4) 0x4240#64 40
shrincs_block save2 := symRun {} (scut 62 7) 0x4250#64 40

theorem synRun {pa pb : Word} (lowA : pa.toNat < 0x620000) (lowB : pb.toNat < 0x620000)
    (okA : Readable pa) (okB : Readable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x4240#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = pa) (h11 : s.getReg .x11 = pb)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s pa a) (mb : Raw s pb b) :
    ∃ t, Steps signImage s 137 182 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblk 58 4 save1 rfl (by decide) s pc (by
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
  have up : u.pc = 0x41b0#64 := rfl
  have u1 : u.getReg .x1 = 0x4250#64 := rfl
  have u10 : u.getReg .x10 = pa := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 okA ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblk 62 7 save2 rfl (by decide) v (vp.trans rfl) (by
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
  have wp : w.pc = 0x41b0#64 := rfl
  have w1 : w.getReg .x1 = 0x426c#64 := rfl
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
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRun wp w10 okB (keepOut sw lowB mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i,l,m,h,q,r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, st4, tp, tr, tm, tn⟩ := accumRun hj (xp.trans rfl) x2 xs xx xy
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

structure RowImage : Prop where
  code : CodeAt signImage 0x4b1c#64 CODE_SG_row
  at134 : CodeAt signImage 0x4370#64 [0x7ac0006f#32]
  at144 : CodeAt signImage 0x4398#64 [0x00610db7#32]
  at145 : CodeAt signImage 0x439c#64 [0x7b80006f#32]
  at152 : CodeAt signImage 0x43b8#64 [0x7b40006f#32]
  at228 : CodeAt signImage 0x44e8#64 [0x6f80006f#32]

/-- The signer image supplies the entry, scratch address, octet and exit patches. -/
theorem rowImage : RowImage :=
  ⟨codeAt_SG_row, CodeAt.sub codeAt_SG_sm 134 1 (by decide),
    CodeAt.sub codeAt_SG_sm 144 1 (by decide), CodeAt.sub codeAt_SG_sm 145 1 (by decide),
    CodeAt.sub codeAt_SG_sm 152 1 (by decide), CodeAt.sub codeAt_SG_sm 228 1 (by decide)⟩

abbrev cutRow (off n : Nat) := (CODE_SG_row.drop off).take n

theorem rblk (img : RowImage) (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (cutRow off n) pc fuel = some r) (hp : pc = 0x4b1c#64 + W (4 * off))
    (hl : off + n ≤ CODE_SG_row.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub img.code off n hl) s hpc ho

shrincs_block qJ := symRun {} [0x7b40006f#32] 0x43b8#64 40
shrincs_block qTest := symRun {} (cutRow 20 3) 0x4b6c#64 40
shrincs_block queryB := symRun {} (scut 153 20) 0x43bc#64 40
shrincs_block queryOne := symRun {} (cutRow 23 26) 0x4b78#64 40
shrincs_block qCall := symRun {} (scut 172 1) 0x4408#64 40

def laneK (r : Nat) := if r = 1 then 126 else 119

theorem queryArgs (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u k, k + 95 ≤ laneK r ∧ Steps signImage s k k u ∧ u.pc = SG_PC_hash_merge_m ∧ u.getReg .x1 = 0x440c#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t%2^roundL r) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwnerAt r t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht
  have hs := i.hs
  have hr := i.hr
  have st := symRun_sound qJ img.at152 s pc (by trivial)
  have su := rblk img 20 3 qTest rfl (by decide) _ (show (qJ.res.toState s).pc = _ from rfl) trivial
  let u := qTest.res.toState (qJ.res.toState s)
  have fu : Fr callerClob [] s u := (frR (r := qJ.res) rfl rfl _).trans (frR rfl rfl _)
  have pu : u.pc = if r = 1 then 0x4b78#64 else 0x43bc#64 := by
    ev [u,qTest.res,qJ.res,i.h22]
    clear * - hr; revert r; decide +kernel
  have h8 : u.getReg .x8 = W src := i.h8
  have h20 : u.getReg .x20 = W t := i.h20
  have h22 : u.getReg .x22 = W r := i.h22
  have h24 : u.getReg .x24 = W j := x24
  have h5 : u.getReg .x5 = W t <<< 6 := by ev [u,qTest.res,qJ.res,i.h20]
  have hpos : u.getMem 0x10e0#64 = W pos := i.posW
  have l : Nd u (src + 64*(t%512)) p.1 := ⟨i.l.1,i.l.2.1,i.l.2.2⟩
  have h : Nd u (src + 64*(t%512) + 32) p.2 := ⟨i.h.1,i.h.2.1,i.h.2.2⟩
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pu
    have m : W t &&& 511#64 = W (t%512) := by
      have hh := bv_and_mask_eq (W t) 9 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh
    have sv := rblk img 23 26 queryOne rfl (by decide) u pu (by
      ev [queryOne.res,h8,h20,m,W,shl_nat,bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | decide | exact av8 (by omega) (by omega))
    have sw := sblk 172 1 qCall rfl (by decide) (queryOne.res.toState u) rfl trivial
    refine ⟨_,31,by decide,((st.trans su).trans sv).trans sw,rfl,rfl,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,
      (fu.trans (frR (r := queryOne.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    · have lf : W t &&& 15#64 = W (t%16) := by
        have hh := bv_and_mask_eq (W t) 4 (by decide)
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hh
      ev [qCall.res,queryOne.res,h20,h22,lf]
      exact hdr0 (k := 4) (r := 1) (j := t%16) (by decide) (by omega) (by omega)
    · have ow : ((W (t%512) >>> 4) + (W j <<< 5)) + ((W t >>> 9) <<< 8) = W (smOwnerAt 1 t j) := by
        rw [shr_nat 4 (by omega),shr_nat 9 (by omega),shl_nat,shl_nat,bv_ofNat_add,bv_ofNat_add]
        simp only [smOwnerAt,if_true,W]; apply congrArg (BitVec.ofNat 64); omega
      ev [qCall.res,queryOne.res,h20,h24,m,ow]
      change u.getMem 0x10e0#64 ||| W (smOwnerAt 1 t j) <<< 48 = _
      rw [hpos]
      exact FtsVerP.word1 _ _ i.hp (by simp only [smOwnerAt,if_true]; omega)
    all_goals ev [qCall.res,queryOne.res,h8,h20,m,W,shl_nat,bv_ofNat_add]
    exact l.w0 (by omega)
    exact l.w1 (by omega)
    exact l.w2 (by omega)
    exact h.w0 (by omega)
    exact h.w1 (by omega)
    exact h.w2 (by omega)
  rw [if_neg one] at pu
  have small := i.small one
  rw [Nat.mod_eq_of_lt small] at l h
  have sv := sblk 153 20 queryB rfl (by decide) u pu (by
    ev [queryB.res,h8,h5,W,shl_nat,bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | decide | exact av8 (by omega) (by omega))
  rw [show roundL r = 3 by simp [roundL,hr,show ¬ r < 2 by have := i.lo; omega],smOwnerAt,if_neg one]
  refine ⟨_,24,by simp [laneK,one],(st.trans su).trans sv,rfl,rfl,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,fu.trans (frR rfl rfl _)⟩
  · have m : W t &&& 7#64 = W (t%8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4*256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [queryB.res, h20, h22, m, d]
    exact hdr0 (k := 4) (j := t%8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; apply congrArg (BitVec.ofNat 64); omega
    ev [queryB.res, h24, h20, ow]
    change u.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [hpos]
    exact FtsVerP.word1 _ _ i.hp (by unfold smOwner; omega)
  all_goals ev [queryB.res, h8, h5, W, shl_nat, bv_ofNat_add]
  exact l.w0 (by omega)
  exact l.w1 (by omega)
  exact l.w2 (by omega)
  exact h.w0 (by omega)
  exact h.w1 (by omega)
  exact h.w2 (by omega)

theorem queryRun (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    Run s (ask pos r t p j) (laneK r - 75) 1 fun u a => u.pc = 0x440c#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u,k,hk,st,up,u1,h10,h11,l,h,f⟩ := queryArgs img i pc hj x24
  refine (Run.steps st le_rfl (K := 20) (B := 1) (P := fun u a => u.pc = 0x440c#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u) ?_).mono (by omega) le_rfl fun _ _ h => h
  refine (hashMergePacket codeAt_SG_hash_merge_m u up KIND_BGS_LEAF r _ _ 0 0 p.1 p.2 h10 h11
    l.1 l.2.1 l.2.2 h.1 h.2.1 h.2.2).conseq le_rfl ?_
  rintro v a c ⟨vp,w0,w1,w2,w3,vr,vm,_,_,_,x12,_,rfl⟩ _
  exact ⟨⟨by rw [vp,u1]; rfl, ⟨w0,w1,w2,w3⟩, x12, (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
    ⟨vr.mono (by decide),vm⟩⟩, by decide, le_rfl⟩

shrincs_block copyB := symRun { noAlias := true } (scut 177 12) 0x441c#64 40

theorem rawFrame {a : BitVec 256} {rs : List (Nat × Nat)} {z : Nat}
    (h : Raw s (W z) a) (hm : MemEqOutside rs s u) (hz : z + 32 ≤ 2^64)
    (hf : ∀ q ∈ rs, z + 32 ≤ q.1 ∨ q.2 ≤ z) : Raw u (W z) a := by
  obtain ⟨a0,a1,a2,a3⟩ := h
  constructor <;> simp only [W, bv_ofNat_add] at * <;>
    rw [mem_nat hm (by omega) (fun q hq => by have := hf q hq; omega)] <;> assumption

theorem copyRun {a : BitVec 256} (pc : s.pc = 0x441c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, Steps signImage s 48 66 u ∧ u.pc = 0x444c#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j,temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27,x24,shl_nat,bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x620000 := by unfold temp; omega
  have lo : 0x610000 ≤ temp j := by unfold temp; omega
  have al : temp j % 8 = 0 := by unfold temp; omega
  have st := sblk 177 12 copyB rfl (by decide) s pc (by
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
  have ua : Raw u ADDR_HOUT a := ⟨(um _ (by simp [ADDR_HOUT]; omega)).trans h.w0,
    (um _ (by simp [ADDR_HOUT]; omega)).trans h.w1, (um _ (by simp [ADDR_HOUT]; omega)).trans h.w2,
    (um _ (by simp [ADDR_HOUT]; omega)).trans h.w3⟩
  have saved : Raw u (W (temp j)) a := by
    constructor <;> simp [hu,Result.toState_getMem,copyB.res,memEval,Addr.eval,E.eval,BinOp.eval,
      x12,ad,h.w0,h.w1,h.w2,h.w3,BitVec.add_right_inj]
  have up : u.pc = 0x41b0#64 := rfl
  have u1 : u.getReg .x1 = 0x444c#64 := rfl
  have u10 : u.getReg .x10 = ADDR_HOUT := by ev [hu,copyB.res,x12,BitVec.add_zero]
  clear_value u
  obtain ⟨v,sv,pv,rv,mv,hx,_⟩ := redRun up u10 (by unfold Readable; decide) ua
  exact ⟨_,st.trans sv,by rw [pv,u1]; rfl,toNode (hx.trans (sm_red a).1),
    ⟨(mv _).trans saved.w0,(mv _).trans saved.w1,(mv _).trans saved.w2,(mv _).trans saved.w3⟩,
    ur.trans rv (by decide) (by decide),um.trans (memAll mv)⟩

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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block chooseB := symRun {} (scut 173 1) 0x440c#64 40
shrincs_block chainB := symRun {} (scut 174 2) 0x4410#64 40
shrincs_block jumpB := symRun {} (scut 176 1) 0x4418#64 40
shrincs_block storeB := symRun {} (scut 189 8) 0x444c#64 40

def laneNode (b : Bool) (a : BitVec 256) := if b then mergeNodeOf a else chainNodeOf a

theorem reduceRun {b : Bool} {a : BitVec 256} (pc : s.pc = 0x440c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u k c, k ≤ c ∧ c ≤ 67 ∧ Steps signImage s k c u ∧ u.pc = 0x444c#64 ∧
      NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j,temp j + 32)] s u := by
  have st := sblk 173 1 chooseB rfl (by decide) s pc trivial
  have f : Fr callerClob [(temp j,temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x441c#64 else 0x4410#64 := by
    ev [chooseB.res,x26]; cases b <;> rfl
  cases b
  · have st' := sblk 174 2 chainB rfl (by decide) _ p trivial
    let u := chainB.res.toState (chooseB.res.toState s)
    have hu : HoutAt u a := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [h.w0,h.w1,h.w2,h.w3]
    obtain ⟨v,sv,pv,nv,fv⟩ := c1Call (s := u) rfl (R := 0x4418#64) (by ev [u,chainB.res]; decide) rfl hu
    have sw := sblk 176 1 jumpB rfl (by decide) v pv trivial
    have fu : Fr callerClob [(temp j,temp j + 32)] s u := f.trans (frR rfl rfl _)
    exact ⟨_,16,19,by decide,by decide,((st.trans st').trans sv).trans sw,rfl,nv,(fun hx => absurd hx (by decide)),
      (fu.trans (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))).trans (frR (r := jumpB.res) rfl rfl _)⟩
  · obtain ⟨v,sv,pv,nv,av,fv⟩ := copyRun (s := chooseB.res.toState s) p hj x24 x27 x12
      (show Raw _ _ a from ⟨h.w0,h.w1,h.w2,h.w3⟩)
    exact ⟨_,49,67,by decide,le_rfl,st.trans sv,pv,nv,fun _ => av,f.trans fv⟩

abbrev rc := Reg.x24 :: callerClob
abbrev slot (t j : Nat) := base t + 32*j
def laneR (t j : Nat) := [hbR,(temp j,temp j+32),(slot t j,slot t j+24)]

theorem storeRun {nd : Node} (ht : t < 1024) (hj : j < 8)
    (pc : s.pc = 0x444c#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = (if j+1 < 8 then 0x43b8#64 else 0x446c#64) ∧
      u.getReg .x24 = W (j+1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
  have hm := store3 (s := s) (t := storeB.res.toState s) (a := slot t j) (nd := nd)
    (fun _ => rfl) (by unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega) h.1 h.2.1 h.2.2
  have st := sblk 189 8 storeB rfl (by decide) s pc (by
    ev [storeB.res,x24,x25,W,shl_nat,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega))
  refine ⟨_,st,?_,?_,hm.1,resRegs rfl s,hm.2⟩
  · ev [storeB.res,x24]; clear * - hj; revert j; decide +kernel
  · ev [storeB.res,x24,W,bv_ofNat_add]

theorem laneRun (img : RowImage) {b : Bool} {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (ask pos r t p j) (laneK r) 1 fun v a =>
      v.pc = (if j+1 < 8 then 0x43b8#64 else 0x446c#64) ∧ v.getReg .x24 = W (j+1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  rw [← bind_pure (ask pos r t p j)]
  have fee : laneK r - 75 + 75 = laneK r := by unfold laneK; split <;> decide
  rw [← fee]
  refine Run.bind (queryRun img i pc hj x24) (K' := 75) (B' := 0) ?_
  rintro u a ⟨pu,au,u12,fu⟩
  obtain ⟨v,k,c,hk,hc,sv,pv,nv,av,fv⟩ := reduceRun pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au
  obtain ⟨w,sw,pw,w24,nw,fw⟩ := storeRun i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (Run.steps (sv.trans sw) (by omega) (Run.ret (P := fun w a =>
    w.pc = (if j+1 < 8 then 0x43b8#64 else 0x446c#64) ∧ w.getReg .x24 = W (j+1) ∧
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

def batchR (t j : Nat) := [hbR,(temp j,temp 8),(slot t j,slot t 8)]
def rawPC (j : Nat) : Word := if j < 8 then 0x43b8#64 else 0x446c#64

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
theorem batch (img : RowImage) {b : Bool} {p : Node × Node} (n : Nat) (i : InputAt s pos r src t p)
    (hn : j + n = 8) (pc : s.pc = rawPC j) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (seqM (ask pos r t p) n j) (n * laneK r) n fun u as =>
      u.pc = 0x446c#64 ∧ Fr rc (batchR t j) s u ∧ as.length = n ∧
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
    refine Run.bind (laneRun img i pc hj x24 x26) (K' := n*laneK r) (B' := n) ?_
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block prep0 := symRun {} (scut 198 4) 0x4470#64 40
shrincs_block put0 := symRun {} (scut 202 3) 0x4480#64 40
shrincs_block prep1 := symRun {} (scut 205 4) 0x448c#64 40
shrincs_block put1 := symRun {} (scut 209 3) 0x449c#64 40
shrincs_block prep2 := symRun {} (scut 212 4) 0x44a8#64 40
shrincs_block put2 := symRun {} (scut 216 3) 0x44b8#64 40

abbrev fillPC (j : Nat) := W (0x4470 + 28*j)
abbrev retPC (j : Nat) := W (0x4480 + 28*j)

theorem prepRun (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0x610000) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4240#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, sblk 198 4 prep0 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep0.res,x27] <;> rfl
  · refine ⟨_, sblk 205 4 prep1 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep1.res,x27] <;> rfl
  · refine ⟨_, sblk 212 4 prep2 rfl (by decide) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep2.res,x27] <;> rfl

theorem putRun {nd : Node} (ht : t < 1024) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = fillPC (j+1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have hm := store3 (s := s) (t := put0.res.toState s) (a := slot t 0) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add]) (by ev [x25,W,bv_ofNat_add]; rfl)
      (by ev [x25,W,bv_ofNat_add]; rfl) h.1 h.2.1 h.2.2
    refine ⟨_, sblk 202 3 put0 rfl (by decide) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put0.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · have hm := store3 (s := s) (t := put1.res.toState s) (a := slot t 1) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add]) (by ev [x25,W,bv_ofNat_add])
      (by ev [x25,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
    refine ⟨_, sblk 209 3 put1 rfl (by decide) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put1.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · have hm := store3 (s := s) (t := put2.res.toState s) (a := slot t 2) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add]) (by ev [x25,W,bv_ofNat_add])
      (by ev [x25,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
    refine ⟨_, sblk 216 3 put2 rfl (by decide) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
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
    ∃ u, Steps signImage s 144 189 u ∧ Fill e t h (j+1) u ∧ Fr callerClob (fillR e t) s u := by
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
    ∃ u, Steps signImage s 432 567 u ∧ u.pc = 0x44c4#64 ∧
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block mJ := symRun {} [0x7b80006f#32] 0x439c#64 40
shrincs_block mTest := symRun {} (cutRow 14 3) 0x4b54#64 40
shrincs_block mOne := symRun {} (cutRow 17 3) 0x4b60#64 40
shrincs_block maskB := symRun {} (scut 146 2) 0x43a0#64 40
shrincs_block flagB := symRun {} (scut 148 3) 0x43a8#64 40
shrincs_block threeB := symRun {} (scut 151 1) 0x43b4#64 40
shrincs_block skipB := symRun {} (scut 197 1) 0x446c#64 40

abbrev gc := Reg.x26 :: rc
def groupR (e : Frame) (t : Nat) := hbR :: (temp 0,temp 8) :: (base t,base (t+1)) :: scratch e

def startK (r : Nat) := if r = 1 then 7 else 28
def groupB (r : Nat) := if r = 1 then 5 else 8

theorem startGroup (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x439c#64) :
    ∃ u k, k ≤ startK r ∧ Steps signImage s k k u ∧ u.pc = 0x43b8#64 ∧
      u.getReg .x24 = W (if smMasked r (t%512) then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r (t%512)) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have sj := symRun_sound mJ img.at145 s pc (by trivial)
  have st := rblk img 14 3 mTest rfl (by decide) (mJ.res.toState s) rfl trivial
  let a := mTest.res.toState (mJ.res.toState s)
  have hr := i.hr
  have pa : a.pc = if r = 1 then 0x4b60#64 else 0x43a0#64 := by
    ev [a,mTest.res,mJ.res,i.h22]; clear * - hr; revert r; decide +kernel
  have fa : Fr gc [] s a := (frR (r := mJ.res) rfl rfl _).trans (frR rfl rfl _)
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp,i.hr,i.lo,i.ht,i.small,i.hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22,(f.1 _ (by decide)).trans i.h25,(f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1,(f.2 _ (by simp)).trans i.l.2.1,(f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1,(f.2 _ (by simp)).trans i.h.2.1,(f.2 _ (by simp)).trans i.h.2.2⟩⟩
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pa
    have sb := rblk img 17 3 mOne rfl (by decide) a pa trivial
    have fb := fa.trans (frR (r := mOne.res) rfl rfl _)
    rw [show smMasked 1 (t%512) = true by simp [smMasked]]
    exact ⟨_,7,le_rfl,(sj.trans st).trans sb,rfl,rfl,rfl,keep _ fb,fb⟩
  rw [if_neg one] at pa
  have small := i.small one
  rw [Nat.mod_eq_of_lt small,startK,if_neg one]
  have sb := sblk 146 2 maskB rfl (by decide) a pa trivial
  have front := (sj.trans st).trans sb
  obtain ⟨v,n,hn,sv,pv,rv,mv,v5⟩ := maskRun (s := maskB.res.toState a) (r := r)
    (by omega) one small rfl rfl (fun _ _ => by ev [maskB.res,a,mTest.res,mJ.res,BitVec.add_zero]; exact i.h20)
    (by ev [maskB.res,BitVec.add_zero]; exact i.h22)
  have sw := sblk 148 3 flagB rfl (by decide) v pv trivial
  let w := flagB.res.toState v
  have pw : w.pc = if smMasked r t then 0x43b4#64 else 0x43b8#64 := by
    ev [w,flagB.res,v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := by ev [w,flagB.res,v5,BitVec.add_zero]
  have fw : Fr gc [] s w :=
    ((fa.trans (frR (r := maskB.res) rfl rfl _)).trans ⟨rv.mono (by decide),memAll mv⟩).trans (frR rfl rfl _)
  split at pw
  · rename_i h
    have sx := sblk 151 1 threeB rfl (by decide) w pw trivial
    have fx := fw.trans (frR (r := threeB.res) rfl rfl _)
    rw [if_pos h]
    exact ⟨_,6+n+3+1,by omega,((front.trans sv).trans sw).trans sx,rfl,rfl,w26,keep _ fx,fx⟩
  · rename_i h
    rw [if_neg h]
    exact ⟨_,6+n+3,by omega,(front.trans sv).trans sw,pw,rfl,w26,keep _ fw,fw⟩

theorem batchGroup {j : Nat} (_hj : j ≤ 8) : FtsOwn.Sub (batchR t j) (groupR e t) := by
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
  u.pc = 0x44c4#64 ∧ Fr gc (groupR e t) s u ∧ ∀ j < 8, Nd u (slot t j) (g.getD j 0)

theorem ordinaryEq (pos r t : Nat) (p : Node × Node) (h : ¬ smMasked r (t%512)) :
    ftsGroupM pos r t p = (seqM (ask pos r t p) 8 0 >>= fun a => pure (a.map chainNodeOf)) := by
  rw [ftsGroupM, if_neg h]
  have eq : ∀ n k, seqM (fun j => chainNodeOf <$> ask pos r t p j) n k =
      (seqM (ask pos r t p) n k >>= fun a => pure (a.map chainNodeOf)) := by
    intro n
    induction n with
    | zero => intro k; simp [seqM]
    | succ n ih =>
      intro k
      simp only [seqM]
      simp only [map_eq_pure_bind] at ih ⊢
      simp only [ih, bind_assoc, pure_bind, List.map_cons]
  exact eq 8 0

attribute [local irreducible] seqM FtsOwn.Run

theorem groupRun (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x439c#64)
    (sp : s.getReg .x2 = e.sp) :
    Run s (ftsGroupM pos r t p) 1206 (groupB r) (GroupOut e t s) := by
  obtain ⟨u,k,hk,su,pu,u24,u26,iu,fu⟩ := startGroup img i pc
  have ht := i.ht
  have hstart : startK r ≤ 28 := by unfold startK; split <;> decide
  refine (Run.steps su le_rfl (K := 1206 - startK r) (B := groupB r) (P := GroupOut e t s) ?_).mono (by omega) le_rfl fun _ _ h => h
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  by_cases h : smMasked r (t%512)
  · rw [ftsGroupM,if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    have hbatch := batch img (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine Run.mono (P := GroupOut e t s) (K := 5*laneK r + 568) (B := 5+0) ?_ (by unfold laneK startK; split <;> decide) (by unfold groupB; split <;> decide) (fun _ _ h => h)
    refine Run.bind hbatch (K' := 568) (B' := 0) ?_
    rintro v as ⟨pv,fv,_,arr⟩
    have sw := sblk 197 1 skipB rfl (by decide) v pv trivial
    let w := skipB.res.toState v
    have fw : Fr gc (groupR e t) s w :=
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _)
    let H := fun j => as.getD (j-3) 0
    have hw : Fill e t H 0 w := by
      refine ⟨?_,(fw.1 _ (by decide)).trans sp,(fw.1 _ (by decide)).trans i.h25,
        (fw.1 _ (by decide)).trans i.h27,?_,?_⟩
      · ev [w,skipB.res,fv.1 .x26 (by decide),u26]; rfl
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
    refine Run.steps (sw.trans sz) (by decide) (K := 0) (Run.ret ⟨pz,
      fw.trans (fz.weaken (by decide) fillGroup),?_⟩)
    intro j hj
    rw [S2795.Red.getD_map_range _ _ hj]
    exact az j hj
  · rw [ordinaryEq _ _ _ _ h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    have ne : r ≠ 1 := by intro he; simp [he,smMasked] at h
    refine Run.mono (P := GroupOut e t s) (K := 8*laneK r + 1) (B := 8+0) ?_ (by unfold laneK startK; split <;> decide) (by simp [groupB,ne]) (fun _ _ h => h)
    refine Run.bind (batch img (b := false) (j := 0) 8 iu rfl pu u24 u26) (K' := 1) (B' := 0) ?_
    rintro v as ⟨pv,fv,hl,arr⟩
    have sw := sblk 197 1 skipB rfl (by decide) v pv trivial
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block nextB := symRun {} (scut 219 3) 0x44c4#64 40

abbrev loopC := Reg.x20 :: Reg.x25 :: gc
def loopR (e : Frame) := hbR :: (0x610000,0x610100) :: (0xb0000,0xf0000) :: scratch e
def loopPC (n i : Nat) : Word := if i < n then 0x439c#64 else 0x44d0#64

theorem nextRun {n : Nat} (hn : n ≤ 1024) (ht : t < n) (pc : s.pc = 0x44c4#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W n) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = loopPC n (t+1) ∧ u.getReg .x20 = W (t+1) ∧
      u.getReg .x25 = W (base (t+1)) ∧ Fr loopC [] s u := by
  refine ⟨_,sblk 219 3 nextB rfl (by decide) s pc trivial,?_,?_,?_,frR rfl rfl _⟩
  · ev [nextB.res,x20,x21,W,bv_ofNat_add,ult_nat (show t+1 < 2^64 by omega) (show n < 2^64 by omega),decide_eq_true_eq,loopPC]
  · ev [nextB.res,x20,W,bv_ofNat_add]
  · ev [nextB.res,x25,W,bv_ofNat_add]; congr 1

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

theorem loopRun (img : RowImage) {n : Nat} (hn : n ≤ 1024) (hn0 : 0 < n) (small : r ≠ 1 → n ≤ 512) (loR : 1 ≤ r) {tops : List (Node × Node)} (hp : pos < 2^40) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x439c#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W n) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0x610000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    Run s (seqM (fun t => ftsGroupM pos r t (tops.getD (t%512) 0)) n 0) (n*1209) (n*groupB r)
      fun u mg => mg.length = n ∧ Loop n e s n mg u := by
  have lo := e.lo
  refine Run.seq (K := 1209) (B := groupB r) (Loop n e s) ?_ ⟨by rw [loopPC,if_pos hn0]; exact pc,x20,x25,Fr.refl _ _ _,fun _ h => by omega⟩
  intro t mg u ht hmg inv
  have f := inv.fr
  have pair := htp (t%512) (by omega)
  have i : InputAt u pos r src t (tops.getD (t%512) 0) := by
    refine ⟨hp,hr,loR,by omega,fun ne => by have := small ne; omega,hs,(f.1 _ (by decide)).trans x8,inv.h20,(f.1 _ (by decide)).trans x22,inv.h25,
      (f.1 _ (by decide)).trans x27,(f.2 _ ?_).trans posW,
      (nd_iff.mp pair.1).frame f.2 (by omega) ?_,(nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
      simp [loopR,hbR,scratch] <;> omega
  refine Run.andThen (c := 3) (groupRun img i (by rw [inv.pc,loopPC,if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_
  rintro v g ⟨pv,fv,gv⟩
  obtain ⟨w,sw,pw,w20,w25,fw⟩ := nextRun hn ht pv ((fv.1 _ (by decide)).trans inv.h20)
    ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
  refine ⟨w,3,le_rfl,sw,pw,w20,w25,(f.trans (fv.weaken (by decide) (subLoop e (by omega)))).trans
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block downB := symRun {} (scut 138 1) 0x4380#64 40
shrincs_block saveB := symRun {} (scut 139 5) 0x4384#64 40
shrincs_block tempB := symRun {} [0x00610db7#32] 0x4398#64 40
shrincs_block exitB := symRun {} (scut 222 6) 0x44d0#64 40

def passR (s : MachineState) := [hbR,(0xb0000,0xf0000),(0x610000,0x620000),stk s 144]
abbrev passC := Reg.x20 :: callerClob
abbrev enterC := [Reg.x2,Reg.x25,Reg.x27]

structure SavedRegs (e : Frame) (s u : MachineState) : Prop where
  x24 : u.getMem e.sp = s.getReg .x24
  x25 : u.getMem (e.sp+72#64) = s.getReg .x25
  x26 : u.getMem (e.sp+80#64) = s.getReg .x26
  x27 : u.getMem (e.sp+88#64) = s.getReg .x27

theorem enterRun (img : RowImage) (pc : s.pc = 0x4380#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), Steps signImage s 7 7 u ∧ u.pc = 0x439c#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧ u.getReg .x25 = W (base 0) ∧ u.getReg .x27 = W 0x610000 ∧
      SavedRegs e s u ∧ Fr enterC [stk s 144] s u := by
  obtain ⟨al,lo,_⟩ := sp
  unfold MS_TAB_END at lo
  let e : Frame := ⟨W ((s.getReg .x2).toNat-96),by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,by rw [bv_ofNat_toNat_of_lt (by omega)]; omega⟩
  have he : e.sp.toNat + 96 = (s.getReg .x2).toNat := by
    dsimp only [e,W]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have st := sblk 138 1 downB rfl (by decide) s pc trivial
  let u := downB.res.toState s
  have x2 : u.getReg .x2 = e.sp := bv_add_neg_imm (sp := s.getReg .x2) (k := 96) (by omega)
  have sv := sblk 139 5 saveB rfl (by decide) u rfl (by
    ev [saveB.res,x2]
    exact ⟨e.slotOk (k := 88) (by decide) (by decide),e.slotOk (k := 80) (by decide) (by decide),
      e.slotOk (k := 72) (by decide) (by decide),e.slotOk (k := 0) (by decide) (by decide)⟩)
  have sw := symRun_sound tempB img.at144 (saveB.res.toState u) rfl (by trivial)
  have f : RegsPreserved enterC s (saveB.res.toState u) :=
    (resRegs (clob := enterC) (r := downB.res) rfl s).trans
      (resRegs (clob := enterC) rfl u) (fun _ h => h) (fun _ h => h)
  refine ⟨e,_,(st.trans sv).trans sw,rfl,x2,he,rfl,rfl,?_,
    f.trans (resRegs (clob := enterC) rfl _) (fun _ h => h) (fun _ h => h),?_⟩
  · have eq : ∀ a : Word, e.sp = e.sp + a ↔ a = 0 := by simp
    constructor <;> simp [Result.toState_getMem,tempB.res,saveB.res,memEval,Addr.eval,E.eval,x2,
      BitVec.add_right_inj,eq] <;> rfl
  · have ne : ∀ a : Word, (∀ q ∈ [stk s 144], a.toNat < q.1 ∨ q.2 ≤ a.toNat) →
        ∀ k < 96, a ≠ e.sp + W k := by
      intro a ha k hk eq
      have ha := ha _ (List.mem_singleton_self _)
      rw [eq,e.slot hk] at ha
      simp only [stk] at ha
      omega
    intro a ha
    rw [resMem (r := tempB.res) rfl,Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [saveB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval,E.eval,x2] <;> exact ne a ha _ (by decide)

theorem exitRun {n : Nat} {mg : List (List Node)} (hm : mg.length = n) (h : Loop n e u n mg v) (sp : u.getReg .x2 = e.sp)
    (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 144] s u) :
    ∃ w, Steps signImage v 6 6 w ∧ w.pc = 0x44e8#64 ∧ w.getReg .x20 = 0#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo
  have sv := sblk 222 6 exitB rfl (by decide) v (by rw [h.pc,loopPC,if_neg (lt_irrefl _)]) (by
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
    have nd := h.row i (by omega) j hj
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
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block initB := symRun {} (scut 133 1) 0x436c#64 40
shrincs_block rowJ := symRun {} [0x7ac0006f#32] 0x4370#64 40
shrincs_block testZ := symRun {} (cutRow 0 1) 0x4b1c#64 40
shrincs_block testD := symRun {} (cutRow 1 2) 0x4b20#64 40
shrincs_block testO := symRun {} (cutRow 3 2) 0x4b28#64 40
shrincs_block doubleB := symRun {} (cutRow 5 2) 0x4b30#64 40
shrincs_block zeroB := symRun {} (cutRow 7 3) 0x4b38#64 40
shrincs_block seedB := symRun {} (cutRow 10 3) 0x4b44#64 40
shrincs_block seedRet := symRun {} (cutRow 13 1) 0x4b50#64 40
shrincs_block backJ := symRun {} [0x6f80006f#32] 0x44e8#64 40
shrincs_block backT := symRun {} (cutRow 49 2) 0x4be0#64 40
shrincs_block halfB := symRun {} (cutRow 51 1) 0x4be8#64 40
shrincs_block doneB := symRun {} (cutRow 52 1) 0x4bec#64 40

abbrev countC := Reg.x21 :: passC
abbrev rowC := Reg.x9 :: Reg.x20 :: Reg.x23 :: callerClob

theorem dispatch (img : RowImage) (pc : s.pc = 0x436c#64) (hr : r < 15) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 5 ∧ Steps signImage s k k v ∧
      v.pc = (if r = 0 then 0x4b38#64 else if r = 14 then 0x4b44#64 else 0x4b28#64) ∧
      v.getReg .x20 = 0#64 ∧ Fr passC [] s v := by
  have a := sblk 133 1 initB rfl (by decide) s pc trivial
  have b := symRun_sound rowJ img.at134 (initB.res.toState s) rfl (by trivial)
  have c := rblk img 0 1 testZ rfl (by decide) (rowJ.res.toState (initB.res.toState s)) rfl trivial
  let u := testZ.res.toState (rowJ.res.toState (initB.res.toState s))
  have p : u.pc = if r = 0 then 0x4b38#64 else 0x4b20#64 := by
    ev [u,testZ.res,rowJ.res,initB.res,x22]; clear * - hr; revert r; decide +kernel
  have f : Fr passC [] s u := ((frR (r := initB.res) rfl rfl _).trans
    (frR (r := rowJ.res) rfl rfl _)).trans (frR rfl rfl _)
  split at p
  · rename_i h
    exact ⟨_,3,by decide,(a.trans b).trans c,by rw [if_pos h]; exact p,rfl,f⟩
  · rename_i h
    have d := rblk img 1 2 testD rfl (by decide) u p trivial
    refine ⟨_,5,le_rfl,((a.trans b).trans c).trans d,?_,rfl,f.trans (frR rfl rfl _)⟩
    rw [if_neg h]
    ev [testD.res,(f.1 .x22 (by decide)).trans x22]
    clear * - hr; revert r; decide +kernel

theorem setCount (img : RowImage) {U : Nat} (hr : r < 14) (lo : 1 ≤ r)
    (pc : s.pc = 0x4b28#64) (x21 : s.getReg .x21 = W (nOwners U r)) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 4 ∧ Steps signImage s k k v ∧ v.pc = 0x4380#64 ∧
      v.getReg .x21 = W (smGroups U r) ∧ Fr (.x21 :: callerClob) [] s v := by
  have a := rblk img 3 2 testO rfl (by decide) s pc trivial
  let u := testO.res.toState s
  have p : u.pc = if r = 1 then 0x4b30#64 else 0x4380#64 := by
    ev [u,testO.res,x22]; clear * - hr; revert r; decide +kernel
  have f : Fr (.x21 :: callerClob) [] s u := frR rfl rfl _
  split at p
  · rename_i h
    have b := rblk img 5 2 doubleB rfl (by decide) u p trivial
    refine ⟨_,4,le_rfl,a.trans b,rfl,?_,f.trans (frR rfl rfl _)⟩
    ev [doubleB.res,u,testO.res,x21,W,shl_nat,smGroups,h,if_true,Nat.mul_comm]
  · rename_i h
    exact ⟨_,2,by decide,a,p,by rw [smGroups,if_neg h,if_pos (by omega)]; exact x21.trans (by simp [nOwners,h,show r ≠ 0 by omega]),f⟩

theorem restoreCount (img : RowImage) {U : Nat} (hr : r < 14) (lo : 1 ≤ r)
    (pc : s.pc = 0x44e8#64) (x21 : s.getReg .x21 = W (smGroups U r)) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 5 ∧ Steps signImage s k k v ∧ v.pc = 0x2f4c#64 ∧
      v.getReg .x21 = W (nOwners U r) ∧ Fr (.x21 :: callerClob) [] s v := by
  have a := symRun_sound backJ img.at228 s pc (by trivial)
  have b := rblk img 49 2 backT rfl (by decide) (backJ.res.toState s) rfl trivial
  let u := backT.res.toState (backJ.res.toState s)
  have p : u.pc = if r = 1 then 0x4be8#64 else 0x4bec#64 := by
    ev [u,backT.res,backJ.res,x22]; clear * - hr; revert r; decide +kernel
  have f : Fr (.x21 :: callerClob) [] s u :=
    (frR (r := backJ.res) rfl rfl _).trans (frR rfl rfl _)
  split at p
  · rename_i h
    have c := rblk img 51 1 halfB rfl (by decide) u p trivial
    have d := rblk img 52 1 doneB rfl (by decide) (halfB.res.toState u) rfl trivial
    refine ⟨_,5,le_rfl,((a.trans b).trans c).trans d,rfl,?_,
      (f.trans (frR (r := halfB.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    subst r
    rw [smGroups,if_pos rfl] at x21
    ev [doneB.res,halfB.res,u,backT.res,backJ.res,x21]
    have hn : nOwners U 1 ≤ 512 := by simp [nOwners]
    rw [shr_nat 1 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rename_i h
    have c := rblk img 52 1 doneB rfl (by decide) u p trivial
    refine ⟨_,4,by decide,(a.trans b).trans c,rfl,?_,f.trans (frR rfl rfl _)⟩
    rw [smGroups,if_neg h,if_pos (by omega)] at x21
    exact x21.trans (by simp [nOwners,h,show r ≠ 0 by omega])
section SeedSetup

open SeedD
variable {s u : MachineState} {seed : BitVec 128} {pos i : Nat}

abbrev seedR := [hbR,(0x610000,0x620000)]
abbrev dPtr (i : Nat) := 0x610000 + 32*i
abbrev dHdr (i : Nat) := packHdr0 TAG_PRF 1 14 i 0 0 0
abbrev dPC (i : Nat) : Word := if i < D_CALLS then 0x4a28#64 else 0x4a3c#64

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
shrincs_block dPre := symRun { noAlias := true } (dcut 0 18) 0x49e0#64 40
shrincs_block dStore := symRun {} (dcut 18 1) 0x4a28#64 40
shrincs_block dBack := symRun {} (dcut 20 3) 0x4a30#64 40

theorem dStart (pc : s.pc = SG_PC_seed_d) (x10 : s.getReg .x10 = W pos) (sk : SkSeedInMem s seed) :
    ∃ t, Steps signImage s 18 18 t ∧ DState t seed pos 0 ∧ Fr allChanges seedR s t := by
  have st := symRun_sound dPre (CodeAt.sub codeAt_SG_seed_d 0 18 (by decide)) s pc (by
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
  have st := symRun_sound dStore (CodeAt.sub codeAt_SG_seed_d 18 1 (by decide)) u pc (by
    simp [Result.obligs,dStore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,g.x10]; decide)
  let v := dStore.res.toState u
  have vp : v.pc = 0x4a2c#64 := rfl
  have vf : fetch signImage v = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_SG_seed_d 19 0x00000073#32 rfl v vp).trans decode_ecall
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
  have zp : z.pc = 0x4a30#64 := by rw [show z = _ from rfl,writeHash_pc,vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r => (writeHash_getReg v a r).trans (FtsVerP.resRegs (r := dStore.res) (clob := []) rfl u r (by simp))
  have back := symRun_sound dBack (CodeAt.sub codeAt_SG_seed_d 20 3 (by decide)) z zp trivial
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
    · rw [halves_length,len]; unfold MEMORY_BYTES; unfold D_CALLS at hi; omega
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

theorem seedRun (hp : pos < 2^40) (pc : s.pc = SG_PC_seed_d) (x10 : s.getReg .x10 = W pos)
    (sk : SkSeedInMem s seed) (ra : s.getReg .x1 = 0x4b50#64) :
    Run s (ftsSeedsM seed pos) 6500000 D_CALLS fun t seeds =>
      t.pc = 0x4b50#64 ∧ SeedsAt t seeds ∧ Fr allChanges seedR s t := by
  obtain ⟨u,st,g,f⟩ := dStart pc x10 sk
  have lp := Run.seq (n := D_CALLS) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (K := 5) (B := 1) (DLoop s seed pos) (fun _ _ _ h l inv => dTurn hp h l inv) ⟨g,trivial,f⟩
  let post := fun (t : MachineState) (seeds : List Node) =>
      t.pc = 0x4b50#64 ∧ SeedsAt t seeds ∧ Fr allChanges seedR s t
  unfold ftsSeedsM
  refine Run.mono (P := post) (K := 18 + (D_CALLS*5 + 6420000)) (B := D_CALLS*1+0)
    (Run.steps st le_rfl (K := D_CALLS*5 + 6420000) (Run.bind lp (K' := 6420000) (B' := 0) ?_))
    (by decide) (by decide) (fun _ _ h => h)
  rintro v xs ⟨hl,inv⟩
  obtain ⟨t,k,run,hk,tp,tr,tn,tm⟩ := SeedD.finish inv.state.pc inv.state.x13 hl inv.cells
  refine (Run.steps run le_rfl (Run.ret (P := post) (a := seedRow 2048 (seedDiffs xs))
    ⟨?_,?_,inv.frame.trans ⟨tr,?_⟩⟩)).mono (by omega) le_rfl fun _ _ h => h
  · rw [tp,inv.frame.1 .x1 (by decide),ra]; rfl
  · intro j hj
    exact dNodes tn (by rw [rowLen]; exact hj)
  · intro x hx
    have := hx (0x610000,0x620000) (by simp [seedR])
    exact tm x (by omega) (by omega)

end SeedSetup

def rowK (r : Nat) : Nat :=
  if r = 14 then SG_D else if r = 1 then 1240000 else if 2 ≤ r ∧ r < 14 then 620000 else 32
def rowB (r : Nat) : Nat :=
  if r = 14 then D_CALLS else if r = 1 then 5120 else if 2 ≤ r ∧ r < 14 then 4096 else 0
def prepareM (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
  let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
  pure (seeds,mg)

theorem counts {r : Nat} (p : HTPos) (lo : 1 ≤ r) (hr : r < 14) :
    smGroups p.U r ≤ 1024 ∧ 0 < smGroups p.U r ∧ (r ≠ 1 → smGroups p.U r ≤ 512) ∧
    16 + (smGroups p.U r * 1209 + 11) ≤ rowK r ∧ smGroups p.U r * groupB r ≤ rowB r := by
  have hp : 0 < p.U := Nat.two_pow_pos _
  by_cases he : r = 1
  · subst r
    simp only [smGroups,nOwners,groupB,rowK,rowB,if_true,if_false,show ¬ 1 = 0 by decide,
      show ¬ 1 = 14 by decide]
    omega
  · have mid : 2 ≤ r ∧ r < 14 := by omega
    simp [smGroups,groupB,rowK,rowB,he,mid,show r ≠ 14 by omega]

/- Supply rowImage to prepare at the owner call site. -/
section PatchedRows
variable (img : RowImage)
include img in
theorem prepare {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {r src dst : Nat} {tops : List (Node × Node)}
    (hr : r < 15) (hs : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops)
    (pc : s.pc = 0x436c#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 src) (x9 : s.getReg .x9 = BitVec.ofNat 64 dst)
    (x21 : s.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r))
    (x22 : s.getReg .x22 = BitVec.ofNat 64 r) (x23 : s.getReg .x23 = 6#64)
    (posW : s.getMem 0x10e0#64 = BitVec.ofNat 64 gd.pos.nat) (sk : SkSeedInMem s seed) :
    FtsOwn.Run s (prepareM seed gd r tops) (rowK r) (rowB r) fun u p =>
      u.pc = 0x2f4c#64 ∧ u.getReg .x20 = 0#64 ∧
      u.getReg .x9 = BitVec.ofNat 64 (if r = 0 then 0xc0000 else dst) ∧
      u.getReg .x23 = BitVec.ofNat 64 (FtsSignP.ownerShift r) ∧
      FtsOwn.Fr (.x9 :: .x20 :: .x23 :: callerClob)
        [FtsOwn.hbR,(0xb0000,0xf0000),(0x610000,0x620000),stk s 144] s u ∧
      (r = 14 → SeedsAt u p.1) ∧ p.2.length = smGroups gd.pos.U r ∧ RowAt u r p.2 := by
  have hp : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
    have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  obtain ⟨v,k,hk,sv,pv,v20,fv⟩ := dispatch img pc hr x22
  have cv := fv.weaken (cl' := rowC) (rs' := passR s) (by decide) (by simp [FtsOwn.Sub])
  by_cases zero : r = 0
  · subst r
    rw [if_pos rfl] at pv
    have sw := rblk img 7 3 zeroB rfl (by decide) v pv trivial
    simp only [prepareM,if_neg (show ¬ 0 = 14 by decide),pure_bind,ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl,seqM]
    refine Run.mono (K := k+3+0) (B := 0)
      (Run.steps (sv.trans sw) le_rfl (K := 0) (Run.ret ?_))
      (by change k+3+0 ≤ 32; omega) le_rfl (fun _ _ h => h)
    exact ⟨rfl,v20,rfl,rfl,cv.trans (frR rfl rfl _),fun h => by omega, rfl,fun l => by omega⟩
  rw [if_neg zero] at pv
  by_cases last : r = 14
  · subst r
    rw [if_pos rfl] at pv
    have sw := rblk img 10 3 seedB rfl (by decide) v pv (by
      simp [Result.obligs,seedB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval])
    let w := seedB.res.toState v
    have fw : Fr callerClob [] v w := frR rfl rfl _
    have cw := cv.trans (fw.weaken (by decide) (by simp [FtsOwn.Sub]))
    have w10 : w.getReg .x10 = W gd.pos.nat := (fv.2 _ (by simp)).trans posW
    have wsk : SkSeedInMem w seed := ⟨(fv.2 _ (by simp)).trans sk.1,(fv.2 _ (by simp)).trans sk.2⟩
    have run := seedRun hp (s := w) rfl w10 wsk rfl
    simp only [prepareM,if_pos rfl,ftsMergeRowM,show smGroups gd.pos.U 14 = 0 from rfl,seqM,pure_bind]
    refine Run.mono (K := k+3+(6500000+1)) (B := D_CALLS+0)
      (Run.steps (sv.trans sw) le_rfl (K := 6500000+1) (Run.bind run (K' := 1) (B' := 0) ?_))
      (by change k+3+(6500000+1) ≤ 8329072; omega) le_rfl (fun _ _ h => h)
    rintro z seeds ⟨pz,sz,fz⟩
    have st := rblk img 13 1 seedRet rfl (by decide) z pz trivial
    have cz := cw.trans (fz.weaken (by decide) (by
      intro q hq
      simp only [seedR,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨_,by simp [passR],le_rfl,le_rfl⟩))
    refine Run.steps st le_rfl (K := 0) (Run.ret ⟨rfl,?_,(fz.1 .x9 (by decide)).trans ((fw.1 _ (by decide)).trans ((fv.1 _ (by decide)).trans x9)),
      (fz.1 .x23 (by decide)).trans ((fw.1 _ (by decide)).trans ((fv.1 _ (by decide)).trans x23)),cz.trans (frR rfl rfl _),?_,rfl,fun _ h => by omega⟩)
    · exact (fz.1 .x20 (by decide)).trans ((fw.1 _ (by decide)).trans v20)
    · intro _
      exact fun j hj => ⟨⟨(sz j hj).1.1,(sz j hj).1.2⟩,(sz j hj).2⟩
  rw [if_neg last] at pv
  have low : 1 ≤ r := by omega
  have mid : r < 14 := by omega
  have hsrc : src = 0xa0000 ∨ src = 0xa8000 := by omega
  obtain ⟨hl,tp⟩ := htp.resolve_left last
  rw [nOwners,if_neg (by omega),if_neg (by omega)] at hl
  obtain ⟨hn,hn0,small,fee,blocks⟩ := counts gd.pos low mid
  obtain ⟨w,m,hm,sw,pw,w21,fw⟩ := setCount img mid low pv ((fv.1 _ (by decide)).trans x21)
    ((fv.1 _ (by decide)).trans x22)
  have f : Fr countC [] s w := (fv.weaken (by decide) (FtsOwn.Sub.refl _)).trans (fw.weaken (by decide) (FtsOwn.Sub.refl _))
  have w2 := f.1 .x2 (by decide)
  have ws : StackMS w 144 := by unfold StackMS; rw [w2]; exact sp
  obtain ⟨e,u,su,pu,u2,he,u25,u27,svd,fu⟩ := enterRun img pw ws (by rw [w2]; exact hi)
  have eq : passR w = passR s := by unfold passR stk; rw [w2]
  have lo := ws.2.1
  unfold MS_TAB_END at lo
  have mem := (f.weaken (rs' := [stk w 144]) (fun _ h => h) (by simp [FtsOwn.Sub])).2.trans fu.2
  have tu := FtsSignP.tops_frame mem (by omega) hl.le (fun a l h => by simp [stk]; omega) tp
  have w22 := (f.1 .x22 (by decide)).trans x22
  have lp := loopRun img hn hn0 small low hp mid hsrc hl tu pu u2
    ((fu.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x8))
    ((fu.1 _ (by decide)).trans ((fw.1 _ (by decide)).trans v20))
    ((fu.1 _ (by decide)).trans w21) ((fu.1 _ (by decide)).trans w22)
    u25 u27 ((mem _ (by simp [stk]; omega)).trans posW)
  simp only [prepareM,if_neg last,pure_bind,ftsMergeRowM]
  refine Run.mono (K := k+m+7+(smGroups gd.pos.U r * 1209 + 11)) (B := smGroups gd.pos.U r * groupB r+0)
    (Run.steps ((sv.trans sw).trans su) le_rfl (K := smGroups gd.pos.U r * 1209 + 11)
      (Run.bind lp (K' := 11) (B' := 0) ?_)) (by omega) (by omega) (fun _ _ h => h)
  rintro z mg ⟨len,inv⟩
  obtain ⟨y,sy,py,y20,fy,ry⟩ := exitRun (r := r) len inv u2 he svd fu
  obtain ⟨t,n,hn',st,pt,t21,ft⟩ := restoreCount img mid low py ((fy.1 _ (by decide)).trans w21)
    ((fy.1 _ (by decide)).trans w22)
  rw [eq] at fy
  have cf : Fr countC (passR s) s t :=
    ((f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
      (fy.weaken (by decide) (FtsOwn.Sub.refl _))).trans (ft.weaken (by decide) (by simp [FtsOwn.Sub]))
  have cc : Fr passC (passR s) s t := by
    refine ⟨?_,cf.2⟩
    intro x hx
    by_cases h : x = .x21
    · subst x; exact t21.trans x21.symm
    exact cf.1 _ (by simp [countC,h,hx])
  refine Run.mono (K := 6+n+0) (B := 0) (Run.steps (sy.trans st) le_rfl (K := 0)
    (Run.ret ?_)) (by omega) le_rfl (fun _ _ h => h)
  rw [if_neg zero,FtsSignP.ownerShift,if_neg zero]
  refine ⟨pt,(ft.1 _ (by decide)).trans y20,(cc.1 _ (by decide)).trans x9,(cc.1 _ (by decide)).trans x23,
    cc.weaken (by decide) (FtsOwn.Sub.refl _),fun h => (last h).elim,len,?_⟩
  intro l h i hi j hj
  change i < mg.length at hi
  exact nd_iff.mpr ((nd_iff.mp (ry l h i hi j hj)).frame ft.2 (by omega) (by simp))

end PatchedRows

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgMerge

section E1SgHyb

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open FtsOwn
open FtsVerP (Raw Readable abc xyz work toNode resRegs resMem memAll maskRegs testW countW flag maskDigits maskFew maskJoin)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

/-! ### Cold block helpers & `SgHelpers` cold lifts (`redRun_cold`, `accumRun_cold`, `maskRun_cold`) -/

theorem Frame.slotSafe (e : Frame) (hsf : VM_HI ≤ e.sp.toNat) {k : Nat} (hk : k + 8 ≤ 96) (h8 : k % 8 = 0) :
    safeAccessValid (e.sp + BitVec.ofNat 64 k) 8 = true :=
  safeAccessValid_of_accessValid (e.slotOk hk h8) (Or.inr (by rw [e.slot (by omega)]; omega))

def SafeReadable (ptr : Word) : Prop :=
  safeAccessValid ptr 8 = true ∧ safeAccessValid (ptr + 8#64) 8 = true ∧
  safeAccessValid (ptr + 16#64) 8 = true ∧ safeAccessValid (ptr + 24#64) 8 = true

theorem safeReadable_temp (j : Nat) (hj : j < 8) : SafeReadable (W (temp j)) := by
  simp only [SafeReadable, W, bv_ofNat_add, temp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)

theorem safeReadable_hout : SafeReadable ADDR_HOUT := by
  simp only [SafeReadable, ADDR_HOUT]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sav8Lo (by decide) (by decide)

theorem sblkC (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (scut off n) pc fuel = some r) (hp : pc = SG_PC_sm + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_SG_sm.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg (scut off n) pc fuel SymState.init = true := by decide)
    (hcold : coldRangeBool pc (scut off n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (by rw [hp]; exact CodeAt.sub codeAt_SG_sm off n hl) s hpc ho hcs hcold

theorem rblkC (img : RowImage) (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (cutRow off n) pc fuel = some r) (hp : pc = 0x4b1c#64 + W (4 * off))
    (hl : off + n ≤ CODE_SG_row.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg (cutRow off n) pc fuel SymState.init = true := by decide)
    (hcold : coldRangeBool pc (cutRow off n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (by rw [hp]; exact CodeAt.sub img.code off n hl) s hpc ho hcs hcold

theorem redRun_cold {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x41b0#64)
    (h10 : s.getReg .x10 = ptr) (ok : SafeReadable ptr) (mem : Raw s ptr a) :
    ∃ t, ColdSteps s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have st := sblkC 22 36 sr rfl (by decide) s pc (by
    simp only [Result.obligsSafe, sr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ok)
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, sr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, sr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

theorem finalRun_cold (hsf : VM_HI ≤ e.sp.toNat) {s : MachineState} {a b : BitVec 256} {j : Nat} (pc : s.pc = 0x4318#64)
    (sp : s.getReg .x2 = e.sp) (hx : abc s = accum a b) (hy : xyz s = offset j (rq a)) :
    ∃ t, ColdSteps s 21 24 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkC 112 21 sf rfl (by decide) s pc (by
    simp only [Result.obligsSafe, sf.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
    exact e.slotSafe hsf (k := 8) (by decide) (by decide))
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, toNode ?_⟩
  · simp only [Result.toState_pc, sf.res, E.eval, BinOp.eval, sp, BitVec.add_zero]; rfl
  rw [← sm_syn, ← hx, ← hy]
  simp only [abc, xyz, Result.toState_getReg, sf.res, RegFile.get, E.eval, BinOp.eval,
    BitVec.reduceToNat, Nat.reduceMod]
  rfl

theorem gridRun_cold (hsf : VM_HI ≤ e.sp.toNat) {s : MachineState} {a : BitVec 256} {j : Nat}
    (pc : s.pc = if j = 1 then 0x42f0#64 else 0x42c8#64) (sp : s.getReg .x2 = e.sp)
    (lo : s.getMem (e.sp + 56#64) = (rq a).l) (hi : s.getMem (e.sp + 64#64) = (rq a).m) :
    ∃ t, ColdSteps s 10 16 t ∧ t.pc = 0x4318#64 ∧ RegsPreserved work s t ∧
      (∀ z, t.getMem z = s.getMem z) ∧ abc t = abc s ∧ xyz t = offset j (rq a) := by
  unfold offset
  split at pc
  · rename_i h
    rw [if_pos h]
    have st := sblkC 102 10 sg1 rfl (by decide) s pc (by
      simp only [Result.obligsSafe, sg1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe hsf (k := 64) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg1.res, RegFile.get, E.eval, BinOp.eval, sp, hi]; rfl
  · rename_i h
    rw [if_neg h]
    have st := sblkC 92 10 sg0 rfl (by decide) s pc (by
      simp only [Result.obligsSafe, sg0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
      exact e.slotSafe hsf (k := 56) (by decide) (by decide))
    refine ⟨_, st, rfl, resRegs rfl s, resMem rfl s, rfl, ?_⟩
    simp only [xyz, Result.toState_getReg, sg0.res, RegFile.get, E.eval, BinOp.eval, sp, lo]; rfl

theorem accumRun_cold (hsf : VM_HI ≤ e.sp.toNat) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x426c#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t, ColdSteps s 54 63 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkC 69 23 sa rfl (by decide) s pc (by
    simp only [Result.obligsSafe, sa.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, and_true]
    exact ⟨e.slotSafe hsf (k := 24) (by decide) (by decide), e.slotSafe hsf (k := 48) (by decide) (by decide),
      e.slotSafe hsf (k := 40) (by decide) (by decide), e.slotSafe hsf (k := 32) (by decide) (by decide)⟩)
  set u := sa.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have up : u.pc = if j = 1 then 0x42f0#64 else 0x42c8#64 := by
    simp only [hu, Result.toState_pc, sa.res, E.eval, BinOp.eval, CmpOp.eval, sp, mem.lane]
    clear * - hj; revert j; decide
  have ux : abc u = accum a b := by
    have z : (xyz s).h = 0 := by rw [hy]; rfl
    change s.getReg .x15 = 0#64 at z
    rw [accum, ← hx, ← hy]
    simp only [hu, abc, xyz, Result.toState_getReg, sa.res, RegFile.get, E.eval, BinOp.eval, sp,
      mem.l, mem.m, mem.h, plus, z, BitVec.add_zero]
    rfl
  clear_value u
  obtain ⟨v, st2, vp, vr, vm, vx, vy⟩ := gridRun_cold hsf up ((ur _ (by decide)).trans sp)
    ((um _).trans mem.ql) ((um _).trans mem.qm)
  obtain ⟨t, st3, tp, tr, tm, tn⟩ := finalRun_cold hsf vp ((vr _ (by decide)).trans ((ur _ (by decide)).trans sp)) (vx.trans ux) vy
  refine ⟨t, (st.trans st2).trans st3, ?_, (ur.trans vr (by decide) (by decide) (c := work)).trans tr (by decide) (by decide),
    fun z => (tm z).trans ((vm z).trans (um z)), tn⟩
  rw [tp, vm, um]

theorem maskTail_cold {v : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (vp : v.pc = 0x4170#64) (v1 : v.getReg .x1 = 0x43a8#64)
    (v5 : v.getReg .x5 = BitVec.ofNat 64 t) (v6 : v.getReg .x6 = BitVec.ofNat 64 ((r - 2) % 4))
    (few : ¬ smRest r < 2) :
    ∃ z n, n ≤ 12 ∧ ColdSteps v n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs v z ∧
      (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st2 := sblkC 6 7 ma2 rfl (by decide) v vp (by simp [Result.obligsSafe, ma2.res, Oblig.allSafe])
  set w := ma2.res.toState v with hw
  have wr : RegsPreserved maskRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wp : w.pc = if smRest r = 3 then 0x418c#64 else 0x4198#64 := by
    simp only [hw, Result.toState_pc, ma2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w1 := (wr .x1 (by decide)).trans v1
  have w5 : w.getReg .x5 = BitVec.ofNat 64 t := v5
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 t) := by
    simp only [hw, Result.toState_getReg, ma2.res, RegFile.get, E.eval, BinOp.eval, v5]; rfl
  clear_value w
  split at wp
  · rename_i h
    have sl := sblkC 13 5 ma3 rfl (by decide) w wp (by simp [Result.obligsSafe, ma3.res, Oblig.allSafe])
    refine ⟨_, 12, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma3.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma3.res, E.eval, BinOp.eval, w1]; rfl
    · simp only [Result.toState_getReg, ma3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h]
      exact (maskDigits t ht).2
  · rename_i h
    have sl := sblkC 16 2 ma4 rfl (by decide) w wp (by simp [Result.obligsSafe, ma4.res, Oblig.allSafe])
    refine ⟨_, 9, by decide, st2.trans sl, ?_, maskJoin wr (resRegs rfl w),
      fun z => (resMem (r := ma4.res) rfl w z).trans (wm z), ?_⟩
    · simp only [Result.toState_pc, ma4.res, E.eval, BinOp.eval, w1]; rfl
    · have h2 : smRest r = 2 := by unfold smRest at *; omega
      simp only [Result.toState_getReg, ma4.res, RegFile.get, E.eval, BinOp.eval, w7, h2]
      exact (maskDigits t ht).1

theorem maskMid_cold {u : MachineState} {r t : Nat} (hr : r < 15) (ht : t < 512)
    (up : u.pc = 0x4164#64) (u1 : u.getReg .x1 = 0x43a8#64)
    (u5 : u.getReg .x5 = BitVec.ofNat 64 t) (u6 : u.getReg .x6 = BitVec.ofNat 64 (r - 2)) :
    ∃ z n, n ≤ 15 ∧ ColdSteps u n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs u z ∧
      (∀ a, z.getMem a = u.getMem a) ∧ z.getReg .x5 = flag (decide (smAhead t (smRest r) < 2)) := by
  have st1 := sblkC 3 3 ma1 rfl (by decide) u up (by simp [Result.obligsSafe, ma1.res, Oblig.allSafe])
  set v := ma1.res.toState u with hv
  have vr : RegsPreserved maskRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vp : v.pc = if smRest r < 2 then 0x41a0#64 else 0x4170#64 := by
    simp only [hv, Result.toState_pc, ma1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v1 := (vr .x1 (by decide)).trans u1
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have sy := sblkC 18 2 ma5 rfl (by decide) v vp (by simp [Result.obligsSafe, ma5.res, Oblig.allSafe])
    refine ⟨_, 5, by decide, st1.trans sy, ?_, maskJoin vr (resRegs rfl v),
      fun z => (resMem (r := ma5.res) rfl v z).trans (vm z), ?_⟩
    · simp only [Result.toState_pc, ma5.res, E.eval, BinOp.eval, v1]; rfl
    · rw [decide_eq_true (maskFew t _ few)]; rfl
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 ((r - 2) % 4) := by
    simp only [hv, Result.toState_getReg, ma1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have v5 : v.getReg .x5 = BitVec.ofNat 64 t := u5
  clear_value v
  obtain ⟨z, n, hn, st, zp, zr, zm, z5⟩ := maskTail_cold hr ht vp v1 v5 v6 few
  exact ⟨z, 3 + n, by omega, st1.trans st, zp, maskJoin vr zr, fun a => (zm a).trans (vm a), z5⟩

theorem maskRun_cold {s : MachineState} {r t : Nat} (hr : r < 15) (hne : r ≠ 1) (ht : t < 512)
    (pc : s.pc = 0x4158#64) (ra : s.getReg .x1 = 0x43a8#64)
    (x5 : 2 ≤ r → r < 14 → s.getReg .x5 = BitVec.ofNat 64 t)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 r) :
    ∃ z n, n ≤ 18 ∧ ColdSteps s n n z ∧ z.pc = 0x43a8#64 ∧ RegsPreserved maskRegs s z ∧
      (∀ a, z.getMem a = s.getMem a) ∧ z.getReg .x5 = flag (smMasked r t) := by
  have st := sblkC 0 3 ma0 rfl (by decide) s pc (by simp [Result.obligsSafe, ma0.res, Oblig.allSafe])
  set u := ma0.res.toState s with hu
  have ur : RegsPreserved maskRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x4164#64 else 0x41a8#64 := by
    simp only [hu, Result.toState_pc, ma0.res, E.eval, BinOp.eval, CmpOp.eval, x6]
    clear * - hr; revert r; decide +kernel
  have u1 := (ur .x1 (by decide)).trans ra
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    rw [if_neg mid] at up
    have sn := sblkC 20 2 ma6 rfl (by decide) u up (by simp [Result.obligsSafe, ma6.res, Oblig.allSafe])
    refine ⟨_, 5, by decide, st.trans sn, ?_, maskJoin ur (resRegs rfl u), fun z => (resMem (r := ma6.res) rfl u z).trans (um z), ?_⟩
    · simp only [Result.toState_pc, ma6.res, E.eval, BinOp.eval, u1]; rfl
    · rw [show smMasked r t = false from Bool.eq_false_iff.mpr (fun h => mid ⟨by have := (smMasked_round h).1; omega, (smMasked_round h).2⟩)]
      rfl
  rw [if_pos mid] at up
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (r - 2) := by
    simp only [hu, Result.toState_getReg, ma0.res, RegFile.get, E.eval, BinOp.eval, x6]
    rw [show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have u5 : u.getReg .x5 = BitVec.ofNat 64 t := x5 mid.1 mid.2
  clear_value u
  obtain ⟨z, n, hn, st1, zp, zr, zm, z5⟩ := maskMid_cold hr ht up u1 u5 u6
  refine ⟨z, 3 + n, by omega, st.trans st1, zp, maskJoin ur zr, fun a => (zm a).trans (um a), ?_⟩
  rw [show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, hne, mid.1, mid.2]]; exact z5

/-! ### Cold synthesis (`synRun_cold`) -/

theorem synRun_cold (hsf : VM_HI ≤ e.sp.toNat) {pa pb : Word} (lowA : pa.toNat < 0x620000) (lowB : pb.toNat < 0x620000)
    (okA : SafeReadable pa) (okB : SafeReadable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x4240#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = pa) (h11 : s.getReg .x11 = pb)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s pa a) (mb : Raw s pb b) :
    ∃ t, ColdSteps s 137 182 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkC 58 4 save1 rfl (by decide) s pc (by
    simp only [Result.obligsSafe, save1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp]
    exact ⟨e.slotSafe hsf (k := 24) (by decide) (by decide), e.slotSafe hsf (k := 16) (by decide) (by decide),
      e.slotSafe hsf (k := 8) (by decide) (by decide)⟩)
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
  have up : u.pc = 0x41b0#64 := rfl
  have u1 : u.getReg .x1 = 0x4250#64 := rfl
  have u10 : u.getReg .x10 = pa := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun_cold up u10 okA ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblkC 62 7 save2 rfl (by decide) v (vp.trans rfl) (by
    simp only [Result.obligsSafe, save2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v2]
    exact ⟨e.slotSafe hsf (k := 16) (by decide) (by decide), e.slotSafe hsf (k := 64) (by decide) (by decide),
      e.slotSafe hsf (k := 56) (by decide) (by decide), e.slotSafe hsf (k := 48) (by decide) (by decide),
      e.slotSafe hsf (k := 40) (by decide) (by decide), e.slotSafe hsf (k := 32) (by decide) (by decide)⟩)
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
  have wp : w.pc = 0x41b0#64 := rfl
  have w1 : w.getReg .x1 = 0x426c#64 := rfl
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
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRun_cold wp w10 okB (keepOut sw lowB mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i, l, m, h, q, r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, st4, tp, tr, tm, tn⟩ := accumRun_cold hsf hj (xp.trans rfl) x2 xs xx xy
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  exact ⟨t, (((st.trans st1).trans st2).trans st3).trans st4, by rw [tp, xm, ws.1],
    join (join (join (join ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

/-! ### Hybrid raw lane, batch, fill, group, row, and pass -/

def laneKHyb (r : Nat) (b : Bool) : Nat := (if r = 1 then 713 else 566) + (if b then 1215 else 507)

theorem queryArgs_cold (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u k, k ≤ (if r = 1 then 31 else 24) ∧ ColdSteps s k k u ∧ u.pc = SG_PC_hash_merge_m ∧ u.getReg .x1 = 0x440c#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t % 2 ^ roundL r) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwnerAt r t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht; have hs := i.hs; have hr := i.hr
  have st := symRun_cold_sound qJ img.at152 s pc trivial
  have su := rblkC img 20 3 qTest rfl (by decide) _ (show (qJ.res.toState s).pc = _ from rfl) trivial
  let u := qTest.res.toState (qJ.res.toState s)
  have fu : Fr callerClob [] s u := (frR (r := qJ.res) rfl rfl _).trans (frR rfl rfl _)
  have pu : u.pc = if r = 1 then 0x4b78#64 else 0x43bc#64 := by
    ev [u, qTest.res, qJ.res, i.h22]
    clear * - hr; revert r; decide +kernel
  have h8 : u.getReg .x8 = W src := i.h8
  have h20 : u.getReg .x20 = W t := i.h20
  have h22 : u.getReg .x22 = W r := i.h22
  have h24 : u.getReg .x24 = W j := x24
  have h5 : u.getReg .x5 = W t <<< 6 := by ev [u, qTest.res, qJ.res, i.h20]
  have hpos : u.getMem 0x10e0#64 = W pos := i.posW
  have l : Nd u (src + 64 * (t % 512)) p.1 := ⟨i.l.1, i.l.2.1, i.l.2.2⟩
  have h : Nd u (src + 64 * (t % 512) + 32) p.2 := ⟨i.h.1, i.h.2.1, i.h.2.2⟩
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pu
    have m : W t &&& 511#64 = W (t % 512) := by
      have hh := bv_and_mask_eq (W t) 9 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh
    have sv := rblkC img 23 26 queryOne rfl (by decide) u pu (by
      evS [queryOne.res, h8, h20, m, W, shl_nat, bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | decide | exact sav8Lo (by omega) (by omega))
    have sw := sblkC 172 1 qCall rfl (by decide) (queryOne.res.toState u) rfl trivial
    refine ⟨_, 31, by decide, ((st.trans su).trans sv).trans sw, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      (fu.trans (frR (r := queryOne.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    · have lf : W t &&& 15#64 = W (t % 16) := by
        have hh := bv_and_mask_eq (W t) 4 (by decide)
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hh
      ev [qCall.res, queryOne.res, h20, h22, lf]
      exact hdr0 (k := 4) (r := 1) (j := t % 16) (by decide) (by omega) (by omega)
    · have ow : ((W (t % 512) >>> 4) + (W j <<< 5)) + ((W t >>> 9) <<< 8) = W (smOwnerAt 1 t j) := by
        rw [shr_nat 4 (by omega), shr_nat 9 (by omega), shl_nat, shl_nat, bv_ofNat_add, bv_ofNat_add]
        simp only [smOwnerAt, if_true, W]; apply congrArg (BitVec.ofNat 64); omega
      ev [qCall.res, queryOne.res, h20, h24, m, ow]
      change u.getMem 0x10e0#64 ||| W (smOwnerAt 1 t j) <<< 48 = _
      rw [hpos]
      exact FtsVerP.word1 _ _ i.hp (by simp only [smOwnerAt, if_true]; omega)
    all_goals ev [qCall.res, queryOne.res, h8, h20, m, W, shl_nat, bv_ofNat_add]
    exact l.w0 (by omega)
    exact l.w1 (by omega)
    exact l.w2 (by omega)
    exact h.w0 (by omega)
    exact h.w1 (by omega)
    exact h.w2 (by omega)
  rw [if_neg one] at pu
  have small := i.small one
  rw [Nat.mod_eq_of_lt small] at l h
  have sv := sblkC 153 20 queryB rfl (by decide) u pu (by
    evS [queryB.res, h8, h5, W, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | decide | exact sav8Lo (by omega) (by omega))
  rw [show roundL r = 3 by simp [roundL, hr, show ¬ r < 2 by have := i.lo; omega], smOwnerAt, if_neg one]
  refine ⟨_, 24, by simp [one], (st.trans su).trans sv, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fu.trans (frR rfl rfl _)⟩
  · have m : W t &&& 7#64 = W (t % 8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4 * 256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [queryB.res, h20, h22, m, d]
    exact hdr0 (k := 4) (j := t % 8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; apply congrArg (BitVec.ofNat 64); omega
    have hw : W pos ||| W (smOwner t j) <<< 48 = W (bgsWord1 pos 0 (smOwner t j)) :=
      FtsVerP.word1 pos (smOwner t j) i.hp (by clear * - small hj; unfold smOwner; omega)
    ev [queryB.res, h24, h20, ow]
    change u.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [hpos, if_neg one]
    exact hw
  all_goals ev [queryB.res, h8, h5, W, shl_nat, bv_ofNat_add]
  exact l.w0 (by omega)
  exact l.w1 (by omega)
  exact l.w2 (by omega)
  exact h.w0 (by omega)
  exact h.w1 (by omega)
  exact h.w2 (by omega)

theorem queryRun_hyb (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    TRun s (ask pos r t p j) (if r = 1 then 713 else 566) 1 fun u a => u.pc = 0x440c#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u, k, hk, st, up, u1, h10, h11, l, h, f⟩ := queryArgs_cold img i pc hj x24
  have hK : 21 * k + 62 ≤ (if r = 1 then 713 else 566) := by split_ifs at hk ⊢ <;> omega
  refine (TRun.steps (c := 21 * k) st le_rfl (by omega) (K := 62) (B := 1)
    (P := fun u a => u.pc = 0x440c#64 ∧ Raw u ADDR_HOUT a ∧ u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u) ?_).mono
    hK le_rfl fun _ _ h => h
  refine (TopRun.of_hybRun (hyb_hash_merge_m u up KIND_BGS_LEAF r _ _ 0 p.1 p.2 h10 h11
    l.1 l.2.1 l.2.2 h.1 h.2.1 h.2.2)).conseq le_rfl ?_
  rintro v a c ⟨hret, w0, w1, w2, w3, x12, hcy, hbl, _⟩ _
  exact ⟨⟨by rw [hret.1, u1]; rfl, ⟨w0, w1, w2, w3⟩, x12, (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
    ⟨hret.2.1.mono (by decide), hret.2.2⟩⟩, by rw [hbl]; omega, hbl.le⟩

theorem copyRun_cold {a : BitVec 256} (pc : s.pc = 0x441c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, ColdSteps s 48 66 u ∧ u.pc = 0x444c#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j, temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27, x24, shl_nat, bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x620000 := by unfold temp; omega
  have lo : 0x610000 ≤ temp j := by unfold temp; omega
  have al : temp j % 8 = 0 := by unfold temp; omega
  have st := sblkC 177 12 copyB rfl (by decide) s pc (by
    evS [copyB.res, x12, ad, W, bv_ofNat_add, ADDR_HOUT]
    repeat' apply And.intro
    all_goals first | decide | exact sav8Lo (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega))
  set u := copyB.res.toState s with hu
  have ur : RegsPreserved callerClob s u := resRegs rfl s
  have um : MemEqOutside [(temp j, temp j + 32)] s u := by
    intro z hz
    have hz := hz _ (List.mem_singleton_self _)
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [copyB.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> ev [ad, W, bv_ofNat_add] <;> intro eq <;>
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at hz <;> simp only at hz <;> omega
  have ua : Raw u ADDR_HOUT a := ⟨(um _ (by simp [ADDR_HOUT]; omega)).trans h.w0,
    (um _ (by simp [ADDR_HOUT]; omega)).trans h.w1, (um _ (by simp [ADDR_HOUT]; omega)).trans h.w2,
    (um _ (by simp [ADDR_HOUT]; omega)).trans h.w3⟩
  have saved : Raw u (W (temp j)) a := by
    constructor <;> simp [hu, Result.toState_getMem, copyB.res, memEval, Addr.eval, E.eval, BinOp.eval,
      x12, ad, h.w0, h.w1, h.w2, h.w3, BitVec.add_right_inj]
  have up : u.pc = 0x41b0#64 := rfl
  have u1 : u.getReg .x1 = 0x444c#64 := rfl
  have u10 : u.getReg .x10 = ADDR_HOUT := by ev [hu, copyB.res, x12, BitVec.add_zero]
  clear_value u
  obtain ⟨v, sv, pv, rv, mv, hx, _⟩ := redRun_cold up u10 safeReadable_hout ua
  exact ⟨_, st.trans sv, by rw [pv, u1]; rfl, toNode (hx.trans (sm_red a).1),
    ⟨(mv _).trans saved.w0, (mv _).trans saved.w1, (mv _).trans saved.w2, (mv _).trans saved.w3⟩,
    ur.trans rv (by decide) (by decide), um.trans (memAll mv)⟩

theorem reduceRun_cold {b : Bool} {a : BitVec 256} (pc : s.pc = 0x440c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0x610000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u k c, 21 * k ≤ (if b then 1047 else 339) ∧ 20 * k + c ≤ (if b then 1047 else 339) ∧ ColdSteps s k c u ∧ u.pc = 0x444c#64 ∧
      NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j, temp j + 32)] s u := by
  have st := sblkC 173 1 chooseB rfl (by decide) s pc trivial
  have f : Fr callerClob [(temp j, temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x441c#64 else 0x4410#64 := by
    ev [chooseB.res, x26]; cases b <;> rfl
  cases b
  · have st' := sblkC 174 2 chainB rfl (by decide) _ p trivial
    let u := chainB.res.toState (chooseB.res.toState s)
    have hu : HoutAt u a := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [h.w0, h.w1, h.w2, h.w3]
    obtain ⟨v, sv, pv, nv, fv⟩ := c1Call_cold (s := u) rfl (R := 0x4418#64) (by ev [u, chainB.res]; decide) rfl hu
    have sw := sblkC 176 1 jumpB rfl (by decide) v pv trivial
    have fu : Fr callerClob [(temp j, temp j + 32)] s u := f.trans (frR rfl rfl _)
    exact ⟨_, 16, 19, by decide, by decide, ((st.trans st').trans sv).trans sw, rfl, nv, (fun hx => absurd hx (by decide)),
      (fu.trans (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))).trans (frR (r := jumpB.res) rfl rfl _)⟩
  · obtain ⟨v, sv, pv, nv, av, fv⟩ := copyRun_cold (s := chooseB.res.toState s) p hj x24 x27 x12
      (show Raw _ _ a from ⟨h.w0, h.w1, h.w2, h.w3⟩)
    exact ⟨_, 49, 67, by decide, by decide, st.trans sv, pv, nv, fun _ => av, f.trans fv⟩

theorem storeRun_cold {nd : Node} (ht : t < 1024) (hj : j < 8)
    (pc : s.pc = 0x444c#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, ColdSteps s 8 8 u ∧ u.pc = (if j + 1 < 8 then 0x43b8#64 else 0x446c#64) ∧
      u.getReg .x24 = W (j + 1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j, slot t j + 24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
  have hm := store3 (s := s) (t := storeB.res.toState s) (a := slot t j) (nd := nd)
    (fun _ => rfl) (by unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega) h.1 h.2.1 h.2.2
  have st := sblkC 189 8 storeB rfl (by decide) s pc (by
    evS [storeB.res, x24, x25, W, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega))
  refine ⟨_, st, ?_, ?_, hm.1, resRegs rfl s, hm.2⟩
  · ev [storeB.res, x24]; clear * - hj; revert j; decide +kernel
  · ev [storeB.res, x24, W, bv_ofNat_add]

theorem laneRun_hyb (img : RowImage) {b : Bool} {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    TRun s (ask pos r t p j) (laneKHyb r b) 1 fun v a =>
      v.pc = (if j + 1 < 8 then 0x43b8#64 else 0x446c#64) ∧ v.getReg .x24 = W (j + 1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  rw [← bind_pure (ask pos r t p j)]
  unfold laneKHyb
  refine TRun.bind (queryRun_hyb img i pc hj x24) (K' := if b then 1215 else 507) (B' := 0) ?_
  rintro u a ⟨pu, au, u12, fu⟩
  obtain ⟨v, k, c, hk, hc, sv, pv, nv, av, fv⟩ := reduceRun_cold pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au
  obtain ⟨w, sw, pw, w24, nw, fw⟩ := storeRun_cold i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (TRun.steps (c := if b then 1215 else 507) (sv.trans sw) (by split_ifs at hk ⊢ <;> omega) (by split_ifs at hc ⊢ <;> omega) (TRun.ret (P := fun w a =>
    w.pc = (if j + 1 < 8 then 0x43b8#64 else 0x446c#64) ∧ w.getReg .x24 = W (j + 1) ∧
    Nd w (slot t j) (laneNode b a) ∧ (b → Raw w (W (temp j)) a) ∧ Fr rc (laneR t j) s w)
    (a := a) ⟨pw, w24, nw, fun hb => ?_, ?_⟩)).mono (by omega) le_rfl fun _ _ h => h
  · have := i.ht
    exact rawFrame (av hb) fw.2 (by unfold temp; omega) (by simp [temp, slot, base]; omega)
  · exact ((fu.weaken (by decide) (by simp [FtsOwn.Sub, laneR])).trans
      (fv.weaken (by decide) (by simp [FtsOwn.Sub, laneR]))).trans
      (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub, laneR]))

theorem batch_hyb (img : RowImage) {b : Bool} {p : Node × Node} (n : Nat) (i : InputAt s pos r src t p)
    (hn : j + n = 8) (pc : s.pc = rawPC j) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    TRun s (seqM (ask pos r t p) n j) (n * laneKHyb r b) n fun u as =>
      u.pc = 0x446c#64 ∧ Fr rc (batchR t j) s u ∧ as.length = n ∧
      ∀ k < n, Nd u (slot t (j + k)) (laneNode b (as.getD k 0)) ∧
        (b → Raw u (W (temp (j + k))) (as.getD k 0)) := by
  induction n generalizing s j with
  | zero =>
    rw [seqM, Nat.zero_mul]
    exact TRun.ret ⟨by simpa [rawPC, show j = 8 by omega] using pc, Fr.refl _ _ _, rfl, fun _ h => by omega⟩
  | succ n ih =>
    have hj : j < 8 := by omega
    have ht := i.ht
    rw [rawPC, if_pos hj] at pc
    rw [seqM, Nat.succ_mul, Nat.add_comm (n * laneKHyb r b), Nat.add_comm n 1]
    refine TRun.bind (laneRun_hyb img i pc hj x24 x26) (K' := n * laneKHyb r b) (B' := n) ?_
    rintro u a ⟨pu, u24, nu, au, fu⟩
    have h := ih (inputNext i hj fu) (by omega) pu u24 ((fu.1 _ (by decide)).trans x26)
    refine TRun.bind h (K' := 0) (B' := 0) ?_
    rintro v as ⟨pv, fv, hl, arr⟩
    obtain ⟨hs, hs'⟩ := batchSub t j hj
    refine TRun.ret ⟨pv, (fu.weaken (fun _ h => h) hs).trans (fv.weaken (fun _ h => h) hs'), by simp [hl, Nat.add_comm], ?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [List.getD_cons_zero, Nat.add_zero]
      exact ⟨nu.frame fv.2 (by unfold slot base; omega) (by simp [batchR, hbR, slot, base, temp]; omega),
        fun hb => rawFrame (au hb) fv.2 (by unfold temp; omega) (by simp [batchR, hbR, slot, base, temp]; omega)⟩
    | succ k =>
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using arr k (by omega)

theorem prepRun_cold (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0x610000) :
    ∃ u, ColdSteps s 4 4 u ∧ u.pc = 0x4240#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, sblkC 198 4 prep0 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep0.res, x27] <;> rfl
  · refine ⟨_, sblkC 205 4 prep1 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep1.res, x27] <;> rfl
  · refine ⟨_, sblkC 212 4 prep2 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep2.res, x27] <;> rfl

theorem putRun_cold {nd : Node} (ht : t < 1024) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, ColdSteps s 3 3 u ∧ u.pc = fillPC (j + 1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j, slot t j + 24)] s u := by
  have hb : base t ≤ 0xf0000 ∧ base t % 8 = 0 := by unfold base; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have hm := store3 (s := s) (t := put0.res.toState s) (a := slot t 0) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add]) (by ev [x25, W, bv_ofNat_add]; rfl)
      (by ev [x25, W, bv_ofNat_add]; rfl) h.1 h.2.1 h.2.2
    refine ⟨_, sblkC 202 3 put0 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    evS [put0.res, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · have hm := store3 (s := s) (t := put1.res.toState s) (a := slot t 1) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add]) (by ev [x25, W, bv_ofNat_add])
      (by ev [x25, W, bv_ofNat_add]) h.1 h.2.1 h.2.2
    refine ⟨_, sblkC 209 3 put1 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    evS [put1.res, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · have hm := store3 (s := s) (t := put2.res.toState s) (a := slot t 2) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add]) (by ev [x25, W, bv_ofNat_add])
      (by ev [x25, W, bv_ofNat_add]) h.1 h.2.1 h.2.2
    refine ⟨_, sblkC 216 3 put2 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    evS [put2.res, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)

theorem fillStep_cold (hsf : VM_HI ≤ e.sp.toNat) {h : Nat → BitVec 256} (ht : t < 1024) (hj : j < 3) (f : Fill e t h j s) :
    ∃ u, ColdSteps s 144 189 u ∧ Fill e t h (j + 1) u ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u, su, pu, u1, u10, u11, u12, fu⟩ := prepRun_cold hj f.pc f.x27
  obtain ⟨al, ah, bl, bh, _⟩ := smFst_snd j
  have low : ∀ k < 8, (W (temp k)).toNat < 0x620000 := by
    intro k hk; unfold W temp; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨v, sv, pv, rv, mv, nv⟩ := synRun_cold hsf (low _ ah) (low _ bh) (safeReadable_temp _ ah) (safeReadable_temp _ bh)
    hj pu ((fu.1 _ (by decide)).trans f.sp) u10 u11 u12
    (rawFrame (f.raw _ al ah) fu.2 (by unfold temp; omega) (by simp))
    (rawFrame (f.raw _ bl bh) fu.2 (by unfold temp; omega) (by simp))
  rw [u1] at pv
  have ra : retPC j &&& ~~~1#64 = retPC j := by clear * - hj; revert j; decide +kernel
  obtain ⟨w, sw, pw, nw, fw⟩ := putRun_cold ht hj (pv.trans ra)
    ((rv _ (by decide)).trans ((fu.1 _ (by decide)).trans f.x25)) nv
  have fv : Fr callerClob (scratch e) s v :=
    (fu.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans ⟨rv.mono (by decide), mv⟩
  have F : Fr callerClob (fillR e t) s w :=
    (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub, fillR, scratch])).trans
      (fw.weaken (fun _ h => h) (by
        intro a ha; rw [List.mem_singleton] at ha; subst a
        exact ⟨(base t, slot t 3), by simp [fillR], by simp [slot], by simp only [slot]; omega⟩))
  have := e.lo
  refine ⟨w, (su.trans sv).trans sw, ⟨pw, (F.1 _ (by decide)).trans f.sp, (F.1 _ (by decide)).trans f.x25,
    (F.1 _ (by decide)).trans f.x27, ?_, ?_⟩, F⟩
  · intro k kl kh
    exact rawFrame (f.raw k kl kh) F.2 (by unfold temp; omega)
      (by simp [fillR, scratch, temp, base, slot]; omega)
  · intro k kh hk
    by_cases hkj : k = j
    · subst k; rw [smValue, if_pos hj]; exact nw
    · exact ((f.nodes k kh (by omega)).frame fv.2 (by unfold slot base; omega)
        (by simp [scratch, slot, base]; omega)).frame fw.2 (by unfold slot base; omega)
        (by simp [slot]; omega)

theorem fillRun_cold (hsf : VM_HI ≤ e.sp.toNat) {h : Nat → BitVec 256} (ht : t < 1024) (f : Fill e t h 0 s) :
    ∃ u, ColdSteps s 432 567 u ∧ u.pc = 0x44c4#64 ∧
      (∀ j < 8, Nd u (slot t j) (smValue h j)) ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u, su, hu, fu⟩ := fillStep_cold hsf ht (by decide) f
  obtain ⟨v, sv, hv, fv⟩ := fillStep_cold hsf ht (by decide) hu
  obtain ⟨w, sw, hw, fw⟩ := fillStep_cold hsf ht (by decide) hv
  exact ⟨w, (su.trans sv).trans sw, hw.pc, fun j hj => hw.nodes j hj (by omega), (fu.trans fv).trans fw⟩

theorem startGroup_cold (img : RowImage) {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x439c#64) :
    ∃ u k, k ≤ startK r ∧ ColdSteps s k k u ∧ u.pc = 0x43b8#64 ∧
      u.getReg .x24 = W (if smMasked r (t % 512) then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r (t % 512)) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have sj := symRun_cold_sound mJ img.at145 s pc trivial
  have st := rblkC img 14 3 mTest rfl (by decide) (mJ.res.toState s) rfl trivial
  let a := mTest.res.toState (mJ.res.toState s)
  have hr := i.hr
  have pa : a.pc = if r = 1 then 0x4b60#64 else 0x43a0#64 := by
    ev [a, mTest.res, mJ.res, i.h22]; clear * - hr; revert r; decide +kernel
  have fa : Fr gc [] s a := (frR (r := mJ.res) rfl rfl _).trans (frR rfl rfl _)
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp, i.hr, i.lo, i.ht, i.small, i.hs, (f.1 _ (by decide)).trans i.h8, (f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22, (f.1 _ (by decide)).trans i.h25, (f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1, (f.2 _ (by simp)).trans i.l.2.1, (f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1, (f.2 _ (by simp)).trans i.h.2.1, (f.2 _ (by simp)).trans i.h.2.2⟩⟩
  by_cases one : r = 1
  · subst r
    rw [if_pos rfl] at pa
    have sb := rblkC img 17 3 mOne rfl (by decide) a pa trivial
    have fb := fa.trans (frR (r := mOne.res) rfl rfl _)
    rw [show smMasked 1 (t % 512) = true by simp [smMasked]]
    exact ⟨_, 7, le_rfl, (sj.trans st).trans sb, rfl, rfl, rfl, keep _ fb, fb⟩
  rw [if_neg one] at pa
  have small := i.small one
  rw [Nat.mod_eq_of_lt small, startK, if_neg one]
  have sb := sblkC 146 2 maskB rfl (by decide) a pa trivial
  have front := (sj.trans st).trans sb
  obtain ⟨v, n, hn, sv, pv, rv, mv, v5⟩ := maskRun_cold (s := maskB.res.toState a) (r := r)
    (by omega) one small rfl rfl (fun _ _ => by ev [maskB.res, a, mTest.res, mJ.res, BitVec.add_zero]; exact i.h20)
    (by ev [maskB.res, BitVec.add_zero]; exact i.h22)
  have sw := sblkC 148 3 flagB rfl (by decide) v pv trivial
  let w := flagB.res.toState v
  have pw : w.pc = if smMasked r t then 0x43b4#64 else 0x43b8#64 := by
    ev [w, flagB.res, v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := by ev [w, flagB.res, v5, BitVec.add_zero]
  have fw : Fr gc [] s w :=
    ((fa.trans (frR (r := maskB.res) rfl rfl _)).trans ⟨rv.mono (by decide), memAll mv⟩).trans (frR rfl rfl _)
  split at pw
  · rename_i h
    have sx := sblkC 151 1 threeB rfl (by decide) w pw trivial
    have fx := fw.trans (frR (r := threeB.res) rfl rfl _)
    rw [if_pos h]
    exact ⟨_, 6 + n + 3 + 1, by omega, ((front.trans sv).trans sw).trans sx, rfl, rfl, w26, keep _ fx, fx⟩
  · rename_i h
    rw [if_neg h]
    exact ⟨_, 6 + n + 3, by omega, (front.trans sv).trans sw, pw, rfl, w26, keep _ fw, fw⟩

def groupKHyb (r : Nat) (b : Bool) : Nat :=
  21 * startK r + if b then 5 * laneKHyb r true + 9228 else 8 * laneKHyb r false + 21

attribute [local irreducible] seqM FtsOwn.TRun

theorem groupRun_hyb (img : RowImage) (hsf : VM_HI ≤ e.sp.toNat) {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x439c#64) (sp : s.getReg .x2 = e.sp) :
    TRun s (ftsGroupM pos r t p) (groupKHyb r (smMasked r (t % 512))) (groupB r) (GroupOut e t s) := by
  obtain ⟨u, k, hk, su, pu, u24, u26, iu, fu⟩ := startGroup_cold img i pc
  have ht := i.ht
  refine (TRun.steps (c := 21 * startK r) su (by omega) (by omega)
    (K := groupKHyb r (smMasked r (t % 512)) - 21 * startK r) (B := groupB r) (P := GroupOut e t s) ?_).mono
    (by unfold groupKHyb; omega) le_rfl fun _ _ h => h
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  by_cases h : smMasked r (t % 512)
  · rw [ftsGroupM, if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    have hbatch := batch_hyb img (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine TRun.mono (P := GroupOut e t s) (K := 5 * laneKHyb r true + 9228) (B := 5 + 0) ?_
      (by simp [groupKHyb, h]) (by unfold groupB; split <;> decide) (fun _ _ h => h)
    refine TRun.bind hbatch (K' := 9228) (B' := 0) ?_
    rintro v as ⟨pv, fv, _, arr⟩
    have sw := sblkC 197 1 skipB rfl (by decide) v pv trivial
    let w := skipB.res.toState v
    have fw : Fr gc (groupR e t) s w :=
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _)
    let H := fun j => as.getD (j - 3) 0
    have hw : Fill e t H 0 w := by
      refine ⟨?_, (fw.1 _ (by decide)).trans sp, (fw.1 _ (by decide)).trans i.h25,
        (fw.1 _ (by decide)).trans i.h27, ?_, ?_⟩
      · ev [w, skipB.res, fv.1 .x26 (by decide), u26]; rfl
      · intro j lo hi
        have a := (arr (j - 3) (by omega)).2 rfl
        rw [show 3 + (j - 3) = j by omega] at a
        exact ⟨a.w0, a.w1, a.w2, a.w3⟩
      · intro j hi lo
        rw [smValue, if_neg (by omega)]
        have a := (arr (j - 3) (by omega)).1
        rw [show 3 + (j - 3) = j by omega] at a
        exact ⟨a.1, a.2.1, a.2.2⟩
    obtain ⟨z, sz, pz, az, fz⟩ := fillRun_cold hsf ht hw
    refine TRun.steps (c := 9228) (sw.trans sz) (by decide) (by decide) (K := 0) (TRun.ret ⟨pz,
      fw.trans (fz.weaken (by decide) fillGroup), ?_⟩)
    intro j hj
    rw [S2795.Red.getD_map_range _ _ hj]
    exact az j hj
  · rw [ordinaryEq _ _ _ _ h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    have ne : r ≠ 1 := by intro he; simp [he, smMasked] at h
    refine TRun.mono (P := GroupOut e t s) (K := 8 * laneKHyb r false + 21) (B := 8 + 0) ?_
      (by simp [groupKHyb, h]) (by simp [groupB, ne]) (fun _ _ h => h)
    refine TRun.bind (batch_hyb img (b := false) (j := 0) 8 iu rfl pu u24 u26) (K' := 21) (B' := 0) ?_
    rintro v as ⟨pv, fv, hl, arr⟩
    have sw := sblkC 197 1 skipB rfl (by decide) v pv trivial
    refine TRun.steps (c := 21) sw (by decide) (by decide) (K := 0) (TRun.ret ⟨?_,
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _), ?_⟩)
    · ev [skipB.res, fv.1 .x26 (by decide), u26]; rfl
    · intro j hj
      have a := (arr j hj).1
      rw [Nat.zero_add, ← List.getElem_eq_getD (h := by omega)] at a
      rw [← List.getElem_eq_getD (h := by simpa [hl] using hj), List.getElem_map]
      exact ⟨a.1, a.2.1, a.2.2⟩

theorem nextRun_cold {n : Nat} (hn : n ≤ 1024) (ht : t < n) (pc : s.pc = 0x44c4#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W n) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, ColdSteps s 3 3 u ∧ u.pc = loopPC n (t + 1) ∧ u.getReg .x20 = W (t + 1) ∧
      u.getReg .x25 = W (base (t + 1)) ∧ Fr loopC [] s u := by
  refine ⟨_, sblkC 219 3 nextB rfl (by decide) s pc trivial, ?_, ?_, ?_, frR rfl rfl _⟩
  · ev [nextB.res, x20, x21, W, bv_ofNat_add, ult_nat (show t + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq, loopPC]
  · ev [nextB.res, x20, W, bv_ofNat_add]
  · ev [nextB.res, x25, W, bv_ofNat_add]; congr 1

def loopKHyb (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, t => (groupKHyb r (smMasked r (t % 512)) + 63) + loopKHyb r m (t + 1)

private def loopKHybSum (K : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, i => K i + loopKHybSum K m (i + 1)

private theorem trun_seq_var {α : Type} {f : Nat → OracleComp HashSpec α} {K : Nat → Nat} {B n : Nat}
    (Inv : Nat → List α → MachineState → Prop)
    (step : ∀ i xs s, i < n → xs.length = i → Inv i xs s →
      TRun s (f i) (K i) B fun u a => Inv (i + 1) (xs ++ [a]) u) :
    ∀ m i xs s, i + m ≤ n → xs.length = i → Inv i xs s →
      TRun s (seqM f m i) (loopKHybSum K m i) (m * B) fun u ys => ys.length = m ∧ Inv (i + m) (xs ++ ys) u := by
  intro m; induction m with
  | zero =>
    intro i xs s _ _ hi
    rw [seqM, Nat.zero_mul]
    exact TRun.ret ⟨rfl, by simpa using hi⟩
  | succ m ih =>
    intro i xs s hle hl hi
    rw [seqM, Nat.succ_mul, Nat.add_comm (m * B)]
    refine TRun.bind (step i xs s (by omega) hl hi) (K' := loopKHybSum K m (i + 1)) (B' := m * B) ?_
    rintro u a hu
    refine TRun.bind (ih (i + 1) (xs ++ [a]) u (by omega) (by simp [hl]) hu) (K' := 0) (B' := 0) ?_
    rintro v ys ⟨hlen, hv⟩
    exact TRun.ret ⟨by simp [hlen, Nat.add_comm], by simpa [List.append_assoc, show i + 1 + m = i + (m + 1) by omega] using hv⟩

private theorem loopKHyb_eq_sum (r : Nat) : ∀ m t,
    loopKHyb r m t = loopKHybSum (fun i => groupKHyb r (smMasked r (i % 512)) + 63) m t
  | 0, _ => rfl
  | m + 1, t => congrArg _ (loopKHyb_eq_sum r m (t + 1))

private theorem loopKHyb_r1 : ∀ m t, loopKHyb 1 m t = m * (groupKHyb 1 true + 63)
  | 0, _ => rfl
  | m + 1, t => by
    simp only [loopKHyb, smMasked, true_or, decide_true, loopKHyb_r1 m (t + 1), Nat.succ_mul, Nat.add_comm]

theorem loopRun_hyb (img : RowImage) (hsf : VM_HI ≤ e.sp.toNat) {n : Nat} (hn : n ≤ 1024) (hn0 : 0 < n) (small : r ≠ 1 → n ≤ 512)
    (loR : 1 ≤ r) {tops : List (Node × Node)} (hp : pos < 2 ^ 40) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x439c#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W n) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0x610000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    TRun s (seqM (fun t => ftsGroupM pos r t (tops.getD (t % 512) 0)) n 0) (loopKHyb r n 0) (n * groupB r)
      fun u mg => mg.length = n ∧ Loop n e s n mg u := by
  have lo := e.lo
  rw [loopKHyb_eq_sum]
  simpa using trun_seq_var (K := fun t => groupKHyb r (smMasked r (t % 512)) + 63) (B := groupB r) (n := n)
    (Loop n e s) (fun t mg u ht hmg inv => by
      have f := inv.fr
      have pair := htp (t % 512) (by omega)
      have i : InputAt u pos r src t (tops.getD (t % 512) 0) := by
        refine ⟨hp, hr, loR, by omega, fun ne => by have := small ne; omega, hs, (f.1 _ (by decide)).trans x8, inv.h20, (f.1 _ (by decide)).trans x22, inv.h25,
          (f.1 _ (by decide)).trans x27, (f.2 _ ?_).trans posW,
          (nd_iff.mp pair.1).frame f.2 (by omega) ?_, (nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
          simp [loopR, hbR, scratch] <;> omega
      refine TRun.andThen (c := 63) (groupRun_hyb img hsf i (by rw [inv.pc, loopPC, if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_
      rintro v g ⟨pv, fv, gv⟩
      obtain ⟨w, sw, pw, w20, w25, fw⟩ := nextRun_cold hn ht pv ((fv.1 _ (by decide)).trans inv.h20)
        ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
      refine ⟨w, 3, 3, by decide, by decide, sw, pw, w20, w25, (f.trans (fv.weaken (by decide) (subLoop e (by omega)))).trans
        (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub])), ?_⟩
      intro i hi j hj
      rw [getD_push, hmg]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · rw [if_pos h]
        exact ((inv.row i h j hj).frame fv.2 (by unfold slot base; omega)
          (by simp [groupR, slot, base, hbR, temp, scratch]; omega)).frame fw.2 (by unfold slot base; omega) (by simp)
      · rw [if_neg (lt_irrefl _), if_pos rfl]
        exact (gv j hj).frame fw.2 (by unfold slot base; omega) (by simp))
    n 0 [] s (by omega) rfl ⟨by rw [loopPC, if_pos hn0]; exact pc, x20, x25, Fr.refl _ _ _, fun _ h => by omega⟩

theorem enterRun_cold (img : RowImage) (pc : s.pc = 0x4380#64) (sp : StackSignSafe s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), VM_HI ≤ e.sp.toNat ∧ ColdSteps s 7 7 u ∧ u.pc = 0x439c#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧ u.getReg .x25 = W (base 0) ∧ u.getReg .x27 = W 0x610000 ∧
      SavedRegs e s u ∧ Fr enterC [stk s 144] s u := by
  obtain ⟨al, lo, _⟩ := sp.stackMS
  have hvm := sp.2
  unfold MS_TAB_END at lo
  let e : Frame := ⟨W ((s.getReg .x2).toNat - 96), by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, by rw [bv_ofNat_toNat_of_lt (by omega)]; omega⟩
  have he : e.sp.toNat + 96 = (s.getReg .x2).toNat := by
    dsimp only [e, W]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsf : VM_HI ≤ e.sp.toNat := by omega
  have st := sblkC 138 1 downB rfl (by decide) s pc trivial
  let u := downB.res.toState s
  have x2 : u.getReg .x2 = e.sp := bv_add_neg_imm (sp := s.getReg .x2) (k := 96) (by omega)
  have sv := sblkC 139 5 saveB rfl (by decide) u rfl (by
    evS [saveB.res, x2]
    exact ⟨e.slotSafe hsf (k := 88) (by decide) (by decide), e.slotSafe hsf (k := 80) (by decide) (by decide),
      e.slotSafe hsf (k := 72) (by decide) (by decide), e.slotSafe hsf (k := 0) (by decide) (by decide)⟩)
  have sw := symRun_cold_sound tempB img.at144 (saveB.res.toState u) rfl trivial
  have f : RegsPreserved enterC s (saveB.res.toState u) :=
    (resRegs (clob := enterC) (r := downB.res) rfl s).trans
      (resRegs (clob := enterC) rfl u) (fun _ h => h) (fun _ h => h)
  refine ⟨e, _, hsf, (st.trans sv).trans sw, rfl, x2, he, rfl, rfl, ?_,
    f.trans (resRegs (clob := enterC) rfl _) (fun _ h => h) (fun _ h => h), ?_⟩
  · have eq : ∀ a : Word, e.sp = e.sp + a ↔ a = 0 := by simp
    constructor <;> simp [Result.toState_getMem, tempB.res, saveB.res, memEval, Addr.eval, E.eval, x2,
      BitVec.add_right_inj, eq] <;> rfl
  · have ne : ∀ a : Word, (∀ q ∈ [stk s 144], a.toNat < q.1 ∨ q.2 ≤ a.toNat) →
        ∀ k < 96, a ≠ e.sp + W k := by
      intro a ha k hk eq
      have ha := ha _ (List.mem_singleton_self _)
      rw [eq, e.slot hk] at ha
      simp only [stk] at ha
      omega
    intro a ha
    rw [resMem (r := tempB.res) rfl, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [saveB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, x2] <;> exact ne a ha _ (by decide)

theorem exitRun_cold (hsf : VM_HI ≤ e.sp.toNat) {n : Nat} {mg : List (List Node)} (hm : mg.length = n) (h : Loop n e u n mg v)
    (sp : u.getReg .x2 = e.sp) (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 144] s u) :
    ∃ w, ColdSteps v 6 6 w ∧ w.pc = 0x44e8#64 ∧ w.getReg .x20 = 0#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo
  have sv := sblkC 222 6 exitB rfl (by decide) v (by rw [h.pc, loopPC, if_neg (lt_irrefl _)]) (by
    evS [exitB.res, v2]
    exact ⟨e.slotSafe hsf (k := 88) (by decide) (by decide), e.slotSafe hsf (k := 80) (by decide) (by decide),
      e.slotSafe hsf (k := 72) (by decide) (by decide), e.slotSafe hsf (k := 0) (by decide) (by decide)⟩)
  have keep : ∀ k < 96, k = 0 ∨ 72 ≤ k → v.getMem (e.sp + W k) = u.getMem (e.sp + W k) := by
    intro k hk hk'
    apply h.fr.2
    rw [e.slot hk]
    simp [loopR, hbR, scratch]; omega
  have k0 : v.getMem e.sp = s.getReg .x24 := by
    have hh := keep 0 (by decide) (by decide)
    simp [W] at hh
    exact hh.trans save.x24
  have k1 := (keep 72 (by decide) (by decide)).trans save.x25
  have k2 := (keep 80 (by decide) (by decide)).trans save.x26
  have k3 := (keep 88 (by decide) (by decide)).trans save.x27
  have k4 : e.sp + 96#64 = s.getReg .x2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (96#64).toNat = 96 from rfl, he, Nat.mod_eq_of_lt (s.getReg .x2).isLt]
  let w := exitB.res.toState v
  have rw' : RegsPreserved [.x2, .x20, .x24, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨_, sv, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases h' : x ∈ [Reg.x2, .x24, .x25, .x26, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl <;> ev [exitB.res, v2, BitVec.add_zero]
      exacts [k4, k0, k1, k2, k3]
    have z : ∀ x ∉ passC, x ∉ [Reg.x2, .x24, .x25, .x26, .x27] →
        x ∉ [Reg.x2, .x20, .x24, .x25, .x26, .x27] ∧ x ∉ loopC ∧ x ∉ enterC := by
      intro y; simp only [passC, loopC, enterC, gc, rc, List.mem_cons, List.not_mem_nil]; tauto
    obtain ⟨a, b, c⟩ := z x hx h'
    exact (rw' x a).trans ((h.fr.1 x b).trans (f.1 x c))
  · intro a ha
    simp [passR, stk, hbR] at ha
    exact (h.fr.2 a (by simp [loopR, hbR, scratch]; omega)).trans
      (f.2 a (by simp [stk]; omega))
  · intro _ _ i hi j hj
    have nd := h.row i (by omega) j hj
    exact nd_iff.mpr ⟨nd.1, nd.2.1, nd.2.2⟩

theorem dispatch_cold (img : RowImage) (pc : s.pc = 0x436c#64) (hr : r < 15) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 5 ∧ ColdSteps s k k v ∧
      v.pc = (if r = 0 then 0x4b38#64 else if r = 14 then 0x4b44#64 else 0x4b28#64) ∧
      v.getReg .x20 = 0#64 ∧ Fr passC [] s v := by
  have a := sblkC 133 1 initB rfl (by decide) s pc trivial
  have b := symRun_cold_sound rowJ img.at134 (initB.res.toState s) rfl trivial
  have c := rblkC img 0 1 testZ rfl (by decide) (rowJ.res.toState (initB.res.toState s)) rfl trivial
  let u := testZ.res.toState (rowJ.res.toState (initB.res.toState s))
  have p : u.pc = if r = 0 then 0x4b38#64 else 0x4b20#64 := by
    ev [u, testZ.res, rowJ.res, initB.res, x22]; clear * - hr; revert r; decide +kernel
  have f : Fr passC [] s u := ((frR (r := initB.res) rfl rfl _).trans
    (frR (r := rowJ.res) rfl rfl _)).trans (frR rfl rfl _)
  split at p
  · rename_i h
    exact ⟨_, 3, by decide, (a.trans b).trans c, by rw [if_pos h]; exact p, rfl, f⟩
  · rename_i h
    have d := rblkC img 1 2 testD rfl (by decide) u p trivial
    refine ⟨_, 5, le_rfl, ((a.trans b).trans c).trans d, ?_, rfl, f.trans (frR rfl rfl _)⟩
    rw [if_neg h]
    ev [testD.res, (f.1 .x22 (by decide)).trans x22]
    clear * - hr; revert r; decide +kernel

theorem setCount_cold (img : RowImage) {U : Nat} (hr : r < 14) (lo : 1 ≤ r)
    (pc : s.pc = 0x4b28#64) (x21 : s.getReg .x21 = W (nOwners U r)) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 4 ∧ ColdSteps s k k v ∧ v.pc = 0x4380#64 ∧
      v.getReg .x21 = W (smGroups U r) ∧ Fr (.x21 :: callerClob) [] s v := by
  have a := rblkC img 3 2 testO rfl (by decide) s pc trivial
  let u := testO.res.toState s
  have p : u.pc = if r = 1 then 0x4b30#64 else 0x4380#64 := by
    ev [u, testO.res, x22]; clear * - hr; revert r; decide +kernel
  have f : Fr (.x21 :: callerClob) [] s u := frR rfl rfl _
  split at p
  · rename_i h
    have b := rblkC img 5 2 doubleB rfl (by decide) u p trivial
    refine ⟨_, 4, le_rfl, a.trans b, rfl, ?_, f.trans (frR rfl rfl _)⟩
    ev [doubleB.res, u, testO.res, x21, W, shl_nat, smGroups, h, if_true, Nat.mul_comm]
  · rename_i h
    exact ⟨_, 2, by decide, a, p, by rw [smGroups, if_neg h, if_pos (by omega)]; exact x21.trans (by simp [nOwners, h, show r ≠ 0 by omega]), f⟩

theorem restoreCount_cold (img : RowImage) {U : Nat} (hr : r < 14) (lo : 1 ≤ r)
    (pc : s.pc = 0x44e8#64) (x21 : s.getReg .x21 = W (smGroups U r)) (x22 : s.getReg .x22 = W r) :
    ∃ v k, k ≤ 5 ∧ ColdSteps s k k v ∧ v.pc = 0x2f4c#64 ∧
      v.getReg .x21 = W (nOwners U r) ∧ Fr (.x21 :: callerClob) [] s v := by
  have a := symRun_cold_sound backJ img.at228 s pc trivial
  have b := rblkC img 49 2 backT rfl (by decide) (backJ.res.toState s) rfl trivial
  let u := backT.res.toState (backJ.res.toState s)
  have p : u.pc = if r = 1 then 0x4be8#64 else 0x4bec#64 := by
    ev [u, backT.res, backJ.res, x22]; clear * - hr; revert r; decide +kernel
  have f : Fr (.x21 :: callerClob) [] s u :=
    (frR (r := backJ.res) rfl rfl _).trans (frR rfl rfl _)
  split at p
  · rename_i h
    have c := rblkC img 51 1 halfB rfl (by decide) u p trivial
    have d := rblkC img 52 1 doneB rfl (by decide) (halfB.res.toState u) rfl trivial
    refine ⟨_, 5, le_rfl, ((a.trans b).trans c).trans d, rfl, ?_,
      (f.trans (frR (r := halfB.res) rfl rfl _)).trans (frR rfl rfl _)⟩
    subst r
    rw [smGroups, if_pos rfl] at x21
    ev [doneB.res, halfB.res, u, backT.res, backJ.res, x21]
    have hn : nOwners U 1 ≤ 512 := by simp [nOwners]
    rw [shr_nat 1 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rename_i h
    have c := rblkC img 52 1 doneB rfl (by decide) u p trivial
    refine ⟨_, 4, by decide, (a.trans b).trans c, rfl, ?_, f.trans (frR rfl rfl _)⟩
    rw [smGroups, if_neg h, if_pos (by omega)] at x21
    exact x21.trans (by simp [nOwners, h, show r ≠ 0 by omega])

/-! ### Hybrid `seed_d` (`dStart_cold` + `dTurn_hyb` + `compact_cold` + interpreted row loop `row_step_cold`) -/

section SeedSetupHyb

open SeedD (Cells Nodes Outside Pair readPair storePair keep halves halves_length compact
  filterChanges allChanges ptr flag_eq)
open ShrincsGolfCandidate.S2769.Machine.Sr (ad ad8 ne' pcF pcT)

theorem dStart_cold {seed : BitVec 128} {pos : Nat} (pc : s.pc = SG_PC_seed_d) (x10 : s.getReg .x10 = W pos) (sk : SkSeedInMem s seed) :
    ∃ t, ColdSteps s 18 18 t ∧ DState t seed pos 0 ∧ Fr allChanges seedR s t := by
  have st := symRun_cold_sound dPre (CodeAt.sub codeAt_SG_seed_d 0 18 (by decide)) s pc (by
    simp [Result.obligsSafe, dPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  refine ⟨_, st, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, FtsVerP.resRegs rfl s, ?_⟩
  · exact x10
  · exact sk.1
  · exact sk.2
  · exact ⟨rfl, rfl, rfl, rfl⟩
  intro a ha
  have h := ha hbR (by simp [seedR])
  simp only [hbR] at h
  rw [Result.toState_getMem]
  refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
  simp only [dPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro he <;> rw [he] at h <;> simp only [Addr.eval] at h <;> revert h <;> decide

theorem dTurn_hyb {seed : BitVec 128} {pos i : Nat} {xs : List (BitVec 256)} (hp : pos < 2 ^ 40) (hi : i < D_CALLS)
    (len : xs.length = i) (inv : DLoop s seed pos i xs u) :
    TRun u (hQuery (wireBgsPrf pos 14 0 i seed)) 108 1
      fun t a => DLoop s seed pos (i + 1) (xs ++ [a]) t := by
  have g := inv.state
  have pc := g.pc
  rw [dPC, if_pos hi] at pc
  have st := symRun_cold_sound dStore (CodeAt.sub codeAt_SG_seed_d 18 1 (by decide)) u pc (by
    simp [Result.obligsSafe, dStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g.x10]; decide)
  let v := dStore.res.toState u
  have vp : v.pc = 0x4a2c#64 := rfl
  have vf : fetch signImage v = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_SG_seed_d 19 0x00000073#32 rfl v vp).trans decode_ecall
  have vm : ∀ a, a ≠ 0x1000#64 → v.getMem a = u.getMem a := by
    intro a ha
    simp [v, Result.toState_getMem, dStore.res, memEval, Addr.eval, E.eval, g.x10, ha, Ne.symm ha]
  have v0 : v.getMem 0x1000#64 = dHdr i := by
    simp [v, Result.toState_getMem, dStore.res, memEval, Addr.eval, E.eval, g.x10, g.x14]
  have v12 : v.getReg .x12 = W (dPtr i) := g.x12
  have bound : dPtr i + 32 ≤ 0x6107e0 := by unfold D_CALLS at hi; unfold dPtr; omega
  have va := hashArgumentsValid_of v 0x1000#64 _ 1 g.x10 g.x11 v12 le_rfl (by decide) (by decide)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold dPtr; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  have hsafe : SafeHash v := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [show v.getReg .x10 = 0x1000#64 from g.x10, show v.getReg .x11 = 64#64 from g.x11]; decide
    · rw [v12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega
  have hcold : ColdPC v.pc := by rw [vp]; unfold ColdPC; decide
  have q : hashInput v = wireBgsPrf pos 14 0 i seed := by
    unfold wireBgsPrf wirePrf
    rw [show bgsWord1 pos 0 0 = pos by simp [bgsWord1]; exact hp]
    apply hashInput_eq_mkQuery v 0x1000#64 1 le_rfl _ g.x10 g.x11 (by decide) (by decide)
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact (vm _ (by decide)).trans g.word
    · exact (vm _ (by decide)).trans g.low
    · exact (vm _ (by decide)).trans g.high
    · exact (vm _ (by decide)).trans g.pad.1
    · exact (vm _ (by decide)).trans g.pad.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.2
  have run : TRun v (hQuery (wireBgsPrf pos 14 0 i seed)) 24 1 (fun t a => t = writeHash v a) := by
    unfold TRun
    refine (TopRun.of_hash vf g.x5 va hsafe hcold q).conseq (by decide) ?_
    rintro z a c ⟨eq, _, hcy, hbl, _⟩ _
    have hq1 : (wireBgsPrf pos 14 0 i seed).blocks = 1 := rfl
    rw [hq1] at hcy hbl
    exact ⟨eq, by rw [hbl]; omega, by omega⟩
  refine TRun.steps (c := 21) st (by decide) (by decide) (K := 87) (TRun.andThen (c := 63) run ?_)
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = 0x4a30#64 := by rw [show z = _ from rfl, writeHash_pc, vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r => (writeHash_getReg v a r).trans (FtsVerP.resRegs (r := dStore.res) (clob := []) rfl u r (by simp))
  have back := symRun_cold_sound dBack (CodeAt.sub codeAt_SG_seed_d 20 3 (by decide)) z zp trivial
  let t := dBack.res.toState z
  have tm : ∀ x, t.getMem x = z.getMem x := FtsVerP.resMem rfl _
  have mem : ∀ x : Word, x ≠ 0x1000#64 → (x.toNat < dPtr i ∨ dPtr i + 32 ≤ x.toNat) →
      t.getMem x = u.getMem x := by
    intro x hx hn
    rw [tm, ← vm x hx]
    apply writeHash_getMem_ne
    all_goals rw [v12]; intro eq; rw [eq] at hn
    all_goals simp only [W, bv_ofNat_add, bv_ofNat_toNat_of_lt (show dPtr i < 2 ^ 64 by omega)] at hn
    all_goals try rw [bv_ofNat_toNat_of_lt (by omega)] at hn
    all_goals omega
  have buf : ∀ x : Word, 0x1008 ≤ x.toNat → x.toNat < 0x1040 → t.getMem x = u.getMem x :=
    fun x hx hx' => mem x (by intro eq; subst x; revert hx; decide) (by unfold dPtr; omega)
  refine ⟨t, 3, 3, by decide, by decide, back, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ev [t, dBack.res, rz, g.x12, g.x13, W, bv_ofNat_add, dPC, dPtr, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · exact (rz _).trans g.x5
  · exact (rz _).trans g.x10
  · exact (rz _).trans g.x11
  · ev [t, dBack.res, rz, g.x12, W, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); unfold dPtr; omega
  · exact (rz _).trans g.x13
  · ev [t, dBack.res, rz, g.x14, g.x15]
    clear * - hi; revert i; decide +kernel
  · exact (rz _).trans g.x15
  · exact (buf _ (by decide) (by decide)).trans g.word
  · exact (buf _ (by decide) (by decide)).trans g.low
  · exact (buf _ (by decide) (by decide)).trans g.high
  · exact ⟨(buf _ (by decide) (by decide)).trans g.pad.1, (buf _ (by decide) (by decide)).trans g.pad.2.1,
      (buf _ (by decide) (by decide)).trans g.pad.2.2.1, (buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩
  · refine cells_push (i := i) (inv.cells.frame ?_ ?_) (by rw [len]) ?_
    · rw [halves_length, len]; unfold MEMORY_BYTES; unfold D_CALLS at hi; omega
    · intro x l h
      rw [halves_length, len] at h
      exact mem x (by intro eq; subst x; revert l; decide) (by unfold dPtr; omega)
    · have h := writeHash_getMem_words v a
      rw [v12] at h
      exact cells_one ((tm _).trans h.1) ((tm _).trans h.2.1) ((tm _).trans h.2.2.1) ((tm _).trans h.2.2.2)
  · intro r hr
    exact (FtsVerP.resRegs (r := dBack.res) (clob := allChanges) rfl z r hr).trans
      ((rz _).trans (inv.frame.1 r hr))
  · intro x hx
    have h := hx hbR (by simp [seedR])
    have h' := hx (0x610000, 0x620000) (by simp [seedR])
    simp only [hbR] at h
    exact (mem x (by intro eq; subst x; revert h; decide) (by unfold dPtr at *; omega)).trans (inv.frame.2 x hx)

private structure CStp (n j : Nat) (cs : List Reg) (s t : MachineState) : Prop where
  run : ColdSteps s n n t
  pc : t.pc = ad SG_PC_seed_d j
  regs : RegsPreserved cs s t

private theorem CStp.keep {n j : Nat} {cs : List Reg} {s t : MachineState} (h : CStp n j cs s t) (r : Reg) (hr : r ∉ cs := by decide) :
    t.getReg r = s.getReg r := h.regs r hr

private theorem CStp.trans {n₁ n₂ j₁ j₂ : Nat} {cs₁ cs₂ : List Reg} {s u t : MachineState}
    (h₁ : CStp n₁ j₁ cs₁ s u) (h₂ : CStp n₂ j₂ cs₂ u t) (cs : List Reg)
    (sub₁ : ∀ r ∈ cs₁, r ∈ cs := by decide) (sub₂ : ∀ r ∈ cs₂, r ∈ cs := by decide) :
    CStp (n₁ + n₂) j₂ cs s t :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs sub₁ sub₂⟩

private theorem sd_sav {a : Nat} (ha : a % 8 = 0) (hi : a + 8 ≤ 0xfd0000) : safeAccessValid (ptr a) 8 = true :=
  sav8Lo ha hi

private theorem filter_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 25)
    (h0 : safeAccessValid (s.getReg .x10) 8 = true) (h8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true)
    (j0 : safeAccessValid (s.getReg .x11) 8 = true) (j8 : safeAccessValid (s.getReg .x11 + 8#64) 8 = true) :
    ∃ t, CStp 11 (if s.getReg .x10 + 16#64 = s.getReg .x13 then 36 else 25) filterChanges s t ∧
      t.getReg .x10 = s.getReg .x10 + 16#64 ∧
      t.getReg .x11 = s.getReg .x11 + (if keep (readPair s (s.getReg .x10)) then 16#64 else 0#64) ∧
      storePair s t (s.getReg .x11) (readPair s (s.getReg .x10)) := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dFilter rfl (CodeAt.sub codeAt_SG_seed_d 25 11 (by decide)) s hp (by
    simp only [Result.obligsSafe, SeedD.dFilter.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨j8, j0, h8, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, ?_, fun a => by
      simp only [SymState.toState_getMem, SeedD.dFilter.res, memEval, Addr.eval, E.eval, BitVec.add_zero, readPair]; rfl⟩
  · rw [SymState.toState_pc]; dsimp only [SeedD.dFilter.res, E.eval]
    exact pcF (by simp [CmpOp.eval, BinOp.eval]) rfl rfl
  · have eq (lo hi : Word) : SeedD.flag lo hi <<< 4 = if keep (lo, hi) then 16#64 else 0#64 := by
      rw [flag_eq]; split <;> rfl
    unfold readPair; rw [← eq]; rfl

private theorem pad_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 37)
    (h0 : safeAccessValid (s.getReg .x11) 8 = true) (h8 : safeAccessValid (s.getReg .x11 + 8#64) 8 = true) :
    ∃ t, CStp 4 (if s.getReg .x11 + 16#64 = s.getReg .x13 then 41 else 37) [.x11] s t ∧
      t.getReg .x11 = s.getReg .x11 + 16#64 ∧ storePair s t (s.getReg .x11) (0, 0) := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dPad rfl (CodeAt.sub codeAt_SG_seed_d 37 4 (by decide)) s hp (by
    simp only [Result.obligsSafe, SeedD.dPad.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, fun a => by
      simp only [SymState.toState_getMem, SeedD.dPad.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dPad.res, E.eval]
  exact pcF (by simp [CmpOp.eval, BinOp.eval]) rfl rfl

private theorem check_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 36) :
    ∃ t, CStp 1 (if s.getReg .x11 = s.getReg .x13 then 41 else 37) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dCheck rfl (CodeAt.sub codeAt_SG_seed_d 36 1 (by decide)) s hp trivial,
    ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dCheck.res, E.eval]
  exact pcT (by simp [CmpOp.eval, BinOp.eval]) rfl rfl

private theorem pad_loop_cold {s : MachineState} {a n : Nat}
    (hp : s.pc = ad SG_PC_seed_d 37) (hy : s.getReg .x11 = ptr a)
    (hz : s.getReg .x13 = ptr (a + 16 * (n + 1))) (ha : a % 8 = 0)
    (hi : a + 16 * (n + 1) ≤ 0xfd0000) :
    ∃ t, CStp (4 * (n + 1)) 41 [.x11] s t ∧
      Cells t a (List.replicate (n + 1) (0, 0)) ∧ Outside s t a (a + 16 * (n + 1)) := by
  induction n generalizing s a <;> (
    obtain ⟨u, h, i, m⟩ := pad_step_cold s hp (by rw [hy]; exact sd_sav ha (by omega))
      (by rw [hy, ad8]; exact sd_sav (by omega) (by omega))
    rw [hy, hz, ad8] at h
    rw [hy, ad8] at i
    rw [hy] at m
    obtain ⟨r, o⟩ := m.out (by unfold MEMORY_BYTES; omega)
    rw [List.replicate_succ])
  case zero =>
    simp only [if_true] at h
    exact ⟨u, h, ⟨r, trivial⟩, o⟩
  case succ n ih =>
    have ne := ne' (x := a + 16) (y := a + 16 * (n + 1 + 1)) (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rw [if_neg ne] at h
    obtain ⟨t, z, c, f⟩ := ih h.pc i (by rw [h.keep .x13, hz, show a + 16 * (n + 1 + 1) = a + 16 + 16 * (n + 1) by omega])
      (by omega) (by omega)
    have step := h.trans z [.x11]
    rw [show 4 + 4 * (n + 1) = 4 * (n + 1 + 1) by omega] at step
    exact ⟨t, step, ⟨(f.front (by unfold MEMORY_BYTES; omega)).trans r, c⟩, fun x g => (f x (by omega)).trans (o x (by omega))⟩

private theorem pad_start_cold {s : MachineState} {a n : Nat}
    (hp : s.pc = ad SG_PC_seed_d 36) (hy : s.getReg .x11 = ptr a)
    (hz : s.getReg .x13 = ptr (a + 16 * n)) (ha : a % 8 = 0)
    (hi : a + 16 * n ≤ 0xfd0000) :
    ∃ t, CStp (1 + 4 * n) 41 filterChanges s t ∧
      Cells t a (List.replicate n (0, 0)) ∧ Outside s t a (a + 16 * n) := by
  obtain ⟨u, h, m⟩ := check_step_cold s hp
  rw [hy, hz] at h
  cases n with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, if_true] at h
    exact ⟨u, ⟨h.run, h.pc, h.regs.mono (by decide)⟩, trivial, fun x _ => m x⟩
  | succ n =>
    have ne := ne' (x := a) (y := a + 16 * (n + 1)) (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rw [if_neg ne] at h
    obtain ⟨t, z, c, f⟩ := pad_loop_cold h.pc ((h.keep .x11).trans hy) ((h.keep .x13).trans hz) ha hi
    exact ⟨t, h.trans z filterChanges, c, fun x g => (f x g).trans (m x)⟩

private theorem compact_loop_cold {s : MachineState} {a b n : Nat} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d (if ps = [] then 36 else 25))
    (hx : s.getReg .x10 = ptr a) (hy : s.getReg .x11 = ptr b)
    (hz : s.getReg .x13 = ptr (b + 16 * n)) (ha : a % 8 = 0) (hb : b % 8 = 0)
    (lo : b ≤ a) (he : a + 16 * ps.length = b + 16 * n) (hi : b + 16 * n ≤ 0xfd0000)
    (hc : Cells s a ps) :
    ∃ t, CStp (11 * ps.length + 1 + 4 * (n - (ps.filter keep).length)) 41 filterChanges s t ∧
      Cells t b (ps.filter keep ++ List.replicate (n - (ps.filter keep).length) (0, 0)) ∧
      Outside s t b (b + 16 * n) := by
  induction ps generalizing s a b n with
  | nil =>
    simp only [if_true] at hp
    simpa using pad_start_cold hp hy hz hb hi
  | cons p ps ih =>
    simp only [List.length_cons] at he ⊢
    simp only [List.cons_ne_nil, if_false] at hp
    obtain ⟨u, h, i, j, m⟩ := filter_step_cold s hp
      (by rw [hx]; exact sd_sav ha (by omega)) (by rw [hx, ad8]; exact sd_sav (by omega) (by omega))
      (by rw [hy]; exact sd_sav hb (by omega)) (by rw [hy, ad8]; exact sd_sav (by omega) (by omega))
    rw [Cells] at hc
    rw [hx, hz, ad8] at h
    rw [hx, ad8] at i
    rw [hy, hx, hc.1] at j m
    obtain ⟨r, o⟩ := m.out (by unfold MEMORY_BYTES; omega)
    have tail := hc.2.frame (t := u) (by unfold MEMORY_BYTES; omega) (fun x l _ => o x (Or.inr (by omega)))
    have pc : u.pc = ad SG_PC_seed_d (if ps = [] then 36 else 25) := by
      rw [h.pc]
      by_cases e : ps = []
      · subst ps
        simp only [List.length_nil] at he
        rw [show b + 16 * n = a + 16 by omega, if_pos rfl, if_pos rfl]
      · have := List.length_pos_iff.mpr e
        have ne := ne' (x := a + 16) (y := b + 16 * n) (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
        rw [if_neg ne, if_neg e]
    have hn := List.length_filter_le keep ps
    cases hk : keep p with
    | false =>
      simp only [hk, Bool.false_eq_true, if_false, BitVec.add_zero] at j
      obtain ⟨t, z, c, f⟩ := ih pc i j ((h.keep .x13).trans hz) (by omega) hb (by omega) (by omega) hi tail
      have step := h.trans z filterChanges
      simp only [List.filter_cons, hk, Bool.false_eq_true, if_false]
      exact ⟨t, by convert step using 1; omega, c, fun x g => (f x g).trans (o x (by omega))⟩
    | true =>
      simp only [hk, if_true, ad8] at j
      have e : b + 16 * n = b + 16 + 16 * (n - 1) := by omega
      obtain ⟨t, z, c, f⟩ := ih (n := n - 1) pc i j (by rw [h.keep .x13, hz, ← e])
        (by omega) (by omega) (by omega) (by omega) (by omega) tail
      have step := h.trans z filterChanges
      simp only [List.filter_cons, hk, if_true, List.length_cons, List.cons_append]
      rw [show n - ((ps.filter keep).length + 1) = n - 1 - (ps.filter keep).length by omega]
      exact ⟨t, by convert step using 1; omega, ⟨(f.front (by unfold MEMORY_BYTES; omega)).trans r, c⟩,
        fun x g => (f x (by omega)).trans (o x (by omega))⟩

private theorem compact_cold {s : MachineState} {xs : List (BitVec 256)}
    (hp : s.pc = ad SG_PC_seed_d 23) (he : s.getReg .x13 = 0x6107e0#64)
    (hx : xs.length = D_CALLS) (hc : Cells s 0x610000 (halves xs)) :
    ∃ t k, k ≤ 1893 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_seed_d + BitVec.ofNat 64 (4 * 41) ∧
      RegsPreserved filterChanges s t ∧ Cells t 0x610000 (compact xs) ∧
      Outside s t 0x610000 0x6107e0 := by
  have st0 : CStp 2 25 [.x10, .x11] s _ :=
    ⟨symRun_cold_reloc SeedD.dStart rfl (CodeAt.sub codeAt_SG_seed_d 23 2 (by decide)) s hp trivial,
      by rw [SymState.toState_pc]; dsimp only [SeedD.dStart.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩
  set u := SeedD.dStart.res.st.toState s (SeedD.dStart.res.pc.eval s + (ad SG_PC_seed_d 23 - 0x1000#64))
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : u.getReg .x10 = 0x610000#64 := rfl
  have u11 : u.getReg .x11 = 0x610000#64 := rfl
  have hn : (halves xs).length = 126 := by rw [halves_length, hx]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hn; contradiction
  obtain ⟨v, z, c, f⟩ := compact_loop_cold (a := 0x610000) (b := 0x610000) (n := 126) (ps := halves xs)
    (by rw [if_neg hne]; exact st0.pc) u10 u11 ((st0.keep .x13).trans he) (by decide) (by decide)
    le_rfl (by rw [hn]) (by decide) (hc.frame (by rw [hn]; decide) (fun x _ _ => um x))
  have st := st0.trans z filterChanges
  refine ⟨v, _, by rw [hn]; omega, st.run, st.pc, st.regs, c, fun x g => (f x g).trans (um x)⟩

/-! Interpreted row loop (guest slots 3745..3782): cold twins of `SeedD.add_step` .. `SeedD.row_step`.
The loop runs as ordinary interpreted guest code, so every access is checked against the safe region. -/

private theorem add_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 56) :
    ∃ t, CStp 17 73 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      (t.getReg .x7, t.getReg .x29) = SeedD.add (s.getReg .x14, s.getReg .x15) (s.getReg .x16, s.getReg .x17) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dAdd rfl (CodeAt.sub codeAt_SG_seed_d 56 17 (by decide)) s hp trivial,
    ?_, SymState.regsPreserved rfl s _⟩, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [SeedD.dAdd.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [← SeedD.rawAdd_eq]
    rfl

private theorem read_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 52)
    (h0 : safeAccessValid (s.getReg .x10) 8 = true) (h8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true)
    (h16 : safeAccessValid (s.getReg .x10 + 16#64) 8 = true) (h24 : safeAccessValid (s.getReg .x10 + 24#64) 8 = true) :
    ∃ t, CStp 4 56 [.x14, .x15, .x16, .x17] s t ∧
      (t.getReg .x14, t.getReg .x15) = readPair s (s.getReg .x10) ∧
      (t.getReg .x16, t.getReg .x17) = readPair s (s.getReg .x10 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dRead rfl (CodeAt.sub codeAt_SG_seed_d 52 4 (by decide)) s hp (by
    simp only [Result.obligsSafe, SeedD.dRead.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h24, h16, h8, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [SymState.toState_pc]; dsimp only [SeedD.dRead.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rfl
  · unfold readPair
    rw [BitVec.add_assoc]
    rfl

private theorem store_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 73)
    (h0 : safeAccessValid (s.getReg .x10) 8 = true) (h8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true) :
    ∃ t, CStp 4 (if s.getReg .x10 + 16#64 = s.getReg .x11 then 77 else 52) [.x10] s t ∧
      t.getReg .x10 = s.getReg .x10 + 16#64 ∧ storePair s t (s.getReg .x10) (s.getReg .x7, s.getReg .x29) := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dStore rfl (CodeAt.sub codeAt_SG_seed_d 73 4 (by decide)) s hp (by
    simp only [Result.obligsSafe, SeedD.dStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, fun a => by
      simp only [SymState.toState_getMem, SeedD.dStore.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dStore.res, E.eval]
  exact pcF (by simp [CmpOp.eval, BinOp.eval]) rfl rfl

private theorem pair_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 52)
    (h0 : safeAccessValid (s.getReg .x10) 8 = true) (h8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true)
    (h16 : safeAccessValid (s.getReg .x10 + 16#64) 8 = true) (h24 : safeAccessValid (s.getReg .x10 + 24#64) 8 = true) :
    ∃ t, CStp 25 (if s.getReg .x10 + 16#64 = s.getReg .x11 then 77 else 52) SeedD.changes s t ∧
      t.getReg .x10 = s.getReg .x10 + 16#64 ∧ storePair s t (s.getReg .x10)
        (SeedD.add (readPair s (s.getReg .x10)) (readPair s (s.getReg .x10 + 16#64))) := by
  obtain ⟨u, h, p, q, m⟩ := read_step_cold s hp h0 h8 h16 h24
  obtain ⟨v, k, r, n⟩ := add_step_cold u h.pc
  have x := (k.keep .x10).trans (h.keep .x10)
  have y := (k.keep .x11).trans (h.keep .x11)
  obtain ⟨t, l, j, z⟩ := store_step_cold v k.pc (by rwa [x]) (by rwa [x])
  rw [p, q] at r
  rw [x, y] at l
  rw [x] at j
  rw [x, r] at z
  exact ⟨t, (h.trans k SeedD.changes).trans l SeedD.changes, j, fun a => by rw [z, n, m]⟩

private theorem update_step_cold {s : MachineState} {a : Nat} {p q : Pair} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d 52) (hx : s.getReg .x10 = ptr a)
    (hy : s.getReg .x11 = ptr (a + 16 * (ps.length + 1)))
    (ha : a % 8 = 0) (hl : a + 16 * (ps.length + 2) ≤ 0xfd0000)
    (hc : Cells s a (p :: q :: ps)) :
    ∃ t, CStp (25 * (ps.length + 1)) 77 SeedD.changes s t ∧
      Cells t a (SeedD.update (p :: q :: ps)) ∧ Outside s t a (a + 16 * (ps.length + 1)) := by
  induction ps generalizing s a p q <;> (
    obtain ⟨u, h, k, w⟩ := pair_step_cold s hp
      (by rw [hx]; exact sd_sav ha (by omega))
      (by rw [hx, ad8]; exact sd_sav (by omega) (by omega))
      (by rw [hx, ad8]; exact sd_sav (by omega) (by omega))
      (by rw [hx, ad8]; exact sd_sav (by omega) (by omega))
    rw [Cells] at hc
    rw [hx, ad8, hy] at h
    rw [hx, ad8] at k
    rw [hx, ad8, hc.1, (show readPair s (ptr (a + 16)) = q from (Cells.eq_2 .. ▸ hc.2).1)] at w
    obtain ⟨r, o⟩ := w.out (by unfold MEMORY_BYTES; omega)
    have tail := hc.2.frame (t := u) (by rw [List.length_cons]; unfold MEMORY_BYTES; omega)
      (fun x l _ => o x (Or.inr l))
    rw [SeedD.update])
  case nil =>
    simp only [List.length_nil, if_true] at h
    exact ⟨u, h, ⟨r, tail⟩, o⟩
  case cons b ps ih =>
    rw [List.length_cons] at hl hy h ⊢
    have ne := ne' (x := a + 16) (y := a + 16 * (ps.length + 1 + 1))
      (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rw [if_neg ne] at h
    obtain ⟨t, j, c, f⟩ := ih h.pc k ((h.keep .x11).trans (hy.trans (congrArg ptr (by omega))))
      (by omega) (by omega) tail
    have step := h.trans j SeedD.changes
    rw [show 25 + 25 * (ps.length + 1) = 25 * (ps.length + 1 + 1) by omega] at step
    refine ⟨t, step, ⟨?_, c⟩, fun x l => (f x (by omega)).trans (o x (by omega))⟩
    have e0 : (ptr a).toNat = a := Sr.tn (by unfold MEMORY_BYTES; omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [ad8]; exact Sr.tn (by unfold MEMORY_BYTES; omega)
    unfold readPair
    rw [f (ptr a) (by omega), f (ptr a + 8#64) (by omega)]
    exact r

private theorem emit_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 45)
    (h0 : safeAccessValid (s.getReg .x12) 8 = true) (h8 : safeAccessValid (s.getReg .x12 + 8#64) 8 = true) :
    ∃ t, CStp 7 (if s.getReg .x12 + 16#64 = s.getReg .x13 then 78 else 52)
      [.x10, .x12, .x14, .x15] s t ∧ t.getReg .x10 = 0x610000#64 ∧
      t.getReg .x12 = s.getReg .x12 + 16#64 ∧ storePair s t (s.getReg .x12) (readPair s 0x610000#64) := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dEmit rfl (CodeAt.sub codeAt_SG_seed_d 45 7 (by decide)) s hp (by
    simp only [Result.obligsSafe, SeedD.dEmit.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8, h0⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, fun a => by
      simp only [SymState.toState_getMem, SeedD.dEmit.res, memEval, Addr.eval, E.eval, BitVec.add_zero, readPair]
      rfl⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dEmit.res, E.eval]
  exact pcT (by simp [CmpOp.eval, BinOp.eval]) rfl rfl

private theorem back_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 77) :
    ∃ t, CStp 1 45 [] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dBack rfl (CodeAt.sub codeAt_SG_seed_d 77 1 (by decide)) s hp trivial,
    ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dBack.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem emit_loop_cold {s : MachineState} {a n : Nat} {ps : List Pair}
    (hp : s.pc = ad SG_PC_seed_d 45) (hx : s.getReg .x11 = 0x6107d0#64)
    (hy : s.getReg .x12 = ptr a) (hz : s.getReg .x13 = ptr (a + 16 * (n + 1)))
    (ha : a % 8 = 0) (lo : 0x611000 ≤ a) (hi : a + 16 * (n + 1) ≤ 0xfd0000)
    (len : ps.length = 126) (hc : Cells s 0x610000 ps) :
    ∃ t, CStp (7 + 3133 * n) 78 SeedD.rowChanges s t ∧
      Nodes t a (SeedD.outputs (n + 1) ps) ∧ SeedD.RowFrame s t a (a + 16 * (n + 1)) := by
  induction n generalizing s a ps <;> (
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with
      | nil => simp at len
      | cons p ps =>
        cases ps with
        | nil => simp at len
        | cons q l => exact ⟨p, q, l, rfl⟩
    obtain ⟨u, h, i, j, m⟩ := emit_step_cold s hp (by rw [hy]; exact sd_sav ha (by omega))
      (by rw [hy, ad8]; exact sd_sav (by omega) (by omega))
    rw [hy, hz, ad8] at h
    rw [hy, ad8] at j
    rw [Cells] at hc
    rw [hy, hc.1] at m
    obtain ⟨r, o⟩ := m.out (by unfold MEMORY_BYTES; omega)
    rw [SeedD.outputs])
  case zero =>
    simp only [if_true] at h
    exact ⟨u, ⟨h.run, h.pc, h.regs.mono (by decide)⟩,
      ⟨by rw [r]; rfl, trivial⟩, fun x _ g => o x g⟩
  case succ n ih =>
    have ne := ne' (x := a + 16) (y := a + 16 * (n + 1 + 1))
      (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rw [if_neg ne] at h
    have H : Cells u 0x610000 (p :: q :: l) :=
      Cells.frame (s := s) ⟨hc.1, hc.2⟩ (by rw [len]; decide)
        (fun x _ b => o x (Or.inl (by rw [len] at b; omega)))
    have ll : l.length = 124 := by simp only [List.length_cons] at len; omega
    obtain ⟨v, k, c, f⟩ := update_step_cold h.pc i (by rw [h.keep .x11, hx, ll]) (by decide)
      (by rw [ll]; decide) H
    rw [ll] at k f
    obtain ⟨w, z, mm⟩ := back_step_cold v k.pc
    have len' := (SeedD.update_length _).trans len
    obtain ⟨t, tj, tc, tf⟩ := ih z.pc (by rw [z.keep .x11, k.keep .x11, h.keep .x11, hx])
      (by rw [z.keep .x12, k.keep .x12, j]) (by
        rw [z.keep .x13, k.keep .x13, h.keep .x13, hz, show a + 16 * (n + 1 + 1) = a + 16 + 16 * (n + 1) by omega])
      (by omega) (by omega) (by omega) len' (c.frame (by rw [len']; decide) (fun x _ _ => mm x))
    have step := ((h.trans k SeedD.rowChanges).trans z SeedD.rowChanges).trans tj SeedD.rowChanges
    rw [show 7 + 25 * (124 + 1) + 1 + (7 + 3133 * n) = 7 + 3133 * (n + 1) by omega] at step
    refine ⟨t, step, ⟨?_, tc⟩, fun x g b => (tf x g (by omega)).trans
      ((mm x).trans ((f x (by omega)).trans (o x (by omega))))⟩
    have e0 : (ptr a).toNat = a := Sr.tn (by unfold MEMORY_BYTES; omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [ad8]; exact Sr.tn (by unfold MEMORY_BYTES; omega)
    have e : readPair t (ptr a) = p := by
      unfold readPair
      rw [tf (ptr a) (by omega) (by omega), tf (ptr a + 8#64) (by omega) (by omega),
        mm, mm, f (ptr a) (by omega), f (ptr a + 8#64) (by omega)]
      exact r
    rw [e]
    rfl

private theorem init_step_cold (s : MachineState) (hp : s.pc = ad SG_PC_seed_d 41) :
    ∃ t, CStp 4 45 [.x11, .x12, .x13] s t ∧
      t.getReg .x11 = 0x6107d0#64 ∧ t.getReg .x12 = 0x611000#64 ∧ t.getReg .x13 = 0x619000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_cold_reloc SeedD.dInit rfl (CodeAt.sub codeAt_SG_seed_d 41 4 (by decide)) s hp trivial,
    ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [SeedD.dInit.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Starting with the compacted answers, emit all 2048 nodes as interpreted guest code, stopping before `ret`
    (`4 + 7 + 3133 * 2047 = 6,413,262` guest instructions). -/
private theorem row_step_cold {s : MachineState} {xs : List (BitVec 256)}
    (hp : s.pc = ad SG_PC_seed_d 41) (hx : xs.length = D_CALLS)
    (hc : Cells s 0x610000 (compact xs)) :
    ∃ t, CStp (4 + 7 + 3133 * 2047) 78 allChanges s t ∧
      Nodes t 0x611000 (seedRow 2048 (seedDiffs xs)) ∧ SeedD.RowFrame s t 0x611000 0x619000 := by
  obtain ⟨u, h, i, j, k, m⟩ := init_step_cold s hp
  have len := SeedD.compact_len xs hx
  obtain ⟨t, z, c, f⟩ := emit_loop_cold (a := 0x611000) (n := 2047) h.pc i j k (by decide) (by decide)
    (by decide) len (hc.frame (by rw [len]; decide) (fun x _ _ => m x))
  rw [SeedD.seeds] at c
  exact ⟨t, h.trans z allChanges, c, fun x l b => (f x l b).trans (m x)⟩

theorem seedRun_hyb {seed : BitVec 128} {pos : Nat} (hp : pos < 2 ^ 40) (pc : s.pc = SG_PC_seed_d) (x10 : s.getReg .x10 = W pos)
    (sk : SkSeedInMem s seed) (ra : s.getReg .x1 = 0x4b50#64) :
    TRun s (ftsSeedsM seed pos) 134730000 D_CALLS fun t seeds =>
      t.pc = 0x4b50#64 ∧ SeedsAt t seeds ∧ Fr callerClob seedR s t := by
  obtain ⟨u, st, g, f⟩ := dStart_cold pc x10 sk
  have lp := TRun.seq (n := D_CALLS) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (K := 108) (B := 1) (DLoop s seed pos) (fun _ _ _ h l inv => dTurn_hyb hp h l inv) ⟨g, trivial, f⟩
  let post := fun (t : MachineState) (seeds : List Node) =>
      t.pc = 0x4b50#64 ∧ SeedsAt t seeds ∧ Fr callerClob seedR s t
  unfold ftsSeedsM
  refine TRun.mono (P := post) (K := 378 + (D_CALLS * 108 + (39753 + (134678523 + 0)))) (B := D_CALLS * 1 + 0)
    (TRun.steps (c := 378) st (by decide) (by decide) (K := D_CALLS * 108 + (39753 + (134678523 + 0)))
      (TRun.bind lp (K' := 39753 + (134678523 + 0)) (B' := 0) ?_))
    (by decide) (by decide) (fun _ _ h => h)
  rintro v xs ⟨hl, inv⟩
  obtain ⟨w, k, hk, sw, pw, rw', cw, ow⟩ := compact_cold inv.state.pc inv.state.x13 hl inv.cells
  obtain ⟨t, rt, hnds, hrf⟩ := row_step_cold pw hl cw
  have hret := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_seed_d) 78 rfl t rt.pc
    (by rw [rt.pc]; unfold ColdPC; decide)
  have hnds' : Nodes (t.setPC (t.getReg .x1 &&& ~~~1#64)) 0x611000 (seedRow 2048 (seedDiffs xs)) := hnds
  have hfr_sw : Fr callerClob seedR s w :=
    (inv.frame.weaken (by decide) (FtsOwn.Sub.refl _)).trans ⟨rw'.mono (by decide), fun x hx => ow x (by
      have := hx (0x610000, 0x620000) (by simp [seedR]); omega)⟩
  refine TRun.steps (c := 39753) sw (by omega) (by omega)
    (TRun.steps (c := 134678523) (rt.run.trans hret) (by decide) (by decide)
      (TRun.ret (P := post) (a := seedRow 2048 (seedDiffs xs)) ⟨?_, ?_, hfr_sw.trans ⟨?_, ?_⟩⟩))
  · show t.getReg .x1 &&& ~~~1#64 = 0x4b50#64
    rw [rt.keep .x1, rw' .x1 (by decide), inv.frame.1 .x1 (by decide), ra]; rfl
  · intro j hj
    exact dNodes hnds' (by rw [rowLen]; exact hj)
  · intro r hr
    exact MachineState.getReg_setPC.trans (rt.regs.mono (by decide) r hr)
  · intro x hx
    have := hx (0x610000, 0x620000) (by simp [seedR])
    exact hrf x (by omega) (by omega)

end SeedSetupHyb

/-! ### Hybrid `prepare_hyb` with tight non-oracle cycle bounds `rowKHyb` -/

def rowKHyb (r : Nat) : Nat :=
  if r = 14 then 134730200
  else if r = 1 then 19536500
  else if r = 2 ∨ r = 6 ∨ r = 10 then 8074500
  else if r = 3 ∨ r = 7 ∨ r = 11 then 8932000
  else if 2 ≤ r ∧ r < 14 then 9618000
  else 168

private theorem loopKHyb_mid_le : ∀ r, 2 ≤ r → r < 14 → 336 + (loopKHyb r 512 0 + 231) ≤ rowKHyb r := by
  intro r hlo hhi; interval_cases r <;> decide +kernel

theorem counts_hyb {r : Nat} (p : HTPos) (lo : 1 ≤ r) (hr : r < 14) :
    smGroups p.U r ≤ 1024 ∧ 0 < smGroups p.U r ∧ (r ≠ 1 → smGroups p.U r ≤ 512) ∧
    336 + (loopKHyb r (smGroups p.U r) 0 + 231) ≤ rowKHyb r ∧ smGroups p.U r * groupB r ≤ rowB r := by
  have hp : 0 < p.U := Nat.two_pow_pos _
  by_cases he : r = 1
  · subst r
    rw [loopKHyb_r1]
    simp only [smGroups, nOwners, groupKHyb, laneKHyb, startK, groupB, rowKHyb, rowB, if_true, if_false,
      show ¬ 1 = 0 by decide, show ¬ 1 = 14 by decide]
    omega
  · have mid : 2 ≤ r ∧ r < 14 := by omega
    have hsm : smGroups p.U r = 512 := by simp [smGroups, he, mid]
    rw [hsm]
    refine ⟨by omega, by omega, fun _ => by omega, loopKHyb_mid_le r mid.1 mid.2, ?_⟩
    simp [groupB, rowB, he, mid, show r ≠ 14 by omega]

theorem prepare_hyb (img : RowImage) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {r src dst : Nat} {tops : List (Node × Node)}
    (hr : r < 15) (hs : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops)
    (pc : s.pc = 0x436c#64) (sp : StackSignSafe s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 src) (x9 : s.getReg .x9 = BitVec.ofNat 64 dst)
    (x21 : s.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r))
    (x22 : s.getReg .x22 = BitVec.ofNat 64 r) (x23 : s.getReg .x23 = 6#64)
    (posW : s.getMem 0x10e0#64 = BitVec.ofNat 64 gd.pos.nat) (sk : SkSeedInMem s seed) :
    FtsOwn.TRun s (prepareM seed gd r tops) (rowKHyb r) (rowB r) fun u p =>
      u.pc = 0x2f4c#64 ∧ u.getReg .x20 = 0#64 ∧
      u.getReg .x9 = BitVec.ofNat 64 (if r = 0 then 0xc0000 else dst) ∧
      u.getReg .x23 = BitVec.ofNat 64 (FtsSignP.ownerShift r) ∧
      FtsOwn.Fr (.x9 :: .x20 :: .x23 :: callerClob)
        [FtsOwn.hbR, (0xb0000, 0xf0000), (0x610000, 0x620000), stk s 144] s u ∧
      (r = 14 → SeedsAt u p.1) ∧ p.2.length = smGroups gd.pos.U r ∧ RowAt u r p.2 := by
  have hp : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
    have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  obtain ⟨v, k, hk, sv, pv, v20, fv⟩ := dispatch_cold img pc hr x22
  have cv := fv.weaken (cl' := rowC) (rs' := passR s) (by decide) (by simp [FtsOwn.Sub])
  by_cases zero : r = 0
  · subst r
    rw [if_pos rfl] at pv
    have sw : ColdSteps v 3 3 (zeroB.res.toState v) := rblkC img 7 3 zeroB rfl (by decide) v pv trivial
    simp only [prepareM, if_neg (show ¬ 0 = 14 by decide), pure_bind, ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl, seqM]
    refine TRun.mono (K := 21 * (k + 3) + 0) (B := 0)
      (TRun.steps (c := 21 * (k + 3)) (sv.trans sw) le_rfl (by omega) (K := 0) (TRun.ret ?_))
      (by change 21 * (k + 3) + 0 ≤ 168; omega) le_rfl (fun _ _ h => h)
    exact ⟨rfl, v20, rfl, rfl, cv.trans (frR rfl rfl _), fun h => by omega, rfl, fun l => by omega⟩
  rw [if_neg zero] at pv
  by_cases last : r = 14
  · subst r
    rw [if_pos rfl] at pv
    have sw : ColdSteps v 3 3 (seedB.res.toState v) := rblkC img 10 3 seedB rfl (by decide) v pv (by
      simp [Result.obligsSafe, seedB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
    let w := seedB.res.toState v
    have fw : Fr callerClob [] v w := frR rfl rfl _
    have cw := cv.trans (fw.weaken (by decide) (by simp [FtsOwn.Sub]))
    have w10 : w.getReg .x10 = W gd.pos.nat := (fv.2 _ (by simp)).trans posW
    have wsk : SkSeedInMem w seed := ⟨(fv.2 _ (by simp)).trans sk.1, (fv.2 _ (by simp)).trans sk.2⟩
    have run := seedRun_hyb hp (s := w) rfl w10 wsk rfl
    simp only [prepareM, if_pos rfl, ftsMergeRowM, show smGroups gd.pos.U 14 = 0 from rfl, seqM, pure_bind]
    refine TRun.mono (K := 21 * (k + 3) + (134730000 + 21)) (B := D_CALLS + 0)
      (TRun.steps (c := 21 * (k + 3)) (sv.trans sw) le_rfl (by omega) (K := 134730000 + 21) (TRun.bind run (K' := 21) (B' := 0) ?_))
      (by change 21 * (k + 3) + (134730000 + 21) ≤ 134730200; omega) le_rfl (fun _ _ h => h)
    rintro z seeds ⟨pz, sz, fz⟩
    have st := rblkC img 13 1 seedRet rfl (by decide) z pz trivial
    have cz := cw.trans (fz.weaken (by decide) (by
      intro q hq
      simp only [seedR, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨_, by simp [passR], le_rfl, le_rfl⟩))
    refine TRun.steps (c := 21) st (by decide) (by decide) (K := 0) (TRun.ret ⟨rfl, ?_, (fz.1 .x9 (by decide)).trans ((fw.1 _ (by decide)).trans ((fv.1 _ (by decide)).trans x9)),
      (fz.1 .x23 (by decide)).trans ((fw.1 _ (by decide)).trans ((fv.1 _ (by decide)).trans x23)), cz.trans (frR rfl rfl _), ?_, rfl, fun _ h => by omega⟩)
    · exact (fz.1 .x20 (by decide)).trans ((fw.1 _ (by decide)).trans v20)
    · intro _
      exact fun j hj => ⟨⟨(sz j hj).1.1, (sz j hj).1.2⟩, (sz j hj).2⟩
  rw [if_neg last] at pv
  have low : 1 ≤ r := by omega
  have mid : r < 14 := by omega
  have hsrc : src = 0xa0000 ∨ src = 0xa8000 := by omega
  obtain ⟨hl, tp⟩ := htp.resolve_left last
  rw [nOwners, if_neg (by omega), if_neg (by omega)] at hl
  obtain ⟨hn, hn0, small, fee, blocks⟩ := counts_hyb gd.pos low mid
  obtain ⟨w, m, hm, sw, pw, w21, fw⟩ := setCount_cold img mid low pv ((fv.1 _ (by decide)).trans x21)
    ((fv.1 _ (by decide)).trans x22)
  have f : Fr countC [] s w := (fv.weaken (by decide) (FtsOwn.Sub.refl _)).trans (fw.weaken (by decide) (FtsOwn.Sub.refl _))
  have w2 := f.1 .x2 (by decide)
  have ws : StackSignSafe w 144 := by unfold StackSignSafe StackSign StackMS; rw [w2]; exact sp
  obtain ⟨e, u, hsf, su, pu, u2, he, u25, u27, svd, fu⟩ := enterRun_cold img pw ws (by rw [w2]; exact hi)
  have eq : passR w = passR s := by unfold passR stk; rw [w2]
  have lo := ws.stackMS.2.1
  unfold MS_TAB_END at lo
  have mem := (f.weaken (rs' := [stk w 144]) (fun _ h => h) (by simp [FtsOwn.Sub])).2.trans fu.2
  have tu := FtsSignP.tops_frame mem (by omega) hl.le (fun a l h => by simp [stk]; omega) tp
  have w22 := (f.1 .x22 (by decide)).trans x22
  have lp := loopRun_hyb img hsf hn hn0 small low hp mid hsrc hl tu pu u2
    ((fu.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x8))
    ((fu.1 _ (by decide)).trans ((fw.1 _ (by decide)).trans v20))
    ((fu.1 _ (by decide)).trans w21) ((fu.1 _ (by decide)).trans w22)
    u25 u27 ((mem _ (by simp [stk]; omega)).trans posW)
  simp only [prepareM, if_neg last, pure_bind, ftsMergeRowM]
  refine TRun.mono (K := 21 * (k + m + 7) + (loopKHyb r (smGroups gd.pos.U r) 0 + 231)) (B := smGroups gd.pos.U r * groupB r + 0)
    (TRun.steps (c := 21 * (k + m + 7)) ((sv.trans sw).trans su) le_rfl (by omega)
      (K := loopKHyb r (smGroups gd.pos.U r) 0 + 231)
      (TRun.bind lp (K' := 231) (B' := 0) ?_)) (by omega) (by omega) (fun _ _ h => h)
  rintro z mg ⟨len, inv⟩
  obtain ⟨y, sy, py, y20, fy, ry⟩ := exitRun_cold hsf (r := r) len inv u2 he svd fu
  obtain ⟨t, n, hn', st, pt, t21, ft⟩ := restoreCount_cold img mid low py ((fy.1 _ (by decide)).trans w21)
    ((fy.1 _ (by decide)).trans w22)
  rw [eq] at fy
  have cf : Fr countC (passR s) s t :=
    ((f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
      (fy.weaken (by decide) (FtsOwn.Sub.refl _))).trans (ft.weaken (by decide) (by simp [FtsOwn.Sub]))
  have cc : Fr passC (passR s) s t := by
    refine ⟨?_, cf.2⟩
    intro x hx
    by_cases h : x = .x21
    · subst x; exact t21.trans x21.symm
    exact cf.1 _ (by simp [countC, h, hx])
  refine TRun.mono (K := 21 * (6 + n) + 0) (B := 0)
    (TRun.steps (c := 21 * (6 + n)) (sy.trans st) le_rfl (by omega) (K := 0) (TRun.ret ?_))
    (by omega) le_rfl (fun _ _ h => h)
  rw [if_neg zero, FtsSignP.ownerShift, if_neg zero]
  refine ⟨pt, (ft.1 _ (by decide)).trans y20, (cc.1 _ (by decide)).trans x9, (cc.1 _ (by decide)).trans x23,
    cc.weaken (by decide) (FtsOwn.Sub.refl _), fun h => (last h).elim, len, ?_⟩
  intro l h i hi j hj
  change i < mg.length at hi
  exact nd_iff.mpr ((nd_iff.mp (ry l h i hi j hj)).frame ft.2 (by omega) (by simp))

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgHyb
