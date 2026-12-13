import ShrincsGolfCandidate.Match.Machine.SgHelpers
import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.FtsSignRound
import ShrincsGolfCandidate.Match.Machine.SgNatWrap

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (Raw Readable abc xyz work resRegs resMem memAll)

theorem av8Safe {n : Nat} (h1 : n % 8 = 0) (h2 : n < VM_LO) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true := by
  unfold safeAccessValid; simp only [Bool.and_eq_true, safeWordBool_iff]
  exact ⟨accessValid_of_align8 h1 (by unfold MEMORY_BYTES VM_LO at *; omega),
   Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; exact h2)⟩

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

shrincs_block save1 := symRun {} (scut 58 4) 0x4240#64 40
shrincs_block save2 := symRun {} (scut 62 7) 0x4250#64 40

theorem synRun {pa pb : Word} (lowA : pa.toNat < 0x100000) (lowB : pb.toNat < 0x100000)
    (okA : Readable pa) (okB : Readable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x4240#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = pa) (h11 : s.getReg .x11 = pb)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s pa a) (mb : Raw s pb b) :
    ∃ t, ColdSteps s 137 182 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblkCold 58 4 save1 rfl (by decide) (by decide +kernel) s pc (by
    simp only [Result.obligsSafe, save1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp]
    exact ⟨e.slotSafe (k := 24) (by decide) (by decide), e.slotSafe (k := 16) (by decide) (by decide),
      e.slotSafe (k := 8) (by decide) (by decide)⟩)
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
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 lowA okA ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblkCold 62 7 save2 rfl (by decide) (by decide +kernel) v (vp.trans rfl) (by
    simp only [Result.obligsSafe, save2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v2]
    exact ⟨e.slotSafe (k := 16) (by decide) (by decide), e.slotSafe (k := 64) (by decide) (by decide),
      e.slotSafe (k := 56) (by decide) (by decide), e.slotSafe (k := 48) (by decide) (by decide),
      e.slotSafe (k := 40) (by decide) (by decide), e.slotSafe (k := 32) (by decide) (by decide)⟩)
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
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRun wp w10 lowB okB (keepOut sw lowB mb)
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

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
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

shrincs_block queryB := symRun {} (scut 152 21) 0x43b8#64 40

theorem queryArgs {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u, ColdSteps s 21 21 u ∧ u.pc = SG_PC_hash_merge_m ∧ u.getReg .x1 = 0x440c#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t%8) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwner t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht
  have hs := i.hs
  have hr := i.hr
  have st := sblkCold 152 21 queryB rfl (by decide) (by decide +kernel) s pc (by
    ev [queryB.res, i.h8, i.h20, W, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | decide | exact av8Safe (by omega) (by unfold VM_LO; omega))
  refine ⟨_, st, rfl, rfl, ?_, ?_, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, frR rfl rfl _⟩
  · have m : W t &&& 7#64 = W (t%8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4*256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [queryB.res, i.h20, i.h22, m, d]
    exact hdr0 (k := 4) (j := t%8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; congr 1; omega
    ev [queryB.res, x24, i.h20, ow]
    change s.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [i.posW]
    exact FtsVerP.word1 _ _ i.hp (by unfold smOwner; omega)
  all_goals ev [queryB.res, i.h8, i.h20, W, shl_nat, bv_ofNat_add]
  exact i.l.w0 (by omega)
  exact i.l.w1 (by omega)
  exact i.l.w2 (by omega)
  exact i.h.w0 (by omega)
  exact i.h.w1 (by omega)
  exact i.h.w2 (by omega)

theorem queryRun {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    Run s (ask pos r t p j) 521 1 fun u a => u.pc = 0x440c#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u,st,up,u1,h10,h11,l,h,f⟩ := queryArgs i pc hj x24
  refine (Run.steps st le_rfl (K := 80) ?_).mono (by decide) le_rfl fun _ _ h => h
  unfold Run ask
  refine (hyb_hash_merge_m_buf u up KIND_BGS_LEAF r (bgsWord1 pos 0 (smOwner t j)) (t%8) 0 p.1 p.2
    h10 h11 l.1 l.2.1 l.2.2 h.1 h.2.1 h.2.2).conseq le_rfl ?_
  rintro v a c ⟨⟨vp,vr,vm⟩,w0,w1,w2,w3,_,x12,_,_,hc,hb,_⟩ _
  refine ⟨⟨by rw [vp,u1]; decide, ⟨w0,w1,w2,w3⟩, x12,
    (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans ⟨vr.mono (by decide),vm⟩⟩, ?_, by omega⟩
  rw [hb]; unfold ORACLE_QUERY_RISCV_CYCLES at hc ⊢; omega

shrincs_block copyB := symRun { noAlias := true } (scut 177 12) 0x441c#64 40

theorem rawFrame {a : BitVec 256} {rs : List (Nat × Nat)} {z : Nat}
    (h : Raw s (W z) a) (hm : MemEqOutside rs s u) (hz : z + 32 ≤ 2^64)
    (hf : ∀ q ∈ rs, z + 32 ≤ q.1 ∨ q.2 ≤ z) : Raw u (W z) a := by
  obtain ⟨a0,a1,a2,a3⟩ := h
  constructor <;> simp only [W, bv_ofNat_add] at * <;>
    rw [mem_nat hm (by omega) (fun q hq => by have := hf q hq; omega)] <;> assumption

theorem copyRun {a : BitVec 256} (pc : s.pc = 0x441c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, ColdSteps s 48 66 u ∧ u.pc = 0x444c#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j,temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27,x24,shl_nat,bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x100000 := by unfold temp; omega
  have lo : 0xd0000 ≤ temp j := by unfold temp; omega
  have al : temp j % 8 = 0 := by unfold temp; omega
  have st := sblkCold 177 12 copyB rfl (by decide) (by decide +kernel) s pc (by
    ev [copyB.res,x12,ad,W,bv_ofNat_add,ADDR_HOUT]
    repeat' apply And.intro
    all_goals first | decide | exact av8Safe (by omega) (by unfold VM_LO; omega) |
      (rw [Ne, ofNat_inj (by omega) (by omega)]; omega))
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
  obtain ⟨v,sv,pv,rv,mv,hx,_⟩ := redRun up u10 (by unfold ADDR_HOUT; decide) (by unfold Readable; decide) ua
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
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
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    Run s (pure ()) (if b then 1047 else 159) 0 fun u _ =>
      u.pc = 0x444c#64 ∧ NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j,temp j + 32)] s u := by
  have st := sblkCold 173 1 chooseB rfl (by decide) (by decide +kernel) s pc trivial
  have f : Fr callerClob [(temp j,temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x441c#64 else 0x4410#64 := by
    ev [chooseB.res,x26]; cases b <;> rfl
  cases b
  · have st' := sblkCold 174 2 chainB rfl (by decide) (by decide +kernel) _ p trivial
    let u := chainB.res.toState (chooseB.res.toState s)
    have hu : HoutAt u a := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [h.w0,h.w1,h.w2,h.w3]
    have fu : Fr callerClob [(temp j,temp j + 32)] s u := f.trans (frR rfl rfl _)
    have hc1 := c1Call (s := u) (R := 0x4418#64) (x := a) rfl (by ev [u,chainB.res]; decide) rfl hu
    refine (Run.steps (st.trans st') le_rfl (Run.andThenK (k := 1) hc1 fun v _ ⟨pv,nv,fv⟩ => ?_)).mono
      (by decide) le_rfl fun _ _ h => h
    have sw := sblkCold 176 1 jumpB rfl (by decide) (by decide +kernel) v pv trivial
    exact ⟨jumpB.res.toState v, sw, rfl, nv, (fun hx => absurd hx (by decide)),
      (fu.trans (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))).trans (frR (r := jumpB.res) rfl rfl _)⟩
  · obtain ⟨v,sv,pv,nv,av,fv⟩ := copyRun (s := chooseB.res.toState s) p hj x24 x27 x12
      (show Raw _ _ a from ⟨h.w0,h.w1,h.w2,h.w3⟩)
    exact (Run.stepsC (st.trans sv) (by decide) (Run.ret ⟨pv,nv,fun _ => av,f.trans fv⟩)).mono
      (by decide) le_rfl fun _ _ h => h

abbrev rc := Reg.x24 :: callerClob
abbrev slot (t j : Nat) := base t + 32*j
def laneR (t j : Nat) := [hbR,(temp j,temp j+32),(slot t j,slot t j+24)]

theorem storeRun {nd : Node} (ht : t < 512) (hj : j < 8)
    (pc : s.pc = 0x444c#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, ColdSteps s 8 8 u ∧ u.pc = (if j+1 < 8 then 0x43b8#64 else 0x446c#64) ∧
      u.getReg .x24 = W (j+1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  have hm := store3 (s := s) (t := storeB.res.toState s) (a := slot t j) (nd := nd)
    (fun _ => rfl) (by unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24,x25,W,shl_nat,bv_ofNat_add]; congr 1; unfold slot; omega) h.1 h.2.1 h.2.2
  have st := sblkCold 189 8 storeB rfl (by decide) (by decide +kernel) s pc (by
    ev [storeB.res,x24,x25,W,shl_nat,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8Safe (by omega) (by unfold VM_LO; omega))
  refine ⟨_,st,?_,?_,hm.1,resRegs rfl s,hm.2⟩
  · ev [storeB.res,x24]; clear * - hj; revert j; decide +kernel
  · ev [storeB.res,x24,W,bv_ofNat_add]

def laneK (b : Bool) : Nat := if b then 1736 else 848

theorem laneRun {b : Bool} {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43b8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    Run s (ask pos r t p j) (laneK b) 1 fun v a =>
      v.pc = (if j+1 < 8 then 0x43b8#64 else 0x446c#64) ∧ v.getReg .x24 = W (j+1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  rw [← bind_pure (ask pos r t p j)]
  refine (Run.bind (queryRun i pc hj x24) (K' := (if b then 1047 else 159) + 168) (B' := 0) ?_).mono
    (by unfold laneK; cases b <;> decide) le_rfl fun _ _ h => h
  rintro u a ⟨pu,au,u12,fu⟩
  have hred := reduceRun pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au
  refine Run.pureThen (K' := 168) hred fun v ⟨pv,nv,av,fv⟩ => ?_
  obtain ⟨w,sw,pw,w24,nw,fw⟩ := storeRun i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (Run.steps sw le_rfl (Run.ret (a := a) ⟨pw,w24,nw,fun hb => ?_,?_⟩)).mono
    (by decide) le_rfl fun _ _ h => h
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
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
    Run s (seqM (ask pos r t p) n j) (n * laneK b) n fun u as =>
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
    rw [seqM, Nat.succ_mul, Nat.add_comm (n * laneK b), Nat.add_comm n 1]
    refine Run.bind (laneRun i pc hj x24 x26) (K' := n * laneK b) (B' := n) ?_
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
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

theorem prepRun (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0xd0000) :
    ∃ u, ColdSteps s 4 4 u ∧ u.pc = 0x4240#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, sblkCold 198 4 prep0 rfl (by decide) (by decide +kernel) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep0.res,x27] <;> rfl
  · refine ⟨_, sblkCold 205 4 prep1 rfl (by decide) (by decide +kernel) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep1.res,x27] <;> rfl
  · refine ⟨_, sblkCold 212 4 prep2 rfl (by decide) (by decide +kernel) s pc trivial, rfl,rfl,?_,?_,rfl,frR rfl rfl _⟩ <;>
      ev [prep2.res,x27] <;> rfl

theorem putRun {nd : Node} (ht : t < 512) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, ColdSteps s 3 3 u ∧ u.pc = fillPC (j+1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j,slot t j+24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have hm := store3 (s := s) (t := put0.res.toState s) (a := slot t 0) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, sblkCold 202 3 put0 rfl (by decide) (by decide +kernel) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put0.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8Safe (by omega) (by unfold VM_LO; omega)
  · have hm := store3 (s := s) (t := put1.res.toState s) (a := slot t 1) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, sblkCold 209 3 put1 rfl (by decide) (by decide +kernel) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put1.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8Safe (by omega) (by unfold VM_LO; omega)
  · have hm := store3 (s := s) (t := put2.res.toState s) (a := slot t 2) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) (by ev [x25,W,bv_ofNat_add] <;> rfl)
      (by ev [x25,W,bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, sblkCold 216 3 put2 rfl (by decide) (by decide +kernel) s pc ?_,rfl,hm.1,resRegs rfl s,hm.2⟩
    ev [put2.res,x25,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8Safe (by omega) (by unfold VM_LO; omega)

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
  refine ⟨?_,?_,?_,?_⟩ <;> exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

theorem fillStep {h : Nat → BitVec 256} (ht : t < 512) (hj : j < 3) (f : Fill e t h j s) :
    ∃ u, ColdSteps s 144 189 u ∧ Fill e t h (j+1) u ∧ Fr callerClob (fillR e t) s u := by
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
    ∃ u, ColdSteps s 432 567 u ∧ u.pc = 0x44c4#64 ∧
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block maskB := symRun {} (scut 145 3) 0x439c#64 40
shrincs_block flagB := symRun {} (scut 148 3) 0x43a8#64 40
shrincs_block threeB := symRun {} (scut 151 1) 0x43b4#64 40
shrincs_block skipB := symRun {} (scut 197 1) 0x446c#64 40

abbrev gc := Reg.x26 :: rc
def groupR (e : Frame) (t : Nat) := hbR :: (temp 0,temp 8) :: (base t,base (t+1)) :: scratch e

theorem startGroup {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x439c#64) :
    ∃ u k, k ≤ 25 ∧ ColdSteps s k k u ∧ u.pc = 0x43b8#64 ∧
      u.getReg .x24 = W (if smMasked r t then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r t) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have st := sblkCold 145 3 maskB rfl (by decide) (by decide +kernel) s pc trivial
  have hr := i.hr
  obtain ⟨v,n,hn,sv,pv,rv,mv,v5⟩ := maskRun (s := maskB.res.toState s) (r := r)
    (by omega) i.ht rfl rfl (fun _ _ => by ev [maskB.res,BitVec.add_zero]; exact i.h20)
    (by ev [maskB.res,BitVec.add_zero]; exact i.h22)
  have sw := sblkCold 148 3 flagB rfl (by decide) (by decide +kernel) v pv trivial
  let w := flagB.res.toState v
  have pw : w.pc = if smMasked r t then 0x43b4#64 else 0x43b8#64 := by
    ev [w,flagB.res,v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := by ev [w,flagB.res,v5,BitVec.add_zero]
  have fw : Fr gc [] s w :=
    ((frR (r := maskB.res) rfl rfl _).trans ⟨rv.mono (by decide),memAll mv⟩).trans (frR rfl rfl _)
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp,i.hr,i.ht,i.hs,(f.1 _ (by decide)).trans i.h8,(f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22,(f.1 _ (by decide)).trans i.h25,(f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1,(f.2 _ (by simp)).trans i.l.2.1,(f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1,(f.2 _ (by simp)).trans i.h.2.1,(f.2 _ (by simp)).trans i.h.2.2⟩⟩
  split at pw
  · rename_i h
    have sx := sblkCold 151 1 threeB rfl (by decide) (by decide +kernel) w pw trivial
    have fx := fw.trans (frR (r := threeB.res) rfl rfl _)
    rw [if_pos h]
    exact ⟨_,3+n+3+1,by omega,((st.trans sv).trans sw).trans sx,rfl,rfl,w26,keep _ fx,fx⟩
  · rename_i h
    rw [if_neg h]
    exact ⟨_,3+n+3,by omega,(st.trans sv).trans sw,pw,rfl,w26,keep _ fw,fw⟩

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
  u.pc = 0x44c4#64 ∧ Fr gc (groupR e t) s u ∧ ∀ j < 8, Nd u (slot t j) (g.getD j 0)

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

theorem groupRun {p : Node × Node} (i : InputAt s pos r src t p) (pc : s.pc = 0x439c#64)
    (sp : s.getReg .x2 = e.sp) :
    Run s (ftsGroupM pos r t p) (if smMasked r t then 18433 else 7330) (if smMasked r t then 5 else 8) (GroupOut e t s) := by
  obtain ⟨u,k,hk,su,pu,u24,u26,iu,fu⟩ := startGroup i pc
  have ht := i.ht
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  by_cases h : smMasked r t
  · rw [if_pos h, if_pos h, ftsGroupM, if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    refine (Run.steps su le_rfl (K := 17908) (B := 5) (P := GroupOut e t s) ?_).mono (by omega) le_rfl fun _ _ h => h
    have hbatch := batch (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine Run.mono (P := GroupOut e t s) (K := 5 * laneK true + 9228) (B := 5+0) ?_ (by decide) (by decide) (fun _ _ h => h)
    refine Run.bind hbatch (K' := 9228) (B' := 0) ?_
    rintro v as ⟨pv,fv,_,arr⟩
    have sw := sblkCold 197 1 skipB rfl (by decide) (by decide +kernel) v pv trivial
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
    refine (Run.stepsC (sw.trans sz) (by decide) (K := 0) (Run.ret ⟨pz,
      fw.trans (fz.weaken (by decide) fillGroup),?_⟩)).mono (by decide) le_rfl fun _ _ h => h
    intro j hj
    rw [S2795.Red.getD_map_range _ _ hj]
    exact az j hj
  · rw [if_neg h, if_neg h, ordinaryEq _ _ _ _ h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    refine (Run.steps su le_rfl (K := 6805) (B := 8) (P := GroupOut e t s) ?_).mono (by omega) le_rfl fun _ _ h => h
    refine Run.mono (P := GroupOut e t s) (K := 8 * laneK false + 21) (B := 8+0) ?_ (by decide) (by decide) (fun _ _ h => h)
    refine Run.bind (batch (b := false) (j := 0) 8 iu rfl pu u24 u26) (K' := 21) (B' := 0) ?_
    rintro v as ⟨pv,fv,hl,arr⟩
    have sw := sblkCold 197 1 skipB rfl (by decide) (by decide +kernel) v pv trivial
    refine (Run.steps sw (by decide) (K := 0) (Run.ret ⟨?_,
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _),?_⟩)).mono
      (by decide) le_rfl fun _ _ h => h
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block nextB := symRun {} (scut 219 3) 0x44c4#64 40

abbrev loopC := Reg.x20 :: Reg.x25 :: gc
def loopR (e : Frame) := hbR :: (0xd0000,0xd0100) :: (0xb0000,0xd0000) :: scratch e
def loopPC (i : Nat) : Word := if i < 512 then 0x439c#64 else 0x44d0#64

theorem nextRun (ht : t < 512) (pc : s.pc = 0x44c4#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W 512) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, ColdSteps s 3 3 u ∧ u.pc = loopPC (t+1) ∧ u.getReg .x20 = W (t+1) ∧
      u.getReg .x25 = W (base (t+1)) ∧ Fr loopC [] s u := by
  refine ⟨_,sblkCold 219 3 nextB rfl (by decide) (by decide +kernel) s pc trivial,?_,?_,?_,frR rfl rfl _⟩
  · ev [nextB.res,x20,x21,W,bv_ofNat_add,ult_nat (show t+1 < 2^64 by omega) (show 512 < 2^64 by decide),decide_eq_true_eq,loopPC]
  · ev [nextB.res,x20,W,bv_ofNat_add]
  · ev [nextB.res,x25,W,bv_ofNat_add]; congr 1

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

def smMaskCnt : Nat → Nat
  | 2 | 6 | 10 => 350
  | 3 | 7 | 11 => 440
  | 4 | 5 | 8 | 9 | 12 | 13 => 512
  | _ => 0

theorem smBlocks_eq (r : Nat) (h1 : 2 ≤ r) (h2 : r < 14) :
    ((List.range 512).map fun t => if smMasked r t then 5 else 8).sum = 4096 - 3 * smMaskCnt r := by
  interval_cases r <;> decide +kernel

theorem smCycles_eq (r : Nat) (h1 : 2 ≤ r) (h2 : r < 14) :
    ((List.range 512).map fun t => (if smMasked r t then 18433 else 7330) + 63).sum =
      3785216 + 11103 * smMaskCnt r := by
  interval_cases r <;> decide +kernel

theorem loopRun {tops : List (Node × Node)} (hp : pos < 2^40) (hr2 : 2 ≤ r) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x439c#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W 512) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0xd0000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    Run s (seqM (fun t => ftsGroupM pos r t (tops.getD t 0)) 512 0) (3785216 + 11103 * smMaskCnt r) (4096 - 3 * smMaskCnt r)
      fun u mg => mg.length = 512 ∧ Loop e s 512 mg u := by
  have lo := e.lo
  refine (Run.seqVar (Kf := fun t => (if smMasked r t then 18433 else 7330) + 63) (Bf := fun t => if smMasked r t then 5 else 8)
    (Loop e s) ?_ ⟨pc,x20,x25,Fr.refl _ _ _,fun _ h => by omega⟩).mono
    (by rw [smCycles_eq r hr2 hr]) (by rw [smBlocks_eq r hr2 hr]) (fun _ _ h => h)
  intro t mg u ht hmg inv
  have f := inv.fr
  have pair := htp t (by omega)
  have i : InputAt u pos r src t (tops.getD t 0) := by
    refine ⟨hp,hr,ht,hs,(f.1 _ (by decide)).trans x8,inv.h20,(f.1 _ (by decide)).trans x22,inv.h25,
      (f.1 _ (by decide)).trans x27,(f.2 _ ?_).trans posW,
      (nd_iff.mp pair.1).frame f.2 (by omega) ?_,(nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
      simp [loopR,hbR,scratch] <;> omega
  refine Run.andThenK (k := 3) (groupRun i (by rw [inv.pc,loopPC,if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_
  rintro v g ⟨pv,fv,gv⟩
  obtain ⟨w,sw,pw,w20,w25,fw⟩ := nextRun ht pv ((fv.1 _ (by decide)).trans inv.h20)
    ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
  refine ⟨w,sw,pw,w20,w25,(f.trans (fv.weaken (by decide) (subLoop e ht))).trans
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open FtsVerP (resRegs resMem)
open FtsOwn

variable {s u v : MachineState} {e : Frame} {r src : Nat}

shrincs_block enterB := symRun {} (scut 138 7) 0x4380#64 40
shrincs_block exitB := symRun {} (scut 222 7) 0x44d0#64 40
shrincs_block testB := symRun {} (scut 133 4) 0x436c#64 40
shrincs_block bypassB := symRun {} (scut 137 1) 0x437c#64 40

def passR (s : MachineState) := [hbR,(0xb0000,0xd0100),stk s 144]
abbrev passC := Reg.x20 :: callerClob
abbrev enterC := [Reg.x2, Reg.x25, Reg.x27]

structure SavedRegs (e : Frame) (s u : MachineState) : Prop where
  x24 : u.getMem e.sp = s.getReg .x24
  x25 : u.getMem (e.sp + 72#64) = s.getReg .x25
  x26 : u.getMem (e.sp + 80#64) = s.getReg .x26
  x27 : u.getMem (e.sp + 88#64) = s.getReg .x27

theorem enterRun (pc : s.pc = 0x4380#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), ColdSteps s 7 7 u ∧ u.pc = 0x439c#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧
      u.getReg .x25 = W 0xb0000 ∧ u.getReg .x27 = W 0xd0000 ∧
      SavedRegs e s u ∧ Fr enterC [stk s 144] s u := by
  have lo : 0xfe0000 + 144 ≤ (s.getReg .x2).toNat := sp.2.1
  have al := sp.1
  have e2 : (s.getReg .x2 + 18446744073709551520#64).toNat + 96 = (s.getReg .x2).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (s.getReg .x2).isLt; omega
  obtain ⟨e, he_sp⟩ : ∃ e : Frame, e.sp = s.getReg .x2 + 18446744073709551520#64 :=
    ⟨⟨s.getReg .x2 + 18446744073709551520#64, by omega, by omega, by omega⟩, rfl⟩
  have he : e.sp.toNat + 96 = (s.getReg .x2).toNat := by rw [he_sp]; exact e2
  have ha88 : s.getReg .x2 + 18446744073709551608#64 = e.sp + 88#64 := by
    rw [he_sp, BitVec.add_assoc]; exact congrArg (s.getReg .x2 + ·) (by decide)
  have ha80 : s.getReg .x2 + 18446744073709551600#64 = e.sp + 80#64 := by
    rw [he_sp, BitVec.add_assoc]; exact congrArg (s.getReg .x2 + ·) (by decide)
  have ha72 : s.getReg .x2 + 18446744073709551592#64 = e.sp + 72#64 := by
    rw [he_sp, BitVec.add_assoc]; exact congrArg (s.getReg .x2 + ·) (by decide)
  have ha0 : s.getReg .x2 + 18446744073709551520#64 = e.sp + 0#64 := by
    rw [he_sp, BitVec.add_zero]
  have st := sblkCold 138 7 enterB rfl (by decide) (by decide +kernel) s pc (by
    ev [enterB.res]
    rw [ha88, ha80, ha72, ha0]
    exact ⟨e.slotSafe (k := 88) (by decide) (by decide), e.slotSafe (k := 80) (by decide) (by decide),
      e.slotSafe (k := 72) (by decide) (by decide), e.slotSafe (k := 0) (by decide) (by decide)⟩)
  have m_ent : MemEqOutside [stk s 144] s (enterB.res.toState s) := by
    intro a ha
    rw [Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [enterB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha1 := ha _ (List.mem_singleton_self _); simp only [stk] at ha1
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval] <;> intro eq
    · have h1 := e.slot (k := 88) (by decide); rw [eq, ha88, h1] at ha1; omega
    · have h1 := e.slot (k := 80) (by decide); rw [eq, ha80, h1] at ha1; omega
    · have h1 := e.slot (k := 72) (by decide); rw [eq, ha72, h1] at ha1; omega
    · have h1 := e.slot (k := 0) (by decide); rw [eq, ha0, h1] at ha1; omega
  have hne : ∀ (a b : Word), a ≠ b → e.sp + a ≠ e.sp + b := fun a b h => by simpa [BitVec.add_right_inj] using h
  have hne0 : ∀ (b : Word), 0#64 ≠ b → e.sp ≠ e.sp + b := fun b h => by
    have := hne 0#64 b h; rwa [BitVec.add_zero] at this
  have ha0' : s.getReg .x2 + 18446744073709551520#64 = e.sp := he_sp.symm
  refine ⟨e, enterB.res.toState s, st, rfl, ha0', he, rfl, rfl, ?_, resRegs rfl s, m_ent⟩
  constructor
  · simp only [Result.toState_getMem, enterB.res, memEval, Addr.eval, E.eval, ha88, ha80, ha72, ha0',
      hne0 88#64 (by decide), hne0 80#64 (by decide), hne0 72#64 (by decide), ↓reduceIte]
  · simp only [Result.toState_getMem, enterB.res, memEval, Addr.eval, E.eval, ha88, ha80, ha72, ha0',
      hne 72#64 88#64 (by decide), hne 72#64 80#64 (by decide), ↓reduceIte]
  · simp only [Result.toState_getMem, enterB.res, memEval, Addr.eval, E.eval, ha88, ha80, ha72, ha0',
      hne 80#64 88#64 (by decide), ↓reduceIte]
  · simp only [Result.toState_getMem, enterB.res, memEval, Addr.eval, E.eval, ha88, ha80, ha72, ha0', ↓reduceIte]

theorem exitRun {mg : List (List Node)} (h : Loop e u 512 mg v) (sp : u.getReg .x2 = e.sp)
    (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 144] s u) :
    ∃ w, ColdSteps v 7 7 w ∧ w.pc = 0x2f4c#64 ∧ w.getReg .x20 = 0#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo
  have sv := sblkCold 222 7 exitB rfl (by decide) (by decide +kernel) v h.pc (by
    ev [exitB.res, v2]
    exact ⟨e.slotSafe (k := 88) (by decide) (by decide), e.slotSafe (k := 80) (by decide) (by decide),
      e.slotSafe (k := 72) (by decide) (by decide), e.slotSafe (k := 0) (by decide) (by decide)⟩)
  have keep : ∀ k < 96, k = 0 ∨ 72 ≤ k → v.getMem (e.sp + W k) = u.getMem (e.sp + W k) := by
    intro k hk hk'
    apply h.fr.2
    rw [e.slot hk]
    simp [loopR, hbR, scratch]; omega
  have k24 : v.getMem e.sp = s.getReg .x24 := by
    have h0 := keep 0 (by decide) (by decide)
    rw [show e.sp + W 0 = e.sp from BitVec.add_zero _] at h0
    exact h0.trans save.x24
  have k25 := (keep 72 (by decide) (by decide)).trans save.x25
  have k26 := (keep 80 (by decide) (by decide)).trans save.x26
  have k27 := (keep 88 (by decide) (by decide)).trans save.x27
  let w := exitB.res.toState v
  have rw' : RegsPreserved [.x2, .x20, .x24, .x25, .x26, .x27] v w := resRegs rfl v
  have w2 : w.getReg .x2 = s.getReg .x2 := by
    simp only [w, Result.toState_getReg, exitB.res, RegFile.get, E.eval, BinOp.eval, v2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (s.getReg .x2).isLt; omega
  have w24 : w.getReg .x24 = s.getReg .x24 := by
    simp only [w, Result.toState_getReg, exitB.res, RegFile.get, E.eval, Addr.eval, v2, BitVec.add_zero, k24]
  have w25 : w.getReg .x25 = s.getReg .x25 := by
    simp only [w, Result.toState_getReg, exitB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, v2, k25]
  have w26 : w.getReg .x26 = s.getReg .x26 := by
    simp only [w, Result.toState_getReg, exitB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, v2, k26]
  have w27 : w.getReg .x27 = s.getReg .x27 := by
    simp only [w, Result.toState_getReg, exitB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, v2, k27]
  refine ⟨w, sv, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases h2 : x = .x2; · subst h2; exact w2
    by_cases h24 : x = .x24; · subst h24; exact w24
    by_cases h25 : x = .x25; · subst h25; exact w25
    by_cases h26 : x = .x26; · subst h26; exact w26
    by_cases h27 : x = .x27; · subst h27; exact w27
    have hnot1 : x ∉ ([.x2, .x20, .x24, .x25, .x26, .x27] : List Reg) := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2 rfl
      · exact hx (by decide)
      · exact h24 rfl
      · exact h25 rfl
      · exact h26 rfl
      · exact h27 rfl
    have hnot2 : x ∉ loopC := by
      intro hm
      have hx' : x ∉ callerClob := fun hc => hx (by simp [passC, hc])
      simp only [loopC, gc, rc, List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | rfl | hm
      · exact hx (by decide)
      · exact h25 rfl
      · exact h26 rfl
      · exact h24 rfl
      · exact hx' hm
    have hnot3 : x ∉ enterC := by
      intro hm; simp only [enterC, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact h2 rfl
      · exact h25 rfl
      · exact h27 rfl
    exact (rw' x hnot1).trans ((h.fr.1 x hnot2).trans (f.1 x hnot3))
  · intro a ha
    simp [passR, stk, hbR] at ha
    exact (h.fr.2 a (by simp [loopR, hbR, scratch]; omega)).trans (f.2 a (by simp [stk]; omega))
  · intro _ _ i hi j hj
    have nd := h.row i hi j hj
    exact nd_iff.mpr ⟨nd.1, nd.2.1, nd.2.2⟩

def passK (r : Nat) := if 2 ≤ r ∧ r < 14 then 3785594 + 11103 * smMaskCnt r else 105
def passB (r : Nat) := if 2 ≤ r ∧ r < 14 then 4096 - 3 * smMaskCnt r else 0
def PassOut (s : MachineState) (r : Nat) (u : MachineState) (mg : List (List Node)) :=
  u.pc = 0x2f4c#64 ∧ u.getReg .x20 = 0#64 ∧ Fr passC (passR s) s u ∧ RowAt u r mg

attribute [local irreducible] seqM FtsOwn.Run

/-- All 512 children, with the original callee-saved registers restored (cold `CODE_SG_sm`!). -/
theorem mergePass {tops : List (Node × Node)} {gd : GoodDigest} (hr : r < 15)
    (hs : src = 0xa0000 ∨ src = 0xa8000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops)
    (pc : s.pc = 0x436c#64) (sp : StackMS s 144) (hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (x8 : s.getReg .x8 = W src) (x21 : s.getReg .x21 = W (nOwners gd.pos.U r))
    (x22 : s.getReg .x22 = W r) (posW : s.getMem 0x10e0#64 = W gd.pos.nat) :
    Run s (ftsMergeRowM gd.pos.nat r tops) (passK r) (passB r) (PassOut s r) := by
  have st := sblkCold 133 4 testB rfl (by decide) (by decide +kernel) s pc trivial
  let v := testB.res.toState s
  have fv : Fr passC (passR s) s v := frR rfl rfl _
  have pv : v.pc = if 2 ≤ r ∧ r < 14 then 0x4380#64 else 0x437c#64 := by
    ev [v, testB.res, x22]
    clear * - hr; revert r; decide +kernel
  unfold ftsMergeRowM passK passB
  split_ifs at pv ⊢ with hm
  · obtain ⟨hl, tp⟩ := htp.resolve_left (by omega)
    have hp : gd.pos.nat < 2 ^ 40 := by
      have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat; omega
    rw [nOwners, if_neg (by omega), if_neg (by omega)] at hl x21
    have vsp : StackMS v 144 := by unfold StackMS at sp ⊢; rwa [show v.getReg .x2 = s.getReg .x2 from rfl]
    have vhi : (v.getReg .x2).toNat ≤ RODATA_LO := by rwa [show v.getReg .x2 = s.getReg .x2 from rfl]
    obtain ⟨e, u, su, pu, u2, he, u25, u27, sv, fu⟩ := enterRun pv vsp vhi
    have mem : MemEqOutside [stk v 144] v u := fu.2
    have lo : 0x200000 + 144 ≤ (v.getReg .x2).toNat := by have := vsp.2.1; omega
    have tu := FtsSignP.tops_frame mem (by omega) hl.le (fun a l h => by simp [stk]; omega) tp
    have u8 : u.getReg .x8 = W src := (fu.1 .x8 (by decide)).trans x8
    have u20 : u.getReg .x20 = 0#64 := (fu.1 .x20 (by decide)).trans rfl
    have u21 : u.getReg .x21 = W 512 := (fu.1 .x21 (by decide)).trans x21
    have u22 : u.getReg .x22 = W r := (fu.1 .x22 (by decide)).trans x22
    have lp := loopRun hp hm.1 hm.2 hs hl tu pu u2 u8 u20 u21 u22 u25 u27
      ((mem _ (by simp [stk]; omega)).trans posW)
    refine (Run.steps (st.trans su) le_rfl (Run.andThenK (k := 7) lp fun z mg ⟨_, hz⟩ => ?_)).mono
      (by simp only [testB.res, enterB.res]; omega) le_rfl (fun _ _ h => h)
    obtain ⟨w, sw, pw, w20, fw, row⟩ := exitRun (r := r) hz u2 he sv fu
    have hpassR : passR v = passR s := by simp [passR, stk, show v.getReg .x2 = s.getReg .x2 from rfl]
    rw [hpassR] at fw
    exact ⟨w, sw, pw, w20, fv.trans fw, row⟩
  · have sw := sblkCold 137 1 bypassB rfl (by decide) (by decide +kernel) v pv trivial
    exact (Run.steps (st.trans sw) le_rfl (K := 0)
      (Run.ret ⟨rfl, rfl, fv.trans (frR rfl rfl _), fun l h => (hm ⟨l, h⟩).elim⟩)).mono
      (by decide) le_rfl fun _ _ h => h

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgPass
