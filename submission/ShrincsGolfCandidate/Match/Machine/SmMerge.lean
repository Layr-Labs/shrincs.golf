-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): `synRun` charges the three add calls (143/188)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SmRun
import ShrincsGolfCandidate.Match.Machine.SmMask

section E1SmStack

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

def scratch (e : Env gd p) : List (Nat × Nat) := [(e.sp.toNat + 8, e.sp.toNat + 72)]
def mergeRg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (e.sp.toNat + 8, e.sp.toNat + 104)]

theorem stackNe {b : Word} (h : ∀ r ∈ scratch e, b.toNat < r.1 ∨ r.2 ≤ b.toNat)
    (k : Nat) (hl : 8 ≤ k) (hh : k < 72) : b ≠ e.sp + BitVec.ofNat 64 k := by
  intro eq
  have hb := h _ (List.mem_singleton_self _)
  rw [eq, e.slot (by omega)] at hb
  simp only at hb
  omega

theorem keepOut {s t : MachineState} {b : BitVec 256} (hm : MemEqOutside (scratch e) s t)
    (h : Raw s ADDR_HOUT b) : Raw t ADDR_HOUT b := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [scratch, List.mem_singleton] at hr; subst hr
      left; simp [ADDR_HOUT]; omega)]
  exact h.w0
  exact h.w1
  exact h.w2
  exact h.w3

theorem savedRead (e : Env gd p) : Readable (e.sp + 72#64) := by
  unfold Readable
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨e.slotOk (k := 72) (by decide) (by decide), e.slotOk (k := 80) (by decide) (by decide),
    e.slotOk (k := 88) (by decide) (by decide), e.slotOk (k := 96) (by decide) (by decide)⟩

shrincs_block save1 := symRun {} (scut 61 4) 0x1e30#64 40
shrincs_block save2 := symRun {} (scut 65 7) 0x1e40#64 40

theorem synRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x1e30#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = e.sp + 72#64) (h11 : s.getReg .x11 = ADDR_HOUT)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s (e.sp + 72#64) a) (mb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 148 ∧ c ≤ 196 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblk 61 4 save1 rfl (by decide) s pc (by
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
  have ua : Raw u (e.sp + 72#64) a := by
    constructor
    all_goals
      rw [um _ (by
        intro r hr
        simp only [scratch, List.mem_singleton] at hr; subst hr
        right
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        first
        | exact le_of_eq (e.slot (k := 72) (by decide)).symm
        | rw [e.slot (k := 80) (by decide)]; omega
        | rw [e.slot (k := 88) (by decide)]; omega
        | rw [e.slot (k := 96) (by decide)]; omega)]
    exact ma.w0
    exact ma.w1
    exact ma.w2
    exact ma.w3
  have us : u.getMem (e.sp + 8#64) = s.getReg .x1 ∧ u.getMem (e.sp + 16#64) = ADDR_HOUT ∧
      u.getMem (e.sp + 24#64) = BitVec.ofNat 64 j := by
    simp [hu, Result.toState_getMem, save1.res, memEval, Addr.eval, E.eval, sp, h11, h12, BitVec.add_right_inj]
  have up : u.pc = 0x1da0#64 := rfl
  have u1 : u.getReg .x1 = 0x1e40#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 (savedRead e) ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblk 65 7 save2 rfl (by decide) v (vp.trans rfl) (by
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
  have wp : w.pc = 0x1da0#64 := rfl
  have w1 : w.getReg .x1 = 0x1e5c#64 := rfl
  have w10 : w.getReg .x10 = ADDR_HOUT := by
    simp only [hw, Result.toState_getReg, save2.res, RegFile.get, E.eval, BinOp.eval, v2, v16]
  have ws : w.getMem (e.sp + 8#64) = s.getReg .x1 ∧ Saved e w a j := by
    rw [show s.getReg .x1 = v.getMem (e.sp + 8#64) from ((vm _).trans us.1).symm]
    have v24 := (vm _).trans us.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hw, Result.toState_getMem, save2.res, memEval, Addr.eval, E.eval, v2, BitVec.add_right_inj, v24,
        ← vx, ← vy, abc, xyz]
  clear_value w
  have sw := (um.trans (memAll vm)).trans wm
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRun wp w10 (by unfold Readable; decide) (keepOut sw mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i,l,m,h,q,r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, ka, ca, hka, hca, st4, tp, tr, tm, tn⟩ := accumRun hj (xp.trans rfl) x2 xs xx xy
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  exact ⟨t, _, _, by simp only [save1.res, save2.res]; omega, by simp only [save1.res, save2.res]; omega, (((st.trans st1).trans st2).trans st3).trans st4, by rw [tp, xm, ws.1],
    join (join (join (join ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmStack

section E1SmPacket

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

structure Live (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Lv e r s where
  leaf : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)

variable {r : Nat} {s t : MachineState} {c : List Reg}

theorem Live.step (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside hashBufRange s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: .x3 :: allClob := by decide) : Live e r t :=
  ⟨h.toLv.step hr hm (fun i hi => hc i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)) hg,
    (hr _ (hc _ (by simp))).trans h.leaf⟩

theorem Live.stack (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside (mergeRg e) s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: .x3 :: allClob := by decide) : Live e r t := by
  have lo := e.lo
  have eq : ∀ a : Word, (a.toNat < 4096 ∨ 4192 ≤ a.toNat) →
      (a.toNat < e.sp.toNat + 8 ∨ e.sp.toNat + 104 ≤ a.toNat) → t.getMem a = s.getMem a := by
    intro a ha hb
    apply hm
    simp only [mergeRg, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exact ha
    exact hb
  refine ⟨⟨⟨(hr _ (hc _ (by simp))).trans h.x2, (hr _ (hc _ (by simp))).trans h.x8, ?_,
    (eq _ (by omega) (by omega)).trans h.ra, h.gp.trans hr (fun _ x => x) hg⟩,
    (hr _ (hc _ (by simp))).trans h.x9, (hr _ (hc _ (by simp))).trans h.x24,
    (hr _ (hc _ (by simp))).trans h.x21, ?_, ?_⟩, (hr _ (hc _ (by simp))).trans h.leaf⟩
  · intro a ha
    have hh := ha (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at hh
    exact (eq _ (ha (4096,4192) (by simp [Env.rg])) (by omega)).trans (h.mem a ha)
  · have := e.slot (k := 104) (by decide)
    exact (eq _ (by omega) (by omega)).trans h.rnd
  · intro d hd
    have := caps_le r
    refine (eq _ ?_ ?_).trans (h.digs _ hd) <;>
      rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)] <;> omega

def Done (e : Env gd p) (r : Nat) (s : MachineState) (nd : Node) : Prop :=
  Live e r s ∧ s.pc = 0x16c8#64 ∧ NodeRegs s .x10 .x11 .x12 nd

def ask (gd : GoodDigest) (r ow : Nat) (q : Node × Node) :=
  hQuery (wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2)

structure PacketAt (gd : GoodDigest) (r ow : Nat) (q : Node × Node) (s : MachineState) : Prop where
  x5 : s.getReg .x5 = 0#64
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  buf : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) =
    packet KIND_BGS_LEAF r (bgsWord1 gd.pos.nat 0 ow) (gd.ch.leaf r) 0 0 q.1 q.2 j

structure Args (gd : GoodDigest) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  hdr : s.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0
  l : NodeRegs s .x12 .x13 .x14 q.1
  h : NodeRegs s .x15 .x16 .x17 q.2

variable {ow ow' : Nat} {q : Node × Node}

theorem Args.step (h : Args gd r q s) (hr : RegsPreserved c s t)
    (hc : ∀ i ∈ [Reg.x10,.x12,.x13,.x14,.x15,.x16,.x17], i ∉ c := by decide) : Args gd r q t :=
  ⟨(hr _ (hc _ (by simp))).trans h.hdr, ⟨(hr _ (hc _ (by simp))).trans h.l.1,
    (hr _ (hc _ (by simp))).trans h.l.2.1, (hr _ (hc _ (by simp))).trans h.l.2.2⟩,
    ⟨(hr _ (hc _ (by simp))).trans h.h.1, (hr _ (hc _ (by simp))).trans h.h.2.1,
    (hr _ (hc _ (by simp))).trans h.h.2.2⟩⟩

shrincs_block hmmSm := symRun {} (Survive.CODE_hash_merge_m.take 17) Survive.VF_PC_hash_merge_m 20

theorem firstCall (pc : s.pc = Survive.VF_PC_hash_merge_m) (h : Live e r s) (arg : Args gd r q s)
    (word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 ow)) :
    Sim s (ask gd r ow q) 20 1 (fun t a => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT a ∧ PacketAt gd r ow q t ∧ RegsPreserved hashMergeMClob s t) := by
  have hobl : hmmSm.res.obligs s := by simp [Result.obligs, hmmSm.res, Oblig.all]
  have hst1 := symRun_sound hmmSm (CodeAt.sub Survive.codeAt_VF_hash_merge_m 0 17 (by decide)) s pc hobl
  set u := hmmSm.res.toState s
  have hregs1 : RegsPreserved hashMergeMClob s u := resRegs rfl s
  have hmem1 : MemEqOutside hashBufRange s u :=
    SymState.memEqOutside s _ fun kv hkv a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [hmmSm.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rintro rfl; simp only [Addr.eval, E.eval] at h0; revert h0; decide)
  have hu5 : u.getReg .x5 = 0#64 := rfl
  have hu10 : u.getReg .x10 = ADDR_HBUF := rfl
  have hu11 : u.getReg .x11 = 64#64 := rfl
  have hu12 : u.getReg .x12 = ADDR_HOUT := rfl
  have hbuf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      packet KIND_BGS_LEAF r (bgsWord1 gd.pos.nat 0 ow) (gd.ch.leaf r) 0 0 q.1 q.2 j := by
    unfold packet; intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, arg.hdr, arg.l.2.2, arg.h.2.2]
      exact packHdr0_or_pair_hiN KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 q.1 q.2
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, word]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, arg.l.1, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, arg.l.2.1, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, arg.h.1, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, arg.h.2.1, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmSm.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hf_ec : fetch Survive.verifyImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at Survive.codeAt_VF_hash_merge_m 17 0x00000073#32 rfl u rfl, decode_ecall]
  have hv := hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2 :=
    hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide) hbuf
  have hcomb := (SimRun.steps_then hst1 (SimRun.of_hash hf_ec hu5 hv hq)).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      exact Steps.of_ret Survive.codeAt_VF_hash_merge_m 18 rfl (writeHash u ans) (by rw [writeHash_pc]; rfl))
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  have hregsT : RegsPreserved hashMergeMClob s (writeHash u ans |>.setPC ((writeHash u ans).getReg .x1 &&& ~~~1#64)) :=
    fun reg hreg => by rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  have hmemT : MemEqOutside hashBufRange s (writeHash u ans |>.setPC ((writeHash u ans).getReg .x1 &&& ~~~1#64)) :=
    fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
      · exact hmem1 a ha
      all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  have hbufT : PacketAt gd r ow q (writeHash u ans |>.setPC ((writeHash u ans).getReg .x1 &&& ~~~1#64)) :=
    ⟨by rw [MachineState.getReg_setPC, writeHash_getReg, hu5],
     by rw [MachineState.getReg_setPC, writeHash_getReg, hu10],
     by rw [MachineState.getReg_setPC, writeHash_getReg, hu11],
     by rw [MachineState.getReg_setPC, writeHash_getReg, hu12],
     fun j hj => by
       rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _]
       · exact hbuf j hj
       all_goals (rw [hu12]; rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  refine ⟨⟨h.step hregsT hmemT, by change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg, hregs1 .x1 (by decide)],
    ⟨by rw [MachineState.getMem_setPC]; exact hw.1, by rw [MachineState.getMem_setPC]; exact hw.2.1,
     by rw [MachineState.getMem_setPC]; exact hw.2.2.1, by rw [MachineState.getMem_setPC]; exact hw.2.2.2⟩,
    hbufT, hregsT⟩, ?_⟩
  simp only [Cost, ExecCost.add, hmmSm.res, ask, wireBgsMerge, wireCircuit, mkQuery_blocks]; decide

theorem secondCall (pc : s.pc = 0x1fbc#64) (h : PacketAt gd r ow q s) :
    Sim s (ask gd r ow q) 1 1 (fun t a => t.pc = 0x1fc0#64 ∧ Raw t ADDR_HOUT a ∧
      RegsPreserved [] s t ∧ MemEqOutside hashBufRange s t) := by
  have hf : fetch Survive.verifyImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at Survive.codeAt_VF_sm 160 0x00000073#32 rfl s pc, decode_ecall]
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s = wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2 :=
    hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide) h.buf
  refine (SimRun.of_hash hf h.x5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words s a
  rw [h.x12] at hw
  refine ⟨⟨by rw [writeHash_pc,pc]; rfl, ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,
    writeHash_regsPreserved _ _ _, ?_⟩, by simp [Cost, wireBgsMerge, wireCircuit, mkQuery_blocks]⟩
  intro z hz
  have := hz (0x1000,0x1060) (by simp [hashBufRange])
  apply writeHash_getMem_ne
  all_goals rw [h.x12]; intro eq; have he := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at he; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmPacket

section E1SmCopy

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

def qcopyCodeSm : List (BitVec 32) := [
  0x000e3383#32, 0x007eb023#32, 0x008e0e13#32, 0x008e8e93#32, 0xffee18e3#32, 0x00008067#32]
shrincs_block qcopyStepSm := symRun {} (qcopyCodeSm.take 5) 0x10d8#64 6

private theorem codeAt_qcopy_sm : CodeAt Survive.verifyImage 0x10d8#64 qcopyCodeSm := by
  have link := CodeAt.sub Survive.codeAt_routines 0 6 (by rw [Survive.routineWords_length]; decide)
  rw [show (Survive.routineWords.drop 0).take 6 = qcopyCodeSm by decide +kernel] at link
  simpa using link

private theorem qcopy_loop_sm : ∀ (n : Nat) (s : MachineState) (a d : Nat),
    s.pc = 0x10d8#64 →
    s.getReg .x28 = BitVec.ofNat 64 a → s.getReg .x29 = BitVec.ofNat 64 d →
    s.getReg .x30 = BitVec.ofNat 64 (a + 8 * n) → 0 < n →
    a % 8 = 0 → d % 8 = 0 → a + 8 * n ≤ MEMORY_BYTES → d + 8 * n ≤ MEMORY_BYTES →
    (a + 8 * n ≤ d ∨ d + 8 * n ≤ a) →
    ∃ t, Steps Survive.verifyImage s (5 * n + 1) (5 * n + 1) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x7, .x28, .x29] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (d + 8 * i)) = s.getMem (BitVec.ofNat 64 (a + 8 * i))) ∧
      MemEqOutside [(d, d + 8 * n)] s t
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | k + 1, s, a, d, hp, h28, h29, h30, _, aa, ad, na, nd, sep => by
    have ha_ok : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na; omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na; omega)]; exact aa)
    have hd_ok : accessValid (BitVec.ofNat 64 d) 8 = true := accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at nd; omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at nd; omega)]; exact ad)
    have c5 : CodeAt Survive.verifyImage 0x10d8#64 (qcopyCodeSm.take 5) := by
      have h := CodeAt.sub codeAt_qcopy_sm 0 5 (by decide); simpa using h
    have st := symRun_sound qcopyStepSm c5 s hp (by
      simp only [Result.obligs, qcopyStepSm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h28, h29, BitVec.add_zero]
      exact ⟨hd_ok, ha_ok⟩)
    set u := qcopyStepSm.res.toState s
    have h28u : u.getReg .x28 = BitVec.ofNat 64 (a + 8) := by change s.getReg .x28 + 8#64 = _; rw [h28]; exact bv_ofNat_add a 8
    have h29u : u.getReg .x29 = BitVec.ofNat 64 (d + 8) := by change s.getReg .x29 + 8#64 = _; rw [h29]; exact bv_ofNat_add d 8
    have h30u : u.getReg .x30 = BitVec.ofNat 64 (a + 8 + 8 * k) := by change s.getReg .x30 = _; rw [h30]; congr 1; omega
    have h1u : u.getReg .x1 = s.getReg .x1 := rfl
    have hmu : u.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 a) := by
      simp [u, Result.toState_getMem, qcopyStepSm.res, memEval, Addr.eval, E.eval, h28, h29]
    have hfu : MemEqOutside [(d, d + 8)] s u := by
      intro x hx
      rw [show u = qcopyStepSm.res.toState s from rfl, Result.toState_getMem]
      refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
      simp only [qcopyStepSm.res, List.mem_singleton] at hk; subst hk
      simp only [Addr.eval, E.eval, BitVec.add_zero, h29]
      intro eq; have hbad := hx (d, d + 8) (List.mem_singleton_self _)
      rw [eq, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at nd; omega)] at hbad; omega
    have hne_eq : (BitVec.ofNat 64 (a + 8) != BitVec.ofNat 64 (a + 8 + 8 * k)) = decide (k ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na; omega),
        bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na; omega)]; omega
    have upc : u.pc = if k = 0 then 0x10d8#64 + 20#64 else 0x10d8#64 := by
      simp only [u, Result.toState_pc, qcopyStepSm.res, E.eval, BinOp.eval, CmpOp.eval]
      have hcmp : (s.getReg .x28 + 8#64 != s.getReg .x30) = decide (k ≠ 0) := by
        rw [show s.getReg .x28 + 8#64 = BitVec.ofNat 64 (a + 8) by rw [h28]; exact bv_ofNat_add a 8, h30,
          show a + 8 * (k + 1) = a + 8 + 8 * k by omega, hne_eq]
      simp only [hcmp]
      by_cases hk : k = 0 <;> simp [hk] <;> rfl
    have hst5 : Steps Survive.verifyImage s 5 5 u := Steps.of_eq st rfl rfl
    have hru : RegsPreserved [.x7, .x28, .x29] s u := resRegs rfl s
    clear_value u
    cases k with
    | zero =>
      simp only [if_true] at upc
      have hret := Steps.of_ret codeAt_qcopy_sm 5 rfl u upc
      let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
      refine ⟨t, Steps.of_eq (hst5.trans hret) rfl rfl,
        by change u.getReg .x1 &&& ~~~1#64 = _; rw [h1u],
        fun r hr => by rw [show t = _ from rfl, MachineState.getReg_setPC]; exact hru r hr,
        fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [t, hmu],
        fun x hx => by rw [show t = _ from rfl, MachineState.getMem_setPC]; exact hfu x hx⟩
    | succ k' =>
      simp only [Nat.succ_ne_zero, if_false] at upc
      obtain ⟨t, ht, tpc, hrt, hmt, hft⟩ := qcopy_loop_sm (k' + 1) u (a + 8) (d + 8) upc h28u h29u h30u
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hst5.trans ht) (by omega) (by omega), by rw [tpc, h1u],
        hru.trans hrt (by decide) (by decide), ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          refine (hft _ ?_).trans hmu
          intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at nd; omega)]; omega
        | succ i' =>
          have := hmt i' (by omega)
          rw [show d + 8 + 8 * i' = d + 8 * (i' + 1) by omega, show a + 8 + 8 * i' = a + 8 * (i' + 1) by omega] at this
          rw [this]; exact hfu _ (by
            intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg
            rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at na; omega)]; omega)
      · intro x hx
        have hsub : MemEqOutside [(d + 8, d + 8 + 8 * (k' + 1))] u t := hft
        have hx' := hx (d, d + 8 * (k' + 1 + 1)) (List.mem_singleton_self _)
        rw [hsub x (by intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg; omega)]
        exact hfu x (by intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg; omega)

shrincs_block cpPre := symRun {} (scut 151 5) 0x1f98#64 40
shrincs_block cpPost := symRun {} (scut 156 4) 0x1fac#64 40
shrincs_block toSyn := symRun {} (scut 161 4) 0x1fc0#64 40
shrincs_block exitSyn := symRun {} (scut 165 1) 0x1fd0#64 40

variable {r ow ow' j : Nat} {s : MachineState} {q : Node × Node} {a b : BitVec 256}

theorem stackFar (e : Env gd p) (k : Nat) (hk : k < 144) (z : Word) (hz : z.toNat < 0x200000) :
    z ≠ e.sp + BitVec.ofNat 64 k := by
  intro h
  have := e.lo
  rw [h,e.slot hk] at hz
  omega

theorem copyRun (pc : s.pc = 0x1f98#64) (h : Live e r s) (ha : Raw s ADDR_HOUT a)
    (buf : PacketAt gd r ow q s) (x26 : s.getReg .x26 = BitVec.ofNat 64 ow') (ho : ow' < 2^16) :
    ∃ t, Steps Survive.verifyImage s 30 30 t ∧ t.pc = 0x1fbc#64 ∧ Live e r t ∧
      t.getReg .x25 = s.getReg .x25 ∧ Raw t (e.sp + 72#64) a ∧ PacketAt gd r ow' q t := by
  have hlo : 0x200000 ≤ e.sp.toNat := e.lo
  have hhi := e.hi
  unfold Survive.RO_FOLD_ODD at hhi
  have st0 := sblk 151 5 cpPre rfl (by decide) s pc (by simp [Result.obligs, cpPre.res, Oblig.all])
  set u := cpPre.res.toState s
  have ur : RegsPreserved [.x1, .x6, .x28, .x29, .x30] s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have u1 : u.getReg .x1 = 0x1fac#64 := rfl
  have u28 : u.getReg .x28 = BitVec.ofNat 64 0x1040 := buf.x12
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (e.sp.toNat + 72) := by
    change s.getReg .x2 + 72#64 = _; rw [h.x2]
    apply BitVec.eq_of_toNat_eq
    rw [e.slot (k := 72) (by decide), bv_ofNat_toNat_of_lt (by omega)]
  have u30 : u.getReg .x30 = BitVec.ofNat 64 (0x1040 + 8 * 4) := by
    change s.getReg .x12 + 32#64 = _; rw [buf.x12]; rfl
  have ha_sp : 0x1040 + 8 * 4 ≤ e.sp.toNat + 72 := by omega
  have hsp_al : (e.sp.toNat + 72) % 8 = 0 := by have := e.al; omega
  have hsp_mem : e.sp.toNat + 72 + 8 * 4 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  obtain ⟨v, st1, vpc, vr, vm, vmem⟩ := qcopy_loop_sm 4 u 0x1040 (e.sp.toNat + 72) rfl u28 u29 u30 (by decide) (by decide) hsp_al (by decide) hsp_mem (Or.inl ha_sp)
  rw [u1] at vpc
  have v10 : v.getReg .x10 = ADDR_HBUF := (vr .x10 (by decide)).trans buf.x10
  have st2 := sblk 156 4 cpPost rfl (by decide) v (vpc.trans rfl) (by
    simp only [Result.obligs, cpPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v10]
    decide)
  set t := cpPost.res.toState v
  have tr : RegsPreserved [.x1, .x26] v t := resRegs rfl v
  have tm : MemEqOutside (mergeRg e) s t := by
    intro z hz
    have hh := hz (0x1000,0x1060) (by simp [mergeRg])
    have hs := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh hs
    rw [show t = cpPost.res.toState v from rfl, Result.toState_getMem]
    refine (memEval_eq_of_ne _ _ _ fun kv hk => ?_).trans ((vmem z ?_).trans (um z))
    · simp only [cpPost.res, List.mem_singleton] at hk; subst hk
      simp only [Addr.eval, E.eval, v10]
      intro eq; rw [eq] at hh; simp [ADDR_HBUF] at hh
    · intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg; omega
  have hrAll : RegsPreserved [.x1, .x6, .x7, .x26, .x28, .x29, .x30] s t :=
    (ur.trans (c := [.x1, .x6, .x7, .x28, .x29, .x30]) vr (by decide) (by decide)).trans tr (by decide) (by decide)
  have d72 : e.sp + 72#64 = BitVec.ofNat 64 (e.sp.toNat + 72) := by
    apply BitVec.eq_of_toNat_eq; rw [e.slot (k := 72) (by decide), bv_ofNat_toNat_of_lt (by omega)]
  have d80 : e.sp + 72#64 + 8#64 = BitVec.ofNat 64 (e.sp.toNat + 72 + 8) := by rw [d72]; exact bv_ofNat_add _ _
  have d88 : e.sp + 72#64 + 16#64 = BitVec.ofNat 64 (e.sp.toNat + 72 + 16) := by rw [d72]; exact bv_ofNat_add _ _
  have d96 : e.sp + 72#64 + 24#64 = BitVec.ofNat 64 (e.sp.toNat + 72 + 24) := by rw [d72]; exact bv_ofNat_add _ _
  have hkeep (k : Nat) (hk : k < 4) : t.getMem (BitVec.ofNat 64 (e.sp.toNat + 72 + 8 * k)) = v.getMem (BitVec.ofNat 64 (e.sp.toNat + 72 + 8 * k)) := by
    rw [show t = cpPost.res.toState v from rfl, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [cpPost.res, List.mem_singleton] at hkv; subst hkv
    simp only [Addr.eval, E.eval, v10]; intro eq
    have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this
    simp [ADDR_HBUF] at this; omega
  refine ⟨t, Steps.of_eq ((st0.trans st1).trans st2) rfl rfl, rfl, h.stack hrAll tm, hrAll _ (by decide), ?_,
    (hrAll _ (by decide)).trans buf.x5, (hrAll _ (by decide)).trans buf.x10,
    (hrAll _ (by decide)).trans buf.x11, (hrAll _ (by decide)).trans buf.x12, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [d72]; simpa using (hkeep 0 (by decide)).trans ((vm 0 (by decide)).trans ((um _).trans ha.w0))
    · rw [d80]; simpa using (hkeep 1 (by decide)).trans ((vm 1 (by decide)).trans ((um _).trans ha.w1))
    · rw [d88]; simpa using (hkeep 2 (by decide)).trans ((vm 2 (by decide)).trans ((um _).trans ha.w2))
    · rw [d96]; simpa using (hkeep 3 (by decide)).trans ((vm 3 (by decide)).trans ((um _).trans ha.w3))
  · intro i hi
    have addr := word1 gd.pos.nat ow' (lt_trans (posNat_lt gd.pos) (by decide)) ho
    have hbd : (ADDR_HBUF + BitVec.ofNat 64 (8*i)).toNat < 0x1100 := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
    have hv_eq : v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*i)) = s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*i)) :=
      (vmem _ (by intro rg hrg; simp only [List.mem_singleton] at hrg; subst hrg; omega)).trans (um _)
    rw [show t = cpPost.res.toState v from rfl, Result.toState_getMem]
    simp only [cpPost.res, memEval, Addr.eval, E.eval, BinOp.eval, v10,
      (vr .x8 (by decide)).trans h.x8, (vr .x26 (by decide)).trans x26, BitVec.reduceToNat, Nat.reduceMod, addr, hv_eq, buf.buf i hi]
    have hi1 : ADDR_HBUF + BitVec.ofNat 64 (8*i) = ADDR_HBUF + 8#64 ↔ i = 1 := by
      constructor
      · intro eq; have := congrArg BitVec.toNat eq; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] at this; omega
      · rintro rfl; rfl
    simp only [hi1, packet]
    split_ifs <;> first | rfl | omega

theorem keepSaved {t : MachineState} (hm : MemEqOutside hashBufRange s t) (ha : Raw s (e.sp + 72#64) a) :
    Raw t (e.sp + 72#64) a := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [hashBufRange, List.mem_singleton] at hr; subst hr
      right
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      first
      | rw [e.slot (k := 72) (by decide)]; omega
      | rw [e.slot (k := 80) (by decide)]; omega
      | rw [e.slot (k := 88) (by decide)]; omega
      | rw [e.slot (k := 96) (by decide)]; omega)]
  exact ha.w0
  exact ha.w1
  exact ha.w2
  exact ha.w3

theorem synthEnd (h : Live e r s) (pc : s.pc = 0x1fc0#64) (hj : j < 3)
    (x12 : s.getReg .x12 = ADDR_HOUT) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (ha : Raw s (e.sp + 72#64) a) (hb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 153 ∧ c ≤ 201 ∧ Steps Survive.verifyImage s k c t ∧ Done e r t (smSyn (smA j) a b) := by
  have st := sblk 161 4 toSyn rfl (by decide) s pc (by simp [Result.obligs, toSyn.res, Oblig.all])
  set u := toSyn.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have u1 : u.getReg .x1 = 0x1fd0#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := by
    simp only [hu, Result.toState_getReg, toSyn.res, RegFile.get, E.eval, BinOp.eval, h.x2]
  have ul := h.step ur (memAll um)
  obtain ⟨v, ks, cs, hks, hcs, st1, vp, vr, vm, vn⟩ := synRun hj (s := u) rfl ul.x2 u10 x12 x25
    (keepSaved (memAll um) ha) (keepOut (e := e) (memAll um) hb)
  have vm' : MemEqOutside (mergeRg e) u v := by
    intro z hz
    have hh := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh
    apply vm
    intro i hi
    simp only [scratch, List.mem_singleton] at hi
    subst hi; simp only; omega
  rw [u1] at vp
  have st2 := sblk 165 1 exitSyn rfl (by decide) v (vp.trans rfl) (by simp [Result.obligs, exitSyn.res, Oblig.all])
  have tr : RegsPreserved [] v (exitSyn.res.toState v) := resRegs rfl v
  exact ⟨_, _, _, by simp only [toSyn.res, exitSyn.res]; omega, by simp only [toSyn.res, exitSyn.res]; omega, (st.trans st1).trans st2, (ul.stack vr vm').step tr (memAll (resMem rfl v)), rfl, vn⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmCopy

section E1SmLane

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

shrincs_block sel := symRun {} (scut 138 3) 0x1f64#64 40
shrincs_block pair01 := symRun {} (scut 141 5) 0x1f70#64 40
shrincs_block pair2 := symRun {} (scut 146 2) 0x1f84#64 40
shrincs_block toFirst := symRun {} (scut 148 3) 0x1f8c#64 40

variable {s : MachineState} {r j u : Nat} {q : Node × Node}

def ownerPair (s : MachineState) (u j : Nat) : Prop :=
  s.getReg .x7 = BitVec.ofNat 64 (smOwner u (smFst j)) ∧ s.getReg .x26 = BitVec.ofNat 64 (smOwner u (smSnd j))

def selRegs : List Reg := [.x5,.x6,.x7,.x26]

theorem pairRun (pc : s.pc = 0x1f64#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    ∃ t k, k ≤ 8 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1f8c#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ownerPair t u j := by
  have st := sblk 138 3 sel rfl (by decide) s pc (by simp [Result.obligs, sel.res, Oblig.all])
  set v := sel.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1f84#64 else 0x1f70#64 := by
    simp only [hv, Result.toState_pc, sel.res, E.eval, CmpOp.eval, x25]
    clear * - hj; revert j; decide
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (u/8) := by
    simp only [hv, Result.toState_getReg, sel.res, RegFile.get, E.eval, BinOp.eval, x22]
    rw [show (63#64 : Word) = BitVec.ofNat 64 (2^6-1) from rfl, bv_and_mask_eq _ 6 (by decide), bv_ofNat_toNat_of_lt (by have := owner_lt gd r; omega), hc]; rfl
  have v25 := (vr _ (by decide)).trans x25
  clear_value v
  split at vp
  · rename_i h
    subst j
    have st1 := sblk 146 2 pair2 rfl (by decide) v vp (by simp [Result.obligs, pair2.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair2.res.toState v) := resRegs rfl v
    refine ⟨_, 5, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair2.res) rfl v z).trans (vm z), ?_⟩
    constructor <;> simp only [Result.toState_getReg, pair2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact bv_ofNat_add (u/8) 384
    exact bv_ofNat_add (u/8) 448
  · rename_i h
    have st1 := sblk 141 5 pair01 rfl (by decide) v vp (by simp [Result.obligs, pair01.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair01.res.toState v) := resRegs rfl v
    refine ⟨_, 8, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair01.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (u/8) + 256#64 = BitVec.ofNat 64 (u/8 + 256) := bv_ofNat_add _ 256
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, pair01.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 0
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 64

theorem synthRaw {v : MachineState} {f g : Nat} (vp : v.pc = 0x1f8c#64) (hj : j < 3)
    (h : Live e r v) (arg : Args gd r q v) (x25 : v.getReg .x25 = BitVec.ofNat 64 j)
    (v7 : v.getReg .x7 = BitVec.ofNat 64 f) (v26 : v.getReg .x26 = BitVec.ofNat 64 g)
    (hf : f < 2^16) (hs : g < 2^16) :
    Sim v (do
      let a ← ask gd r f q
      let b ← ask gd r g q
      pure (smSyn (smA j) a b)) 255 2 (Done e r) := by
  have st1 := sblk 148 3 toFirst rfl (by decide) v vp (by simp [Result.obligs, toFirst.res, Oblig.all])
  set w := toFirst.res.toState v with hw
  have wr : RegsPreserved [.x1,.x7,.x11] v w := resRegs rfl v
  have wl := h.step wr (memAll (resMem rfl v))
  have w1 : w.getReg .x1 = 0x1f98#64 := rfl
  have w11 : w.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 f) := by
    have v8 := h.x8
    simp only [hw, Result.toState_getReg, toFirst.res, RegFile.get, E.eval, BinOp.eval, v7, v8, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) hf
  have wp : w.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value w
  refine Sim.mono (K := (3 + (20 + (30 + (1 + (201 + 0)))))) (B := 1 + (1 + 0)) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st1 3 le_rfl le_rfl ?_
  refine Sim.bind (firstCall wp wl (arg.step wr) w11) ?_
  rintro x a ⟨xl,xp,xa,buf,xr⟩
  rw [w1] at xp
  have x26 := (xr _ (by decide)).trans ((wr _ (by decide)).trans v26)
  have xj := (xr _ (by decide)).trans ((wr _ (by decide)).trans x25)
  obtain ⟨y,st2,yp,yl,y25,ya,yb⟩ := copyRun (xp.trans rfl) xl xa buf x26 hs
  refine Sim.steps st2 30 le_rfl le_rfl (Sim.bind (secondCall yp yb) ?_)
  rintro z b ⟨zp,zb,zr,zm⟩
  obtain ⟨t, ke, ce, hke, hce, st3, done⟩ := synthEnd (yl.step zr zm) zp hj ((zr _ (by decide)).trans yb.x12)
    ((zr _ (by decide)).trans (y25.trans xj)) (keepSaved zm ya) zb
  exact Sim.steps st3 201 (by omega) hce (Sim.pure done)

theorem synthRun (pc : s.pc = 0x1f64#64) (hj : j < 3) (_hu : u < 512)
    (h : Live e r s) (arg : Args gd r q s)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    Sim s (do
      let a ← ask gd r (smOwner u (smFst j)) q
      let b ← ask gd r (smOwner u (smSnd j)) q
      pure (smSyn (smA j) a b)) 263 2 (Done e r) := by
  have hb := smFst_snd j
  have hf : smOwner u (smFst j) < 2^16 := by unfold smOwner; omega
  have hs : smOwner u (smSnd j) < 2^16 := by unfold smOwner; omega
  obtain ⟨v,k,hk,st,vp,vr,vm,v7,v26⟩ := pairRun pc hj x22 x25 hc
  exact Sim.steps st 8 hk hk (synthRaw vp hj (h.step vr (memAll vm)) (arg.step vr) ((vr _ (by decide)).trans x25) v7 v26 hf hs)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmLane

section E1SmMerge

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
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
variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

shrincs_block toMask := symRun {} (scut 123 5) 0x1f28#64 40
shrincs_block branchMask := symRun {} (scut 128 1) 0x1f3c#64 40
shrincs_block branchLane := symRun {} (scut 129 3) 0x1f40#64 40
shrincs_block rawCall := symRun {} (scut 132 1) 0x1f4c#64 40
shrincs_block rawRed := symRun {} (scut 133 2) 0x1f50#64 40
shrincs_block rawRet := symRun {} (scut 135 1) 0x1f58#64 40
shrincs_block oldCall := symRun {} (scut 136 1) 0x1f5c#64 40
shrincs_block oldRed := symRun {} (scut 137 1) 0x1f60#64 40
shrincs_block oldNode := symRun {} ((Survive.CODE_bgs_verify.drop 61).take 2) 0x16c0#64 40

structure Ready (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  live : Live e r s
  arg : Args gd r q s
  word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  ow : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)

variable {s t : MachineState} {r : Nat} {q : Node × Node}

def prepRegs : List Reg := [.x1,.x3,.x5,.x6,.x7,.x25,.x28,.x29]
theorem Ready.step (h : Ready e r q s) (hr : RegsPreserved prepRegs s t) (hm : ∀ a, t.getMem a = s.getMem a) :
    Ready e r q t :=
  ⟨h.live.step hr (memAll hm), h.arg.step hr, (hr _ (by decide)).trans h.word, (hr _ (by decide)).trans h.ow⟩

theorem plainRun (pc : s.pc = 0x1f5c#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (chainNodeOf ans)) 43 1 (Done e r) := by
  have st := sblk 136 1 oldCall rfl (by decide) s pc (by simp [Result.obligs, oldCall.res, Oblig.all])
  set v := oldCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1f60#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (1 + (2 + (19 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,_,_⟩
  rw [v1] at wp
  have st1 := sblk 137 1 oldRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, oldRed.res, Oblig.all])
  set u := oldRed.res.toState w
  have ur : RegsPreserved [] w u := resRegs rfl w
  have ul := wl.step ur (memAll (resMem rfl w))
  have st2 := blk 61 2 oldNode rfl (by decide) u rfl (by simp [Result.obligs, oldNode.res, Oblig.all])
  set x := oldNode.res.toState u
  have xr : RegsPreserved [.x1,.x13] u x := resRegs rfl u
  have xl := ul.step xr (memAll (resMem rfl u))
  have x1 : x.getReg .x1 = 0x16c8#64 := rfl
  have x13 : x.getReg .x13 = 135#64 := rfl
  obtain ⟨y, st3, yp, y1,y2,y3,yr,ym⟩ := Survive.houtNodeChain_p6e x rfl a x13 wa.w0 wa.w1 wa.w2
  rw [x1] at yp
  exact Sim.steps st1 1 le_rfl le_rfl (Sim.steps st2 2 le_rfl le_rfl (Sim.steps st3 19 (by decide) le_rfl
    (Sim.pure ⟨xl.step yr (memAll ym), yp.trans rfl, y1, y2, y3⟩)))

theorem rawRun (pc : s.pc = 0x1f4c#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (mergeNodeOf ans)) 78 1 (Done e r) := by
  have st := sblk 132 1 rawCall rfl (by decide) s pc (by simp [Result.obligs, rawCall.res, Oblig.all])
  set v := rawCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1f50#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (2 + (54 + (1 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,buf,_⟩
  rw [v1] at wp
  have st1 := sblk 133 2 rawRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, rawRed.res, Oblig.all])
  set x := rawRed.res.toState w
  have xr : RegsPreserved work w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x1f58#64 := rfl
  obtain ⟨y, st2, yp, yr, ym, yx, _⟩ := redRun (s := x) rfl buf.x12 (by unfold Readable; decide)
    (keepOut (e := e) (memAll xm) wa)
  rw [x1] at yp
  have st3 := sblk 135 1 rawRet rfl (by decide) y (yp.trans rfl) (by simp [Result.obligs, rawRet.res, Oblig.all])
  have tr : RegsPreserved [] y (rawRet.res.toState y) := resRegs rfl y
  have tl := (xl.step yr (memAll ym)).step tr (memAll (resMem rfl y))
  exact Sim.steps st1 2 le_rfl le_rfl (Sim.steps st2 54 (by decide) le_rfl (Sim.steps st3 1 le_rfl le_rfl
    (Sim.pure ⟨tl, rfl, toNode (yx.trans (sm_red a).1)⟩)))

theorem childBits (gd : GoodDigest) (r : Nat) (hl : 2 ≤ r) (hh : r < 14) :
    let ow := gd.owner r
    let lf := gd.ch.leaf r
    ((BitVec.ofNat 64 ow <<< 3 ||| BitVec.ofNat 64 lf) &&& 511#64) = BitVec.ofNat 64 (child r ow lf) ∧
      child r ow lf / 8 = ow % 64 := by
  have he : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hl, hh]
  have hw := owner_lt gd r
  have hf := leaf_lt gd (r := r) (by omega)
  rw [he] at hf
  dsimp only [CodeW.child]
  rw [he, BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega),
    show (511#64 : Word) = BitVec.ofNat 64 (2^9-1) from rfl, bv_and_mask_eq _ _ (by decide),
    bv_ofNat_toNat_of_lt (by omega)]
  constructor
  · congr 1; omega
  · omega

shrincs_block lane1 := symRun {} (qcut 10 4) 0x1d00#64 40
shrincs_block select1 := symRun {} (qcut 14 3) 0x1d10#64 40
shrincs_block pair1a := symRun {} (qcut 17 5) 0x1d1c#64 40
shrincs_block pair1b := symRun {} (qcut 22 3) 0x1d30#64 40

def base1 (ow : Nat) := ow % 32 + 256 * (ow / 256)

theorem base1_eq (ow lf j : Nat) (hl : lf < 16) :
    smOwnerAt 1 (smGroup 1 ow lf) j = base1 ow + 32*j := by
  simp only [smOwnerAt, smGroup, if_true, CodeW.child, show CodeW.roundL 1 = 4 from rfl, base1]
  omega

theorem mask1 : ∀ ow < 512, (BitVec.ofNat 64 ow &&& 287#64) = BitVec.ofNat 64 (base1 ow) ∧
    ((BitVec.ofNat 64 ow >>> 5) &&& 7#64) = BitVec.ofNat 64 (smLaneAt 1 ow) := by decide +kernel

theorem pairRun1 {j : Nat} (pc : s.pc = 0x1d10#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner 1)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ t k, k ≤ 8 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1f8c#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smFst j) ∧
      t.getReg .x26 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smSnd j) := by
  have st := qblk 14 3 select1 rfl (by decide) s pc (by simp [Result.obligs, select1.res, Oblig.all])
  set v := select1.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1d30#64 else 0x1d1c#64 := by
    simp only [hv, Result.toState_pc, select1.res, E.eval, CmpOp.eval, x25]
    clear * - hj; revert j; decide
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (base1 (gd.owner 1)) := by
    simp only [hv, Result.toState_getReg, select1.res, RegFile.get, E.eval, BinOp.eval, x22]
    exact (mask1 _ (owner_lt gd 1)).1
  have v25 := (vr _ (by decide)).trans x25
  clear_value v
  split at vp
  · rename_i h
    subst j
    have st1 := qblk 22 3 pair1b rfl (by decide) v vp (by simp [Result.obligs, pair1b.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1b.res.toState v) := resRegs rfl v
    refine ⟨_, 6, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1b.res) rfl v z).trans (vm z), ?_, ?_⟩ <;>
      simp only [Result.toState_getReg, pair1b.res, RegFile.get, E.eval, BinOp.eval, v5]
    · exact bv_ofNat_add _ 192
    · exact bv_ofNat_add _ 224
  · rename_i h
    have st1 := qblk 17 5 pair1a rfl (by decide) v vp (by simp [Result.obligs, pair1a.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1a.res.toState v) := resRegs rfl v
    refine ⟨_, 8, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1a.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (base1 (gd.owner 1)) + 128#64 = BitVec.ofNat 64 (base1 (gd.owner 1) + 128) := bv_ofNat_add _ 128
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, pair1a.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 0
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 32

theorem merge1 (pc : s.pc = 0x1d00#64) (h : Ready e 1 q s)
    (hm : smMaskedAt gd.pos.U 1 (child 1 (gd.owner 1) (gd.ch.leaf 1)) = true) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat 1 (gd.owner 1) (gd.ch.leaf 1) q) 267 2 (Done e 1) := by
  have st := qblk 10 4 lane1 rfl (by decide) s pc (by simp [Result.obligs, lane1.res, Oblig.all])
  set w := lane1.res.toState s with hw
  have wh := h.step (t := w) (resRegs rfl s) (resMem rfl s)
  have ho := owner_lt gd 1
  have hl : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
  have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLaneAt 1 (gd.owner 1)) := by
    simp only [hw, Result.toState_getReg, lane1.res, RegFile.get, E.eval, BinOp.eval, h.ow]
    exact (mask1 _ ho).2
  have wp : w.pc = if smLaneAt 1 (gd.owner 1) < 3 then 0x1d10#64 else 0x1f4c#64 := by
    simp only [hw, Result.toState_pc, lane1.res, E.eval, CmpOp.eval, BinOp.eval, h.ow, BitVec.reduceToNat, Nat.reduceMod, (mask1 _ ho).2]
    have bound : smLaneAt 1 (gd.owner 1) < 8 := Nat.mod_lt _ (by decide)
    generalize smLaneAt 1 (gd.owner 1) = j at bound ⊢
    clear * - bound; revert j; decide +kernel
  clear_value w
  refine Sim.steps (K := 263) st 4 le_rfl le_rfl ?_
  unfold ftsVerifyMergeM smExtraAt
  split at wp
  · rename_i hj
    simp only [hm, hj, decide_true, Bool.and_self, if_true, base1_eq _ _ _ hl]
    obtain ⟨v,k,hk,st1,vp,vr,vm,v7,v26⟩ := pairRun1 wp hj wh.ow w25
    refine Sim.steps (K := 255) st1 8 hk hk ?_
    have hb := smFst_snd (smLaneAt 1 (gd.owner 1))
    exact synthRaw vp hj (wh.live.step vr (memAll vm)) (wh.arg.step vr)
      ((vr _ (by decide)).trans w25) v7 v26 (by unfold base1; omega) (by unfold base1; omega)
  · rename_i hj
    simp only [hm,hj,decide_false,Bool.and_false,Bool.false_eq_true,if_false,if_true]
    exact (rawRun wp wh).mono (by decide) (by decide) (fun _ _ x => x)


theorem dispatch (hr : r < 14) (pc : s.pc = 0x1f28#64) (h : Ready e r q s) :
    ∃ t k, k ≤ 39 ∧ Steps Survive.verifyImage s k k t ∧ Ready e r q t ∧
      t.pc = if smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r)) then
        (if r = 1 then 0x1d00#64 else 0x1f40#64) else 0x1f5c#64 := by
  have st := sblk 123 5 toMask rfl (by decide) s pc (by simp [Result.obligs, toMask.res, Oblig.all])
  set v := toMask.res.toState s with hv
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  obtain ⟨u,n,hn,z,same,up⟩ := routeStart hr (s := v) rfl vh.live.toLv
  have uh := vh.step (z.regs.mono (by decide)) z.mem
  by_cases zero : r = 0
  · subst r
    exact ⟨u,5+n,by omega,st.trans z.run,uh,by simpa [smMaskedAt,smMasks] using up⟩
  rw [if_neg zero] at up
  have u5 : 2 ≤ r → u.getReg .x5 = BitVec.ofNat 64 (child r (gd.owner r) (gd.ch.leaf r)) := by
    intro hl
    simp only [same,hv,Result.toState_getReg,toMask.res,RegFile.get,E.eval,BinOp.eval,h.ow,h.live.leaf]
    exact (childBits gd r hl hr).1
  have u6 : u.getReg .x6 = BitVec.ofNat 64 r := (same _).trans h.live.x9
  have u1 : u.getReg .x1 = 0x1f3c#64 := same _
  have one : r = 1 → ((u.getReg .x22 <<< 4 ||| u.getReg .x23) &&& 511#64) =
      BitVec.ofNat 64 (child r (gd.owner r) (gd.ch.leaf r)) := by
    intro eq
    subst r
    have ho := owner_lt gd 1
    have hl : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
    rw [uh.ow,uh.live.leaf,BitVec.or_comm,bv_or_shift_eq_add (by omega) (by decide) (by omega),
      show (511#64 : Word) = BitVec.ofNat 64 (2^9-1) from rfl,bv_and_mask_eq _ _ (by decide),
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [CodeW.child,show CodeW.roundL 1 = 4 from rfl]; congr 1; omega
  obtain ⟨w,m,hm,z',wp,w5⟩ := routeRun (j := child r (gd.owner r) (gd.ch.leaf r)) hr (by omega) (Nat.mod_lt _ (by decide : 0 < 512))
    up u1 uh.live.toLv u6 u5 one
  have wh := uh.step (z'.regs.mono (by decide)) z'.mem
  have start := (st.trans z.run).trans z'.run
  unfold maskPC at wp
  split at wp
  · rename_i eq
    obtain ⟨hit,eq⟩ := Bool.and_eq_true_iff.mp eq
    exact ⟨w,5+n+m,by omega,start,wh,by rw [if_pos hit,if_pos (of_decide_eq_true eq)]; exact wp⟩
  · rename_i eq
    have st2 := sblk 128 1 branchMask rfl (by decide) w wp (by simp [Result.obligs,branchMask.res,Oblig.all])
    refine ⟨_,5+n+m+1,by omega,start.trans st2,wh.step (resRegs rfl w) (resMem rfl w),?_⟩
    simp only [Result.toState_pc,branchMask.res,E.eval,CmpOp.eval,w5]
    cases hit : smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r))
    · rfl
    · have ne : r ≠ 1 := by intro e; exact eq (by rw [hit]; simp [e])
      rw [if_pos rfl,if_neg ne]; rfl

theorem mergeRun (hr : r < 14) (pc : s.pc = 0x1f28#64) (h : Ready e r q s) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q) 306 2 (Done e r) := by
  obtain ⟨v,k,hk,st,vh,vp⟩ := dispatch hr pc h
  refine Sim.steps (K := 267) st 39 hk hk ?_
  split at vp
  · rename_i hm
    by_cases he : r = 1
    · subst r
      exact merge1 (by simpa using vp) vh hm
    rw [if_neg he] at vp
    have lo : 2 ≤ r := by
      by_contra g
      have z : r = 0 := by omega
      simp [z,smMaskedAt,smMasks] at hm
    refine Sim.mono (K := 266) (B := 2) ?_ (by decide) le_rfl (fun _ _ h => h)
    unfold ftsVerifyMergeM smExtraAt
    simp only [smLaneAt,smOwnerAt,smGroup,if_neg he,Nat.add_zero,hm]
    have st1 := sblk 129 3 branchLane rfl (by decide) v vp (by simp [Result.obligs, branchLane.res, Oblig.all])
    set w := branchLane.res.toState v with hw
    have wh := vh.step (t := w) (resRegs rfl v) (resMem rfl v)
    have hl := owner_lt gd r
    have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLane (gd.owner r)) := by
      simp only [hw, Result.toState_getReg, branchLane.res, RegFile.get, E.eval, BinOp.eval, vh.ow, BitVec.reduceToNat, Nat.reduceMod]
      exact bv_shr_ofNat_eq _ 6 (by omega)
    have wp : w.pc = if smLane (gd.owner r) < 3 then 0x1f64#64 else 0x1f4c#64 := by
      simp only [hw, Result.toState_pc, branchLane.res, E.eval, CmpOp.eval, BinOp.eval, vh.ow,
        BitVec.reduceToNat, Nat.reduceMod, bv_shr_ofNat_eq _ 6 (by omega : gd.owner r < 2^64)]
      have bound : smLane (gd.owner r) < 8 := by unfold smLane; omega
      change (if ((if (BitVec.ofNat 64 (smLane (gd.owner r))).ult 3#64 then 1#64 else 0#64) != 0#64)
        then 0x1f64#64 else 0x1f4c#64) = _
      generalize smLane (gd.owner r) = j at bound ⊢
      clear * - bound; revert j; decide
    clear_value w
    refine Sim.steps (K := 263) st1 3 le_rfl le_rfl ?_
    split at wp
    · rename_i hj
      simp only [hj, decide_true, Bool.and_self, if_true]
      exact synthRun wp hj (Nat.mod_lt _ (by decide : 0 < 512)) wh.live wh.arg wh.ow w25 (childBits gd r lo hr).2
    · rename_i hj
      simp only [hj, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact (rawRun wp wh).mono (by decide) (by decide) (fun _ _ x => x)
  · rename_i hm
    unfold ftsVerifyMergeM smExtraAt
    have hn := Bool.eq_false_iff.mpr hm
    simp only [hn,Bool.false_and,Bool.false_eq_true,if_false]
    exact (plainRun vp vh).mono (by decide) (by decide) (fun _ _ x => x)

theorem mergeRun_survive : MergeSpec := by
  intro gd p e r q s hr pc lv leaf hdr a b word ow
  exact (mergeRun (e := e) (q := q) hr pc ⟨⟨lv,leaf⟩,⟨hdr,a,b⟩,word,ow⟩).mono
    le_rfl le_rfl (fun _ _ h => ⟨h.1.toLv,h.1.leaf,h.2⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1SmMerge
