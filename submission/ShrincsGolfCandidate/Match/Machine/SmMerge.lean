-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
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

shrincs_block save1 := symRun {} (scut 52 4) 0x1dc8#64 40
shrincs_block save2 := symRun {} (scut 56 7) 0x1dd8#64 40

theorem synRun {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x1dc8#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = e.sp + 72#64) (h11 : s.getReg .x11 = ADDR_HOUT)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s (e.sp + 72#64) a) (mb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 148 ∧ c ≤ 196 ∧ Steps Survive.verifyImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := sblk 52 4 save1 rfl (by decide) s pc (by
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
  have up : u.pc = 0x1d38#64 := rfl
  have u1 : u.getReg .x1 = 0x1dd8#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 (savedRead e) ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := sblk 56 7 save2 rfl (by decide) v (vp.trans rfl) (by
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
  have wp : w.pc = 0x1d38#64 := rfl
  have w1 : w.getReg .x1 = 0x1df4#64 := rfl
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
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t :=
  ⟨h.toLv.step hr hm (fun i hi => hc i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)) hg,
    (hr _ (hc _ (by simp))).trans h.leaf⟩

theorem Live.stack (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside (mergeRg e) s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t := by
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
  Live e r s ∧ s.pc = 0x168c#64 ∧ NodeRegs s .x10 .x11 .x12 nd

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

theorem firstCall (pc : s.pc = Survive.VF_PC_hash_merge_m) (h : Live e r s) (arg : Args gd r q s)
    (word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 ow)) :
    Sim s (ask gd r ow q) 20 1 (fun t a => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT a ∧ PacketAt gd r ow q t ∧ RegsPreserved hashMergeMClob s t) := by
  refine (Survive.Short.hashMergePacket Survive.codeAt_VF_hash_merge_m s pc KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 arg.hdr word
    arg.l.1 arg.l.2.1 arg.l.2.2 arg.h.1 arg.h.2.1 arg.h.2.2).conseq le_rfl ?_
  rintro t a c ⟨p, m0,m1,m2,m3,hr,hm,x5,x10,x11,x12,buf,rfl⟩ _
  exact ⟨⟨h.step hr hm, p, ⟨m0,m1,m2,m3⟩, ⟨x5,x10,x11,x12,buf⟩,hr⟩, by simp only [Cost]; constructor <;> omega⟩

theorem secondCall (pc : s.pc = 0x1f60#64) (h : PacketAt gd r ow q s) :
    Sim s (ask gd r ow q) 1 1 (fun t a => t.pc = 0x1f64#64 ∧ Raw t ADDR_HOUT a ∧
      RegsPreserved [] s t ∧ MemEqOutside hashBufRange s t) := by
  have hf : fetch Survive.verifyImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at Survive.codeAt_VF_sm 154 0x00000073#32 rfl s pc, decode_ecall]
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

shrincs_block cpAns := symRun { noAlias := true } (scut 143 11) 0x1f34#64 40
shrincs_block toSyn := symRun {} (scut 155 4) 0x1f64#64 40
shrincs_block exitSyn := symRun {} (scut 159 1) 0x1f74#64 40

variable {r ow ow' j : Nat} {s : MachineState} {q : Node × Node} {a b : BitVec 256}

theorem stackFar (e : Env gd p) (k : Nat) (hk : k < 144) (z : Word) (hz : z.toNat < 0x200000) :
    z ≠ e.sp + BitVec.ofNat 64 k := by
  intro h
  have := e.lo
  rw [h,e.slot hk] at hz
  omega

theorem copyRun (pc : s.pc = 0x1f34#64) (h : Live e r s) (ha : Raw s ADDR_HOUT a)
    (buf : PacketAt gd r ow q s) (x26 : s.getReg .x26 = BitVec.ofNat 64 ow') (ho : ow' < 2^16) :
    ∃ t, Steps Survive.verifyImage s 11 11 t ∧ t.pc = 0x1f60#64 ∧ Live e r t ∧
      t.getReg .x25 = s.getReg .x25 ∧ Raw t (e.sp + 72#64) a ∧ PacketAt gd r ow' q t := by
  have fs := stackFar e
  have st := sblk 143 11 cpAns rfl (by decide) s pc (by
    simp only [Result.obligs, cpAns.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x2,
      buf.x10, buf.x12, BitVec.add_zero]
    repeat' first
      | exact e.slotOk (k := 72) (by decide) (by decide)
      | exact e.slotOk (k := 80) (by decide) (by decide)
      | exact e.slotOk (k := 88) (by decide) (by decide)
      | exact e.slotOk (k := 96) (by decide) (by decide)
      | exact fs 72 (by decide) _ (by decide)
      | exact fs 80 (by decide) _ (by decide)
      | decide
      | constructor)
  set t := cpAns.res.toState s with ht
  have tr : RegsPreserved [.x6,.x7,.x26] s t := resRegs rfl s
  have tm : MemEqOutside (mergeRg e) s t := by
    intro z hz
    have hh := hz (0x1000,0x1060) (by simp [mergeRg])
    have hs := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh hs
    rw [ht, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [cpAns.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h.x2, buf.x10] <;> intro eq <;> rw [eq] at hh hs
    · simp [ADDR_HBUF] at hh
    · rw [e.slot (k := 96) (by decide)] at hs; omega
    · rw [e.slot (k := 88) (by decide)] at hs; omega
    · rw [e.slot (k := 80) (by decide)] at hs; omega
    · rw [e.slot (k := 72) (by decide)] at hs; omega
  have d72 := fs 72 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d80 := fs 80 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d88 := fs 88 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d96 := fs 96 (by decide) (ADDR_HBUF + 8#64) (by decide)
  refine ⟨_, st, rfl, h.stack tr tm, tr _ (by decide), ?_, buf.x5, buf.x10, buf.x11, buf.x12, ?_⟩
  · constructor <;> simp [ht, Result.toState_getMem, cpAns.res, memEval, Addr.eval,
      E.eval, BinOp.eval, h.x2, buf.x10, buf.x12, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd, Ne.symm d72, Ne.symm d80, Ne.symm d88, Ne.symm d96,
      if_true, ha.w0, ha.w1, ha.w2, ha.w3, BitVec.add_right_inj]
  · intro i hi
    have bound : (ADDR_HBUF + BitVec.ofNat 64 (8*i)).toNat < 0x200000 := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
    have addr := word1 gd.pos.nat ow' (lt_trans (posNat_lt gd.pos) (by decide)) ho
    rw [ht, Result.toState_getMem]
    simp only [cpAns.res, memEval, Addr.eval, E.eval, BinOp.eval, h.x2, buf.x10, h.x8, x26,
      BitVec.reduceToNat, Nat.reduceMod, addr, if_neg (fs 72 (by decide) _ bound),
      if_neg (fs 80 (by decide) _ bound), if_neg (fs 88 (by decide) _ bound), if_neg (fs 96 (by decide) _ bound),
      BitVec.add_right_inj, buf.buf i hi]
    have hi1 : BitVec.ofNat 64 (8*i) = 8#64 ↔ i = 1 := by clear * - hi; revert i; decide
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

theorem synthEnd (h : Live e r s) (pc : s.pc = 0x1f64#64) (hj : j < 3)
    (x12 : s.getReg .x12 = ADDR_HOUT) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (ha : Raw s (e.sp + 72#64) a) (hb : Raw s ADDR_HOUT b) :
    ∃ t k c, k ≤ 153 ∧ c ≤ 201 ∧ Steps Survive.verifyImage s k c t ∧ Done e r t (smSyn (smA j) a b) := by
  have st := sblk 155 4 toSyn rfl (by decide) s pc (by simp [Result.obligs, toSyn.res, Oblig.all])
  set u := toSyn.res.toState s with hu
  have ur : RegsPreserved work s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have u1 : u.getReg .x1 = 0x1f74#64 := rfl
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
  have st2 := sblk 159 1 exitSyn rfl (by decide) v (vp.trans rfl) (by simp [Result.obligs, exitSyn.res, Oblig.all])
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

shrincs_block sel := symRun {} (scut 130 3) 0x1f00#64 40
shrincs_block pair01 := symRun {} (scut 133 5) 0x1f0c#64 40
shrincs_block pair2 := symRun {} (scut 138 2) 0x1f20#64 40
shrincs_block toFirst := symRun {} (scut 140 3) 0x1f28#64 40

variable {s : MachineState} {r j u : Nat} {q : Node × Node}

def ownerPair (s : MachineState) (u j : Nat) : Prop :=
  s.getReg .x7 = BitVec.ofNat 64 (smOwner u (smFst j)) ∧ s.getReg .x26 = BitVec.ofNat 64 (smOwner u (smSnd j))

def selRegs : List Reg := [.x5,.x6,.x7,.x26]

theorem pairRun (pc : s.pc = 0x1f00#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    ∃ t k, k ≤ 8 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1f28#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ownerPair t u j := by
  have st := sblk 130 3 sel rfl (by decide) s pc (by simp [Result.obligs, sel.res, Oblig.all])
  set v := sel.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1f20#64 else 0x1f0c#64 := by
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
    have st1 := sblk 138 2 pair2 rfl (by decide) v vp (by simp [Result.obligs, pair2.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair2.res.toState v) := resRegs rfl v
    refine ⟨_, 5, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair2.res) rfl v z).trans (vm z), ?_⟩
    constructor <;> simp only [Result.toState_getReg, pair2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact bv_ofNat_add (u/8) 384
    exact bv_ofNat_add (u/8) 448
  · rename_i h
    have st1 := sblk 133 5 pair01 rfl (by decide) v vp (by simp [Result.obligs, pair01.res, Oblig.all])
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

theorem synthRaw {v : MachineState} {f g : Nat} (vp : v.pc = 0x1f28#64) (hj : j < 3)
    (h : Live e r v) (arg : Args gd r q v) (x25 : v.getReg .x25 = BitVec.ofNat 64 j)
    (v7 : v.getReg .x7 = BitVec.ofNat 64 f) (v26 : v.getReg .x26 = BitVec.ofNat 64 g)
    (hf : f < 2^16) (hs : g < 2^16) :
    Sim v (do
      let a ← ask gd r f q
      let b ← ask gd r g q
      pure (smSyn (smA j) a b)) 236 2 (Done e r) := by
  have st1 := sblk 140 3 toFirst rfl (by decide) v vp (by simp [Result.obligs, toFirst.res, Oblig.all])
  set w := toFirst.res.toState v with hw
  have wr : RegsPreserved [.x1,.x7,.x11] v w := resRegs rfl v
  have wl := h.step wr (memAll (resMem rfl v))
  have w1 : w.getReg .x1 = 0x1f34#64 := rfl
  have w11 : w.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 f) := by
    have v8 := h.x8
    simp only [hw, Result.toState_getReg, toFirst.res, RegFile.get, E.eval, BinOp.eval, v7, v8, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) hf
  have wp : w.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value w
  refine Sim.mono (K := (3 + (20 + (11 + (1 + (201 + 0)))))) (B := 1 + (1 + 0)) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st1 3 le_rfl le_rfl ?_
  refine Sim.bind (firstCall wp wl (arg.step wr) w11) ?_
  rintro x a ⟨xl,xp,xa,buf,xr⟩
  rw [w1] at xp
  have x26 := (xr _ (by decide)).trans ((wr _ (by decide)).trans v26)
  have xj := (xr _ (by decide)).trans ((wr _ (by decide)).trans x25)
  obtain ⟨y,st2,yp,yl,y25,ya,yb⟩ := copyRun (xp.trans rfl) xl xa buf x26 hs
  refine Sim.steps st2 11 le_rfl le_rfl (Sim.bind (secondCall yp yb) ?_)
  rintro z b ⟨zp,zb,zr,zm⟩
  obtain ⟨t, ke, ce, hke, hce, st3, done⟩ := synthEnd (yl.step zr zm) zp hj ((zr _ (by decide)).trans yb.x12)
    ((zr _ (by decide)).trans (y25.trans xj)) (keepSaved zm ya) zb
  exact Sim.steps st3 201 (by omega) hce (Sim.pure done)

theorem synthRun (pc : s.pc = 0x1f00#64) (hj : j < 3) (_hu : u < 512)
    (h : Live e r s) (arg : Args gd r q s)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    Sim s (do
      let a ← ask gd r (smOwner u (smFst j)) q
      let b ← ask gd r (smOwner u (smSnd j)) q
      pure (smSyn (smA j) a b)) 244 2 (Done e r) := by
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

shrincs_block toMask := symRun {} (scut 115 5) 0x1ec4#64 40
shrincs_block branchMask := symRun {} (scut 120 1) 0x1ed8#64 40
shrincs_block branchLane := symRun {} (scut 121 3) 0x1edc#64 40
shrincs_block rawCall := symRun {} (scut 124 1) 0x1ee8#64 40
shrincs_block rawRed := symRun {} (scut 125 2) 0x1eec#64 40
shrincs_block rawRet := symRun {} (scut 127 1) 0x1ef4#64 40
shrincs_block oldCall := symRun {} (scut 128 1) 0x1ef8#64 40
shrincs_block oldRed := symRun {} (scut 129 1) 0x1efc#64 40
shrincs_block oldNode := symRun {} ((Survive.CODE_bgs_verify.drop 63).take 2) 0x1684#64 40

structure Ready (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  live : Live e r s
  arg : Args gd r q s
  word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  ow : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)

variable {s t : MachineState} {r : Nat} {q : Node × Node}

def prepRegs : List Reg := [.x1,.x5,.x6,.x7,.x25,.x28,.x29]
theorem Ready.step (h : Ready e r q s) (hr : RegsPreserved prepRegs s t) (hm : ∀ a, t.getMem a = s.getMem a) :
    Ready e r q t :=
  ⟨h.live.step hr (memAll hm), h.arg.step hr, (hr _ (by decide)).trans h.word, (hr _ (by decide)).trans h.ow⟩

theorem plainRun (pc : s.pc = 0x1ef8#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (chainNodeOf ans)) 41 1 (Done e r) := by
  have st := sblk 128 1 oldCall rfl (by decide) s pc (by simp [Result.obligs, oldCall.res, Oblig.all])
  set v := oldCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1efc#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (1 + (2 + (17 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,_,_⟩
  rw [v1] at wp
  have st1 := sblk 129 1 oldRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, oldRed.res, Oblig.all])
  set u := oldRed.res.toState w
  have ur : RegsPreserved [] w u := resRegs rfl w
  have ul := wl.step ur (memAll (resMem rfl w))
  have st2 := blk 63 2 oldNode rfl (by decide) u rfl (by simp [Result.obligs, oldNode.res, Oblig.all])
  set x := oldNode.res.toState u
  have xr : RegsPreserved [.x1,.x13] u x := resRegs rfl u
  have xl := ul.step xr (memAll (resMem rfl u))
  have x1 : x.getReg .x1 = 0x168c#64 := rfl
  obtain ⟨y, st3, yp, y1,y2,y3,yr,ym⟩ := Survive.houtNodeChain_specVf Survive.loadAt Survive.codeAt_VF_hout_node_c1 x rfl a rfl wa.w0 wa.w1 wa.w2
  rw [x1] at yp
  exact Sim.steps st1 1 le_rfl le_rfl (Sim.steps st2 2 le_rfl le_rfl (Sim.steps st3 17 (by decide) le_rfl
    (Sim.pure ⟨xl.step yr (memAll ym), yp.trans rfl, y1, y2, y3⟩)))

theorem rawRun (pc : s.pc = 0x1ee8#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (mergeNodeOf ans)) 78 1 (Done e r) := by
  have st := sblk 124 1 rawCall rfl (by decide) s pc (by simp [Result.obligs, rawCall.res, Oblig.all])
  set v := rawCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x1eec#64 := rfl
  have vp : v.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (2 + (54 + (1 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,buf,_⟩
  rw [v1] at wp
  have st1 := sblk 125 2 rawRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, rawRed.res, Oblig.all])
  set x := rawRed.res.toState w
  have xr : RegsPreserved work w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x1ef4#64 := rfl
  obtain ⟨y, st2, yp, yr, ym, yx, _⟩ := redRun (s := x) rfl buf.x12 (by unfold Readable; decide)
    (keepOut (e := e) (memAll xm) wa)
  rw [x1] at yp
  have st3 := sblk 127 1 rawRet rfl (by decide) y (yp.trans rfl) (by simp [Result.obligs, rawRet.res, Oblig.all])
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

shrincs_block lane1 := symRun {} (qcut 10 4) 0x1cc0#64 40
shrincs_block select1 := symRun {} (qcut 14 3) 0x1cd0#64 40
shrincs_block pair1a := Survive.follow {} 0x1cdc#64 (qcut 17 4) SymState.init [(0x1f18#64,scut 136 2)]
shrincs_block pair1b := symRun {} (qcut 21 3) 0x1cec#64 40

def base1 (ow : Nat) := ow % 32 + 256 * (ow / 256)

theorem base1_eq (ow lf j : Nat) (hl : lf < 16) :
    smOwnerAt 1 (smGroup 1 ow lf) j = base1 ow + 32*j := by
  simp only [smOwnerAt, smGroup, if_true, CodeW.child, show CodeW.roundL 1 = 4 from rfl, base1]
  omega

theorem mask1 : ∀ ow < 512, (BitVec.ofNat 64 ow &&& 287#64) = BitVec.ofNat 64 (base1 ow) ∧
    ((BitVec.ofNat 64 ow >>> 5) &&& 7#64) = BitVec.ofNat 64 (smLaneAt 1 ow) := by decide +kernel

theorem pairRun1 {j : Nat} (pc : s.pc = 0x1cd0#64) (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner 1)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ t k, k ≤ 9 ∧ Steps Survive.verifyImage s k k t ∧ t.pc = 0x1f28#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smFst j) ∧
      t.getReg .x26 = BitVec.ofNat 64 (base1 (gd.owner 1) + 32 * smSnd j) := by
  have st := qblk 14 3 select1 rfl (by decide) s pc (by simp [Result.obligs, select1.res, Oblig.all])
  set v := select1.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x1cec#64 else 0x1cdc#64 := by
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
    have st1 := qblk 21 3 pair1b rfl (by decide) v vp (by simp [Result.obligs, pair1b.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1b.res.toState v) := resRegs rfl v
    refine ⟨_, 6, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1b.res) rfl v z).trans (vm z), ?_, ?_⟩ <;>
      simp only [Result.toState_getReg, pair1b.res, RegFile.get, E.eval, BinOp.eval, v5]
    · exact bv_ofNat_add _ 192
    · exact bv_ofNat_add _ 224
  · rename_i h
    have st1 := Survive.follow_run pair1a (CodeAt.sub nonce_link 17 4 (by decide)) ⟨CodeAt.sub Survive.codeAt_VF_sm 136 2 (by decide),trivial⟩ v vp (by simp [Result.obligs, pair1a.res, Oblig.all])
    have tr : RegsPreserved selRegs v (pair1a.res.toState v) := resRegs rfl v
    refine ⟨_, 9, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := pair1a.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (base1 (gd.owner 1)) + 128#64 = BitVec.ofNat 64 (base1 (gd.owner 1) + 128) := bv_ofNat_add _ 128
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, pair1a.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 0
    · exact bv_ofNat_add _ 96
    · exact bv_ofNat_add _ 32

theorem merge1 (pc : s.pc = 0x1cc0#64) (h : Ready e 1 q s)
    (hm : smMaskedAt gd.pos.U 1 (child 1 (gd.owner 1) (gd.ch.leaf 1)) = true) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat 1 (gd.owner 1) (gd.ch.leaf 1) q) 249 2 (Done e 1) := by
  have st := qblk 10 4 lane1 rfl (by decide) s pc (by simp [Result.obligs, lane1.res, Oblig.all])
  set w := lane1.res.toState s with hw
  have wh := h.step (t := w) (resRegs rfl s) (resMem rfl s)
  have ho := owner_lt gd 1
  have hl : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
  have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLaneAt 1 (gd.owner 1)) := by
    simp only [hw, Result.toState_getReg, lane1.res, RegFile.get, E.eval, BinOp.eval, h.ow]
    exact (mask1 _ ho).2
  have wp : w.pc = if smLaneAt 1 (gd.owner 1) < 3 then 0x1cd0#64 else 0x1ee8#64 := by
    simp only [hw, Result.toState_pc, lane1.res, E.eval, CmpOp.eval, BinOp.eval, h.ow, BitVec.reduceToNat, Nat.reduceMod, (mask1 _ ho).2]
    have bound : smLaneAt 1 (gd.owner 1) < 8 := Nat.mod_lt _ (by decide)
    generalize smLaneAt 1 (gd.owner 1) = j at bound ⊢
    clear * - bound; revert j; decide +kernel
  clear_value w
  refine Sim.steps (K := 245) st 4 le_rfl le_rfl ?_
  unfold ftsVerifyMergeM smExtraAt
  split at wp
  · rename_i hj
    simp only [hm, hj, decide_true, Bool.and_self, if_true, base1_eq _ _ _ hl]
    obtain ⟨v,k,hk,st1,vp,vr,vm,v7,v26⟩ := pairRun1 wp hj wh.ow w25
    refine Sim.steps (K := 236) st1 9 hk hk ?_
    have hb := smFst_snd (smLaneAt 1 (gd.owner 1))
    exact synthRaw vp hj (wh.live.step vr (memAll vm)) (wh.arg.step vr)
      ((vr _ (by decide)).trans w25) v7 v26 (by unfold base1; omega) (by unfold base1; omega)
  · rename_i hj
    simp only [hm,hj,decide_false,Bool.and_false,Bool.false_eq_true,if_false,if_true]
    exact (rawRun wp wh).mono (by decide) (by decide) (fun _ _ x => x)


theorem dispatch (hr : r < 14) (pc : s.pc = 0x1ec4#64) (h : Ready e r q s) :
    ∃ t k, k ≤ 39 ∧ Steps Survive.verifyImage s k k t ∧ Ready e r q t ∧
      t.pc = if smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r)) then
        (if r = 1 then 0x1cc0#64 else 0x1edc#64) else 0x1ef8#64 := by
  have st := sblk 115 5 toMask rfl (by decide) s pc (by simp [Result.obligs, toMask.res, Oblig.all])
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
  have u1 : u.getReg .x1 = 0x1ed8#64 := same _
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
    have st2 := sblk 120 1 branchMask rfl (by decide) w wp (by simp [Result.obligs,branchMask.res,Oblig.all])
    refine ⟨_,5+n+m+1,by omega,start.trans st2,wh.step (resRegs rfl w) (resMem rfl w),?_⟩
    simp only [Result.toState_pc,branchMask.res,E.eval,CmpOp.eval,w5]
    cases hit : smMaskedAt gd.pos.U r (child r (gd.owner r) (gd.ch.leaf r))
    · rfl
    · have ne : r ≠ 1 := by intro e; exact eq (by rw [hit]; simp [e])
      rw [if_pos rfl,if_neg ne]; rfl

theorem mergeRun (hr : r < 14) (pc : s.pc = 0x1ec4#64) (h : Ready e r q s) :
    Sim s (ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q) 288 2 (Done e r) := by
  obtain ⟨v,k,hk,st,vh,vp⟩ := dispatch hr pc h
  refine Sim.steps (K := 249) st 39 hk hk ?_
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
    refine Sim.mono (K := 247) (B := 2) ?_ (by decide) le_rfl (fun _ _ h => h)
    unfold ftsVerifyMergeM smExtraAt
    simp only [smLaneAt,smOwnerAt,smGroup,if_neg he,Nat.add_zero,hm]
    have st1 := sblk 121 3 branchLane rfl (by decide) v vp (by simp [Result.obligs, branchLane.res, Oblig.all])
    set w := branchLane.res.toState v with hw
    have wh := vh.step (t := w) (resRegs rfl v) (resMem rfl v)
    have hl := owner_lt gd r
    have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLane (gd.owner r)) := by
      simp only [hw, Result.toState_getReg, branchLane.res, RegFile.get, E.eval, BinOp.eval, vh.ow, BitVec.reduceToNat, Nat.reduceMod]
      exact bv_shr_ofNat_eq _ 6 (by omega)
    have wp : w.pc = if smLane (gd.owner r) < 3 then 0x1f00#64 else 0x1ee8#64 := by
      simp only [hw, Result.toState_pc, branchLane.res, E.eval, CmpOp.eval, BinOp.eval, vh.ow,
        BitVec.reduceToNat, Nat.reduceMod, bv_shr_ofNat_eq _ 6 (by omega : gd.owner r < 2^64)]
      have bound : smLane (gd.owner r) < 8 := by unfold smLane; omega
      change (if ((if (BitVec.ofNat 64 (smLane (gd.owner r))).ult 3#64 then 1#64 else 0#64) != 0#64)
        then 0x1f00#64 else 0x1ee8#64) = _
      generalize smLane (gd.owner r) = j at bound ⊢
      clear * - bound; revert j; decide
    clear_value w
    refine Sim.steps (K := 244) st1 3 le_rfl le_rfl ?_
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
