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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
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
  have := e.lo200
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

shrincs_block save1 := symRun {} (m1cut 37 4) 0x41a8#64 10
shrincs_block save2 := symRun {} (m1cut 41 7) 0x41b8#64 10

theorem synRun {pa pb : Word} (lowA : pa.toNat < 0x100000) (lowB : pb.toNat < 0x100000)
    (okA : SafeReadable pa) (okB : SafeReadable pb) {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x41a8#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = pa) (h11 : s.getReg .x11 = pb)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s pa a) (mb : Raw s pb b) :
    ∃ t, VmSteps s 150 195 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved work s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := m1blk 37 4 save1 rfl (by decide) s pc (by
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
  have up : u.pc = 0x4114#64 := rfl
  have u1 : u.getReg .x1 = 0x41b8#64 := rfl
  have u10 : u.getReg .x10 = pa := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRun up u10 okA ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := m1blk 41 7 save2 rfl (by decide) v (vp.trans rfl) (by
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
  have wp : w.pc = 0x4114#64 := rfl
  have w1 : w.getReg .x1 = 0x41d4#64 := rfl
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
    obtain ⟨i, l, m, h, q, r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, st4, tp, tr, tm, tn⟩ := accumRun hj (xp.trans rfl) x2 xs xx xy
  have join : ∀ {i k l}, RegsPreserved work i k → RegsPreserved work k l → RegsPreserved work i l :=
    fun a b => a.trans b (by decide) (by decide)
  exact ⟨t, ((((st.trans st1).trans st2).trans st3).trans st4).of_eq rfl rfl, by rw [tp, xm, ws.1],
    join (join (join (join ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgSyn

section E1SgVmRun

namespace ShrincsGolfCandidate.S2769.Machine.SgRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 8000

/-- `HybRun` with separate host-step budget `M`, host-cycle budget `K` (excluding hash calls), and block bound `B`. -/
def VmRun (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (M K B : Nat) (P : MachineState → α → Prop) : Prop :=
  HybRun s p M (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

def sumLoop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => f i + sumLoop f n (i + 1)

variable {α β : Type} {s t : MachineState} {M M' K K' B B' : Nat}

theorem VmRun.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop}
    (h : VmRun s p M K B P) (hM : M ≤ M') (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    VmRun s p M' K' B' Q :=
  HybRun.conseq h hM fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem VmRun.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : VmRun s (pure a) 0 0 0 P :=
  (HybRun.ret a).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem VmRun.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k cyc : Nat}
    (hs : VmSteps s k cyc t) (h : VmRun t p M K B P) :
    VmRun s p (24 * k + M) (23 * k + cyc + K) B P :=
  (HybRun.vm_steps_then hs h).conseq le_rfl fun u a c hc _ => by
    obtain ⟨c0, c1, _, hc0c, hc0b, _, ⟨hp, hc1c, hc1b⟩, _, rfl⟩ := hc
    exact ⟨hp, by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega⟩

theorem VmRun.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : VmRun s p M K B P) (h' : ∀ t a, P t a → VmRun t (f a) M' K' B' Q) :
    VmRun s (p >>= f) (M + M') (K + K') (B + B') Q :=
  (HybRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

theorem VmRun.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {k cyc : Nat}
    (h : VmRun s p M K B P) (h' : ∀ t a, P t a → ∃ u, VmSteps t k cyc u ∧ Q u a) :
    VmRun s p (M + 24 * k) (K + (23 * k + cyc)) B Q := by
  have h2 : VmRun s (p >>= pure) (M + (24 * k + 0)) (K + (23 * k + cyc + 0)) (B + 0) Q :=
    VmRun.bind h fun t a ha => by
      obtain ⟨u, hs, hq⟩ := h' t a ha
      exact VmRun.steps hs (VmRun.ret hq)
  rw [bind_pure] at h2
  exact h2.mono (by omega) (by omega) (by omega) fun _ _ x => x

/-- Loop combinator with per-iteration host-step and host-cycle bounds `Mf i`, `Kf i`. -/
theorem VmRun.seqF {f : Nat → OracleComp HashSpec α} {Mf Kf : Nat → Nat} {n : Nat}
    (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → VmRun u (f i) (Mf i) (Kf i) B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv 0 [] s) :
    VmRun s (seqM f n 0) (sumLoop Mf n 0) (sumLoop Kf n 0) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      VmRun u (seqM f m i) (sumLoop Mf m i) (sumLoop Kf m i) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero =>
      intro i as u hi hl hI; obtain rfl : i = n := by omega
      simp only [sumLoop, Nat.zero_mul]; exact VmRun.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := VmRun.bind (h i as u (by omega) hl hI)
        (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (M' := sumLoop Mf m (i + 1)) (K' := sumLoop Kf m (i + 1)) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := VmRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha)
            (f := fun bs => pure (a :: bs)) (M' := 0) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => VmRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by simp only [sumLoop]; omega) (by simp only [sumLoop]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ x => x
  simpa using key n 0 [] s (by omega) rfl h0

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgVmRun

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

abbrev base (t : Nat) := 0xb0000 + 256 * t
abbrev temp (j : Nat) := 0xd0000 + 32 * j
abbrev W (a : Nat) := BitVec.ofNat 64 a

def ask (pos r t : Nat) (p : Node × Node) (j : Nat) :=
  hQuery (wireBgsMerge pos r (smOwner t j) (t % 8) p.1 p.2)

structure InputAt (s : MachineState) (pos r src t : Nat) (p : Node × Node) : Prop where
  hp : pos < 2 ^ 40
  hr : r < 14
  ht : t < 512
  hs : src = 0xa0000 ∨ src = 0xa8000
  h8 : s.getReg .x8 = W src
  h20 : s.getReg .x20 = W t
  h22 : s.getReg .x22 = W r
  h25 : s.getReg .x25 = W (base t)
  h27 : s.getReg .x27 = W 0xd0000
  posW : s.getMem 0x10e0#64 = W pos
  l : Nd s (src + 64 * t) p.1
  h : Nd s (src + 64 * t + 32) p.2

shrincs_block queryGo := symRun { noAlias := true } (m2cut 31 21) 0x43e8#64 30

theorem queryArgs {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43e8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    ∃ u, VmSteps s 21 21 u ∧ u.pc = 0x44e4#64 ∧ u.getReg .x1 = 0x443c#64 ∧
      u.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (t % 8) 0 0 0 ∧
      u.getReg .x11 = W (bgsWord1 pos 0 (smOwner t j)) ∧ NodeRegs u .x12 .x13 .x14 p.1 ∧
      NodeRegs u .x15 .x16 .x17 p.2 ∧ Fr callerClob [] s u := by
  have ht := i.ht
  have hs := i.hs
  have hr := i.hr
  have sg := m2blk 31 21 queryGo rfl (by decide) s pc (by
    simp only [Result.obligsSafe, queryGo.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, i.h8, i.h20, W, shl_nat, bv_ofNat_add, and_true]
    repeat' apply And.intro
    all_goals exact safe8_lo (by omega) (by unfold VM_LO; omega))
  refine ⟨_, sg, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, frR rfl rfl _⟩
  · have m : W t &&& 7#64 = W (t % 8) := by
      have h := bv_and_mask_eq (W t) 3 (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    have d : W r <<< 12 + 1024#64 = W (4 * 256) ||| W r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [queryGo.res, i.h20, i.h22, m, d]
    exact hdr0 (k := 4) (j := t % 8) (by decide) (by omega) (by omega)
  · have ow : W t >>> 3 ||| W j <<< 6 = W (smOwner t j) := by
      rw [shr_nat 3 (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      unfold W smOwner; congr 1; omega
    ev [queryGo.res, x24, i.h20, ow]
    change s.getMem 0x10e0#64 ||| W (smOwner t j) <<< 48 = _
    rw [i.posW]
    exact FtsVerP.word1 _ _ i.hp (by unfold smOwner; omega)
  all_goals ev [queryGo.res, i.h8, i.h20, W, shl_nat, bv_ofNat_add]
  exact i.l.w0 (by omega)
  exact i.l.w1 (by omega)
  exact i.l.w2 (by omega)
  exact i.h.w0 (by omega)
  exact i.h.w1 (by omega)
  exact i.h.w2 (by omega)

theorem queryRun {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43e8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) :
    VmRun s (ask pos r t p j) 584 574 1 fun u a => u.pc = 0x443c#64 ∧ Raw u ADDR_HOUT a ∧
      u.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s u := by
  obtain ⟨u, st, up, u1, h10, h11, l, h, f⟩ := queryArgs i pc hj x24
  have hm := SgNat.hyb_hash_merge_m u up KIND_BGS_LEAF r (bgsWord1 pos 0 (smOwner t j)) (t % 8) 0 p.1 p.2 h10 h11 l h
  have hrun : VmRun u (ask pos r t p j) 80 70 1 fun v a => v.pc = 0x443c#64 ∧ Raw v ADDR_HOUT a ∧
      v.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s v :=
    hm.conseq le_rfl fun v a c ⟨⟨vp, vr, vm⟩, w0, w1, w2, w3, x12, hcost⟩ _ =>
      ⟨⟨by rw [vp, u1]; rfl, ⟨w0, w1, w2, w3⟩, x12,
        (f.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans ⟨vr, vm⟩⟩, hcost.1, hcost.2⟩
  exact (VmRun.steps st hrun).mono (by decide) (by decide) le_rfl fun _ _ x => x

shrincs_block copyB := symRun { noAlias := true } (m1cut 89 11) 0x4278#64 20
shrincs_block copyExit := symRun {} (m1cut 100 1) 0x42a4#64 10

theorem rawFrame {a : BitVec 256} {rs : List (Nat × Nat)} {z : Nat}
    (h : Raw s (W z) a) (hm : MemEqOutside rs s u) (hz : z + 32 ≤ 2 ^ 64)
    (hf : ∀ q ∈ rs, z + 32 ≤ q.1 ∨ q.2 ≤ z) : Raw u (W z) a := by
  obtain ⟨a0, a1, a2, a3⟩ := h
  constructor <;> simp only [W, bv_ofNat_add] at * <;>
    rw [mem_nat hm (by omega) (fun q hq => by have := hf q hq; omega)] <;> assumption

theorem copyRun {a : BitVec 256} (pc : s.pc = 0x4278#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    ∃ u, VmSteps s 45 63 u ∧ u.pc = 0x4444#64 ∧ NodeRegs u .x10 .x11 .x12 (mergeNodeOf a) ∧
      Raw u (W (temp j)) a ∧ Fr callerClob [(temp j, temp j + 32)] s u := by
  have ad : s.getReg .x27 + (s.getReg .x24 <<< 5) = W (temp j) := by
    rw [x27, x24, shl_nat, bv_ofNat_add]; unfold W temp; congr 1; omega
  have ht : temp j + 32 ≤ 0x100000 := by unfold temp; omega
  have lo : 0xd0000 ≤ temp j := by unfold temp; omega
  have al : temp j % 8 = 0 := by unfold temp; omega
  have st := m1blk 89 11 copyB rfl (by decide) s pc (by
    simp only [Result.obligsSafe, copyB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, x12, ad, W, bv_ofNat_add, ADDR_HOUT]
    repeat' apply And.intro
    all_goals first
      | exact safe8_lo (by decide) (by unfold VM_LO; decide)
      | exact safe8_lo (by omega) (by unfold VM_LO; omega)
      | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega))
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
  have saved : Raw u (W (temp j)) a := by
    constructor <;> simp [hu, Result.toState_getMem, copyB.res, memEval, Addr.eval, E.eval, BinOp.eval,
      x12, ad, h.w0, h.w1, h.w2, h.w3, BitVec.add_right_inj]
  have up : u.pc = 0x4124#64 := rfl
  have u1 : u.getReg .x1 = 0x42a4#64 := rfl
  have u10 : u.getReg .x10 = wordAt a 0 := by ev [hu, copyB.res, x12, BitVec.add_zero, h.w0]
  have u11 : u.getReg .x11 = wordAt a 64 := by ev [hu, copyB.res, x12, h.w1]
  have u6 : u.getReg .x6 = wordAt a 128 := by ev [hu, copyB.res, x12, h.w2]
  have u5 : u.getReg .x5 = wordAt a 192 := by ev [hu, copyB.res, x12, h.w3]
  clear_value u
  obtain ⟨v, sv, pv, rv, mv, hx⟩ := redLoaded up u10 u11 u6 u5
  have stx := m1blk 100 1 copyExit rfl (by decide) v (by rw [pv, u1]; rfl) trivial
  exact ⟨_, ((st.trans sv).trans stx).of_eq rfl rfl, rfl, toNode (hx.trans (sm_red a).1),
    ⟨(mv _).trans saved.w0, (mv _).trans saved.w1, (mv _).trans saved.w2, (mv _).trans saved.w3⟩,
    (ur.trans rv (c := callerClob) (by decide) (by decide)).trans (resRegs (r := copyExit.res) (clob := callerClob) rfl v) (by decide) (by decide),
    fun a h => (um.trans (memAll mv)) a h⟩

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block chooseB := symRun {} (m2cut 52 1) 0x443c#64 10
shrincs_block chainB := symRun {} (m2cut 53 1) 0x4440#64 10
shrincs_block storeB := symRun {} (m2cut 54 8) 0x4444#64 15

def laneNode (b : Bool) (a : BitVec 256) := if b then mergeNodeOf a else chainNodeOf a
def redM (b : Bool) : Nat := if b then 1104 else 122
def redK (b : Bool) : Nat := if b then 1122 else 115
def laneM (b : Bool) : Nat := if b then 1880 else 898
def laneK (b : Bool) : Nat := if b then 1888 else 881

theorem reduceRun {b : Bool} {a : BitVec 256} (pc : s.pc = 0x443c#64) (hj : j < 8)
    (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) (x27 : s.getReg .x27 = W 0xd0000)
    (x12 : s.getReg .x12 = ADDR_HOUT) (h : Raw s ADDR_HOUT a) :
    VmRun s (pure ()) (redM b) (redK b) 0 fun u _ => u.pc = 0x4444#64 ∧
      NodeRegs u .x10 .x11 .x12 (laneNode b a) ∧ (b → Raw u (W (temp j)) a) ∧
      Fr callerClob [(temp j, temp j + 32)] s u := by
  have st := m2blk 52 1 chooseB rfl (by decide) s pc trivial
  have f : Fr callerClob [(temp j, temp j + 32)] s (chooseB.res.toState s) := frR rfl rfl _
  have p : (chooseB.res.toState s).pc = if b then 0x4278#64 else 0x4440#64 := by
    ev [chooseB.res, x26]; cases b <;> rfl
  cases b
  · have st' := m2blk 53 1 chainB rfl (by decide) _ p trivial
    let u := chainB.res.toState (chooseB.res.toState s)
    have fu : Fr callerClob [(temp j, temp j + 32)] s u := f.trans (frR rfl rfl _)
    have hc7 := SgNat.hyb_hout_c7 u rfl x12 a h.w0 h.w1 h.w2
    have hrun : VmRun u (pure ()) 74 67 0 fun v _ => v.pc = 0x4444#64 ∧
        NodeRegs v .x10 .x11 .x12 (laneNode false a) ∧ (false = true → Raw v (W (temp j)) a) ∧
        Fr callerClob [(temp j, temp j + 32)] s v :=
      hc7.conseq le_rfl fun v _ c ⟨⟨vp, vr, vm⟩, nv, hcost⟩ _ =>
        ⟨⟨vp.trans (by change (0x4444#64 : Word) &&& ~~~1#64 = _; decide), nv,
          fun hx => absurd hx (by decide),
          fu.trans (Fr.weaken (⟨vr, vm⟩ : Fr callerClob [] u v) (fun _ h => h) (by simp [FtsOwn.Sub]))⟩, hcost.1, hcost.2⟩
    exact (VmRun.steps (st.trans st') hrun).mono (by decide) (by decide) le_rfl fun _ _ x => x
  · obtain ⟨v, sv, pv, nv, av, fv⟩ := copyRun (s := chooseB.res.toState s) p hj x24 x27 x12
      (show Raw _ _ a from ⟨h.w0, h.w1, h.w2, h.w3⟩)
    exact (VmRun.steps (st.trans sv) (VmRun.ret (a := ()) ⟨pv, nv, fun _ => av, f.trans fv⟩)).mono
      (by decide) (by decide) le_rfl fun _ _ x => x

abbrev rc := Reg.x24 :: callerClob
abbrev slot (t j : Nat) := base t + 32 * j
def laneR (t j : Nat) := [hbR, (temp j, temp j + 32), (slot t j, slot t j + 24)]

theorem storeRun {nd : Node} (ht : t < 512) (hj : j < 8)
    (pc : s.pc = 0x4444#64) (x24 : s.getReg .x24 = W j) (x25 : s.getReg .x25 = W (base t))
    (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, VmSteps s 8 8 u ∧ u.pc = (if j + 1 < 8 then 0x43e8#64 else 0x4464#64) ∧
      u.getReg .x24 = W (j + 1) ∧ Nd u (slot t j) nd ∧ Fr rc [(slot t j, slot t j + 24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  have hm := store3 (s := s) (t := storeB.res.toState s) (a := slot t j) (nd := nd)
    (fun _ => rfl) (by unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega)
    (by ev [x24, x25, W, shl_nat, bv_ofNat_add]; congr 1; unfold slot; omega) h.1 h.2.1 h.2.2
  have st := m2blk 54 8 storeB rfl (by decide) s pc (by
    simp only [Result.obligsSafe, storeB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, x24, x25, W, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8_lo (by omega) (by unfold VM_LO; omega))
  refine ⟨_, st, ?_, ?_, hm.1, resRegs rfl s, hm.2⟩
  · ev [storeB.res, x24]; clear * - hj; revert j; decide +kernel
  · ev [storeB.res, x24, W, bv_ofNat_add]

theorem laneRun {b : Bool} {p : Node × Node} (i : InputAt s pos r src t p)
    (pc : s.pc = 0x43e8#64) (hj : j < 8) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    VmRun s (ask pos r t p j) (laneM b) (laneK b) 1 fun v a =>
      v.pc = (if j + 1 < 8 then 0x43e8#64 else 0x4464#64) ∧ v.getReg .x24 = W (j + 1) ∧
      Nd v (slot t j) (laneNode b a) ∧ (b → Raw v (W (temp j)) a) ∧ Fr rc (laneR t j) s v := by
  have heq : ask pos r t p j = (ask pos r t p j >>= fun a => pure () >>= fun _ => pure a) := by simp
  rw [heq]
  refine (VmRun.bind (queryRun i pc hj x24) (M' := redM b + 192) (K' := redK b + 192) (B' := 0) ?_).mono
    (by cases b <;> decide) (by cases b <;> decide) (by omega) fun _ _ x => x
  rintro u a ⟨pu, au, u12, fu⟩
  refine VmRun.bind (reduceRun pu hj ((fu.1 _ (by decide)).trans x24)
    ((fu.1 _ (by decide)).trans x26) ((fu.1 _ (by decide)).trans i.h27) u12 au) (M' := 192) (K' := 192) (B' := 0) ?_
  rintro v _ ⟨pv, nv, av, fv⟩
  obtain ⟨w, sw, pw, w24, nw, fw⟩ := storeRun i.ht hj pv
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans x24))
    ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans i.h25)) nv
  refine (VmRun.steps sw (VmRun.ret (a := a) ⟨pw, w24, nw, fun hb => ?_, ?_⟩)).mono
    (by decide) (by decide) le_rfl fun _ _ x => x
  · have := i.ht
    exact rawFrame (av hb) fw.2 (by unfold temp; omega) (by simp [temp, slot, base]; omega)
  · exact ((fu.weaken (by decide) (by simp [FtsOwn.Sub, laneR])).trans
      (fv.weaken (by decide) (by simp [FtsOwn.Sub, laneR]))).trans
      (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub, laneR]))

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

def batchR (t j : Nat) := [hbR, (temp j, temp 8), (slot t j, slot t 8)]
def rawPC (j : Nat) : Word := if j < 8 then 0x43e8#64 else 0x4464#64

theorem inputNext {p : Node × Node} (i : InputAt s pos r src t p) (hj : j < 8)
    (f : Fr rc (laneR t j) s u) : InputAt u pos r src t p := by
  have ht := i.ht
  have hs := i.hs
  refine ⟨i.hp, i.hr, ht, hs, (f.1 _ (by decide)).trans i.h8, (f.1 _ (by decide)).trans i.h20,
    (f.1 _ (by decide)).trans i.h22, (f.1 _ (by decide)).trans i.h25, (f.1 _ (by decide)).trans i.h27,
    (f.2 _ ?_).trans i.posW, i.l.frame f.2 (by omega) ?_, i.h.frame f.2 (by omega) ?_⟩ <;>
    simp [laneR, hbR, temp, slot, base] <;> omega

theorem batchSub (t j : Nat) (hj : j < 8) :
    FtsOwn.Sub (laneR t j) (batchR t j) ∧ FtsOwn.Sub (batchR t (j + 1)) (batchR t j) := by
  constructor <;> intro a ha <;>
    simp only [laneR, batchR, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl
  all_goals first
    | exact ⟨hbR, by simp [batchR], le_rfl, le_rfl⟩
    | exact ⟨(temp j, temp 8), by simp [batchR], by simp only [temp, slot]; omega, by simp only [temp, slot]; omega⟩
    | exact ⟨(slot t j, slot t 8), by simp [batchR], by simp only [temp, slot]; omega, by simp only [temp, slot]; omega⟩

/-- Starting at lane `j`, write the suffix through lane 7, in query order. -/
theorem batch {b : Bool} {p : Node × Node} (n : Nat) (i : InputAt s pos r src t p)
    (hn : j + n = 8) (pc : s.pc = rawPC j) (x24 : s.getReg .x24 = W j) (x26 : s.getReg .x26 = flag b) :
    VmRun s (seqM (ask pos r t p) n j) (n * laneM b) (n * laneK b) n fun u as =>
      u.pc = 0x4464#64 ∧ Fr rc (batchR t j) s u ∧ as.length = n ∧
      ∀ k < n, Nd u (slot t (j + k)) (laneNode b (as.getD k 0)) ∧
        (b → Raw u (W (temp (j + k))) (as.getD k 0)) := by
  induction n generalizing s j with
  | zero =>
    rw [seqM, Nat.zero_mul, Nat.zero_mul]
    exact VmRun.ret ⟨by simpa [rawPC, show j = 8 by omega] using pc, Fr.refl _ _ _, rfl, fun _ h => by omega⟩
  | succ n ih =>
    have hj : j < 8 := by omega
    have ht := i.ht
    rw [rawPC, if_pos hj] at pc
    rw [seqM, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (n * laneM b), Nat.add_comm (n * laneK b), Nat.add_comm n 1]
    refine VmRun.bind (laneRun i pc hj x24 x26) (M' := n * laneM b) (K' := n * laneK b) (B' := n) ?_
    rintro u a ⟨pu, u24, nu, au, fu⟩
    have h := ih (inputNext i hj fu) (by omega) pu u24 ((fu.1 _ (by decide)).trans x26)
    refine VmRun.bind h (M' := 0) (K' := 0) (B' := 0) ?_
    rintro v as ⟨pv, fv, hl, arr⟩
    obtain ⟨hs, hs'⟩ := batchSub t j hj
    refine VmRun.ret ⟨pv, (fu.weaken (fun _ h => h) hs).trans (fv.weaken (fun _ h => h) hs'), by simp [hl, Nat.add_comm], ?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [List.getD_cons_zero, Nat.add_zero]
      exact ⟨nu.frame fv.2 (by unfold slot base; omega) (by simp [batchR, hbR, slot, base, temp]; omega),
        fun hb => rawFrame (au hb) fv.2 (by unfold temp; omega) (by simp [batchR, hbR, slot, base, temp]; omega)⟩
    | succ k =>
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using arr k (by omega)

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block prep0 := symRun {} (m2cut 63 4) 0x4468#64 10
shrincs_block put0 := symRun {} (m2cut 67 3) 0x4478#64 10
shrincs_block prep1 := symRun {} (m2cut 70 4) 0x4484#64 10
shrincs_block put1 := symRun {} (m2cut 74 3) 0x4494#64 10
shrincs_block prep2 := symRun {} (m2cut 77 4) 0x44a0#64 10
shrincs_block put2 := symRun {} (m2cut 81 3) 0x44b0#64 10

abbrev fillPC (j : Nat) := W (0x4468 + 28 * j)
abbrev retPC (j : Nat) := W (0x4478 + 28 * j)

theorem prepRun (hj : j < 3) (pc : s.pc = fillPC j) (x27 : s.getReg .x27 = W 0xd0000) :
    ∃ u, VmSteps s 4 4 u ∧ u.pc = 0x41a8#64 ∧ u.getReg .x1 = retPC j ∧
      u.getReg .x10 = W (temp (smFst j)) ∧ u.getReg .x11 = W (temp (smSnd j)) ∧
      u.getReg .x12 = W j ∧ Fr callerClob [] s u := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_, m2blk 63 4 prep0 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep0.res, x27] <;> rfl
  · refine ⟨_, m2blk 70 4 prep1 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep1.res, x27] <;> rfl
  · refine ⟨_, m2blk 77 4 prep2 rfl (by decide) s pc trivial, rfl, rfl, ?_, ?_, rfl, frR rfl rfl _⟩ <;>
      ev [prep2.res, x27] <;> rfl

theorem putRun {nd : Node} (ht : t < 512) (hj : j < 3) (pc : s.pc = retPC j)
    (x25 : s.getReg .x25 = W (base t)) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ u, VmSteps s 3 3 u ∧ u.pc = fillPC (j + 1) ∧ Nd u (slot t j) nd ∧
      Fr callerClob [(slot t j, slot t j + 24)] s u := by
  have hb : base t ≤ 0xd0000 ∧ base t % 8 = 0 := by unfold base; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have hm := store3 (s := s) (t := put0.res.toState s) (a := slot t 0) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) (by ev [x25, W, bv_ofNat_add] <;> rfl)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, m2blk 67 3 put0 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    simp only [Result.obligsSafe, put0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8_lo (by omega) (by unfold VM_LO; omega)
  · have hm := store3 (s := s) (t := put1.res.toState s) (a := slot t 1) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) (by ev [x25, W, bv_ofNat_add] <;> rfl)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, m2blk 74 3 put1 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    simp only [Result.obligsSafe, put1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8_lo (by omega) (by unfold VM_LO; omega)
  · have hm := store3 (s := s) (t := put2.res.toState s) (a := slot t 2) (nd := nd)
      (fun _ => rfl) (by unfold slot; omega)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) (by ev [x25, W, bv_ofNat_add] <;> rfl)
      (by ev [x25, W, bv_ofNat_add] <;> rfl) h.1 h.2.1 h.2.2
    refine ⟨_, m2blk 81 3 put2 rfl (by decide) s pc ?_, rfl, hm.1, resRegs rfl s, hm.2⟩
    simp only [Result.obligsSafe, put2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x25, W, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8_lo (by omega) (by unfold VM_LO; omega)

def fillR (e : Frame) (t : Nat) := (base t, slot t 3) :: scratch e

structure Fill (e : Frame) (t : Nat) (h : Nat → BitVec 256) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc = fillPC j
  sp : s.getReg .x2 = e.sp
  x25 : s.getReg .x25 = W (base t)
  x27 : s.getReg .x27 = W 0xd0000
  raw : ∀ k, 3 ≤ k → k < 8 → Raw s (W (temp k)) (h k)
  nodes : ∀ k < 8, k < j ∨ 3 ≤ k → Nd s (slot t k) (smValue h k)

theorem safeReadable_temp (j : Nat) (hj : j < 8) : SafeReadable (W (temp j)) := by
  simp only [SafeReadable, W, bv_ofNat_add, temp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact safe8_lo (by omega) (by unfold VM_LO; omega)

theorem fillStep {h : Nat → BitVec 256} (ht : t < 512) (hj : j < 3) (f : Fill e t h j s) :
    ∃ u, VmSteps s 157 202 u ∧ Fill e t h (j + 1) u ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u, su, pu, u1, u10, u11, u12, fu⟩ := prepRun hj f.pc f.x27
  obtain ⟨al, ah, bl, bh, _⟩ := smFst_snd j
  have low : ∀ k < 8, (W (temp k)).toNat < 0x100000 := by
    intro k hk; unfold W temp; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨v, sv, pv, rv, mv, nv⟩ := synRun (low _ ah) (low _ bh) (safeReadable_temp _ ah) (safeReadable_temp _ bh)
    hj pu ((fu.1 _ (by decide)).trans f.sp) u10 u11 u12
    (rawFrame (f.raw _ al ah) fu.2 (by unfold temp; omega) (by simp))
    (rawFrame (f.raw _ bl bh) fu.2 (by unfold temp; omega) (by simp))
  rw [u1] at pv
  have ra : retPC j &&& ~~~1#64 = retPC j := by clear * - hj; revert j; decide +kernel
  obtain ⟨w, sw, pw, nw, fw⟩ := putRun ht hj (pv.trans ra)
    ((rv _ (by decide)).trans ((fu.1 _ (by decide)).trans f.x25)) nv
  have fv : Fr callerClob (scratch e) s v :=
    (fu.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans ⟨rv.mono (by decide), mv⟩
  have F : Fr callerClob (fillR e t) s w :=
    (fv.weaken (fun _ h => h) (by simp [FtsOwn.Sub, fillR, scratch])).trans
      (fw.weaken (fun _ h => h) (by
        intro a ha; rw [List.mem_singleton] at ha; subst a
        exact ⟨(base t, slot t 3), by simp [fillR], by simp [slot], by simp only [slot]; omega⟩))
  have := e.lo200
  refine ⟨w, ((su.trans sv).trans sw).of_eq rfl rfl, ⟨pw, (F.1 _ (by decide)).trans f.sp, (F.1 _ (by decide)).trans f.x25,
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

theorem fillRun {h : Nat → BitVec 256} (ht : t < 512) (f : Fill e t h 0 s) :
    ∃ u, VmSteps s 471 606 u ∧ u.pc = 0x44bc#64 ∧
      (∀ j < 8, Nd u (slot t j) (smValue h j)) ∧ Fr callerClob (fillR e t) s u := by
  obtain ⟨u, su, hu, fu⟩ := fillStep ht (by decide) f
  obtain ⟨v, sv, hv, fv⟩ := fillStep ht (by decide) hu
  obtain ⟨w, sw, hw, fw⟩ := fillStep ht (by decide) hv
  exact ⟨w, ((su.trans sv).trans sw).of_eq rfl rfl, hw.pc, fun j hj => hw.nodes j hj (by omega), (fu.trans fv).trans fw⟩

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block maskB := symRun {} (m2cut 16 1) 0x43ac#64 10
shrincs_block flagB := symRun {} (m2cut 29 2) 0x43e0#64 10
shrincs_block skipB := symRun {} (m2cut 62 1) 0x4464#64 10

abbrev gc := Reg.x26 :: rc
def groupR (e : Frame) (t : Nat) := hbR :: (temp 0, temp 8) :: (base t, base (t + 1)) :: scratch e
def grpM (r t : Nat) : Nat := if smMasked r t then 21088 else 7568
def grpK (r t : Nat) : Nat := if smMasked r t then 21263 else 7432

theorem startGroup {p : Node × Node} (hlo : 2 ≤ r) (i : InputAt s pos r src t p) (pc : s.pc = 0x43ac#64) :
    ∃ u k, k ≤ 15 ∧ VmSteps s k k u ∧ u.pc = 0x43e8#64 ∧
      u.getReg .x24 = W (if smMasked r t then 3 else 0) ∧ u.getReg .x26 = flag (smMasked r t) ∧
      InputAt u pos r src t p ∧ Fr gc [] s u := by
  have st := m2blk 16 1 maskB rfl (by decide) s pc trivial
  have hr := i.hr
  have h6 : (maskB.res.toState s).getReg .x6 = BitVec.ofNat 64 (r - 2) := by
    change s.getReg .x22 + 18446744073709551614#64 = _
    rw [i.h22]
    clear * - hr hlo
    revert r; decide +kernel
  obtain ⟨v, n, hn, sv, pv, rv, mv, v5⟩ := maskMid (u := maskB.res.toState s) (r := r)
    (by omega) i.ht rfl i.h20 h6
  rw [← show smMasked r t = decide (smAhead t (smRest r) < 2) by simp [smMasked, hlo, hr]] at v5
  have sw := m2blk 29 2 flagB rfl (by decide) v pv trivial
  let w := flagB.res.toState v
  have w24 : w.getReg .x24 = W (if smMasked r t then 3 else 0) := by
    ev [w, flagB.res, v5]; cases smMasked r t <;> rfl
  have w26 : w.getReg .x26 = flag (smMasked r t) := v5
  have fw : Fr gc [] s w :=
    ((frR (r := maskB.res) rfl rfl _).trans ⟨rv.mono (by decide), memAll mv⟩).trans (frR rfl rfl _)
  have keep : ∀ u, Fr gc [] s u → InputAt u pos r src t p := fun u f =>
    ⟨i.hp, i.hr, i.ht, i.hs, (f.1 _ (by decide)).trans i.h8, (f.1 _ (by decide)).trans i.h20,
      (f.1 _ (by decide)).trans i.h22, (f.1 _ (by decide)).trans i.h25, (f.1 _ (by decide)).trans i.h27,
      (f.2 _ (by simp)).trans i.posW,
      ⟨(f.2 _ (by simp)).trans i.l.1, (f.2 _ (by simp)).trans i.l.2.1, (f.2 _ (by simp)).trans i.l.2.2⟩,
      ⟨(f.2 _ (by simp)).trans i.h.1, (f.2 _ (by simp)).trans i.h.2.1, (f.2 _ (by simp)).trans i.h.2.2⟩⟩
  exact ⟨w, 1 + n + 2, by omega, (st.trans sv).trans sw, rfl, w24, w26, keep _ fw, fw⟩

theorem batchGroup {j : Nat} (hj : j ≤ 8) : FtsOwn.Sub (batchR t j) (groupR e t) := by
  intro a ha
  simp only [batchR, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨hbR, by simp [groupR], le_rfl, le_rfl⟩
  · exact ⟨(temp 0, temp 8), by simp [groupR], by simp [temp], le_rfl⟩
  · exact ⟨(base t, base (t + 1)), by simp [groupR], by simp [slot], by simp only [base, slot]; omega⟩

theorem fillGroup : FtsOwn.Sub (fillR e t) (groupR e t) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨(base t, base (t + 1)), by simp [groupR], le_rfl, by simp only [base, slot]; omega⟩
  · exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), le_rfl, le_rfl⟩

def GroupOut (e : Frame) (t : Nat) (s u : MachineState) (g : List Node) :=
  u.pc = 0x44bc#64 ∧ Fr gc (groupR e t) s u ∧ ∀ j < 8, Nd u (slot t j) (g.getD j 0)

theorem ordinaryEq (pos r t : Nat) (p : Node × Node) (h : ¬ smMasked r t) :
    ftsGroupM pos r t p = (seqM (ask pos r t p) 8 0 >>= fun a => pure (a.map chainNodeOf)) := by
  rw [ftsGroupM, if_neg h]
  let g := fun j => do
    let x ← ask pos r t p j
    pure (chainNodeOf x)
  have erase : ∀ j, Sparse.Erases (ask pos r t p j) chainNodeOf (g j) := by
    intro j δ k; simp only [g, bind_assoc, pure_bind]
  have eq := Sparse.Erases.seq erase 8 0 (δ := List Node) pure
  rw [bind_pure] at eq
  exact eq

attribute [local irreducible] seqM VmRun

theorem groupRun {p : Node × Node} (hlo : 2 ≤ r) (i : InputAt s pos r src t p) (pc : s.pc = 0x43ac#64)
    (sp : s.getReg .x2 = e.sp) :
    VmRun s (ftsGroupM pos r t p) (grpM r t) (grpK r t) 8 (GroupOut e t s) := by
  obtain ⟨u, k, hk, su, pu, u24, u26, iu, fu⟩ := startGroup hlo i pc
  have ht := i.ht
  have fr := fu.weaken (cl' := gc) (rs' := groupR e t) (fun _ h => h) (by simp [FtsOwn.Sub])
  by_cases h : smMasked r t
  · rw [ftsGroupM, if_pos h, grpM, if_pos h, grpK, if_pos h]
    rw [if_pos h] at u24
    rw [h] at u26
    have hbatch := batch (b := true) (j := 3) 5 iu rfl pu u24 u26
    unfold ask at hbatch
    refine (VmRun.steps su (VmRun.bind hbatch (M' := 24 * 472) (K' := 23 * 472 + 607) (B' := 0) ?_)).mono
      (by simp only [laneM, redM, if_true]; omega) (by simp only [laneK, redK, if_true]; omega) (by decide) fun _ _ x => x
    rintro v as ⟨pv, fv, _, arr⟩
    have sw := m2blk 62 1 skipB rfl (by decide) v pv trivial
    let w := skipB.res.toState v
    have pw : w.pc = 0x4468#64 := by
      ev [w, skipB.res, fv.1 .x26 (by decide), u26]; rfl
    have fw : Fr gc (groupR e t) s w :=
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _)
    let H := fun j => as.getD (j - 3) 0
    have hw : Fill e t H 0 w := by
      refine ⟨pw, (fw.1 _ (by decide)).trans sp, (fw.1 _ (by decide)).trans i.h25,
        (fw.1 _ (by decide)).trans i.h27, ?_, ?_⟩
      · intro j lo hi
        have a := (arr (j - 3) (by omega)).2 rfl
        rw [show 3 + (j - 3) = j by omega] at a
        exact ⟨a.w0, a.w1, a.w2, a.w3⟩
      · intro j hi lo
        rw [smValue, if_neg (by omega)]
        have a := (arr (j - 3) (by omega)).1
        rw [show 3 + (j - 3) = j by omega] at a
        exact ⟨a.1, a.2.1, a.2.2⟩
    obtain ⟨z, sz, pz, az, fz⟩ := fillRun ht hw
    refine (VmRun.steps ((sw.trans sz).of_eq rfl rfl) (VmRun.ret ⟨pz,
      fw.trans (fz.weaken (by decide) fillGroup), ?_⟩)).mono (by decide) (by decide) le_rfl fun _ _ x => x
    intro j hj
    rw [S2795.Red.getD_map_range _ _ hj]
    exact az j hj
  · rw [ordinaryEq _ _ _ _ h, grpM, if_neg h, grpK, if_neg h]
    rw [if_neg h] at u24
    rw [Bool.eq_false_iff.mpr h] at u26
    refine (VmRun.steps su (VmRun.bind (batch (b := false) (j := 0) 8 iu rfl pu u24 u26) (M' := 24) (K' := 24) (B' := 0) ?_)).mono
      (by simp only [laneM, redM, Bool.false_eq_true, if_false]; omega)
      (by simp only [laneK, redK, Bool.false_eq_true, if_false]; omega) (by decide) fun _ _ x => x
    rintro v as ⟨pv, fv, hl, arr⟩
    have sw := m2blk 62 1 skipB rfl (by decide) v pv trivial
    refine (VmRun.steps sw (VmRun.ret ⟨?_,
      (fr.trans (fv.weaken (by decide) (batchGroup (by decide)))).trans (frR rfl rfl _), ?_⟩)).mono
      (by decide) (by decide) le_rfl fun _ _ x => x
    · ev [skipB.res, fv.1 .x26 (by decide), u26]; rfl
    · intro j hj
      have a := (arr j hj).1
      rw [Nat.zero_add, ← List.getElem_eq_getD (h := by omega)] at a
      rw [← List.getElem_eq_getD (h := by simpa [hl] using hj), List.getElem_map]
      exact ⟨a.1, a.2.1, a.2.2⟩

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block nextB := symRun {} (m2cut 84 3) 0x44bc#64 10

abbrev loopC := Reg.x20 :: Reg.x25 :: gc
def loopR (e : Frame) := hbR :: (0xd0000, 0xd0100) :: (0xb0000, 0xd0000) :: scratch e
def loopPC (i : Nat) : Word := if i < 512 then 0x43ac#64 else 0x44c8#64

theorem nextRun (ht : t < 512) (pc : s.pc = 0x44bc#64)
    (x20 : s.getReg .x20 = W t) (x21 : s.getReg .x21 = W 512) (x25 : s.getReg .x25 = W (base t)) :
    ∃ u, VmSteps s 3 3 u ∧ u.pc = loopPC (t + 1) ∧ u.getReg .x20 = W (t + 1) ∧
      u.getReg .x25 = W (base (t + 1)) ∧ Fr loopC [] s u := by
  have st := m2blk 84 3 nextB rfl (by decide) s pc trivial
  refine ⟨_, st, ?_, ?_, ?_, frR rfl rfl _⟩
  · ev [nextB.res, x20, x21, W, bv_ofNat_add, ult_nat (show t + 1 < 2 ^ 64 by omega) (show 512 < 2 ^ 64 by decide), decide_eq_true_eq, loopPC]
  · ev [nextB.res, x20, W, bv_ofNat_add]
  · ev [nextB.res, x25, W, bv_ofNat_add]; congr 1

structure Loop (e : Frame) (s : MachineState) (t : Nat) (mg : List (List Node)) (u : MachineState) : Prop where
  pc : u.pc = loopPC t
  h20 : u.getReg .x20 = W t
  h25 : u.getReg .x25 = W (base t)
  fr : Fr loopC (loopR e) s u
  row : ∀ i < t, ∀ j < 8, Nd u (slot i j) ((mg.getD i []).getD j 0)

theorem subLoop (e : Frame) (ht : t < 512) : FtsOwn.Sub (groupR e t) (loopR e) := by
  intro a ha
  simp only [groupR, List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact ⟨hbR, by simp [loopR], le_rfl, le_rfl⟩
  · exact ⟨(0xd0000, 0xd0100), by simp [loopR], le_rfl, le_rfl⟩
  · exact ⟨(0xb0000, 0xd0000), by simp [loopR], by simp [base], by simp only [base]; omega⟩
  · exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), le_rfl, le_rfl⟩

theorem loopRun {tops : List (Node × Node)} (hlo : 2 ≤ r) (hp : pos < 2 ^ 40) (hr : r < 14)
    (hs : src = 0xa0000 ∨ src = 0xa8000) (hl : tops.length = 512) (htp : TopsAt s src tops)
    (pc : s.pc = 0x43ac#64) (sp : s.getReg .x2 = e.sp) (x8 : s.getReg .x8 = W src)
    (x20 : s.getReg .x20 = 0#64) (x21 : s.getReg .x21 = W 512) (x22 : s.getReg .x22 = W r)
    (x25 : s.getReg .x25 = W (base 0)) (x27 : s.getReg .x27 = W 0xd0000)
    (posW : s.getMem 0x10e0#64 = W pos) :
    VmRun s (seqM (fun t => ftsGroupM pos r t (tops.getD t 0)) 512 0)
      (sumLoop (fun t => grpM r t + 72) 512 0) (sumLoop (fun t => grpK r t + 72) 512 0) (512 * 8)
      fun u mg => mg.length = 512 ∧ Loop e s 512 mg u := by
  have lo := e.lo200
  refine VmRun.seqF (Mf := fun t => grpM r t + 72) (Kf := fun t => grpK r t + 72) (B := 8)
    (Loop e s) ?_ ⟨pc, x20, x25, Fr.refl _ _ _, fun _ h => by omega⟩
  intro t mg u ht hmg inv
  have f := inv.fr
  have pair := htp t (by omega)
  have i : InputAt u pos r src t (tops.getD t 0) := by
    refine ⟨hp, hr, ht, hs, (f.1 _ (by decide)).trans x8, inv.h20, (f.1 _ (by decide)).trans x22, inv.h25,
      (f.1 _ (by decide)).trans x27, (f.2 _ ?_).trans posW,
      (nd_iff.mp pair.1).frame f.2 (by omega) ?_, (nd_iff.mp pair.2).frame f.2 (by omega) ?_⟩ <;>
      simp [loopR, hbR, scratch] <;> omega
  refine (VmRun.andThen (k := 3) (cyc := 3) (groupRun hlo i (by rw [inv.pc, loopPC, if_pos ht]) ((f.1 _ (by decide)).trans sp)) ?_).mono
    le_rfl le_rfl le_rfl fun _ _ x => x
  rintro v g ⟨pv, fv, gv⟩
  obtain ⟨w, sw, pw, w20, w25, fw⟩ := nextRun ht pv ((fv.1 _ (by decide)).trans inv.h20)
    ((fv.1 _ (by decide)).trans ((f.1 _ (by decide)).trans x21)) ((fv.1 _ (by decide)).trans inv.h25)
  refine ⟨w, sw, pw, w20, w25, (f.trans (fv.weaken (by decide) (subLoop e ht))).trans
    (fw.weaken (fun _ h => h) (by simp [FtsOwn.Sub])), ?_⟩
  intro i hi j hj
  rw [getD_push, hmg]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [if_pos h]
    exact ((inv.row i h j hj).frame fv.2 (by unfold slot base; omega)
      (by simp [groupR, slot, base, hbR, temp, scratch]; omega)).frame fw.2 (by unfold slot base; omega) (by simp)
  · rw [if_neg (lt_irrefl _), if_pos rfl]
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

shrincs_block saveB := symRun {} (m2cut 9 7) 0x4390#64 15
shrincs_block exitB := symRun {} (m2cut 87 7) 0x44c8#64 15

def passR (s : MachineState) := [hbR, (0xb0000, 0xd0100), stk s 96]
abbrev passC := Reg.x20 :: callerClob
abbrev enterC := [Reg.x2, Reg.x25, Reg.x27]

structure SavedRegs (e : Frame) (s u : MachineState) : Prop where
  x24 : u.getMem e.sp = s.getReg .x24
  x25 : u.getMem (e.sp + 72#64) = s.getReg .x25
  x26 : u.getMem (e.sp + 80#64) = s.getReg .x26
  x27 : u.getMem (e.sp + 88#64) = s.getReg .x27

theorem enterRun (pc : s.pc = 0x4390#64) (sp : StackOK s 96)
    (hvm : VM_HI + 96 ≤ (s.getReg .x2).toNat) (hi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ (e : Frame) (u : MachineState), VmSteps s 7 7 u ∧ u.pc = 0x43ac#64 ∧ u.getReg .x2 = e.sp ∧
      e.sp.toNat + 96 = (s.getReg .x2).toNat ∧ u.getReg .x25 = W (base 0) ∧ u.getReg .x27 = W 0xd0000 ∧
      SavedRegs e s u ∧ Fr enterC [stk s 96] s u := by
  obtain ⟨al, lo, _⟩ := sp
  let e : Frame := ⟨W ((s.getReg .x2).toNat - 96), by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, by rw [bv_ofNat_toNat_of_lt (by omega)]; omega⟩
  have he : e.sp.toNat + 96 = (s.getReg .x2).toNat := by
    dsimp only [e, W]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2neg : s.getReg .x2 + 18446744073709551520#64 = e.sp :=
    bv_add_neg_imm (sp := s.getReg .x2) (k := 96) (by omega)
  have sv := m2blk 9 7 saveB rfl (by decide) s pc (by
    simp only [Result.obligsSafe, saveB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg]
    have h88 : s.getReg .x2 + 18446744073709551608#64 = e.sp + 88#64 := by
      rw [← h2neg, BitVec.add_assoc]; rfl
    have h80 : s.getReg .x2 + 18446744073709551600#64 = e.sp + 80#64 := by
      rw [← h2neg, BitVec.add_assoc]; rfl
    have h72 : s.getReg .x2 + 18446744073709551592#64 = e.sp + 72#64 := by
      rw [← h2neg, BitVec.add_assoc]; rfl
    rw [h88, h80, h72]
    exact ⟨e.slotSafe (k := 88) (by decide) (by decide), e.slotSafe (k := 80) (by decide) (by decide),
      e.slotSafe (k := 72) (by decide) (by decide), by simpa using e.slotSafe (k := 0) (by decide) (by decide)⟩)
  refine ⟨e, _, sv, rfl, h2neg, he, rfl, rfl, ?_, resRegs (clob := enterC) rfl s, ?_⟩
  · have h88 : s.getReg .x2 + 18446744073709551608#64 = e.sp + 88#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have h80 : s.getReg .x2 + 18446744073709551600#64 = e.sp + 80#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have h72 : s.getReg .x2 + 18446744073709551592#64 = e.sp + 72#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have eq : ∀ a : Word, e.sp = e.sp + a ↔ a = 0 := by simp
    constructor <;> simp [Result.toState_getMem, saveB.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg, h88, h80, h72, BitVec.add_right_inj, eq]
  · have h88 : s.getReg .x2 + 18446744073709551608#64 = e.sp + 88#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have h80 : s.getReg .x2 + 18446744073709551600#64 = e.sp + 80#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have h72 : s.getReg .x2 + 18446744073709551592#64 = e.sp + 72#64 := by rw [← h2neg, BitVec.add_assoc]; rfl
    have ne : ∀ a : Word, (∀ q ∈ [stk s 96], a.toNat < q.1 ∨ q.2 ≤ a.toNat) →
        ∀ k < 96, a ≠ e.sp + W k := by
      intro a ha k hk eq
      have ha := ha _ (List.mem_singleton_self _)
      rw [eq, e.slot hk] at ha
      simp only [stk] at ha
      omega
    intro a ha
    rw [Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [saveB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg, h88, h80, h72]
    · exact ne a ha 88 (by decide)
    · exact ne a ha 80 (by decide)
    · exact ne a ha 72 (by decide)
    · simpa using ne a ha 0 (by decide)

theorem exitRun {mg : List (List Node)} (h : Loop e u 512 mg v) (sp : u.getReg .x2 = e.sp)
    (he : e.sp.toNat + 96 = (s.getReg .x2).toNat) (save : SavedRegs e s u)
    (f : Fr enterC [stk s 96] s u) :
    ∃ w, VmSteps v 7 7 w ∧ w.pc = 0x42a8#64 ∧ w.getReg .x20 = 0#64 ∧
      Fr passC (passR s) s w ∧ RowAt w r mg := by
  have v2 := (h.fr.1 _ (by decide)).trans sp
  have lo := e.lo200
  have sv := m2blk 87 7 exitB rfl (by decide) v h.pc (by
    simp only [Result.obligsSafe, exitB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v2, BitVec.add_zero]
    exact ⟨e.slotSafe (k := 88) (by decide) (by decide), e.slotSafe (k := 80) (by decide) (by decide),
      e.slotSafe (k := 72) (by decide) (by decide), by simpa using e.slotSafe (k := 0) (by decide) (by decide)⟩)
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
    have nd := h.row i hi j hj
    exact nd_iff.mpr ⟨nd.1, nd.2.1, nd.2.2⟩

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open FtsVerP (Raw Readable abc work toNode resRegs resMem memAll flag)
variable {s u v : MachineState} {r pos src t j : Nat} {e : Frame}

def passM (r : Nat) : Nat :=
  if 2 ≤ r ∧ r < 14 then
    if smRest r = 3 then 8645000
    else if smRest r = 2 then 9862000
    else 10836000
  else 1000

def passK (r : Nat) : Nat :=
  if 2 ≤ r ∧ r < 14 then
    if smRest r = 3 then 8685000
    else if smRest r = 2 then 9929000
    else 10925000
  else 1000

def passB (r : Nat) : Nat := if 2 ≤ r ∧ r < 14 then 4096 else 0

private theorem sumLoop_le : ∀ r < 14, 2 ≤ r →
    sumLoop (fun t => grpM r t + 72) 512 0 + 1152 ≤ passM r ∧
    sumLoop (fun t => grpK r t + 72) 512 0 + 1152 ≤ passK r := by decide +kernel

shrincs_block mpW0 := symRun {} (m2cut 0 2) 0x436c#64 10
shrincs_block mpW1 := symRun {} (m2cut 2 7) 0x4374#64 15

attribute [local irreducible] seqM ftsMergeRowM VmRun

/-- Custom VM `mergePass_wrap_hyb` (`0x436c` in `VM_CODE_sgMerge2`): saves `ra, s0..s8` via
    `SgNat.vm_saveTen_run`, executes the 512-group sparse merge pass on middle rounds, and exits
    via `SgNat.vm_cf_exit_run` restoring all callee-saved registers. -/
theorem mergePass_wrap_hyb {tops : List (Node × Node)} {gd : GoodDigest}
    (g : MachineState) (hr : r < 15) (hs : src = 0xa0000 ∨ src = 0xa8000)
    (htp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt g src tops)
    (pc : g.pc = 0x436c#64) (hsp : StackOK g 176)
    (hvm : VM_HI + 176 ≤ (g.getReg .x2).toNat) (hi : (g.getReg .x2).toNat ≤ RODATA_LO)
    (a0 : g.getReg .x10 = W src) (a1 : g.getReg .x11 = W (nOwners gd.pos.U r))
    (a2 : g.getReg .x12 = W r) (posW : g.getMem 0x10e0#64 = W gd.pos.nat) :
    HybRun g (ftsMergeRowM gd.pos.nat r tops) (passM r) (fun w mg c =>
      Ret g w callerClob [hbR, (0xb0000, 0xd0100), stk g 176] ∧ RowAt w r mg ∧
      Cost c (passK r) (passB r)) := by
  suffices h : VmRun g (ftsMergeRowM gd.pos.nat r tops) (passM r) (passK r) (passB r) (fun w mg =>
      Ret g w callerClob [hbR, (0xb0000, 0xd0100), stk g 176] ∧ RowAt w r mg) by
    unfold VmRun at h
    exact h.conseq le_rfl fun w mg c ⟨h1, h2, h3⟩ _ => ⟨h1.1, h1.2, h2, h3⟩
  obtain ⟨hsp1, hsp2, hsp3⟩ := hsp
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hRL : RODATA_LO = 0xfffa70 := rfl
  have hVH : VM_HI = 0xfe0000 := rfl
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (g.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have hsp_eq : g.getReg .x2 = BitVec.ofNat 64 (q + 80) := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hq.symm
  have h2neg : g.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 q :=
    bv_add_neg_imm (sp := g.getReg .x2) (k := 80) (by omega) |> fun h => by rwa [show (g.getReg .x2).toNat - 80 = q by omega] at h
  have st0 := m2blk 0 2 mpW0 rfl (by decide) g pc trivial
  set u0 := mpW0.res.toState g with hu0
  have u0_2 : u0.getReg .x2 = BitVec.ofNat 64 q := h2neg
  obtain ⟨u1, stP, pu1, ru1, hmP, hS1⟩ := SgNat.vm_saveTen_run (s := u0) (q := q)
    rfl (by omega) (by omega) (by omega) u0_2
  have pu1' : u1.pc = 0x4374#64 := pu1.trans (by change (0x4374#64 : Word) &&& ~~~1#64 = _; decide)
  have st1 := m2blk 2 7 mpW1 rfl (by decide) u1 pu1' trivial
  set u := mpW1.res.toState u1 with hu
  have u2 : u.getReg .x2 = BitVec.ofNat 64 q := (SymState.regsPreserved (clob := [.x5, .x8, .x20, .x21, .x22]) rfl u1 _ .x2 (by decide)).trans
    ((ru1 .x2 (by simp)).trans u0_2)
  have u2n : (u.getReg .x2).toNat = q := by rw [u2]; exact bv_ofNat_toNat_of_lt (by omega)
  have hr_pre : RegsPreserved [.x2, .x5, .x8, .x20, .x21, .x22] g u :=
    ((SymState.regsPreserved (clob := [.x2, .x5, .x8, .x20, .x21, .x22]) rfl g _).trans
      (ru1.mono (by simp)) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved (clob := [.x2, .x5, .x8, .x20, .x21, .x22]) rfl u1 _) (fun _ h => h) (fun _ h => h)
  have hm_pre : MemEqOutside [(q, q + 80)] g u := fun a ha => hmP a ha
  have hS_u : u.getMem (BitVec.ofNat 64 q) = g.getReg .x1 ∧
      u.getMem (BitVec.ofNat 64 (q + 8)) = g.getReg .x8 ∧
      u.getMem (BitVec.ofNat 64 (q + 16)) = g.getReg .x9 ∧
      u.getMem (BitVec.ofNat 64 (q + 24)) = g.getReg .x18 ∧
      u.getMem (BitVec.ofNat 64 (q + 32)) = g.getReg .x19 ∧
      u.getMem (BitVec.ofNat 64 (q + 40)) = g.getReg .x20 ∧
      u.getMem (BitVec.ofNat 64 (q + 48)) = g.getReg .x21 ∧
      u.getMem (BitVec.ofNat 64 (q + 56)) = g.getReg .x22 ∧
      u.getMem (BitVec.ofNat 64 (q + 64)) = g.getReg .x23 ∧
      u.getMem (BitVec.ofNat 64 (q + 72)) = g.getReg .x24 := hS1
  have ux8 : u.getReg .x8 = W src := (ru1 .x10 (by simp)).trans a0
  have ux21 : u.getReg .x21 = W (nOwners gd.pos.U r) := (ru1 .x11 (by simp)).trans a1
  have ux22 : u.getReg .x22 = W r := (ru1 .x12 (by simp)).trans a2
  have ux20 : u.getReg .x20 = 0#64 := rfl
  have pu : u.pc = if 2 ≤ r ∧ r < 14 then 0x4390#64 else 0x42a8#64 := by
    have h12 : u1.getReg .x12 = W r := (ru1 .x12 (by simp)).trans a2
    simp only [hu, Result.toState_pc, mpW1.res, E.eval, BinOp.eval, CmpOp.eval, h12]
    clear * - hr; revert r; decide +kernel
  have st_pre : VmSteps g 20 20 u := ((st0.trans stP).trans st1).of_eq rfl rfl
  unfold ftsMergeRowM passB
  split_ifs at pu ⊢ with hm
  · have hsum := sumLoop_le r hm.2 hm.1
    have hp : gd.pos.nat < 2 ^ 40 := by
      have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat; omega
    obtain ⟨hl, tp⟩ := htp.resolve_left (by omega)
    rw [nOwners, if_neg (by omega), if_neg (by omega)] at hl ux21
    obtain ⟨e, u2s, su2, pu2, u2_sp, he, u25, u27, sv, fu2⟩ :=
      enterRun (s := u) pu ⟨by rw [u2n]; omega, by rw [u2n]; omega, by rw [u2n]; omega⟩
        (by rw [u2n]; omega) (by rw [u2n]; omega)
    have hmem_u2 : MemEqOutside [(q - 96, q + 80)] g u2s := fun a ha => by
      have ha0 := ha _ (List.mem_singleton_self _)
      simp only at ha0
      exact (fu2.2 a (by simp [stk, u2n]; omega)).trans (hm_pre a (by simp; omega))
    have tu := FtsSignP.tops_frame hmem_u2 (by omega) hl.le
      (fun a l h => by simp; omega) tp
    have lp := loopRun (s := u2s) hm.1 hp hm.2 hs hl tu pu2 u2_sp
      ((fu2.1 _ (by decide)).trans ux8) ((fu2.1 _ (by decide)).trans ux20)
      ((fu2.1 _ (by decide)).trans ux21) ((fu2.1 _ (by decide)).trans ux22)
      u25 u27 ((hmem_u2 _ (by simp; omega)).trans posW)
    refine (VmRun.steps (st_pre.trans su2) (VmRun.andThen (k := 21) (cyc := 21) lp ?_)).mono
      (by omega) (by omega) (by decide) fun _ _ x => x
    rintro z mg ⟨_, hz⟩
    obtain ⟨v, sv_ex, pv_ex, _, fv, row⟩ := exitRun (r := r) hz u2_sp he sv fu2
    have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (fv.1 .x2 (by decide)).trans u2
    have v_keep : ∀ k < 80, v.getMem (BitVec.ofNat 64 (q + k)) = u.getMem (BitVec.ofNat 64 (q + k)) := fun k hk => by
      apply fv.2
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [passR, hbR, stk, u2n]; omega
    have v0 := v_keep 0 (by decide); rw [Nat.add_zero] at v0
    obtain ⟨w, sw, pw, rw', hv, mw⟩ := SgNat.vm_cf_exit_run (s0 := g) (s := v) (q := q)
      pv_ex (by omega) (by omega) (by omega) hsp_eq v2
      ⟨v0.trans hS_u.1, (v_keep 8 (by decide)).trans hS_u.2.1,
       (v_keep 16 (by decide)).trans hS_u.2.2.1, (v_keep 24 (by decide)).trans hS_u.2.2.2.1,
       (v_keep 32 (by decide)).trans hS_u.2.2.2.2.1, (v_keep 40 (by decide)).trans hS_u.2.2.2.2.2.1,
       (v_keep 48 (by decide)).trans hS_u.2.2.2.2.2.2.1, (v_keep 56 (by decide)).trans hS_u.2.2.2.2.2.2.2.1,
       (v_keep 64 (by decide)).trans hS_u.2.2.2.2.2.2.2.2.1, (v_keep 72 (by decide)).trans hS_u.2.2.2.2.2.2.2.2.2⟩
    refine ⟨w, (sv_ex.trans sw).of_eq rfl rfl, ⟨pw, fun reg hreg => ?_, fun a ha => ?_⟩, ?_⟩
    · by_cases hsav : reg ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact hv reg hsav
      · rw [rw' reg (by revert hreg hsav; cases reg <;> decide),
            fv.1 reg (by revert hreg hsav; cases reg <;> decide),
            hr_pre reg (by revert hreg hsav; cases reg <;> decide)]
    · simp only [List.forall_mem_cons, hbR, stk] at ha
      rw [mw a, fv.2 a (by simp [passR, hbR, stk, u2n]; omega), hm_pre a (by simp; omega)]
    · intro l hi' i hi'' j hj'
      have nd := row l hi' i hi'' j hj'
      exact ⟨(mw _).trans nd.1, (mw _).trans nd.2.1, (mw _).trans nd.2.2⟩
  · obtain ⟨w, sw, pw, rw', hv, mw⟩ := SgNat.vm_cf_exit_run (s0 := g) (s := u) (q := q)
      pu (by omega) (by omega) (by omega) hsp_eq u2 hS_u
    refine (VmRun.steps (st_pre.trans sw) (VmRun.ret ⟨⟨pw, fun reg hreg => ?_, fun a ha => ?_⟩, fun l hi' => (hm ⟨l, hi'⟩).elim⟩)).mono
      (by simp only [passM, if_neg hm]; decide) (by simp only [passK, if_neg hm]; decide) le_rfl fun _ _ x => x
    · by_cases hsav : reg ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact hv reg hsav
      · rw [rw' reg (by revert hreg hsav; cases reg <;> decide),
            hr_pre reg (by revert hreg hsav; cases reg <;> decide)]
    · simp only [List.forall_mem_cons, hbR, stk] at ha
      rw [mw a, hm_pre a (by simp; omega)]

end ShrincsGolfCandidate.S2769.Machine.SgRow

end E1SgMerge
