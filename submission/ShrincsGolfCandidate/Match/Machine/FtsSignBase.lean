import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-! # `bgs_sign`: frames, costs, the blocks before the owner loop

The `FtsSign*.lean` files are those of `S2795/Machine`; the tree over the owner roots is now a call of `ms_search`.  -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 32000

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

theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by have := BudU.sh_lt p; unfold HTPos.uLog; omega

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

/-! ### Blocks -/

theorem bsAt (i n : Nat) (h : i + n ≤ CODE_bgs_sign.length) :
    CodeAt signImage (SG_PC_bgs_sign + BitVec.ofNat 64 (4 * i)) ((CODE_bgs_sign.drop i).take n) := CodeAt.sub codeAt_SG_bgs_sign i n h

private theorem bs_cold_all : coldRangeFast SG_PC_bgs_sign CODE_bgs_sign.length = true := by decide +kernel
theorem bs_cold (i : Nat) (hi : i < CODE_bgs_sign.length) : ColdPC (SG_PC_bgs_sign + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec bs_cold_all i hi

private theorem restore_cold_all : coldRangeFast SG_PC_restore CODE_restore.length = true := by decide +kernel
theorem restore_cold (i : Nat) (hi : i < CODE_restore.length) : ColdPC (SG_PC_restore + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec restore_cold_all i hi

private theorem ucw_cold_all : coldRangeFast SG_PC_unrank_cw CODE_unrank_cw.length = true := by decide +kernel
theorem ucw_cold (i : Nat) (hi : i < CODE_unrank_cw.length) : ColdPC (SG_PC_unrank_cw + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec ucw_cold_all i hi

theorem bsBlk {i n fuel : Nat} {pc : Word} {r : Result} (hr : symRun {} ((CODE_bgs_sign.drop i).take n) pc fuel = some r)
    (hp : pc = SG_PC_bgs_sign + BitVec.ofNat 64 (4 * i)) (h : i + n ≤ CODE_bgs_sign.length) (s : MachineState) (hpc : s.pc = pc) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} ((CODE_bgs_sign.drop i).take n) pc fuel SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound hr (by rw [hp]; exact bsAt i n h)
    (fun j hj => by
      have hlen : ((CODE_bgs_sign.drop i).take n).length ≤ n := by simp
      rw [hp, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
      exact bs_cold (i + j) (by omega))
    s hpc ho hcs

private theorem plain_block_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i)))
    {sub : List (BitVec 32)} {res : Result} {fuel : Nat} (idx len : Nat) (hs : (CODE_unrank_cw.drop idx).take len = sub)
    (hlen : idx + len ≤ CODE_unrank_cw.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen)
    (fun j hj => by
      have hl : sub.length ≤ len := by rw [← hs]; simp
      have h32 : CODE_unrank_cw.length = 32 := rfl
      rw [BitVec.add_assoc, bv_ofNat_add, show 4 * idx + 4 * j = 4 * (idx + j) by omega]
      exact hP (idx + j) (by omega))
    s hpc (by rw [Result.obligsSafe, hobl]; trivial) hcs,
    fun r => SymState.toState_getReg .., rfl, fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private theorem lbu_ro_ucw {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i)))
    (idx : Nat) {w : BitVec 32} (hw : CODE_unrank_cw[idx]? = some w) {rd rs : Reg} {off : BitVec 12}
    (hdec : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0) (hidx : idx < 32)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hro : RodataAt s) {a : Nat} (ha : a < 1424)
    (haddr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧
      t.getReg rd = BitVec.ofNat 64 (Dig.rob a) ∧ ∀ m, t.getMem m = s.getMem m :=
  Dig.InlineV.lbu_ro_psteps hc idx hw hdec hrd s hpc (hP idx hidx) hro ha haddr

private theorem cw_in_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (q e lim : Nat) (he : e < 256) (hl : lim < 256) :
    ∀ f k d k' d' st, k < 256 → Dig.cwIn q e lim f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 18) → RodataAt s →
      s.getReg .x7 = BitVec.ofNat 64 lim → s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q)) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x14 = BitVec.ofNat 64 e → s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, PSteps image P s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 25) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [Dig.cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h7 h28 h29 h14 h11
    rw [Dig.cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc hP 18 2 rfl (by decide) Dig.cwSymG (by decide) rfl rfl s hpc
    replace r1 : RegsPreserved [.x30] s t1 := r1 _ rfl
    have e30 : t1.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - d))) := by
      rw [v1]; simp only [Dig.cwSymG.res, RegFile.get, E.eval, BinOp.eval, h28, h29, h14]
      rw [bv_ofNat_sub hg.1 (by omega), bv_ofNat_add, Nat.add_assoc]
    replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 20) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymG.res, E.eval]))
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro_ucw hc hP 20 rfl (rd := .x31) (rs := .x30) (off := 0#12) rfl (by decide) (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) hg.2 ((BitVec.add_zero _).trans e30)
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_psteps hc hP 21 1 rfl (by decide) Dig.cwSymH (by decide) rfl rfl t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := Dig.rob_lt (832 + 32 * q + (e - d))
    generalize Dig.rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x30, .x31] s t3 := (r1.trans r2 (c := [.x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 25 else 22) := by
      rw [p3]
      simp only [Dig.cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11), Dig.bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
    split_ifs at h with hlt hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, (s1.trans s2).trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block_psteps hc hP 22 3 rfl (by decide) Dig.cwSymI (by decide) rfl rfl t3 p3'
      replace r4 : RegsPreserved [.x11, .x29] t3 t4 := r4 _ rfl
      have e29 : t3.getReg .x29 + 1#64 = BitVec.ofNat 64 (d + 1) := by rw [r13 _ (by decide), h29]; exact bv_ofNat_add _ 1
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := (v4 _).trans e29
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [Dig.cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 _ (by decide), h11, r3 _ (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 18) := by
        rw [p4]
        simp only [Dig.cwSymI.res, E.eval, BinOp.eval, CmpOp.eval, e29, (r13 .x7 (by decide)).trans h7, Dig.bv_ult_nat (by omega : lim < 2 ^ 64) (by omega : d + 1 < 2 ^ 64)]
        rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl]
        exact bv_reloc_off p _ _ _ (by decide)
      obtain ⟨t5, s5, p5, r5, e11, e29', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4' (fun i hi => (m4 _).trans ((mm _).trans (hro i hi)))
        (by rw [r4 _ (by decide), r13 _ (by decide), h7]) (by rw [r4 _ (by decide), r13 _ (by decide), h28]) f29 (by rw [r4 _ (by decide), r13 _ (by decide), h14]) f11
      exact ⟨t5, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq (by simp only [Dig.cwSymG.res, Dig.cwSymH.res, Dig.cwSymI.res]; omega) (by simp only [Dig.cwSymG.res, Dig.cwSymH.res, Dig.cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29', fun m => (m5 m).trans ((m4 m).trans (mm m))⟩


private theorem cw_turn_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (r n q i e k k' d st f : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) (hi : i < 4) (he : e < 256)
    (hk : k < 256) (hin : Dig.cwIn (q + i) e (min (Dig.rob (712 + 8 * r + i)) e) f k 0 = some (k', d, st)) (hd : d ≤ e) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hS : Dig.CwSt s r n q i e k) :
    ∃ t N, N ≤ st + 14 ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 10 else 31) ∧ RegsPreserved Dig.cwClob s t ∧ Dig.CwSt t r n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc hP 10 1 rfl (by decide) Dig.cwSymC (by decide) rfl rfl s hpc
  replace r1 : RegsPreserved [.x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 11) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymC.res, E.eval]))
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r + i)) := by
    rw [v1]; simp only [Dig.cwSymC.res, RegFile.get, E.eval, BinOp.eval, hS.x5, hS.x17]
    rw [bv_ofNat_add, Nat.add_assoc]
  obtain ⟨t2, s2, p2, r2, e7, m2⟩ := lbu_ro_ucw hc hP 11 rfl (rd := .x7) (rs := .x6) (off := 0#12) rfl (by decide) (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) (by omega) ((BitVec.add_zero _).trans e6)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_psteps hc hP 12 1 rfl (by decide) Dig.cwSymD (by decide) rfl rfl t2 p2
  replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
  have hC := Dig.rob_lt (712 + 8 * r + i)
  generalize Dig.rob (712 + 8 * r + i) = C at *
  have r13 : RegsPreserved [.x6, .x7] s t3 := (r1.trans r2 (c := [.x6, .x7]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if C < e then 14 else 13) := by
    rw [p3]
    simp only [Dig.cwSymD.res, E.eval, CmpOp.eval, e7, (r2 .x14 (by decide)).trans ((r1 .x14 (by decide)).trans hS.x14), Dig.bv_ult_nat (by omega : C < 2 ^ 64) (by omega : e < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  -- the cap of this digit
  obtain ⟨t4, n4, hn4, s4, p4, r4, e7', m4⟩ : ∃ t4 n4, n4 ≤ 1 ∧ PSteps image P t3 n4 n4 t4 ∧ t4.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x7] t3 t4 ∧
      t4.getReg .x7 = BitVec.ofNat 64 (min C e) ∧ ∀ m, t4.getMem m = t3.getMem m := by
    by_cases h : C < e
    · rw [if_pos h] at p3'
      exact ⟨t3, 0, by omega, PSteps.refl _, p3', fun _ _ => rfl, by rw [min_eq_left h.le, r3 _ (by decide), e7], fun _ => rfl⟩
    · rw [if_neg h] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block_psteps hc hP 13 1 rfl (by decide) Dig.cwSymE (by decide) rfl rfl t3 p3'
      exact ⟨t4, 1, le_rfl, s4, p4.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymE.res, E.eval])), r4 _ rfl,
        by rw [v4, min_eq_right (by omega), ← hS.x14, ← r13 .x14 (by decide)]; rfl, m4⟩
  have r14 : RegsPreserved [.x6, .x7] s t4 := r13.trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block_psteps hc hP 14 4 rfl (by decide) Dig.cwSymF (by decide) rfl rfl t4 p4
  replace r5 : RegsPreserved [.x28, .x29] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 18) := p5.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymF.res, E.eval]))
  have r15 : RegsPreserved [.x6, .x7, .x28, .x29] s t5 := r14.trans r5 (by decide) (by decide)
  have e28 : t5.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i))) := by
    rw [v5]; simp only [Dig.cwSymF.res, RegFile.get, E.eval, BinOp.eval]
    rw [r14 _ (by decide), r14 _ (by decide), r14 _ (by decide), hS.x15, hS.x16, hS.x17, bv_ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]
    congr 1; omega
  obtain ⟨t6, s6, p6, r6, f11, f29, m6⟩ := cw_in_psteps hc hP (q + i) e _ he (by omega) f k 0 k' d st hk hin t5 p5 (fun i hi => (m5 _).trans ((m4 _).trans ((mm _).trans (hro i hi))))
    ((r5 _ (by decide)).trans e7') e28 (v5 _) ((r15 _ (by decide)).trans hS.x14) ((r15 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s t6 := r15.trans r6 (by decide) (by decide)
  have eA : t6.getReg .x12 + t6.getReg .x17 <<< 3 = BitVec.ofNat 64 (0x1240 + 8 * i) := by
    rw [r16 _ (by decide), r16 _ (by decide), hS.x12, hS.x17, bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have s7 := symRun_psteps_reloc Dig.cwSymJ (by decide) (CodeAt.sub hc 25 6 (by decide))
    (fun j hj => by
      have hj6 : j < 6 := by change j < ((CODE_unrank_cw.drop 25).take 6).length at hj; simp at hj; omega
      rw [BitVec.add_assoc, bv_ofNat_add, show 4 * 25 + 4 * j = 4 * (25 + j) by omega]
      exact hP (25 + j) (by omega))
    t6 p6 (by
      simp only [Result.obligsSafe, Dig.cwSymJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl, eA]
      simp only [BitVec.add_zero]
      exact FtsOwn.av8 (by omega) (Or.inl (by unfold VM_LO; omega)))
  have m7 : ∀ m, (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).getMem m =
      if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [← eA, ← f29, SymState.toState_getMem]
    simp only [Dig.cwSymJ.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  have r7 : RegsPreserved [.x14, .x17, .x30] t6 (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := SymState.regsPreserved rfl t6 _
  have e17 : t6.getReg .x17 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [r16 _ (by decide), hS.x17]; exact bv_ofNat_add _ 1
  have r17 : RegsPreserved Dig.cwClob s (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := r16.trans r7 (by decide) (by decide)
  refine ⟨_, _, ?_, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7), ?_, r17,
    ⟨(r17 _ (by decide)).trans hS.x5, (r7 _ (by decide)).trans f11, (r17 _ (by decide)).trans hS.x12, (r17 _ (by decide)).trans hS.x13, ?_,
      (r17 _ (by decide)).trans hS.x15, (r17 _ (by decide)).trans hS.x16, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [Dig.cwSymC.res, Dig.cwSymD.res, Dig.cwSymF.res, Dig.cwSymJ.res]; omega
  · simp only [SymState.toState_pc, Dig.cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e17, (r16 .x13 (by decide)).trans hS.x13, Dig.bv_ult_nat (by omega : i + 1 < 2 ^ 64) (by omega : n < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · simp only [SymState.toState_getReg, Dig.cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 _ (by decide), hS.x14, f29, bv_ofNat_sub hd (by omega)]
  · rw [SymState.toState_getReg]; exact e17
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m5, m4, mm]


private theorem cw_out_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (r n q : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, Dig.cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 10) → RodataAt s → Dig.CwSt s r n q i e k →
      ∃ t N, N ≤ st ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved Dig.cwClob s t ∧ n ≤ 4 ∧
        (∀ j, i ≤ j → j < n → t.getMem (BitVec.ofNat 64 (0x1240 + 8 * j)) = BitVec.ofNat 64 (ds.getD (j - i) 0)) ∧ MemEqOutside [(0x1240 + 8 * i, 0x1260)] s t := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro i e k ds st h; simp [Dig.cwOut] at h
  | succ f ih =>
    intro i e k ds st h hin s hpc hro hS
    rw [Dig.cwOut] at h
    by_cases hg : i < 4 ∧ e < 256 ∧ k < 256
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    split at h
    · cases h
    · rename_i k' d st1 h1
      by_cases hd : d ≤ e
      swap
      · rw [if_neg hd] at h; cases h
      rw [if_pos hd] at h
      split_ifs at h with hn1
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds2, st2⟩, h, hx⟩ := h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_psteps hc hP r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_pos hn1] at p1
        have hro1 : RodataAt t := fun j hj => (m1 _ ((fun e => by have h := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at h; omega))).trans (hro j hj)
        obtain ⟨u, N2, hN2, s2, p2, r2, n4, w2, m2⟩ := ih (i + 1) _ _ _ _ h hn1 t p1 hro1 S1
        refine ⟨u, N + N2, by omega, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), n4, fun j h1 h2 => ?_, fun m hm => ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [m2, w1, Nat.sub_self]; · rfl
            intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
          · rw [w2 j (by omega) h2, show j - i = j - (i + 1) + 1 by omega, List.getD_cons_succ]
        · have h0 := hm _ (List.mem_singleton_self _)
          simp only at h0
          rw [m2, m1]
          · rintro rfl
            rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
          · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_psteps hc hP r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega


private theorem unrankCw_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ PSteps image P s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hn, st, hst, hrun⟩ := Dig.cwRun_spec r k hr hk
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc hP 0 4 rfl (by decide) Dig.cwSymA (by decide) rfl rfl s (hpc.trans (BitVec.add_zero p).symm)
  replace r1 : RegsPreserved [.x5, .x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 4) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymA.res, E.eval]))
  have e5 : t1.getReg .x5 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r)) := by
    rw [v1]; simp only [Dig.cwSymA.res, RegFile.get, E.eval, BinOp.eval, ha0]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
    have hc : (16776504#64 : Word) = BitVec.ofNat 64 (RODATA_LO + 712) := by rw [hK]
    rw [hc, bv_ofNat_add]; congr 1; omega
  obtain ⟨t2, s2, p2, r2, e13, m2⟩ := lbu_ro_ucw hc hP 4 rfl (rd := .x13) (rs := .x5) (off := 4#12) rfl (by decide) (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) (a := 712 + 8 * r + 4) (by omega)
    (by rw [e5]; exact bv_ofNat_add _ 4)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨t3, s3, p3, r3, e14, m3⟩ := lbu_ro_ucw hc hP 5 rfl (rd := .x14) (rs := .x5) (off := 5#12) rfl (by decide) (by decide) t2 p2 (fun i hi => (g2 _).trans (hro i hi)) (a := 712 + 8 * r + 5) (by omega)
    (by rw [r2 _ (by decide), e5]; exact bv_ofNat_add _ 5)
  have g3 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (g2 m)
  obtain ⟨t4, s4, p4, r4, e15, m4⟩ := lbu_ro_ucw hc hP 6 rfl (rd := .x15) (rs := .x5) (off := 6#12) rfl (by decide) (by decide) t3 p3 (fun i hi => (g3 _).trans (hro i hi)) (a := 712 + 8 * r + 6) (by omega)
    (by rw [r3 _ (by decide), r2 _ (by decide), e5]; exact bv_ofNat_add _ 6)
  have g4 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (g3 m)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block_psteps hc hP 7 3 rfl (by decide) Dig.cwSymB (by decide) rfl rfl t4 p4
  replace r5 : RegsPreserved [.x16, .x17] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 10) := p5.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymB.res, E.eval]))
  have r04 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t5 :=
    (((r1.trans r2 (c := [.x5, .x6, .x13, .x14, .x15, .x16, .x17]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5
      (fun _ h => h) (by decide)
  have hS : Dig.CwSt t5 r (Dig.rob (712 + 8 * r + 4)) (Dig.rob (712 + 8 * r + 6)) 0 (Dig.rob (712 + 8 * r + 5)) k :=
    ⟨by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e5], (r04 _ (by decide)).trans ha1, (r04 _ (by decide)).trans ha2,
      by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), e13], by rw [r5 _ (by decide), r4 _ (by decide), e14], by rw [r5 _ (by decide), e15], v5 _, v5 _⟩
  have hpos : 0 < (S2795.caps r).length := by unfold S2795.caps; split_ifs <;> simp
  obtain ⟨t6, N, hN, s6, p6, r6, hn4, w6, m6⟩ := cw_out_psteps hc hP r _ _ hr (Dig.rob_lt _) (Dig.rob_lt _) 4 0 _ k _ st hrun (by omega) t5 p5 (fun i hi => (m5 _).trans ((g4 _).trans (hro i hi))) hS
  have s7 := PSteps.of_ret (P := P) hc 31 rfl t6 p6 (p6 ▸ hP 31 (by decide))
  have r07 : RegsPreserved leafClob s t6 := r04.trans r6 (by decide) (by decide)
  refine ⟨_, _, _, ?_, ?_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (r07 r hr), fun m hm => ?_⟩, fun d hd => ?_⟩
  · simp only [Dig.cwSymA.res, Dig.cwSymB.res]; omega
  · simp only [Dig.cwSymA.res, Dig.cwSymB.res]; omega
  · change t6.getReg .x1 &&& ~~~1#64 = _
    rw [r07 _ (by decide)]
  · exact (m6 m hm).trans ((m5 m).trans (g4 m))
  · have h := w6 d (by omega) (by omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h


theorem unrankCw_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_cw) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ ColdSteps s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) :=
  unrankCw_psteps codeAt_SG_unrank_cw ucw_cold s hpc r k hr hk hro ha0 ha1 ha2

shrincs_block bR := symRun {} ((CODE_bgs_sign.drop 14).take 11) 0x2ee8#64 40
shrincs_block bN1 := symRun {} ((CODE_bgs_sign.drop 25).take 4) 0x2f14#64 40
shrincs_block bN2 := symRun {} ((CODE_bgs_sign.drop 29).take 5) 0x2f24#64 40
shrincs_block bN3 := symRun {} ((CODE_bgs_sign.drop 34).take 3) 0x2f38#64 40
shrincs_block bN4 := symRun {} ((CODE_bgs_sign.drop 37).take 1) 0x2f44#64 40
shrincs_block bN6 := symRun {} ((CODE_bgs_sign.drop 38).take 1) 0x2f48#64 40

theorem valid8 {n : Nat} (h8 : n % 8 = 0) (h : n + 8 ≤ VM_LO ∨ VM_HI ≤ n ∧ n + 8 ≤ MEMORY_BYTES) : safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  FtsOwn.av8 h8 (by unfold MEMORY_BYTES at h; exact h)

theorem runR (s : MachineState) (hpc : s.pc = 0x2ee8#64) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = SG_PC_unrank_cw ∧ t.getReg .x1 = 0x2f14#64 ∧ t.getReg .x10 = BitVec.ofNat 64 r ∧
      t.getReg .x11 = s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x12 = ADDR_BGS_DIGS ∧
      t.getReg .x18 = s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x19 = s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (8 * r) := by rw [bv_shl_ofNat_eq r 3 (by decide) (by omega)]; exact congrArg _ (Nat.mul_comm _ _)
  have hb : bR.res.obligsSafe s := by
    simp only [Result.obligsSafe, bR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h22]
    change safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true
    rw [e, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold VM_LO VM_HI MEMORY_BYTES) <;> omega
  refine ⟨_, bsBlk bR rfl (by decide) s hpc hb, rfl, rfl, h22, ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩ <;>
  · change s.getMem (s.getReg .x22 <<< 3 + _) = _
    rw [h22, e, BitVec.add_comm]; rfl

/-- The number of owners: `s5 = nOwners U r`, `s7 = log2` of the bytes per owner, `s4 = 0`. -/
theorem runN (s : MachineState) (hpc : s.pc = 0x2f14#64) (p : HTPos) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hu : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 p.uLog) :
    ∃ t k, k ≤ 15 ∧ ColdSteps s k k t ∧ t.pc = 0x436c#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have tr : ∀ {a b c : MachineState}, RegsPreserved [.x5, .x20, .x21, .x23] a b → RegsPreserved [.x5, .x20, .x21, .x23] b c →
    RegsPreserved [.x5, .x20, .x21, .x23] a c := fun h1 h2 => h1.trans h2 (fun _ h => h) (fun _ h => h)
  -- the last instruction, from 0x2f48
  have fin : ∀ (u : MachineState) (k : Nat), k ≤ 14 → ColdSteps s k k u → u.pc = 0x2f48#64 → u.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) →
      u.getReg .x23 = BitVec.ofNat 64 6 → RegsPreserved [.x5, .x20, .x21, .x23] s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t k, k ≤ 15 ∧ ColdSteps s k k t ∧ t.pc = 0x436c#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun u k hk hs hp h1 h2 hr hm => ⟨_, k + 1, by omega, hs.trans (bsBlk bN6 rfl (by decide) u hp trivial), rfl, h1, h2,
      tr hr (SymState.regsPreserved rfl u _), hm⟩
  have s1 := bsBlk bN1 rfl (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x20, .x21, .x23] s (bN1.res.toState s) := SymState.regsPreserved rfl s _
  by_cases c : 1 < r
  · refine fin _ 4 (by decide) s1 ?_ ?_ ?_ r1 fun a => rfl
    · change (if (1#64).ult (s.getReg .x22) then 0x2f48#64 else 0x2f24#64) = _
      rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_pos (decide_eq_true (by exact c))]
    · rw [nOwners, if_neg (by omega), if_neg (by omega)]; rfl
    · rfl
  have p1 : (bN1.res.toState s).pc = 0x2f24#64 := by
    change (if (1#64).ult (s.getReg .x22) then 0x2f48#64 else 0x2f24#64) = _
    rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_neg (by rw [decide_eq_true_eq]; exact c)]
  have m1 : ∀ a, (bN1.res.toState s).getMem a = s.getMem a := fun a => rfl
  have q1 : (bN1.res.toState s).getReg .x22 = BitVec.ofNat 64 r := h22
  have w1 : (bN1.res.toState s).getReg .x23 = 6#64 := rfl
  generalize bN1.res.toState s = t1 at *
  have s2 := bsBlk bN2 rfl (by decide) t1 p1 trivial
  have r2 : RegsPreserved [.x5, .x20, .x21, .x23] t1 (bN2.res.toState t1) := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, (bN2.res.toState t1).getMem a = t1.getMem a := fun a => rfl
  have w2 : (bN2.res.toState t1).getReg .x23 = 6#64 := w1
  have v2 : (bN2.res.toState t1).getReg .x21 = BitVec.ofNat 64 p.U := by
    change 1#64 <<< ((t1.getMem 0x1118#64).toNat % 64) = _
    rw [m1, show s.getMem 0x1118#64 = _ from hu, HTPos.U]
    rcases uLog_mem p with h | h | h <;> rw [h] <;> rfl
  have p2 : (bN2.res.toState t1).pc = if r = 0 then 0x2f48#64 else 0x2f38#64 := by
    change (if t1.getReg .x22 == 0#64 then 0x2f48#64 else 0x2f38#64) = _
    rw [q1]; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  generalize bN2.res.toState t1 = t2 at *
  have s12 := s1.trans s2
  have r12 := tr r1 r2
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact fin t2 _ (by decide) s12 p2 v2 w2 r12 fun a => (m2 a).trans (m1 a)
  have s3 := bsBlk bN3 rfl (by decide) t2 p2 trivial
  have r3 : RegsPreserved [.x5, .x20, .x21, .x23] t2 (bN3.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (bN3.res.toState t2).getMem a = t2.getMem a := fun a => rfl
  have w3 : (bN3.res.toState t2).getReg .x23 = 6#64 := w2
  have v3 : (bN3.res.toState t2).getReg .x21 = BitVec.ofNat 64 p.U <<< 4 := by rw [← v2]; rfl
  have p3 : (bN3.res.toState t2).pc = if (BitVec.ofNat 64 p.U <<< 4 &&& 256#64) != 0#64 then 0x2f48#64 else 0x2f44#64 := by rw [← v2]; rfl
  generalize bN3.res.toState t2 = t3 at *
  have s13 := s12.trans s3
  have r13 := tr r12 r3
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => ((m3 a).trans (m2 a)).trans (m1 a)
  by_cases c4 : p.uLog = 4
  · rw [HTPos.U, c4] at p3 v3
    refine fin t3 _ (by decide) s13 p3 (v3.trans ?_) w3 r13 m13
    rw [HTPos.U, c4]; rfl
  · have p3' : t3.pc = 0x2f44#64 := by rw [p3, HTPos.U]; rcases uLog_mem p with h | h | h <;> [exact absurd h c4; skip; skip] <;> rw [h] <;> rfl
    refine fin _ _ (by decide) (s13.trans (bsBlk bN4 rfl (by decide) t3 p3' trivial)) rfl ?_ w3 (tr r13 (SymState.regsPreserved rfl t3 _)) m13
    rw [HTPos.U]; rcases uLog_mem p with h | h | h <;> [exact absurd h c4; skip; skip] <;> rw [h] <;> rfl

/-- From the head of a round to the row pass. -/
theorem roundPre (s : MachineState) (hpc : s.pc = 0x2ee8#64) (gd : GoodDigest) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hro : RodataAt s) (hgd : DigestInMem s gd) :
    ∃ t k y, k ≤ 330 ∧ y ≤ 330 ∧ ColdSteps s k y t ∧ t.pc = 0x436c#64 ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
      t.getReg .x19 = BitVec.ofNat 64 (gd.ch.leaf r) ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ FDigs t r (gd.ch.digits r) ∧
      RegsPreserved (callerClob ++ [.x18, .x19, .x20, .x21, .x23]) s t ∧ MemEqOutside [(0x1240, 0x1260)] s t := by
  obtain ⟨t1, s1, p1, a1, a10, a11, a12, a18, a19, r1, m1⟩ := runR s hpc r hr h22
  have hro1 : RodataAt t1 := fun i hi => (m1 _).trans (hro i hi)
  have hpl := CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt
  obtain ⟨t2, k, y, hk, hy, s2, ⟨p2, r2, m2⟩, hf⟩ := unrankCw_cold t1 p1 r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) hr hpl.1 hro1 a10
    (a11.trans (hgd.words ⟨r, hr⟩)) a12
  have e2 : t2.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog :=
    (getMem_frame m2 (n := 0x1118) (by decide) (by decide)).trans ((m1 _).trans hgd.uLog)
  obtain ⟨t3, k3, hk3, s3, p3, a21, a23, r3, m3⟩ := runN t2 (by rw [p2, a1]; rfl) gd.pos r hr
    ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h22)) e2
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3, ?_, ?_, a21, a23, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [r3 _ (by decide), r2 _ (by decide), a18]; exact hgd.owners r hr
  · rw [r3 _ (by decide), r2 _ (by decide), a19]; exact hgd.leaves r hr
  · intro d hd; rw [m3, CodeW.Choice.digits, dif_pos hr, hpl.2]; exact hf d hd
  · exact (r1.trans r2 (c := callerClob ++ [.x18, .x19, .x20, .x21, .x23]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  · intro a ha; rw [m3, m2 a ha, m1]

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
