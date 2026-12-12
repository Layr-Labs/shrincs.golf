import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.HtSignRest
import ShrincsGolfCandidate.Match.Machine.SgTryNat
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.TopP
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.SgVmBoot

section SignBoot_fold_sec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def mtPrepCode := (CODE_SG_mt_boot.drop 97).take 3
private def endCode := (CODE_SG_mt_boot.drop 157).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgMtPrep := symRun {} mtPrepCode 0x36a0#64 6
shrincs_block sgEnd := symRun {} endCode 0x3790#64 5

private theorem codeAt_mtPrep : CodeAt signImage 0x36a0#64 mtPrepCode :=
  CodeAt.sub codeAt_SG_sg_mt_boot 97 3 (by decide)

private theorem codeAt_mt : CodeAt signImage 0x36ac#64 MtExpand.bodyWords := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 100 24 (by decide)
  have e : (CODE_SG_mt_boot.drop 100).take 24 = MtExpand.bodyWords := by decide +kernel
  rwa [e] at h

private theorem codeAt_ro : CodeAt signImage 0x370c#64 Rodec.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 124 19 (by decide)
  have e : (CODE_SG_mt_boot.drop 124).take 19 = Rodec.rodecCode := by decide +kernel
  rwa [e] at h

private theorem codeAt_lz : CodeAt signImage 0x3758#64 NibbleTail.vfWords := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 143 14 (by decide)
  have e : (CODE_SG_mt_boot.drop 143).take 14 = NibbleTail.vfWords := by decide +kernel
  rwa [e] at h

private theorem sg_mt_slice : ∀ i < 142, sgData.getD (138 + i) 0#8 = mtPacked.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 142 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 138 + i), h1,
    show 138 + i - 138 = i by omega, List.getElem?_append_left (by omega : i < mtPacked.length)]

private theorem sg_vf_slice : ∀ i < 377, sgData.getD (280 + i) 0#8 = vfData.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 142 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 280 + i), h1,
    show 280 + i - 138 = 142 + i by omega, List.getElem?_append_right (by omega : mtPacked.length ≤ 142 + i), h2,
    show 142 + i - 142 = i by omega]

theorem run_cold (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd60#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 20000 ∧ cyc ≤ 20000 ∧ ColdSteps s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_cold_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let u := sgEntry.res.toState s
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a17, a27, aMs, aMem⟩ :=
    SgGen.generate u rfl hsp hs0 (hleb.of_getMem_eq fun _ _ => rfl) hzero
  have stMP := symRun_cold_sound sgMtPrep codeAt_mtPrep a pa trivial
  let p := sgMtPrep.res.toState a
  have p2 : p.getReg .x2 = BitVec.ofNat 64 0xfffdea := by
    have : p.getReg .x2 = a.getReg .x2 := rfl
    rw [this, a2]
  have p6 : p.getReg .x6 = 0xffe4f0#64 := by
    change a.getReg .x27 + 0xfffffffffffffd00#64 = 0xffe4f0#64
    rw [a27]; decide
  have p17 : p.getReg .x17 = 1#64 := a17
  have p27 : p.getReg .x27 = 0xffe7f0#64 := a27
  have pSrc : ∀ i < 142, p.getByte (BitVec.ofNat 64 (0xfffdea + i)) = mtPacked.getD i 0#8 := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffdea + i)) = s.getByte (BitVec.ofNat 64 (0xfffdea + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffdea + i)) = s.getByte (BitVec.ofNat 64 (0xfffdea + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdea + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffdea + i = 0xfffd60 + (138 + i) by omega, hleb (138 + i) (by omega), sg_mt_slice i hi]
  obtain ⟨g, stG, pg, g2, g6, g4, g29, gR0, gR1, gR14, gMt, gMem, gRegs⟩ :=
    MtExpand.run_body_psteps (P := ColdPC) codeAt_mt (coldRangeBool_spec (pc := 0x36ac#64) (n := 24) (by decide)) 0xfffdea (by decide) (by decide) p rfl p2 p6 rfl p17 rfl pSrc
  have gVf : ∀ i < 377, g.getByte (BitVec.ofNat 64 (0xfffe78 + i)) = vfData.getD i 0#8 := by
    intro i hi
    have hkeep : g.getByte (BitVec.ofNat 64 (0xfffe78 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe78 + i)) := by
      unfold MachineState.getByte
      have hhi : 0xfffa70 ≤ (alignToDword (BitVec.ofNat 64 (0xfffe78 + i))).toNat := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe78 + i) (by omega)]; omega
      have hpa : ∀ w, p.getMem w = a.getMem w := fun _ => rfl
      have hus : ∀ w, u.getMem w = s.getMem w := fun _ => rfl
      rw [gMem _ (.inr (.inr hhi)), hpa, aMem _ (.inr (by omega)), hus]
    rw [hkeep, show 0xfffe78 + i = 0xfffd60 + (280 + i) by omega, hleb (280 + i) (by omega), sg_vf_slice i hi]
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ :=
    Rodec.rd_run_psteps codeAt_ro (coldRangeBool_spec (by decide)) 0xfffe78 (by decide) (by decide) g (pg.trans (by decide)) g2 g6 g4 g29 (fun i hi => gVf i (by omega))
  have rSrc : ∀ i < 119, r.getByte (BitVec.ofNat 64 (0xffff7a + i)) = NibbleTail.lzData i := by
    intro i hi
    have hkeep : r.getByte (BitVec.ofNat 64 (0xffff7a + i)) = g.getByte (BitVec.ofNat 64 (0xffff7a + i)) := by
      unfold MachineState.getByte
      rw [rMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xffff7a + i) (by omega)]; omega))]
    rw [hkeep, show 0xffff7a + i = 0xfffe78 + (258 + i) by omega, gVf (258 + i) (by omega)]; rfl
  have rPre : ∀ m < 824, r.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := rRo (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have r4 : r.getReg .x4 = 0x1000000#64 := (rRegs .x4 (by decide)).trans g4
  obtain ⟨w, stW, pw, wRegs, wRo, wMem⟩ :=
    NibbleTail.run_vf_psteps codeAt_lz (coldRangeBool_spec (by decide)) 0xffff7a (by decide) (by decide) r (pr.trans (by decide)) r2 r6 r4 rSrc rPre
  have stFinal := symRun_cold_sound sgEnd (CodeAt.sub codeAt_SG_sg_mt_boot 157 3 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans p27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change w.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [w27]; decide
  have t4 : t.getReg .x4 = 0x1000000#64 := (wRegs .x4 (by decide)).trans r4
  have memFinal (x : Word) (hx : x.toNat < 0xfffda8) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgMtPrep.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgMtPrep.res, sgEnd.res]; omega,
    (((((stE.trans stA).trans stMP).trans stG).trans stR).trans stW).trans stFinal,
    rfl, t2, rfl, t4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8 * i)).toNat = 0xffe7f0 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [memMid _ (by omega), gMem _ (.inr (.inl (by omega)))]
    exact aMs i hi
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR0 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR1 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR14 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · intro i hi; exact wRo i hi
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [memMid x (by omega), gMem x (.inl (by omega))]
    exact aMem x (.inl (by omega))


theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd60#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 20000 ∧ cyc ≤ 20000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  obtain ⟨t, k, cyc, hk, hc, st, rest⟩ := run_cold s hpc hsp hs0 hleb hzero
  exact ⟨t, k, cyc, hk, hc, st.toSteps, rest⟩

end ShrincsGolfCandidate.S2769.Machine.SignBoot

end SignBoot_fold_sec

section SignTopLoop_fold_sec

/-! # Lane S0: one attempt and the whole loop, in lockstep with `signLoopM` -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.FtsSignP ShrincsGolfCandidate.S2769.Machine.Pre0P ShrincsGolfCandidate.S2769.Machine.HtS ShrincsGolfCandidate.S2769.Machine.SgTryNat

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Frames -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

/-! ### One attempt -/

/-- `againU fullUP` is `fullUP` with the accepted pair hashed once more, as `againS0`. -/
theorem offer_again (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (againU fullUP) seed gd sib =
    ftsOfferU fullUP seed gd sib >>= fun o => match o with
      | none => pure none
      | some (f, d0) => againS0 gd.pos f.top >>= fun _ => pure (some (f, d0)) := by
  unfold ftsOfferU
  simp only [bind_assoc]
  refine bind_congr fun x => ?_
  rcases x with ⟨tops, g, eds⟩
  simp only [againU, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨q, a⟩
  · simp
  · simp [againS0, upCtx, nodesOf]

theorem signAttemptS_eq (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) : signAttemptS searchP (againU fullUP) seed t3 r gd =
    (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) >>= fun x => match x.2 with
      | none => pure (.inl 0)
      | some (f, d0) => signLayers60S (againU fullUP) seed t3 gd.pos x.1 d0 f.top >>= fun y => match y with
        | .inl c => pure (.inl c)
        | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)))) := by
  unfold signAttemptS
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun s0 => ?_
  rw [offer_again, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨f, d0⟩
  · simp
  · simp only [pure_bind]; rw [signLayers60S, bind_assoc]; rfl

theorem lv_and {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α} (h : Leaves P oa) (h' : Leaves Q oa) : Leaves (fun a => P a ∧ Q a) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨h, h'⟩
  | query_bind q k ih => exact fun v => ih v (h v) (h' v)

theorem digs0_lt {t : Nat} {u : BitVec 256} (c : Nat) : ((decodeHWotsTarget 0 t u).getD []).getD c 0 < htW 0 := by
  have hw : htW 0 = 54 := rfl
  cases h : decodeHWotsTarget 0 t u with
  | none => rw [hw]; simp
  | some ds =>
    have hd := target_ok (by decide) h
    rw [Option.getD_some]
    by_cases hc : c < ds.length
    · have := hd.2.1 _ (List.getElem_mem hc)
      rw [← List.getElem_eq_getD (h := hc)]; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rw [hw]; decide

theorem pre0_in (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) :
    Leaves (fun x : Pre × Option (FtsOut × List Nat) => ∀ f d, x.2 = some (f, d) → FtsFine gd.pos.uLog f ∧ ∀ c, d.getD c 0 < htW 0)
      (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) := by
  refine lv_bind (lv_true _) fun s0 _ => lv_bind (lv_and (Q := fun o => ∀ f d, o = some (f, d) → ∀ c, d.getD c 0 < htW 0) (ftsOffer_in seed gd s0.nd) ?_) fun o ho => lv_pure fun f d hf => ⟨ho.1 f d hf, ho.2 f d hf⟩
  unfold ftsOfferU
  refine lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun t _ => lv_pure fun f d hf => ?_
  obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.1 hf
  cases e
  exact digs0_lt

theorem coef_eq {s t : MachineState} {a : Word} {cs : List Nat} (hm : ∀ a, t.getMem a = s.getMem a) (h : ShrincsGolfCandidate.S2769.Machine.CoefAt s a cs) :
    ShrincsGolfCandidate.S2769.Machine.CoefAt t a cs :=
  ⟨h.pos, h.len, h.lt, fun i hi => by have := h.mem i hi; unfold NodeAt at this ⊢; simp only [hm]; exact this, (hm _).trans h.last⟩

theorem dim_of {s : MachineState} {gd : GoodDigest} (h : DigMem s gd) : DigestInMem s gd := ⟨h.pos, h.leaf, h.own0, h.uLog, h.leaves, h.owners, h.words⟩

/-- Ready for `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 160 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ RodataAt t ∧ ∃ p nds gd, Encodable p ∧ (∀ x ∈ nds, InMerkle x) ∧
  (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) ∧ p.stream = streamOf gd.pos nds ∧ PackMem t p nds ∧ DigestInMem t gd ∧ sig = encodeSig p

def ATT_STEPS : Nat := (PRE_CYC_HYB + BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4) + (PRE_BL + BG_BL) + (HS_CYC_HYB + HS_BL_HYB) + 20000
def ATT_CYC : Nat := 130 * (PRE_BL + BG_BL) + (PRE_CYC_HYB + BGS_K_HYB + msCyc 4 + PC_NAT * mTop 4) + 130 * HS_BL_HYB + HS_CYC_HYB + 22000

shrincs_block t157 := symRun {} (mC 119 1) (mP 119) 60

theorem decode_cold_all : ∀ i < 100, ColdPC (SG_PC_decode_hmsg_fields + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (by decide +kernel)

private theorem hyb_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : HybRun g ideal m P) (hQ : PathInv Q ideal) : HybRun g ideal m (fun t a c => P t a c ∧ Q a) :=
  fun h0 hm0 => ((h h0 hm0).inv hQ).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hq⟩ _ => ⟨g', hm', hp, hq⟩

set_option maxHeartbeats 800000 in
theorem att_run (P0 : Pre0SpecHyb) (HS : HtSignSpecHyb) (s : MachineState) (hpc : s.pc = mP 100) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val)
    (h1008 : s.getMem 0x1008#64 = saltLo r0 trial) (h1010 : s.getMem 0x1010#64 = saltHi r0 trial) :
    HybRun s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd) ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl l => if 3 < l then t.pc = mP 157 else Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
      | .inr sig => Won t sig) := by
  unfold Pre0SpecHyb at P0
  unfold HtSignSpecHyb at HS
  unfold ATT_STEPS ATT_CYC
  generalize msCyc 4 = X1 at *
  generalize mTop 4 = X2 at *
  generalize PC_NAT = X3 at *
  generalize X3 * X2 = X4 at *
  generalize PRE_CYC_HYB = X5 at *
  generalize BGS_K_HYB = X5b at *
  generalize PRE_BL = X6 at *
  generalize BG_BL = X7 at *
  generalize HS_CYC_HYB = B at *
  generalize HS_BL_HYB = B2 at *
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have hu := uLog_le gd.pos
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg h1008 h1010 h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec_psteps codeAt_SG_decode_hmsg_fields decode_cold_all u1 p1 ((r1 _ (by decide)).trans h.rg.x3) ((r1 _ (by decide)).trans h.rg.x4) ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    (h.fx.mt.keep fun n hn1 hn2 => m1 _ (by rw [bv_ofNat_toNat_of_lt hn2]; omega)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : ColdSteps u2 1 1 (t156.res.toState u2) := m_steps_cold 118 1 t156 (by decide) u2 (p2.trans (by decide)) trivial
  have p3 : (t156.res.toState u2).pc = SG_PC_hs_pre0 := rfl
  have q3 : (t156.res.toState u2).getReg .x1 = mP 119 := rfl
  have r3 : RegsPreserved [.x1] u2 (t156.res.toState u2) := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, (t156.res.toState u2).getMem a = u2.getMem a := fun a => rfl
  generalize t156.res.toState u2 = u3 at *
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej b3 b2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  rw [signAttemptS_eq]
  refine hsrun (m := X5 + X5b + X1 + X4 + (X6 + X7) + (B + B2 + 1500)) ((s1.trans s2).trans s3) ?_ (by omega)
  refine hsbind (hyb_inv (P0 u3 seed t3 gd p3 e3.rg.x3 e3.rg.x4 e3.fx.ro e3.fx.tb d3 e3.fx.sd e3.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega)) (pre0_in seed t3 gd))
    (m₂ := B + B2 + 1500) ?_ (by omega)
  rintro u4 ⟨s0, of⟩ c4 ⟨⟨⟨p4, r4, m4⟩, hc4, hlf, hin, hN, hC, hof⟩, fine⟩
  simp only [MemEqOutside, stk, sp3, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  replace p4 : u4.pc = mP 119 := p4.trans (by decide)
  have s5 : ColdSteps u4 1 1 (t157.res.toState u4) := m_steps_cold 119 1 t157 (by decide) u4 p4 trivial
  have p5 : (t157.res.toState u4).pc = if u4.getReg .x16 == 0#64 then mP 149 else mP 120 := rfl
  have e4 : Env u4 seed msg t3 r0 trial rej b3 b2 := e3.frame (r4.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m4 a (by omega)]
  cases of with
  | none =>
    dsimp only at hof ⊢
    rw [hof] at p5
    have r5 : RegsPreserved [.x1] u4 (t157.res.toState u4) := SymState.regsPreserved rfl u4 _
    have e5 : Env (t157.res.toState u4) seed msg t3 r0 trial rej b3 b2 := e4.frame (r5.mono (by decide)) fun a _ => rfl
    obtain ⟨t, k, hk, s6, hC6⟩ := inc_run _ p5 e5 ht hj
    refine hsdone (s5.trans s6) (fun c6 _ hc6c _ _ c0 _ hc0c _ _ => ⟨?_, ?_⟩) (by omega)
    · obtain ⟨h1, h2⟩ := hc4
      unfold ORACLE_QUERY_RISCV_CYCLES at h1
      simp only [ExecCost.add]; omega
    · dsimp only
      rw [if_neg (by omega)]
      have n3 : nb3 0 gd b3 = b3 := if_neg (by decide)
      have n2 : nb2 0 gd b2 = b2 := if_neg (by decide)
      rw [n3, n2]; exact hC6
  | some fd =>
  obtain ⟨f, d0⟩ := fd
  dsimp only at hof ⊢
  obtain ⟨x16, nL, nR, fm, wd, iL, iR⟩ := hof
  replace fine := fine f d0 rfl
  rw [x16] at p5
  replace p5 : (t157.res.toState u4).pc = mP 120 := p5
  have s5' : ColdSteps u4 2 2 (t158.res.toState (t157.res.toState u4)) := s5.trans (m_steps_cold 120 1 t158 (by decide) _ p5 trivial)
  clear s5
  have q5 : (t158.res.toState (t157.res.toState u4)).getReg .x1 = mP 121 := rfl
  have r5 : RegsPreserved [.x1] u4 (t158.res.toState (t157.res.toState u4)) :=
    (SymState.regsPreserved rfl u4 _ : RegsPreserved [.x1] u4 (t157.res.toState u4)).trans (SymState.regsPreserved rfl _ _ : RegsPreserved [.x1] _ (t158.res.toState (t157.res.toState u4))) (fun _ h => h) (fun _ h => h)
  have m5 : ∀ a, (t158.res.toState (t157.res.toState u4)).getMem a = u4.getMem a := fun a => rfl
  have nL5 : NodeRegs (t158.res.toState (t157.res.toState u4)) .x10 .x11 .x12 f.top.1 := nL
  have nR5 : NodeRegs (t158.res.toState (t157.res.toState u4)) .x13 .x14 .x15 f.top.2 := nR
  have hN5 : NodeAt (t158.res.toState (t157.res.toState u4)) ADDR_AUTH0 s0.nd := hN
  have wd5 : WDigs (t158.res.toState (t157.res.toState u4)) d0 (htL 0) := wd
  replace p5 : (t158.res.toState (t157.res.toState u4)).pc = SG_PC_ht_sign := rfl
  generalize t158.res.toState (t157.res.toState u4) = u5 at *
  have R5 : RegsPreserved callerClob u3 u5 := r4.trans r5 (fun _ h => h) (by decide)
  have e5 : Env u5 seed msg t3 r0 trial rej b3 b2 := e3.frame (R5.mono (by decide)) fun a ha => by
    unfold Prot at ha; rw [m5, m4 a (by omega)]
  have d5 : DigestInMem u5 gd := d3.frame fun a ha => by rw [m5, m4 a (by omega)]
  have M5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u5.getMem a = u1.getMem a := fun a ha => by rw [m5, m4 a (by omega), M3 a ha]
  have sp5 : (u5.getReg .x2).toNat = 0xffe4f0 := by rw [e5.rg.x2]; rfl
  refine hsrun (m := B + B2 + 1300) s5' ?_ (by omega)
  refine hsbind (hyb_inv (HS u5 seed t3 gd s0 d0 f.top p5 e5.rg.x3 e5.rg.x4 e5.fx.ro e5.fx.tb d5 e5.fx.sd e5.fx.lv e5.fx.dp
      (by unfold StackMS MEMORY_BYTES; omega) (by omega) hlf hin hN5 (coef_eq m5 hC) wd5 (fun c => fine.2 c) nL5 nR5 iL iR)
    (layers60_in again_fit seed t3 e5.fx.lv.leaves.lt e5.fx.lv.pair.fit gd.pos s0 d0 f.top ⟨hin, hlf⟩)) (m₂ := 1300) ?_ (by omega)
  rintro u6 r c6 ⟨⟨⟨p6, r6, m6⟩, hc6, hr⟩, fineL⟩
  simp only [MemEqOutside, stk, sp5, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m6
  rw [q5] at p6
  have e6 : Env u6 seed msg t3 r0 trial rej b3 b2 := e5.frame (r6.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m6 a (by omega)]
  have R6 := R3.trans (R5.trans r6 (c := callerClob) (fun _ h => h) (fun _ h => h)) (c := callerClob) (fun _ h => h) (fun _ h => h)
  have cyc : ∀ (c0 c5 c7 : ExecCost), c0.cycles ≤ 30 * (k1 + k2 + 1) → c5.cycles ≤ 60 → c7.cycles ≤ 30 * 43 →
      (c0.add (c4.add (c5.add (c6.add c7)))).cycles ≤ 130 * (X6 + X7) + (X5 + X5b + X1 + X4) + 130 * B2 + B + 22000 := fun c0 c5 c7 hc0 hc5 hc7 => by
    obtain ⟨h1, h2⟩ := hc4; obtain ⟨h3, h4⟩ := hc6
    unfold ORACLE_QUERY_RISCV_CYCLES at h1 h3
    simp only [ExecCost.add]; omega
  cases r with
  | inl l =>
    obtain ⟨hl, h10⟩ := hr
    obtain ⟨t, k, hk, s7, hC⟩ := fail_run u6 (p6.trans (by decide)) e6 ht hj gd hl h10 ((R6 _ (by decide)).trans v24) ((R6 _ (by decide)).trans v25)
    refine hsdone s7 (fun c7 _ hc7c _ _ c5 _ hc5c _ _ c0 _ hc0c _ _ => ⟨cyc c0 c5 c7 hc0c hc5c (by omega), by dsimp only; rw [if_neg (by omega)]; exact hC⟩) (by omega)
  | inr os =>
    obtain ⟨h10, h4, hL⟩ := hr
    have s7 : ColdSteps u6 1 1 (t159.res.toState u6) := m_steps_cold 121 1 t159 (by decide) u6 (p6.trans (by decide)) trivial
    have p7 : (t159.res.toState u6).pc = mP 160 := by
      change (if (u6.getReg .x10).slt 0#64 then mP 160 else mP 122) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine t3 gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]; exact fineL os rfl l hl
    have hL7 : ∀ l < 4, LayerInMem (t159.res.toState u6) gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩) := fun l hl =>
      ⟨(hL l hl).ctr, (hL l hl).nonce, (hL l hl).rem, (hL l hl).chains, (hL l hl).path⟩
    have m7 : ∀ a, (t159.res.toState u6).getMem a = u6.getMem a := fun a => rfl
    have x7 : (t159.res.toState u6).getReg .x2 = u6.getReg .x2 := rfl
    have x73 : (t159.res.toState u6).getReg .x3 = u6.getReg .x3 := rfl
    have x74 : (t159.res.toState u6).getReg .x4 = u6.getReg .x4 := rfl
    generalize t159.res.toState u6 = u7 at *
    have e7 := e6.fx.frame fun a _ => m7 a
    have k6 : ∀ a : Word, a.toNat < 0x25e0 ∧ 0x2000 ≤ a.toNat ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 ∨ 0x1a40 ≤ a.toNat ∧ a.toNat < 0x1a48 ∨
        0x30a0 ≤ a.toNat ∧ a.toNat < 0x30a0 + 32 * gd.pos.uLog → u7.getMem a = u4.getMem a := fun a ha => by rw [m7, m6 a (by omega), m5]
    have k5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u7.getMem a = u1.getMem a := fun a ha => by
      rw [m7, m6 a (by omega), M5 a (by omega)]
    refine hsdone s7 (fun c7 _ hc7c _ _ c5 _ hc5c _ _ c0 _ hc0c _ _ => ⟨cyc c0 c5 c7 hc0c hc5c (by omega), p7, x7.trans e6.rg.x2, x73.trans e6.rg.x3, x74.trans e6.rg.x4, e7.ro, _, _, gd, sig_encodable _ fine.1 fl, sent_in fine.1 fl, fun j => congrFun (Corr.out_hi ..) j, Corr.out_stream .., ?_,
      d5.frame fun a ha => by rw [m7, m6 a (by omega)], rfl⟩) (by decide)
    refine sig_inMem fine.1 fl ?_ ?_ ?_ ⟨node_keep (by decide) fm.guard fun a ha => ?_, fun i hi => node_keep (by unfold slotA; omega) (fm.edges i hi) fun a ha => ?_,
      fun k hk => node_keep (by unfold mnodeA; omega) (fm.path k hk) fun a ha => ?_, ?_⟩ fun l hl => ?_
    · rw [k5 _ (by decide), w0]; rfl
    · rw [k5 _ (by decide), w1]; rfl
    · have e : authTopStrip ((os.getD 3 (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)).path.getLastD 0) = authTopStrip (topSib t3 gd.pos.lf3.val) := by rw [(fl 3 (by decide)).top rfl]; rfl
      rw [e]; exact ⟨(k5 _ (by decide)).trans wc.1, (k5 _ (by decide)).trans wc.2⟩
    · exact k6 a (by unfold slotA at ha; omega)
    · exact k6 a (by unfold slotA at ha; omega)
    · exact k6 a (by unfold mnodeA at ha; omega)
    · exact (k6 _ (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))).trans fm.nonce
    · rw [os' l hl]; exact hL7 l hl

/-! ### The loop (Hybrid VM via `SgTryNat.hyb_try_loop`) -/

abbrev ATT_S : Nat := 1100998231
abbrev ATT_C : Nat := 2019449400
theorem att_num : ATT_STEPS = ATT_S ∧ ATT_CYC = ATT_C := by decide +kernel

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * (ATT_S + 250) + 250
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 238 + (26 - rej) * (ATT_C + 238) + 238

/-- Dynamic-budget bind for `HybRun`: when `c₁.steps` depends on the return value `a`, the
    continuation receives the remaining budget `M - c₁.steps` instead of a static worst-case sum. -/
private theorem hyb_bind_dyn {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRun g ideal₁ m₁ P₁) (hm₁ : m₁ ≤ M)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ →
      HybRun g1 (ideal₂ a) (M - c₁.steps) (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybRun g (ideal₁ >>= ideal₂) M Q := by
  intro h hm fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ h hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro h1 a c₁ ⟨⟨g1, hm1, hp1⟩, hoa⟩ hst1
  apply h₂ g1 a c₁ hp1 hst1 h1 hm1 (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro h2 b c₂ ⟨⟨g2, hm2, hq⟩, hob⟩ hst2
  have hstep : fuel - c₁.steps - c₂.steps = fuel - (c₁.add c₂).steps := by simp [ExecCost.add]; omega
  rw [hstep]
  have hres := hcont h2 b (c₁.add c₂) ⟨⟨g2, hm2, hq⟩, hoa.bind hob⟩ (by simp [ExecCost.add]; omega)
  refine hres.conseq fun e r blks calls hR => ?_
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hR

/-- At the head of the loop: out of fuel at `sg_fail`, or ready at `sg_try_loop`. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if fuel = 0 then s.pc = mP 157 else s.pc = mP 67 ∧ Env s seed msg t3 r0 trial rej b3 b2 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 157
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts. -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} (P0 : Pre0SpecHyb) (HS : HtSignSpecHyb) : ∀ fuel trial rej b3 b2 s, trial + fuel = 2 ^ 26 → rej ≤ 25 →
    Head s seed msg t3 r0 fuel trial rej b3 b2 →
    HybRun s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro trial rej b3 b2 s hf hj hs
    by_cases hf0 : fuel = 0
    · subst hf0
      simp only [signLoopS]
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by rintro _ _ c ⟨rfl, rfl, hc⟩ _; exact ⟨by rw [hc]; simp, hs⟩)
    have hfuel : fuel > 0 := Nat.pos_of_ne_zero hf0
    simp only [Head, if_neg hf0] at hs
    obtain ⟨hpc, h, hb⟩ := hs
    rw [signLoopS_eq_scanLoopS]
    refine hyb_bind_dyn (hyb_try_loop s hfuel hf hpc h hb) (by simp only [LOOP_STEPS]; omega) ?_
    rintro t res c1 hres _
    cases res with
    | none =>
      obtain ⟨hp157, hc1⟩ := hres
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by
        rintro _ _ c2 ⟨rfl, rfl, hc2⟩ _
        exact ⟨by rw [hc2]; simp only [ExecCost.add, LOOP_CYC]; omega, hp157⟩)
    | some quad =>
      rcases quad with ⟨trial', fuel', ans, gd⟩
      obtain ⟨htf', hflt, hp100, he', hb', ho', ⟨cr, hD'⟩, h12', h13', hw1', hw2', hc1, hcs1⟩ := hres
      have ht' : trial' < 2 ^ 26 := by omega
      have hsub_r : 26 - rej = 1 + (26 - (rej + 1)) := by omega
      have hstep_ok : ATT_S + LOOP_STEPS fuel' (rej + 1) ≤ LOOP_STEPS fuel rej - c1.steps := by
        simp only [LOOP_STEPS] at *
        rw [hsub_r, Nat.add_mul, Nat.one_mul]
        omega
      refine hsbind (m₂ := LOOP_STEPS fuel' (rej + 1))
        (att_num.1 ▸ att_num.2 ▸ att_run P0 HS t hp100 he' ht' hj ans gd cr ho' hD' h12' h13' hw1' hw2') ?_ hstep_ok
      rintro u r c2 ⟨hc2, hr⟩
      cases r with
      | inr sig =>
        exact (HybRun.ret (some sig)).conseq (Nat.zero_le _) (by
          rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
          exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                    rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
      | inl l =>
        dsimp only at hr ⊢
        by_cases hl : 3 < l
        · rw [if_pos hl] at hr ⊢
          exact (HybRun.ret none).conseq (Nat.zero_le _) (by
            rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
            exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                      rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
        rw [if_neg hl] at hr ⊢
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact (HybRun.ret none).conseq (Nat.zero_le _) (by
            rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
            exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                      rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
        rw [if_neg hR]
        refine (ih fuel' hflt (trial' + 1) (rej + 1) _ _ u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel' = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rwa [if_neg (by omega)] at hr
        · rintro v o c' ⟨h1, h2⟩ _
          refine ⟨?_, h2⟩
          simp only [ExecCost.add, LOOP_CYC, ATT_C] at h1 hc1 hc2 ⊢
          rw [hsub_r, Nat.add_mul, Nat.one_mul]
          omega

end ShrincsGolfCandidate.S2769.Machine.SgTop

end SignTopLoop_fold_sec

section SignTopInit_fold_sec

/-! # Lane S0: the start of sign, up to the loop -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t0 := symRun {} (mC 1 9) (mP 1) 60
shrincs_block t10 := symRun {} (mC 10 1) (mP 10) 60
shrincs_block t11 := symRun {} (mC 11 5) (mP 11) 60
shrincs_block tSh19 := symRun {} (rawMC 146 6) (rawMP 146) 60
shrincs_block t25 := symRun {} (mC 21 3) (mP 21) 60
shrincs_block t28 := symRun {} (mC 24 3) (mP 24) 60
shrincs_block t36 := symRun {} (mC 32 7) (mP 32) 60
shrincs_block t44 := symRun {} (mC 40 3) (mP 40) 60
shrincs_block t49 := symRun { noAlias := true } (mC 44 8) (mP 44) 60
shrincs_block t52 := symRun {} (mC 52 1) (mP 52) 60
shrincs_block t70 := symRun {} (mC 53 10) (mP 53) 60

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 135 * 2 ^ 120 := h
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

theorem VTAt.val {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1
theorem pair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨vl _ _ h.1, vl _ _ h.2⟩
theorem TA_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : TA t3 i < 2 ^ 128 := by
  have hb : ∀ x : Node, InMerkle x → x.toNat / 2 ^ mBit 3 1 < 2 ^ 128 := fun x hx => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (by decide))
  unfold TA; split
  exacts [hb _ (pair_val h).1, hb _ (pair_val h).2]

/-- Words of `wirePrfMsg prf msg`. -/
def prfMsgW (prf : BitVec 128) (msg : Message) : Nat → Word
  | 0 => 2#64
  | 1 => prf.extractLsb' 0 64
  | 2 => prf.extractLsb' 64 64
  | 3 => msg.extractLsb' 0 64
  | 4 => msg.extractLsb' 64 64
  | 5 => msg.extractLsb' 128 64
  | 6 => msg.extractLsb' 192 64
  | _ => 0#64

theorem mkQuery_prfMsgW (prf : BitVec 128) (msg : Message) : mkQuery 1 le_rfl (prfMsgW prf msg) = wirePrfMsg prf msg := by
  unfold wirePrfMsg; congr 1; funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl


theorem build_dp_cold_all : ∀ i < CODE_build_dp0_only.length, ColdPC (SG_PC_build_dp0_only + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (by decide +kernel)

/-- Division by `HMSG_T` via native `divmod_128_64` in the Hybrid VM. -/
theorem div_run_hyb (s : MachineState) (hpc : s.pc = SG_PC_divmod_128_64) {x : Nat} (hx : x < 2 ^ 128) (h0 : s.getReg .x10 = BitVec.ofNat 64 x)
    (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64)) (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    HybRun s (pure ()) 17500 (fun t _ c =>
      c.cycles ≤ 17500 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (x / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / HMSG_T / 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (x % HMSG_T) ∧
      RegsPreserved leafClob s t ∧ ∀ a, t.getMem a = s.getMem a) :=
  (hyb_divmod_128_64 s hpc _ _ HMSG_T (by decide) (by decide) h0 h1 h2).conseq le_rfl (by
    rintro t _ c ⟨hcy, hbl, hca, q0, q1, q2, p, r, m⟩ _
    have hV : (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x := by
      simp only [BitVec.toNat_ofNat]; omega
    rw [hV] at q0 q1 q2
    exact ⟨hcy, hbl, hca, p, q0.trans (BitVec.eq_of_toNat_eq (by simp)), q1, q2, r.mono (by decide), fun a => m a (by simp)⟩)

private theorem hyb_hash64_go_x12 (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12))
    (hgp : g.getReg .x3 = 0x1000#64) (ws : Nat → Word)
    (hbuf : ∀ j < 8, g.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j) :
    HybRun g (hQuery (mkQuery 1 le_rfl ws)) 66 (fun u ans c =>
      Ret g u S2769.Machine.hash64GoClob [(0x1040, 0x1060)] ∧
      u.getReg .x12 = ADDR_HOUT ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      c.cycles ≤ 65 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRun.of_nat_sim (idx := 768) (npc := NAT_PC_hash_merge_m + 48#64) (m := 6)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hbuf_n : ∀ j < 8, h_nat.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := fun j hj => by
        have hsf : SafeWord (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) := Or.inl (by
          simp only [show ADDR_HBUF = 0x1000#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
        exact ((hmem _).trans (hm0.memH _ hsf)).trans (hbuf j hj)
      have hrun := S2769.Machine.hash64Go_spec codeAt_NAT_hash_merge_m h_nat (hnpc.trans (by decide))
        ((hregs .x3 (by decide)).trans hgp) ws hbuf_n
      refine hrun.conseq le_rfl fun h_ret ans c ⟨hpc_r, _, _, _, hz12, hw0, hw1, hw2, hw3, hreg_p, hmem_p, hc⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hmem_p (fun rng hr => by rw [List.mem_singleton.1 hr]; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
          (natPostGuest_getReg_clob (by decide)).trans hz12,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw0,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw1,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw2,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw3,
          by simp [hc, ExecCost.add]; omega, by simp [hc, ExecCost.add], by simp [hc, ExecCost.add]⟩⟩

set_option maxHeartbeats 800000 in
/-- **After the top tree**: both divisions, both counting tables, setup of the salt query (Hybrid VM). -/
theorem mid_run (s : MachineState) (hpc : s.pc = mP 11) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    HybRun s (pure ()) 1960000 (fun t _ c => c.cycles ≤ 1960000 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = mP 53 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = prfMsgW prf msg j) ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division
  have s1a : ColdSteps s 5 5 (t11.res.toState s) := m_steps_cold 11 5 t11 (by decide) s hpc (by
    simp only [Result.obligsSafe, t11.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, htp]; decide)
  have s1b : ColdSteps (t11.res.toState s) 6 6 (tSh19.res.toState (t11.res.toState s)) :=
    raw_m_steps_cold 146 6 tSh19 (by decide) _ (by simp [Result.toState_pc, t11.res, E.eval]; decide) trivial
  have s1 : ColdSteps s 11 11 (tSh19.res.toState (t11.res.toState s)) := s1a.trans s1b
  have hH : s.getMem (s.getReg .x4 + 0xfffffffffffffca0#64) = BitVec.ofNat 64 HMSG_T := by
    rw [htp]; exact (hro 70 (by decide)).trans (by decide)
  have g0 : (tSh19.res.toState (t11.res.toState s)).getReg .x10 = BitVec.ofNat 64 (TA t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (tSh19.res.toState (t11.res.toState s)).getReg .x11 = BitVec.ofNat 64 (TA t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  have g2' : (tSh19.res.toState (t11.res.toState s)).getReg .x12 = BitVec.ofNat 64 HMSG_T := hH
  rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
  refine hsrun s1 (m := 17500 + (29 * 12 + (17500 + 1900000))) (hsbind (div_run_hyb (tSh19.res.toState (t11.res.toState s)) rfl (x := TA t3 0) (TA_lt hlv.pair.fit) g0 g1' g2') ?_ le_rfl) (by decide)
  rintro u1 _ cd1 ⟨hcd1c, hcd1b, hcd1ca, p1, a1, a2, a3, r1, m1⟩
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x3_1 : u1.getReg .x3 = 0x1000#64 := (r1 _ (by decide)).trans hgp
  have x4_1 : u1.getReg .x4 = 0x1000000#64 := (r1 _ (by decide)).trans htp
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 21 := p1.trans (by simp [Result.toState_getReg, tSh19.res, t11.res, RegFile.get, E.eval]; decide)
  -- its results
  have s2 : ColdSteps u1 3 3 (t25.res.toState u1) := m_steps_cold 21 3 t25 (by decide) u1 p1 (by
    simp only [Result.obligsSafe, t25.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, x3_1]; decide)
  have m2 : ∀ a, (t25.res.toState u1).getMem a = if a = u1.getReg .x3 + 920#64 then u1.getReg .x11 else if a = u1.getReg .x3 + 912#64 then u1.getReg .x10 else
      if a = u1.getReg .x3 + 896#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t25.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t25.res.toState u1).pc = mP 24 := rfl
  rw [x3_1] at m2
  generalize t25.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3a : ColdSteps u2 3 3 (t28.res.toState u2) := m_steps_cold 24 3 t28 (by decide) u2 p2 (by
    simp only [Result.obligsSafe, t28.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, r2 .x8 (by decide), x8]; decide)
  have s3b : ColdSteps (t28.res.toState u2) 6 6 (tSh19.res.toState (t28.res.toState u2)) :=
    raw_m_steps_cold 146 6 tSh19 (by decide) _ (by simp [Result.toState_pc, t28.res, E.eval]; decide) trivial
  have s3 : ColdSteps u2 9 9 (tSh19.res.toState (t28.res.toState u2)) := s3a.trans s3b
  have c0 : (tSh19.res.toState (t28.res.toState u2)).getReg .x10 = BitVec.ofNat 64 (TA t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (tSh19.res.toState (t28.res.toState u2)).getReg .x11 = BitVec.ofNat 64 (TA t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (tSh19.res.toState (t28.res.toState u2)).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
  refine hsrun (s2.trans s3) (m := 17500 + 1900000) (hsbind (div_run_hyb (tSh19.res.toState (t28.res.toState u2)) rfl (x := TA t3 1) (TA_lt hlv.pair.fit) c0 c1 c2) ?_ le_rfl) le_rfl
  rintro u3 _ cd2 ⟨hcd2c, hcd2b, hcd2ca, p3, d1, d2, d3, r3, m3⟩
  have z3 : u3.getReg .x3 = 0x1000#64 := (r3 _ (by decide)).trans ((r2 .x3 (by decide)).trans x3_1)
  have z4 : u3.getReg .x4 = 0x1000000#64 := (r3 _ (by decide)).trans ((r2 .x4 (by decide)).trans x4_1)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 32 := p3.trans (by simp [Result.toState_getReg, tSh19.res, t28.res, RegFile.get, E.eval]; decide)
  -- its results, first table
  have s4 : ColdSteps u3 7 7 (t36.res.toState u3) := m_steps_cold 32 7 t36 (by decide) u3 p3 (by
    simp only [Result.obligsSafe, t36.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, z3]; decide)
  have m4 : ∀ a, (t36.res.toState u3).getMem a = if a = u3.getReg .x3 + 936#64 then u3.getReg .x11 else if a = u3.getReg .x3 + 928#64 then u3.getReg .x10 else
      if a = u3.getReg .x3 + 904#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z3] at m4
  have e4 : (t36.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have e43 : (t36.res.toState u3).getReg .x3 = 0x1000#64 := z3
  have e44 : (t36.res.toState u3).getReg .x4 = 0x1000000#64 := z4
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t36.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t36.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1, a5⟩ := buildDp_spec11_psteps codeAt_SG_build_dp0_only build_dp_cold_all (t36.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl
  replace p5 : u5.pc = mP 40 := p5.trans (by simp [Result.toState_getReg, t36.res, RegFile.get, E.eval]; decide)
  generalize t36.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : ColdSteps u5 3 3 (t44.res.toState u5) := m_steps_cold 40 3 t44 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  have e63 : (t44.res.toState u5).getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans e43
  have e64 : (t44.res.toState u5).getReg .x4 = 0x1000000#64 := (r5 .x4 (by decide)).trans e44
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec_psteps codeAt_SG_build_dp0_only build_dp_cold_all (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl a5 rfl
  replace p7 : u7.pc = mP 44 := p7.trans (by simp [Result.toState_getReg, t44.res, RegFile.get, E.eval]; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  have e73 : u7.getReg .x3 = 0x1000#64 := (r7 .x3 (by decide)).trans e63
  have e74 : u7.getReg .x4 = 0x1000000#64 := (r7 .x4 (by decide)).trans e64
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have hMS : RO_MS = 0xffe7f0 := rfl
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun k hk => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 k hk),
       fun k hk => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 k hk),
       fun k hk => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 k hk),
       fun k hk => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid k hk)⟩⟩
    · have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 399 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dpInMem_mono dp1' (by decide)]
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query setup (`44..51` + `copy_msg` + `52`)
  have s8 : ColdSteps u7 8 8 (t49.res.toState u7) := m_steps_na_cold 44 8 t49 (by decide) u7 p7 (by
    simp only [Result.obligsSafe, t49.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, e73]; decide)
  set u8 := t49.res.toState u7 with hu8
  have p8 : u8.pc = mP 164 := rfl
  have x1_8 : u8.getReg .x1 = mP 52 := rfl
  have r8 : RegsPreserved [.x1, .x5, .x6, .x7] u7 u8 := SymState.regsPreserved rfl u7 _
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 u8 := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t49.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, e73] at h0
  have u8_0 : u8.getMem 0x1000#64 = 2#64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]
  have u8_8 : u8.getMem 0x1008#64 = prf.extractLsb' 0 64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]; exact pr7.1
  have u8_16 : u8.getMem 0x1010#64 = prf.extractLsb' 64 64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]; exact pr7.2
  have u8_56 : u8.getMem 0x1038#64 = 0#64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]
  have ms8 : MsgInMem u8 msg := fun i hi => (m8 _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (fx7.ms i hi)
  obtain ⟨u9, s9, p9, hm9, r9, m9⟩ := copy_msg_run_cold u8 p8 ((r8 .x3 (by decide)).trans e73) msg ms8
  have p9' : u9.pc = mP 52 := p9.trans (by rw [x1_8]; decide)
  have s10 : ColdSteps u9 1 1 (t52.res.toState u9) := m_steps_cold 52 1 t52 (by decide) u9 p9' trivial
  set u10 := t52.res.toState u9 with hu10
  have r10 : RegsPreserved [.x1] u9 u10 := SymState.regsPreserved rfl u9 _
  have m10 : ∀ a, u10.getMem a = u9.getMem a := fun _ => rfl
  have mAll : MemEqOutside [(0x1000, 0x1040)] u7 u10 := fun a ha => by
    rw [m10, m9 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega), m8 a ha]
  have sTail : ColdSteps u3 (7 + k5 + 3 + k7 + 8 + 9 + 1) (7 + y5 + 3 + y7 + 8 + 9 + 1) u10 :=
    (((((s4.trans g5).trans s6).trans g7).trans s8).trans s9).trans s10
  refine hsdone sTail (fun ct _ hctc hctb hctca c2' _ hc2c hc2b hc2ca c1' _ hc1c hc1b hc1ca => ?_) (by omega)
  refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
    rfl, rfl, (r10 .x2 (by decide)).trans ((r9 .x2 (by decide)).trans ((r8 .x2 (by decide)).trans e7)),
    (r10 .x3 (by decide)).trans ((r9 .x3 (by decide)).trans ((r8 .x3 (by decide)).trans e73)),
    (r10 .x4 (by decide)).trans ((r9 .x4 (by decide)).trans ((r8 .x4 (by decide)).trans e74)),
    ?_, fx7.frame fun a ha => mAll a ?_, fun a h1 h2 => (mAll a ?_).trans (o7 a (by omega))⟩
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [m10, m9 _ (by decide)]; exact u8_0
    · rw [m10, m9 _ (by decide)]; exact u8_8
    · rw [m10, m9 _ (by decide)]; exact u8_16
    · rw [m10]; exact hm9 0 (by decide)
    · rw [m10]; exact hm9 1 (by decide)
    · rw [m10]; exact hm9 2 (by decide)
    · rw [m10]; exact hm9 3 (by decide)
    · rw [m10, m9 _ (by decide)]; exact u8_56
  · unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-- **Salt**: from the `hash64_go` call to the first digest (Hybrid VM). -/
theorem salt0_run (s : MachineState) (hpc : s.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12)) (hx1 : s.getReg .x1 = mP 53)
    {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top}
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (hw : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = prfMsgW prf msg j)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    HybRun s (hQuery (wirePrfMsg prf msg)) 1000 (fun t a c => c.cycles ≤ 1000 ∧ Head t seed msg t3 (rOfAnsM a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hgo := hyb_hash64_go_x12 s hpc h3 (prfMsgW prf msg) hw
  rw [mkQuery_prfMsgW] at hgo
  rw [show hQuery (wirePrfMsg prf msg) = (hQuery (wirePrfMsg prf msg) >>= fun a => pure a) from by simp]
  refine hsbind hgo (m₂ := 900) ?_ (by decide)
  rintro z ans c1 ⟨⟨hzp, hzr, hwo⟩, z12, hw0, hw1, _, _, hc1c, hc1b, _⟩
  rw [hx1] at hzp
  replace hzp : z.pc = mP 53 := hzp.trans (by decide)
  have z2 : z.getReg .x2 = BitVec.ofNat 64 RO_R0 := (hzr .x2 (by decide)).trans h2
  have z3 : z.getReg .x3 = 0x1000#64 := (hzr .x3 (by decide)).trans h3
  have z4 : z.getReg .x4 = 0x1000000#64 := (hzr .x4 (by decide)).trans h4
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : ColdSteps z 10 10 (t70.res.toState z) := m_steps_cold 53 10 t70 (by decide) z hzp (by
    simp only [Result.obligsSafe, t70.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get, z12]; decide)
  have e0 : (rOfAnsM ans).toNat = ans.toNat % 2 ^ SALT_BITS := by simp [rOfAnsM, SALT_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAnsM ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; simp only [SALT_BITS] at *; omega
  have g9 : (t70.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAnsM ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< SALT_SH) >>> SALT_SH = _
    rw [z12, hw1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; simp only [SALT_BITS, SALT_SH] at *; omega
  have g21 : (t70.res.toState z).getReg .x21 = 0x1380#64 := by
    show z.getReg .x12 + 832#64 = _
    rw [z12]; rfl
  have g22 : (t70.res.toState z).getReg .x22 = z.getMem 4992#64 := by
    show z.getMem (z.getReg .x12 + 832#64) = _
    rw [z12]; rfl
  have g23 : (t70.res.toState z).getReg .x23 = z.getMem 5000#64 := by
    show z.getMem (z.getReg .x12 + 840#64) = _
    rw [z12]; rfl
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x1, Reg.x5, Reg.x6] → t.getReg r = (t70.res.toState z).getReg r) → Regs t t3 (rOfAnsM ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans z3, (ht _ (by decide)).trans z4, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans g21,
      ((ht _ (by decide)).trans g22).trans fz.top.1, ((ht _ (by decide)).trans g23).trans fz.top.2.1⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run_cold (t70.res.toState z) rfl z3 msg fz.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine hsdone (s1.trans s2) (fun c2 _ hc2c _ _ => ⟨?_, ?_⟩) (by decide)
  · unfold ORACLE_QUERY_RISCV_CYCLES at hc1c; simp only [ExecCost.add]; omega
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

end ShrincsGolfCandidate.S2769.Machine.SgTop

end SignTopInit_fold_sec

section SignTop_fold_sec

/-! # The whole run of sign, from the statements of its routines (`IfaceSign.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.PackP ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The first state -/

/-- The first `n` words of a byte list. One pass, for the kernel. -/
def wordsOf : Nat → List Byte → List Word
  | 0, _ => []
  | n + 1, l => bytesToWordLE (l.take 8) :: wordsOf n (l.drop 8)
theorem wordsOf_get : ∀ (n i : Nat) (l : List Byte), i < n → (wordsOf n l).getD i 0 = bytesToWordLE ((l.drop (8 * i)).take 8)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, l, _ => by simp [wordsOf]
  | n + 1, i + 1, l, h => by
    rw [wordsOf, List.getD_cons_succ, wordsOf_get n i _ (by omega), List.drop_drop, show 8 + 8 * i = 8 * (i + 1) by ring]

theorem ms_len : msBytes.length = 4480 := by decide +kernel
theorem ms_words : wordsOf 560 msBytes = msWords := by decide +kernel

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 SG_DB) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffd60#64 ∧ s.getReg .x8 = 0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧ SgGen.LebAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt SG_DB sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  have hleb : SgGen.LebAt (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)) :=
    ((SgGen.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk)
      (by rw [RodInit.len_bytes sk]; decide)).writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg)
      (by rw [RodInit.len_bytes msg]; decide) |>.setReg .x2 _
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    by rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), h2, getReg_writeBytesAsWords, h1, getReg_writeBytesAsWords, hd, RodInit.dataSt, getReg_writeBytesAsWords]; rfl,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    hleb,
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero SG_DB 657 _ _ SgGen.data_length (by decide) h')⟩

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 157 2) (mP 157) 60
shrincs_block tEx := symRun {} (rawMC 135 1) (rawMP 135) 60
shrincs_block t198 := symRun {} (mC 160 1) (mP 160) 60
shrincs_block t199 := symRun {} (mC 161 2) (mP 161) 60

/-- The program stands at its last `ecall` (cold PC `rawMP 136`). -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ ColdPC t.pc ∧ t.getReg .x5 = 1#64 ∧
  t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit (cold steps). -/
theorem end_run (PK : PackSpecCold) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 157
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ ColdSteps s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : ColdSteps s 2 2 (t195.res.toState s) := m_steps_cold 157 2 t195 (by decide) s h trivial
    have s2 : ColdSteps (t195.res.toState s) 1 1 (tEx.res.toState (t195.res.toState s)) :=
      raw_m_steps_cold 135 1 tEx (by decide) _ (by simp [Result.toState_pc, t195.res, E.eval]; decide) trivial
    have hpc_ec : (tEx.res.toState (t195.res.toState s)).pc = rawMP 136 := by
      simp [Result.toState_pc, tEx.res, E.eval]; decide
    refine ⟨3, 3, _, by decide, s1.trans s2, by decide, ?_, hpc_ec ▸ sg_start_cold (sgMainIdx 136) (by decide) (by decide), rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start (sgMainIdx 136) 0x00000073#32 rfl _ hpc_ec, decode_ecall]
  | some sig =>
    obtain ⟨p, h2, h3, h4, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : ColdSteps s 1 1 (t198.res.toState s) := m_steps_cold 160 1 t198 (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe4f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    have hMS : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xdd3000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PK (t198.res.toState s) ps nds gd rfl h3 h4 he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 161 := p2.trans (by simp [Result.toState_getReg, t198.res, RegFile.get, E.eval]; decide)
    have s3 : ColdSteps u 2 2 (t199.res.toState u) := m_steps_cold 161 2 t199 (by decide) u p2' trivial
    have hpc_ec : (t199.res.toState u).pc = rawMP 136 := by
      simp [Result.toState_pc, t199.res, E.eval]; decide
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, hpc_ec ▸ sg_start_cold (sgMainIdx 136) (by decide) (by decide), rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start (sgMainIdx 136) 0x00000073#32 rfl _ hpc_ec, decode_ecall]
    · cases h; exact hb

/-! ### The whole run (Hybrid VM) -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 300 + T + 1960000 + 1000 + L + 2400100
abbrev MAIN_CYC (T L : Nat) : Nat := 300 + T + 1960000 + 1000 + L + 2400100

set_option maxHeartbeats 800000 in
/-- The run from a state like the first one, with the loop as a hypothesis (Hybrid VM). -/
theorem body_run (HT : HtTree3Hyb) (PK : PackSpecCold) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → MRVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → HybRun x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1004#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    HybRun s (htTreeS searchP seed 3 0 none [] >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.nds, p⟩ (rOfAnsM a))
      (MAIN_STEPS (TreeT.trStepsHyb 3 + msCyc 3 + trBl 3) L)
      (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (TreeT.trCycHyb 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : ColdSteps s 9 9 (t0.res.toState s) := m_steps_cold 1 9 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have q3 : (t0.res.toState s).getReg .x3 = 0x1000#64 := h3
  have q4 : (t0.res.toState s).getReg .x4 = 0x1000000#64 := h4
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have hT := HT (t0.res.toState s) seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl q3 rfl (by decide) (Or.inl rfl)
    (hro.meta (by decide)) (by decide) (by rw [q2]; decide) (by decide) (htb 3 (by decide)) (by decide) (by rw [q2]; decide) (by decide) hsd (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
    (fun _ => by simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; decide)
    (by unfold StackMS MEMORY_BYTES; rw [q2]; decide) rfl rfl rfl rfl rfl (by change s.getReg .x4 + 0xfffffffffffffbf0#64 = _; rw [h4]; decide) rfl
  generalize TreeT.trStepsHyb 3 + msCyc 3 = S3 at *
  generalize TreeT.trCycHyb 3 + msCyc 3 = C3 at *
  generalize trBl 3 = B3 at *
  generalize t0.res.toState s = v at *
  refine hsrun (m := S3 + B3 + (30 + 1960000 + 1000 + L + 2400100)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine hsbind hT (m₂ := 30 + 1960000 + 1000 + L + 2400100) ?_ (by omega)
  rintro u ⟨nds, mids, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, -, htop⟩
  dsimp only at htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3', h4'⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3'
  have s0 : ColdSteps u 1 1 (t10.res.toState u) := m_steps_cold 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 157 else mP 11 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK _ none p0
    refine hsdone (s0.trans s3) (fun cend _ hcendc _ _ c0 _ hc0c _ _ => ⟨hD, ?_⟩) (by omega)
    simp only [ExecCost.add, MAIN_CYC]; omega
  | some p =>
  dsimp only at htop ⊢
  obtain ⟨x10, hpair⟩ := htop
  rw [x10] at p0
  replace p0 : (t10.res.toState u).pc = mP 11 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  have x3 : (t10.res.toState u).getReg .x3 = u.getReg .x3 := rfl
  have x4 : (t10.res.toState u).getReg .x4 = u.getReg .x4 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨nds, p⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  have hMid := mid_run u' p0 (x3.trans ((r1 _ (by decide)).trans q3)) (x4.trans ((r1 _ (by decide)).trans q4)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv
    ⟨fun k hk => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 k hk),
     fun k hk => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 k hk),
     fun k hk => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 k hk),
     fun k hk => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid k hk)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  rw [show (hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨nds, p⟩ (rOfAnsM a)) =
      (pure () >>= fun _ => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨nds, p⟩ (rOfAnsM a)) from by simp]
  refine hsrun (m := 1960000 + (1000 + (L + 2400100))) s0 ?_ (by omega)
  refine hsbind hMid (m₂ := 1000 + (L + 2400100)) ?_ le_rfl
  rintro w _ cm ⟨hcmc, _, _, p2, wx1, w2, w3, w4, hq, fx, mz⟩
  refine hsbind (salt0_run w p2 wx1 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) w3 w4 hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 2400100) ?_ le_rfl
  rintro x ans c2 ⟨hc2, hH⟩
  rw [show f ⟨nds, p⟩ (rOfAnsM ans) = (f ⟨nds, p⟩ (rOfAnsM ans) >>= fun o => pure o) from by simp]
  refine hsbind (hloop _ _ x hH) (m₂ := 2400100) ?_ le_rfl
  rintro y o c3 ⟨hc3, ho⟩
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK y o ho
  refine hsdone s3 (fun cend _ hcendc _ _ cs0 _ hcs0c _ _ c0 _ hc0c _ _ => ⟨hD, ?_⟩) (by omega)
  simp only [ExecCost.add, MAIN_CYC] at hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Pre0P
open ShrincsGolfCandidate.S2769.Machine.HtS ShrincsGolfCandidate.S2769.Machine.PackP
open ShrincsGolfCandidate.S2769.Machine.SgVm

private theorem readBuffer_of_safe_eq {g h : MachineState}
    (hm : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a)
    (addr n : Nat) (hhi : addr + n + 8 ≤ VM_LO) :
    readBuffer h addr n = readBuffer g addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  unfold MachineState.getByte
  have hsf : SafeWord (alignToDword (BitVec.ofNat 64 (addr + i))) := Or.inl (by
    unfold alignToDword
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]
    have hle : (addr + i) &&& (~~~7#64 : Word).toNat ≤ addr + i := Nat.and_le_left
    omega)
  rw [hm _ hsf]

set_option maxRecDepth 16000 in
private theorem emu_sign_step_lim :
    3_500_000 + (600000 + SgTop.MAIN_STEPS (TreeT.trStepsHyb 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0)) + 25 ≤ CYCLE_LIMIT := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem emu_sign_cyc_lim :
    3_500_000 + (600000 + SgTop.MAIN_CYC (130 * trBl 3 + (TreeT.trCycHyb 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0)) + 24 + 1 < CYCLE_LIMIT := by
  decide +kernel

/-- **The Hybrid-VM sign program (`emuSignImage`)**, for every hash. -/
theorem emu_sign_sim (HT : HtTree3Hyb) (P0 : Pre0SpecHyb) (HS : HtSignSpecHyb) (PK : PackSpecCold)
    (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg)) (signIdealS searchP (againU fullUP) sk msg) := by
  have hnat : natSgInit sk msg = initialState submission69 .sign (sk, msg) := by
    simp only [natSgInit, initialState, submission69, images69, inputBuffers, layout69, List.foldl]
  obtain ⟨hpc, h2, h8, hsd, hpr, hms, hleb, hz⟩ := SgTop.sign_init sk msg
  rw [← hnat] at hpc h2 h8 hsd hpr hms hleb hz
  obtain ⟨u, k, cyc, hk, hc, hboot, up, u2, u3, u4, ums, ur0, ur1, ur14, umt, uro, umem⟩ :=
    SignBoot.run_cold _ hpc h2 h8 hleb (fun a ha hb => hz a (by omega) (by change a.toNat < 0xfffd60; omega))
  have hseed : SkSeedInMem u (skSeedOf sk) :=
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩
  have hprf : SkPrfInMem u (skPrfOf sk) :=
    ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
  have hmsg : MsgInMem u msg := fun i hi =>
    (umem (BitVec.ofNat 64 (48 + 8 * i)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; change _ < 0xffe4f0; omega)).trans (hms i hi)
  have utab : MsTabs u := by
    intro j hj i hi
    rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = 0xffe7f0 + 8 * (80 * j + i) by
      change 0xffe7f0 + 640 * j + 8 * i = _; omega]
    exact ums _ (by omega)
  have umid : CodeW.Dig.M.MidTabAt u :=
    CodeW.Dig.M.MidTabAt.of_words
      (fun i hi => (ur0 i hi).trans (r0_words i hi))
      (fun i hi => (ur1 i hi).trans (r1_words i hi))
      (fun i hi => (ur14 i hi).trans (r14_words i hi))
      (fun i hi => (umt i hi).trans (mt_words i hi))
  have hzero : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' =>
    (umem a h').trans (hz a h (by change a.toNat < 0xffe4f0 at h'; change a.toNat < 0xfffd60; omega))
  have hbody := SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run P0 HS M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h)
    up u2 u3 u4 hseed hprf hmsg uro utab umid hzero
  have hfull : HybRun (natSgInit sk msg) (signIdealS searchP (againU fullUP) sk msg)
      (600000 + SgTop.MAIN_STEPS (TreeT.trStepsHyb 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0))
      (fun t o c => SgTop.Done t o ∧ c.cycles ≤ 600000 +
        SgTop.MAIN_CYC (130 * trBl 3 + (TreeT.trCycHyb 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0)) :=
    hsrun hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _ c0 _ hc0c _ _
      exact ⟨hd, by clear * - hk hc0c hcost; simp only [ExecCost.add]; omega⟩))
      (Nat.add_le_add_right (by omega) _)
  refine hfull.halt_from_init emu_sign_step_lim ?_
  rintro t o c ⟨⟨hf, hcold, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, hcold, h5, fun h_ec k_boot ke hk_boot hke hmem_ec _ _ => ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · intro sig hsig
    rw [readBuffer_of_safe_eq hmem_ec 80 S_BYTES (by unfold S_BYTES VM_LO; decide)]
    exact ho sig hsig
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hk_boot hc') hke) 1) emu_sign_cyc_lim

end ShrincsGolfCandidate.S2769.Machine

end SignTop_fold_sec
