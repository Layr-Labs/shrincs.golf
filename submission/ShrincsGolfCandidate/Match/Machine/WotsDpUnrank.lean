-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Prove both half calls, register preservation and unchanged public step and cycle bounds. Import the two machine proofs independently. Compose the mirror decoder with the original split and division proofs. Both bounds follow from the sum of emitted digits.
import ShrincsGolfCandidate.Match.Machine.WotsDpHalf
import ShrincsGolfCandidate.Match.Machine.WotsDpWord
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import Mathlib.Data.List.GetD


namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000

theorem split_math {l rk : Nat} (hl : l < 4) (hrk : rk < N_HTX l) :
    let x := find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk
    let R := cntW (htW l) (htRight l) (htV l - x.1)
    rk < 2 ^ 128 ∧ rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (11 - htCut l) (htRight l) (htV l) (0 + j) ∧ x.1 ≤ htV l ∧ x.2 ≤ rk ∧ 0 < R ∧
      x.2 / R < count (htW l) (11 - htCut l) 11 x.1 ∧ x.2 % R < R ∧
      unrankWots l rk = digits (htW l) (11 - htCut l) 11 x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R) := by
  intro x R
  have hL : htLeft l = 11 := by interval_cases l <;> rfl
  have hcut : 11 - (11 - htCut l) = htCut l := by interval_cases l <;> decide
  have hN : N_HTX l < 2 ^ 128 := by interval_cases l <;> decide
  have hs : rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (11 - htCut l) (htRight l) (htV l) (0 + j) := by
    rw [Bud.N_HTX_eq hl, Bud.splitTotal, hL] at hrk
    simpa only [Nat.zero_add, sc, count, hcut, Nat.sub_self, cntCut] using hrk
  obtain ⟨-, h2, h3, h4⟩ := find_spec _ _ _ _ hs
  change x.1 < _ at h2
  simp only [sc, count, Nat.sub_self, cntCut] at h3
  change x.2 < count (htW l) (11 - htCut l) 11 x.1 * R at h3
  change rk = _ + x.2 at h4
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h3; simp at h3
  refine ⟨by omega, hs, by omega, by omega, hR, (Nat.div_lt_iff_lt_mul hR).2 h3, Nat.mod_lt _ hR, ?_⟩
  have hx : splitCut l (htV l) 0 rk = x := by
    rw [Bud.splitCut_eq, hL]
    have e : sc (htW l) (11 - htCut l) (htRight l) (htV l) =
        fun d => cntCut (htW l) (htCut l) 11 d * cntW (htW l) (htRight l) (htV l - d) := by
      funext d; simp only [sc, count, hcut, Nat.sub_self, cntCut]
    rw [← e]; exact find_succ _ _ _ _ hs
  simp only [unrankWots, hx]
  rw [hL, digits, hcut]

theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]

def midClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]

theorem unrank_run_core {image : Image} {b divOff : Word} {callDiv callL callR : BitVec 32} {divJ leftJ rightJ : BitVec 21} {vf : Bool} {halfOff : Word}
    (hdiv : CodeAt image (b + divOff) CODE_divmod_128_64)
    (hc : CodeAt image (b + WOTS_unrank_wots) (((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv))
    (hh : CodeAt image (b + halfOff) (halfProgram vf))
    (ldec : decodeInstruction callL = some (.base (.JAL .x1 leftJ)))
    (rdec : decodeInstruction callR = some (.base (.JAL .x1 rightJ)))
    (loff : WOTS_unrank_wots + BitVec.ofNat 64 (4 * 40) + signExtend21 leftJ = halfOff)
    (roff : WOTS_unrank_wots + BitVec.ofNat 64 (4 * 45) + signExtend21 rightJ = halfOff)
    (hdec : decodeInstruction callDiv = some (.base (.JAL .x1 divJ)))
    (hoff : WOTS_unrank_wots + BitVec.ofNat 64 (4 * 34) + signExtend21 divJ = divOff)
    (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : Survive.WotsMetaAt s m ⟨l,hl⟩) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hlo : (s.getReg .x2).toNat ≤ Survive.RO_FOLD_ODD)
    (hdp : Table s (Survive.wotsLeftBase ⟨l,hl⟩) (htW l) (11 - htCut l) 11 (htV l))
    (hdr : Table s (Survive.wotsRightBase ⟨l,hl⟩) (htW l) (htRight l) (htRight l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 708 + 37 * htL l + 27 * htV l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have F : htW l ≤ 54 ∧ htV l ≤ 443 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ Fits (Survive.wotsLeftBase ⟨l,hl⟩) 11 ∧
      Fits (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) := by
    unfold Fits; interval_cases l <;> norm_num [Survive.wotsLeftBase, Survive.wotsRightBase, htW, htL, htRight, htV, Survive.RO_DP_54_CUT1, Survive.RO_DP_43, Survive.RO_DP_43_CUT2, Survive.RO_DP_54, Survive.RO_FOLD_ODD, MEMORY_BYTES]
  obtain ⟨fw, fV, fg, fg', fL, fl, fr⟩ := F
  have FL := fl
  have FR := fr
  unfold Fits Survive.RO_FOLD_ODD MEMORY_BYTES at FL FR
  obtain ⟨f8, flo, fb⟩ := FL
  obtain ⟨r8', rlo, rb⟩ := FR
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  have hc0 : CodeAt image (b + WOTS_unrank_wots) ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 0x06053403#32) := by
    have heq : ((((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv).set 6 0x06053403#32) =
        (((Survive.unrankCore.set 40 callL).set 45 callR).set 34 callDiv) := by
      apply List.ext_getElem
      · simp [List.length_set]
      · intro k hk1 _
        by_cases hk : k = 6
        · subst hk; simp [List.getElem_set_self, List.getElem_set_ne]; rfl
        · simp [List.getElem_set_ne (Ne.symm hk)]
    rwa [heq]
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc0 s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {tbl plain n : Nat} (hn : n ≤ 11) (fit : Fits tbl n) (h : Table s tbl (htW l) plain n (htV l)) :
      Table t0 tbl (htW l) plain n (htV l) := by
    intro k hk x hx
    have hsk := start_bound fw plain (show k ≤ 11 by omega)
    unfold Fits MEMORY_BYTES at fit
    have hpi := (page_bounds tbl k).1
    have hpl : Survive.RO_FOLD_ODD ≤ page tbl k := by
      unfold page Survive.dpPage
      split
      · decide
      · exact fit.2.1
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold ent; omega)]
      simp only; unfold ent; omega)]
    exact h k hk x hx
  have d0 := keep (by decide) fl hdp
  have dr := keep fg' fr hdr
  have mkeep (i : Nat) (hi : i < 128) :
      t0.getMem (m + BitVec.ofNat 64 i) = s.getMem (m + BitVec.ofNat 64 i) := by
    apply m0
    intro q hq
    rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at hmhi
    simp only; omega
  have hmt : Survive.WotsMetaAt t0 m ⟨l,hl⟩ :=
    ⟨(mkeep 24 (by decide)).trans hm.length, (mkeep 40 (by decide)).trans hm.sum,
     (mkeep 96 (by decide)).trans hm.leftBase, (mkeep 120 (by decide)).trans hm.rightLast⟩
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc0 t0 rfl p0 hmt hm8 hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hc0 fw fg fg' fV fl fr (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  simp only [count, Nat.sub_self, cntCut] at c15
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc0 t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := callDiv) (by rw [List.getElem?_set_self (by rw [List.length_set,List.length_set]; decide)]) hdec t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hdiv t4
    (p4.trans (addr_eq _ _ _ _ divOff hoff)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 fw (by omega) _ _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc0 t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := callL) (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_self (by decide)]) ldec t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide (Survive.wotsLeftBase ⟨l,hl⟩) (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30]
    rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (htW l-1) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31]
  have shapeL : Shape (htW l) (11-htCut l) (Survive.wotsLeftBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (11-htCut j.val) (Survive.wotsLeftBase j) from this ⟨l,hl⟩
    intro j
    unfold Shape; fin_cases j <;> decide
  have shapeR : Shape (htW l) (htRight l) (Survive.wotsRightBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (htRight j.val) (Survive.wotsRightBase j) from this ⟨l,hl⟩
    intro j
    unfold Shape; fin_cases j <;> decide
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11-htCut l)
      (Survive.wotsLeftBase ⟨l,hl⟩) 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run (n := 11) hh fw shapeL (by decide) fV f8 fb (Nat.le_trans (by decide) flo) 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (by rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc WOTS_unrank_wots, loff])) (by omega) (by omega)
    (by omega) mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
    b16' (page_high _ (by decide)) b30' b31'
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, r9, m9⟩ := uwH_run hc0 t8 p8
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 45 (w := callR) (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by rw [List.length_set]; decide)]) rdec t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have nr : Survive.wotsRightBase ⟨l,hl⟩ ≠ Survive.RO_DP_43_CUT2 := by
    suffices ∀ j : Fin 4, Survive.wotsRightBase j ≠ Survive.RO_DP_43_CUT2 from this ⟨l, hl⟩
    intro j
    fin_cases j <;> decide
  have o30' : t10.getReg .x30 =
      BitVec.ofNat 64 (slide (Survive.wotsRightBase ⟨l,hl⟩) (htRight l-1)) := by
    rw [r10 .x30 (by decide), r9 .x30 (by decide), o30]
    simp [slide, Survive.dpSlide, nr]
  have o31' : t10.getReg .x31 = BitVec.ofNat 64 (htW l-1) := by
    rw [r10 .x31 (by decide), r9 .x31 (by decide), r8 .x31 (by decide), b31']
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (htRight l)
      (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) 0) := by
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := half_run hh fw shapeR fg' fV r8' rb (Nat.le_trans (by decide) rlo) (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (by rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc WOTS_unrank_wots, roff])) (by omega) fg' le_rfl (by omega)
    (fun k hk y hy => by
      have hsk := start_bound fw (htRight l) (show k ≤ 11 by omega)
      rw [M10 _ (by rw [page_plain nr, bv_ofNat_toNat_of_lt (by unfold ent; omega)]; unfold ent; omega)]
      exact dr k hk y hy) (by rw [count, Nat.sub_self, cntCut, hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' (page_plain nr _) o30' o31'
  simp only [digits, Nat.sub_self, unrankCut] at dg11
  rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc0 t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits (htW l) (11 - htCut l) 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        show 0x1260 + 8 * (11 + j) = 0x1260 + 8 * 11 + 8 * j by omega]
      exact dg11 j (by omega)

theorem unrank_run {image : Image} {b : Word} (hW : Survive.WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : Survive.WotsMetaAt s m ⟨l,hl⟩) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hlo : (s.getReg .x2).toNat ≤ Survive.RO_FOLD_ODD)
    (hdp : Table s (Survive.wotsLeftBase ⟨l,hl⟩) (htW l) (11 - htCut l) 11 (htV l))
    (hdr : Table s (Survive.wotsRightBase ⟨l,hl⟩) (htW l) (htRight l) (htRight l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 708 + 37 * htL l + 27 * htV l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) :=
  unrank_run_core (vf := false) (callL := 0xeb9ff0ef#32) (callR := 0xea5ff0ef#32) (halfOff := 0x384#64) (divOff := 0#64) (callDiv := 0xb4dff0ef#32)
    (by simpa [BitVec.add_zero] using hW.divmod_128_64)
    (by rw [show ((Survive.unrankCore.set 40 0xeb9ff0ef#32).set 45 0xea5ff0ef#32).set 34 0xb4dff0ef#32 = Survive.unrankCore by decide]; exact hW.unrank_wots)
    hW.unrank_half rfl rfl (by decide) (by decide) rfl (by decide)
    s hpc l rk m hl hrk hm hm8 hmlo hmhi hlo hdp hdr hsp ha0 ha1 ha2


shrincs_block vfJ45Blk := symRun {} [0x11d0106f#32] 0x1568#64 4
shrincs_block vfT0Blk := symRun {} (Survive.vfCoreTail.take 2) 0x2e84#64 6
shrincs_block vfTRetBlk := symRun {} [0xec8fe06f#32] 0x2ea4#64 4

theorem unrank_run_vf {image : Image}
    (hW : Survive.WotsAtVf image (Survive.VF_PC_divmod_128_64 - 60#64))
    (s : MachineState) (hpc : s.pc = 0x14b4#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : Survive.WotsMetaAt s m ⟨l,hl⟩) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hlo : (s.getReg .x2).toNat ≤ Survive.RO_FOLD_ODD)
    (hdp : Table s (Survive.wotsLeftBase ⟨l,hl⟩) (htW l) (11 - htCut l) 11 (htV l))
    (hdr : Table s (Survive.wotsRightBase ⟨l,hl⟩) (htW l) (htRight l) (htRight l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10808 ∧ cyc ≤ 716 + 37 * htL l + 27 * htV l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hdiv : CodeAt image 0x10c4#64 CODE_divmod_128_64 := by
    simpa only [show (Survive.VF_PC_divmod_128_64 - 60#64) + 60#64 = 0x10c4#64 from by decide] using hW.divmod_128_64
  have hc : CodeAt image 0x14b4#64 Survive.unrankCoreVf := by
    simpa only [show (Survive.VF_PC_divmod_128_64 - 60#64) + WOTS_unrank_wots = 0x14b4#64 from by decide] using hW.unrank_wots
  have hh : CodeAt image 0x1418#64 (halfProgram true) := by
    simpa only [halfProgram, ite_true, show (Survive.VF_PC_divmod_128_64 - 60#64) + 0x390#64 = 0x1418#64 from by decide] using hW.unrank_half
  have hhead := hW.core_head
  have htail := hW.core_tail
  have F : htW l ≤ 54 ∧ htV l ≤ 443 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ Fits (Survive.wotsLeftBase ⟨l,hl⟩) 11 ∧
      Fits (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) := by
    unfold Fits; interval_cases l <;> norm_num [Survive.wotsLeftBase, Survive.wotsRightBase, htW, htL, htRight, htV, Survive.RO_DP_54_CUT1, Survive.RO_DP_43, Survive.RO_DP_43_CUT2, Survive.RO_DP_54, Survive.RO_FOLD_ODD, MEMORY_BYTES]
  obtain ⟨fw, fV, fg, fg', fL, fl, fr⟩ := F
  have FL := fl; have FR := fr
  unfold Fits Survive.RO_FOLD_ODD MEMORY_BYTES at FL FR
  obtain ⟨f8, flo, fb⟩ := FL
  obtain ⟨r8', rlo, rb⟩ := FR
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp; obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {tbl plain n : Nat} (hn : n ≤ 11) (fit : Fits tbl n) (h : Table s tbl (htW l) plain n (htV l)) :
      Table t0 tbl (htW l) plain n (htV l) := by
    intro k hk x hx
    have hsk := start_bound fw plain (show k ≤ 11 by omega)
    unfold Fits MEMORY_BYTES at fit
    have hpi := (page_bounds tbl k).1
    have hpl : Survive.RO_FOLD_ODD ≤ page tbl k := by
      unfold page Survive.dpPage
      split
      · decide
      · exact fit.2.1
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold ent; omega)]; simp only; unfold ent; omega)]
    exact h k hk x hx
  have d0 := keep (by decide) fl hdp
  have dr := keep fg' fr hdr
  have mkeep (i : Nat) (hi : i < 128) : t0.getMem (m + BitVec.ofNat 64 i) = s.getMem (m + BitVec.ofNat 64 i) := by
    apply m0; intro q hq; rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega
  have hmt : Survive.WotsMetaAt t0 m ⟨l,hl⟩ :=
    ⟨(mkeep 24 (by decide)).trans hm.length, (mkeep 40 (by decide)).trans hm.sum,
     (mkeep 96 (by decide)).trans hm.leftBase, (mkeep 120 (by decide)).trans hm.rightLast⟩
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ :=
    uwQ_run_vf hc t0 rfl rfl hhead p0 hmt hm8 hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hc fw fg fg' fV fl fr (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega)
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  simp only [count, Nat.sub_self, cntCut] at c15
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0xb89ff0ef#32) (by decide) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hdiv t4
    (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 fw (by omega) _ _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0xec5ff0ef#32) (by decide) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide (Survive.wotsLeftBase ⟨l,hl⟩) (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide), r3 .x30 (by decide), r2 .x30 (by decide), b30]; rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (htW l-1) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide), r3 .x31 (by decide), r2 .x31 (by decide), b31]
  have shapeL : Shape (htW l) (11-htCut l) (Survive.wotsLeftBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (11-htCut j.val) (Survive.wotsLeftBase j) from this ⟨l,hl⟩
    intro j; unfold Shape; fin_cases j <;> decide
  have shapeR : Shape (htW l) (htRight l) (Survive.wotsRightBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (htRight j.val) (Survive.wotsRightBase j) from this ⟨l,hl⟩
    intro j; unfold Shape; fin_cases j <;> decide
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase ⟨l,hl⟩) 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide), r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run (n := 11) hh fw shapeL (by decide) fV f8 fb (Nat.le_trans (by decide) flo) 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (by decide)) (by omega) (by omega) (by omega) mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14) b16' (page_high _ (by decide)) b30' b31'
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, r9, m9⟩ := uwH_run hc t8 p8
  -- Jump to vfCoreTail @ 0x2e84, check x31 != 52 (taken since htW l - 1 in {42, 53}), jal x1, 0x1418
  have hj45c : CodeAt image 0x1568#64 [0x11d0106f#32] := by
    have hs := CodeAt.sub hc 45 1 (by decide)
    have heq : (Survive.unrankCoreVf.drop 45).take 1 = [0x11d0106f#32] := by decide
    rwa [heq, show (0x14b4#64 : Word) + BitVec.ofNat 64 (4 * 45) = 0x1568#64 from by decide] at hs
  have st10a := symRun_sound vfJ45Blk hj45c t9 (p9.trans (by decide)) (by simp [Result.obligs, vfJ45Blk.res, Oblig.all])
  let t10a := vfJ45Blk.res.toState t9
  have r10a : RegsPreserved [] t9 t10a := SymState.regsPreserved rfl t9 _
  have m10a : ∀ a, t10a.getMem a = t9.getMem a := SymState.memEq_of_nil rfl t9 _
  have st10b := symRun_sound vfT0Blk (by simpa using CodeAt.sub htail 0 2 (by decide)) t10a rfl
    (by simp [Result.obligs, vfT0Blk.res, Oblig.all])
  let t10b := vfT0Blk.res.toState t10a
  have r10b : RegsPreserved [.x5] t10a t10b := SymState.regsPreserved rfl t10a _
  have m10b : ∀ a, t10b.getMem a = t10a.getMem a := SymState.memEq_of_nil rfl t10a _
  have t10a_31 : t10a.getReg .x31 = BitVec.ofNat 64 (htW l - 1) :=
    (r10a _ (by decide)).trans ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans b31'))
  have hWne : (BitVec.ofNat 64 (htW l - 1) + 18446744073709551564#64 != 0#64) = true := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have p10b : t10b.pc = 0x2ea0#64 := by
    simp only [t10b, Result.toState_pc, vfT0Blk.res, E.eval, CmpOp.eval, BinOp.eval, t10a_31, hWne]; decide
  obtain ⟨t10, st10c, p10, v1, r10c, m10c⟩ := call_run htail 7 (w := 0xd78fe0ef#32) (by decide) rfl t10b (p10b.trans (by decide))
  have st10a' : Steps image t9 1 1 t10a := st10a
  have st10b' : Steps image t10a 2 2 t10b := st10b
  have s10 : Steps image t9 4 4 t10 := (st10a'.trans st10b').trans st10c
  have r10 : RegsPreserved [.x1, .x5] t9 t10 :=
    (r10a.trans r10b (c := [.x1, .x5]) (by decide) (by decide)).trans r10c (by decide) (by decide)
  have m10 : ∀ a, t10.getMem a = t9.getMem a := fun a => (m10c a).trans ((m10b a).trans (m10a a))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have nr : Survive.wotsRightBase ⟨l,hl⟩ ≠ Survive.RO_DP_43_CUT2 := by
    suffices ∀ j : Fin 4, Survive.wotsRightBase j ≠ Survive.RO_DP_43_CUT2 from this ⟨l, hl⟩
    intro j; fin_cases j <;> decide
  have o30' : t10.getReg .x30 = BitVec.ofNat 64 (slide (Survive.wotsRightBase ⟨l,hl⟩) (htRight l - 1)) := by
    rw [r10 .x30 (by decide), r9 .x30 (by decide), o30]
    simp [slide, Survive.dpSlide, nr]
  have o31' : t10.getReg .x31 = BitVec.ofNat 64 (htW l - 1) :=
    (r10 .x31 (by decide)).trans ((r9 .x31 (by decide)).trans ((r8 .x31 (by decide)).trans b31'))
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) 0) := by
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := half_run hh fw shapeR fg' fV r8' rb (Nat.le_trans (by decide) rlo) (htRight l) (htV l - x.1) (x.2 % R)
    (0x1260 + 8 * 11) t10 (p10.trans (by decide)) (by omega) fg' le_rfl (by omega)
    (fun k hk y hy => by
      have hsk := start_bound fw (htRight l) (show k ≤ 11 by omega)
      rw [M10 _ (by rw [page_plain nr, bv_ofNat_toNat_of_lt (by unfold ent; omega)]; unfold ent; omega)]
      exact dr k hk y hy) (by rw [count, Nat.sub_self, cntCut, hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' (page_plain nr _) o30' o31'
  simp only [digits, Nat.sub_self, unrankCut] at dg11
  have p11' : t11.pc = 0x2ea4#64 := p11.trans (by rw [v1]; decide)
  have hretc : CodeAt image 0x2ea4#64 [0xec8fe06f#32] := by
    have hs := CodeAt.sub htail 8 1 (by decide)
    have heq : (Survive.vfCoreTail.drop 8).take 1 = [0xec8fe06f#32] := by decide
    rwa [heq, show (0x2e84#64 : Word) + BitVec.ofNat 64 (4 * 8) = 0x2ea4#64 from by decide] at hs
  have st11r : Steps image t11 1 1 (vfTRetBlk.res.toState t11) :=
    symRun_sound vfTRetBlk hretc t11 p11' (by simp [Result.obligs, vfTRetBlk.res, Oblig.all])
  let t11r := vfTRetBlk.res.toState t11
  have r11r : RegsPreserved [] t11 t11r := SymState.regsPreserved rfl t11 _
  have m11r : ∀ a, t11r.getMem a = t11.getMem a := SymState.memEq_of_nil rfl t11 _
  have p11r : t11r.pc = 0x14b4#64 + BitVec.ofNat 64 (4 * 46) := by
    change (0x156c#64 : Word) = _; decide
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11r.getMem a = t0.getMem a := fun a ha => by
    rw [m11r, m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11r :=
    (((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (c := midClob) (fun _ h => h) (by decide)).trans r11r (c := midClob) (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11r p11r (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, ((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans st11r).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits (htW l) (11 - htCut l) 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, m11r, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        show 0x1260 + 8 * (11 + j) = 0x1260 + 8 * 11 + 8 * j by omega]
      exact dg11 j (by omega)


shrincs_block sgJ45Blk := symRun {} [0xba5ff06f#32] 0x1e74#64 4
shrincs_block sgT0Blk := symRun {} (Survive.sgCoreTail.take 2) 0x1a18#64 6
shrincs_block sgTRetBlk := symRun {} [0x4400006f#32] 0x1a38#64 4

theorem unrank_run_sg {image : Image}
    (hW : Survive.WotsAtSg image 0x1994#64)
    (s : MachineState) (hpc : s.pc = 0x1dc0#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : Survive.WotsMetaAt s m ⟨l,hl⟩) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hlo : (s.getReg .x2).toNat ≤ Survive.RO_FOLD_ODD)
    (hdp : Table s (Survive.wotsLeftBase ⟨l,hl⟩) (htW l) (11 - htCut l) 11 (htV l))
    (hdr : Table s (Survive.wotsRightBase ⟨l,hl⟩) (htW l) (htRight l) (htRight l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10808 ∧ cyc ≤ 716 + 37 * htL l + 27 * htV l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hdiv : CodeAt image 0x1994#64 CODE_divmod_128_64 := hW.divmod_128_64
  have hc : CodeAt image 0x1dc0#64 Survive.unrankCoreSg := by
    simpa only [show (0x1994#64 : Word) + WOTS_unrank_wots = 0x1dc0#64 from by decide] using hW.unrank_wots
  have hh : CodeAt image 0x1d18#64 (halfProgram false) := by
    simpa only [halfProgram, Bool.false_eq_true, ite_false, show (0x1994#64 : Word) + 0x384#64 = 0x1d18#64 from by decide] using hW.unrank_half
  have hhead := hW.core_head
  have htail := hW.core_tail
  have F : htW l ≤ 54 ∧ htV l ≤ 443 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ Fits (Survive.wotsLeftBase ⟨l,hl⟩) 11 ∧
      Fits (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) := by
    unfold Fits; interval_cases l <;> norm_num [Survive.wotsLeftBase, Survive.wotsRightBase, htW, htL, htRight, htV, Survive.RO_DP_54_CUT1, Survive.RO_DP_43, Survive.RO_DP_43_CUT2, Survive.RO_DP_54, Survive.RO_FOLD_ODD, MEMORY_BYTES]
  obtain ⟨fw, fV, fg, fg', fL, fl, fr⟩ := F
  have FL := fl; have FR := fr
  unfold Fits Survive.RO_FOLD_ODD MEMORY_BYTES at FL FR
  obtain ⟨f8, flo, fb⟩ := FL
  obtain ⟨r8', rlo, rb⟩ := FR
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp; obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {tbl plain n : Nat} (hn : n ≤ 11) (fit : Fits tbl n) (h : Table s tbl (htW l) plain n (htV l)) :
      Table t0 tbl (htW l) plain n (htV l) := by
    intro k hk x hx
    have hsk := start_bound fw plain (show k ≤ 11 by omega)
    unfold Fits MEMORY_BYTES at fit
    have hpi := (page_bounds tbl k).1
    have hpl : Survive.RO_FOLD_ODD ≤ page tbl k := by
      unfold page Survive.dpPage
      split
      · decide
      · exact fit.2.1
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold ent; omega)]; simp only; unfold ent; omega)]
    exact h k hk x hx
  have d0 := keep (by decide) fl hdp
  have dr := keep fg' fr hdr
  have mkeep (i : Nat) (hi : i < 128) : t0.getMem (m + BitVec.ofNat 64 i) = s.getMem (m + BitVec.ofNat 64 i) := by
    apply m0; intro q hq; rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega
  have hmt : Survive.WotsMetaAt t0 m ⟨l,hl⟩ :=
    ⟨(mkeep 24 (by decide)).trans hm.length, (mkeep 40 (by decide)).trans hm.sum,
     (mkeep 96 (by decide)).trans hm.leftBase, (mkeep 120 (by decide)).trans hm.rightLast⟩
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ :=
    uwQ_run_sg hc t0 rfl rfl hhead p0 hmt hm8 hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hc fw fg fg' fV fl fr (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega)
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc (htW l) (11 - htCut l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  simp only [count, Nat.sub_self, cntCut] at c15
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0xb4dff0ef#32) (by decide) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hdiv t4
    (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 fw (by omega) _ _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0xeb9ff0ef#32) (by decide) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide (Survive.wotsLeftBase ⟨l,hl⟩) (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide), r3 .x30 (by decide), r2 .x30 (by decide), b30]; rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (htW l-1) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide), r3 .x31 (by decide), r2 .x31 (by decide), b31]
  have shapeL : Shape (htW l) (11-htCut l) (Survive.wotsLeftBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (11-htCut j.val) (Survive.wotsLeftBase j) from this ⟨l,hl⟩
    intro j; unfold Shape; fin_cases j <;> decide
  have shapeR : Shape (htW l) (htRight l) (Survive.wotsRightBase ⟨l,hl⟩) := by
    suffices ∀ j : Fin 4, Shape (htW j.val) (htRight j.val) (Survive.wotsRightBase j) from this ⟨l,hl⟩
    intro j; unfold Shape; fin_cases j <;> decide
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (11-htCut l) (Survive.wotsLeftBase ⟨l,hl⟩) 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide), r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run (n := 11) hh fw shapeL (by decide) fV f8 fb (Nat.le_trans (by decide) flo) 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (by decide)) (by omega) (by omega) (by omega) mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14) b16' (page_high _ (by decide)) b30' b31'
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, r9, m9⟩ := uwH_run hc t8 p8
  -- Jump to vfCoreTail @ 0x2e84, check x31 != 52 (taken since htW l - 1 in {42, 53}), jal x1, 0x1418
  have hj45c : CodeAt image 0x1e74#64 [0xba5ff06f#32] := by
    have hs := CodeAt.sub hc 45 1 (by decide)
    have heq : (Survive.unrankCoreSg.drop 45).take 1 = [0xba5ff06f#32] := by decide
    rwa [heq, show (0x1dc0#64 : Word) + BitVec.ofNat 64 (4 * 45) = 0x1e74#64 from by decide] at hs
  have st10a := symRun_sound sgJ45Blk hj45c t9 (p9.trans (by decide)) (by simp [Result.obligs, sgJ45Blk.res, Oblig.all])
  let t10a := sgJ45Blk.res.toState t9
  have r10a : RegsPreserved [] t9 t10a := SymState.regsPreserved rfl t9 _
  have m10a : ∀ a, t10a.getMem a = t9.getMem a := SymState.memEq_of_nil rfl t9 _
  have st10b := symRun_sound sgT0Blk (by simpa using CodeAt.sub htail 0 2 (by decide)) t10a rfl
    (by simp [Result.obligs, sgT0Blk.res, Oblig.all])
  let t10b := sgT0Blk.res.toState t10a
  have r10b : RegsPreserved [.x5] t10a t10b := SymState.regsPreserved rfl t10a _
  have m10b : ∀ a, t10b.getMem a = t10a.getMem a := SymState.memEq_of_nil rfl t10a _
  have t10a_31 : t10a.getReg .x31 = BitVec.ofNat 64 (htW l - 1) :=
    (r10a _ (by decide)).trans ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans b31'))
  have hWne : (BitVec.ofNat 64 (htW l - 1) + 18446744073709551564#64 != 0#64) = true := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have p10b : t10b.pc = 0x1a34#64 := by
    simp only [t10b, Result.toState_pc, sgT0Blk.res, E.eval, CmpOp.eval, BinOp.eval, t10a_31, hWne]; decide
  obtain ⟨t10, st10c, p10, v1, r10c, m10c⟩ := call_run htail 7 (w := 0x2e4000ef#32) (by decide) rfl t10b (p10b.trans (by decide))
  have st10a' : Steps image t9 1 1 t10a := st10a
  have st10b' : Steps image t10a 2 2 t10b := st10b
  have s10 : Steps image t9 4 4 t10 := (st10a'.trans st10b').trans st10c
  have r10 : RegsPreserved [.x1, .x5] t9 t10 :=
    (r10a.trans r10b (c := [.x1, .x5]) (by decide) (by decide)).trans r10c (by decide) (by decide)
  have m10 : ∀ a, t10.getMem a = t9.getMem a := fun a => (m10c a).trans ((m10b a).trans (m10a a))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have nr : Survive.wotsRightBase ⟨l,hl⟩ ≠ Survive.RO_DP_43_CUT2 := by
    suffices ∀ j : Fin 4, Survive.wotsRightBase j ≠ Survive.RO_DP_43_CUT2 from this ⟨l, hl⟩
    intro j; fin_cases j <;> decide
  have o30' : t10.getReg .x30 = BitVec.ofNat 64 (slide (Survive.wotsRightBase ⟨l,hl⟩) (htRight l - 1)) := by
    rw [r10 .x30 (by decide), r9 .x30 (by decide), o30]
    simp [slide, Survive.dpSlide, nr]
  have o31' : t10.getReg .x31 = BitVec.ofNat 64 (htW l - 1) :=
    (r10 .x31 (by decide)).trans ((r9 .x31 (by decide)).trans ((r8 .x31 (by decide)).trans b31'))
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (ent (htW l) (htRight l) (Survive.wotsRightBase ⟨l,hl⟩) (htRight l) 0) := by
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := half_run hh fw shapeR fg' fV r8' rb (Nat.le_trans (by decide) rlo) (htRight l) (htV l - x.1) (x.2 % R)
    (0x1260 + 8 * 11) t10 (p10.trans (by decide)) (by omega) fg' le_rfl (by omega)
    (fun k hk y hy => by
      have hsk := start_bound fw (htRight l) (show k ≤ 11 by omega)
      rw [M10 _ (by rw [page_plain nr, bv_ofNat_toNat_of_lt (by unfold ent; omega)]; unfold ent; omega)]
      exact dr k hk y hy) (by rw [count, Nat.sub_self, cntCut, hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' (page_plain nr _) o30' o31'
  simp only [digits, Nat.sub_self, unrankCut] at dg11
  have p11' : t11.pc = 0x1a38#64 := p11.trans (by rw [v1]; decide)
  have hretc : CodeAt image 0x1a38#64 [0x4400006f#32] := by
    have hs := CodeAt.sub htail 8 1 (by decide)
    have heq : (Survive.sgCoreTail.drop 8).take 1 = [0x4400006f#32] := by decide
    rwa [heq, show (0x1a18#64 : Word) + BitVec.ofNat 64 (4 * 8) = 0x1a38#64 from by decide] at hs
  have st11r : Steps image t11 1 1 (sgTRetBlk.res.toState t11) :=
    symRun_sound sgTRetBlk hretc t11 p11' (by simp [Result.obligs, sgTRetBlk.res, Oblig.all])
  let t11r := sgTRetBlk.res.toState t11
  have r11r : RegsPreserved [] t11 t11r := SymState.regsPreserved rfl t11 _
  have m11r : ∀ a, t11r.getMem a = t11.getMem a := SymState.memEq_of_nil rfl t11 _
  have p11r : t11r.pc = 0x1dc0#64 + BitVec.ofNat 64 (4 * 46) := by
    change (0x1e78#64 : Word) = _; decide
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11r.getMem a = t0.getMem a := fun a ha => by
    rw [m11r, m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11r :=
    (((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (c := midClob) (fun _ h => h) (by decide)).trans r11r (c := midClob) (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11r p11r (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, ((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans st11r).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits (htW l) (11 - htCut l) 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, m11r, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        show 0x1260 + 8 * (11 + j) = 0x1260 + 8 * 11 + 8 * j by omega]
      exact dg11 j (by omega)

end ShrincsGolfCandidate.S2769.Machine.WDp
