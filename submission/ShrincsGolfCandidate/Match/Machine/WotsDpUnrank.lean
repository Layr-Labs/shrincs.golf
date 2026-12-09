import ShrincsGolfCandidate.Match.Machine.WotsDpWord
import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import Mathlib.Data.List.GetD

/-! # Lane W: `unrank_wots` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000

/-- The split that the program finds, and its block. -/
theorem split_math {l rk : Nat} (hl : l < 4) (hrk : rk < N_HTX l) :
    let x := find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk
    let R := cntW (htW l) (htRight l) (htV l - x.1)
    rk < 2 ^ 128 ∧ rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) ∧ x.1 ≤ htV l ∧ x.2 ≤ rk ∧ 0 < R ∧
      x.2 / R < cntW (htW l) 11 x.1 ∧ x.2 % R < R ∧
      unrankWots l rk = unrankHalf (htW l) 11 x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R) := by
  intro x R
  have hL : htLeft l = 11 := by interval_cases l <;> rfl
  have hN : N_HTX l < 2 ^ 128 := by interval_cases l <;> decide
  have hs : rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) := by
    rw [N_HTX_eq hl, hL] at hrk
    simpa only [Nat.zero_add, sc] using hrk
  obtain ⟨-, h2, h3, h4⟩ := find_spec _ _ _ _ hs
  change x.1 < _ at h2
  change x.2 < cntW (htW l) 11 x.1 * R at h3
  change rk = _ + x.2 at h4
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h3; simp at h3
  refine ⟨by omega, hs, by omega, by omega, hR, (Nat.div_lt_iff_lt_mul hR).2 h3, Nat.mod_lt _ hR, ?_⟩
  have hx : splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 rk = x := by
    rw [splitFind_eq, hL]; exact find_succ _ _ _ _ hs
  simp only [unrankWots, hx]
  rw [hL]

theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]

def midClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]

theorem unrank_run {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  have F : htW l ≤ 54 ∧ htV l ≤ 445 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have d0 : DpInMem t0 (dpA l) (htW l) (htV l) := fun k hk x hx => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]; exact hdp k hk x hx
  have hmt : MetaAt t0 m l := fun i hi => by
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega)]; exact hm i hi
  have hb := uwBody_of_vf hc
  obtain ⟨t1, s1, p1, b8, b9, b18, r1, m1⟩ := uwQ_run hb t0 p0 hl hmt hm8 hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hb fw fg' fV f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hb t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 35 (w := 0xb51ff0ef#32) rfl rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans ((addr_eq _ _ _ _ 0#64 (by decide)).trans (BitVec.add_zero b))) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hb t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 41 (w := 0x030000ef#32) rfl rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := uwH_run hb t8 p8
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 45 (w := 0x020000ef#32) rfl rfl t9 p9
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
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact d0 k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
  rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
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
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [m12, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

private theorem sg_virt_off (b0 : Word) (k : Nat) (hk : 4 ≤ k) (hk' : k ≤ 100) :
    (b0 - 16#64) + BitVec.ofNat 64 (4 * k) = b0 + BitVec.ofNat 64 (4 * (k - 4)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem uwBody_of_sg {image : Image} {b : Word} (hc : CodeAt image b S2769.Machine.CODE_SG_unrank_wots) :
    UwBody image (b - 16#64) :=
  { q := by rw [sg_virt_off b 6 (by decide) (by decide)]
            have h := CodeAt.sub hc 2 12 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 2).take 12 = uwQ := by decide +kernel
            exact heq ▸ h
    a := by rw [sg_virt_off b 18 (by decide) (by decide)]
            have h := CodeAt.sub hc 14 5 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 14).take 5 = uwA := by decide +kernel
            exact heq ▸ h
    b_ := by rw [sg_virt_off b 23 (by decide) (by decide)]
             have h := CodeAt.sub hc 19 1 (by decide)
             have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 19).take 1 = uwB := by decide +kernel
             exact heq ▸ h
    c := by rw [sg_virt_off b 24 (by decide) (by decide)]
            have h := CodeAt.sub hc 20 1 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 20).take 1 = uwC := by decide +kernel
            exact heq ▸ h
    d := by rw [sg_virt_off b 25 (by decide) (by decide)]
            have h := CodeAt.sub hc 21 7 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 21).take 7 = uwD := by decide +kernel
            exact heq ▸ h
    f := by rw [sg_virt_off b 32 (by decide) (by decide)]
            have h := CodeAt.sub hc 28 3 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 28).take 3 = uwF := by decide +kernel
            exact heq ▸ h
    g := by rw [sg_virt_off b 36 (by decide) (by decide)]
            have h := CodeAt.sub hc 32 5 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 32).take 5 = uwG := by decide +kernel
            exact heq ▸ h
    h := by rw [sg_virt_off b 42 (by decide) (by decide)]
            have h := CodeAt.sub hc 38 3 (by decide)
            have heq : (S2769.Machine.CODE_SG_unrank_wots.drop 38).take 3 = uwH := by decide +kernel
            exact heq ▸ h }

theorem unrank_run_sg {image : Image} {b : Word} (hW : S2769.Machine.WotsAtSG image b) (s : MachineState)
    (hpc : s.pc = b + S2769.Machine.SG_WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  have hb := uwBody_of_sg hc
  have F : htW l ≤ 54 ∧ htV l ≤ 445 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hS8 : S % 8 = 0 := by omega
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have hsp_eq : s.getReg .x2 = BitVec.ofNat 64 (S + 48) := by rw [← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : s.getReg .x2 + signExtend12 0xfd0#12 = BitVec.ofNat 64 S :=
    S2769.Machine.SgSave.sp_sub 48 0xfd0#12 hsp_eq (by decide) (by decide) (by omega)
  have htgt_pro : (b + S2769.Machine.SG_WOTS_unrank_wots) + BitVec.ofNat 64 (4 * 1) + signExtend21 0x1ff090#21 =
      (b - 0xb68#64) + BitVec.ofNat 64 (4 * 8) := by
    rw [BitVec.sub_eq_add_neg]; simp only [BitVec.add_assoc]; congr 1
  have hc2 : CodeAt image (b + S2769.Machine.SG_WOTS_unrank_wots) ((S2769.Machine.CODE_SG_unrank_wots.drop 0).take 2) := by
    have h := CodeAt.sub hc 0 2 (by decide +kernel); rwa [BitVec.add_zero] at h
  have hFhi_pro : S + (104 - 8 * 8) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES at hs3 ⊢; omega
  obtain ⟨t0, s0, p0, a2, r0_raw, qslot, m0_raw⟩ := S2769.Machine.SgSave.pro_spec_at hW.save
    hc2 8 (by decide) 0xfd0#12 0x1ff090#21
    ⟨0xfd010113#32, by decide +kernel, rfl⟩ ⟨0x890ffeef#32, by decide +kernel, rfl⟩ htgt_pro s hpc S hsub hS8 hFhi_pro
  have r0 : RegsPreserved [.x2, .x29] s t0 := fun r hr => r0_raw r (fun h => hr (by subst h; simp)) (fun h => hr (by subst h; simp))
  have q1 : t0.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
    have h := qslot 12 (by decide) (by decide)
    rwa [show (96 - 8 * 12 : Nat) = 0 from rfl, Nat.add_zero] at h
  have q8 : t0.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 := qslot 11 (by decide) (by decide)
  have q9 : t0.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 := qslot 10 (by decide) (by decide)
  have q18 : t0.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 := qslot 9 (by decide) (by decide)
  have q19 : t0.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := qslot 8 (by decide) (by decide)
  have m0 : MemEqOutside [(S, S + 48)] s t0 := S2769.Machine.SgSave.save_out (by omega) m0_raw 48 (by decide)
  have p0' : t0.pc = (b + S2769.Machine.SG_WOTS_unrank_wots - 16#64) + BitVec.ofNat 64 (4 * 6) := by
    rw [p0, sg_virt_off _ 6 (by decide) (by decide)]
  have d0 : DpInMem t0 (dpA l) (htW l) (htV l) := fun k hk x hx => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]; exact hdp k hk x hx
  have hmt : MetaAt t0 m l := fun i hi => by
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega)]; exact hm i hi
  obtain ⟨t1, s1, p1, b8, b9, b18, r1, m1⟩ := uwQ_run hb t0 p0' hl hmt hm8 hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hb fw fg' fV f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hb t2 p2
  have p3' : t3.pc = (b + S2769.Machine.SG_WOTS_unrank_wots) + BitVec.ofNat 64 (4 * 31) := by
    rw [p3, sg_virt_off _ 35 (by decide) (by decide)]
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 31 (w := 0xb61ff0ef#32) (off := 0x1ffb60#21) (by decide +kernel) rfl t3 p3'
  have p4' : t4.pc = b := by
    rw [p4, BitVec.add_assoc, BitVec.add_assoc,
      show S2769.Machine.SG_WOTS_unrank_wots + (BitVec.ofNat 64 (4 * 31) + signExtend21 0x1ffb60#21) = 0#64 by decide +kernel,
      BitVec.add_zero]
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    p4' (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align hc] at p5
  have p5' : t5.pc = (b + S2769.Machine.SG_WOTS_unrank_wots - 16#64) + BitVec.ofNat 64 (4 * 36) := by
    rw [p5, sg_virt_off _ 36 (by decide) (by decide)]
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hb t5 p5'
  have p6' : t6.pc = (b + S2769.Machine.SG_WOTS_unrank_wots) + BitVec.ofNat 64 (4 * 37) := by
    rw [p6, sg_virt_off _ 41 (by decide) (by decide)]
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 37 (w := 0x01c000ef#32) (off := 28#21) (by decide +kernel) rfl t6 p6'
  have p7' : t7.pc = b + S2769.Machine.SG_WOTS_unrank_half := by
    rw [p7, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 p7' (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align hc] at p8
  have p8' : t8.pc = (b + S2769.Machine.SG_WOTS_unrank_wots - 16#64) + BitVec.ofNat 64 (4 * 42) := by
    rw [p8, sg_virt_off _ 42 (by decide) (by decide)]
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := uwH_run hb t8 p8'
  have p9' : t9.pc = (b + S2769.Machine.SG_WOTS_unrank_wots) + BitVec.ofNat 64 (4 * 41) := by
    rw [p9, sg_virt_off _ 45 (by decide) (by decide)]
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 41 (w := 0x00c000ef#32) (off := 12#21) (by decide +kernel) rfl t9 p9'
  have p10' : t10.pc = b + S2769.Machine.SG_WOTS_unrank_half := by
    rw [p10, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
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
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    p10' (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact d0 k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
  rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  have h11_2 : t11.getReg .x2 = BitVec.ofNat 64 S := (R11 _ (by decide)).trans a2
  have hnew : t11.getReg .x2 + signExtend12 0x030#12 = BitVec.ofNat 64 (S + 48) := by
    rw [h11_2, show signExtend12 0x030#12 = BitVec.ofNat 64 48 by decide, bv_ofNat_add]
  have htgt_epi : (b + S2769.Machine.SG_WOTS_unrank_wots + BitVec.ofNat 64 (4 * 42)) + BitVec.ofNat 64 (4 * 1) + signExtend21 0x1ff7d0#21 =
      (b - 0x380#64) + BitVec.ofNat 64 (4 * 8) := by
    rw [BitVec.sub_eq_add_neg]; simp only [BitVec.add_assoc]; congr 1
  have hFhi_epi : S + (104 - 8 * 8) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES at hs3 ⊢; omega
  obtain ⟨t12, s12, p12, w2, r12, wslot, m12⟩ := S2769.Machine.SgSave.epi_spec_at hW.restore
    (CodeAt.sub hc 42 2 (by decide +kernel)) 8 (by decide) 0x030#12 0x1ff7d0#21
    ⟨0x03010293#32, by decide +kernel, rfl⟩ ⟨0xfd0ff06f#32, by decide +kernel, rfl⟩ htgt_epi t11 p11 S (S + 48) h11_2 hnew hS8 hFhi_epi
  have w8 : t12.getReg .x8 = t11.getMem (BitVec.ofNat 64 (S + 8)) := wslot 11 (by decide) (by decide)
  have w9 : t12.getReg .x9 = t11.getMem (BitVec.ofNat 64 (S + 16)) := wslot 10 (by decide) (by decide)
  have w18 : t12.getReg .x18 = t11.getMem (BitVec.ofNat 64 (S + 24)) := wslot 9 (by decide) (by decide)
  have w19 : t12.getReg .x19 = t11.getMem (BitVec.ofNat 64 (S + 32)) := wslot 8 (by decide) (by decide)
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
    have e5 : r ≠ .x5 := by rintro rfl; exact hr (by decide)
    have hsi : ∀ i, 8 ≤ i → i < 13 → r ≠ S2769.Machine.SgSave.saveReg i := fun i hi1 hi2 => by
      interval_cases i <;> intro h <;> simp only [S2769.Machine.SgSave.saveReg] at h
      · exact e19 h
      · exact e18 h
      · exact e9 h
      · exact e8 h
      · subst h; exact hr (by decide)
    rw [r12 r e2 e5 hsi, R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2, show r ≠ .x29 by rintro rfl; exact hr (by decide)])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [m12, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

end ShrincsGolfCandidate.S2769.Machine.WDp
