import ShrincsGolfCandidate.V3.R2aSignFinish
import ShrincsGolfCandidate.V3.R2aHtLayout

/-!
# The signer's slot memory is the `sigNode` layout of its signature

The BGS stage stores the salt, the u-path and the 55 BGS nodes at their B1 slots; each hypertree
layer stores its WOTS and authentication nodes at `R2aHtLayout.htSignatureBaseR2a l`. Together these
are slot `k` at `0x80 + 16 k` holding `R2aSigEncode.sigNode σ k` for every `k < 182`.
-/

namespace ShrincsGolfCandidate.V3.R2aSignSlots
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv SignCommon
open R2aHtLayout R2a.Digits

theorem slot_nodes (s : MachineState) (σ : R2a.Spec.Sig)
    (hrand : MemNode s 128 σ.rand)
    (htop : ∀ i : Fin 4, MemNode s (144 + 16 * i.val) (σ.uPath i))
    (hguard6 : ∀ i : Fin 7, MemNode s (208 + 112 * i.val) (R2a.Requests.node129To128 (σ.bgs6 i).guard))
    (hedges6 : ∀ (i : Fin 7) (j : Fin 6), MemNode s (224 + 112 * i.val + 16 * j.val)
      (R2a.Requests.node129To128 ((σ.bgs6 i).edges j)))
    (hguard5 : MemNode s 992 (R2a.Requests.node129To128 σ.bgs7.guard))
    (hedges5 : ∀ j : Fin 5, MemNode s (1008 + 16 * j.val) (R2a.Requests.node129To128 (σ.bgs7.edges j)))
    (hwots : ∀ (l : Fin 4) (i : Fin (htL l)), MemNode s (htSignatureBaseR2a l + 16 * i.val)
      (R2a.Requests.node129To128 ((σ.ht l).wots i)))
    (hauth : ∀ (l : Fin 4) (i : Fin (htH l)), MemNode s (htSignatureBaseR2a l + 16 * htL l + 16 * i.val)
      ((σ.ht l).auth i)) :
    ∀ k < 182, MemWord s (0x80 + 16 * k) (R2aSigEncode.sigNode σ k).1 ∧
      MemWord s (0x80 + 16 * k + 8) (R2aSigEncode.sigNode σ k).2.1 := by
  intro k hk
  have node (a : Nat) (n : R2a.Requests.Node) (x : R2a.Requests.Node129) (ha : a = 0x80 + 16 * k)
      (hm : MemNode s a n) (h1 : x.1 = n.1) (h2 : x.2.1 = n.2) :
      MemWord s (0x80 + 16 * k) x.1 ∧ MemWord s (0x80 + 16 * k + 8) x.2.1 := by
    subst ha
    rw [h1, h2]
    exact hm
  have hb0 : htSignatureBaseR2a 0 = 1088 := rfl
  have hb1 : htSignatureBaseR2a 1 = 1552 := rfl
  have hb2 : htSignatureBaseR2a 2 = 2064 := rfl
  have hb3 : htSignatureBaseR2a 3 = 2528 := rfl
  obtain ⟨hl0, hl1, hl2, hl3⟩ := R2aSigEncode.htL_vals
  obtain ⟨hh0, hh1, hh2, hh3⟩ := R2aSigEncode.htH_vals
  unfold R2aSigEncode.sigNode
  by_cases h0 : k = 0
  · subst h0
    exact node 128 σ.rand _ rfl hrand rfl rfl
  rw [if_neg h0]
  by_cases h5 : k < 5
  · rw [dif_pos h5]
    exact node _ _ _ (by simp only [Fin.val_mk]; omega) (htop ⟨k - 1, by omega⟩) rfl rfl
  rw [dif_neg h5]
  by_cases h60 : k < 60
  · rw [dif_pos h60]
    unfold R2aSigEncode.bgsNode
    dsimp only
    by_cases h49 : k - 5 < 49
    · rw [dif_pos h49]
      by_cases hj : (k - 5) % 7 = 0
      · rw [dif_pos hj]
        exact node _ _ _ (by simp only [Fin.val_mk]; omega) (hguard6 ⟨(k - 5) / 7, by omega⟩) rfl rfl
      · rw [dif_neg hj]
        exact node _ _ _ (by simp only [Fin.val_mk]; omega)
          (hedges6 ⟨(k - 5) / 7, by omega⟩ ⟨(k - 5) % 7 - 1, by omega⟩) rfl rfl
    · rw [dif_neg h49]
      by_cases he : k - 5 = 49
      · rw [dif_pos he]
        exact node 992 _ _ (by omega) hguard5 rfl rfl
      · rw [dif_neg he, dif_pos (by omega : k - 5 < 55)]
        exact node _ _ _ (by simp only [Fin.val_mk]; omega) (hedges5 ⟨k - 5 - 50, by omega⟩) rfl rfl
  rw [dif_neg h60]
  by_cases h80 : k < 80
  · rw [dif_pos h80]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb0]; omega)
      (hwots 0 ⟨k - 60, by rw [hl0]; omega⟩) rfl rfl
  rw [dif_neg h80]
  by_cases h89 : k < 89
  · rw [dif_pos h89]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb0, hl0]; omega)
      (hauth 0 ⟨k - 80, by rw [hh0]; omega⟩) rfl rfl
  rw [dif_neg h89]
  by_cases h111 : k < 111
  · rw [dif_pos h111]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb1]; omega)
      (hwots 1 ⟨k - 89, by rw [hl1]; omega⟩) rfl rfl
  rw [dif_neg h111]
  by_cases h121 : k < 121
  · rw [dif_pos h121]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb1, hl1]; omega)
      (hauth 1 ⟨k - 111, by rw [hh1]; omega⟩) rfl rfl
  rw [dif_neg h121]
  by_cases h141 : k < 141
  · rw [dif_pos h141]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb2]; omega)
      (hwots 2 ⟨k - 121, by rw [hl2]; omega⟩) rfl rfl
  rw [dif_neg h141]
  by_cases h150 : k < 150
  · rw [dif_pos h150]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb2, hl2]; omega)
      (hauth 2 ⟨k - 141, by rw [hh2]; omega⟩) rfl rfl
  rw [dif_neg h150]
  by_cases h173 : k < 173
  · rw [dif_pos h173]
    exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb3]; omega)
      (hwots 3 ⟨k - 150, by rw [hl3]; omega⟩) rfl rfl
  rw [dif_neg h173, dif_pos hk]
  exact node _ _ _ (by simp only [Fin.val_mk]; rw [hb3, hl3]; omega)
    (hauth 3 ⟨k - 173, by rw [hh3]; omega⟩) rfl rfl

/-! ### Word-form masks and counters give the size lane's `SlotsHold` -/

/-- Every chain field's mask bit is its slot's offset in the BGS or WOTS run. -/
theorem chain_fields : UnpackSpec.fields.all (fun f => f.kind != 2 ||
    decide (5 ≤ f.slot ∧ f.slot < 60 ∧ f.bit = f.slot - 5) ||
    decide (60 ≤ f.slot ∧ f.slot < 80 ∧ f.bit = f.slot - 60) ||
    decide (89 ≤ f.slot ∧ f.slot < 111 ∧ f.bit = f.slot - 89) ||
    decide (121 ≤ f.slot ∧ f.slot < 141 ∧ f.bit = f.slot - 121) ||
    decide (150 ≤ f.slot ∧ f.slot < 173 ∧ f.bit = f.slot - 150)) = true := by
  decide +kernel

theorem mask_bit {n : Nat} (v : BitVec n) (b : Nat) (hn : n ≤ 64) :
    ((v.setWidth 64) >>> b) &&& (1 : Word) = R2a.Requests.topBit64 (v.extractLsb' b 1) := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 64 := lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hn)
  have h1 : (1 : Word).toNat = 1 := rfl
  have hlt : (v.toNat >>> b) % 2 ^ 1 < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv, h1,
    Nat.and_one_is_mod]
  unfold R2a.Requests.topBit64
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hlt]
  rfl

theorem packBits_bit {k : Nat} (F : Fin k → BitVec 1) (i : Nat) (hi : i < k) :
    (R2a.Spec.packBits k F).extractLsb' i 1 = F ⟨i, hi⟩ := R2a.Spec.extractBit_packBits F ⟨i, hi⟩

theorem bgsTopBits_bit (σ : R2a.Spec.Sig) (i : Nat) (hi : i < 55) :
    (SignBgsSignature.bgsTopBits σ).extractLsb' i 1 = (R2aSigEncode.bgsNode σ i).2.2 := by
  unfold SignBgsSignature.bgsTopBits
  rw [packBits_bit _ i hi]
  dsimp only [Fin.val_mk]
  unfold R2aSigEncode.bgsNode
  by_cases h49 : i < 49
  · rw [dif_pos h49, dif_pos h49]
    dsimp only
    by_cases hj : i % 7 = 0
    · rw [if_pos hj, dif_pos hj]
    · rw [if_neg hj, dif_neg hj]
  · rw [dif_neg h49, dif_neg h49]
    try dsimp only
    by_cases he : i = 49
    · rw [if_pos (show i - 49 = 0 by omega), dif_pos he]
    · have hfin : ∀ (a b : Nat) (ha : a < 5) (hb : b < 5), a = b →
          σ.bgs7.edges ⟨a, ha⟩ = σ.bgs7.edges ⟨b, hb⟩ := by
        intro a b ha hb hab
        subst hab
        rfl
      rw [if_neg (show ¬ (i - 49 = 0) by omega), dif_neg he, dif_pos hi,
        hfin (i - 49 - 1) (i - 50) (by omega) (by omega) (by omega)]

theorem setWidth_ctr {n : Nat} (c : BitVec n) (hn : n ≤ 64) :
    c.setWidth 64 = BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hc : c.toNat < 2 ^ 64 := lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem slotsHold_of (s : MachineState) (σ : R2a.Spec.Sig)
    (hnodes : ∀ k < 182, MemWord s (0x80 + 16 * k) (R2aSigEncode.sigNode σ k).1 ∧
      MemWord s (0x80 + 16 * k + 8) (R2aSigEncode.sigNode σ k).2.1)
    (hbgs : MemWord s 0x2408 ((SignBgsSignature.bgsTopBits σ).setWidth 64))
    (hwots : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val)
      ((R2a.Spec.packBits (htL l) (fun i => ((σ.ht l).wots i).2.2)).setWidth 64))
    (hfts : MemWord s 0x2400 (σ.ctrFts.setWidth 64))
    (hht : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((σ.ht l).ctr.setWidth 64)) :
    R2aSigEncode.SlotsHold s σ where
  lo k hk := (hnodes k hk).1
  hi k hk := by
    have h := (hnodes k hk).2
    rwa [show 0x80 + 16 * k + 8 = 0x88 + 16 * k by omega] at h
  fts := hfts.trans (setWidth_ctr _ (by decide))
  ht l := (hht l).trans (setWidth_ctr _ (by fin_cases l <;> decide))
  top f hf hk := by
    obtain ⟨hl0, hl1, hl2, hl3⟩ := R2aSigEncode.htL_vals
    have hrow := List.all_eq_true.mp chain_fields f hf
    simp only [hk, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hrow
    have wots (l : Fin 4) (base : Nat) (hbase : ∀ hs : f.slot - base < htL l,
        R2aSigEncode.sigNode σ f.slot = (σ.ht l).wots ⟨f.slot - base, hs⟩)
        (haddr : PackSpec.maskAddrOf f.slot = 0x2410 + 8 * l.val) (hbit : f.bit = f.slot - base)
        (hsmall : f.slot - base < htL l) :
        ((s.getMem (BitVec.ofNat 64 (PackSpec.maskAddrOf f.slot)) >>> f.bit) &&& 1) =
          R2a.Requests.topBit64 (R2aSigEncode.sigNode σ f.slot).2.2 := by
      have hn : htL l ≤ 64 := by have := R2a.Digits.htL_le_23 l; omega
      rw [haddr, show s.getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val)) = _ from hwots l,
        mask_bit (R2a.Spec.packBits (htL l) (fun i => ((σ.ht l).wots i).2.2)) f.bit hn, hbit,
        packBits_bit _ _ hsmall, hbase hsmall]
    rcases hrow with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have haddr : PackSpec.maskAddrOf f.slot = 0x2408 := by
        unfold PackSpec.maskAddrOf; rw [if_pos h2]
      have hnode : R2aSigEncode.sigNode σ f.slot = R2aSigEncode.bgsNode σ (f.slot - 5) := by
        unfold R2aSigEncode.sigNode
        rw [if_neg (show ¬ (f.slot = 0) by omega), dif_neg (show ¬ (f.slot < 5) by omega), dif_pos h2]
      rw [haddr, show s.getMem (BitVec.ofNat 64 0x2408) = _ from hbgs,
        mask_bit (SignBgsSignature.bgsTopBits σ) f.bit (by decide), h3,
        bgsTopBits_bit σ (f.slot - 5) (by omega), hnode]
    · refine wots 0 60 (fun hs => ?_) ?_ h3 (by rw [hl0]; omega)
      · unfold R2aSigEncode.sigNode
        rw [if_neg (show ¬ (f.slot = 0) by omega), dif_neg (show ¬ (f.slot < 5) by omega), dif_neg (show ¬ (f.slot < 60) by omega), dif_pos (show f.slot < 80 by omega)]
      · unfold PackSpec.maskAddrOf
        rw [if_neg (show ¬ (f.slot < 60) by omega), if_pos (show f.slot < 89 by omega)]
        rfl
    · refine wots 1 89 (fun hs => ?_) ?_ h3 (by rw [hl1]; omega)
      · unfold R2aSigEncode.sigNode
        rw [if_neg (show ¬ (f.slot = 0) by omega), dif_neg (show ¬ (f.slot < 5) by omega), dif_neg (show ¬ (f.slot < 60) by omega), dif_neg (show ¬ (f.slot < 80) by omega), dif_neg (show ¬ (f.slot < 89) by omega), dif_pos (show f.slot < 111 by omega)]
      · unfold PackSpec.maskAddrOf
        rw [if_neg (show ¬ (f.slot < 60) by omega), if_neg (show ¬ (f.slot < 89) by omega), if_pos (show f.slot < 121 by omega)]
        rfl
    · refine wots 2 121 (fun hs => ?_) ?_ h3 (by rw [hl2]; omega)
      · unfold R2aSigEncode.sigNode
        rw [if_neg (show ¬ (f.slot = 0) by omega), dif_neg (show ¬ (f.slot < 5) by omega), dif_neg (show ¬ (f.slot < 60) by omega), dif_neg (show ¬ (f.slot < 80) by omega), dif_neg (show ¬ (f.slot < 89) by omega), dif_neg (show ¬ (f.slot < 111) by omega), dif_neg (show ¬ (f.slot < 121) by omega), dif_pos (show f.slot < 141 by omega)]
      · unfold PackSpec.maskAddrOf
        rw [if_neg (show ¬ (f.slot < 60) by omega), if_neg (show ¬ (f.slot < 89) by omega), if_neg (show ¬ (f.slot < 121) by omega), if_pos (show f.slot < 150 by omega)]
        rfl
    · refine wots 3 150 (fun hs => ?_) ?_ h3 (by rw [hl3]; omega)
      · unfold R2aSigEncode.sigNode
        rw [if_neg (show ¬ (f.slot = 0) by omega), dif_neg (show ¬ (f.slot < 5) by omega), dif_neg (show ¬ (f.slot < 60) by omega), dif_neg (show ¬ (f.slot < 80) by omega), dif_neg (show ¬ (f.slot < 89) by omega), dif_neg (show ¬ (f.slot < 111) by omega), dif_neg (show ¬ (f.slot < 121) by omega), dif_neg (show ¬ (f.slot < 141) by omega), dif_neg (show ¬ (f.slot < 150) by omega), dif_pos (show f.slot < 173 by omega)]
      · unfold PackSpec.maskAddrOf
        rw [if_neg (show ¬ (f.slot < 60) by omega), if_neg (show ¬ (f.slot < 89) by omega), if_neg (show ¬ (f.slot < 121) by omega), if_neg (show ¬ (f.slot < 150) by omega)]
        rfl

/-! ### A hypertree grind exhausts its counters -/

shrincs_block htFailureJump := pathRun {} Images.signImage 0x1234 2 0x1cb0 SymState.init
shrincs_block signFailHalt := pathRun {} Images.signImage 0 3 0x1234 SymState.init

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x1234) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFailHalt.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFailHalt.res.toState s) := blockSteps signFailHalt hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFailHalt s trivial rfl) (by rfl)]
  have he : (signFailHalt.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

open R2aSignFinish in
theorem finishHtFailure (h : Hash) (sk : SecretKey) (msg : Message) {s : MachineState} {c : Cost}
    (hseg : Segment h (initialState Images.submission .sign (sk, msg)) s c) (hp : s.pc = 0x1cb0)
    (hs : R2a.Spec.v3SignStructF h sk msg = none) (hcomp : c.blocks ≤ R2a.Spec.signCompBoundF h sk msg)
    (hcall : R2a.Spec.signCallsF h sk msg ≤ c.calls) (hsteps : c.steps + 4 ≤ CYCLE_LIMIT)
    (hcycle : c.cycles + 4 < CYCLE_LIMIT) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (R2a.Spec.v3SignStructF h sk msg).map R2aSigEncode.encodeSig ∧
      result.compressions ≤ R2a.Spec.signCompBoundF h sk msg ∧
      R2a.Spec.signCallsF h sk msg ≤ R2a.Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  let t := htFailureJump.res.toState s
  have hj : Segment h s t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (blockSteps htFailureJump hp trivial)
  let fuel := CYCLE_LIMIT - (c.steps + 4)
  have he : CYCLE_LIMIT = (fuel + 3) + (c.add ⟨1, 1, 0, 0⟩).steps := by
    dsimp only [fuel, Cost.add]
    omega
  have hev := (hseg.trans hj).eval (fuel + 3)
  have hca := (hseg.trans hj).calls (fuel + 3)
  rw [← he, signFail_exec (show t.pc = 0x1234 from rfl) fuel] at hev hca
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.failure, signFailHalt.res.toState t, c.cycles + 4, c.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, Cost.add, Nat.add_assoc,
      Nat.add_zero, Nat.reduceAdd] using hev
  have hcount : Spec.hashCalls h (signMachine sk msg) = c.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, Cost.add, Nat.add_zero] using hca
  dsimp only
  rw [← hashCalls_bridge, signRun_eval, signRun_calls, hresult, hcount, hs]
  exact ⟨rfl, hcomp, hcall, hcycle⟩

end ShrincsGolfCandidate.V3.R2aSignSlots
