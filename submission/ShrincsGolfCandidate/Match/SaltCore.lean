-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedProjGen
import ShrincsGolfCandidate.Match.SkelParams

/-!
# Salts of the digest game at `SALT_BITS` bits (`SaltCore.lean`)

The signer's salts are `MRVal` (`SALT_BITS` bits); the message hash keeps the 97-bit salt field, a salt enters it zero-extended
(`widen`). The digest game runs on `MSalt = ZMod (2 ^ SALT_BITS)`. A message-hash query whose salt is not a widened `MRVal`
is not a query of the game (`hMsgFrameM` gives `none`): no signature and no verification asks it.
Same names as `S2795/RedProjGen.lean` (salts part), which stays at 97 bits.
-/

set_option exponentiation.threshold 1000

namespace ShrincsGolfCandidate.S2769.SaltCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (hMsgFrame hMsgFrame_wireHMsg wireHMsg_of_hMsgFrame card_range_mul_filter probEvent_uniform_toNat card_true toNat_extract)
open scoped ENNReal

/-- Salts of the digest game. -/
abbrev Salt : Type := MSalt

instance : NeZero (2 ^ SALT_BITS : ℕ) := ⟨by positivity⟩

theorem salt_le_256 : SALT_BITS ≤ 256 := by decide

def toR (z : Salt) : MRVal := BitVec.ofNat SALT_BITS z.val
def ofR (r : MRVal) : Salt := (r.toNat : Salt)

theorem toR_toNat (z : Salt) : (toR z).toNat = z.val := by
  unfold toR; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ZMod.val_lt z)
theorem ofR_val (r : MRVal) : (ofR r).val = r.toNat := by
  unfold ofR; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt r.isLt
theorem toR_ofR (r : MRVal) : toR (ofR r) = r := BitVec.eq_of_toNat_eq (by rw [toR_toNat, ofR_val])
theorem ofR_toR (z : Salt) : ofR (toR z) = z := ZMod.val_injective _ (by rw [ofR_val, toR_toNat])
theorem ofR_injective : Function.Injective ofR := fun a b h => by rw [← toR_ofR a, ← toR_ofR b, h]

def lineG (r : Salt) (i : ℕ) : Salt := r + (i : Salt)

/-- **The line of attempts**: the signer's salt `i` is the point `i` of the abstract line. -/
theorem ofR_rAt (r : MRVal) (i : ℕ) : ofR (rAtM r i) = lineG (ofR r) i := by
  apply ZMod.val_injective
  rw [ofR_val, lineG, ZMod.val_add, ZMod.val_natCast, rAtM, BitVec.toNat_add, ofR_val, BitVec.toNat_ofNat]

/-- The first salt of a message, from its answer of the salt hash. -/
noncomputable def r0Dist : ProbComp Salt := (fun a : BitVec 256 => ofR (rOfAnsM a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

/-- **First salts are uniform on `SALT_BITS` bits.** -/
theorem probOutput_r0Dist (z : Salt) : Pr[= z | r0Dist] = ((2 : ℝ≥0∞) ^ SALT_BITS)⁻¹ := by
  unfold r0Dist
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => ofR (rOfAnsM a) = z) = fun a : BitVec 256 => a.toNat % 2 ^ SALT_BITS = z.val ∧ True := by
    funext a
    have hr : (rOfAnsM a).toNat = a.toNat % 2 ^ SALT_BITS := by unfold rOfAnsM; rw [toNat_extract, pow_zero, Nat.div_one]
    refine propext ⟨fun h => ⟨by rw [← hr, ← ofR_val, h], trivial⟩, fun h => ZMod.val_injective _ (by rw [ofR_val, hr, h.1])⟩
  have hc := card_range_mul_filter (2 ^ SALT_BITS) (fun x => x = z.val) (fun _ => True) (2 ^ (256 - SALT_BITS))
  rw [← pow_add, Nat.add_sub_cancel' salt_le_256, card_true, Finset.filter_eq', if_pos (Finset.mem_range.2 (ZMod.val_lt z)),
    Finset.card_singleton, one_mul] at hc
  rw [hpred, probEvent_uniform_toNat 256 (fun n => n % 2 ^ SALT_BITS = z.val ∧ True), hc]
  unfold ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel.fr
  rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ SALT_BITS * ((2 ^ (256 - SALT_BITS) : ℕ) : ℝ≥0∞) by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' salt_le_256],
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]

instance finR : Finite MRVal := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h

/-! ### Message-hash queries of the game -/

/-- The signer's salt of a 97-bit salt field, if it is one. -/
def narrow (x : RVal) : Option MRVal := if x.toNat < 2 ^ SALT_BITS then some (BitVec.ofNat SALT_BITS x.toNat) else none

theorem narrow_widen (r : MRVal) : narrow (widen r) = some r := by
  unfold narrow; rw [widen_toNat, if_pos r.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem widen_of_narrow {x : RVal} {r : MRVal} (h : narrow x = some r) : x = widen r := by
  unfold narrow at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  apply BitVec.eq_of_toNat_eq
  rw [widen_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-- Salt and message of a message-hash query of the game. -/
noncomputable def hMsgFrameM (q : Query) : Option (MRVal × Message) :=
  (hMsgFrame q).bind fun a => (narrow a.1).map fun r => (r, a.2)

theorem hMsgFrameM_wireHMsg (r : MRVal) (m : Message) : hMsgFrameM (wireHMsg (widen r) m) = some (r, m) := by
  unfold hMsgFrameM; rw [hMsgFrame_wireHMsg]; simp only [Option.bind_some, narrow_widen, Option.map_some]

theorem wireHMsg_of_hMsgFrameM {q : Query} {r : MRVal} {m : Message} (h : hMsgFrameM q = some (r, m)) : q = wireHMsg (widen r) m := by
  unfold hMsgFrameM at h
  rcases e : hMsgFrame q with _ | ⟨x, m'⟩
  · rw [e] at h; cases h
  rw [e] at h
  simp only [Option.bind_some] at h
  rcases n : narrow x with _ | r'
  · rw [n] at h; cases h
  rw [n] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [wireHMsg_of_hMsgFrame e, widen_of_narrow n]

theorem hMsgFrame_of_hMsgFrameM {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) : hMsgFrame q = some (widen a.1, a.2) := by
  rw [wireHMsg_of_hMsgFrameM (r := a.1) (m := a.2) h, hMsgFrame_wireHMsg]

theorem queryTag_of_hMsgFrameM {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) : ShrincsGolfCandidate.S2795.Wire.queryTag q = TAG_H_MSG :=
  ShrincsGolfCandidate.S2795.Red.queryTag_of_hMsgFrame (hMsgFrame_of_hMsgFrameM h)

end ShrincsGolfCandidate.S2769.SaltCore
