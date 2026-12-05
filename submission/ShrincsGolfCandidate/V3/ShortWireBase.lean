import ShrincsGolfCandidate.V3.ShortVerify
import ShrincsGolfCandidate.V3.WireFields

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Digits Requests CounterWire

private theorem eqLayer {l : Fin 4} {x y : HtLayerSig l}
    (w : x.wots = y.wots) (a : x.auth = y.auth) (hi : x.hi = y.hi) (c : x.ctr.toNat = y.ctr.toNat) : x = y := by
  have hc : x.ctr = y.ctr := BitVec.eq_of_toNat_eq c
  cases x; cases y
  dsimp only at w a hi hc
  subst_vars
  rfl

private theorem eqSig {x y : Sig} (b : SameBody x y) (c : ∀ i, counterAt x i = counterAt y i) : x = y := by
  have f : x.ctrFts = y.ctrFts := BitVec.eq_of_toNat_eq (c 0)
  have ht : x.ht = y.ht := by
    funext l
    apply eqLayer (b.wots l) (b.auth l) (b.hi l)
    fin_cases l
    · exact c 1
    · exact c 2
    · exact c 3
    · exact c 4
  have hr := b.rand; have hu := b.uPath; have h6 := b.bgs6; have h7 := b.bgs7
  cases x; cases y
  dsimp only at hr hu h6 h7 ht f
  subst_vars
  rfl

private theorem baseCounter (s : Sig) (i : Fin 5) :
    counterAt (baseSig s) i = groupSize i * (counterAt s i / groupSize i) := by
  have less (x k width : Nat) (hx : x < 2^width) : (BitVec.ofNat width (k * (x/k))).toNat = k * (x/k) :=
    Nat.mod_eq_of_lt ((Nat.mul_div_le x k).trans_lt hx)
  fin_cases i
  · exact less _ kFts _ s.ctrFts.isLt
  · exact less _ (kHt 0) _ (s.ht 0).ctr.isLt
  · exact less _ (kHt 1) _ (s.ht 1).ctr.isLt
  · exact less _ (kHt 2) _ (s.ht 2).ctr.isLt
  · exact less _ (kHt 3) _ (s.ht 3).ctr.isLt

theorem decodeSig_encodeSig_base (s : Sig) (hr : InRange s) : decodeSig (encodeSig s) = baseSig s := by
  let w := encodeSig s
  have hw : validShort w := validShort_encodeSig s hr
  let j : Fin 5 → Nat := fun i => counterAt s i % groupSize i
  have full : restore w j = s := restore_encodeSig s hr
  have body := restore_fields w j
  rw [full] at body
  apply eqSig
  · exact ⟨body.rand.symm, body.uPath.symm, body.bgs6.symm, body.bgs7.symm,
      fun l => (body.wots l).symm, fun l => (body.auth l).symm, fun l => (body.hi l).symm⟩
  · intro i
    have pos : 0 < groupSize i := by fin_cases i <;> decide
    have rx := restore_ctr w hw j i (Nat.mod_lt _ pos)
    rw [full] at rx
    have quotient : counterAt s i / groupSize i = groupIndex w i := by
      conv_lhs => rw [rx]
      rw [Nat.mul_add_div pos, Nat.div_eq_of_lt (by exact Nat.mod_lt _ pos), Nat.add_zero]
    rw [baseCounter, quotient]
    exact (restore_ctr w hw (fun _ => 0) i pos).trans (Nat.add_zero _)

theorem decodeSig_base (w : Short) (hw : validShort w) : BaseOk (decodeSig w) ∧ (decodeSig w).ctrFts.toNat % kFts = 0 ∧
    ∀ l, ((decodeSig w).ht l).ctr.toNat % kHt l = 0 := by
  have rem (i : Fin 5) : counterAt (decodeSig w) i % groupSize i = 0 := by
    change counterAt (restore w (fun _ => 0)) i % groupSize i = _
    rw [restore_counter w hw, Nat.zero_mod, Nat.add_zero, Nat.mul_mod_right]
  refine ⟨⟨decoded_headroom w hw 0, ?_⟩, rem 0, ?_⟩
  · intro l; fin_cases l
    · exact decoded_headroom w hw 1
    · exact decoded_headroom w hw 2
    · exact decoded_headroom w hw 3
    · exact decoded_headroom w hw 4
  · intro l; fin_cases l
    · exact rem 1
    · exact rem 2
    · exact rem 3
    · exact rem 4

end ShrincsGolfCandidate.V3.Spec
