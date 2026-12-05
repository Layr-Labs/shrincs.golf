import ShrincsGolfCandidate.Bgs4.CarryResidueWire
import ShrincsGolfCandidate.Bgs4.PublicScheme
import ShrincsGolfCandidate.Bgs4.CarrySignTop

namespace ShrincsGolfCandidate.Bgs4.CarryPublicWire
open ShrincsGolf
abbrev carrySizes : Sizes := ⟨2889⟩
abbrev Compact := Bytes 2889
def widen (w : Compact) : CarryWire.Full := CarryWire.widen 0 (CarryResidueWire.widen w)
def compact (s : CarryWire.Full) : Compact := CarryResidueWire.compact (CarryWire.compact s)
def Normalized (s : CarryWire.Full) : Prop :=
  CarryWire.skeleton s = s ∧ CarryResidueWire.Normalized (CarryWire.compact s)

theorem widen_compact (s : CarryWire.Full) (hn : Normalized s) : widen (compact s) = s := by
  unfold widen compact
  rw [CarryResidueWire.widen_compact _ hn.2]
  exact hn.1
@[simp] theorem compact_widen (s : Compact) : compact (widen s) = s := by
  simp only [compact, widen, CarryWire.compact_widen, CarryResidueWire.compact_widen]
theorem widen_injective : Function.Injective widen := by
  intro a b h
  have := congrArg compact h
  simpa only [compact_widen] using this
@[simp] theorem compact_skeleton (s : CarryWire.Full) : compact (CarryWire.skeleton s) = compact s := by
  simp only [compact, CarryWire.compact_skeleton]
theorem carry_widen (w : Compact) : CarryWire.carry (widen w) = 0 := CarryWire.carry_widen _ _

theorem compact_getLsbD (s : CarryWire.Full) (i : Nat) :
    (compact s).getLsbD i =
      if i < 1176 then s.getLsbD i
      else if i < 1184 then s.getLsbD (i - 1176 + 23112)
      else if i < 23112 then s.getLsbD i else false := by
  unfold compact
  rw [CarryResidueWire.compact_getLsbD]
  by_cases h1 : i < 1176
  · simp only [if_pos h1]
    rw [CarryWire.compact_bit, if_pos (by omega)]
  · by_cases h2 : i < 1184
    · simp only [if_neg h1, if_pos h2]
      rw [CarryWire.compact_bit, if_pos (by omega)]
    · by_cases h3 : i < 23112
      · simp only [if_neg h1, if_neg h2, if_pos h3]
        rw [CarryWire.compact_bit, if_pos (by omega)]
      · simp only [if_neg h1, if_neg h2, if_neg h3]

theorem widen_getLsbD (w : Compact) (i : Nat) :
    (widen w).getLsbD i =
      if i < 1176 then w.getLsbD i
      else if i < 1184 then false
      else if i < 23112 then w.getLsbD i
      else if i < 23120 then w.getLsbD (i - 23112 + 1176) else false := by
  unfold widen
  rw [CarryWire.widen_bit]
  by_cases hi : i < 23120
  · rw [if_pos hi, CarryResidueWire.widen_getLsbD]
  · simp [hi, show ¬ i < 1176 by omega, show ¬ i < 1184 by omega, show ¬ i < 23112 by omega]

theorem compact_normalized (s : CarryWire.Full) (hs : PublicWire.Normalized s) :
    CarryResidueWire.Normalized (CarryWire.compact s) := by
  change (CarryWire.compact s).extractLsb' 1176 8 = 0
  change s.extractLsb' 1176 8 = 0 at hs
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (fun x : BitVec 8 => x.getLsbD i) hs
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at h ⊢
  rw [CarryWire.compact_bit, if_pos (by omega)]
  exact h
end ShrincsGolfCandidate.Bgs4.CarryPublicWire

namespace ShrincsGolfCandidate.Bgs4.CarryPublicScheme
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 CarryPublicWire

def publicProgram : (p : Program) → Input carrySizes p → OracleComp HashSpec (Option (Output carrySizes p))
  | .keygen, sk => Scheme.keygenIdeal sk
  | .sign, input => (Option.map compact) <$> CarryScheme.signIdeal input
  | .verify, (msg, pk, w) => CarryScheme.verifyIdeal (msg, pk, widen w)

theorem sign_normalized (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (CarryScheme.signIdeal input) = some sig) : Normalized sig := by
  obtain ⟨sk, msg⟩ := input
  rw [CarrySignTop.eval_sign] at hs
  obtain ⟨full, hf, he⟩ := Option.map_eq_some_iff.mp hs
  rw [← he]
  refine ⟨CarryWire.skeleton_skeleton full, ?_⟩
  rw [CarryWire.compact_skeleton]
  exact compact_normalized full (PublicScheme.sign_normalized _ _ full hf)

theorem publicProgram_sign (input : SecretKey × Message) :
    publicProgram .sign input = (Option.map compact) <$> CarryScheme.signIdeal input := rfl

theorem eval_public_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (publicProgram .sign input) =
      (evalWithAnswerFn h (CarryScheme.idealProgram .sign input)).map compact := by
  show evalWithAnswerFn h ((Option.map compact) <$> CarryScheme.signIdeal input) = _
  rw [evalWithAnswerFn_map]
  rfl

theorem compBlocks_public_sign (h : Hash) (input : SecretKey × Message) :
    Scheme.compBlocks h (publicProgram .sign input) = Scheme.compBlocks h (CarryScheme.signIdeal input) := by
  change Scheme.compBlocks h ((Option.map compact) <$> CarryScheme.signIdeal input) = _
  rw [map_eq_bind_pure_comp, Scheme.compBlocks_bind]
  simp [Scheme.compBlocks_pure]

end ShrincsGolfCandidate.Bgs4.CarryPublicScheme
