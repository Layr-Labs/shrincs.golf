import ShrincsGolfCandidate.Bgs4.CarrySignTop

namespace ShrincsGolfCandidate.Bgs4.CarryPublicWire
open ShrincsGolf
abbrev carrySizes : Sizes := ⟨2890⟩
abbrev widen := CarryWire.widen (0 : BitVec 16)
abbrev compact := CarryWire.compact
def Normalized (s : CarryWire.Full) : Prop := CarryWire.skeleton s = s

theorem widen_compact (s : CarryWire.Full) (hn : Normalized s) : widen (compact s) = s := hn
@[simp] theorem compact_widen (s : CarryWire.Compact) : compact (widen s) = s := CarryWire.compact_widen _ _
theorem widen_injective : Function.Injective widen := CarryWire.widen_injective _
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
  obtain ⟨full, _, he⟩ := Option.map_eq_some_iff.mp hs
  rw [← he]
  exact CarryWire.skeleton_skeleton full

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
