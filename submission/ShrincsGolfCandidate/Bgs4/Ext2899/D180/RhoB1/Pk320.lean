namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

/-- Little-endian base-`2^320` limbs: a lossless, compact encoding of the packed certificate literals. -/
def pk320 : List Nat → Nat
  | [] => 0
  | a :: t => a + (pk320 t <<< 320)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
